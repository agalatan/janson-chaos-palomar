module

public import Chaos.Core.MomentApproximation
public import Chaos.Core.MomentPrimitive
public import Chaos.Core.MomentCutoff
public import Chaos.Core.MomentLimit
public import Chaos.Core.MomentTest
public import Chaos.Core.MomentFloor
public import Chaos.Core.MomentShell

@[expose] public section

/-!
# Squared-excess comparison for a Gaussian chaos in any positive order

Transfer the sign of a simultaneous phase interpolation to a smooth cutoff of
the squared excess. Each test is defined up to an additive constant and a
multiple of x². Both cancel against the standard normal at unit second moment.

Agent-ID: codex-4db8 · #1216
-/

noncomputable section
namespace Chaos.Core.Moments

open MeasureTheory ProbabilityTheory MvPolynomial Filter

variable {n d m : ℕ} {F : MvPolynomial (Fin n) ℝ}

private def observable (c a : Fin m → ℝ) (C x : ℝ) : ℝ :=
  (∑ i, c i * B (a i) x) - (∑ i, c i * B (a i) 0) + C * x ^ 2

private lemma observable_compare (hF : WienerChaos d F) (hd : 0 < d)
    (hv : (∫ x, eval x F ^ 2 ∂stdGaussian n) = 1)
    (hX : Integrable (fun x ↦ eval x F ^ 2) (stdGaussian n))
    {c a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    {η : ℝ} (hpos : (d : ℝ) * η ≤ ∑ i, c i * phaseRegularized d F (a i)) (C : ℝ) :
    Integrable (fun x ↦ observable c a C (eval x F)) (stdGaussian n) ∧
    Integrable (observable c a C) (gaussianReal 0 1) ∧
    ((∫ y, observable c a C y ∂gaussianReal 0 1) + η ≤
      ∫ x, observable c a C (eval x F) ∂stdGaussian n) := by
  let L := ∑ i, c i * B (a i) 0
  have hi (i : Fin m) (_ : i ∈ Finset.univ) := (phase_eq_B hF (ha i)).1.const_mul (c i)
  have hj (i : Fin m) (_ : i ∈ Finset.univ) := (normal_B (ha i)).1.const_mul (c i)
  have hu := (integrable_finsetSum _ hi).sub' (integrable_const L)
  have hw := (integrable_finsetSum _ hj).sub' (integrable_const L)
  refine ⟨hu.add (hX.const_mul C), hw.add (normal_sq_integrable.const_mul C), ?_⟩
  have hB : η ≤ ∑ i, c i * ∫ x, B (a i) (eval x F) ∂stdGaussian n := by
    refine (mul_le_mul_iff_right₀ (show 0 < (d : ℝ) by exact_mod_cast hd)).mp ?_
    rwa [Finset.mul_sum, show (∑ i, (d : ℝ) * (c i * ∫ x, B (a i) (eval x F) ∂stdGaussian n)) =
      (∑ i, c i * phaseRegularized d F (a i)) from Finset.sum_congr rfl fun i _ ↦ by
        rw [(phase_eq_B hF (ha i)).2, mul_left_comm]]
  unfold observable
  rw [integral_add hw (normal_sq_integrable.const_mul C), integral_add hu (hX.const_mul C),
    integral_sub (integrable_finsetSum _ hj) (integrable_const L),
    integral_sub (integrable_finsetSum _ hi) (integrable_const L),
    integral_finsetSum _ hi, integral_finsetSum _ hj]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
    normal_second, hv, fun i ↦ (normal_B (ha i)).2, mul_zero, Finset.sum_const_zero]
  linarith only [hB]

/-- At every positive threshold the expected squared excess of a normalized
chaos dominates that of a standard real Gaussian. -/
theorem squared_excess_gap (hF : WienerChaos d F) (hd : 0 < d) (hv : gaussE n (F ^ 2) = 1)
    {b : ℝ} (hb : 0 < b) :
    ∃ η : ℝ, 0 ≤ η ∧ (1 < d → 0 < η) ∧
      (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1) + η ≤
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n := by
  have hX : Integrable (fun x ↦ eval x F ^ 2) (stdGaussian n) :=
    (integrable_eval (F ^ 2)).congr (Eventually.of_forall fun x ↦ map_pow _ F 2)
  have hv' : (∫ x, eval x F ^ 2 ∂stdGaussian n) = 1 := by
    simpa only [gaussE_apply, map_pow] using hv
  obtain ⟨L, hL, hsh⟩ := shell_lower hb
  obtain ⟨η, hη, hstrict, hfloor⟩ := phase_floor hF hd hv (pow_pos hb 2) hL
  refine ⟨η, hη, hstrict, ?_⟩
  refine excess_limit (X := fun x ↦ eval x F) (MvPolynomial.continuous_eval F).measurable hX hv'
    normal_sq_integrable normal_second hb η ?_
  intro δ hδ hδ₁
  obtain ⟨J, f, M, hJ, hf, hb', hbJ, hn, hR, hlo, hhi, hcut⟩ := excess_cutoff hb hδ
  obtain ⟨m, c, a, ha, hs, h⟩ := approximate_meanKernel hJ hf hb' hbJ hR hδ
  have hsh' := hsh J f M hJ hf hb' hn hlo
    (fun x hx ↦ hhi x (le_trans (pow_le_pow_left₀ (by positivity)
      (add_le_add_right hδ₁ b) 2) hx))
  have hpos := hfloor c a ha
    (fun s h0 ↦ le_trans (show 0 ≤ smooth f s from integral_nonneg fun _ ↦ hn _) (hs s h0))
    (fun s h0 hu ↦ (hsh' s h0 hu).trans (hs s h0))
  obtain ⟨hi, hj, hle⟩ := observable_compare hF hd hv' hX ha hpos (smooth J 0)
  refine ⟨observable c a (smooth J 0), hi, hj, hle, fun x ↦ ?_⟩
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun t ↦ (hJ t).continuousAt
  have herr := abs_le.mp (B_sum_approx ha hc hδ h x)
  unfold observable
  constructor <;> linarith only [herr.1, herr.2, (hcut x).1, (hcut x).2]

theorem squared_excess (hF : WienerChaos d F) (hd : 0 < d) (hv : gaussE n (F ^ 2) = 1)
    {b : ℝ} (hb : 0 < b) :
    (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1) ≤
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n := by
  obtain ⟨η, hη, _, h⟩ := squared_excess_gap hF hd hv hb
  exact (le_add_of_nonneg_right hη).trans h

theorem squared_excess_strict (hF : WienerChaos d F) (hd : 1 < d) (hv : gaussE n (F ^ 2) = 1)
    {b : ℝ} (hb : 0 < b) :
    (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1) <
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n := by
  obtain ⟨η, _, hp, h⟩ := squared_excess_gap hF (by omega) hv hb
  exact (lt_add_of_pos_right _ (hp hd)).trans_le h

end Chaos.Core.Moments
