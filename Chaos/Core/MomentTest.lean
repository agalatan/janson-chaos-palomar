module

public import Chaos.Core.MomentBoundary
public import Chaos.Core.MomentPhase

@[expose] public section

/-!
# Stein's identity for the regularized boundary observable

Agent-ID: codex-4db8 · #1216
-/

noncomputable section
namespace Chaos.Core.Moments

open MeasureTheory ProbabilityTheory MvPolynomial Filter
open scoped Topology

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ} {e : ℝ}

private def primitive (e x : ℝ) : ℝ := ∫ t in 0..x, phi e t

private lemma primitive_deriv (he : 0 < e) (x : ℝ) :
    HasDerivAt (primitive e) (phi e x) x :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_phi he).intervalIntegrable _ _)
    (continuous_phi he).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_phi he).continuousAt

private lemma primitive_abs (he : 0 < e) (x : ℝ) : |primitive e x| ≤ |x| := by
  simpa only [Real.norm_eq_abs, sub_zero, one_mul, primitive] using!
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (f := phi e) (C := 1) (fun t _ ↦ abs_phi_le_one he t))

private lemma primitive_test (he : 0 < e) : PolyBoundC1 (primitive e) (phi e) 1 1 where
  deriv := primitive_deriv he
  nonneg := zero_le_one
  bound x := (primitive_abs he x).trans (by
    norm_num
    nlinarith [sq_nonneg (|x| - 1), sq_abs x])
  bound' x := (abs_phi_le_one he x).trans (by norm_num; positivity)

lemma normal_sq_integrable : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have hm : MemLp id 2 (gaussianReal 0 1) := by simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
  exact hm.integrable_sq

lemma normal_second : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have hi := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  simpa only [id_eq, ← sq, integral_const, probReal_univ, one_smul] using
    stein_scalar (fun x ↦ hasDerivAt_id x) hi (integrable_const 1)
      (by simpa only [sq, id_eq] using normal_sq_integrable)

lemma normal_B (he : 0 < e) :
    Integrable (B e) (gaussianReal 0 1) ∧ (∫ x, B e x ∂gaussianReal 0 1) = 0 := by
  have hc : Continuous (primitive e) := continuous_iff_continuousAt.mpr fun x ↦
    (primitive_deriv he x).continuousAt
  have hi : Integrable (primitive e) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs.mono'
      hc.aestronglyMeasurable (Eventually.of_forall (primitive_abs he))
  have hi' : Integrable (phi e) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (continuous_phi he).aestronglyMeasurable
      (Eventually.of_forall (abs_phi_le_one he))
  have hi₂ : Integrable (fun x ↦ x * primitive e x) (gaussianReal 0 1) := by
    refine normal_sq_integrable.mono' (continuous_id.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_left (primitive_abs he x) (abs_nonneg x)
  refine ⟨hi₂.sub hi', ?_⟩
  change (∫ x, x * primitive e x - phi e x ∂gaussianReal 0 1) = 0
  rw [integral_sub hi₂ hi', stein_scalar (primitive_deriv he) hi hi' hi₂, sub_self]

private lemma phase_integral (d : ℕ) (F : MvPolynomial (Fin n) ℝ) (he : 0 < e) :
    phaseRegularized d F e =
      ∫ x, (eval x (gam F F) - (d : ℝ)) * phi e (eval x F) ∂stdGaussian n := by
  unfold phaseRegularized
  rw [integral_prod]
  · simp only [phi, integral_const_mul]
  have hi := ((integrable_eval (gam F F)).sub' (integrable_const (d : ℝ))).abs.mul_prod
    (integrable_const (μ := gaussianReal 0 1) (1 : ℝ))
  refine hi.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
  · have hf := (MvPolynomial.continuous_eval F).measurable
    have ha := (MvPolynomial.continuous_eval (gam F F)).measurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg
      (show 0 ≤ eval p.1 F ^ 2 + p.2 ^ 2 + e by positivity)]
    refine mul_le_mul_of_nonneg_left (div_le_one_of_le₀ ?_ (by positivity)) (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [sq_nonneg (eval p.1 F)], by linarith [sq_nonneg p.2]⟩

lemma phase_eq_B (hF : WienerChaos d F) (he : 0 < e) :
    Integrable (fun x ↦ B e (eval x F)) (stdGaussian n) ∧
    phaseRegularized d F e = (d : ℝ) * ∫ x, B e (eval x F) ∂stdGaussian n := by
  have ht := primitive_test he
  have hu := ht.integrable F F
  have hw := ht.integrable' (gam F F) F
  have hv : Integrable (fun x ↦ phi e (eval x F)) (stdGaussian n) := by
    simpa only [map_one, one_mul] using ht.integrable' 1 F
  have hz : (∫ x, eval x (gam F F) * phi e (eval x F) -
      (d : ℝ) * (eval x F * primitive e (eval x F)) ∂stdGaussian n) = 0 := by
    have h₀ : gam F 1 = 0 := by simp [gam]
    simpa only [h₀, map_one, map_zero, mul_one, zero_mul, add_zero, mul_assoc] using
      ht.chaos_stein_F hF.eig 1
  rw [integral_sub hw (hu.const_mul _), integral_const_mul] at hz
  refine ⟨hu.sub hv, ?_⟩
  rw [phase_integral d F he]
  change _ = (d : ℝ) * ∫ x, eval x F * primitive e (eval x F) - phi e (eval x F) ∂stdGaussian n
  simp only [sub_mul]
  rw [integral_sub hw (hv.const_mul _), integral_const_mul, integral_sub hu hv, mul_sub,
    sub_eq_zero.mp hz]

end Chaos.Core.Moments
