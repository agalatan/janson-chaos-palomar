module

public import Chaos.Core.EntropyStrict

@[expose] public section

/-!
# Sharp phase projection for a pair of real polynomials

Two orthogonal projections preserve the total second moment. Apply the two-term
square-root inequality to the projections before averaging over a half-turn.
The weak comparison permits equality on every slice, as needed in order one.

Agent-ID: codex-4db8 · #1203
-/

open Filter MeasureTheory MvPolynomial Real

noncomputable section

namespace Chaos.Core

variable {d : ℕ}

private lemma gaussE_sq_nonneg (P : MvPolynomial (Fin d) ℝ) : 0 ≤ gaussE d (P ^ 2) := by
  rw [sq]
  exact gaussE_mul_self_nonneg P

private lemma abs_projection (u v t : ℝ) :
    (∫ θ in 0..π, |cos (θ + t) * u - sin (θ + t) * v|) = 2 * √(u ^ 2 + v ^ 2) := by
  let z : ℂ := ⟨-v, u⟩
  have hc : ‖z‖ * cos z.arg = -v := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin z.arg = u := Complex.norm_mul_sin_arg z
  have hz : ‖z‖ = √(u ^ 2 + v ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    exact congrArg Real.sqrt (by ring)
  have he (θ : ℝ) :
      |cos (θ + t) * u - sin (θ + t) * v| = ‖z‖ * |sin (θ + (t + z.arg))| := by
    rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul, ← add_assoc, Real.sin_add (θ + t) z.arg]
    congr 1
    linear_combination -sin (θ + t) * hc - cos (θ + t) * hs
  have hp : Function.Periodic (fun θ : ℝ ↦ |sin θ|) π := fun θ ↦ by
    simp only [sin_add_pi, abs_neg]
  have hi : (∫ θ in 0..π, |sin θ|) = 2 := by
    have hg : ∀ θ ∈ Set.uIcc (0 : ℝ) π, |sin θ| = sin θ := by
      rw [Set.uIcc_of_le pi_pos.le]
      exact fun _ hθ ↦ abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
    rw [intervalIntegral.integral_congr hg, integral_sin, cos_zero, cos_pi]
    norm_num
  have hshift := hp.intervalIntegral_add_eq (t + z.arg) 0
  rw [zero_add] at hshift
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun θ : ℝ ↦ |sin θ|) (t + z.arg),
    zero_add, add_comm π, hshift, hi, hz, mul_comm]

private def projection (a b : MvPolynomial (Fin d) ℝ) (θ : ℝ) :=
  C (cos θ) * a - C (sin θ) * b

private def projectedMean (a b : MvPolynomial (Fin d) ℝ) (θ : ℝ) : ℝ :=
  ∫ x, |eval x (projection a b θ)| ∂stdGaussian d

private lemma mean_projection (a b : MvPolynomial (Fin d) ℝ) (t : ℝ) :
    IntervalIntegrable (fun θ ↦ projectedMean a b (θ + t)) volume 0 π ∧
    (∫ θ in 0..π, projectedMean a b (θ + t)) =
      2 * ∫ x, √(eval x a ^ 2 + eval x b ^ 2) ∂stdGaussian d := by
  let H (θ : ℝ) (x : Fin d → ℝ) := |cos (θ + t) * eval x a - sin (θ + t) * eval x b|
  let ν := volume.restrict (Set.uIoc (0 : ℝ) π)
  have hc : Integrable (fun θ ↦ cos (θ + t)) ν :=
    intervalIntegrable_iff.mp ((Real.continuous_cos.comp
      (continuous_id.add continuous_const)).intervalIntegrable 0 π)
  have hs : Integrable (fun θ ↦ sin (θ + t)) ν :=
    intervalIntegrable_iff.mp ((Real.continuous_sin.comp
      (continuous_id.add continuous_const)).intervalIntegrable 0 π)
  have hint : Integrable (Function.uncurry H) (ν.prod (stdGaussian d)) :=
    ((hc.mul_prod (integrable_eval a)).sub (hs.mul_prod (integrable_eval b))).norm
  have he (θ : ℝ) : projectedMean a b (θ + t) = ∫ x, H θ x ∂stdGaussian d := by
    simp only [projectedMean, projection, map_sub, map_mul, eval_C, H]
  simp_rw [he]
  refine ⟨intervalIntegrable_iff.mpr hint.integral_prod_left, ?_⟩
  rw [MeasureTheory.intervalIntegral_integral_swap (a := 0) (b := π) (f := H) hint,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ abs_projection (eval x a) (eval x b) t)

private lemma projection_variance (a b : MvPolynomial (Fin d) ℝ) (θ : ℝ) :
    gaussE d (projection a b θ ^ 2) + gaussE d (projection a b (θ + π / 2) ^ 2) =
      gaussE d (a ^ 2 + b ^ 2) := by
  rw [← map_add]
  apply congrArg (gaussE d)
  have ht := congrArg (C : ℝ →+* MvPolynomial (Fin d) ℝ) (Real.cos_sq_add_sin_sq θ)
  simp only [map_add, map_pow, map_one] at ht
  simp only [projection, cos_add_pi_div_two, sin_add_pi_div_two, map_neg]
  linear_combination (a ^ 2 + b ^ 2) * ht

/-- Pairing orthogonal slices makes the Jensen step pointwise in the angle. -/
private lemma pair_comparison {a b : MvPolynomial (Fin d) ℝ} {K : ℝ} (hK : 0 < K)
    (hw : ∀ θ, projectedMean a b θ ≤ K * √(gaussE d (projection a b θ ^ 2))) :
    let L := ∫ x, √(eval x a ^ 2 + eval x b ^ 2) ∂stdGaussian d
    let V := gaussE d (a ^ 2 + b ^ 2)
    let R := π / (2 * √2) * K * √V
    L ≤ R ∧ ((∀ θ, 0 < gaussE d (projection a b θ ^ 2) →
      projectedMean a b θ < K * √(gaussE d (projection a b θ ^ 2))) → 0 < V → L < R) := by
  intro L V R
  let g := projectedMean a b
  let v (θ : ℝ) := gaussE d (projection a b θ ^ 2)
  let B := K * (√2 * √V)
  let D (θ : ℝ) := B - (g θ + g (θ + π / 2))
  have hv (θ : ℝ) : 0 ≤ v θ := gaussE_sq_nonneg _
  have hsum (θ : ℝ) : v θ + v (θ + π / 2) = V := projection_variance a b θ
  have hj (θ : ℝ) : K * √(v θ) + K * √(v (θ + π / 2)) ≤ B := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [Real.sq_sqrt (hv θ), Real.sq_sqrt (hv (θ + π / 2)), hsum θ,
      sq_nonneg (√(v θ) - √(v (θ + π / 2)))]
  obtain ⟨hg, hgm⟩ := mean_projection a b 0
  simp only [add_zero] at hg hgm
  obtain ⟨ht, htm⟩ := mean_projection a b (π / 2)
  have hD : IntervalIntegrable D volume 0 π := intervalIntegrable_const.sub (hg.add ht)
  have hid : (∫ θ in 0..π, D θ) = 4 * (R - L) := by
    have hc : π * B = 4 * R := by
      dsimp only [B, R]
      have h₂ : (√2 : ℝ) = 2 / √2 :=
        (eq_div_iff (by positivity : (√2 : ℝ) ≠ 0)).mpr (Real.mul_self_sqrt (by norm_num))
      nth_rw 1 [h₂]
      ring
    dsimp only [D, g]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.add ht),
      intervalIntegral.integral_add hg ht, hgm, htm,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hc]
    dsimp only [L]
    ring
  constructor
  · have hn (θ : ℝ) : 0 ≤ D θ :=
      sub_nonneg.mpr ((add_le_add (hw θ) (hw (θ + π / 2))).trans (hj θ))
    linarith only [hid, intervalIntegral.integral_nonneg_of_forall (μ := volume) pi_pos.le hn]
  · intro hs hV
    have hp (θ : ℝ) : 0 < D θ := by
      refine sub_pos.mpr (lt_of_lt_of_le ?_ (hj θ))
      rcases lt_or_ge 0 (v θ) with h | h
      · exact add_lt_add_of_lt_of_le (hs θ h) (hw _)
      · have ht' : 0 < v (θ + π / 2) := by linarith only [hsum θ, h, hV]
        exact add_lt_add_of_le_of_lt (hw _) (hs _ ht')
    linarith only [hid, intervalIntegral.intervalIntegral_pos_of_pos hD hp pi_pos]

private lemma sharp_phase_constant : π / (2 * √2) * √(2 / π) = √π / 2 := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hp : π = √π * √π := (Real.mul_self_sqrt pi_pos.le).symm
  nth_rw 1 [hp]
  field_simp

variable {n k : ℕ} {F G : MvPolynomial (Fin n) ℝ}

/-- The sharp pair inequality holds in every positive order, including for the zero pair. -/
theorem WienerChaos.pair_l1_le (hF : WienerChaos k F) (hG : WienerChaos k G) (hk : 0 < k) :
    (∫ x, √(eval x F ^ 2 + eval x G ^ 2) ∂stdGaussian n) ≤
      √π / 2 * √(gaussE n (F ^ 2 + G ^ 2)) := by
  have h := (pair_comparison (a := F) (b := G) (K := √(2 / π)) (by positivity)
    (fun θ ↦ ((hF.const_mul (cos θ)).sub (hG.const_mul (sin θ))).l1_le hk)).1
  rwa [sharp_phase_constant] at h

/-- The sharp comparison is strict for every nonzero pair of higher chaoses. -/
theorem WienerChaos.pair_l1_lt (hF : WienerChaos k F) (hG : WienerChaos k G) (hk : 1 < k)
    (hv : 0 < gaussE n (F ^ 2 + G ^ 2)) :
    (∫ x, √(eval x F ^ 2 + eval x G ^ 2) ∂stdGaussian n) <
      √π / 2 * √(gaussE n (F ^ 2 + G ^ 2)) := by
  have h := (pair_comparison (a := F) (b := G) (K := √(2 / π)) (by positivity)
    (fun θ ↦ ((hF.const_mul (cos θ)).sub (hG.const_mul (sin θ))).l1_le (by omega))).2
    (fun θ hθ ↦ ((hF.const_mul (cos θ)).sub (hG.const_mul (sin θ))).l1_lt hk hθ) hv
  rwa [sharp_phase_constant] at h

end Chaos.Core
