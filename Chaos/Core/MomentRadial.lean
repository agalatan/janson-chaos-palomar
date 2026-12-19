module

public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Two-dimensional Gaussian integration by parts for radial functions

The divided difference of a bounded primitive gives a scalar test in each
coordinate. Adding the two identities cancels the divided differences.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory ProbabilityTheory Filter

namespace Chaos.Core.Moments

noncomputable section

variable {J f : ℝ → ℝ} {M : ℝ}

private def radialSlope (J : ℝ → ℝ) (s y z : ℝ) :=
  (J (s + (y ^ 2 + z ^ 2)) - J s) / (y ^ 2 + z ^ 2)

private def radialTest (J : ℝ → ℝ) (s y z : ℝ) := z * radialSlope J s y z

private def radialDeriv (J f : ℝ → ℝ) (s y z : ℝ) :=
  radialSlope J s y z + 2 * (z ^ 2 / (y ^ 2 + z ^ 2)) *
    (f (s + (y ^ 2 + z ^ 2)) - radialSlope J s y z)

private def radialPart (J f : ℝ → ℝ) (s y z : ℝ) :=
  z * radialTest J s y z - radialDeriv J f s y z + J s / 2

private lemma cont_of_deriv (hJ : ∀ x, HasDerivAt J (f x) x) : Continuous J :=
  continuous_iff_continuousAt.mpr fun x ↦ (hJ x).continuousAt

private lemma radialSlope_bound (hJ : ∀ x, HasDerivAt J (f x) x) (hb : ∀ x, |f x| ≤ M)
    (s y z : ℝ) : |radialSlope J s y z| ≤ M := by
  rcases (show 0 ≤ y ^ 2 + z ^ 2 by positivity).eq_or_lt with h | h
  · rw [radialSlope, ← h, div_zero, abs_zero]
    exact (abs_nonneg _).trans (hb s)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope J f (lt_add_of_pos_right s h)
    (cont_of_deriv hJ).continuousOn (fun x _ ↦ hJ x)
  rw [add_sub_cancel_left] at hc
  rw [radialSlope, ← hc]
  exact hb c

private lemma radialTest_deriv (hJ : ∀ x, HasDerivAt J (f x) x)
    (s : ℝ) {y : ℝ} (hy : y ≠ 0) (z : ℝ) :
    HasDerivAt (radialTest J s y) (radialDeriv J f s y z) z := by
  have hp : 0 < y ^ 2 + z ^ 2 := by positivity
  have hd : HasDerivAt (fun t ↦ y ^ 2 + t ^ 2) (2 * z) z := by
    simpa using ((hasDerivAt_id' z).fun_pow 2).const_add (y ^ 2)
  have hn : HasDerivAt (fun t ↦ J (s + (y ^ 2 + t ^ 2)))
      (f (s + (y ^ 2 + z ^ 2)) * (2 * z)) z :=
    (hJ _).comp z (hd.const_add s)
  have h := (hasDerivAt_id' z).fun_mul ((hn.sub_const (J s)).fun_div hd hp.ne')
  unfold radialTest radialDeriv radialSlope
  convert h using 1
  field_simp

private lemma radialDeriv_bound (hJ : ∀ x, HasDerivAt J (f x) x)
    (hb : ∀ x, |f x| ≤ M) (s y z : ℝ) : |radialDeriv J f s y z| ≤ 5 * M := by
  have hm := (abs_nonneg _).trans (hb s)
  have hg := radialSlope_bound hJ hb s y z
  have hr : |z ^ 2 / (y ^ 2 + z ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity)
  unfold radialDeriv
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu := (abs_sub _ _).trans (add_le_add (hb (s + (y ^ 2 + z ^ 2))) hg)
  exact (add_le_add hg (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2))
    hu (abs_nonneg _) (by norm_num))).trans (by linarith)

private lemma radialMul_bound (hbj : ∀ x, |J x| ≤ 1) (s y z : ℝ) :
    |z * radialTest J s y z| ≤ 2 := by
  have hr : |z ^ 2 / (y ^ 2 + z ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity)
  rw [radialTest, radialSlope, ← mul_assoc, ← sq, ← mul_div_assoc, mul_comm (z ^ 2),
    mul_div_assoc, abs_mul]
  exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hbj _) (hbj _))) hr
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma radialPart_integral (hJ : ∀ x, HasDerivAt J (f x) x) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ M) (hbj : ∀ x, |J x| ≤ 1) (s : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (∫ z, radialPart J f s y z ∂gaussianReal 0 1) = J s / 2 := by
  have hc := cont_of_deriv hJ
  have ht : Continuous (radialTest J s y) :=
    continuous_iff_continuousAt.mpr fun z ↦ (radialTest_deriv hJ s hy z).continuousAt
  have h₀ : Integrable (radialTest J s y) (gaussianReal 0 1) := by
    have hz : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
    refine (hz.abs.mul_const M).mono' ht.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, radialTest, abs_mul]
    exact mul_le_mul_of_nonneg_left (radialSlope_bound hJ hb s y z) (abs_nonneg z)
  have h₁ : Integrable (radialDeriv J f s y) (gaussianReal 0 1) := by
    refine (integrable_const (5 * M)).mono' ?_ (Eventually.of_forall (radialDeriv_bound hJ hb s y))
    unfold radialDeriv radialSlope
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have h₂ : Integrable (fun z ↦ z * radialTest J s y z) (gaussianReal 0 1) :=
    (integrable_const (2 : ℝ)).mono' (continuous_id'.mul ht).aestronglyMeasurable
      (Eventually.of_forall (radialMul_bound hbj s y))
  have h₃ : Integrable (fun z ↦ z * radialTest J s y z - radialDeriv J f s y z)
      (gaussianReal 0 1) := h₂.sub h₁
  unfold radialPart
  rw [integral_add h₃ (integrable_const _), integral_sub h₂ h₁,
    stein_scalar (radialTest_deriv hJ s hy) h₀ h₁ h₂, sub_self, zero_add]
  simp

private lemma radialPart_prod (hJ : ∀ x, HasDerivAt J (f x) x) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ M) (hbj : ∀ x, |J x| ≤ 1) (s : ℝ) :
    Integrable (Function.uncurry (radialPart J f s))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hc := cont_of_deriv hJ
  refine (integrable_const (2 + 5 * M + 1 / 2)).mono' ?_ (Eventually.of_forall ?_)
  · unfold Function.uncurry radialPart radialTest radialDeriv radialSlope
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  rintro ⟨y, z⟩
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair, radialPart]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (radialMul_bound hbj s y z) (radialDeriv_bound hJ hb s y z))) ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hbj s) (by norm_num)

private lemma radialPart_sum (J f : ℝ → ℝ) (s : ℝ) {y : ℝ} (hy : y ≠ 0) (z : ℝ) :
    J (s + y ^ 2 + z ^ 2) - 2 * f (s + y ^ 2 + z ^ 2) =
      radialPart J f s y z + radialPart J f s z y := by
  have hp : 0 < y ^ 2 + z ^ 2 := by positivity
  unfold radialPart radialTest radialDeriv radialSlope
  rw [add_assoc s, add_comm (z ^ 2) (y ^ 2)]
  field_simp
  ring

/-- Averaging `J - 2 J'` after a shift by two independent squared standard normals
recovers the initial value of `J`. -/
theorem radial_stein (hJ : ∀ x, HasDerivAt J (f x) x) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ M) (hbj : ∀ x, |J x| ≤ 1) (s : ℝ) :
    (∫ y, ∫ z, (J (s + y ^ 2 + z ^ 2) - 2 * f (s + y ^ 2 + z ^ 2))
      ∂gaussianReal 0 1 ∂gaussianReal 0 1) = J s := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hne : ∀ᵐ y ∂gaussianReal 0 1, y ≠ 0 := by simp [ae_iff]
  have hi := radialPart_prod hJ hf hb hbj s
  have hpart : (∫ y, ∫ z, radialPart J f s y z ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      J s / 2 := by
    calc
      _ = ∫ _y, J s / 2 ∂gaussianReal 0 1 := integral_congr_ae
        (hne.mono fun _ hy ↦ radialPart_integral hJ hf hb hbj s hy)
      _ = _ := by simp
  calc
    _ = ∫ y, ∫ z, (radialPart J f s y z + radialPart J f s z y)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
      refine integral_congr_ae (hne.mono fun y hy ↦ ?_)
      exact integral_congr_ae (Eventually.of_forall (radialPart_sum J f s hy))
    _ = _ := by
      have h := integral_integral_add hi hi.swap
      simp only [Function.uncurry_apply_pair, Function.comp_apply, Prod.swap_prod_mk] at h
      rw [h, ← integral_integral_swap hi, hpart]
      ring

end

end Chaos.Core.Moments
