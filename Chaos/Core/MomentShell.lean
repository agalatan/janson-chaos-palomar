module

public import Chaos.Core.Gaussian

@[expose] public section

/-!
# A uniform lower bound for the Gaussian average of a rising cutoff

The fundamental theorem of calculus fixes the weighted mass of the
derivative on the positive half of the shell. The Gaussian density
there is bounded below independently of the shape of the cutoff.

Agent-ID: codex-4db8 · #1216
-/

open Filter MeasureTheory ProbabilityTheory

namespace Chaos.Core.Moments

private lemma pdf_lower {R z : ℝ} (hz : z ∈ Set.Icc 0 R) :
    gaussianPDFReal 0 1 R ≤ gaussianPDFReal 0 1 z := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hz.1 hz.2 2)) (by norm_num)))
    (by positivity)

/-- The bound is uniform over all derivative bounds and all shifts up to the
inner squared radius. Only the two radii enter the constant. -/
theorem shell_lower {b : ℝ} (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ ∀ (J f : ℝ → ℝ) (M : ℝ),
      (∀ x, HasDerivAt J (f x) x) → Continuous f → (∀ x, |f x| ≤ M) →
      (∀ x, 0 ≤ f x) → (∀ x, x ≤ b ^ 2 → J x = 0) →
      (∀ x, (b + 1) ^ 2 ≤ x → J x = 1) →
      ∀ s : ℝ, 0 ≤ s → s ≤ b ^ 2 → L ≤ ∫ z, f (s + z ^ 2) ∂gaussianReal 0 1 := by
  let R := b + 1
  let L := gaussianPDFReal 0 1 R / (2 * R)
  have hR : 0 < R := by unfold R; positivity
  have hL : 0 < L := div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (by positivity)
  refine ⟨L, hL, ?_⟩
  intro J f M hJ hf hM hn hlo hhi s hs hsb
  let F (z : ℝ) := f (s + z ^ 2)
  have hc : Continuous F := by unfold F; fun_prop
  have hd (z : ℝ) : HasDerivAt (fun t ↦ J (s + t ^ 2)) (F z * (2 * z)) z := by
    have hg : HasDerivAt (fun t ↦ s + t ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_id' z).fun_pow 2).const_add s
    exact (hJ _).comp z hg
  have hw : Continuous (fun z ↦ F z * (2 * z)) := by fun_prop
  have hmass : (∫ z in 0..R, F z * (2 * z)) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hw.intervalIntegrable _ _), hhi _ (le_add_of_nonneg_left hs)]
    simp [hlo s hsb]
  have hi : Integrable (fun z ↦ gaussianPDFReal 0 1 z * F z) := by
    refine ((integrable_gaussianPDFReal 0 1).mul_const M).mono'
      ((measurable_gaussianPDFReal 0 1).mul hc.measurable).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (gaussianPDFReal_nonneg _ _ _)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  calc
    L = ∫ z in 0..R, L * (F z * (2 * z)) := by
      rw [intervalIntegral.integral_const_mul, hmass, mul_one]
    _ ≤ ∫ z in 0..R, gaussianPDFReal 0 1 z * F z := by
      refine intervalIntegral.integral_mono_on hR.le
        ((continuous_const.mul hw).intervalIntegrable _ _) hi.intervalIntegrable ?_
      intro z hz
      have h : L * (2 * z) ≤ gaussianPDFReal 0 1 z := by
        calc
          _ ≤ L * (2 * R) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hz.2 zero_le_two) hL.le
          _ = gaussianPDFReal 0 1 R := div_mul_cancel₀ _ (by positivity)
          _ ≤ _ := pdf_lower hz
      rw [mul_comm (F z), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (hn _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hR.le]
      exact setIntegral_le_integral hi
        (Eventually.of_forall fun z ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hn _))

end Chaos.Core.Moments
