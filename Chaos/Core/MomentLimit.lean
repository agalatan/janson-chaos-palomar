module

public import Mathlib

@[expose] public section

/-!
# Passing from smooth tests to squared excesses

Raising the threshold by δ reduces the squared excess by at most
δ times one plus the square of the input. This gives an integrated
error bound using only the two second moments.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory ProbabilityTheory

namespace Chaos.Core.Moments

private lemma excess_shift (y : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    max (|y| - b) 0 ^ 2 - (δ + 11 * δ * y ^ 2) ≤
      max (|y| - (b + δ)) 0 ^ 2 - 10 * δ * y ^ 2 := by
  let a := max (|y| - b) 0
  let d := max (|y| - (b + δ)) 0
  have ha : a ≤ |y| := max_le (sub_le_self _ hb) (abs_nonneg _)
  have hd : d ≤ |y| := max_le (sub_le_self _ (add_nonneg hb hδ)) (abs_nonneg _)
  have had : a - d ≤ δ := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · have h : |y| - (b + δ) ≤ d := le_max_left _ _
      linarith
    · exact add_nonneg hδ (le_max_right _ _)
  have hsum : a + d ≤ 1 + y ^ 2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have hpos : 0 ≤ a + d := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have h := mul_le_mul had hsum hpos hδ
  change a ^ 2 - (δ + 11 * δ * y ^ 2) ≤ d ^ 2 - 10 * δ * y ^ 2
  linarith only [h]

private lemma limit_excess_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (mX : Measurable X) (sX : Integrable (fun x ↦ X x ^ 2) μ)
    {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun x ↦ max (|X x| - b) 0 ^ 2) μ := by
  refine sX.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sub_le_self _ hb) (abs_nonneg (X x))) 2).trans_eq (sq_abs _)

/-- Transfer a comparison of approximate tests to the exact squared excess
when both inputs have unit second moment. -/
theorem excess_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (mX : Measurable X) (sX : Integrable (fun x ↦ X x ^ 2) μ)
    (hv : (∫ x, X x ^ 2 ∂μ) = 1)
    (sY : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1))
    (hY : (∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1) = 1) {b : ℝ} (hb : 0 < b) (η : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ U : ℝ → ℝ,
      Integrable (fun x ↦ U (X x)) μ ∧ Integrable U (gaussianReal 0 1) ∧
      ((∫ y, U y ∂gaussianReal 0 1) + η ≤ ∫ x, U (X x) ∂μ) ∧ ∀ x : ℝ,
      max (|x| - (b + δ)) 0 ^ 2 - 10 * δ * x ^ 2 ≤ U x ∧
      U x ≤ max (|x| - b) 0 ^ 2 + 10 * δ * x ^ 2) :
    (∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1) + η ≤
      ∫ x, max (|X x| - b) 0 ^ 2 ∂μ := by
  by_contra! hgap
  let δ := min 1 (((∫ y, max (|y| - b) 0 ^ 2 ∂gaussianReal 0 1) + η -
    ∫ x, max (|X x| - b) 0 ^ 2 ∂μ) / 44)
  have hδ : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hgap) (by norm_num))
  have huδ : δ ≤ _ := min_le_right _ _
  obtain ⟨U, hX, hU, hcomp, hbound⟩ := h δ hδ (min_le_left _ _)
  have iX := limit_excess_integrable mX sX hb.le
  have iY := limit_excess_integrable (X := fun y : ℝ ↦ y) measurable_id sY hb.le
  have iE : Integrable (fun y : ℝ ↦ δ + 11 * δ * y ^ 2) (gaussianReal 0 1) :=
    (integrable_const δ).add (sY.const_mul (11 * δ))
  have hl := integral_mono (iY.sub iE) hU fun y ↦
    (excess_shift y hb.le hδ.le).trans (hbound y).1
  have hu := integral_mono hX (iX.add (sX.const_mul (10 * δ))) fun x ↦ (hbound (X x)).2
  simp only [Pi.sub_apply, Pi.add_apply] at hl hu
  rw [integral_sub iY iE, integral_add (integrable_const _) (sY.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hY] at hl
  rw [integral_add iX (sX.const_mul _), integral_const_mul, hv] at hu
  linarith only [hl, hu, hcomp, hgap, huδ]

end Chaos.Core.Moments
