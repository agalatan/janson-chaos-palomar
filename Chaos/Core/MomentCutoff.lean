module

public import Mathlib

@[expose] public section

/-!
# Smooth cutoffs for squared excesses

A smooth rising step in the squared variable bounds a threshold indicator from
both sides. Integrating against the triangular kernel gives squared excesses.

Agent-ID: codex-4db8 · #1216
-/

open Filter MeasureTheory Set

namespace Chaos.Core.Moments

private lemma triangle_area (r c : ℝ) :
    2 * (∫ t in min c r..r, r - t) = max (r - c) 0 ^ 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ ↦ r) (g := fun t ↦ t)
    (continuous_const.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    integral_id]
  rcases le_total c r with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring

private lemma triangle_bounds {J : ℝ → ℝ} (hJ : Continuous J)
    (h0 : ∀ x, 0 ≤ J x) (h1 : ∀ x, J x ≤ 1) {b c r : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hlo : ∀ x, x ≤ b ^ 2 → J x = 0) (hhi : ∀ x, c ^ 2 ≤ x → J x = 1) :
    max (r - c) 0 ^ 2 ≤ 2 * (∫ t in 0..r, (r - t) * J (t ^ 2)) ∧
    2 * (∫ t in 0..r, (r - t) * J (t ^ 2)) ≤ max (r - b) 0 ^ 2 := by
  let g := fun t : ℝ ↦ (r - t) * J (t ^ 2)
  have hg : Continuous g := by unfold g; fun_prop
  have split (a : ℝ) : (∫ t in 0..r, g t) =
      (∫ t in 0..a, g t) + ∫ t in a..r, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  constructor
  · have hn : 0 ≤ ∫ t in 0..min c r, g t :=
      intervalIntegral.integral_nonneg (le_min hc hr) fun t ht ↦
        mul_nonneg (sub_nonneg.mpr (ht.2.trans (min_le_right _ _))) (h0 _)
    have he : (∫ t in min c r..r, g t) = ∫ t in min c r..r, r - t := by
      refine intervalIntegral.integral_congr_Ioo_of_le (min_le_right _ _) fun t ht ↦ ?_
      have hct := (min_lt_iff.mp ht.1).resolve_right (not_lt.mpr ht.2.le)
      exact (congrArg ((r - t) * ·) (hhi _ (pow_le_pow_left₀ hc hct.le 2))).trans (mul_one _)
    rw [← triangle_area, split (min c r), he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) zero_le_two
  · have hz : (∫ t in 0..min b r, g t) = ∫ _ in 0..min b r, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (le_min hb hr) fun t ht ↦ ?_
      have htb := ht.2.le.trans (min_le_left _ _)
      exact (congrArg ((r - t) * ·) (hlo _ (pow_le_pow_left₀ ht.1.le htb 2))).trans
        (mul_zero _)
    rw [← triangle_area, split (min b r), hz, intervalIntegral.integral_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (min_le_right _ _)
      (hg.intervalIntegrable _ _) ((continuous_const.sub continuous_id).intervalIntegrable _ _)
      fun t ht ↦ mul_le_of_le_one_right (sub_nonneg.mpr ht.2) (h1 _)) zero_le_two

/-- A monotone cutoff for a positive threshold, with bounded nonnegative derivative
and a transition window of width `δ` in the original (unsquared) variable. -/
theorem excess_cutoff {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∃ (J f : ℝ → ℝ) (M : ℝ), (∀ x, HasDerivAt J (f x) x) ∧ Continuous f ∧
      (∀ x, |f x| ≤ M) ∧ (∀ x, |J x| ≤ 1) ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, (b + δ) ^ 2 ≤ x → f x = 0) ∧ (∀ x, x ≤ b ^ 2 → J x = 0) ∧
      (∀ x, (b + δ) ^ 2 ≤ x → J x = 1) ∧ ∀ x : ℝ,
      max (|x| - (b + δ)) 0 ^ 2 ≤ 2 * (∫ t in 0..|x|, (|x| - t) * J (t ^ 2)) ∧
      2 * (∫ t in 0..|x|, (|x| - t) * J (t ^ 2)) ≤ max (|x| - b) 0 ^ 2 := by
  let D := (b + δ) ^ 2 - b ^ 2
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_left₀ (lt_add_of_pos_right b hδ) hb.le (by decide))
  let J := fun x : ℝ ↦ Real.smoothTransition ((x - b ^ 2) / D)
  have hJ : ContDiff ℝ 1 J :=
    (Real.smoothTransition.contDiff (n := 1)).comp (f := fun x : ℝ ↦ (x - b ^ 2) / D)
      (by fun_prop)
  have hf := hJ.continuous_deriv le_rfl
  have hmono : Monotone J := fun _ _ h ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hD.le)
  have h0 (x) : 0 ≤ J x := Real.smoothTransition.nonneg _
  have h1 (x) : J x ≤ 1 := Real.smoothTransition.le_one _
  have hlo (x) (hx : x ≤ b ^ 2) : J x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hD.le)
  have hhi (x) (hx : (b + δ) ^ 2 ≤ x) : J x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hD).mpr (sub_le_sub hx le_rfl))
  have hright (x) (hx : (b + δ) ^ 2 ≤ x) : deriv J x = 0 :=
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y ↦ (h1 y).trans_eq (hhi x hx).symm)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := b ^ 2) (b := (b + δ) ^ 2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨J, deriv J, max M 0, fun x ↦ (hJ.differentiable one_ne_zero x).hasDerivAt, hf, ?_,
    fun x ↦ (abs_of_nonneg (h0 x)).le.trans (h1 x), fun _ ↦ hmono.deriv_nonneg, hright, hlo, hhi,
    fun x ↦ triangle_bounds hJ.continuous h0 h1 hb.le (by positivity) (abs_nonneg x) hlo hhi⟩
  intro x
  rcases le_total x (b ^ 2) with hx | hx
  · have hmin : IsLocalMin J x := Eventually.of_forall fun y ↦
      (hlo x hx).le.trans (h0 y)
    rw [hmin.deriv_eq_zero, abs_zero]
    exact le_max_right _ _
  rcases le_total x ((b + δ) ^ 2) with hy | hy
  · exact (hM x ⟨hx, hy⟩).trans (le_max_left _ _)
  · rw [hright x hy, abs_zero]
    exact le_max_right _ _

end Chaos.Core.Moments
