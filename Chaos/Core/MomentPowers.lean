module

public import Mathlib

@[expose] public section

/-!
# Power moments from squared excesses

Integrate squared excesses against the weight `b ^ (p - 3)`. For `1 < p < 2`,
subtract the excess from the square first to make the integral converge at zero.
After a dilation both integrals are positive multiples of the absolute power.
For strict comparisons it suffices to have strict excess comparison near zero.

Agent-ID: codex-4db8 · #1216
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Chaos.Core.Moments

variable {p x b : ℝ}

private def powerKernel (p x b : ℝ) : ℝ :=
  b ^ (p - 3) * (if p < 2 then x ^ 2 - max (x - b) 0 ^ 2 else max (x - b) 0 ^ 2)

private lemma powerKernel_nonneg (p : ℝ) (hx : 0 ≤ x) (hb : 0 < b) : 0 ≤ powerKernel p x b := by
  have hm : max (x - b) 0 ≤ x := max_le (by linarith) hx
  unfold powerKernel
  refine mul_nonneg (Real.rpow_nonneg hb.le _) ?_
  split
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) hm _)
  · exact sq_nonneg _

private lemma powerKernel_zero (p : ℝ) (hb : 0 < b) : powerKernel p 0 b = 0 := by
  simp [powerKernel, max_eq_right (neg_nonpos.mpr hb.le)]

private lemma powerKernel_one_integrable (hp : 1 < p) (hp₂ : p ≠ 2) :
    IntegrableOn (powerKernel p 1) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have hm : Measurable (powerKernel p 1) := by unfold powerKernel; split <;> fun_prop
    rcases lt_or_gt_of_ne hp₂ with h | h
    · have hsmall : IntegrableOn (fun b : ℝ ↦ b ^ (p - 2)) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
      refine (hsmall.const_mul 2).mono' hm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun b hb ↦ ?_)
      rw [Real.norm_of_nonneg (powerKernel_nonneg _ zero_le_one hb.1)]
      simp only [powerKernel, ite_eq_left h, max_eq_left (sub_nonneg.mpr hb.2.le)]
      calc
        _ ≤ b ^ (p - 3) * (2 * b) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg b]) (Real.rpow_nonneg hb.1.le _)
        _ = 2 * b ^ (p - 2) := by
          rw [show p - 2 = p - 3 + 1 by ring, Real.rpow_add_one hb.1.ne']
          ring
    · have hsmall : IntegrableOn (fun b : ℝ ↦ b ^ (p - 3)) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
      refine hsmall.mono' hm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun b hb ↦ ?_)
      rw [Real.norm_of_nonneg (powerKernel_nonneg _ zero_le_one hb.1)]
      simp only [powerKernel, ite_eq_right h.not_gt, max_eq_left (sub_nonneg.mpr hb.2.le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hb.1.le _)
        (pow_le_one₀ (sub_nonneg.mpr hb.2.le) (sub_le_self _ hb.1.le))
  · rcases lt_or_gt_of_ne hp₂ with h | h
    · refine (integrableOn_Ioi_rpow_of_lt (a := p - 3) (by linarith) zero_lt_one).congr_fun
        (fun b hb ↦ ?_) measurableSet_Ioi
      simp [powerKernel, h, max_eq_right (sub_nonpos.mpr (mem_Ioi.mp hb).le)]
    · refine (integrableOn_zero (ε' := ℝ)).congr_fun (fun b hb ↦ ?_) measurableSet_Ioi
      simp [powerKernel, h.not_gt, max_eq_right (sub_nonpos.mpr (mem_Ioi.mp hb).le)]

private def factor (p : ℝ) : ℝ := ∫ b in Ioi (0 : ℝ), powerKernel p 1 b

private lemma positive_near_zero {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (h : ∀ b : ℝ, 0 < b → 0 ≤ f b) (hnear : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < f b) :
    0 < ∫ b in Ioi (0 : ℝ), f b := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi h) hi).mpr
  obtain ⟨a, ha, hpos⟩ := (nhdsGT_basis _).eventually_iff.mp hnear
  have hs : Ioo (0 : ℝ) a ⊆ Function.support f := fun _ hb ↦ (hpos hb).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr ha

private lemma factor_pos (hp : 1 < p) (hp₂ : p ≠ 2) : 0 < factor p := by
  refine positive_near_zero (powerKernel_one_integrable hp hp₂) (fun _ hb ↦
    powerKernel_nonneg p zero_le_one hb) ?_
  refine (nhdsGT_basis _).eventually_iff.mpr ⟨1, zero_lt_one, ?_⟩
  rintro b ⟨hb₁, hb₂⟩
  unfold powerKernel
  rw [max_eq_left (sub_nonneg.mpr hb₂.le)]
  refine mul_pos (Real.rpow_pos_of_pos hb₁ _) ?_
  split <;> nlinarith

private lemma powerKernel_scale (p : ℝ) (hx : 0 < x) (hb : 0 < b) :
    x * powerKernel p x (x * b) = x ^ p * powerKernel p 1 b := by
  have hmax : max (x - x * b) 0 = x * max (1 - b) 0 := by
    rw [mul_max_of_nonneg _ _ hx.le, mul_sub, mul_one, mul_zero]
  have hpow : x ^ p = x ^ (p - 3) * x ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num
  unfold powerKernel
  rw [hmax, Real.mul_rpow hx.le hb.le, hpow]
  split <;> ring

private lemma integral_powerKernel (hp : 1 < p) (hx : 0 ≤ x) :
    (∫ b in Ioi (0 : ℝ), powerKernel p x b) = x ^ p * factor p := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
    exact integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      fun _ hb ↦ powerKernel_zero p hb)
  · have hscale := integral_comp_mul_left_Ioi' (powerKernel p x) 0 hx
    rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hscale
    rw [← hscale, factor, ← integral_const_mul]
    exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      fun _ hb ↦ powerKernel_scale p hx hb)

private lemma integrable_powerKernel (hp : 1 < p) (hp₂ : p ≠ 2) (hx : 0 ≤ x) :
    IntegrableOn (powerKernel p x) (Ioi 0) := by
  rcases hx.eq_or_lt with rfl | hx
  · exact integrableOn_zero.congr_fun (fun _ hb ↦ (powerKernel_zero p hb).symm) measurableSet_Ioi
  · apply Integrable.of_integral_ne_zero
    rw [integral_powerKernel hp hx.le]
    exact (mul_pos (Real.rpow_pos_of_pos hx _) (factor_pos hp hp₂)).ne'

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → ℝ} {Y : Ξ → ℝ}

private def profile (p : ℝ) (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) : ℝ :=
  ∫ x, powerKernel p |X x| b ∂μ

private lemma powerKernel_measurable (p : ℝ) (mX : Measurable X) :
    Measurable (Function.uncurry (fun x b ↦ powerKernel p |X x| b)) := by
  by_cases h : p < 2 <;> simp only [powerKernel, h, ↓reduceIte] <;> fun_prop

private lemma profile_integral (hp : 1 < p) (hp₂ : p ≠ 2)
    (mX : Measurable X) (iX : Integrable (fun x ↦ |X x| ^ p) μ) :
    IntegrableOn (profile p μ X) (Ioi 0) ∧
    (∫ b in Ioi (0 : ℝ), profile p μ X b) = (∫ x, |X x| ^ p ∂μ) * factor p := by
  have hi : Integrable (Function.uncurry (fun x b ↦ powerKernel p |X x| b))
      (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff (powerKernel_measurable p mX).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun x ↦ (integrable_powerKernel hp hp₂ (abs_nonneg (X x))).integrable
    · refine (iX.mul_const (factor p)).congr (Eventually.of_forall fun x ↦ ?_)
      change |X x| ^ p * factor p = ∫ b in Ioi (0 : ℝ), ‖powerKernel p |X x| b‖
      rw [← integral_powerKernel hp (abs_nonneg (X x))]
      exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun _ hb ↦ (Real.norm_of_nonneg (powerKernel_nonneg p (abs_nonneg _) hb)).symm)
  refine ⟨hi.integral_prod_right, ?_⟩
  unfold profile
  rw [← integral_integral_swap hi, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ integral_powerKernel hp (abs_nonneg (X x)))

private lemma compare_profiles (hp : 1 < p) (hp₂ : p ≠ 2)
    (mX : Measurable X) (mY : Measurable Y)
    (iX : Integrable (fun x ↦ |X x| ^ p) μ) (iY : Integrable (fun y ↦ |Y y| ^ p) ν)
    (h : ∀ b : ℝ, 0 < b → profile p μ X b ≤ profile p ν Y b) :
    (∫ x, |X x| ^ p ∂μ) ≤ (∫ y, |Y y| ^ p ∂ν) ∧
    ((∀ᶠ b in 𝓝[>] (0 : ℝ), profile p μ X b < profile p ν Y b) →
      (∫ x, |X x| ^ p ∂μ) < ∫ y, |Y y| ^ p ∂ν) := by
  obtain ⟨ix, ex⟩ := profile_integral hp hp₂ mX iX
  obtain ⟨iy, ey⟩ := profile_integral hp hp₂ mY iY
  constructor
  · apply le_of_mul_le_mul_right _ (factor_pos hp hp₂)
    rw [← ex, ← ey]
    exact integral_mono_ae ix iy (ae_restrict_of_forall_mem measurableSet_Ioi h)
  · intro hs
    apply lt_of_mul_lt_mul_right _ (factor_pos hp hp₂).le
    rw [← ex, ← ey, ← sub_pos, ← integral_sub iy ix]
    exact positive_near_zero (iy.integrable.sub ix) (fun b hb ↦ sub_nonneg.mpr (h b hb))
      (hs.mono fun _ hb ↦ sub_pos.mpr hb)

omit [IsProbabilityMeasure μ] in
private lemma excess_integrable (mX : Measurable X)
    (sX : Integrable (fun x ↦ X x ^ 2) μ) (hb : 0 < b) :
    Integrable (fun x ↦ max (|X x| - b) 0 ^ 2) μ := by
  refine sX.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X x)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hb.le) (abs_nonneg _)) _

omit [IsProbabilityMeasure μ] in
private lemma profile_below (hp : p < 2) (mX : Measurable X)
    (sX : Integrable (fun x ↦ X x ^ 2) μ) (hb : 0 < b) :
    profile p μ X b = b ^ (p - 3) *
      ((∫ x, X x ^ 2 ∂μ) - ∫ x, max (|X x| - b) 0 ^ 2 ∂μ) := by
  simp only [profile, powerKernel, ite_eq_left hp, sq_abs]
  rw [integral_const_mul, integral_sub sX (excess_integrable mX sX hb)]

omit [IsProbabilityMeasure μ] in
private lemma profile_above (hp : 2 < p) (μ : Measure Ω) (X : Ω → ℝ) (b : ℝ) :
    profile p μ X b = b ^ (p - 3) * ∫ x, max (|X x| - b) 0 ^ 2 ∂μ := by
  simp only [profile, powerKernel, ite_eq_right hp.not_gt, integral_const_mul]

section Below

variable (hp : 1 < p) (hp₂ : p < 2) (mX : Measurable X) (mY : Measurable Y)
  (sX : Integrable (fun x ↦ X x ^ 2) μ) (sY : Integrable (fun y ↦ Y y ^ 2) ν)
  (iX : Integrable (fun x ↦ |X x| ^ p) μ) (iY : Integrable (fun y ↦ |Y y| ^ p) ν)
  (hs : (∫ x, X x ^ 2 ∂μ) = ∫ y, Y y ^ 2 ∂ν)
  (h : ∀ b : ℝ, 0 < b → (∫ y, max (|Y y| - b) 0 ^ 2 ∂ν) ≤ ∫ x, max (|X x| - b) 0 ^ 2 ∂μ)

include hp hp₂ mX mY sX sY iX iY hs h

private lemma compare_below :
    (∫ x, |X x| ^ p ∂μ) ≤ (∫ y, |Y y| ^ p ∂ν) ∧
    ((∀ᶠ b in 𝓝[>] (0 : ℝ), profile p μ X b < profile p ν Y b) →
      (∫ x, |X x| ^ p ∂μ) < ∫ y, |Y y| ^ p ∂ν) := by
  refine compare_profiles hp hp₂.ne mX mY iX iY fun b hb ↦ ?_
  rw [profile_below hp₂ mX sX hb, profile_below hp₂ mY sY hb, hs]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (h b hb) _) (Real.rpow_nonneg hb.le _)

/-- At fixed second moment, larger squared excesses give smaller absolute
moments of every real order strictly between one and two. -/
theorem moment_le_of_squared_excess :
    (∫ x, |X x| ^ p ∂μ) ≤ ∫ y, |Y y| ^ p ∂ν :=
  (compare_below hp hp₂ mX mY sX sY iX iY hs h).1

/-- Below two, strict comparison of squared excesses near zero suffices for
strict comparison of absolute moments. -/
theorem moment_lt_of_squared_excess
    (hnear : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      (∫ y, max (|Y y| - b) 0 ^ 2 ∂ν) < ∫ x, max (|X x| - b) 0 ^ 2 ∂μ) :
    (∫ x, |X x| ^ p ∂μ) < ∫ y, |Y y| ^ p ∂ν := by
  apply (compare_below hp hp₂ mX mY sX sY iX iY hs h).2
  filter_upwards [self_mem_nhdsWithin, hnear] with b hb he
  rw [profile_below hp₂ mX sX hb, profile_below hp₂ mY sY hb, hs]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left he _) (Real.rpow_pos_of_pos hb _)

end Below

section Above

variable (hp : 2 < p) (mX : Measurable X) (mY : Measurable Y)
  (iX : Integrable (fun x ↦ |X x| ^ p) μ) (iY : Integrable (fun y ↦ |Y y| ^ p) ν)
  (h : ∀ b : ℝ, 0 < b → (∫ y, max (|Y y| - b) 0 ^ 2 ∂ν) ≤ ∫ x, max (|X x| - b) 0 ^ 2 ∂μ)

include hp mX mY iX iY h

private lemma compare_above :
    (∫ y, |Y y| ^ p ∂ν) ≤ (∫ x, |X x| ^ p ∂μ) ∧
    ((∀ᶠ b in 𝓝[>] (0 : ℝ), profile p ν Y b < profile p μ X b) →
      (∫ y, |Y y| ^ p ∂ν) < ∫ x, |X x| ^ p ∂μ) := by
  refine compare_profiles (by linarith : 1 < p) hp.ne' mY mX iY iX fun b hb ↦ ?_
  rw [profile_above hp, profile_above hp]
  exact mul_le_mul_of_nonneg_left (h b hb) (Real.rpow_nonneg hb.le _)

/-- Larger squared excesses give larger absolute moments of every real
order above two. No separate second-moment assumption is necessary. -/
theorem moment_ge_of_squared_excess :
    (∫ y, |Y y| ^ p ∂ν) ≤ ∫ x, |X x| ^ p ∂μ :=
  (compare_above hp mX mY iX iY h).1

/-- Above two, strict comparison of squared excesses near zero suffices for
strict comparison of absolute moments. -/
theorem moment_gt_of_squared_excess
    (hnear : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      (∫ y, max (|Y y| - b) 0 ^ 2 ∂ν) < ∫ x, max (|X x| - b) 0 ^ 2 ∂μ) :
    (∫ y, |Y y| ^ p ∂ν) < ∫ x, |X x| ^ p ∂μ := by
  apply (compare_above hp mX mY iX iY h).2
  filter_upwards [self_mem_nhdsWithin, hnear] with b hb he
  rw [profile_above hp, profile_above hp]
  exact mul_lt_mul_of_pos_left he (Real.rpow_pos_of_pos hb _)

end Above

/-- Every nonnegative real absolute power is integrable if all the integer
powers are integrable. -/
theorem integrable_abs_rpow_of_nat (hp : 0 ≤ p) (mX : Measurable X)
    (hX : ∀ n : ℕ, Integrable (fun x ↦ X x ^ n) μ) :
    Integrable (fun x ↦ |X x| ^ p) μ := by
  obtain ⟨n, hn⟩ := exists_nat_gt p
  refine ((integrable_const (1 : ℝ)).add (hX n).abs).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  change |X x| ^ p ≤ 1 + |X x ^ n|
  rw [abs_pow]
  rcases le_total |X x| 1 with h | h
  · exact (Real.rpow_le_one (abs_nonneg _) h hp).trans (le_add_of_nonneg_right (by positivity))
  · rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le h hn.le).trans (le_add_of_nonneg_left zero_le_one)

private lemma excess_bounds (mX : Measurable X) (sX : Integrable (fun x ↦ X x ^ 2) μ)
    (hb : 0 < b) :
    (∫ x, X x ^ 2 ∂μ) - 2 * b * (∫ x, |X x| ∂μ) ≤
      (∫ x, max (|X x| - b) 0 ^ 2 ∂μ) ∧
    (∫ x, max (|X x| - b) 0 ^ 2 ∂μ) ≤
      (∫ x, X x ^ 2 ∂μ) - 2 * b * (∫ x, |X x| ∂μ) + b ^ 2 := by
  have iX : Integrable X μ :=
    ((memLp_two_iff_integrable_sq mX.aestronglyMeasurable).mpr sX).integrable (by norm_num)
  have he := excess_integrable mX sX hb
  have hlin := iX.abs.const_mul (2 * b)
  rw [← integral_const_mul, ← integral_sub sX hlin]
  constructor
  · refine integral_mono (sX.sub hlin) he fun x ↦ ?_
    change X x ^ 2 - 2 * b * |X x| ≤ max (|X x| - b) 0 ^ 2
    rw [← sq_abs (X x)]
    rcases le_total b |X x| with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      nlinarith [sq_nonneg b]
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith [abs_nonneg (X x)]
  · have hc : (∫ _ : Ω, b ^ 2 ∂μ) = b ^ 2 := by simp
    have isub : Integrable (fun x ↦ X x ^ 2 - 2 * b * |X x|) μ := sX.sub hlin
    rw [← hc, ← integral_add isub (integrable_const (b ^ 2))]
    refine integral_mono he ((sX.sub hlin).add (integrable_const _)) fun x ↦ ?_
    change max (|X x| - b) 0 ^ 2 ≤ X x ^ 2 - 2 * b * |X x| + b ^ 2
    rw [← sq_abs (X x)]
    rcases le_total b |X x| with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact le_of_eq (by ring)
    · rw [max_eq_right (sub_nonpos.mpr h)]
      nlinarith [sq_nonneg (|X x| - b)]

/-- A strict first-moment gap gives a strict squared-excess gap at all
sufficiently small positive thresholds when the second moments agree. -/
theorem squared_excess_lt_near_zero (mX : Measurable X) (mY : Measurable Y)
    (sX : Integrable (fun x ↦ X x ^ 2) μ) (sY : Integrable (fun y ↦ Y y ^ 2) ν)
    (hs : (∫ x, X x ^ 2 ∂μ) = ∫ y, Y y ^ 2 ∂ν)
    (hfirst : (∫ x, |X x| ∂μ) < ∫ y, |Y y| ∂ν) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), (∫ y, max (|Y y| - b) 0 ^ 2 ∂ν) <
      ∫ x, max (|X x| - b) 0 ^ 2 ∂μ := by
  have hgap := mul_pos (show (0 : ℝ) < 2 by norm_num) (sub_pos.mpr hfirst)
  refine (nhdsGT_basis _).eventually_iff.mpr ⟨_, hgap, fun b hb ↦ ?_⟩
  refine lt_of_le_of_lt (excess_bounds mY sY hb.1).2 ?_
  refine lt_of_lt_of_le ?_ (excess_bounds mX sX hb.1).1
  rw [hs]
  linarith [mul_lt_mul_of_pos_left hb.2 hb.1]

section AllPowers

variable (hp : 1 ≤ p) (hp₂ : p ≠ 2) (mX : Measurable X) (mY : Measurable Y)
  (hX : ∀ n : ℕ, Integrable (fun x ↦ X x ^ n) μ)
  (hY : ∀ n : ℕ, Integrable (fun y ↦ Y y ^ n) ν)
  (hs : (∫ x, X x ^ 2 ∂μ) = ∫ y, Y y ^ 2 ∂ν)
  (h : ∀ b : ℝ, 0 < b → (∫ y, max (|Y y| - b) 0 ^ 2 ∂ν) ≤ ∫ x, max (|X x| - b) 0 ^ 2 ∂μ)

include hp mX mY hX hY hs h

/-- At fixed second moment, squared-excess domination compares every
absolute moment from one onward. The direction changes at two. -/
theorem moment_compare :
    0 ≤ (p - 2) * ((∫ x, |X x| ^ p ∂μ) - ∫ y, |Y y| ^ p ∂ν) := by
  have iX := integrable_abs_rpow_of_nat (zero_le_one.trans hp) mX hX
  have iY := integrable_abs_rpow_of_nat (zero_le_one.trans hp) mY hY
  rcases lt_or_ge p 2 with hp₂ | hp₂
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp₂.le) (sub_nonpos.mpr ?_)
    rcases hp.eq_or_lt with rfl | hp
    · simp only [Real.rpow_one]
      by_contra! hrev
      obtain ⟨b, hbad, hb⟩ := ((squared_excess_lt_near_zero mY mX (hY 2) (hX 2) hs.symm
        hrev).and self_mem_nhdsWithin).exists
      exact (h b hb).not_gt hbad
    · exact moment_le_of_squared_excess hp hp₂ mX mY (hX 2) (hY 2) iX iY hs h
  · rcases hp₂.eq_or_lt with rfl | hp₂
    · simp
    · exact mul_nonneg (sub_nonneg.mpr hp₂.le)
        (sub_nonneg.mpr (moment_ge_of_squared_excess hp₂ mX mY iX iY h))

include hp₂ in
/-- A strict first-moment gap makes every comparison strict except at two. -/
theorem moment_compare_strict
    (hfirst : (∫ x, |X x| ∂μ) < ∫ y, |Y y| ∂ν) :
    0 < (p - 2) * ((∫ x, |X x| ^ p ∂μ) - ∫ y, |Y y| ^ p ∂ν) := by
  have hnear := squared_excess_lt_near_zero mX mY (hX 2) (hY 2) hs hfirst
  have iX := integrable_abs_rpow_of_nat (zero_le_one.trans hp) mX hX
  have iY := integrable_abs_rpow_of_nat (zero_le_one.trans hp) mY hY
  rcases lt_or_gt_of_ne hp₂ with hlt | hgt
  · refine mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr ?_)
    rcases hp.eq_or_lt with rfl | hp
    · simpa only [Real.rpow_one] using hfirst
    · exact moment_lt_of_squared_excess hp hlt mX mY (hX 2) (hY 2) iX iY hs h hnear
  · exact mul_pos (sub_pos.mpr hgt)
      (sub_pos.mpr (moment_gt_of_squared_excess hgt mX mY iX iY h hnear))

end AllPowers

end Chaos.Core.Moments
