module

public import Chaos.Core.PhaseBoundary

@[expose] public section

/-!
# The scalar Gaussian boundary for the moment comparison

Differentiating the regularized phase twice produces a rational error term.
The scalar Gaussian integration by parts identity cancels that error.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Chaos.Core.Moments

noncomputable section

variable {e : ℝ}

/-- Gaussian average of the regularized phase. -/
def phi (e x : ℝ) : ℝ :=
  ∫ y, (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2 + e) ∂gaussianReal 0 1

/-- Boundary observable formed from the primitive of the phase. -/
def B (e x : ℝ) : ℝ := x * (∫ t in 0..x, phi e t) - phi e x

/-- The combination `h' - 2 h''` for `h(s) = s²/(s+e)`. -/
def kernel (e s : ℝ) : ℝ :=
  1 - e ^ 2 / (s + e) ^ 2 - 2 * (2 * e ^ 2 / (s + e) ^ 3)

/-- Gaussian average of the radial kernel. -/
def meanKernel (e x : ℝ) : ℝ :=
  ∫ y, kernel e (x ^ 2 + y ^ 2) ∂gaussianReal 0 1

private def phase (e x y : ℝ) := (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2 + e)

private def first (e x y : ℝ) :=
  2 * (x / (x ^ 2 + y ^ 2 + e)) * (1 - phase e x y)

def second (e x y : ℝ) :=
  (2 - 8 * (x ^ 2 / (x ^ 2 + y ^ 2 + e))) *
    (1 / (x ^ 2 + y ^ 2 + e)) * (1 - phase e x y)

private lemma phase_bound (he : 0 < e) (x y : ℝ) : |phase e x y| ≤ 1 := by
  rw [phase, abs_div, abs_of_pos (by positivity : 0 < x ^ 2 + y ^ 2 + e)]
  exact div_le_one_of_le₀ (abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg y]⟩)
    (by positivity)

private lemma linear_bound (he : 0 < e) {x s : ℝ} (hs : x ^ 2 + e ≤ s) :
    |x / s| ≤ 1 + 1 / e := by
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, add_mul, one_mul]
  have h : 1 ≤ 1 / e * s := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ he]
    linarith [sq_nonneg x]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

private lemma first_bound (he : 0 < e) (x y : ℝ) :
    |first e x y| ≤ 2 * (1 + 1 / e) * 2 := by
  rw [first, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (linear_bound he (by linarith [sq_nonneg y])) (by norm_num))
    (abs_le.mpr (by constructor <;> linarith [(abs_le.mp (phase_bound he x y)).1,
      (abs_le.mp (phase_bound he x y)).2])) (abs_nonneg _) (by positivity)

private lemma second_bound (he : 0 < e) (x y : ℝ) :
    |second e x y| ≤ 10 * (1 / e) * 2 := by
  have hp : 0 < x ^ 2 + y ^ 2 + e := by positivity
  have hx : x ^ 2 / (x ^ 2 + y ^ 2 + e) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [sq_nonneg y]) hp.le
  have hx' : 0 ≤ x ^ 2 / (x ^ 2 + y ^ 2 + e) := by positivity
  have ha := abs_le.mp (phase_bound he x y)
  rw [second, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (x ^ 2 + y ^ 2 + e))]
  exact mul_le_mul (mul_le_mul (abs_le.mpr (by constructor <;> linarith))
    (one_div_le_one_div_of_le he (by linarith [sq_nonneg x, sq_nonneg y]))
    (by positivity) (by norm_num)) (abs_le.mpr (by constructor <;> linarith))
    (abs_nonneg _) (by positivity)

lemma abs_kernel_le (he : 0 < e) {s : ℝ} (hs : 0 ≤ s) :
    |kernel e s| ≤ 1 + 4 / e := by
  have h : 0 < s + e := by positivity
  have ha : e ^ 2 / (s + e) ^ 2 ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hb : 2 * (2 * e ^ 2 / (s + e) ^ 3) ≤ 4 / e := by
    field_simp
    have ht := pow_le_pow_left₀ he.le (show e ≤ s + e by linarith) 3
    linarith
  unfold kernel
  apply abs_le.mpr
  constructor
  · linarith
  · linarith [show 0 ≤ e ^ 2 / (s + e) ^ 2 by positivity,
      show 0 ≤ 2 * e ^ 2 / (s + e) ^ 3 by positivity, show 0 ≤ 4 / e by positivity]

private lemma int_of_bound {f : ℝ → ℝ} {M : ℝ}
    (hc : Continuous f) (hb : ∀ y, |f y| ≤ M) :
    Integrable f (gaussianReal 0 1) :=
  (integrable_const M).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)

private lemma diff_average {f g : ℝ → ℝ → ℝ} {M : ℝ}
    (hi : ∀ x, Integrable (f x) (gaussianReal 0 1))
    (hg : ∀ x, Continuous (g x)) (hb : ∀ x y, |g x y| ≤ M)
    (hd : ∀ x y, HasDerivAt (fun t ↦ f t y) (g x y) x) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y, f t y ∂gaussianReal 0 1)
      (∫ y, g x y ∂gaussianReal 0 1) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (s := Set.univ) (bound := fun _ ↦ M) univ_mem
    (Eventually.of_forall fun t ↦ (hi t).aestronglyMeasurable) (hi x)
    (hg x).aestronglyMeasurable (Eventually.of_forall fun y t _ ↦ hb t y)
    (integrable_const M) (Eventually.of_forall fun y t _ ↦ hd t y)).2

private lemma int_phase (he : 0 < e) (x : ℝ) :
    Integrable (phase e x) (gaussianReal 0 1) :=
  int_of_bound (by unfold phase; fun_prop (disch := intros; positivity)) (phase_bound he x)

private lemma cont_first (he : 0 < e) (x : ℝ) : Continuous (first e x) := by
  unfold first phase
  fun_prop (disch := intros; positivity)

private lemma int_first (he : 0 < e) (x : ℝ) :
    Integrable (first e x) (gaussianReal 0 1) :=
  int_of_bound (cont_first he x) (first_bound he x)

lemma cont_second (he : 0 < e) (x : ℝ) : Continuous (second e x) := by
  unfold second phase
  fun_prop (disch := intros; positivity)

lemma int_second (he : 0 < e) (x : ℝ) :
    Integrable (second e x) (gaussianReal 0 1) :=
  int_of_bound (cont_second he x) (second_bound he x)

lemma integrable_kernel (he : 0 < e) (x : ℝ) :
    Integrable (fun y ↦ kernel e (x ^ 2 + y ^ 2)) (gaussianReal 0 1) :=
  int_of_bound (by unfold kernel; fun_prop (disch := intros; positivity))
    (fun _ ↦ abs_kernel_le he (by positivity))

lemma continuous_meanKernel (he : 0 < e) : Continuous (meanKernel e) :=
  continuous_of_dominated (F := fun x y : ℝ ↦ kernel e (x ^ 2 + y ^ 2))
    (bound := fun _ ↦ 1 + 4 / e)
    (fun x ↦ (integrable_kernel he x).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ abs_kernel_le he (by positivity))
    (integrable_const _) (Eventually.of_forall fun _ ↦ by
      unfold kernel
      fun_prop (disch := intros; positivity))

private lemma diff_phase (he : 0 < e) (x y : ℝ) :
    HasDerivAt (fun t ↦ phase e t y) (first e x y) x := by
  have hp : 0 < x ^ 2 + y ^ 2 + e := by positivity
  have h := (hasDerivAt_id' x).pow 2
  convert (h.sub_const (y ^ 2)).div ((h.add_const (y ^ 2)).add_const e) hp.ne' using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold first phase
  field_simp
  ring

private lemma diff_first (he : 0 < e) (x y : ℝ) :
    HasDerivAt (fun t ↦ first e t y) (second e x y) x := by
  have hp : 0 < x ^ 2 + y ^ 2 + e := by positivity
  have h := (((hasDerivAt_id' x).pow 2).add_const (y ^ 2)).add_const e
  convert (((hasDerivAt_id' x).div h hp.ne').const_mul 2).mul
    ((diff_phase he x y).const_sub 1) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.div_apply]
  unfold second first phase
  field_simp
  ring

def slope (e x : ℝ) := ∫ y, first e x y ∂gaussianReal 0 1

lemma diff_phi (he : 0 < e) (x : ℝ) : HasDerivAt (phi e) (slope e x) x :=
  diff_average (int_phase he) (cont_first he) (first_bound he) (diff_phase he) x

lemma continuous_phi (he : 0 < e) : Continuous (phi e) :=
  continuous_iff_continuousAt.mpr fun x ↦ (diff_phi he x).continuousAt

lemma abs_phi_le_one (he : 0 < e) (x : ℝ) : |phi e x| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := phase e x)
    (C := 1) (Eventually.of_forall (phase_bound he x))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one, phase, phi] using h

lemma abs_slope_le (he : 0 < e) (x : ℝ) : |slope e x| ≤ 2 * (1 + 1 / e) * 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := first e x)
    (C := 2 * (1 + 1 / e) * 2) (Eventually.of_forall (first_bound he x))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one, slope] using h

lemma abs_deriv_slope_le (he : 0 < e) (x : ℝ) :
    |∫ y, second e x y ∂gaussianReal 0 1| ≤ 10 * (1 / e) * 2 := by
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := second e x)
    (C := 10 * (1 / e) * 2) (Eventually.of_forall (second_bound he x))
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

lemma diff_slope (he : 0 < e) (x : ℝ) :
    HasDerivAt (slope e) (∫ y, second e x y ∂gaussianReal 0 1) x :=
  diff_average (int_first he) (cont_second he) (second_bound he) (diff_first he) x

/-! ### Gaussian cancellation -/

private def correction (e x y : ℝ) :=
  -2 * (y / (x ^ 2 + y ^ 2 + e)) * ((2 * y ^ 2 + 3 * e) / (x ^ 2 + y ^ 2 + e))

private lemma correction_bound (he : 0 < e) (x y : ℝ) :
    |correction e x y| ≤ 2 * (1 + 1 / e) * 3 := by
  have hp : 0 < x ^ 2 + y ^ 2 + e := by positivity
  rw [correction, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : 0 < (2 * y ^ 2 + 3 * e) / (x ^ 2 + y ^ 2 + e))]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (linear_bound he (by linarith [sq_nonneg x])) (by norm_num))
    ((div_le_iff₀ hp).mpr (by linarith [sq_nonneg x, sq_nonneg y]))
    (by positivity) (by positivity)

private def remainder (e x y : ℝ) :=
  2 * phase e x y + x * first e x y - second e x y - 2 * kernel e (x ^ 2 + y ^ 2)

private lemma diff_correction (he : 0 < e) (x y : ℝ) :
    HasDerivAt (correction e x) (y * correction e x y - remainder e x y) y := by
  have hp : 0 < x ^ 2 + y ^ 2 + e := by positivity
  have h := (hasDerivAt_id' y).pow 2
  have hd := (h.const_add (x ^ 2)).add_const e
  convert (((hasDerivAt_id' y).div hd hp.ne').const_mul (-2)).mul
    (((h.const_mul 2).add_const (3 * e)).div hd hp.ne') using 1
  · rfl
  simp only [Pi.pow_apply, Pi.div_apply]
  unfold correction remainder second first phase kernel
  field_simp
  ring

lemma cancel (he : 0 < e) (x : ℝ) :
    2 * phi e x + x * slope e x - (∫ y, second e x y ∂gaussianReal 0 1) =
      2 * meanKernel e x := by
  have hc : Integrable (correction e x) (gaussianReal 0 1) :=
    int_of_bound (by unfold correction; fun_prop (disch := intros; positivity)) (correction_bound he x)
  have hy : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  have hyc : Integrable (fun y ↦ y * correction e x y) (gaussianReal 0 1) := by
    refine (hy.abs.mul_const (2 * (1 + 1 / e) * 3)).mono'
      (hy.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (correction_bound he x y) (abs_nonneg y)
  have h₀ := (int_phase he x).const_mul 2
  have h₁ := (int_first he x).const_mul x
  have h₂ := int_second he x
  have hk := (integrable_kernel he x).const_mul 2
  have h₀₁ : Integrable (fun y ↦ 2 * phase e x y + x * first e x y)
      (gaussianReal 0 1) := h₀.add h₁
  have h₀₁₂ : Integrable (fun y ↦ 2 * phase e x y + x * first e x y - second e x y)
      (gaussianReal 0 1) := h₀₁.sub h₂
  have hr : Integrable (remainder e x) (gaussianReal 0 1) := h₀₁₂.sub hk
  have h := stein_scalar (diff_correction he x) hc (hyc.sub hr) hyc
  rw [integral_sub hyc hr] at h
  have hz : (∫ y, remainder e x y ∂gaussianReal 0 1) = 0 := by linarith
  unfold remainder at hz
  rw [integral_sub h₀₁₂ hk, integral_sub h₀₁ h₂,
    integral_add h₀ h₁, integral_const_mul, integral_const_mul, integral_const_mul] at hz
  exact sub_eq_zero.mp hz

/-! ### Twice integrating the boundary curvature -/

private lemma diff_primitive (he : 0 < e) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ u in 0..t, phi e u) (phi e x) x := by
  have hc := continuous_phi he
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma diff_B (he : 0 < e) (x : ℝ) :
    HasDerivAt (B e) ((∫ t in 0..x, phi e t) + x * phi e x - slope e x) x := by
  unfold B
  simpa only [one_mul] using
    ((hasDerivAt_id' x).fun_mul (diff_primitive he x)).fun_sub (diff_phi he x)

/-- Twice differentiating the scalar boundary yields the averaged radial kernel. -/
theorem hasDerivAt_deriv_B (he : 0 < e) (x : ℝ) :
    HasDerivAt (deriv (B e)) (2 * meanKernel e x) x := by
  rw [show deriv (B e) = fun t ↦ (∫ u in 0..t, phi e u) + t * phi e t - slope e t
      from funext fun t ↦ (diff_B he t).deriv]
  convert ((diff_primitive he x).fun_add
    ((hasDerivAt_id' x).fun_mul (diff_phi he x))).fun_sub (diff_slope he x) using 1
  linarith [cancel he x]

lemma deriv_B_zero (he : 0 < e) : deriv (B e) 0 = 0 := by
  rw [(diff_B he 0).deriv]
  simp [slope, first]

private lemma B_abs (e x : ℝ) : B e |x| = B e x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have hp (t : ℝ) : phi e (-t) = phi e t := by simp [phi]
  have hu := intervalIntegral.integral_comp_neg (a := 0) (b := x) (phi e)
  simp only [hp, neg_zero] at hu
  rw [B, B, hp, intervalIntegral.integral_symm (-x) 0, ← hu]
  ring

/-- Recover the even boundary from its value at zero and the radial kernel. -/
theorem B_eq_integral (he : 0 < e) (x : ℝ) :
    B e x = B e 0 + 2 * ∫ t in 0..|x|, (|x| - t) * meanKernel e t := by
  have hd : Continuous (deriv (B e)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_deriv_B he t).continuousAt
  have hB (t : ℝ) : HasDerivAt (B e) (deriv (B e) t) t :=
    (diff_B he t).differentiableAt.hasDerivAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := |x|) (u := fun t ↦ |x| - t) (u' := fun _ ↦ -1)
    (v := deriv (B e)) (v' := fun t ↦ 2 * meanKernel e t)
    (fun t _ ↦ (hasDerivAt_id' t).const_sub |x|)
    (fun t _ ↦ hasDerivAt_deriv_B he t) intervalIntegrable_const
    ((continuous_const.mul (continuous_meanKernel he)).intervalIntegrable _ _)
  simp only [sub_self, zero_mul, deriv_B_zero he, mul_zero, sub_zero, neg_one_mul,
    intervalIntegral.integral_neg, zero_sub, neg_neg] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hB t)
    (hd.intervalIntegrable _ _), B_abs] at h
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm 2 (|x| - _) (meanKernel e _)]
  linarith

end

end Chaos.Core.Moments
