module

public import Chaos.Core.Stein

@[expose] public section

/-!
# Real boundary of the Gaussian phase interpolation

Two complementary arctangents turn the real boundary value into an
absolute moment. No differentiation of a singular integral is needed.

Agent-ID: codex-8b2f · #1198
-/

open MeasureTheory ProbabilityTheory MvPolynomial Filter
open scoped NNReal Topology

namespace Chaos.Core
noncomputable section

private def angle (a x : ℝ) := a * Real.arctan (x / a)
private def weight (a x : ℝ) := a ^ 2 / (x ^ 2 + a ^ 2)

private lemma angle_le (a x : ℝ) : |angle a x| ≤ |a| * (Real.pi / 2) := by
  rw [angle, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)

private lemma weight_le (a x : ℝ) : |weight a x| ≤ 1 := by
  unfold weight
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)

private lemma angle_test (a : ℝ) :
    PolyBoundC1 (angle a) (weight a) (1 + |a| * (Real.pi / 2)) 0 where
  deriv x := by
    by_cases ha : a = 0
    · subst a
      unfold angle weight
      simpa using (hasDerivAt_const x (0 : ℝ))
    have h := (((hasDerivAt_id' x).div_const a).arctan).const_mul a
    unfold angle weight
    convert h using 1
    have hp : 0 < x ^ 2 + a ^ 2 := by positivity
    field_simp
    ring
  nonneg := by positivity
  bound x := by
    simp only [mul_zero, pow_zero]
    linarith [angle_le a x, show 0 ≤ |a| * (Real.pi / 2) by positivity]
  bound' x := by
    simp only [mul_zero, pow_zero]
    linarith [weight_le a x, show 0 ≤ |a| * (Real.pi / 2) by positivity]

private lemma angle_sum (x g : ℝ) :
    x * angle g x + g * angle x g = Real.pi / 2 * |x| * |g| := by
  unfold angle
  rw [mul_assoc (Real.pi / 2), ← abs_mul, show g / x = (x / g)⁻¹ by rw [inv_div]]
  have he : x / g = x * g / g ^ 2 := by
    by_cases hg : g = 0
    · simp [hg]
    field_simp
  rcases lt_trichotomy (x * g) 0 with h | h | h
  · have hg : g ≠ 0 := right_ne_zero_of_mul (ne_of_lt h)
    rw [abs_of_neg h, Real.arctan_inv_of_neg (show x / g < 0 by
      rw [he]; exact div_neg_of_neg_of_pos h (by positivity))]
    ring
  · rcases mul_eq_zero.mp h with rfl | rfl <;> simp
  · have hg : g ≠ 0 := right_ne_zero_of_mul h.ne'
    rw [abs_of_pos h, Real.arctan_inv_of_pos (show 0 < x / g by
      rw [he]; exact div_pos h (by positivity))]
    ring

private lemma abs_mean_gauss : (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = Real.sqrt (2 / Real.pi) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num,
    show ((1 + 1) / 2 : ℝ) = 1 by norm_num, Real.rpow_neg_one, Real.Gamma_one] at h
  simp only [Real.rpow_one, Real.rpow_two] at h
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ x : ℝ, |x| * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, sq_abs]
      rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
      ring
    _ = _ := by
      rw [integral_comp_abs (f := fun x : ℝ ↦ x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)), h]
      norm_num
      field_simp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma normal_id : Integrable (fun g : ℝ ↦ g) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)

private lemma scalar_angle (x : ℝ) :
    Integrable (fun g ↦ g * angle x g - weight x g) (gaussianReal 0 1) ∧
    (∫ g, g * angle x g - weight x g ∂gaussianReal 0 1) = 0 := by
  have ha : Integrable (angle x) (gaussianReal 0 1) := by
    refine (integrable_const (|x| * (Real.pi / 2))).mono' ?_ (Eventually.of_forall (angle_le x))
    exact (continuous_iff_continuousAt.mpr fun t ↦
      ((angle_test x).deriv t).continuousAt).aestronglyMeasurable
  have hw : Integrable (weight x) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall (weight_le x))
    unfold weight
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have hi : Integrable (fun g ↦ g * angle x g) (gaussianReal 0 1) := by
    refine (normal_id.abs.mul_const (|x| * (Real.pi / 2))).mono'
      (normal_id.aestronglyMeasurable.mul ha.aestronglyMeasurable) (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (angle_le x g) (abs_nonneg g)
  exact ⟨hi.sub hw, by rw [integral_sub hi hw, stein_scalar (angle_test x).deriv ha hw hi, sub_self]⟩

private def bracket (a k x g : ℝ) := a * weight g x - k * x * angle g x

private lemma bracket_bound (a k x g : ℝ) :
    |bracket a k x g| ≤ |a| * 1 + (|k| * |x|) * (|g| * (Real.pi / 2)) := by
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_mul k x]
  exact add_le_add (mul_le_mul_of_nonneg_left (weight_le g x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (angle_le g x) (by positivity))

private lemma bracket_integrable (a k x : ℝ) :
    Integrable (bracket a k x) (gaussianReal 0 1) := by
  refine ((integrable_const (|a| * 1)).add
    ((normal_id.abs.mul_const (Real.pi / 2)).const_mul (|k| * |x|))).mono' ?_
      (Eventually.of_forall fun g ↦ bracket_bound a k x g)
  unfold bracket weight angle
  exact (by fun_prop : Measurable _).aestronglyMeasurable

private lemma boundary_at (a k x : ℝ) :
    (∫ g, (a - k) * ((x ^ 2 - g ^ 2) / (x ^ 2 + g ^ 2)) ∂gaussianReal 0 1) =
      a + k - 2 * k / Real.sqrt (2 / Real.pi) * |x| -
        2 * ∫ g, bracket a k x g ∂gaussianReal 0 1 := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hn : ∀ᵐ g : ℝ ∂gaussianReal 0 1, g ≠ 0 := by
    rw [ae_iff]
    simp
  have hs := scalar_angle x
  have h0 := integrable_const (μ := gaussianReal 0 1) (a + k)
  have h1 := normal_id.abs.const_mul (2 * k * (Real.pi / 2) * |x|)
  have h2 := hs.1.const_mul (2 * k)
  have h3 := (bracket_integrable a k x).const_mul 2
  calc
    _ = ∫ g, (a + k - 2 * k * (Real.pi / 2) * |x| * |g| +
        2 * k * (g * angle x g - weight x g) -
        2 * bracket a k x g) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (hn.mono fun g hg ↦ ?_)
      have hp : 0 < x ^ 2 + g ^ 2 := by positivity
      dsimp only
      rw [show 2 * k * (Real.pi / 2) * |x| * |g| =
        2 * k * (x * angle g x + g * angle x g) by rw [angle_sum]; ring]
      unfold bracket weight
      rw [add_comm (g ^ 2) (x ^ 2)]
      field_simp
      ring
    _ = _ := by
      rw [integral_sub ((h0.sub' h1).fun_add h2) h3, integral_add (h0.sub' h1) h2, integral_sub h0 h1,
        integral_const, probReal_univ, one_smul, integral_const_mul, abs_mean_gauss,
        integral_const_mul, hs.2, integral_const_mul]
      have h : Real.pi / 2 * Real.sqrt (2 / Real.pi) = (Real.sqrt (2 / Real.pi))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
        field_simp
      rw [div_eq_mul_inv (2 * k) (Real.sqrt _), ← h]
      ring

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

private lemma bracket_prod (F : MvPolynomial (Fin n) ℝ) (k : ℝ) :
    Integrable (Function.uncurry fun x g ↦ bracket (eval x (gam F F)) k (eval x F) g)
      ((stdGaussian n).prod (gaussianReal 0 1)) := by
  have hA := (integrable_eval (gam F F)).abs.mul_prod
    (integrable_const (μ := gaussianReal 0 1) (1 : ℝ))
  have hB := ((integrable_eval F).abs.const_mul |k|).mul_prod
    (normal_id.abs.mul_const (Real.pi / 2))
  refine (hA.add hB).mono' ?_ (Eventually.of_forall fun p ↦ bracket_bound _ _ _ _)
  have hf := (MvPolynomial.continuous_eval F).measurable
  have ha := (MvPolynomial.continuous_eval (gam F F)).measurable
  unfold Function.uncurry bracket weight angle
  apply Measurable.aestronglyMeasurable
  fun_prop

/-- The expected real phase at the degenerate Gaussian boundary.
The inner variable is a fresh standard normal, independent of the chaos. -/
def phaseBoundary (d : ℕ) (F : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∫ x, ∫ g, (eval x (gam F F) - (d : ℝ)) *
    ((eval x F ^ 2 - g ^ 2) / (eval x F ^ 2 + g ^ 2)) ∂gaussianReal 0 1 ∂stdGaussian n

/-- Two arctangent Stein identities evaluate the boundary exactly in every order. -/
theorem WienerChaos.phaseBoundary_eq (hF : WienerChaos d F) (hv : gaussE n (F ^ 2) = 1) :
    phaseBoundary d F = 2 * (d : ℝ) *
      (1 - (∫ x, |eval x F| ∂stdGaussian n) / Real.sqrt (2 / Real.pi)) := by
  let K := fun x g ↦ bracket (eval x (gam F F)) (d : ℝ) (eval x F) g
  have hK : Integrable (Function.uncurry K) ((stdGaussian n).prod (gaussianReal 0 1)) :=
    bracket_prod F d
  have hzero (g : ℝ) : (∫ x, K x g ∂stdGaussian n) = 0 := by
    have hz : gam F 1 = 0 := by simp [gam]
    simpa only [K, bracket, hz, map_one, map_zero, mul_one, zero_mul, add_zero] using
      (angle_test g).chaos_stein_F hF.eig 1
  have hk : (∫ x, ∫ g, K x g ∂gaussianReal 0 1 ∂stdGaussian n) = 0 := by
    rw [integral_integral_swap hK]
    simp_rw [hzero, integral_zero]
  have hi : Integrable (fun x ↦ 2 * ∫ g, K x g ∂gaussianReal 0 1) (stdGaussian n) :=
    hK.integral_prod_left.const_mul 2
  have hA := integrable_eval (gam F F)
  have hB := integrable_const (μ := stdGaussian n) (d : ℝ)
  have hC := (integrable_eval F).abs.const_mul (2 * (d : ℝ) / Real.sqrt (2 / Real.pi))
  unfold phaseBoundary
  simp_rw [boundary_at]
  rw [integral_sub ((hA.fun_add hB).sub' hC) hi, integral_sub (hA.fun_add hB) hC,
    integral_add hA hB, ← gaussE_apply, hF.gamma_mean hv, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, hk]
  ring

/-- Regularized real phase in product-measure form, matching the real part
of the interpolation at its endpoint. -/
def phaseRegularized (d : ℕ) (F : MvPolynomial (Fin n) ℝ) (ε : ℝ) : ℝ :=
  ∫ p : (Fin n → ℝ) × ℝ, (eval p.1 (gam F F) - (d : ℝ)) *
    ((eval p.1 F ^ 2 - p.2 ^ 2) / (eval p.1 F ^ 2 + p.2 ^ 2 + ε))
      ∂(stdGaussian n).prod (gaussianReal 0 1)

/-- The regularized phase converges to the exact relative absolute-moment
deficit times twice the degree. This statement makes no sign assumption. -/
theorem WienerChaos.tendsto_phaseRegularized (hF : WienerChaos d F)
    (hv : gaussE n (F ^ 2) = 1) :
    Tendsto (phaseRegularized d F) (𝓝[>] 0)
      (𝓝 (2 * (d : ℝ) * (1 - (∫ x, |eval x F| ∂stdGaussian n) / Real.sqrt (2 / Real.pi)))) := by
  let μ := (stdGaussian n).prod (gaussianReal 0 1)
  let f := fun (ε : ℝ) (p : (Fin n → ℝ) × ℝ) ↦ (eval p.1 (gam F F) - (d : ℝ)) *
    ((eval p.1 F ^ 2 - p.2 ^ 2) / (eval p.1 F ^ 2 + p.2 ^ 2 + ε))
  let B := fun p : (Fin n → ℝ) × ℝ ↦ |eval p.1 (gam F F) - (d : ℝ)| * 1
  have hB : Integrable B μ :=
    ((integrable_eval (gam F F)).sub' (integrable_const (d : ℝ))).abs.mul_prod
      (integrable_const (1 : ℝ))
  have hm (ε : ℝ) : AEStronglyMeasurable (f ε) μ := by
    have hf := (MvPolynomial.continuous_eval F).measurable
    have ha := (MvPolynomial.continuous_eval (gam F F)).measurable
    unfold f
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hb (ε : ℝ) (he : 0 ≤ ε) (p : (Fin n → ℝ) × ℝ) : ‖f ε p‖ ≤ B p := by
    dsimp only [f, B]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg
      (show 0 ≤ eval p.1 F ^ 2 + p.2 ^ 2 + ε by positivity)]
    refine mul_le_mul_of_nonneg_left (div_le_one_of_le₀ ?_ (by positivity)) (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [sq_nonneg (eval p.1 F)], by linarith [sq_nonneg p.2]⟩
  have hi : Integrable (f 0) μ := hB.mono' (hm 0) (Eventually.of_forall (hb 0 le_rfl))
  have heq : (∫ p, f 0 p ∂μ) = phaseBoundary d F := by
    rw [integral_prod _ hi]
    simp only [f, add_zero, phaseBoundary]
  rw [← hF.phaseBoundary_eq hv, ← heq]
  refine tendsto_integral_filter_of_dominated_convergence (F := f) B
    (Eventually.of_forall hm) ?_ hB (Eventually.of_forall fun p ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall (hb ε hε.le)
  · dsimp only [f]
    by_cases h : eval p.1 F ^ 2 + p.2 ^ 2 = 0
    · have h' : eval p.1 F ^ 2 - p.2 ^ 2 = 0 := by
        linarith [sq_nonneg (eval p.1 F), sq_nonneg p.2]
      simp only [h', zero_div, mul_zero]
      exact tendsto_const_nhds
    · exact tendsto_const_nhds.mul (tendsto_const_nhds.div
        (tendsto_const_nhds.add nhdsWithin_le_nhds) (by rwa [add_zero]))

end
end Chaos.Core
