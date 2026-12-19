module

public import Mathlib

@[expose] public section

/-!
# A planar Gaussian approximate identity

The kernel `2e²/(s+e)³` of the regularized phase, evaluated at the squared modulus
of a point of the plane, has total area π for every `e > 0`. Against an
independent Gaussian vector with nonzero coordinate variances it therefore
converges to π times the Gaussian density at the origin, and it never exceeds
π times the maximum of that density.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal

noncomputable section
namespace Chaos.Core.Density

/-- Second derivative in `s` of the regularized potential `s²/(s+e)`. -/
def bump (e s : ℝ) : ℝ := 2 * e ^ 2 / (s + e) ^ 3

/-- The kernel at unit regularization on the plane. -/
def profile (p : ℝ × ℝ) : ℝ := 2 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3

/-- A planar Gaussian average of the kernel: coordinates `u + a X` and `v + b Y`. -/
def planar (e u a v b : ℝ) : ℝ :=
  ∫ p, bump e ((u + a * p.1) ^ 2 + (v + b * p.2) ^ 2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)

lemma bump_nonneg {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : 0 ≤ bump e s := by
  unfold bump
  positivity

lemma bump_le {e s : ℝ} (he : 0 < e) (hs : 0 ≤ s) : bump e s ≤ 2 / e := by
  unfold bump
  rw [div_le_div_iff₀ (by positivity) he]
  have h : e ^ 3 ≤ (s + e) ^ 3 := pow_le_pow_left₀ he.le (by linarith) 3
  nlinarith

lemma measurable_bump (e : ℝ) : Measurable (bump e) := by
  unfold bump
  fun_prop

private lemma profile_pos (p : ℝ × ℝ) : 0 < profile p := by
  unfold profile
  positivity

private lemma continuous_profile : Continuous profile := by
  have h : Continuous (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3) := by fun_prop
  exact continuous_const.div h fun p ↦ (by positivity : (0 : ℝ) < (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3).ne'

private lemma profile_le (p : ℝ × ℝ) :
    profile p ≤ 2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
  unfold profile
  rw [← mul_inv, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hx := sq_nonneg p.1
  have hy := sq_nonneg p.2
  have hs : 1 ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := by linarith
  have h2 : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 := by
    nlinarith [mul_nonneg hx hy]
  have h3 : (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 ≤ (1 + p.1 ^ 2 + p.2 ^ 2) ^ 3 :=
    pow_le_pow_right₀ hs (by norm_num)
  linarith

lemma integrable_profile : Integrable profile := by
  have h := (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (2 : ℝ)
  rw [← Measure.volume_eq_prod] at h
  refine h.mono' continuous_profile.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (profile_pos p)]
  exact profile_le p

private lemma radial_integral : ∫ r in Ioi (0 : ℝ), r * (2 / (1 + r ^ 2) ^ 3) = 1 / 2 := by
  let g : ℝ → ℝ := fun r ↦ -(2 * (1 + r ^ 2) ^ 2)⁻¹
  have hd (r : ℝ) : HasDerivAt g (r * (2 / (1 + r ^ 2) ^ 3)) r := by
    have hp : 0 < 1 + r ^ 2 := by positivity
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * (1 + r ^ 2) ^ 2) (2 * (2 * (1 + r ^ 2) * (2 * r))) r := by
      have := (((hasDerivAt_id' r).pow 2).const_add 1).pow 2
      simpa [mul_comm, mul_left_comm, mul_assoc] using this.const_mul 2
    convert (h1.inv (by positivity)).neg using 1
    field_simp
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ 2 * (1 + r ^ 2) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop two_pos ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)))
    have h' := (tendsto_inv_atTop_zero.comp h).neg
    rw [neg_zero] at h'
    exact h'
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hd r) (fun r hr ↦ by
    have : 0 < r := hr
    positivity) hlim]
  simp [g]

/-- The kernel at unit regularization has area π. -/
lemma integral_profile : ∫ p, profile p = π := by
  rw [← integral_comp_polarCoord_symm]
  have hc : ∀ p ∈ polarCoord.target,
      p.1 • profile (polarCoord.symm p) = p.1 * (2 / (1 + p.1 ^ 2) ^ 3) * (1 : ℝ) := by
    intro p _
    simp only [polarCoord_symm_apply, profile, smul_eq_mul, mul_one]
    rw [mul_pow, mul_pow, add_assoc, ← mul_add, cos_sq_add_sin_sq, mul_one]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hc, polarCoord_target,
    Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul (fun r : ℝ ↦ r * (2 / (1 + r ^ 2) ^ 3))
    (fun _ : ℝ ↦ (1 : ℝ)), radial_integral, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  simp only [smul_eq_mul, mul_one]
  ring

lemma gaussianPDFReal_le (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (√(2 * π * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  apply div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - m)]) (by positivity)

lemma continuous_gaussianPDFReal (m : ℝ) (v : ℝ≥0) : Continuous (gaussianPDFReal m v) := by
  rw [gaussianPDFReal_def]
  fun_prop

def var (b : ℝ) : ℝ≥0 := ⟨b ^ 2, sq_nonneg b⟩

lemma var_ne_zero {b : ℝ} (hb : b ≠ 0) : var b ≠ 0 := by
  intro h
  have := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
  simp only [var, NNReal.coe_zero] at this
  exact hb (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- An affine image of a standard Gaussian, rescaled in the integration variable. -/
lemma integral_affine (g : ℝ → ℝ) {m b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∫ y, g (m + b * y) ∂gaussianReal 0 1 =
      |c| * ∫ t, gaussianPDFReal m (var b) (c * t) * g (c * t) := by
  have he : MeasurableEmbedding (fun y : ℝ ↦ m + b * y) :=
    (measurableEmbedding_addLeft m).comp (measurableEmbedding_mulLeft₀ hb)
  have hmap : (gaussianReal 0 1).map (fun y ↦ m + b * y) = gaussianReal m (var b) := by
    have hf : (fun y : ℝ ↦ m + b * y) = (fun y ↦ m + y) ∘ (fun y ↦ b * y) := rfl
    rw [hf, ← Measure.map_map (measurable_const_add m) (measurable_const_mul b),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · rw [mul_one]
      rfl
  rw [← he.integral_map, hmap, integral_gaussianReal_eq_integral_smul (var_ne_zero hb)]
  have h := Measure.integral_comp_mul_left (fun t ↦ gaussianPDFReal m (var b) t * g t) c
  rw [h, smul_eq_mul, ← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]
  rfl

private def scaled (e u a v b : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal u (var a) (√e * p.1) * gaussianPDFReal v (var b) (√e * p.2) * profile p

private lemma scaled_le (e u a v b : ℝ) (p : ℝ × ℝ) :
    ‖scaled e u a v b p‖ ≤ (√(2 * π * a ^ 2))⁻¹ * (√(2 * π * b ^ 2))⁻¹ * profile p := by
  unfold scaled
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    have := gaussianPDFReal_nonneg u (var a) (√e * p.1)
    have := gaussianPDFReal_nonneg v (var b) (√e * p.2)
    have := profile_pos p
    positivity)]
  have h1 := gaussianPDFReal_le u (var a) (√e * p.1)
  have h2 := gaussianPDFReal_le v (var b) (√e * p.2)
  simp only [var] at h1 h2
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (gaussianPDFReal_nonneg _ _ _)
    (by positivity)) (profile_pos p).le

private lemma continuous_scaled (e u a v b : ℝ) : Continuous (scaled e u a v b) := by
  unfold scaled
  have h1 := continuous_gaussianPDFReal u (var a)
  have h2 := continuous_gaussianPDFReal v (var b)
  exact ((h1.comp (by fun_prop)).mul (h2.comp (by fun_prop))).mul continuous_profile

private lemma integrable_scaled (e u a v b : ℝ) : Integrable (scaled e u a v b) :=
  (integrable_profile.const_mul _).mono' (continuous_scaled e u a v b).aestronglyMeasurable
    (Eventually.of_forall (scaled_le e u a v b))

private lemma scale_bump {e : ℝ} (he : 0 < e) (s t : ℝ) :
    |√e| * |√e| * bump e ((√e * s) ^ 2 + (√e * t) ^ 2) = profile (s, t) := by
  have hs : √e * √e = e := Real.mul_self_sqrt he.le
  have hq : (√e * s) ^ 2 + (√e * t) ^ 2 = e * (s ^ 2 + t ^ 2) := by
    rw [mul_pow, mul_pow, sq (√e), hs]
    ring
  rw [abs_mul_abs_self, hs, hq]
  unfold bump profile
  have h1 : 0 < 1 + s ^ 2 + t ^ 2 := by positivity
  rw [show e * (s ^ 2 + t ^ 2) + e = e * (1 + s ^ 2 + t ^ 2) by ring]
  field_simp

/-- After rescaling by `√e`, the planar average is a fixed area integral. -/
private lemma planar_eq {e : ℝ} (he : 0 < e) {u a v b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    planar e u a v b = ∫ p, scaled e u a v b p := by
  have hc : √e ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  have hm : Measurable (fun p : ℝ × ℝ ↦ bump e ((u + a * p.1) ^ 2 + (v + b * p.2) ^ 2)) :=
    (measurable_bump e).comp (by fun_prop)
  have hi : Integrable (fun p : ℝ × ℝ ↦ bump e ((u + a * p.1) ^ 2 + (v + b * p.2) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hm.aestronglyMeasurable (2 / e) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (bump_nonneg he (by positivity))]
      exact bump_le he (by positivity))
  unfold planar
  rw [integral_prod _ hi]
  have hin (x : ℝ) : ∫ y, bump e ((u + a * x) ^ 2 + (v + b * y) ^ 2) ∂gaussianReal 0 1 =
      |√e| * ∫ t, gaussianPDFReal v (var b) (√e * t) * bump e ((u + a * x) ^ 2 + (√e * t) ^ 2) :=
    integral_affine (fun y ↦ bump e ((u + a * x) ^ 2 + y ^ 2)) hb hc
  simp_rw [hin]
  rw [integral_affine (fun s ↦ |√e| * ∫ t, gaussianPDFReal v (var b) (√e * t) *
    bump e (s ^ 2 + (√e * t) ^ 2)) ha hc]
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ (by
    rw [← Measure.volume_eq_prod ℝ ℝ]; exact integrable_scaled e u a v b),
    ← integral_const_mul (|√e|)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  have hs (t : ℝ) : scaled e u a v b (s, t) =
      (|√e| * gaussianPDFReal u (var a) (√e * s) * |√e|) *
        (gaussianPDFReal v (var b) (√e * t) * bump e ((√e * s) ^ 2 + (√e * t) ^ 2)) := by
    simp only [scaled]
    rw [← scale_bump he s t]
    ring
  simp_rw [hs]
  rw [integral_const_mul]
  ring

private lemma pdf_product {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (√(2 * π * a ^ 2))⁻¹ * (√(2 * π * b ^ 2))⁻¹ * π = 1 / √(4 * a ^ 2 * b ^ 2) := by
  have hp := pi_pos
  have h4 : 0 < 4 * a ^ 2 * b ^ 2 := by positivity
  have he : √(2 * π * a ^ 2) * √(2 * π * b ^ 2) = π * √(4 * a ^ 2 * b ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π * a ^ 2 * (2 * π * b ^ 2) =
      π ^ 2 * (4 * a ^ 2 * b ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hp.le]
  have h1 : 0 < √(2 * π * a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < √(2 * π * b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [← mul_inv, he, mul_inv, mul_comm π⁻¹, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one, one_div]

lemma planar_nonneg {e : ℝ} (he : 0 < e) (u a v b : ℝ) : 0 ≤ planar e u a v b :=
  integral_nonneg fun _ ↦ bump_nonneg he (by positivity)

/-- The planar average never exceeds π times the maximal Gaussian density. -/
theorem planar_le {e : ℝ} (he : 0 < e) {u a v b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    planar e u a v b ≤ 1 / √(4 * a ^ 2 * b ^ 2) := by
  rw [planar_eq he ha hb, ← pdf_product ha hb]
  calc ∫ p, scaled e u a v b p
      ≤ ∫ p, (√(2 * π * a ^ 2))⁻¹ * (√(2 * π * b ^ 2))⁻¹ * profile p :=
        integral_mono (integrable_scaled e u a v b) (integrable_profile.const_mul _)
          fun p ↦ (le_abs_self _).trans (scaled_le e u a v b p)
    _ = _ := by rw [integral_const_mul, integral_profile]

/-- As the regularization vanishes the planar average tends to π times the Gaussian
density at the origin. -/
theorem tendsto_planar {u a v b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun e ↦ planar e u a v b) (𝓝[>] 0)
      (𝓝 (exp (-(u ^ 2 / (2 * a ^ 2)) - v ^ 2 / (2 * b ^ 2)) / √(4 * a ^ 2 * b ^ 2))) := by
  have heq : (fun e ↦ ∫ p, scaled e u a v b p) =ᶠ[𝓝[>] 0] fun e ↦ planar e u a v b := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (planar_eq he ha hb).symm
  refine Tendsto.congr' heq ?_
  have hlim : (∫ p, gaussianPDFReal u (var a) 0 * gaussianPDFReal v (var b) 0 * profile p) =
      exp (-(u ^ 2 / (2 * a ^ 2)) - v ^ 2 / (2 * b ^ 2)) / √(4 * a ^ 2 * b ^ 2) := by
    have p1 : gaussianPDFReal u (var a) 0 =
        (√(2 * π * a ^ 2))⁻¹ * exp (-(u ^ 2 / (2 * a ^ 2))) := by
      show (√(2 * π * a ^ 2))⁻¹ * exp (-(0 - u) ^ 2 / (2 * a ^ 2)) = _
      congr 2
      ring
    have p2 : gaussianPDFReal v (var b) 0 =
        (√(2 * π * b ^ 2))⁻¹ * exp (-(v ^ 2 / (2 * b ^ 2))) := by
      show (√(2 * π * b ^ 2))⁻¹ * exp (-(0 - v) ^ 2 / (2 * b ^ 2)) = _
      congr 2
      ring
    rw [integral_const_mul, integral_profile, p1, p2, div_eq_mul_one_div _ (√(4 * a ^ 2 * b ^ 2)),
      ← pdf_product ha hb, sub_eq_add_neg, Real.exp_add]
    ring
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p ↦ (√(2 * π * a ^ 2))⁻¹ * (√(2 * π * b ^ 2))⁻¹ * profile p)
    (Eventually.of_forall fun e ↦ (continuous_scaled e u a v b).aestronglyMeasurable)
    (Eventually.of_forall fun e ↦ Eventually.of_forall (scaled_le e u a v b))
    (integrable_profile.const_mul _) (Eventually.of_forall fun p ↦ ?_)
  have hs : Tendsto (fun e : ℝ ↦ √e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := (continuous_gaussianPDFReal u (var a)).tendsto 0
  have h2 := (continuous_gaussianPDFReal v (var b)).tendsto 0
  have k1 := h1.comp (by simpa using hs.mul_const p.1)
  have k2 := h2.comp (by simpa using hs.mul_const p.2)
  exact (k1.mul k2).mul_const _

end Chaos.Core.Density
