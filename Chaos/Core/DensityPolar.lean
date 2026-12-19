module

public import Chaos.Core.DensityPlane
public import Chaos.Core.MomentApproximation

@[expose] public section

/-!
# Sphere averages of a Gaussian density in three dimensions

A planar Gaussian average of a smoothed radial profile `E f(s + N²)` is the integral of
`f(‖w‖²)` against a product Gaussian density on `ℝ³`. In polar coordinates it becomes a
radial integral of `f(c²)` against the surface integral of that density over the sphere of
radius `c`. For a nonnegative profile of unit mass concentrated near a radius `b`, the
radial integral tends to `b/2` times the surface integral at radius `b`.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory ProbabilityTheory Filter Set Real Metric
open scoped Topology NNReal ENNReal

noncomputable section
namespace Chaos.Core.Density

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The surface measure on the unit sphere of `ℝ³`. -/
abbrev surface : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere

lemma surface_real_univ : surface.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

/-! ### Polar coordinates -/

/-- Polar coordinates in `ℝ³` for an arbitrary integrable function. -/
theorem integral_polar {g : E3 → ℝ} (hg : Integrable g) :
    ∫ w, g w = ∫ c in Ioi (0 : ℝ), c ^ 2 * ∫ θ, g (c • (θ : E3)) ∂surface := by
  set h := homeomorphUnitSphereProd E3
  have hmp : MeasurePreserving h ((volume : Measure E3).comap Subtype.val)
      (surface.prod (Measure.volumeIoiPow 2)) := by
    have := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
    rwa [finrank_euclideanSpace_fin] at this
  let G : sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ := fun y ↦ g ((y.2 : ℝ) • (y.1 : E3))
  have hG : ∀ x : ({0}ᶜ : Set E3), G (h x) = g x := by
    intro x
    have := congrArg Subtype.val (h.symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at this
    exact congrArg g this
  have hGi : Integrable G (surface.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding h)]
    rw [show G ∘ h = g ∘ Subtype.val from funext hG, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  calc ∫ w, g w = ∫ x : ({0}ᶜ : Set E3), g x ∂((volume : Measure E3).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl,
          restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set E3), G (h x) ∂((volume : Measure E3).comap Subtype.val) := by
        simp_rw [hG]
    _ = ∫ y, G y ∂(surface.prod (Measure.volumeIoiPow 2)) :=
        hmp.integral_comp (Homeomorph.measurableEmbedding h) G
    _ = ∫ r, ∫ θ, G (θ, r) ∂surface ∂(Measure.volumeIoiPow 2) := integral_prod_symm G hGi
    _ = ∫ c in Ioi (0 : ℝ), c ^ 2 * ∫ θ, g (c • (θ : E3)) ∂surface := by
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
          ((measurable_subtype_coe.pow_const _).real_toNNReal),
          integral_subtype_comap measurableSet_Ioi
            fun c ↦ Real.toNNReal (c ^ 2) • ∫ θ, g (c • (θ : E3)) ∂surface]
        refine setIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hc) _), smul_eq_mul]

/-! ### Product Gaussian densities on `ℝ³` -/

/-- The product Gaussian density on `ℝ³` with means `m₀, m₁, 0` and variances `s₀², s₁², 1`. -/
def dens3 (m₀ s₀ m₁ s₁ : ℝ) (w : E3) : ℝ :=
  gaussianPDFReal m₀ (var s₀) (w 0) * (gaussianPDFReal m₁ (var s₁) (w 1) *
    gaussianPDFReal 0 1 (w 2))

lemma dens3_def (m₀ s₀ m₁ s₁ : ℝ) (w : E3) : dens3 m₀ s₀ m₁ s₁ w =
    (√(2 * π * s₀ ^ 2))⁻¹ * exp (-(w 0 - m₀) ^ 2 / (2 * s₀ ^ 2)) *
      ((√(2 * π * s₁ ^ 2))⁻¹ * exp (-(w 1 - m₁) ^ 2 / (2 * s₁ ^ 2)) *
        ((√(2 * π * 1))⁻¹ * exp (-(w 2 - 0) ^ 2 / (2 * 1)))) := by
  simp only [dens3, gaussianPDFReal_def]
  rfl

/-- The largest value of `dens3`. -/
def densMax (s₀ s₁ : ℝ) : ℝ := (√(2 * π * s₀ ^ 2))⁻¹ * ((√(2 * π * s₁ ^ 2))⁻¹ * (√(2 * π))⁻¹)

lemma dens3_nonneg (m₀ s₀ m₁ s₁ : ℝ) (w : E3) : 0 ≤ dens3 m₀ s₀ m₁ s₁ w := by
  unfold dens3
  have := gaussianPDFReal_nonneg m₀ (var s₀) (w 0)
  have := gaussianPDFReal_nonneg m₁ (var s₁) (w 1)
  have := gaussianPDFReal_nonneg 0 1 (w 2)
  positivity

lemma dens3_le (m₀ s₀ m₁ s₁ : ℝ) (w : E3) : dens3 m₀ s₀ m₁ s₁ w ≤ densMax s₀ s₁ := by
  unfold dens3 densMax
  have h0 := gaussianPDFReal_le m₀ (var s₀) (w 0)
  have h1 := gaussianPDFReal_le m₁ (var s₁) (w 1)
  have h2 := gaussianPDFReal_le 0 1 (w 2)
  simp only [var, NNReal.coe_one, mul_one] at h0 h1 h2
  exact mul_le_mul h0 (mul_le_mul h1 h2 (gaussianPDFReal_nonneg _ _ _) (by positivity))
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) (by positivity)

lemma continuous_dens3 (s₀ s₁ : ℝ) : Continuous (fun p : (ℝ × ℝ) × E3 ↦ dens3 p.1.1 s₀ p.1.2 s₁ p.2) := by
  unfold dens3
  simp only [gaussianPDFReal_def]
  fun_prop

/-- The coordinates of `ℝ³`. -/
def e3 : E3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

lemma e3_apply (w : E3) : e3 w = (w 0, w 1, w 2) := rfl

lemma volume_preserving_e3 : MeasurePreserving e3 :=
  (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

lemma norm_sq_e3 (w : E3) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma integral_gauss (g : ℝ → ℝ) {m b : ℝ} (hb : b ≠ 0) :
    ∫ y, g (m + b * y) ∂gaussianReal 0 1 = ∫ t, gaussianPDFReal m (var b) t * g t := by
  simpa using integral_affine g (m := m) hb one_ne_zero

/-- A planar Gaussian average of a general profile. -/
def planarWith (φ : ℝ → ℝ) (u a v b : ℝ) : ℝ :=
  ∫ p, φ ((u + a * p.1) ^ 2 + (v + b * p.2) ^ 2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)

lemma planar_eq_planarWith (e u a v b : ℝ) : planar e u a v b = planarWith (bump e) u a v b := rfl

variable {f : ℝ → ℝ} {M : ℝ}

private lemma integrable_pdf3 {m₀ s₀ m₁ s₁ : ℝ} :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ gaussianPDFReal m₀ (var s₀) q.1 *
      (gaussianPDFReal m₁ (var s₁) q.2.1 * gaussianPDFReal 0 1 q.2.2)) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (integrable_gaussianPDFReal _ _).mul_prod
    ((integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _))

private lemma integrable_pdf2 {m₁ s₁ : ℝ} :
    Integrable (fun q : ℝ × ℝ ↦ gaussianPDFReal m₁ (var s₁) q.1 * gaussianPDFReal 0 1 q.2) := by
  rw [Measure.volume_eq_prod]
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)

/-- The planar average of a Gaussian smoothing is a three-dimensional Gaussian integral. -/
theorem planarWith_smooth (hf : Continuous f) (hM : ∀ s, |f s| ≤ M) {u a v b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    planarWith (Moments.smooth f) u a v b = ∫ w : E3, dens3 v b u a w * f (‖w‖ ^ 2) := by
  set P₀ := gaussianPDFReal v (var b)
  set P₁ := gaussianPDFReal u (var a)
  set P₂ := gaussianPDFReal 0 1
  have hP₀ : Continuous P₀ := continuous_gaussianPDFReal _ _
  have hP₁ : Continuous P₁ := continuous_gaussianPDFReal _ _
  have hP₂ : Continuous P₂ := continuous_gaussianPDFReal _ _
  have hs := Moments.smooth_cont hf hM
  have hsb := Moments.smooth_bound hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hint : Integrable (fun p : ℝ × ℝ ↦ Moments.smooth f ((u + a * p.1) ^ 2 + (v + b * p.2) ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (by fun_prop) M (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hsb _)
  -- the smoothing as a Lebesgue integral
  have hsm (s : ℝ) : Moments.smooth f s = ∫ t, P₂ t * f (s + t ^ 2) := by
    unfold Moments.smooth
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rfl
  -- the left side as an iterated Lebesgue integral
  have hL : planarWith (Moments.smooth f) u a v b =
      ∫ t₀, P₀ t₀ * ∫ t₁, P₁ t₁ * ∫ t₂, P₂ t₂ * f (t₁ ^ 2 + t₀ ^ 2 + t₂ ^ 2) := by
    unfold planarWith
    rw [integral_prod_symm _ hint]
    have hin (y : ℝ) : ∫ x, Moments.smooth f ((u + a * x) ^ 2 + (v + b * y) ^ 2) ∂gaussianReal 0 1
        = ∫ t₁, P₁ t₁ * Moments.smooth f (t₁ ^ 2 + (v + b * y) ^ 2) :=
      integral_gauss (fun t ↦ Moments.smooth f (t ^ 2 + (v + b * y) ^ 2)) ha
    simp_rw [hin]
    rw [integral_gauss (fun s ↦ ∫ t₁, P₁ t₁ * Moments.smooth f (t₁ ^ 2 + s ^ 2)) hb]
    simp_rw [hsm]
    rfl
  -- the right side as an iterated Lebesgue integral
  let G : ℝ × ℝ × ℝ → ℝ := fun q ↦
    P₀ q.1 * (P₁ q.2.1 * (P₂ q.2.2 * f (q.2.1 ^ 2 + q.1 ^ 2 + q.2.2 ^ 2)))
  have hGc : Continuous G := by fun_prop
  have hGb (q : ℝ × ℝ × ℝ) : ‖G q‖ ≤ M * (P₀ q.1 * (P₁ q.2.1 * P₂ q.2.2)) := by
    have h0 : 0 ≤ P₀ q.1 := gaussianPDFReal_nonneg _ _ _
    have h1 : 0 ≤ P₁ q.2.1 := gaussianPDFReal_nonneg _ _ _
    have h2 : 0 ≤ P₂ q.2.2 := gaussianPDFReal_nonneg _ _ _
    simp only [G, norm_mul, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg h1,
      abs_of_nonneg h2]
    have := hM (q.2.1 ^ 2 + q.1 ^ 2 + q.2.2 ^ 2)
    have hp : 0 ≤ P₀ q.1 * (P₁ q.2.1 * P₂ q.2.2) := by positivity
    nlinarith
  have hGi : Integrable G :=
    (integrable_pdf3.const_mul M).mono' hGc.aestronglyMeasurable (Eventually.of_forall hGb)
  have hR : ∫ w : E3, dens3 v b u a w * f (‖w‖ ^ 2) = ∫ q, G q := by
    rw [← volume_preserving_e3.integral_comp' G]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [G, e3_apply, dens3, norm_sq_e3]
    rw [show w 1 ^ 2 + w 0 ^ 2 + w 2 ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 by ring]
    ring
  rw [hL, hR, Measure.volume_eq_prod, integral_prod G (by rwa [← Measure.volume_eq_prod])]
  refine integral_congr_ae (Eventually.of_forall fun t₀ ↦ ?_)
  simp only [G]
  rw [integral_const_mul]
  congr 1
  have hHi : Integrable (fun q : ℝ × ℝ ↦ P₁ q.1 * (P₂ q.2 * f (q.1 ^ 2 + t₀ ^ 2 + q.2 ^ 2))) := by
    refine ((integrable_pdf2 (m₁ := u) (s₁ := a)).const_mul M).mono' (by fun_prop) (Eventually.of_forall fun q ↦ ?_)
    have h1 : 0 ≤ P₁ q.1 := gaussianPDFReal_nonneg _ _ _
    have h2 : 0 ≤ P₂ q.2 := gaussianPDFReal_nonneg _ _ _
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
    have := hM (q.1 ^ 2 + t₀ ^ 2 + q.2 ^ 2)
    have hp : 0 ≤ P₁ q.1 * P₂ q.2 := by positivity
    nlinarith
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_congr_ae (Eventually.of_forall fun t₁ ↦ ?_)
  simp only
  rw [integral_const_mul]

private lemma integrable_dens3_mul (hf : Continuous f) (hM : ∀ s, |f s| ≤ M) (m₀ s₀ m₁ s₁ : ℝ) :
    Integrable (fun w : E3 ↦ dens3 m₀ s₀ m₁ s₁ w * f (‖w‖ ^ 2)) := by
  let G : ℝ × ℝ × ℝ → ℝ := fun q ↦ gaussianPDFReal m₀ (var s₀) q.1 *
    (gaussianPDFReal m₁ (var s₁) q.2.1 * gaussianPDFReal 0 1 q.2.2) *
      f (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)
  have hGi : Integrable G := by
    refine ((integrable_pdf3 (m₀ := m₀) (s₀ := s₀) (m₁ := m₁) (s₁ := s₁)).const_mul M).mono' ?_ (Eventually.of_forall fun q ↦ ?_)
    · have := continuous_gaussianPDFReal m₀ (var s₀)
      have := continuous_gaussianPDFReal m₁ (var s₁)
      have := continuous_gaussianPDFReal 0 1
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · have h0 := gaussianPDFReal_nonneg m₀ (var s₀) q.1
      have h1 := gaussianPDFReal_nonneg m₁ (var s₁) q.2.1
      have h2 := gaussianPDFReal_nonneg 0 1 q.2.2
      simp only [G, norm_mul, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg h1,
        abs_of_nonneg h2]
      have := hM (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)
      have hp : 0 ≤ gaussianPDFReal m₀ (var s₀) q.1 *
        (gaussianPDFReal m₁ (var s₁) q.2.1 * gaussianPDFReal 0 1 q.2.2) := by positivity
      nlinarith
  have h := (volume_preserving_e3.integrable_comp_emb e3.measurableEmbedding).mpr hGi
  refine h.congr (Eventually.of_forall fun w ↦ ?_)
  simp only [G, Function.comp, e3_apply, dens3, norm_sq_e3]

/-- The surface integral of `dens3` over the sphere of radius `c`. -/
def shell (m₀ s₀ m₁ s₁ c : ℝ) : ℝ := ∫ θ, dens3 m₀ s₀ m₁ s₁ (c • (θ : E3)) ∂surface

lemma continuous_shell_param {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {m₀ m₁ c : X → ℝ} (h₀ : Continuous m₀) (h₁ : Continuous m₁)
    (hc : Continuous c) (s₀ s₁ : ℝ) :
    Continuous (fun x ↦ shell (m₀ x) s₀ (m₁ x) s₁ (c x)) := by
  have hj : Continuous (fun p : X × sphere (0 : E3) 1 ↦
      dens3 (m₀ p.1) s₀ (m₁ p.1) s₁ (c p.1 • (p.2 : E3))) := by
    unfold dens3
    simp only [gaussianPDFReal_def]
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := surface)
    (f := fun x (θ : sphere (0 : E3) 1) ↦ dens3 (m₀ x) s₀ (m₁ x) s₁ (c x • (θ : E3)))
    (s := univ) hj isCompact_univ
  simpa only [Measure.restrict_univ, shell] using h

lemma measurable_shell {α : Type*} [MeasurableSpace α] {m₀ s₀ m₁ s₁ : α → ℝ}
    (h₀ : Measurable m₀) (h₁ : Measurable s₀) (h₂ : Measurable m₁) (h₃ : Measurable s₁) (c : ℝ) :
    Measurable (fun x ↦ shell (m₀ x) (s₀ x) (m₁ x) (s₁ x) c) := by
  have h : Measurable (fun q : α × sphere (0 : E3) 1 ↦
      dens3 (m₀ q.1) (s₀ q.1) (m₁ q.1) (s₁ q.1) (c • (q.2 : E3))) := by
    simp only [dens3_def]
    have k0 : Measurable (fun q : α × sphere (0 : E3) 1 ↦ (c • (q.2 : E3)) 0) :=
      (Continuous.measurable (f := fun θ : sphere (0 : E3) 1 ↦ (c • (θ : E3)) 0)
        (by fun_prop)).comp measurable_snd
    have k1 : Measurable (fun q : α × sphere (0 : E3) 1 ↦ (c • (q.2 : E3)) 1) :=
      (Continuous.measurable (f := fun θ : sphere (0 : E3) 1 ↦ (c • (θ : E3)) 1)
        (by fun_prop)).comp measurable_snd
    have k2 : Measurable (fun q : α × sphere (0 : E3) 1 ↦ (c • (q.2 : E3)) 2) :=
      (Continuous.measurable (f := fun θ : sphere (0 : E3) 1 ↦ (c • (θ : E3)) 2)
        (by fun_prop)).comp measurable_snd
    have g0 : Measurable (fun q : α × sphere (0 : E3) 1 ↦ m₀ q.1) := h₀.comp measurable_fst
    have g1 : Measurable (fun q : α × sphere (0 : E3) 1 ↦ s₀ q.1) := h₁.comp measurable_fst
    have g2 : Measurable (fun q : α × sphere (0 : E3) 1 ↦ m₁ q.1) := h₂.comp measurable_fst
    have g3 : Measurable (fun q : α × sphere (0 : E3) 1 ↦ s₁ q.1) := h₃.comp measurable_fst
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := surface)).measurable

lemma shell_nonneg (m₀ s₀ m₁ s₁ c : ℝ) : 0 ≤ shell m₀ s₀ m₁ s₁ c :=
  integral_nonneg fun _ ↦ dens3_nonneg _ _ _ _ _

lemma shell_le (m₀ s₀ m₁ s₁ c : ℝ) : shell m₀ s₀ m₁ s₁ c ≤ 4 * π * densMax s₀ s₁ := by
  unfold shell
  have h := norm_integral_le_of_norm_le_const (μ := surface)
    (f := fun θ : sphere (0 : E3) 1 ↦ dens3 m₀ s₀ m₁ s₁ (c • (θ : E3))) (C := densMax s₀ s₁)
    (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (dens3_nonneg _ _ _ _ _)]
      exact dens3_le _ _ _ _ _)
  rw [surface_real_univ] at h
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; linarith)

/-- The three-dimensional Gaussian integral of a radial profile in polar coordinates. -/
theorem integral_dens3_radial (hf : Continuous f) (hM : ∀ s, |f s| ≤ M) (m₀ s₀ m₁ s₁ : ℝ) :
    ∫ w : E3, dens3 m₀ s₀ m₁ s₁ w * f (‖w‖ ^ 2) =
      ∫ c in Ioi (0 : ℝ), c ^ 2 * (f (c ^ 2) * shell m₀ s₀ m₁ s₁ c) := by
  rw [integral_polar (integrable_dens3_mul hf hM m₀ s₀ m₁ s₁)]
  refine setIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
  have hc : 0 < c := hc
  congr 1
  unfold shell
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hθ : ‖(θ : E3)‖ = 1 := by simp
  simp only [norm_smul, hθ, Real.norm_eq_abs, abs_of_pos hc, mul_one]
  ring

/-! ### Concentrating radial profiles -/

/-- A nonnegative profile of unit mass on the shell `b ≤ c ≤ b + δ`. -/
structure Concentrated (f : ℝ → ℝ) (b δ : ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ s, 0 ≤ f s
  low : ∀ s, s ≤ b ^ 2 → f s = 0
  high : ∀ s, (b + δ) ^ 2 ≤ s → f s = 0
  mass : ∫ c in b..b + δ, 2 * c * f (c ^ 2) = 1

variable {b δ : ℝ}

private lemma conc_Ioi (hb : 0 < b) (hδ : 0 < δ) (h : Concentrated f b δ) (T : ℝ → ℝ) :
    ∫ c in Ioi (0 : ℝ), c ^ 2 * (f (c ^ 2) * T c) =
      ∫ c in b..b + δ, c ^ 2 * (f (c ^ 2) * T c) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : Ioc b (b + δ) ⊆ Ioi 0 := fun c hc ↦ lt_trans hb hc.1
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
  · intro c hc
    have hc0 : 0 < c := hc.1
    rcases le_or_gt c b with h1 | h1
    · rw [h.low _ (pow_le_pow_left₀ hc0.le h1 2)]
      ring
    · have h2 : b + δ < c := not_le.mp fun h3 ↦ hc.2 ⟨h1, h3⟩
      rw [h.high _ (pow_le_pow_left₀ (by linarith) h2.le 2)]
      ring

/-- The radial integral is close to `b/2` times the shell value at radius `b`. -/
theorem conc_close (hb : 0 < b) (hδ : 0 < δ) (h : Concentrated f b δ) {T : ℝ → ℝ}
    (hT : Continuous T) {η : ℝ} (hη : ∀ c ∈ Icc b (b + δ), |c * T c - b * T b| ≤ η) :
    |(∫ c in Ioi (0 : ℝ), c ^ 2 * (f (c ^ 2) * T c)) - b * T b / 2| ≤ η / 2 := by
  have hbd : b ≤ b + δ := by linarith
  have hfc : Continuous (fun c ↦ 2 * c * f (c ^ 2)) := by have := h.cont; fun_prop
  have hfT : Continuous (fun c ↦ c ^ 2 * (f (c ^ 2) * T c)) := by have := h.cont; fun_prop
  rw [conc_Ioi hb hδ h T]
  have heq : (∫ c in b..b + δ, 2 * c * f (c ^ 2) * ((c * T c - b * T b) / 2)) =
      (∫ c in b..b + δ, c ^ 2 * (f (c ^ 2) * T c)) - b * T b / 2 := by
    have h1 : (fun c ↦ 2 * c * f (c ^ 2) * ((c * T c - b * T b) / 2)) =
        fun c ↦ c ^ 2 * (f (c ^ 2) * T c) - 2 * c * f (c ^ 2) * (b * T b / 2) := by
      funext c
      ring
    have i1 : IntervalIntegrable (fun c ↦ c ^ 2 * (f (c ^ 2) * T c)) volume b (b + δ) :=
      hfT.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun c ↦ 2 * c * f (c ^ 2) * (b * T b / 2)) volume b (b + δ) :=
      (hfc.mul continuous_const).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_mul_const,
      h.mass, one_mul]
  rw [← heq]
  refine (intervalIntegral.abs_integral_le_integral_abs hbd).trans ?_
  have hmono : (∫ c in b..b + δ, |2 * c * f (c ^ 2) * ((c * T c - b * T b) / 2)|) ≤
      ∫ c in b..b + δ, 2 * c * f (c ^ 2) * (η / 2) := by
    refine intervalIntegral.integral_mono_on hbd ?_ ((hfc.mul continuous_const).intervalIntegrable
      _ _) fun c hc ↦ ?_
    · exact (continuous_abs.comp (hfc.mul ((continuous_id.mul hT).sub continuous_const
        |>.div_const 2))).intervalIntegrable _ _
    · have hc0 : 0 ≤ 2 * c * f (c ^ 2) := mul_nonneg (by linarith [hc.1]) (h.nonneg _)
      rw [abs_mul, abs_of_nonneg hc0, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left (by linarith [hη c hc]) hc0
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, h.mass, one_mul]

/-- A uniform bound for the radial integral. -/
theorem conc_bound (hb : 0 < b) (hδ : 0 < δ) (h : Concentrated f b δ) {T : ℝ → ℝ}
    (hT : Continuous T) {K : ℝ} (hK : ∀ c, |T c| ≤ K) :
    |∫ c in Ioi (0 : ℝ), c ^ 2 * (f (c ^ 2) * T c)| ≤ (b + δ) * K / 2 := by
  have hbd : b ≤ b + δ := by linarith
  have hfc : Continuous (fun c ↦ 2 * c * f (c ^ 2)) := by have := h.cont; fun_prop
  have hfT : Continuous (fun c ↦ c ^ 2 * (f (c ^ 2) * T c)) := by have := h.cont; fun_prop
  rw [conc_Ioi hb hδ h T]
  refine (intervalIntegral.abs_integral_le_integral_abs hbd).trans ?_
  have hmono : (∫ c in b..b + δ, |c ^ 2 * (f (c ^ 2) * T c)|) ≤
      ∫ c in b..b + δ, 2 * c * f (c ^ 2) * ((b + δ) * K / 2) := by
    refine intervalIntegral.integral_mono_on hbd ((continuous_abs.comp hfT).intervalIntegrable
      _ _) ((hfc.mul continuous_const).intervalIntegrable _ _) fun c hc ↦ ?_
    have hc0 : 0 ≤ c := by linarith [hc.1]
    have hf0 := h.nonneg (c ^ 2)
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_nonneg hf0]
    have h2 : c ≤ b + δ := hc.2
    have : c ^ 2 * (f (c ^ 2) * |T c|) ≤ c ^ 2 * (f (c ^ 2) * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK c) hf0) (sq_nonneg c)
    nlinarith [mul_nonneg (mul_nonneg hc0 hf0) hK0]
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, h.mass, one_mul]

/-- Concentrating profiles pick out `b/2` times the shell value at radius `b`. -/
theorem conc_tendsto {T : ℝ → ℝ} (hT : Continuous T) (hb : 0 < b) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0)) {g : ℕ → ℝ → ℝ}
    (hg : ∀ k, Concentrated (g k) b (δ k)) :
    Tendsto (fun k ↦ ∫ c in Ioi (0 : ℝ), c ^ 2 * (g k (c ^ 2) * T c)) atTop
      (𝓝 (b * T b / 2)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hc : Continuous (fun c ↦ c * T c) := continuous_id.mul hT
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuous_iff.mp hc b η hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hδ0) ρ hρ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hδk : δ k < ρ := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ k)] at this
  have hclose := conc_close hb (hδ k) (hg k) hT (η := η) fun c hc' ↦ by
    have hcb : dist c b < ρ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hc'.1])]
      linarith [hc'.2]
    exact (hball c hcb).le
  rw [Real.dist_eq]
  linarith

end Chaos.Core.Density
