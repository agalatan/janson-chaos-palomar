module

public import Chaos.Density
public import Chaos.Core.DensityShell

@[expose] public section

/-!
# The density of the squared-excess gap on spheres

For a real chaos `F` of order `d ≥ 1` with unit variance and a standard Gaussian `G`, let
`Δ(b) = E(|F| - b)₊² - E(|G| - b)₊²`. Proposition 3.2 of the paper states that for `b > 0`
`Δ(b)/b = (2π/d) ∫₀¹ r E[|A_r|² ∫_{S²} p_r(bθ) dσ₂(θ)] dr`,
where `σ₂` is the uniform probability measure on the unit sphere `S² ⊂ ℝ³` and `p_r` is the
conditional density, given the inputs, of `(Re(F_r + iW_r), Im(F_r + iW_r), N)`: the fresh
pair `W_r` and the independent standard normal `N` make it Gaussian with means
`(Re F_r, Im F_r, 0)` and variances `((1 - r^d)/2, (1 + r^d)/2, 1)`. The right side is
continuous in `b`, and at `b = 0` it equals `2(√(2/π) - E|F|)`, the endpoint formula.

`F_r` and `A_r` are `Chaos.scaledLift` and `Chaos.scaledAmplitude` of `Chaos.Density`.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory MvPolynomial Complex Metric Filter Set
open scoped Real Topology Interval

noncomputable section
namespace Chaos

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

/-- The uniform probability measure on the unit sphere of `ℝ³`: the surface measure divided
by its total mass. -/
def sphereMeasure : Measure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

private lemma toSphere_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ = ENNReal.ofReal (4 * π) := by
  rw [← Core.Density.surface_real_univ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

instance : IsProbabilityMeasure sphereMeasure := by
  constructor
  rw [sphereMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toSphere_univ]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

/-- The conditional density at `w ∈ ℝ³` of `(Re(F_r + iW_r), Im(F_r + iW_r), N)` when
`F_r = ζ`. -/
def sphereDensity (d : ℕ) (r : ℝ) (ζ : ℂ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-((w 0 - ζ.re) ^ 2 / (1 - r ^ d) + (w 1 - ζ.im) ^ 2 / (1 + r ^ d) + w 2 ^ 2 / 2)) /
    (π * √(2 * π) * √(1 - r ^ (2 * d)))

/-- The integrand at scale `r` of the sphere formula at radius `b`. -/
def sphereIntegrand (d : ℕ) (F : MvPolynomial (Fin n) ℝ) (b r : ℝ) : ℝ :=
  r * ∫ p, ‖scaledAmplitude d F r p.1 p.2‖ ^ 2 *
    ∫ θ, sphereDensity d r (scaledLift d F r p.1 p.2) (b • (θ : EuclideanSpace ℝ (Fin 3)))
      ∂sphereMeasure ∂(gaussianMeasure n).prod (gaussianMeasure n)

/-- The right side of the sphere formula at radius `b`. -/
def sphereSide (d : ℕ) (F : MvPolynomial (Fin n) ℝ) (b : ℝ) : ℝ :=
  2 * π / d * ∫ r in (0 : ℝ)..1, sphereIntegrand d F b r

private lemma integral_sphereMeasure (g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    ∫ θ, g θ ∂sphereMeasure = (4 * π)⁻¹ * ∫ θ, g θ ∂Core.Density.surface := by
  rw [sphereMeasure, integral_smul_measure, toSphere_univ, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma integrand_eq (b : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    sphereIntegrand d F b r = (4 * π)⁻¹ * Core.Entropy.shellCore F d b r := by
  have hs (z : ℂ) : ∫ θ, sphereDensity d r z (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂sphereMeasure =
      (4 * π)⁻¹ * Core.Density.shell z.re (Core.Entropy.freshRe d r) z.im
        (Core.Entropy.freshIm d r) b := by
    rw [integral_sphereMeasure]
    congr 1
    unfold Core.Density.shell
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    exact (Core.Entropy.dens3_fresh hr hr1 z _).symm
  unfold sphereIntegrand Core.Entropy.shellCore
  simp only [hs, scaledLift_eq, scaledAmplitude_eq]
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ‖Core.Entropy.liftA F d r p‖ ^ 2 *
      ((4 * π)⁻¹ * Core.Density.shell (Core.Entropy.liftF F d r p).re (Core.Entropy.freshRe d r)
        (Core.Entropy.liftF F d r p).im (Core.Entropy.freshIm d r) b)) =
      fun p ↦ (4 * π)⁻¹ * (‖Core.Entropy.liftA F d r p‖ ^ 2 *
        Core.Density.shell (Core.Entropy.liftF F d r p).re (Core.Entropy.freshRe d r)
          (Core.Entropy.liftF F d r p).im (Core.Entropy.freshIm d r) b) from
      funext fun p ↦ by ring, integral_const_mul]
  simp only [Core.Entropy.law, gaussianMeasure, Core.stdGaussian]
  ring

private lemma ae_integrand (b : ℝ) :
    ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ι (0 : ℝ) 1 →
      sphereIntegrand d F b r = (4 * π)⁻¹ * Core.Entropy.shellCore F d b r := by
  filter_upwards [Core.Entropy.ae_ne_one] with r hr1 hr
  rw [uIoc_of_le zero_le_one] at hr
  exact integrand_eq b hr.1 (lt_of_le_of_ne hr.2 hr1)

private lemma sphereSide_eq (b : ℝ) :
    sphereSide d F b = 2 * π / d * ((4 * π)⁻¹ * ∫ r in (0 : ℝ)..1, Core.Entropy.shellCore F d b r) := by
  rw [sphereSide, intervalIntegral.integral_congr_ae (ae_integrand b),
    intervalIntegral.integral_const_mul]

/-- **Density formula on spheres.** For a real chaos of positive order `d` with unit variance,
at every radius `b > 0` the gap of the squared excess over the standard Gaussian, divided by
`b`, equals `(2π/d) ∫₀¹ r E[|A_r|² ∫_{S²} p_r(bθ) dσ₂(θ)] dr`. -/
theorem density_sphere (hd : 0 < d) (hF : IsRealChaos d F)
    (hv : ∫ x, eval x F ^ 2 ∂gaussianMeasure n = 1) {b : ℝ} (hb : 0 < b) :
    ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n) -
      ∫ y, max (|y| - b) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) / b = sphereSide d F b := by
  have hF' : Core.WienerChaos d F := ⟨hF.1, hF.2⟩
  have hv' : Core.gaussE n (F ^ 2) = 1 := by
    simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using hv
  have h := Core.Entropy.shell_identity hF' hd hv' hb
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hA : ∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n =
      ∫ x, max (|eval x F| - b) 0 ^ 2 ∂Core.stdGaussian n := rfl
  rw [sphereSide_eq, hA]
  generalize (∫ x, max (|eval x F| - b) 0 ^ 2 ∂Core.stdGaussian n) -
    ∫ y, max (|y| - b) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = D at h ⊢
  generalize ∫ r in (0 : ℝ)..1, Core.Entropy.shellCore F d b r = I at h ⊢
  have hp := Real.pi_pos
  calc D / b = (d * D) / (d * b) := by field_simp
    _ = (b / 2 * I) / (d * b) := by rw [h]
    _ = _ := by field_simp; ring

/-- The integrand of the sphere formula is integrable on the unit interval at every radius;
no variance normalization is needed. -/
theorem density_sphere_integrable (hd : 0 < d) (hF : IsRealChaos d F) (b : ℝ) :
    IntervalIntegrable (sphereIntegrand d F b) volume 0 1 :=
  ((Core.Entropy.shellCore_intervalIntegrable (F := F) ⟨hF.1, hF.2⟩ hd b).const_mul
    (4 * π)⁻¹).congr_ae (by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_integrand (F := F) b] with r hr hmem
      exact (hr hmem).symm)

/-- The right side of the sphere formula depends continuously on the radius. -/
theorem continuous_sphereSide (hd : 0 < d) (hF : IsRealChaos d F) :
    Continuous (sphereSide d F) := by
  have h := Core.Entropy.continuous_shellIntegral (F := F) ⟨hF.1, hF.2⟩ hd
  have he : sphereSide d F = fun b ↦
      2 * π / d * ((4 * π)⁻¹ * ∫ r in (0 : ℝ)..1, Core.Entropy.shellCore F d b r) :=
    funext sphereSide_eq
  rw [he]
  exact continuous_const.mul (continuous_const.mul h)

/-- At radius zero the right side of the sphere formula is the first-moment deficit
`2(√(2/π) - E|F|)`. -/
theorem sphereSide_zero (hd : 0 < d) (hF : IsRealChaos d F)
    (hv : ∫ x, eval x F ^ 2 ∂gaussianMeasure n = 1) :
    sphereSide d F 0 = 2 * (√(2 / π) - ∫ x, |eval x F| ∂gaussianMeasure n) := by
  have hF' : Core.WienerChaos d F := ⟨hF.1, hF.2⟩
  have hv' : Core.gaussE n (F ^ 2) = 1 := by
    simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using hv
  have h := Core.Entropy.density_endpoint_core hF' hd hv'
  have hz : ∫ r in (0 : ℝ)..1, Core.Entropy.shellCore F d 0 r =
      4 / √(2 * π) * ∫ r in (0 : ℝ)..1, Core.Entropy.densityLim F d r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Core.Entropy.ae_ne_one] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    exact Core.Entropy.shellCore_zero hd hr.1 (lt_of_le_of_ne hr.2 hr1)
  have hE : ∫ x, |eval x F| ∂gaussianMeasure n = ∫ x, |eval x F| ∂Core.stdGaussian n := rfl
  rw [sphereSide_eq, hz, ← h, hE]
  generalize ∫ x, |eval x F| ∂Core.stdGaussian n = E
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp := Real.pi_pos
  have hs : 0 < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  have h2 : √(2 * π) = 2 / √(2 / π) := by
    rw [eq_div_iff hs.ne', ← Real.sqrt_mul (by positivity),
      show 2 * π * (2 / π) = 2 ^ 2 by field_simp, Real.sqrt_sq zero_le_two]
  rw [h2]
  field_simp

/-- The gap divided by the radius tends to the first-moment deficit `2(√(2/π) - E|F|)` as the
radius decreases to zero. -/
theorem tendsto_gap_div (hd : 0 < d) (hF : IsRealChaos d F)
    (hv : ∫ x, eval x F ^ 2 ∂gaussianMeasure n = 1) :
    Tendsto (fun b ↦ ((∫ x, max (|eval x F| - b) 0 ^ 2 ∂gaussianMeasure n) -
      ∫ y, max (|y| - b) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) / b) (𝓝[>] 0)
      (𝓝 (2 * (√(2 / π) - ∫ x, |eval x F| ∂gaussianMeasure n))) := by
  rw [← sphereSide_zero hd hF hv]
  refine ((continuous_sphereSide hd hF).tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (density_sphere hd hF hv hb).symm

end Chaos
