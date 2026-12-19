module

public import Chaos.Statement
public import Chaos.Core.DensityFlow

@[expose] public section

/-!
# An exact positive formula for the first-moment deficit

For a real chaos `F` of order `d ≥ 1` with unit variance, the deficit
`2d(1 - E|F|/√(2/π))` is an integral over `r ∈ (0, 1)` of a nonnegative
density (the formula at the origin in Proposition 3.2 of the paper).

At scale `r` the inputs are lifted to the complex Gaussians
`z_i = √((1/r + 1)/2) X_i + i √((1/r - 1)/2) Y_i` with independent standard
`X, Y`; then `F_r = r^(d/2) F(z)` and `A_r = r^(d-1) (∑ (∂ᵢF)(z)² - d)`, with
no conjugates. The density at `r` is
`r / √(1 - r^(2d)) · E[|A_r|² exp(-Q_r)]` with
`Q_r = (Re F_r)²/(1 - r^d) + (Im F_r)²/(1 + r^d)`.

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory MvPolynomial Complex

noncomputable section
namespace Chaos

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

/-- The complex Gaussian inputs at scale `r`: `E z_i² = 1` and `E |z_i|² = 1/r`. -/
def liftPoint (r : ℝ) (x y : Fin n → ℝ) (i : Fin n) : ℂ :=
  ((√((r⁻¹ + 1) / 2) : ℝ) : ℂ) * (x i : ℂ) + I * ((√((r⁻¹ - 1) / 2) : ℝ) : ℂ) * (y i : ℂ)

/-- The scaled lift `F_r = r^(d/2) F(z)`. -/
def scaledLift (d : ℕ) (F : MvPolynomial (Fin n) ℝ) (r : ℝ) (x y : Fin n → ℝ) : ℂ :=
  ((√r ^ d : ℝ) : ℂ) * eval (liftPoint r x y) (MvPolynomial.map ofRealHom F)

/-- The scaled amplitude `A_r = r^(d-1) (∑ (∂ᵢF)(z)² - d)`, a holomorphic expression in `z`. -/
def scaledAmplitude (d : ℕ) (F : MvPolynomial (Fin n) ℝ) (r : ℝ) (x y : Fin n → ℝ) : ℂ :=
  ((r ^ (d - 1) : ℝ) : ℂ) *
    (eval (liftPoint r x y) (MvPolynomial.map ofRealHom (∑ i, pderiv i F ^ 2)) - d)

lemma liftPoint_eq (r : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    liftPoint r p.1 p.2 = Core.Entropy.oldZ r⁻¹ p := by
  funext i
  simp [liftPoint, Core.Entropy.oldZ, Core.Entropy.ellipse, Core.Entropy.major,
    Core.Entropy.minor]

lemma scaledLift_eq (r : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    scaledLift d F r p.1 p.2 = Core.Entropy.liftF F d r p := by
  rw [scaledLift, liftPoint_eq]
  rfl

lemma scaledAmplitude_eq (r : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    scaledAmplitude d F r p.1 p.2 = Core.Entropy.liftA F d r p := by
  rw [scaledAmplitude, liftPoint_eq]
  have h : (∑ i, pderiv i F ^ 2) = Core.gam F F := by
    simp only [Core.gam, sq]
  rw [h]
  rfl

/-- **Density formula at the origin.** For a real chaos of positive order `d` with unit
variance, twice the order times the relative first-moment deficit is the integral over
`r ∈ (0, 1)` of `r / √(1 - r^(2d)) · E[|A_r|² exp(-Q_r)]`. -/
theorem density_endpoint (hd : 0 < d) (hF : IsRealChaos d F)
    (hv : ∫ x, eval x F ^ 2 ∂gaussianMeasure n = 1) :
    2 * (d : ℝ) * (1 - (∫ x, |eval x F| ∂gaussianMeasure n) / √(2 / Real.pi)) =
      ∫ r in (0 : ℝ)..1, r / √(1 - r ^ (2 * d)) *
        ∫ p, ‖scaledAmplitude d F r p.1 p.2‖ ^ 2 *
          Real.exp (-((scaledLift d F r p.1 p.2).re ^ 2 / (1 - r ^ d) +
            (scaledLift d F r p.1 p.2).im ^ 2 / (1 + r ^ d)))
          ∂(gaussianMeasure n).prod (gaussianMeasure n) := by
  have hF' : Core.WienerChaos d F := ⟨hF.1, hF.2⟩
  have hv' : Core.gaussE n (F ^ 2) = 1 := by
    simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using hv
  have h := Core.Entropy.density_endpoint_core hF' hd hv'
  simp only [Core.Entropy.densityLim, Core.Entropy.quadForm, Core.Entropy.law] at h
  simp only [scaledLift_eq, scaledAmplitude_eq]
  exact h

/-- The density in `density_endpoint` is integrable on the unit interval; no variance
normalization is needed. -/
theorem density_endpoint_integrable (hd : 0 < d) (hF : IsRealChaos d F) :
    IntervalIntegrable (fun r ↦ r / √(1 - r ^ (2 * d)) *
        ∫ p, ‖scaledAmplitude d F r p.1 p.2‖ ^ 2 *
          Real.exp (-((scaledLift d F r p.1 p.2).re ^ 2 / (1 - r ^ d) +
            (scaledLift d F r p.1 p.2).im ^ 2 / (1 + r ^ d)))
          ∂(gaussianMeasure n).prod (gaussianMeasure n)) MeasureTheory.volume 0 1 := by
  convert Core.Entropy.densityLim_intervalIntegrable (F := F) ⟨hF.1, hF.2⟩ hd using 1
  funext r
  simp only [Core.Entropy.densityLim, Core.Entropy.quadForm, Core.Entropy.law, scaledLift_eq,
    scaledAmplitude_eq]
  rfl

end Chaos
