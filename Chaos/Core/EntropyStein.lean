module

public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Complex Stein identities for the Gaussian interpolation

On a pair of independent standard Gaussian vectors, coordinate integration by parts
annihilates the infinitesimal rotation and moves the two scale coefficients onto
the directional derivatives.

Agent-ID: codex-4db8 · #1203
-/

open MeasureTheory Complex

namespace Chaos.Core.Entropy

variable {n : ℕ}

/-- The real coordinate identity applied to the two parts of a complex test. -/
theorem stein_coordinate_complex (i : Fin n) (F D : (Fin n → ℝ) → ℂ)
    (hF : Integrable F (stdGaussian n)) (hD : Integrable D (stdGaussian n))
    (hxF : Integrable (fun x ↦ (x i : ℂ) * F x) (stdGaussian n))
    (hderiv : ∀ x, HasDerivAt (fun t ↦ F (Function.update x i t)) (D x) (x i)) :
    ∫ x, D x ∂stdGaussian n = ∫ x, (x i : ℂ) * F x ∂stdGaussian n := by
  have aux (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, D x ∂stdGaussian n) = L (∫ x, (x i : ℂ) * F x ∂stdGaussian n) := by
    rw [← L.integral_comp_comm hD, ← L.integral_comp_comm hxF]
    have h := L.integrable_comp hxF
    simp only [← Complex.real_smul, map_smul, smul_eq_mul] at h ⊢
    exact stein_coordinate i (fun x ↦ L (F x)) (fun x ↦ L (D x))
      (L.integrable_comp hF) (L.integrable_comp hD) h
      (fun x ↦ L.hasFDerivAt.comp_hasDerivAt (x i) (hderiv x))
  exact Complex.ext (aux reCLM) (aux imCLM)

local notation "Ω" => ((Fin n → ℝ) × (Fin n → ℝ))
local notation "γ" => Measure.prod (stdGaussian n) (stdGaussian n)

/-- Integrate by parts in the first member of an independent Gaussian pair. -/
theorem stein_fst (i : Fin n) (F D : Ω → ℂ)
    (hF : Integrable F γ) (hD : Integrable D γ)
    (hxF : Integrable (fun z ↦ (z.1 i : ℂ) * F z) γ)
    (hderiv : ∀ z : Ω, HasDerivAt (fun t ↦ F (Function.update z.1 i t, z.2)) (D z) (z.1 i)) :
    ∫ z, D z ∂γ = ∫ z, (z.1 i : ℂ) * F z ∂γ := by
  rw [integral_prod_symm _ hD, integral_prod_symm _ hxF]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_left_ae, hD.prod_left_ae, hxF.prod_left_ae] with y h₁ h₂ h₃
  exact stein_coordinate_complex i (fun x ↦ F (x, y)) (fun x ↦ D (x, y))
    h₁ h₂ h₃ (fun x ↦ hderiv (x, y))

/-- Integrate by parts in the second member of an independent Gaussian pair. -/
theorem stein_snd (i : Fin n) (F D : Ω → ℂ)
    (hF : Integrable F γ) (hD : Integrable D γ)
    (hyF : Integrable (fun z ↦ (z.2 i : ℂ) * F z) γ)
    (hderiv : ∀ z : Ω, HasDerivAt (fun t ↦ F (z.1, Function.update z.2 i t)) (D z) (z.2 i)) :
    ∫ z, D z ∂γ = ∫ z, (z.2 i : ℂ) * F z ∂γ := by
  rw [integral_prod _ hD, integral_prod _ hyF]
  refine integral_congr_ae ?_
  filter_upwards [hF.prod_right_ae, hD.prod_right_ae, hyF.prod_right_ae] with x h₁ h₂ h₃
  exact stein_coordinate_complex i (fun y ↦ F (x, y)) (fun y ↦ D (x, y))
    h₁ h₂ h₃ (fun y ↦ hderiv (x, y))

/-- The expected infinitesimal rotation vanishes, without assuming mixed partials. -/
theorem integral_rotation (i : Fin n) (G Gx Gy : Ω → ℂ)
    (hyG : Integrable (fun z ↦ (z.2 i : ℂ) * G z) γ)
    (hxG : Integrable (fun z ↦ (z.1 i : ℂ) * G z) γ)
    (hyGx : Integrable (fun z ↦ (z.2 i : ℂ) * Gx z) γ)
    (hxGy : Integrable (fun z ↦ (z.1 i : ℂ) * Gy z) γ)
    (hxyG : Integrable (fun z ↦ (z.1 i : ℂ) * ((z.2 i : ℂ) * G z)) γ)
    (hderivX : ∀ z : Ω, HasDerivAt (fun t ↦ G (Function.update z.1 i t, z.2)) (Gx z) (z.1 i))
    (hderivY : ∀ z : Ω, HasDerivAt (fun t ↦ G (z.1, Function.update z.2 i t)) (Gy z) (z.2 i)) :
    ∫ z, (z.2 i : ℂ) * Gx z - (z.1 i : ℂ) * Gy z ∂γ = 0 := by
  have hyxG : Integrable (fun z ↦ (z.2 i : ℂ) * ((z.1 i : ℂ) * G z)) γ :=
    hxyG.congr (Filter.Eventually.of_forall fun _ ↦ mul_left_comm _ _ _)
  rw [integral_sub hyGx hxGy, sub_eq_zero]
  rw [stein_fst i _ _ hyG hyGx hxyG (fun z ↦ (hderivX z).const_mul (z.2 i : ℂ)),
      stein_snd i _ _ hxG hxGy hyxG (fun z ↦ (hderivY z).const_mul (z.1 i : ℂ))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_left_comm _ _ _)

/-- Move the two rescaled Gaussian coordinates onto the derivatives of a complex test. -/
theorem integral_scale (i : Fin n) (a b : ℝ) (B Bx By : Ω → ℂ)
    (hB : Integrable B γ) (hBx : Integrable Bx γ) (hBy : Integrable By γ)
    (hxB : Integrable (fun z ↦ (z.1 i : ℂ) * B z) γ)
    (hyB : Integrable (fun z ↦ (z.2 i : ℂ) * B z) γ)
    (hderivX : ∀ z : Ω, HasDerivAt (fun t ↦ B (Function.update z.1 i t, z.2)) (Bx z) (z.1 i))
    (hderivY : ∀ z : Ω, HasDerivAt (fun t ↦ B (z.1, Function.update z.2 i t)) (By z) (z.2 i)) :
    ∫ z, ((z.1 i : ℂ) / (2 * a) + I * (z.2 i : ℂ) / (2 * b)) * B z ∂γ =
      ∫ z, Bx z / (2 * a) + I * By z / (2 * b) ∂γ := by
  simp only [add_mul, div_mul_eq_mul_div, mul_assoc]
  rw [integral_add (hxB.div_const _) ((hyB.const_mul I).div_const _),
      integral_add (hBx.div_const _) ((hBy.const_mul I).div_const _)]
  simp only [integral_div, integral_const_mul, stein_fst i B Bx hB hBx hxB hderivX,
    stein_snd i B By hB hBy hyB hderivY]

end Chaos.Core.Entropy
