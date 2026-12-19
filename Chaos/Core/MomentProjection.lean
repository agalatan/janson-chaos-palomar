module

public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Moments of real Gaussian projections

A linear functional of a standard Gaussian vector has the same law as
a scalar normal multiplied by the Euclidean length of its coefficients.
This also covers the zero functional and the empty vector.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory ProbabilityTheory

namespace Chaos.Core.Moments

private lemma projection_law {m : ℕ} (u : Fin m → ℝ) :
    (stdGaussian m).map (fun a ↦ ∑ i, a i * u i) =
      (gaussianReal 0 1).map (fun z ↦ √(∑ i, u i ^ 2) * z) := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 u)
  have he : (fun a : Fin m → ℝ ↦ ∑ i, a i * u i) = L ∘ WithLp.toLp 2 := by
    funext a
    simp [L, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply]
  have hn : ‖L‖ ^ 2 = ∑ i, u i ^ 2 := by
    unfold L
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
  rw [stdGaussian, he, ← Measure.map_map L.continuous.measurable (by fun_prop),
    map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero, mul_one, ← hn,
    Real.sqrt_sq (norm_nonneg _), Real.toNNReal_of_nonneg (sq_nonneg _)]

/-- Every absolute moment of a Gaussian projection of order at least one is finite. -/
theorem projection_integrable {m : ℕ} (u : Fin m → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun a ↦ |∑ i, a i * u i| ^ p) (stdGaussian m) := by
  have hm : Measurable (fun a : Fin m → ℝ ↦ ∑ i, a i * u i) := by fun_prop
  apply (integrable_map_measure (g := fun z : ℝ ↦ |z| ^ p)
    (by fun_prop) hm.aemeasurable).mp
  rw [projection_law, gaussianReal_map_const_mul]
  have hi (r : ℝ) (v : NNReal) : Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal r v) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (zero_le_one.trans hp)] using
      (memLp_id_gaussianReal' (μ := r) (v := v) (ENNReal.ofReal p)
        ENNReal.ofReal_ne_top).integrable_norm_rpow'
  exact hi _ _

/-- The absolute moment of a projection factors into a Euclidean length to the
same power and the corresponding scalar Gaussian moment. -/
theorem projection_moment {m : ℕ} (u : Fin m → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ a, |∑ i, a i * u i| ^ p ∂stdGaussian m) =
      (√(∑ i, u i ^ 2)) ^ p * ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := by
  have hm : Measurable (fun a : Fin m → ℝ ↦ ∑ i, a i * u i) := by fun_prop
  have hi := (integrable_map_measure (g := fun z : ℝ ↦ |z| ^ p)
    (by fun_prop) hm.aemeasurable).mpr (projection_integrable u hp)
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, projection_law,
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
    (abs_nonneg _)]

end Chaos.Core.Moments
