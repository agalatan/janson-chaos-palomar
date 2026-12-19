module

public import Chaos.VectorMoments
public import Chaos.Core.MomentTrace

@[expose] public section

/-!
# Gaussian vectors with given covariance against the isotropic Gaussian

For a positive semidefinite matrix `C` and a standard Gaussian vector `a` in `ℝ^m`, the
vector `Z_C = C^{1/2} a` has `|Z_C|² = a ⬝ᵥ C *ᵥ a`. With the trace fixed, its absolute
moments lie below those of the isotropic Gaussian for `1 ≤ p < 2` and above them for
`2 < p`. For `p ≠ 2` they agree exactly when `C` is scalar.

For a vector of real chaoses of one order the covariance quadratic form is the reference
of `vector_moment_compare`, and the two comparisons combine into the chain
`E|U|^p ≤ E|Z_C|^p ≤ (tr C / m)^{p/2} E χ_m^p` (reversed for `p > 2`).

Agent-ID: claude-b9ee · #1417
-/

open MeasureTheory MvPolynomial Matrix

namespace Chaos

open Chaos.Core Chaos.Core.Moments

variable {m n d : ℕ} {p : ℝ}

/-- A Gaussian vector with covariance `C` compared with the isotropic Gaussian of the same
trace. The left integral is `E|C^{1/2} a|^p`; the right one is `E χ_m^p` scaled by
`(tr C / m)^{p/2}`. For `p ≠ 2` the gap vanishes exactly for the scalar matrix
`(tr C / m) • 1`. -/
theorem gaussian_moment_trace (hm : 0 < m) {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C.PosSemidef) (hp : 1 ≤ p) :
    let gap := (p - 2) * ((∫ a, (√(a ⬝ᵥ C *ᵥ a)) ^ p ∂gaussianMeasure m) -
      (√(C.trace / m)) ^ p * ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂gaussianMeasure m)
    0 ≤ gap ∧ (gap = 0 ↔ p = 2 ∨ C = (C.trace / m) • 1) :=
  trace_moment hm hC hp

/-- The projection variance of a polynomial vector is the quadratic form of its
covariance matrix. -/
theorem projection_variance_eq (F : Fin m → MvPolynomial (Fin n) ℝ) (a : Fin m → ℝ) :
    (∫ x, (∑ i, a i * eval x (F i)) ^ 2 ∂gaussianMeasure n) =
      a ⬝ᵥ (Matrix.of fun i j ↦ ∫ x, eval x (F i) * eval x (F j) ∂gaussianMeasure n) *ᵥ a := by
  have hv : varianceForm F a = ∫ x, (∑ i, a i * eval x (F i)) ^ 2 ∂gaussianMeasure n := by
    simp only [varianceForm, gaussE_apply, linearCombination, map_pow, map_sum,
      map_mul, eval_C, gaussianMeasure, stdGaussian]
  rw [← hv, varianceForm_eq_sum, quadForm_eq]
  simp only [gaussE_apply, map_mul, Matrix.of_apply, gaussianMeasure, stdGaussian]

/-- The covariance matrix of a polynomial vector is positive semidefinite. -/
theorem covariance_posSemidef (F : Fin m → MvPolynomial (Fin n) ℝ) :
    (Matrix.of fun i j ↦ ∫ x, eval x (F i) * eval x (F j) ∂gaussianMeasure n).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.ext fun i j ↦ by simp [mul_comm]) fun a ↦ ?_
  rw [star_trivial, ← projection_variance_eq]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- The full chain for a vector of real chaoses of one positive order with covariance `C`:
the vector moment, the Gaussian vector with covariance `C` and the isotropic Gaussian of the
same trace. The total gap is nonnegative. It is positive for `p ≠ 2` if the order exceeds
one and some component is nonzero, or if `C` is not scalar. -/
theorem vector_moment_trace {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hm : 0 < m) (hd : 0 < d) (hF : ∀ i, IsRealChaos d (F i)) (hp : 1 ≤ p) :
    let C := Matrix.of fun i j ↦ ∫ x, eval x (F i) * eval x (F j) ∂gaussianMeasure n
    let gap := (p - 2) * ((∫ x, (√(∑ i, eval x (F i) ^ 2)) ^ p ∂gaussianMeasure n) -
      (√(C.trace / m)) ^ p * ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂gaussianMeasure m)
    0 ≤ gap ∧ (1 < d → p ≠ 2 → (∃ i, F i ≠ 0) → 0 < gap) ∧
      (p ≠ 2 → C ≠ (C.trace / m) • 1 → 0 < gap) := by
  intro C gap
  have h₁ := vector_moment_compare hd hF hp
  simp only [projection_variance_eq] at h₁
  have h₂ := gaussian_moment_trace hm (covariance_posSemidef F) hp
  set X := ∫ x, (√(∑ i, eval x (F i) ^ 2)) ^ p ∂gaussianMeasure n
  set Y := ∫ a, (√(a ⬝ᵥ C *ᵥ a)) ^ p ∂gaussianMeasure m
  set Z := (√(C.trace / m)) ^ p * ∫ a, (√(∑ i, a i ^ 2)) ^ p ∂gaussianMeasure m
  have hsplit : gap = (p - 2) * (X - Y) + (p - 2) * (Y - Z) := by
    simp only [gap]
    ring
  refine ⟨?_, fun hd' hp' hn ↦ ?_, fun hp' hC ↦ ?_⟩
  · rw [hsplit]
    exact add_nonneg h₁.1 h₂.1
  · rw [hsplit]
    exact add_pos_of_pos_of_nonneg (h₁.2 hd' hp' hn) h₂.1
  · have hne : (p - 2) * (Y - Z) ≠ 0 := fun h ↦ by
      rcases h₂.2.mp h with h | h
      · exact hp' h
      · exact hC h
    rw [hsplit]
    exact add_pos_of_nonneg_of_pos h₁.1 (lt_of_le_of_ne h₂.1 (Ne.symm hne))
