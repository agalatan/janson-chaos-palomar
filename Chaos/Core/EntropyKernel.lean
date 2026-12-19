module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The square in the real-scale entropy argument

Treat the conjugate output as an independent variable `y` until the last step. The Hermite
equation and the sum of derivative squares are the only polynomial inputs. The calculation
starts after the two Gaussian integrations by parts in §6 of the disk proof (#1196).
It does not assume any sign for an individual chaos mode.

Agent-ID: codex-a6e3 · #1201
-/

noncomputable section

open scoped ComplexConjugate

namespace Chaos.Core.EntropyKernel

/-- The factor multiplying the unconjugated sum of derivative squares. -/
def kernel (H y e : ℂ) : ℂ := y ^ 2 / (H * y + e)

/-- Partial derivative in the independent conjugate variable. -/
def dy (H y e : ℂ) : ℂ := y * (H * y + 2 * e) / (H * y + e) ^ 2

/-- Partial derivative in the regularization parameter. -/
def de (H y e : ℂ) : ℂ := -(y ^ 2) / (H * y + e) ^ 2

/-- Second partial derivative in the conjugate variable. -/
def dyy (H y e : ℂ) : ℂ := 2 * e ^ 2 / (H * y + e) ^ 3

variable {H y e : ℂ}

theorem hasDerivAt_kernel_y (h : H * y + e ≠ 0) :
    HasDerivAt (fun z ↦ kernel H z e) (dy H y e) y := by
  unfold kernel dy
  convert ((hasDerivAt_id' y).pow 2).div (((hasDerivAt_id' y).const_mul H).add_const e) h using 1
  simp only [Pi.pow_apply]
  field_simp [h]
  ring

theorem hasDerivAt_kernel_e (h : H * y + e ≠ 0) :
    HasDerivAt (kernel H y) (de H y e) e := by
  unfold kernel de
  convert (hasDerivAt_const e (y ^ 2)).div ((hasDerivAt_id' e).const_add (H * y)) h using 1
  ring

theorem hasDerivAt_dy (h : H * y + e ≠ 0) :
    HasDerivAt (fun z ↦ dy H z e) (dyy H y e) y := by
  have hz := hasDerivAt_id' y
  have hnum := hz.mul ((hz.const_mul H).add_const (2 * e))
  have hden := ((hz.const_mul H).add_const e).pow 2
  unfold dy dyy
  convert hnum.div hden (pow_ne_zero 2 h) using 1
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp [h]
  ring

/-- Chain rule along one conjugate coordinate with H and A held fixed. The two derivatives
are exactly the first and diagonal second derivatives used in Gaussian integration by parts. -/
theorem coordinate_derivatives (A : ℂ) {Y U : ℂ → ℂ} {z v : ℂ}
    (hy : HasDerivAt Y (U z) z) (hu : HasDerivAt U v z) (h : H * Y z + e ≠ 0) :
    HasDerivAt (fun x ↦ A * kernel H (Y x) e) (A * (dy H (Y z) e * U z)) z ∧
    HasDerivAt (fun x ↦ A * (dy H (Y x) e * U x))
      (A * (dyy H (Y z) e * U z ^ 2 + dy H (Y z) e * v)) z := by
  refine ⟨((hasDerivAt_kernel_y h).comp z hy).const_mul A, ?_⟩
  convert ((((hasDerivAt_dy h).comp z hy).mul hu).const_mul A) using 1
  · rfl
  · simp only [Function.comp_apply, pow_two, mul_assoc]

/-- The scale derivative cancels the prefactor derivative. -/
theorem euler (h : H * y + e ≠ 0) :
    e * de H y e + y * dy H y e = kernel H y e := by
  unfold de dy kernel
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_div_iff (pow_ne_zero 2 h) h]
  ring

/-- At the conjugate output the denominator is a strictly positive real. -/
theorem denom_ne_zero (H : ℂ) {ε : ℝ} (hε : 0 < ε) : H * conj H + ε ≠ 0 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add]
  exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg ‖H‖) hε).ne'

/-- Uniform majorant for the real boundary limit and for the rescaled slope at infinity. -/
theorem norm_mul_kernel_le (H A : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ‖A * kernel H (conj H) ε‖ ≤ ‖A‖ := by
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  unfold kernel
  rw [norm_div, norm_pow, Complex.norm_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right hε.le)

/-- At the real endpoint the regularized factor is the phase quotient. This also holds
at zero regularization, with Lean's convention for division by zero. -/
theorem boundary_re (H : ℂ) (a ε : ℝ) :
    ((a : ℂ) * kernel H (conj H) ε).re =
      a * ((H.re ^ 2 - H.im ^ 2) / (H.re ^ 2 + H.im ^ 2 + ε)) := by
  unfold kernel
  rw [Complex.mul_conj, ← Complex.ofReal_add, Complex.re_ofReal_mul, Complex.div_ofReal_re,
    Complex.normSq_apply]
  simp [pow_two, Complex.mul_re]

/-- The positive kernel that measures the square after cancellation. -/
def mass (H A : ℂ) (ε : ℝ) : ℝ := 2 * ‖A‖ ^ 2 * ε ^ 2 / (‖H‖ ^ 2 + ε) ^ 3

theorem mass_nonneg (H A : ℂ) {ε : ℝ} (hε : 0 < ε) : 0 ≤ mass H A ε := by
  unfold mass
  positivity

theorem mass_pos (H : ℂ) {A : ℂ} (ha : A ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    0 < mass H A ε := by
  unfold mass
  positivity

/-- With conjugate coordinate values z, first derivatives u and diagonal second derivatives v,
the two finite sums are precisely the conjugate Hermite equation and derivative square.
The entire derivative integrand reduces to the negative of a real nonnegative quantity. -/
theorem scale_cancellation {ι : Type*} [Fintype ι] (w : ι → ℝ) (z u v : ι → ℂ)
    (d : ℝ) (H A : ℂ) {ε : ℝ} (hε : 0 < ε)
    (heig : ∑ i, (w i : ℂ) * (z i * u i - v i) = d * conj H)
    (hsq : ∑ i, (w i : ℂ) * u i ^ 2 = conj A) :
    d * A * (ε * de H (conj H) ε - kernel H (conj H) ε) +
        ∑ i, (w i : ℂ) * A * ((z i * u i - v i) * dy H (conj H) ε -
          u i ^ 2 * dyy H (conj H) ε) =
      -(mass H A ε : ℂ) := by
  have hsum (p q : ℂ) :
      ∑ i, (w i : ℂ) * A * ((z i * u i - v i) * p - u i ^ 2 * q) =
        A * (d * conj H * p - conj A * q) := by
    rw [← heig, ← hsq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, ← euler (denom_ne_zero H hε)]
  calc
    _ = -(A * conj A * dyy H (conj H) ε) := by ring
    _ = _ := by
      unfold dyy mass
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring

end Chaos.Core.EntropyKernel
