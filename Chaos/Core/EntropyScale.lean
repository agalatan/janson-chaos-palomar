module

public import Mathlib

@[expose] public section

/-!
# Elliptic Gaussian scaling by infinitesimal rotations

The real and imaginary variances grow at the same speed. Subtracting a rotation
of the two Gaussian coordinates removes the holomorphic spatial derivative.
One Stein integration of the remaining term will only differentiate the
antiholomorphic derivative. This avoids computing any mixed Hessian.

Agent-ID: codex-4db8 · #1203
-/

noncomputable section
namespace Chaos.Core.Entropy

open Complex
open scoped ComplexConjugate

/-- Real part of the elliptical scale at a positive integer weight. -/
def major (w : ℕ) (q : ℝ) : ℝ := √((q ^ w + 1) / 2)

/-- Imaginary part, zero at the real boundary. -/
def minor (w : ℕ) (q : ℝ) : ℝ := √((q ^ w - 1) / 2)

variable {w : ℕ} {q : ℝ}

theorem major_pos (w : ℕ) (hq : 1 ≤ q) : 0 < major w q := by
  have : 0 < q := by linarith
  unfold major
  positivity

theorem minor_pos (hw : 0 < w) (hq : 1 < q) : 0 < minor w q :=
  Real.sqrt_pos.2 (half_pos (sub_pos.2 (one_lt_pow₀ hq hw.ne')))

theorem hasDerivAt_major (w : ℕ) (hq : 1 < q) :
    HasDerivAt (major w) (w * q ^ (w - 1) / (4 * major w q)) q := by
  have : 0 < q := by linarith
  exact ((((hasDerivAt_pow w q).add_const 1).div_const 2).sqrt (by positivity)).congr_deriv
    (by unfold major; ring)

theorem hasDerivAt_minor (hw : 0 < w) (hq : 1 < q) :
    HasDerivAt (minor w) (w * q ^ (w - 1) / (4 * minor w q)) q := by
  exact ((((hasDerivAt_pow w q).sub_const 1).div_const 2).sqrt
    (half_pos (sub_pos.2 (one_lt_pow₀ hq hw.ne'))).ne').congr_deriv (by unfold minor; ring)

/-- A single complex coordinate and its derivative with respect to the real scale. -/
def ellipse (w : ℕ) (q x y : ℝ) : ℂ := major w q * (x : ℂ) + I * minor w q * y

def speed (w : ℕ) (q x y : ℝ) : ℂ :=
  (w : ℂ) * (q : ℂ) ^ (w - 1) / (4 * major w q) * x +
  I * ((w : ℂ) * (q : ℂ) ^ (w - 1) / (4 * minor w q)) * y

@[simp] theorem ellipse_one (w : ℕ) (x y : ℝ) : ellipse w 1 x y = x := by
  norm_num [ellipse, major, minor]

theorem hasDerivAt_ellipse (hw : 0 < w) (hq : 1 < q) (x y : ℝ) :
    HasDerivAt (fun t ↦ ellipse w t x y) (speed w q x y) q := by
  have h := ((hasDerivAt_major w hq).ofReal_comp.mul_const (x : ℂ)).add
    (((hasDerivAt_minor hw hq).ofReal_comp.const_mul I).mul_const (y : ℂ))
  simpa only [ellipse, speed, ofReal_div, ofReal_mul, ofReal_pow, ofReal_natCast,
    ofReal_ofNat] using! h

/-- The rotation coefficient after factoring out the coordinate weight. -/
def rotation (w : ℕ) (q : ℝ) : ℂ :=
  I * (q : ℂ) ^ w / (4 * major w q * minor w q)

def correction (w : ℕ) (q x y : ℝ) : ℂ :=
  (x : ℂ) / (2 * major w q) + I * y / (2 * minor w q)

/-- The first coordinate derivative of a test with Wirtinger derivatives U and B. -/
def alongX (a : ℝ) (U B : ℂ) : ℂ := a * U + a * B

/-- The second coordinate derivative of the same test. -/
def alongY (b : ℝ) (U B : ℂ) : ℂ := I * b * U - I * b * B

theorem recover_bar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (U B : ℂ) :
    alongX a U B / (2 * a) + I * alongY b U B / (2 * b) = B := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  unfold alongX alongY
  field_simp
  ring_nf
  simp [I_sq]
  ring

private theorem rotation_algebra {a b k : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha2 : 2 * a ^ 2 = k + 1) (hb2 : 2 * b ^ 2 = k - 1) (x y U B : ℂ) :
    (k / (4 * a) * x + I * (k / (4 * b)) * y) * U +
    (k / (4 * a) * x - I * (k / (4 * b)) * y) * B =
    I * k / (4 * a * b) * (y * (a * U + a * B) - x * (I * b * U - I * b * B)) +
      (a * x - I * b * y - (x / (2 * a) + I * y / (2 * b))) * B := by
  have hx : k / (2 * a) = a - 1 / (2 * a) := by
    field_simp
    linear_combination -ha2
  have hy : k / (2 * b) = b + 1 / (2 * b) := by
    field_simp
    linear_combination -hb2
  calc
    _ = I * k / (4 * a * b) * (y * (a * U + a * B) - x * (I * b * U - I * b * B)) +
        (k / (2 * a) * x - I * (k / (2 * b)) * y) * B := by
          field_simp
          ring_nf
          simp [I_sq]
          ring
    _ = _ := by rw [hx, hy]; ring

/-- Pointwise decomposition of the logarithmic scale derivative. The rotation has
zero integral, and the correction integrates to the second bar derivative. -/
theorem split_speed (hw : 0 < w) (hq : 1 < q) (x y : ℝ) (U B : ℂ) :
    (q : ℂ) * (speed w q x y * U + conj (speed w q x y) * B) =
    (w : ℂ) * (rotation w q * ((y : ℂ) * alongX (major w q) U B -
      (x : ℂ) * alongY (minor w q) U B) +
      (conj (ellipse w q x y) - correction w q x y) * B) := by
  have hk : (q : ℂ) ^ w = (q : ℂ) ^ (w - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hw]
  have hq0 : 0 < q := by linarith
  have ha : 2 * (major w q : ℂ) ^ 2 = (q : ℂ) ^ w + 1 := by
    norm_cast
    unfold major
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hb : 2 * (minor w q : ℂ) ^ 2 = (q : ℂ) ^ w - 1 := by
    norm_cast
    unfold minor
    rw [Real.sq_sqrt (half_pos (sub_pos.2 (one_lt_pow₀ hq hw.ne'))).le]
    ring
  have h := rotation_algebra (ofReal_ne_zero.mpr (major_pos w hq.le).ne')
    (ofReal_ne_zero.mpr (minor_pos hw hq).ne') ha hb x y U B
  simp only [speed, ellipse, alongX, alongY, rotation, correction, map_add, map_mul, map_div₀,
    map_pow, map_natCast, map_ofNat, conj_ofReal, conj_I, neg_mul, ← sub_eq_add_neg]
  rw [← h, hk]
  ring

end Chaos.Core.Entropy
