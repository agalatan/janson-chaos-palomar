module

public import Chaos.Core.EntropyKernel
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Real path derivatives of the Gaussian phase

The bar derivative is treated as an ordinary real path derivative with
independent increments for a polynomial and its conjugate. These two rules
are sufficient for the first-order rotation method.

Agent-ID: codex-4db8 · #1203
-/

noncomputable section
namespace Chaos.Core.Entropy
open EntropyKernel Complex
open scoped ComplexConjugate

/-- Derivative of the kernel in its first argument. -/
def dh (H y e : ℂ) : ℂ := -(y ^ 3) / (H * y + e) ^ 2

/-- Derivative of the bar kernel in its first argument. -/
def dhy (H y e : ℂ) : ℂ := -(y ^ 2 * (H * y + 3 * e)) / (H * y + e) ^ 3

theorem conj_path {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ conj (f s)) (conj f') t :=
  conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

variable {H A P E : ℝ → ℂ} {t : ℝ} {h a p e : ℂ}

theorem kernel_path (hh : HasDerivAt H h t) (he : HasDerivAt E e t)
    (hn : H t * conj (H t) + E t ≠ 0) :
    HasDerivAt (fun s ↦ kernel (H s) (conj (H s)) (E s))
      (dh (H t) (conj (H t)) (E t) * h + dy (H t) (conj (H t)) (E t) * conj h +
        de (H t) (conj (H t)) (E t) * e) t := by
  have hy := conj_path hh
  refine ((hy.pow 2).div ((hh.mul hy).add he) hn).congr_deriv ?_
  unfold dh dy de
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  field_simp [hn]
  ring

theorem dy_path (hh : HasDerivAt H h t) {r : ℂ} (hn : H t * conj (H t) + r ≠ 0) :
    HasDerivAt (fun s ↦ dy (H s) (conj (H s)) r)
      (dhy (H t) (conj (H t)) r * h + dyy (H t) (conj (H t)) r * conj h) t := by
  have hy := conj_path hh
  have hm := hh.mul hy
  refine ((hy.mul (hm.add_const (2 * r))).div ((hm.add_const r).pow 2)
    (pow_ne_zero 2 hn)).congr_deriv ?_
  unfold dhy dyy
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp [hn]
  ring

/-- Holomorphic part of the spatial derivative. -/
def front (H A e h a : ℂ) : ℂ :=
  a * kernel H (conj H) e + A * dh H (conj H) e * h

/-- Antiholomorphic part of the spatial derivative. -/
def back (H A e h : ℂ) : ℂ := A * dy H (conj H) e * conj h

/-- Holomorphic derivative of the antiholomorphic part. -/
def cross (H A e h a : ℂ) : ℂ :=
  (a * dy H (conj H) e + A * dhy H (conj H) e * h) * conj h

/-- Only this diagonal second derivative survives integration by parts. -/
def diagonal (H A e h p : ℂ) : ℂ :=
  A * (dyy H (conj H) e * conj h ^ 2 + dy H (conj H) e * conj p)

theorem spatial_path {u r : ℂ} (hh : HasDerivAt H (h * u) t)
    (ha : HasDerivAt A (a * u) t) (hn : H t * conj (H t) + r ≠ 0) :
    HasDerivAt (fun s ↦ A s * kernel (H s) (conj (H s)) r)
      (u * front (H t) (A t) r h a + conj u * back (H t) (A t) r h) t := by
  refine (ha.mul (kernel_path hh (hasDerivAt_const t r) hn)).congr_deriv ?_
  unfold front back
  rw [map_mul]
  ring

theorem back_path {u r : ℂ} (hh : HasDerivAt H (P t * u) t)
    (ha : HasDerivAt A (a * u) t) (hp : HasDerivAt P (p * u) t)
    (hn : H t * conj (H t) + r ≠ 0) :
    HasDerivAt (fun s ↦ back (H s) (A s) r (P s))
      (u * cross (H t) (A t) r (P t) a + conj u * diagonal (H t) (A t) r (P t) p) t := by
  refine ((ha.mul (dy_path hh hn)).mul (conj_path hp)).congr_deriv ?_
  unfold cross diagonal
  simp only [Pi.mul_apply, map_mul]
  ring

end Chaos.Core.Entropy
