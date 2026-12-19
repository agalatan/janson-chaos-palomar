module

public import Chaos.Core.EntropyFlow

@[expose] public section

/-!
# Spatial derivatives on the Gaussian ellipse

A coordinate update moves just one argument of every polynomial in the flow.
The phase and its bar derivative therefore use the same path rules, with a
real velocity in the first Gaussian vector and an imaginary velocity in the second.

Agent-ID: codex-4db8 · #1203
-/

namespace Chaos.Core.Entropy.Flow

open MvPolynomial Complex
open scoped ComplexConjugate

variable {n : ℕ} (f : Flow n) {q : ℝ}

private theorem val_direction (P : MvPolynomial (Fin n) ℂ) (i : Fin n)
    {c : ℝ → Sample n} {t : ℝ} {s : ℂ}
    (hz : ∀ j, HasDerivAt (fun r ↦ f.Z q (c r) j) (if j = i then s else 0) t) :
    HasDerivAt (fun r ↦ f.val P q (c r)) (f.val (pderiv i P) q (c t) * s) t := by
  refine (hasDerivAt_eval P (z := fun r ↦ f.Z q (c r))
    (z' := fun j ↦ if j = i then s else 0) hz).congr_deriv ?_
  rw [Finset.sum_eq_single i]
  · simp [val]
  · intro j _ hji
    simp [hji]
  · simp

private theorem G_direction (hq : 1 < q) (i : Fin n) {c : ℝ → Sample n} {t : ℝ} {s : ℂ}
    (hz : ∀ j, HasDerivAt (fun r ↦ f.Z q (c r) j) (if j = i then s else 0) t) :
    HasDerivAt (fun r ↦ f.G q (c r))
      (s * f.U i q (c t) + conj s * f.B i q (c t)) t :=
  spatial_path (f.val_direction f.H i hz) (f.val_direction f.A i hz) (f.denom hq.le (c t))

private theorem B_direction (hq : 1 < q) (i : Fin n) {c : ℝ → Sample n} {t : ℝ} {s : ℂ}
    (hz : ∀ j, HasDerivAt (fun r ↦ f.Z q (c r) j) (if j = i then s else 0) t) :
    HasDerivAt (fun r ↦ f.B i q (c r))
      (s * f.T i q (c t) + conj s * f.D i q (c t)) t :=
  back_path (P := fun r ↦ f.u i q (c r)) (f.val_direction f.H i hz)
    (f.val_direction f.A i hz) (f.val_direction (pderiv i f.H) i hz) (f.denom hq.le (c t))

private theorem Z_fst (q : ℝ) (i : Fin n) (x : Sample n) (j : Fin n) :
    HasDerivAt (fun t ↦ f.Z q (Function.update x.1 i t, x.2) j)
      (if j = i then (major (f.w i) q : ℂ) else 0) (x.1 i) := by
  by_cases h : j = i
  · subst j
    simp only [Z, ellipse, Function.update_self, ↓reduceIte]
    simpa only [ofReal_one, mul_one] using!
      (((hasDerivAt_id' (x.1 i)).ofReal_comp.const_mul (major (f.w i) q : ℂ)).add_const
        (I * minor (f.w i) q * x.2 i))
  · simp only [Z, Function.update_of_ne h, ite_eq_right h]
    exact hasDerivAt_const _ _

private theorem Z_snd (q : ℝ) (i : Fin n) (x : Sample n) (j : Fin n) :
    HasDerivAt (fun t ↦ f.Z q (x.1, Function.update x.2 i t) j)
      (if j = i then I * minor (f.w i) q else 0) (x.2 i) := by
  by_cases h : j = i
  · subst j
    simp only [Z, ellipse, Function.update_self, ↓reduceIte]
    simpa only [ofReal_one, mul_one] using!
      (((hasDerivAt_id' (x.2 i)).ofReal_comp.const_mul (I * minor (f.w i) q)).const_add
        (major (f.w i) q * (x.1 i : ℂ)))
  · simp only [Z, Function.update_of_ne h, ite_eq_right h]
    exact hasDerivAt_const _ _

/-- Differentiate the phase along a coordinate of the first real vector. -/
theorem G_fst (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.G q (Function.update x.1 i t, x.2))
      (alongX (major (f.w i) q) (f.U i q x) (f.B i q x)) (x.1 i) := by
  simpa only [Function.update_eq_self, conj_ofReal, alongX] using!
    f.G_direction hq i (c := fun t ↦ (Function.update x.1 i t, x.2)) (f.Z_fst q i x)

/-- Differentiate the phase along a coordinate of the second real vector. -/
theorem G_snd (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.G q (x.1, Function.update x.2 i t))
      (alongY (minor (f.w i) q) (f.U i q x) (f.B i q x)) (x.2 i) := by
  simpa only [Function.update_eq_self, map_mul, conj_I, conj_ofReal, neg_mul, alongY,
    sub_eq_add_neg] using!
    f.G_direction hq i (c := fun t ↦ (x.1, Function.update x.2 i t)) (f.Z_snd q i x)

/-- The first coordinate derivative of the bar part uses the cross and diagonal terms. -/
theorem B_fst (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.B i q (Function.update x.1 i t, x.2))
      (alongX (major (f.w i) q) (f.T i q x) (f.D i q x)) (x.1 i) := by
  simpa only [Function.update_eq_self, conj_ofReal, alongX] using!
    f.B_direction hq i (c := fun t ↦ (Function.update x.1 i t, x.2)) (f.Z_fst q i x)

/-- The second coordinate derivative of the bar part uses the imaginary velocity. -/
theorem B_snd (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.B i q (x.1, Function.update x.2 i t))
      (alongY (minor (f.w i) q) (f.T i q x) (f.D i q x)) (x.2 i) := by
  simpa only [Function.update_eq_self, map_mul, conj_I, conj_ofReal, neg_mul, alongY,
    sub_eq_add_neg] using!
    f.B_direction hq i (c := fun t ↦ (x.1, Function.update x.2 i t)) (f.Z_snd q i x)

end Chaos.Core.Entropy.Flow
