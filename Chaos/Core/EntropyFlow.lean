module

public import Chaos.Core.EntropyPolynomial
public import Chaos.Core.EntropyScale
public import Chaos.Core.EntropyJet
public import Chaos.Core.EntropyGrowth

@[expose] public section

/-!
# Weighted polynomial interpolation

Use a fixed polynomial on the expanding complex Gaussian space. The logarithmic
derivative of its normalized phase splits into an infinitesimal rotation, a
Gaussian divergence and a nonpositive real square. All identities here are
pointwise, before taking expectations.

Agent-ID: codex-4db8 · #1203
-/

noncomputable section
namespace Chaos.Core.Entropy

open MvPolynomial Complex EntropyKernel
open scoped ComplexConjugate

/-- A complex eigenpolynomial of a positively weighted Ornstein–Uhlenbeck operator,
together with a positive regularization scale. -/
structure Flow (n : ℕ) where
  w : Fin n → ℕ
  hw : ∀ i, 0 < w i
  d : ℕ
  hd : 0 < d
  H : MvPolynomial (Fin n) ℂ
  eigen : ∑ i, C (w i : ℂ) * (X i * pderiv i H - pderiv i (pderiv i H)) = C (d : ℂ) * H
  ε : ℝ
  hε : 0 < ε

namespace Flow

variable {n : ℕ} (f : Flow n) {q : ℝ}

/-- The complex bilinear gradient square. No conjugates occur in this polynomial. -/
def A : MvPolynomial (Fin n) ℂ := ∑ i, C (f.w i : ℂ) * (pderiv i f.H) ^ 2

def Z (q : ℝ) (x : Sample n) (i : Fin n) : ℂ := ellipse (f.w i) q (x.1 i) (x.2 i)
def V (q : ℝ) (x : Sample n) (i : Fin n) : ℂ := speed (f.w i) q (x.1 i) (x.2 i)
def val (P : MvPolynomial (Fin n) ℂ) (q : ℝ) (x : Sample n) : ℂ := eval (f.Z q x) P
def reg (q : ℝ) : ℝ := f.ε * q ^ f.d
def reg' (q : ℝ) : ℝ := f.ε * (f.d * q ^ (f.d - 1))
def h := f.val f.H
def a := f.val f.A
def u (i : Fin n) := f.val (pderiv i f.H)
def v (i : Fin n) := f.val (pderiv i (pderiv i f.H))
def b (i : Fin n) := f.val (pderiv i f.A)
def G (q : ℝ) (x : Sample n) := f.a q x * kernel (f.h q x) (conj (f.h q x)) (f.reg q)
def U (i : Fin n) (q : ℝ) (x : Sample n) :=
  front (f.h q x) (f.a q x) (f.reg q) (f.u i q x) (f.b i q x)
def B (i : Fin n) (q : ℝ) (x : Sample n) :=
  back (f.h q x) (f.a q x) (f.reg q) (f.u i q x)
def T (i : Fin n) (q : ℝ) (x : Sample n) :=
  cross (f.h q x) (f.a q x) (f.reg q) (f.u i q x) (f.b i q x)
def D (i : Fin n) (q : ℝ) (x : Sample n) :=
  diagonal (f.h q x) (f.a q x) (f.reg q) (f.u i q x) (f.v i q x)
def G' (q : ℝ) (x : Sample n) : ℂ :=
  f.a q x * de (f.h q x) (conj (f.h q x)) (f.reg q) * f.reg' q +
    ∑ i, (f.V q x i * f.U i q x + conj (f.V q x i) * f.B i q x)
def remainder (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  rotation (f.w i) q * ((x.2 i : ℂ) * alongX (major (f.w i) q) (f.U i q x) (f.B i q x) -
    (x.1 i : ℂ) * alongY (minor (f.w i) q) (f.U i q x) (f.B i q x)) -
    (correction (f.w i) q (x.1 i) (x.2 i) * f.B i q x - f.D i q x)

theorem reg_pos (hq : 1 ≤ q) : 0 < f.reg q := by
  have : 0 < q := by linarith
  exact mul_pos f.hε (pow_pos this _)

theorem denom (hq : 1 ≤ q) (x : Sample n) :
    f.h q x * conj (f.h q x) + f.reg q ≠ 0 := denom_ne_zero _ (f.reg_pos hq)

theorem hasDerivAt_val (hq : 1 < q) (P : MvPolynomial (Fin n) ℂ) (x : Sample n) :
    HasDerivAt (fun t ↦ f.val P t x)
      (∑ i, f.val (pderiv i P) q x * f.V q x i) q :=
  hasDerivAt_eval P (z := fun t ↦ f.Z t x) (z' := f.V q x)
    (fun i ↦ hasDerivAt_ellipse (f.hw i) hq _ _)

theorem hasDerivAt_G (hq : 1 < q) (x : Sample n) :
    HasDerivAt (fun t ↦ f.G t x) (f.G' q x) q := by
  have hr : HasDerivAt f.reg (f.reg' q) q :=
    (hasDerivAt_pow f.d q).const_mul f.ε
  refine ((f.hasDerivAt_val hq f.A x).mul
    (kernel_path (f.hasDerivAt_val hq f.H x) hr.ofReal_comp (f.denom hq.le x))).congr_deriv ?_
  unfold G' U B front back h a b u
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  rw [← add_assoc, ← Finset.sum_add_distrib, add_comm]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem eqs (q : ℝ) (x : Sample n) :
    (∑ i, (f.w i : ℂ) * (conj (f.Z q x i) * conj (f.u i q x) - conj (f.v i q x))) =
      (f.d : ℂ) * conj (f.h q x) ∧
    (∑ i, (f.w i : ℂ) * conj (f.u i q x) ^ 2) = conj (f.a q x) := by
  have hn := congrArg (eval (f.Z q x)) f.eigen
  simp only [map_sum, map_mul, eval_C, map_sub, eval_X] at hn
  constructor
  · simpa only [map_sum, map_mul, map_sub, map_natCast] using! congrArg (conj : ℂ → ℂ) hn
  · simp only [a, A, u, val, map_sum, map_mul, map_pow, map_natCast]

private theorem reg_scale (q : ℝ) :
    (q : ℂ) * f.reg' q = (f.d : ℂ) * f.reg q := by
  unfold reg reg'
  have he : q ^ f.d = q ^ (f.d - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel f.hd]
  rw [he]
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- The nonpositive term in the interpolation is an exact square. The other
summands integrate to zero one coordinate at a time. -/
theorem square_identity (hq : 1 < q) (x : Sample n) :
    (q : ℂ) * f.G' q x - (f.d : ℂ) * f.G q x =
      -(mass (f.h q x) (f.a q x) (f.reg q) : ℂ) +
        ∑ i, (f.w i : ℂ) * f.remainder i q x := by
  obtain ⟨he, ha⟩ := f.eqs q x
  have hc := scale_cancellation (fun i ↦ (f.w i : ℝ)) (fun i ↦ conj (f.Z q x i))
    (fun i ↦ conj (f.u i q x)) (fun i ↦ conj (f.v i q x)) f.d (f.h q x) (f.a q x)
    (f.reg_pos hq.le) (by push_cast; exact he) (by push_cast; exact ha)
  push_cast at hc
  rw [← hc, add_assoc, ← Finset.sum_add_distrib]
  unfold G' G
  rw [mul_add, Finset.mul_sum, add_sub_right_comm]
  apply congrArg₂ (· + ·)
  · linear_combination f.a q x * de (f.h q x) (conj (f.h q x)) (f.reg q) * f.reg_scale q
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold V
    rw [split_speed (f.hw i) hq]
    unfold remainder Z B D back diagonal
    ring

end Flow
end Chaos.Core.Entropy
