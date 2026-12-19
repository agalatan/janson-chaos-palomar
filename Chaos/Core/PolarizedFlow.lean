module

public import Chaos.Core.PolarizedIsometry
public import Chaos.Core.MomentPhase
public import Chaos.Core.MomentBoundary

@[expose] public section

/-!
# Polarized holomorphic Gaussian phase interpolation

Replacing the squared-gradient prefactor `A_q` in the regularized phase flow by any complex
polynomial `P` preserves both the infinitesimal-rotation cancellation and the paired Gaussian
integration by parts, leaving `-P(Z_q) · conj(A_q) · dyy(H_q, conj(H_q), ε q^d)`. When `P` is the
lift of a real Wiener chaos `M ∈ ℋ_k` with `k < 2 d`, exact `L²` scaling `E[‖M(Z_q)‖²] = q^k ‖M‖₂²`
combined with Young's inequality along `q ∈ (1, ∞)` bounds any linear combination of regularized
phases `∑ c_i φ_{a_i}(F)` against the corresponding bump majorant of `phaseRegularized d F`.

Agent-ID: gemini-753f · #1264
-/

noncomputable section
namespace Chaos.Core

open MeasureTheory MvPolynomial Complex Filter Entropy EntropyKernel Moments
open ProbabilityTheory hiding stdGaussian
open scoped ComplexConjugate Topology

namespace Entropy

private theorem polarized_scale_cancellation {ι : Type*} [Fintype ι] (w : ι → ℝ) (z u v : ι → ℂ)
    (d : ℝ) (H A M : ℂ) {ε : ℝ} (hε : 0 < ε)
    (heig : ∑ i, (w i : ℂ) * (z i * u i - v i) = d * conj H)
    (hsq : ∑ i, (w i : ℂ) * u i ^ 2 = conj A) :
    d * M * (ε * de H (conj H) ε - EntropyKernel.kernel H (conj H) ε) +
        ∑ i, (w i : ℂ) * M * ((z i * u i - v i) * dy H (conj H) ε -
          u i ^ 2 * dyy H (conj H) ε) =
      -(M * conj A * dyy H (conj H) ε) := by
  have hsum (p q : ℂ) :
      ∑ i, (w i : ℂ) * M * ((z i * u i - v i) * p - u i ^ 2 * q) =
        M * (d * conj H * p - conj A * q) := by
    rw [← heig, ← hsq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← euler (denom_ne_zero H hε)]
  ring

private theorem dyy_eq_bump (H : ℂ) {q e : ℝ} (d : ℕ) (hq : 0 < q) (he : 0 < e) :
    dyy H (conj H) ((e * q ^ d : ℝ) : ℂ) = ((bump e (‖H‖ ^ 2 / q ^ d) / q ^ d : ℝ) : ℂ) := by
  have hqd : 0 < q ^ d := pow_pos hq d
  have hreal : 2 * (e * q ^ d) ^ 2 / (‖H‖ ^ 2 + e * q ^ d) ^ 3 =
      2 * e ^ 2 / (‖H‖ ^ 2 / q ^ d + e) ^ 3 / q ^ d := by
    have hden : ‖H‖ ^ 2 / q ^ d + e = (‖H‖ ^ 2 + e * q ^ d) / q ^ d := by field_simp
    rw [hden]
    have hpos : ‖H‖ ^ 2 + e * q ^ d ≠ 0 := (by positivity : 0 < ‖H‖ ^ 2 + e * q ^ d).ne'
    field_simp
  unfold dyy bump
  rw [mul_conj, normSq_eq_norm_sq, ← hreal]
  push_cast
  rfl

namespace Flow

variable {n : ℕ} (f : Flow n) (P : MvPolynomial (Fin n) ℂ) {q : ℝ}

/-- Polarized regularized-phase integrand with prefactor polynomial `P`. -/
def GP (q : ℝ) (x : Sample n) : ℂ :=
  f.val P q x * EntropyKernel.kernel (f.h q x) (conj (f.h q x)) (f.reg q)

def UP (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  front (f.h q x) (f.val P q x) (f.reg q) (f.u i q x) (f.val (pderiv i P) q x)

def BP (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  back (f.h q x) (f.val P q x) (f.reg q) (f.u i q x)

def TP (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  cross (f.h q x) (f.val P q x) (f.reg q) (f.u i q x) (f.val (pderiv i P) q x)

def DP (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  diagonal (f.h q x) (f.val P q x) (f.reg q) (f.u i q x) (f.v i q x)

def GP' (q : ℝ) (x : Sample n) : ℂ :=
  f.val P q x * de (f.h q x) (conj (f.h q x)) (f.reg q) * f.reg' q +
    ∑ i, (f.V q x i * f.UP P i q x + conj (f.V q x i) * f.BP P i q x)

def remainderP (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  rotation (f.w i) q * ((x.2 i : ℂ) * alongX (major (f.w i) q) (f.UP P i q x) (f.BP P i q x) -
    (x.1 i : ℂ) * alongY (minor (f.w i) q) (f.UP P i q x) (f.BP P i q x)) -
    (correction (f.w i) q (x.1 i) (x.2 i) * f.BP P i q x - f.DP P i q x)

theorem hasDerivAt_GP (hq : 1 < q) (x : Sample n) :
    HasDerivAt (fun t ↦ f.GP P t x) (f.GP' P q x) q := by
  have hr : HasDerivAt f.reg (f.reg' q) q := (hasDerivAt_pow f.d q).const_mul f.ε
  refine ((f.hasDerivAt_val hq P x).mul
    (kernel_path (f.hasDerivAt_val hq f.H x) hr.ofReal_comp (f.denom hq.le x))).congr_deriv ?_
  unfold GP' UP BP front back h u
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
  rw [← add_assoc, ← Finset.sum_add_distrib, add_comm]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem eqs_P (q : ℝ) (x : Sample n) :
    (∑ i, (f.w i : ℂ) * (conj (f.Z q x i) * conj (f.u i q x) - conj (f.v i q x))) =
      (f.d : ℂ) * conj (f.h q x) ∧
    (∑ i, (f.w i : ℂ) * conj (f.u i q x) ^ 2) = conj (f.a q x) := by
  have hn := congrArg (eval (f.Z q x)) f.eigen
  simp only [map_sum, map_mul, eval_C, map_sub, eval_X] at hn
  constructor
  · simpa only [map_sum, map_mul, map_sub, map_natCast] using! congrArg (conj : ℂ → ℂ) hn
  · simp only [a, A, u, val, map_sum, map_mul, map_pow, map_natCast]

private theorem reg_scale_P (q : ℝ) :
    (q : ℂ) * f.reg' q = (f.d : ℂ) * f.reg q := by
  unfold reg reg'
  have he : q ^ f.d = q ^ (f.d - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel f.hd]
  rw [he]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem polarized_identity (hq : 1 < q) (x : Sample n) :
    (q : ℂ) * f.GP' P q x - (f.d : ℂ) * f.GP P q x =
      -(f.val P q x * conj (f.a q x) * dyy (f.h q x) (conj (f.h q x)) (f.reg q)) +
        ∑ i, (f.w i : ℂ) * f.remainderP P i q x := by
  obtain ⟨he, ha⟩ := f.eqs_P q x
  have hc := polarized_scale_cancellation (fun i ↦ (f.w i : ℝ)) (fun i ↦ conj (f.Z q x i))
    (fun i ↦ conj (f.u i q x)) (fun i ↦ conj (f.v i q x)) f.d (f.h q x) (f.a q x)
    (f.val P q x) (f.reg_pos hq.le) (by push_cast; exact he) (by push_cast; exact ha)
  push_cast at hc
  rw [← hc, add_assoc, ← Finset.sum_add_distrib]
  unfold GP' GP
  rw [mul_add, Finset.mul_sum, add_sub_right_comm]
  apply congrArg₂ (· + ·)
  · linear_combination f.val P q x * de (f.h q x) (conj (f.h q x)) (f.reg q) * f.reg_scale_P q
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold V
    rw [split_speed (f.hw i) hq]
    unfold remainderP Z BP DP back diagonal
    ring

section domination

variable {s : Set ℝ}

theorem regular_GP (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) : Regular s (f.GP P) := by
  have h := f.regular_div hs hl ((f.regular_val hs f.H).conj.pow 2) 1
  simp only [pow_one] at h
  exact (f.regular_val hs P).mul h

theorem regular_UP (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.UP P i) := by
  have h := f.regular_val hs f.H
  have hk := f.regular_div hs hl (h.conj.pow 2) 1
  simp only [pow_one] at hk
  exact ((f.regular_val hs (pderiv i P)).mul hk).add
    (((f.regular_val hs P).mul (f.regular_div hs hl (h.conj.pow 3).neg 2)).mul
      (f.regular_val hs (pderiv i f.H)))

theorem regular_BP (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.BP P i) :=
  ((f.regular_val hs P).mul (f.regular_dy hs hl)).mul
    (f.regular_val hs (pderiv i f.H)).conj

theorem regular_TP (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.TP P i) := by
  have h := f.regular_val hs f.H
  have hu := f.regular_val hs (pderiv i f.H)
  have hc := f.regular_div hs hl (((h.conj.pow 2).mul
    ((h.mul h.conj).add ((Regular.const 3).mul (f.regular_reg hs)))).neg) 3
  exact (((f.regular_val hs (pderiv i P)).mul (f.regular_dy hs hl)).add
    (((f.regular_val hs P).mul hc).mul hu)).mul hu.conj

theorem regular_DP (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.DP P i) := by
  have hu := f.regular_val hs (pderiv i f.H)
  have hv := f.regular_val hs (pderiv i (pderiv i f.H))
  have hd := f.regular_div hs hl ((Regular.const 2).mul ((f.regular_reg hs).pow 2)) 3
  exact (f.regular_val hs P).mul ((hd.mul (hu.conj.pow 2)).add
    ((f.regular_dy hs hl).mul hv.conj))

theorem regular_GP' (hs : IsCompact s) (hl : ∀ t ∈ s, 1 < t) : Regular s (f.GP' P) := by
  have hl' : ∀ t ∈ s, 1 ≤ t := fun t ht ↦ (hl t ht).le
  have hr : Regular s (fun q (_ : Sample n) ↦ (f.reg' q : ℂ)) :=
    Regular.of_continuousOn hs (by unfold reg'; fun_prop)
  have he := f.regular_div hs hl' ((f.regular_val hs f.H).conj.pow 2).neg 2
  refine (((f.regular_val hs P).mul he).mul hr).add ?_
  refine Regular.sum Finset.univ (F := fun i q x ↦ f.V q x i * f.UP P i q x +
    conj (f.V q x i) * f.BP P i q x) fun i _ ↦ ?_
  have hv := Regular.speed hs hl f.w f.hw i
  exact (hv.mul (f.regular_UP P hs hl' i)).add (hv.conj.mul (f.regular_BP P hs hl' i))

theorem hasDerivAt_mean_P (hq : 1 < q) :
    HasDerivAt (fun t ↦ ∫ x, f.GP P t x ∂law n) (∫ x, f.GP' P q x ∂law n) q := by
  obtain ⟨r, hr, hrq⟩ := exists_between hq
  have hs : Set.Icc r (q + 1) ∈ 𝓝 q := Icc_mem_nhds hrq (by linarith)
  have hl : ∀ t ∈ Set.Icc r (q + 1), 1 < t := fun _ ht ↦ hr.trans_le ht.1
  have hg := f.regular_GP P isCompact_Icc (fun t ht ↦ (hl t ht).le)
  have hd := f.regular_GP' P isCompact_Icc hl
  exact hg.bound.hasDerivAt_integral hd.bound hs hg.2 (hd.continuous (mem_of_mem_nhds hs))
    (fun x t ht ↦ f.hasDerivAt_GP P (hl t ht) x)

end domination

private theorem val_dir_P (Q : MvPolynomial (Fin n) ℂ) (i : Fin n)
    {c : ℝ → Sample n} {t : ℝ} {s : ℂ}
    (hz : ∀ j, HasDerivAt (fun r ↦ f.Z q (c r) j) (if j = i then s else 0) t) :
    HasDerivAt (fun r ↦ f.val Q q (c r)) (f.val (pderiv i Q) q (c t) * s) t := by
  refine (hasDerivAt_eval Q (z := fun r ↦ f.Z q (c r))
    (z' := fun j ↦ if j = i then s else 0) hz).congr_deriv ?_
  rw [Finset.sum_eq_single i]
  · simp [val]
  · intro j _ hji; simp [hji]
  · simp

private theorem Z_fst_P (q : ℝ) (i : Fin n) (x : Sample n) (j : Fin n) :
    HasDerivAt (fun t ↦ f.Z q (Function.update x.1 i t, x.2) j)
      (if j = i then (major (f.w i) q : ℂ) else 0) (x.1 i) := by
  by_cases h : j = i
  · subst j
    simp only [Z, ellipse, Function.update_self, ↓reduceIte]
    simpa only [ofReal_one, mul_one] using!
      (((hasDerivAt_id' (x.1 i)).ofReal_comp.const_mul (major (f.w i) q : ℂ)).add_const
        (I * minor (f.w i) q * x.2 i))
  · simp only [Z, Function.update_of_ne h, ite_eq_right h]; exact hasDerivAt_const _ _

private theorem Z_snd_P (q : ℝ) (i : Fin n) (x : Sample n) (j : Fin n) :
    HasDerivAt (fun t ↦ f.Z q (x.1, Function.update x.2 i t) j)
      (if j = i then I * minor (f.w i) q else 0) (x.2 i) := by
  by_cases h : j = i
  · subst j
    simp only [Z, ellipse, Function.update_self, ↓reduceIte]
    simpa only [ofReal_one, mul_one] using!
      (((hasDerivAt_id' (x.2 i)).ofReal_comp.const_mul (I * minor (f.w i) q)).const_add
        (major (f.w i) q * (x.1 i : ℂ)))
  · simp only [Z, Function.update_of_ne h, ite_eq_right h]; exact hasDerivAt_const _ _

private theorem GP_direction (hq : 1 < q) (i : Fin n) {c : ℝ → Sample n} {t : ℝ} {s : ℂ}
    (hz : ∀ j, HasDerivAt (fun r ↦ f.Z q (c r) j) (if j = i then s else 0) t) :
    HasDerivAt (fun r ↦ f.GP P q (c r))
      (s * f.UP P i q (c t) + conj s * f.BP P i q (c t)) t :=
  spatial_path (f.val_dir_P f.H i hz) (f.val_dir_P P i hz) (f.denom hq.le (c t))

private theorem BP_direction (hq : 1 < q) (i : Fin n) {c : ℝ → Sample n} {t : ℝ} {s : ℂ}
    (hz : ∀ j, HasDerivAt (fun r ↦ f.Z q (c r) j) (if j = i then s else 0) t) :
    HasDerivAt (fun r ↦ f.BP P i q (c r))
      (s * f.TP P i q (c t) + conj s * f.DP P i q (c t)) t :=
  back_path (P := fun r ↦ f.u i q (c r)) (f.val_dir_P f.H i hz)
    (f.val_dir_P P i hz) (f.val_dir_P (pderiv i f.H) i hz) (f.denom hq.le (c t))

private theorem GP_fst (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.GP P q (Function.update x.1 i t, x.2))
      (alongX (major (f.w i) q) (f.UP P i q x) (f.BP P i q x)) (x.1 i) := by
  simpa only [Function.update_eq_self, conj_ofReal, alongX] using!
    f.GP_direction P hq i (c := fun t ↦ (Function.update x.1 i t, x.2)) (f.Z_fst_P q i x)

private theorem GP_snd (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.GP P q (x.1, Function.update x.2 i t))
      (alongY (minor (f.w i) q) (f.UP P i q x) (f.BP P i q x)) (x.2 i) := by
  simpa only [Function.update_eq_self, map_mul, conj_I, conj_ofReal, neg_mul, alongY,
    sub_eq_add_neg] using!
    f.GP_direction P hq i (c := fun t ↦ (x.1, Function.update x.2 i t)) (f.Z_snd_P q i x)

private theorem BP_fst (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.BP P i q (Function.update x.1 i t, x.2))
      (alongX (major (f.w i) q) (f.TP P i q x) (f.DP P i q x)) (x.1 i) := by
  simpa only [Function.update_eq_self, conj_ofReal, alongX] using!
    f.BP_direction P hq i (c := fun t ↦ (Function.update x.1 i t, x.2)) (f.Z_fst_P q i x)

private theorem BP_snd (hq : 1 < q) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ f.BP P i q (x.1, Function.update x.2 i t))
      (alongY (minor (f.w i) q) (f.TP P i q x) (f.DP P i q x)) (x.2 i) := by
  simpa only [Function.update_eq_self, map_mul, conj_I, conj_ofReal, neg_mul, alongY,
    sub_eq_add_neg] using!
    f.BP_direction P hq i (c := fun t ↦ (x.1, Function.update x.2 i t)) (f.Z_snd_P q i x)

private theorem remaindersP (hq : 1 < q) (i : Fin n) :
    Integrable (f.remainderP P i q) (law n) ∧ (∫ x, f.remainderP P i q x ∂law n) = 0 := by
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have hl : ∀ t ∈ ({q} : Set ℝ), 1 ≤ t := fun t ht ↦ (Set.mem_singleton_iff.mp ht).symm ▸ hq.le
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hg := f.regular_GP P hs hl
  have hu := f.regular_UP P hs hl i
  have hb := f.regular_BP P hs hl i
  have ht' := f.regular_TP P hs hl i
  have hd := f.regular_DP P hs hl i
  let a := major (f.w i) q
  let b := minor (f.w i) q
  have hx := Regular.fst (s := ({q} : Set ℝ)) i
  have hy := Regular.snd (s := ({q} : Set ℝ)) i
  have ha := Regular.const (n := n) (s := ({q} : Set ℝ)) (a : ℂ)
  have hc := Regular.const (n := n) (s := ({q} : Set ℝ)) (I * b)
  have hyGx := (hy.mul ((ha.mul hu).add (ha.mul hb))).integrable ht
  have hxGy := (hx.mul ((hc.mul hu).sub (hc.mul hb))).integrable ht
  have hr := integral_rotation i (f.GP P q)
    (fun x ↦ alongX a (f.UP P i q x) (f.BP P i q x))
    (fun x ↦ alongY b (f.UP P i q x) (f.BP P i q x))
    ((hy.mul hg).integrable ht) ((hx.mul hg).integrable ht) hyGx hxGy
    ((hx.mul (hy.mul hg)).integrable ht) (f.GP_fst P hq i) (f.GP_snd P hq i)
  have hi := integral_scale i a b (f.BP P i q)
    (fun x ↦ alongX a (f.TP P i q x) (f.DP P i q x))
    (fun x ↦ alongY b (f.TP P i q x) (f.DP P i q x))
    (hb.integrable ht) (((ha.mul ht').add (ha.mul hd)).integrable ht)
    (((hc.mul ht').sub (hc.mul hd)).integrable ht)
    ((hx.mul hb).integrable ht) ((hy.mul hb).integrable ht)
    (f.BP_fst P hq i) (f.BP_snd P hq i)
  have hcorr : Integrable (fun x ↦ correction (f.w i) q (x.1 i) (x.2 i) * f.BP P i q x) (law n) := by
    have hc' := (((hx.mul (Regular.const (2 * (a : ℂ))⁻¹)).add
      (((Regular.const I).mul hy).mul (Regular.const (2 * (b : ℂ))⁻¹))).mul hb).integrable ht
    simpa only [correction, div_eq_mul_inv, a, b] using hc'
  have ha0 : 0 < a := major_pos _ hq.le
  have hb0 : 0 < b := minor_pos (f.hw i) hq
  simp only [recover_bar ha0 hb0] at hi
  have hrot := (hyGx.sub' hxGy).const_mul (rotation (f.w i) q)
  have hdif := hcorr.sub' (hd.integrable ht)
  refine ⟨hrot.sub hdif, ?_⟩
  unfold remainderP alongX alongY
  rw [integral_sub hrot hdif, integral_const_mul, integral_sub hcorr (hd.integrable ht)]
  rw [show (∫ x, correction (f.w i) q (x.1 i) (x.2 i) * f.BP P i q x ∂law n) =
    ∫ x, f.DP P i q x ∂law n from hi]
  unfold a b alongX alongY at hr
  unfold law
  rw [hr, mul_zero, sub_self, sub_zero]

def crossMass (q : ℝ) (x : Sample n) : ℝ :=
  (f.val P q x * conj (f.a q x)).re * bump f.ε (‖f.h q x‖ ^ 2 / q ^ f.d)

theorem integrable_crossMass (hq : 1 ≤ q) : Integrable (f.crossMass P q) (law n) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hε : 0 < f.ε := f.hε
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hprod := (f.regular_val hs P).mul (f.regular_val hs f.A).conj
  have hhi := ((hprod.integrable ht).norm.mul_const (2 / f.ε))
  refine hhi.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · unfold crossMass bump
    have hp : Continuous (f.val P q) := (f.regular_val hs P).continuous ht
    have ha : Continuous (f.a q) := (f.regular_val hs f.A).continuous ht
    have hh : Continuous (f.h q) := (f.regular_val hs f.H).continuous ht
    apply Continuous.aestronglyMeasurable
    exact (continuous_re.comp (hp.mul (continuous_conj.comp ha))).mul
      (Continuous.div₀ continuous_const (by fun_prop) fun _ ↦ by positivity)
  · unfold crossMass bump
    have hb : 2 * f.ε ^ 2 / (‖f.h q x‖ ^ 2 / q ^ f.d + f.ε) ^ 3 ≤ 2 / f.ε := by
      rw [div_le_div_iff₀ (by positivity) hε]
      have hle : f.ε ^ 3 ≤ (‖f.h q x‖ ^ 2 / q ^ f.d + f.ε) ^ 3 :=
        pow_le_pow_left₀ hε.le (le_add_of_nonneg_left (by positivity)) 3
      linarith
    have hbn : 0 ≤ 2 * f.ε ^ 2 / (‖f.h q x‖ ^ 2 / q ^ f.d + f.ε) ^ 3 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbn]
    refine mul_le_mul ?_ hb hbn (norm_nonneg _)
    exact Complex.abs_re_le_norm (f.val P q x * conj (f.a q x))

/-- Polarized expectation identity at every interior scale `q > 1`. -/
theorem mean_polarized (hq : 1 < q) :
    (q : ℂ) * (∫ x, f.GP' P q x ∂law n) - (f.d : ℂ) * (∫ x, f.GP P q x ∂law n) =
      -(∫ x, f.val P q x * conj (f.a q x) * dyy (f.h q x) (conj (f.h q x)) (f.reg q) ∂law n) := by
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have hl : ∀ t ∈ ({q} : Set ℝ), 1 < t := by simpa
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hp := ((f.regular_GP' P hs hl).integrable ht).const_mul (q : ℂ)
  have hg := ((f.regular_GP P hs (fun t ht ↦ (hl t ht).le)).integrable ht).const_mul (f.d : ℂ)
  have hdyy : Regular ({q} : Set ℝ) (fun t x ↦ dyy (f.h t x) (conj (f.h t x)) (f.reg t)) :=
    f.regular_div hs (fun t ht ↦ (hl t ht).le)
      ((Regular.const 2).mul ((f.regular_reg hs).pow 2)) 3
  have hm := (((f.regular_val hs P).mul (f.regular_val hs f.A).conj).mul hdyy).integrable ht
  have hi (i : Fin n) := (f.remaindersP P hq i).1.const_mul (f.w i : ℂ)
  have hj := integrable_finsetSum Finset.univ (fun i _ ↦ hi i)
  have hz : (∫ x, ∑ i, (f.w i : ℂ) * f.remainderP P i q x ∂law n) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, (f.remaindersP P hq i).2, mul_zero]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hp hg,
    ← sub_zero (∫ x, _ - _ ∂law n), ← hz, ← integral_sub (hp.sub' hg) hj, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact sub_eq_of_eq_add (f.polarized_identity P hq x)

/-- Real part of the normalized polarized phase expectation. -/
def slopeP (q : ℝ) : ℝ := (∫ x, f.GP P q x ∂law n).re / q ^ f.d

theorem hasDerivAt_slopeP (hq : 1 < q) :
    HasDerivAt (f.slopeP P) (-(∫ x, f.crossMass P q x ∂law n) / q ^ (2 * f.d + 1)) q := by
  have hp : 0 < q := by linarith
  have hr : HasDerivAt (fun t ↦ (∫ x, f.GP P t x ∂law n).re)
      (∫ x, f.GP' P q x ∂law n).re q :=
    reCLM.hasFDerivAt.comp_hasDerivAt q (f.hasDerivAt_mean_P P hq)
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hdyy : Regular ({q} : Set ℝ) (fun t x ↦ dyy (f.h t x) (conj (f.h t x)) (f.reg t)) :=
    f.regular_div hs (fun t ht' ↦ (Set.mem_singleton_iff.mp ht') ▸ hq.le)
      ((Regular.const 2).mul ((f.regular_reg hs).pow 2)) 3
  have hm := (((f.regular_val hs P).mul (f.regular_val hs f.A).conj).mul hdyy).integrable ht
  have he := congrArg Complex.re (f.mean_polarized P hq)
  rw [← ofReal_natCast f.d] at he
  simp only [sub_re, re_ofReal_mul, neg_re] at he
  rw [show (∫ x, f.val P q x * conj (f.a q x) *
      dyy (f.h q x) (conj (f.h q x)) (f.reg q) ∂law n).re =
    ∫ x, (f.val P q x * conj (f.a q x) *
      dyy (f.h q x) (conj (f.h q x)) (f.reg q)).re ∂law n from (integral_re hm).symm] at he
  have hre : (∫ x, (f.val P q x * conj (f.a q x) *
      dyy (f.h q x) (conj (f.h q x)) (f.reg q)).re ∂law n) =
      (∫ x, f.crossMass P q x ∂law n) / q ^ f.d := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Flow.reg, dyy_eq_bump (f.h q x) f.d hp f.hε, mul_comm _ (_ : ℂ), re_ofReal_mul]
    unfold crossMass
    ring
  rw [hre] at he
  have he' : q ^ f.d * (q * (∫ x, f.GP' P q x ∂law n).re - (f.d : ℝ) * (∫ x, f.GP P q x ∂law n).re) =
      -(∫ x, f.crossMass P q x ∂law n) := by
    rw [he]
    field_simp [(pow_pos hp f.d).ne']
  refine (hr.div (hasDerivAt_pow f.d q) (pow_pos hp _).ne').congr_deriv ?_
  have hpow : q ^ (f.d - 1) = q ^ f.d / q := by
    rw [eq_div_iff hp.ne', ← pow_succ, Nat.sub_add_cancel f.hd]
  have h2d : q ^ (2 * f.d + 1) = q ^ f.d * q ^ f.d * q := by
    rw [two_mul, pow_add, pow_add, pow_one]
  rw [hpow, h2d]
  field_simp
  linarith [he']

theorem tendsto_boundary_P :
    Tendsto (f.slopeP P) (𝓝[>] 1) (𝓝 (∫ x, f.GP P 1 x ∂law n).re) := by
  have h : Regular (Set.Icc 1 2) (f.GP P) := f.regular_GP P isCompact_Icc fun _ ht ↦ ht.1
  have hmem : ∀ᶠ t in 𝓝[>] (1 : ℝ), t ∈ Set.Icc (1 : ℝ) 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with t ht ht'
    exact ⟨ht.le, ht'.le⟩
  have hlim : Tendsto (fun q ↦ ∫ x, f.GP P q x ∂law n) (𝓝[>] 1) (𝓝 (∫ x, f.GP P 1 x ∂law n)) := by
    refine h.bound.tendsto_integral hmem h.2 fun x ↦ ?_
    have hc (Q : MvPolynomial (Fin n) ℂ) : Continuous (fun t ↦ f.val Q t x) :=
      (MvPolynomial.continuous_eval Q).comp (continuous_pi fun i ↦ by
        unfold Z ellipse major minor; fun_prop)
    have hh : Continuous (fun t ↦ f.h t x) := hc _
    have hp : Continuous (fun t ↦ f.val P t x) := hc _
    have hr : Continuous (fun t ↦ (f.reg t : ℂ)) := by unfold reg; fun_prop
    apply ContinuousAt.continuousWithinAt
    exact hp.continuousAt.mul (((continuous_conj.comp hh).pow 2).continuousAt.div
      ((hh.mul (continuous_conj.comp hh)).add hr).continuousAt (f.denom le_rfl x))
  have hr := (continuous_re.continuousAt.tendsto.comp hlim).div
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow f.d) (by simp)
  simpa only [Function.comp_def, id_eq, one_pow, div_one] using! hr

theorem tendsto_slopeP_of_wDeg {k : ℕ} (hk : k < 2 * f.d) (hwP : WDeg f.w k P) :
    Tendsto (f.slopeP P) atTop (𝓝 0) := by
  let rad : Sample n → Fin n → ℝ := fun x i ↦ |x.1 i| + |x.2 i|
  have hrad_b (i : Fin n) : Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ (rad x i : ℂ)) := by
    have h₁ : Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ Complex.ofReal |x.1 i|) :=
      (Bound.fst i).mono fun _ _ _ ↦ by simp
    have h₂ : Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ Complex.ofReal |x.2 i|) :=
      (Bound.snd i).mono fun _ _ _ ↦ by simp
    simpa only [rad, Complex.ofReal_add] using h₁.add h₂
  have hQb (R : MvPolynomial (Fin n) ℝ) :
      Bound (Set.Ici 1) (fun _ (x : Sample n) ↦ (eval (rad x) R : ℂ)) := by
    induction R using MvPolynomial.induction_on with
    | C a => simpa only [eval_C] using (Bound.const (n := n) (s := Set.Ici 1) (a : ℂ))
    | add p q hp hq => simpa only [map_add, Complex.ofReal_add] using hp.add hq
    | mul_X p i hp => simpa only [map_mul, eval_X, Complex.ofReal_mul] using hp.mul (hrad_b i)
  obtain ⟨Q, hQ⟩ := hwP.exists_eval_bound
  obtain ⟨b, hb, hle⟩ := (hQb Q).envelope
  have hZ {q : ℝ} (hq : 1 ≤ q) (x : Sample n) (i : Fin n) :
      ‖f.Z q x i‖ ≤ √(q ^ f.w i) * rad x i := by
    have hp := one_le_pow₀ hq (n := f.w i)
    have hmaj : major (f.w i) q ≤ √(q ^ f.w i) := Real.sqrt_le_sqrt (by linarith)
    have hmin : minor (f.w i) q ≤ √(q ^ f.w i) := Real.sqrt_le_sqrt (by linarith)
    have hmin0 : 0 ≤ minor (f.w i) q := Real.sqrt_nonneg _
    unfold Z ellipse rad
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (major_pos _ hq), abs_of_nonneg hmin0, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hmaj (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hmin (abs_nonneg _))
  have hsqrt : Tendsto (fun q : ℝ ↦ (∫ x, b x ∂law n) / √q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop)
  refine squeeze_zero_norm' ?_ hsqrt
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpow_le : √(q ^ k) / q ^ f.d ≤ 1 / √q := by
    rw [div_le_div_iff₀ (pow_pos hq0 _) (Real.sqrt_pos.mpr hq0), one_mul]
    have hsq : (√(q ^ k) * √q) ^ 2 ≤ (q ^ f.d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (pow_nonneg hq0.le _), Real.sq_sqrt hq0.le, ← pow_succ, ← pow_mul]
      rw [Nat.mul_comm f.d 2]
      exact pow_le_pow_right₀ hq hk
    exact (abs_le_of_sq_le_sq' hsq (pow_nonneg hq0.le _)).2
  have hpt (x : Sample n) : ‖f.GP P q x‖ ≤ √(q ^ k) * b x := by
    refine (norm_mul_kernel_le (f.h q x) (f.val P q x) (f.reg_pos hq)).trans ?_
    refine (hQ q hq (f.Z q x) (rad x) (hZ hq x)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hbx := hle q hq x
    rw [Complex.norm_real, Real.norm_eq_abs] at hbx
    exact (le_abs_self _).trans hbx
  unfold slopeP
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hq0 _)]
  have hint_norm : |(∫ x, f.GP P q x ∂law n).re| ≤ √(q ^ k) * ∫ x, b x ∂law n := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hb.const_mul _) (Eventually.of_forall hpt)
  calc
    |(∫ x, f.GP P q x ∂law n).re| / q ^ f.d
      ≤ (√(q ^ k) * ∫ x, b x ∂law n) / q ^ f.d :=
        div_le_div_of_nonneg_right hint_norm (pow_nonneg hq0.le _)
    _ = (√(q ^ k) / q ^ f.d) * ∫ x, b x ∂law n := by ring
    _ ≤ (1 / √q) * ∫ x, b x ∂law n :=
        mul_le_mul_of_nonneg_right hpow_le (integral_nonneg fun x ↦ (norm_nonneg _).trans (hle q hq x))
    _ = (∫ x, b x ∂law n) / √q := by ring

end Flow

lemma wDeg_oldVars {n d k : ℕ} {M : MvPolynomial (Fin n) ℝ} (hdeg : M.totalDegree ≤ k) :
    WDeg (freshWeight n d) k (oldVars n M) := by
  intro s hs
  change s ∈ (rename Fin.succ (MvPolynomial.map Complex.ofRealHom M)).support at hs
  rw [MvPolynomial.support_rename_of_injective (Fin.succ_injective _), Finset.mem_image] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have htM : t ∈ M.support := MvPolynomial.support_map_subset _ _ ht
  have hsum : ∑ i : Fin (n + 1), freshWeight n d i * (t.mapDomain Fin.succ) i =
      t.sum (fun _ e ↦ e) := by
    rw [← Finsupp.sum_fintype (t.mapDomain Fin.succ) _ (fun _ ↦ Nat.mul_zero _),
      Finsupp.sum_mapDomain_index (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)]
    simp [freshWeight]
  rw [hsum]
  exact (MvPolynomial.le_totalDegree htM).trans hdeg

theorem fresh_polarized_boundary {n d : ℕ} {F M : MvPolynomial (Fin n) ℝ}
    (hF : WienerChaos d F) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    (freshFlow hF hd he).slopeP (oldVars n M) 1 =
      ∫ x, eval x M * Moments.phi ε (eval x F) ∂stdGaussian n := by
  let f := freshFlow hF hd he
  let P := oldVars n M
  have hi : Integrable (f.GP P 1) (law (n + 1)) :=
    (f.regular_GP P (isCompact_singleton (x := (1 : ℝ))) (by simp)).integrable (by simp)
  have hz (x : Sample (n + 1)) : f.Z 1 x = fun i ↦ (x.1 i : ℂ) :=
    funext fun _ ↦ ellipse_one _ _ _
  have hx (p : (Fin n → ℝ) × ℝ) :
      (eval (Fin.cons (p.2 : ℂ) (fun i ↦ (p.1 i : ℂ))) P *
        EntropyKernel.kernel ((eval p.1 F : ℂ) + I * p.2)
          (conj ((eval p.1 F : ℂ) + I * p.2)) ε).re =
      eval p.1 M * ((eval p.1 F ^ 2 - p.2 ^ 2) / (eval p.1 F ^ 2 + p.2 ^ 2 + ε)) := by
    rw [eval_oldVars]
    simpa using boundary_re ((eval p.1 F : ℂ) + I * p.2) (eval p.1 M) ε
  change (∫ z, f.GP P 1 z ∂law (n + 1)).re / 1 ^ d = _
  rw [one_pow, div_one,
    show (∫ z, f.GP P 1 z ∂law (n + 1)).re = ∫ z, (f.GP P 1 z).re ∂law (n + 1) from
      (integral_re hi).symm]
  let gfn : (Fin (n + 1) → ℝ) → ℝ := fun x ↦
    (eval (fun i ↦ (x i : ℂ)) P *
      EntropyKernel.kernel (eval (fun i ↦ (x i : ℂ)) (freshPoly F))
        (conj (eval (fun i ↦ (x i : ℂ)) (freshPoly F))) ε).re
  have hfst (z : Sample (n + 1)) : (f.GP P 1 z).re = gfn z.1 := by
    simp only [Flow.GP, Flow.val, Flow.h, Flow.reg, hz, one_pow, mul_one, gfn]
    rfl
  simp_rw [hfst]
  rw [law, integral_fun_fst gfn, probReal_univ, one_smul, integral_fresh]
  have hprod : Integrable (fun p : (Fin n → ℝ) × ℝ ↦
      eval p.1 M * ((eval p.1 F ^ 2 - p.2 ^ 2) / (eval p.1 F ^ 2 + p.2 ^ 2 + ε)))
      ((stdGaussian n).prod (gaussianReal 0 1)) := by
    have hM1 := (integrable_eval M).abs.mul_prod (integrable_const (μ := gaussianReal 0 1) (1 : ℝ))
    refine hM1.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hf_m := (MvPolynomial.continuous_eval F).measurable
      have hm_m := (MvPolynomial.continuous_eval M).measurable
      apply Measurable.aestronglyMeasurable
      fun_prop
    · have hden_pos : 0 < eval p.1 F ^ 2 + p.2 ^ 2 + ε := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hden_pos]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact div_le_one_of_le₀
        (abs_le.mpr ⟨by linarith [sq_nonneg (eval p.1 F)], by linarith [sq_nonneg p.2]⟩)
        hden_pos.le
  have heq : (∫ p : (Fin n → ℝ) × ℝ,
      (eval (fun i ↦ ((Fin.cons p.2 p.1 : Fin (n + 1) → ℝ) i : ℂ)) P *
        EntropyKernel.kernel (eval (fun i ↦ ((Fin.cons p.2 p.1 : Fin (n + 1) → ℝ) i : ℂ)) (freshPoly F))
          (conj (eval (fun i ↦ ((Fin.cons p.2 p.1 : Fin (n + 1) → ℝ) i : ℂ)) (freshPoly F))) ε).re
        ∂(stdGaussian n).prod (gaussianReal 0 1)) =
      ∫ p : (Fin n → ℝ) × ℝ,
        eval p.1 M * ((eval p.1 F ^ 2 - p.2 ^ 2) / (eval p.1 F ^ 2 + p.2 ^ 2 + ε))
        ∂(stdGaussian n).prod (gaussianReal 0 1) := by
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hc : (fun i ↦ ((Fin.cons p.2 p.1 : Fin (n + 1) → ℝ) i : ℂ)) =
        Fin.cons (p.2 : ℂ) (fun i ↦ (p.1 i : ℂ)) := by
      funext i; cases i using Fin.cases <;> simp
    rw [hc, eval_freshPoly, hx]
  rw [heq, integral_prod _ hprod]
  simp only [Moments.phi, integral_const_mul]

end Entropy

namespace Moments

open Entropy EntropyKernel

/-- Polarized discrete regularized-phase inequality: for any `F ∈ ℋ_d`, any `M ∈ ℋ_k` with
`k < 2 d`, and any bump majorant `(∑ c_i bump(a_i, s))² ≤ ∑ b_j bump(e_j, s)` on `[0, ∞)`,
`(E[M(X) ∑ c_i φ_{a_i}(F(X))])² ≤ (‖M‖₂² / (2 d - k)) · ∑ b_j phaseRegularized d F (e_j)`. -/
theorem polarized_phase_le {n d k m₁ m₂ : ℕ} {F M : MvPolynomial (Fin n) ℝ}
    (hF : WienerChaos d F) (hd : 0 < d) (hM : WienerChaos k M) (hk : k < 2 * d)
    (c a : Fin m₁ → ℝ) (ha : ∀ i, 0 < a i)
    (b e : Fin m₂ → ℝ) (he : ∀ j, 0 < e j)
    (hmaj : ∀ s : ℝ, 0 ≤ s → (∑ i, c i * bump (a i) s) ^ 2 ≤ ∑ j, b j * bump (e j) s) :
    (∫ x, eval x M * (∑ i, c i * phi (a i) (eval x F)) ∂stdGaussian n) ^ 2 ≤
      (∫ x, eval x M ^ 2 ∂stdGaussian n) / (2 * (d : ℝ) - (k : ℝ)) *
        ∑ j, b j * phaseRegularized d F (e j) := by
  have h2dk : 0 < 2 * (d : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < 2 * d := by exact_mod_cast hk
    linarith
  let U := (∫ x, eval x M ^ 2 ∂stdGaussian n) / (2 * (d : ℝ) - (k : ℝ))
  let V := ∑ j, b j * phaseRegularized d F (e j)
  have hU0 : 0 ≤ U := div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) h2dk.le
  have hV0 : 0 ≤ V :=
    phase_sum_nonneg hF hd b e he fun s hs ↦ (sq_nonneg _).trans (hmaj s hs)
  let I_val := ∫ x, eval x M * (∑ i, c i * phi (a i) (eval x F)) ∂stdGaussian n
  -- Prove `|I_val| ≤ (λ / 2) * U + (1 / (2 * λ)) * V` for every `λ > 0`:
  have hbound : ∀ lam : ℝ, 0 < lam → ∀ sgn : ℝ, sgn ^ 2 = 1 →
      sgn * I_val ≤ (lam / 2) * U + (1 / (2 * lam)) * V := by
    intro lam hlam sgn hsgn
    have hsgn_abs : |sgn| = 1 := sq_eq_one_iff.mp hsgn |>.elim
      (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    let fi := fun i ↦ freshFlow hF hd (ha i)
    let fj := fun j ↦ freshFlow hF hd (he j)
    let P := oldVars n M
    let f₀ := freshFlow hF hd zero_lt_one
    let rpow_term : ℝ → ℝ := fun q ↦ q ^ (-((2 * (d : ℝ) - (k : ℝ))))
    let Φ : ℝ → ℝ := fun q ↦
      -(sgn * ∑ i, c i * (fi i).slopeP P q) +
        (lam / 2) * U * rpow_term q +
        (1 / (2 * lam)) * ∑ j, b j * (fj j).slope q
    let dΦ : ℝ → ℝ := fun q ↦
      -(sgn * ∑ i, c i * (-(∫ z, (fi i).crossMass P q z ∂law (n + 1)) / q ^ (2 * d + 1))) +
        (lam / 2) * U * (-((2 * (d : ℝ) - (k : ℝ))) * q ^ (-((2 * (d : ℝ) - (k : ℝ))) - 1)) +
        (1 / (2 * lam)) * ∑ j, b j *
          (-(∫ z, mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q) ∂law (n + 1)) / q ^ (d + 1))
    have hder (q : ℝ) (hq : 1 < q) : HasDerivAt Φ (dΦ q) q := by
      have hq0 : 0 < q := zero_lt_one.trans hq
      have h1 : HasDerivAt (fun t ↦ -(sgn * ∑ i, c i * (fi i).slopeP P t))
          (-(sgn * ∑ i, c i * (-(∫ z, (fi i).crossMass P q z ∂law (n + 1)) / q ^ (2 * d + 1)))) q :=
        ((HasDerivAt.fun_sum fun i _ ↦ ((fi i).hasDerivAt_slopeP P hq).const_mul (c i)).const_mul sgn).neg
      have h2 : HasDerivAt (fun t ↦ (lam / 2) * U * rpow_term t)
          ((lam / 2) * U * (-((2 * (d : ℝ) - (k : ℝ))) * q ^ (-((2 * (d : ℝ) - (k : ℝ))) - 1))) q :=
        (Real.hasDerivAt_rpow_const (Or.inl hq0.ne')).const_mul ((lam / 2) * U)
      have h3 : HasDerivAt (fun t ↦ (1 / (2 * lam)) * ∑ j, b j * (fj j).slope t)
          ((1 / (2 * lam)) * ∑ j, b j *
            (-(∫ z, mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q) ∂law (n + 1)) / q ^ (d + 1))) q :=
        (HasDerivAt.fun_sum fun j _ ↦ ((fj j).hasDerivAt_slope hq).const_mul (b j)).const_mul _
      exact (h1.add h2).add h3
    have hsign (q : ℝ) (hq : 1 < q) : dΦ q ≤ 0 := by
      have hq0 : 0 < q := zero_lt_one.trans hq
      have hqd : 0 < q ^ d := pow_pos hq0 d
      have hq2d1 : 0 < q ^ (2 * d + 1) := pow_pos hq0 _
      -- Pointwise Young's inequality on `Sample (n + 1)`:
      have hpt : ∀ z : Sample (n + 1),
          sgn * (∑ i, c i * (fi i).crossMass P q z) ≤
            (lam / 2) * ‖f₀.val P q z‖ ^ 2 +
            (1 / (2 * lam)) * (q ^ d * ∑ j, b j * mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q)) := by
        intro z
        let Mz := f₀.val P q z
        let Az := f₀.a q z
        let Hz := f₀.h q z
        let ψ := ∑ i, c i * bump (a i) (‖Hz‖ ^ 2 / q ^ d)
        have hsum_c : ∑ i, c i * (fi i).crossMass P q z = (Mz * conj Az).re * ψ := by
          unfold Flow.crossMass ψ
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change c i * ((Mz * conj Az).re * bump (a i) (‖Hz‖ ^ 2 / q ^ d)) = _
          ring
        have hsum_m : q ^ d * ∑ j, b j * mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q) =
            ‖Az‖ ^ 2 * ∑ j, b j * bump (e j) (‖Hz‖ ^ 2 / q ^ d) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change q ^ d * (b j * mass Hz Az (e j * q ^ d)) = _
          have hms : mass Hz Az (e j * q ^ d) = ‖Az‖ ^ 2 / q ^ d * bump (e j) (‖Hz‖ ^ 2 / q ^ d) := by
            unfold mass bump
            rw [show ‖Hz‖ ^ 2 / q ^ d + e j = (‖Hz‖ ^ 2 + e j * q ^ d) / q ^ d by field_simp]
            field_simp
          rw [hms]
          field_simp
        rw [hsum_c, hsum_m]
        have hle1 : sgn * ((Mz * conj Az).re * ψ) ≤ ‖Mz‖ * (‖Az‖ * |ψ|) := by
          refine le_abs_self _ |>.trans ?_
          rw [abs_mul, hsgn_abs, one_mul, abs_mul]
          have hre_le : |(Mz * conj Az).re| ≤ ‖Mz‖ * ‖Az‖ :=
            (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_conj])
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hre_le (abs_nonneg _)
        have hyoung : ‖Mz‖ * (‖Az‖ * |ψ|) ≤
            (lam / 2) * ‖Mz‖ ^ 2 + (1 / (2 * lam)) * (‖Az‖ ^ 2 * ψ ^ 2) := by
          have hsq0 : 0 ≤ (√lam * ‖Mz‖ - (1 / √lam) * (‖Az‖ * |ψ|)) ^ 2 / 2 := by positivity
          have hlsq : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
          have hlne : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
          have hexp : (√lam * ‖Mz‖ - (1 / √lam) * (‖Az‖ * |ψ|)) ^ 2 / 2 =
              (lam / 2) * ‖Mz‖ ^ 2 - (‖Mz‖ * (‖Az‖ * |ψ|)) +
                (1 / (2 * lam)) * (‖Az‖ ^ 2 * ψ ^ 2) := by
            calc
              (√lam * ‖Mz‖ - (1 / √lam) * (‖Az‖ * |ψ|)) ^ 2 / 2
                = (√lam ^ 2 * ‖Mz‖ ^ 2 - 2 * (√lam * (1 / √lam)) * (‖Mz‖ * (‖Az‖ * |ψ|)) +
                    (1 / √lam ^ 2) * (‖Az‖ ^ 2 * |ψ| ^ 2)) / 2 := by ring
              _ = _ := by
                rw [hlsq, mul_one_div_cancel hlne, sq_abs]
                field_simp [hlam.ne']
          rw [hexp] at hsq0
          linarith
        have hmaj_z : (1 / (2 * lam)) * (‖Az‖ ^ 2 * ψ ^ 2) ≤
            (1 / (2 * lam)) * (‖Az‖ ^ 2 * ∑ j, b j * bump (e j) (‖Hz‖ ^ 2 / q ^ d)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmaj _ (by positivity)) (sq_nonneg _)) (by positivity)
        change sgn * ((Mz * conj Az).re * ψ) ≤
          (lam / 2) * ‖Mz‖ ^ 2 + (1 / (2 * lam)) * (‖Az‖ ^ 2 * ∑ j, b j * bump (e j) (‖Hz‖ ^ 2 / q ^ d))
        linarith
      -- Integrate `hpt` over `law (n + 1)`:
      have hint_lhs : Integrable (fun z ↦ sgn * ∑ i, c i * (fi i).crossMass P q z) (law (n + 1)) :=
        (integrable_finsetSum _ fun i _ ↦ ((fi i).integrable_crossMass P hq.le).const_mul (c i)).const_mul sgn
      have hint_m : Integrable (fun z ↦ ‖f₀.val P q z‖ ^ 2) (law (n + 1)) := by
        have hr := f₀.regular_val (isCompact_singleton (x := q)) P
        exact ((hr.mul hr.conj).integrable (Set.mem_singleton q)).norm.congr
          (Eventually.of_forall fun z ↦ by simp [sq])
      have hint_m2 : Integrable (fun z ↦
          (1 / (2 * lam)) * (q ^ d * ∑ j, b j * mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q)))
          (law (n + 1)) :=
        ((integrable_finsetSum _ fun j _ ↦ ((fj j).integrable_mass hq.le).const_mul (b j)).const_mul _).const_mul _
      have hint_rhs : Integrable (fun z ↦ (lam / 2) * ‖f₀.val P q z‖ ^ 2 +
          (1 / (2 * lam)) * (q ^ d * ∑ j, b j * mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q)))
          (law (n + 1)) :=
        (hint_m.const_mul _).add hint_m2
      have hint_le := integral_mono hint_lhs hint_rhs hpt
      rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ ((fi i).integrable_crossMass P hq.le).const_mul (c i)),
        integral_add (hint_m.const_mul _) hint_m2, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun j _ ↦ ((fj j).integrable_mass hq.le).const_mul (b j))] at hint_le
      simp only [integral_const_mul] at hint_le
      rw [fresh_liftVal_norm_sq hF hd zero_lt_one hq.le hM] at hint_le
      -- Divide `hint_le` by `q ^ (2 * d + 1)`:
      have hdiv := div_le_div_of_nonneg_right hint_le hq2d1.le
      have hrpow_eq : (lam / 2) * U * (-((2 * (d : ℝ) - (k : ℝ))) * q ^ (-((2 * (d : ℝ) - (k : ℝ))) - 1)) =
          -((lam / 2) * (q ^ k * ∫ x, eval x M ^ 2 ∂stdGaussian n) / q ^ (2 * d + 1)) := by
        unfold U
        have hcancel : ((∫ x, eval x M ^ 2 ∂stdGaussian n) / (2 * (d : ℝ) - (k : ℝ))) *
            (-((2 * (d : ℝ) - (k : ℝ)))) = -(∫ x, eval x M ^ 2 ∂stdGaussian n) := by
          field_simp [h2dk.ne']
        have hqp : q ^ (-((2 * (d : ℝ) - (k : ℝ))) - 1) = (q : ℝ) ^ k / q ^ (2 * d + 1) := by
          rw [← Real.rpow_natCast q k, ← Real.rpow_natCast q (2 * d + 1), ← Real.rpow_sub hq0]
          congr 1
          push_cast
          ring
        rw [← mul_assoc (lam / 2), mul_assoc ((lam / 2)), ← mul_assoc U, hcancel, hqp]
        ring
      have hterm1 : -(sgn * ∑ i, c i * (-(∫ z, (fi i).crossMass P q z ∂law (n + 1)) / q ^ (2 * d + 1))) =
          (sgn * ∑ i, c i * ∫ z, (fi i).crossMass P q z ∂law (n + 1)) / q ^ (2 * d + 1) := by
        simp only [← mul_div_assoc, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_div]
        ring
      have hterm3 : (1 / (2 * lam)) * ∑ j, b j *
          (-(∫ z, mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q) ∂law (n + 1)) / q ^ (d + 1)) =
          -((1 / (2 * lam)) * (q ^ d * ∑ j, b j *
            ∫ z, mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q) ∂law (n + 1)) / q ^ (2 * d + 1)) := by
        rw [show q ^ (2 * d + 1) = q ^ d * q ^ (d + 1) by ring]
        simp only [← mul_div_assoc, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_div]
        field_simp
      unfold dΦ
      rw [hterm1, hrpow_eq, hterm3]
      have hsplit_rhs : ((lam / 2) * (q ^ k * ∫ x, eval x M ^ 2 ∂stdGaussian n) +
          (1 / (2 * lam)) * (q ^ d * ∑ j, b j *
            ∫ z, mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q) ∂law (n + 1))) / q ^ (2 * d + 1) =
          (lam / 2) * (q ^ k * ∫ x, eval x M ^ 2 ∂stdGaussian n) / q ^ (2 * d + 1) +
          (1 / (2 * lam)) * (q ^ d * ∑ j, b j *
            ∫ z, mass ((fj j).h q z) ((fj j).a q z) ((fj j).reg q) ∂law (n + 1)) / q ^ (2 * d + 1) :=
        add_div _ _ _
      rw [hsplit_rhs] at hdiv
      linarith
    have hanti : AntitoneOn Φ (Set.Ioi 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
        (fun q hq ↦ (hder q hq).continuousAt.continuousWithinAt)
        (f' := dΦ) (fun q hq ↦ (hder q (interior_subset hq)).hasDerivWithinAt)
        (fun q hq ↦ hsign q (interior_subset hq))
    have hlim_top : Tendsto Φ atTop (𝓝 0) := by
      have hw : WDeg (freshWeight n d) k P := wDeg_oldVars hM.deg
      have h1 : Tendsto (fun q ↦ -(sgn * ∑ i, c i * (fi i).slopeP P q)) atTop (𝓝 0) := by
        have hs0 : Tendsto (fun q ↦ ∑ i, c i * (fi i).slopeP P q) atTop (𝓝 0) := by
          simpa only [mul_zero, Finset.sum_const_zero] using
            tendsto_finsetSum (s := Finset.univ) fun i _ ↦
              ((fi i).tendsto_slopeP_of_wDeg P hk hw).const_mul (c i)
        simpa only [mul_zero, neg_zero] using (hs0.const_mul sgn).neg
      have h2 : Tendsto (fun q ↦ (lam / 2) * U * rpow_term q) atTop (𝓝 0) := by
        have hr0 : Tendsto rpow_term atTop (𝓝 0) := tendsto_rpow_neg_atTop h2dk
        simpa only [mul_zero] using hr0.const_mul ((lam / 2) * U)
      have h3 : Tendsto (fun q ↦ (1 / (2 * lam)) * ∑ j, b j * (fj j).slope q) atTop (𝓝 0) := by
        have hs0 : Tendsto (fun q ↦ ∑ j, b j * (fj j).slope q) atTop (𝓝 0) := by
          simpa only [mul_zero, Finset.sum_const_zero] using
            tendsto_finsetSum (s := Finset.univ) fun j _ ↦
              (fj j).tendsto_slope.const_mul (b j)
        simpa only [mul_zero] using hs0.const_mul (1 / (2 * lam))
      simpa only [add_zero] using (h1.add h2).add h3
    have hlim_bd : Tendsto Φ (𝓝[>] 1) (𝓝 (-(sgn * I_val) + (lam / 2) * U + (1 / (2 * lam)) * V)) := by
      have h1 : Tendsto (fun q ↦ -(sgn * ∑ i, c i * (fi i).slopeP P q)) (𝓝[>] 1)
          (𝓝 (-(sgn * ∑ i, c i * ∫ x, eval x M * phi (a i) (eval x F) ∂stdGaussian n))) := by
        refine (((tendsto_finsetSum (s := Finset.univ) fun i _ ↦ ?_).const_mul sgn).neg)
        have hb_i : (∫ z, (fi i).GP P 1 z ∂law (n + 1)).re =
            ∫ x, eval x M * phi (a i) (eval x F) ∂stdGaussian n := by
          simpa only [Flow.slopeP, one_pow, div_one] using
            fresh_polarized_boundary (M := M) hF hd (ha i)
        rw [← hb_i]
        exact ((fi i).tendsto_boundary_P P).const_mul (c i)
      have hsum_I : ∑ i, c i * ∫ x, eval x M * phi (a i) (eval x F) ∂stdGaussian n = I_val := by
        unfold I_val
        have hint_i (i : Fin m₁) : Integrable (fun x ↦ c i * (eval x M * phi (a i) (eval x F))) (stdGaussian n) := by
          refine ((integrable_eval M).abs.const_mul |c i|).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
          · have hm_m := (MvPolynomial.continuous_eval M).measurable
            have hf_m := (MvPolynomial.continuous_eval F).measurable
            have hp_c := continuous_phi (ha i)
            apply Measurable.aestronglyMeasurable
            fun_prop
          · rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (abs_nonneg _) (abs_phi_le_one (ha i) _)) (abs_nonneg _)
        calc
          ∑ i, c i * ∫ x, eval x M * phi (a i) (eval x F) ∂stdGaussian n
            = ∑ i, ∫ x, c i * (eval x M * phi (a i) (eval x F)) ∂stdGaussian n :=
              Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
          _ = ∫ x, ∑ i, c i * (eval x M * phi (a i) (eval x F)) ∂stdGaussian n :=
              (integral_finsetSum Finset.univ fun i _ ↦ hint_i i).symm
          _ = _ := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              dsimp only
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_I] at h1
      have h2 : Tendsto (fun q ↦ (lam / 2) * U * rpow_term q) (𝓝[>] 1) (𝓝 ((lam / 2) * U)) := by
        have hr1 : Tendsto rpow_term (𝓝[>] 1) (𝓝 (1 : ℝ)) := by
          simpa [rpow_term] using
            ((Real.continuousAt_rpow_const 1 (-((2 * (d : ℝ) - (k : ℝ)))) (Or.inl one_ne_zero)).tendsto).mono_left
              nhdsWithin_le_nhds
        simpa using hr1.const_mul ((lam / 2) * U)
      have h3 : Tendsto (fun q ↦ (1 / (2 * lam)) * ∑ j, b j * (fj j).slope q) (𝓝[>] 1)
          (𝓝 ((1 / (2 * lam)) * V)) := by
        refine (tendsto_finsetSum (s := Finset.univ) fun j _ ↦ ?_).const_mul (1 / (2 * lam))
        rw [← fresh_boundary hF hd (he j)]
        simpa only [Flow.slope, one_pow, div_one] using (fj j).tendsto_boundary.const_mul (b j)
      exact (h1.add h2).add h3
    have h0_le : 0 ≤ -(sgn * I_val) + (lam / 2) * U + (1 / (2 * lam)) * V := by
      refine ge_of_tendsto hlim_bd ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      refine le_of_tendsto hlim_top ?_
      filter_upwards [eventually_ge_atTop q] with t ht
      exact hanti hq (lt_of_lt_of_le (show 1 < q from hq) ht) ht
    linarith
  have habs_bound : ∀ lam : ℝ, 0 < lam → |I_val| ≤ (lam / 2) * U + (1 / (2 * lam)) * V := by
    intro lam hlam
    rcases le_total 0 I_val with hI | hI
    · simpa [abs_of_nonneg hI] using hbound lam hlam 1 (by norm_num)
    · simpa [abs_of_nonpos hI] using hbound lam hlam (-1) (by norm_num)
  -- Optimize over `lam > 0`:
  change I_val ^ 2 ≤ U * V
  rcases hU0.eq_or_lt with hUz | hUp
  · have hIz : |I_val| ≤ 0 := by
      by_contra! hpos
      rcases hV0.eq_or_lt with hVz | hVp
      · have h1 := habs_bound 1 one_pos
        rw [← hUz, ← hVz] at h1
        linarith
      · let lam := V / |I_val|
        have hlam : 0 < lam := div_pos hVp hpos
        have h1 := habs_bound lam hlam
        rw [← hUz, mul_zero, zero_add] at h1
        have hsimp : (1 / (2 * lam)) * V = |I_val| / 2 := by
          unfold lam; field_simp [hpos.ne', hVp.ne']
        rw [hsimp] at h1
        linarith
    have hI0 : I_val = 0 := abs_nonpos_iff.mp hIz
    rw [hI0, ← hUz]; norm_num
  · rcases hV0.eq_or_lt with hVz | hVp
    · have hIz : |I_val| ≤ 0 := by
        by_contra! hpos
        let lam := |I_val| / U
        have hlam : 0 < lam := div_pos hpos hUp
        have h1 := habs_bound lam hlam
        rw [← hVz, mul_zero, add_zero] at h1
        have hsimp : (lam / 2) * U = |I_val| / 2 := by
          unfold lam; field_simp [hUp.ne']
        rw [hsimp] at h1
        linarith
      have hI0 : I_val = 0 := abs_nonpos_iff.mp hIz
      rw [hI0, ← hVz]; norm_num
    · let lam := √(V / U)
      have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hVp hUp)
      have h1 := habs_bound lam hlam
      have hsq_le : I_val ^ 2 ≤ ((lam / 2) * U + (1 / (2 * lam)) * V) ^ 2 := by
        rw [← sq_abs I_val]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hopt : ((lam / 2) * U + (1 / (2 * lam)) * V) ^ 2 = U * V := by
        have hlsq : lam ^ 2 = V / U := Real.sq_sqrt (div_nonneg hVp.le hUp.le)
        calc
          ((lam / 2) * U + (1 / (2 * lam)) * V) ^ 2
            = (lam ^ 2 * U ^ 2 + 2 * (U * V) + (V ^ 2 / lam ^ 2)) / 4 := by
                field_simp [hlam.ne']; ring
          _ = U * V := by
                rw [hlsq]
                field_simp [hUp.ne', hVp.ne']
                ring
      rwa [hopt] at hsq_le

end Moments
end Chaos.Core
