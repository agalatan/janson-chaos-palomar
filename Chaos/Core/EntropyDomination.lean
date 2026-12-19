module

public import Chaos.Core.EntropyFlow
public import Chaos.Core.EntropyRegular

@[expose] public section

/-!
# Differentiating the phase expectation

On each compact subinterval the denominators are bounded away from zero
uniformly in both Gaussian vectors. The derivative only needs domination
in the interior, since the minor axis vanishes at the real endpoint.

Agent-ID: codex-4db8 · #1203
-/

noncomputable section
namespace Chaos.Core.Entropy.Flow
open MeasureTheory Complex EntropyKernel Filter
open scoped ComplexConjugate Topology

variable {n : ℕ} (f : Flow n) {s : Set ℝ} {q : ℝ}

theorem regular_val (hs : IsCompact s) (P : MvPolynomial (Fin n) ℂ) :
    Regular s (f.val P) :=
  Regular.eval (z := f.Z) P (Regular.ellipse hs f.w)

theorem regular_reg (hs : IsCompact s) :
    Regular s (fun q (_ : Sample n) ↦ (f.reg q : ℂ)) :=
  Regular.of_continuousOn hs (by unfold reg; fun_prop)

theorem regular_div {g : ℝ → Sample n → ℂ} (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t)
    (hg : Regular s g) (k : ℕ) :
    Regular s (fun q x ↦ g q x / (f.h q x * conj (f.h q x) + f.reg q) ^ k) := by
  have hh := f.regular_val hs f.H
  refine hg.div (((hh.mul hh.conj).add (f.regular_reg hs)).pow k) (pow_pos f.hε k) ?_
  intro t ht x
  rw [norm_pow, mul_conj, normSq_eq_norm_sq, ← ofReal_add, norm_real, Real.norm_eq_abs]
  refine pow_le_pow_left₀ f.hε.le (le_trans ?_ (le_abs_self _)) _
  exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_right f.hε.le (one_le_pow₀ (hl t ht)))

theorem regular_G (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) : Regular s f.G := by
  have h := f.regular_div hs hl ((f.regular_val hs f.H).conj.pow 2) 1
  simp only [pow_one] at h
  exact (f.regular_val hs f.A).mul h

theorem regular_dy (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) :
    Regular s (fun q x ↦ dy (f.h q x) (conj (f.h q x)) (f.reg q)) := by
  have h := f.regular_val hs f.H
  exact f.regular_div hs hl (h.conj.mul ((h.mul h.conj).add
    ((Regular.const 2).mul (f.regular_reg hs)))) 2

theorem regular_U (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.U i) := by
  have h := f.regular_val hs f.H
  have hk := f.regular_div hs hl (h.conj.pow 2) 1
  simp only [pow_one] at hk
  exact ((f.regular_val hs (MvPolynomial.pderiv i f.A)).mul hk).add
    (((f.regular_val hs f.A).mul (f.regular_div hs hl (h.conj.pow 3).neg 2)).mul
      (f.regular_val hs (MvPolynomial.pderiv i f.H)))

theorem regular_B (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.B i) :=
  ((f.regular_val hs f.A).mul (f.regular_dy hs hl)).mul
    (f.regular_val hs (MvPolynomial.pderiv i f.H)).conj

theorem regular_T (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.T i) := by
  have h := f.regular_val hs f.H
  have hu := f.regular_val hs (MvPolynomial.pderiv i f.H)
  have hc := f.regular_div hs hl (((h.conj.pow 2).mul
    ((h.mul h.conj).add ((Regular.const 3).mul (f.regular_reg hs)))).neg) 3
  exact (((f.regular_val hs (MvPolynomial.pderiv i f.A)).mul (f.regular_dy hs hl)).add
    (((f.regular_val hs f.A).mul hc).mul hu)).mul hu.conj

theorem regular_D (hs : IsCompact s) (hl : ∀ t ∈ s, 1 ≤ t) (i : Fin n) :
    Regular s (f.D i) := by
  have hu := f.regular_val hs (MvPolynomial.pderiv i f.H)
  have hv := f.regular_val hs (MvPolynomial.pderiv i (MvPolynomial.pderiv i f.H))
  have hd := f.regular_div hs hl ((Regular.const 2).mul ((f.regular_reg hs).pow 2)) 3
  exact (f.regular_val hs f.A).mul ((hd.mul (hu.conj.pow 2)).add
    ((f.regular_dy hs hl).mul hv.conj))

theorem regular_G' (hs : IsCompact s) (hl : ∀ t ∈ s, 1 < t) : Regular s f.G' := by
  have hl' : ∀ t ∈ s, 1 ≤ t := fun t ht ↦ (hl t ht).le
  have hr : Regular s (fun q (_ : Sample n) ↦ (f.reg' q : ℂ)) :=
    Regular.of_continuousOn hs (by unfold reg'; fun_prop)
  have he := f.regular_div hs hl' ((f.regular_val hs f.H).conj.pow 2).neg 2
  refine (((f.regular_val hs f.A).mul he).mul hr).add ?_
  refine Regular.sum Finset.univ (F := fun i q x ↦ f.V q x i * f.U i q x +
    conj (f.V q x i) * f.B i q x) fun i _ ↦ ?_
  have hv := Regular.speed hs hl f.w f.hw i
  exact (hv.mul (f.regular_U hs hl' i)).add (hv.conj.mul (f.regular_B hs hl' i))

theorem hasDerivAt_mean (hq : 1 < q) :
    HasDerivAt (fun t ↦ ∫ x, f.G t x ∂law n) (∫ x, f.G' q x ∂law n) q := by
  obtain ⟨r, hr, hrq⟩ := exists_between hq
  have hs : Set.Icc r (q + 1) ∈ 𝓝 q := Icc_mem_nhds hrq (by linarith)
  have hl : ∀ t ∈ Set.Icc r (q + 1), 1 < t := fun _ ht ↦ hr.trans_le ht.1
  have hg := f.regular_G isCompact_Icc (fun t ht ↦ (hl t ht).le)
  have hd := f.regular_G' isCompact_Icc hl
  exact hg.bound.hasDerivAt_integral hd.bound hs hg.2 (hd.continuous (mem_of_mem_nhds hs))
    (fun x t ht ↦ f.hasDerivAt_G (hl t ht) x)

end Chaos.Core.Entropy.Flow
