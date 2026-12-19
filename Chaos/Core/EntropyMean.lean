module

public import Chaos.Core.EntropyDomination
public import Chaos.Core.EntropySpatial
public import Chaos.Core.EntropyStein

@[expose] public section

/-!
# The square identity in expectation

For each complex input the rotation has mean zero. The second directional
derivative is exactly the paired Gaussian integration by parts of the
correction. This leaves an explicit real, nonpositive derivative.

Agent-ID: codex-4db8 · #1203
-/

noncomputable section
namespace Chaos.Core.Entropy.Flow

open MeasureTheory Complex EntropyKernel

variable {n : ℕ} (f : Flow n) {q : ℝ}

private theorem remainders (hq : 1 < q) (i : Fin n) :
    Integrable (f.remainder i q) (law n) ∧ (∫ x, f.remainder i q x ∂law n) = 0 := by
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have hl : ∀ t ∈ ({q} : Set ℝ), 1 ≤ t := fun t ht ↦ (Set.mem_singleton_iff.mp ht).symm ▸ hq.le
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hg := f.regular_G hs hl
  have hu := f.regular_U hs hl i
  have hb := f.regular_B hs hl i
  have ht' := f.regular_T hs hl i
  have hd := f.regular_D hs hl i
  let a := major (f.w i) q
  let b := minor (f.w i) q
  have hx := Regular.fst (s := ({q} : Set ℝ)) i
  have hy := Regular.snd (s := ({q} : Set ℝ)) i
  have ha := Regular.const (n := n) (s := ({q} : Set ℝ)) (a : ℂ)
  have hc := Regular.const (n := n) (s := ({q} : Set ℝ)) (I * b)
  have hyGx := (hy.mul ((ha.mul hu).add (ha.mul hb))).integrable ht
  have hxGy := (hx.mul ((hc.mul hu).sub (hc.mul hb))).integrable ht
  have hr := integral_rotation i (f.G q)
    (fun x ↦ alongX a (f.U i q x) (f.B i q x)) (fun x ↦ alongY b (f.U i q x) (f.B i q x))
    ((hy.mul hg).integrable ht) ((hx.mul hg).integrable ht) hyGx hxGy
    ((hx.mul (hy.mul hg)).integrable ht) (f.G_fst hq i) (f.G_snd hq i)
  have hi := integral_scale i a b (f.B i q)
    (fun x ↦ alongX a (f.T i q x) (f.D i q x)) (fun x ↦ alongY b (f.T i q x) (f.D i q x))
    (hb.integrable ht) (((ha.mul ht').add (ha.mul hd)).integrable ht)
    (((hc.mul ht').sub (hc.mul hd)).integrable ht)
    ((hx.mul hb).integrable ht) ((hy.mul hb).integrable ht) (f.B_fst hq i) (f.B_snd hq i)
  have hcorr : Integrable (fun x ↦ correction (f.w i) q (x.1 i) (x.2 i) * f.B i q x)
      (law n) := by
    have hc' := (((hx.mul (Regular.const (2 * (a : ℂ))⁻¹)).add
      (((Regular.const I).mul hy).mul (Regular.const (2 * (b : ℂ))⁻¹))).mul hb).integrable ht
    simpa only [correction, div_eq_mul_inv, a, b] using hc'
  have ha0 : 0 < a := major_pos _ hq.le
  have hb0 : 0 < b := minor_pos (f.hw i) hq
  simp only [recover_bar ha0 hb0] at hi
  have hrot := (hyGx.sub' hxGy).const_mul (rotation (f.w i) q)
  have hdif := hcorr.sub' (hd.integrable ht)
  refine ⟨hrot.sub hdif, ?_⟩
  unfold remainder alongX alongY
  rw [integral_sub hrot hdif, integral_const_mul, integral_sub hcorr (hd.integrable ht)]
  rw [show (∫ x, correction (f.w i) q (x.1 i) (x.2 i) * f.B i q x ∂law n) =
    ∫ x, f.D i q x ∂law n from hi]
  unfold a b alongX alongY at hr
  unfold law
  rw [hr, mul_zero, sub_self, sub_zero]

/-- Exact differential identity at every interior scale, in arbitrary dimension. -/
theorem mean_square (hq : 1 < q) :
    (q : ℂ) * (∫ x, f.G' q x ∂law n) - (f.d : ℂ) * (∫ x, f.G q x ∂law n) =
      -↑(∫ x, mass (f.h q x) (f.a q x) (f.reg q) ∂law n) := by
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have hl : ∀ t ∈ ({q} : Set ℝ), 1 < t := by simpa
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hp := ((f.regular_G' hs hl).integrable ht).const_mul (q : ℂ)
  have hg := ((f.regular_G hs (fun t ht ↦ (hl t ht).le)).integrable ht).const_mul (f.d : ℂ)
  have hi (i : Fin n) := (f.remainders hq i).1.const_mul (f.w i : ℂ)
  have hj := integrable_finsetSum Finset.univ (fun i _ ↦ hi i)
  have hz : (∫ x, ∑ i, (f.w i : ℂ) * f.remainder i q x ∂law n) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, (f.remainders hq i).2, mul_zero]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hp hg, ← sub_zero
    (∫ x, _ - _ ∂law n), ← hz, ← integral_sub (hp.sub' hg) hj, ← integral_complex_ofReal, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact sub_eq_of_eq_add (f.square_identity hq x)

end Chaos.Core.Entropy.Flow
