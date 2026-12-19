module

public import Chaos.Core.EntropyGrowth

@[expose] public section

/-!
# Splitting the first pair of real Gaussian coordinates

Regard the sample as a vector of pairs, split off the entry at zero, and
return to a pair of vectors. This gives an integral identity even when no
measurability or integrability of the test has been established yet.

Agent-ID: codex-4db8 · #1203
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace Chaos.Core.Entropy

instance (n : ℕ) : (law n).IsOpenPosMeasure := by
  let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let _ : Measure.IsOpenPosMeasure (stdGaussian n) := by
    unfold stdGaussian
    infer_instance
  unfold law
  infer_instance

variable {n : ℕ}

/-- Prepend the two new coordinates at index zero in their respective vectors. -/
def prepend (p : Sample n × ℝ × ℝ) : Sample (n + 1) :=
  (Fin.cons p.2.1 p.1.1, Fin.cons p.2.2 p.1.2)

private def prependEquiv (n : ℕ) : Sample n × ℝ × ℝ ≃ᵐ Sample (n + 1) :=
  MeasurableEquiv.prodComm.trans <|
    ((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm).trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0).symm.trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1)))

private theorem prependEquiv_eq (n : ℕ) :
    (prependEquiv n : Sample n × ℝ × ℝ → Sample (n + 1)) = prepend := by
  funext p
  let v : Fin n → ℝ × ℝ := fun i ↦ (p.1.1 i, p.1.2 i)
  change MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n + 1))
    (@Fin.insertNth n (fun _ ↦ ℝ × ℝ) 0 p.2 v) = prepend p
  rw [Fin.insertNth_zero']
  change (Prod.fst ∘ Fin.cons p.2 v, Prod.snd ∘ Fin.cons p.2 v) = prepend p
  rw [Fin.comp_cons, Fin.comp_cons]
  rfl

/-- Prepending is a measurable embedding, so change of variables applies to all tests. -/
theorem measurableEmbedding_prepend (n : ℕ) :
    MeasurableEmbedding (prepend (n := n)) := by
  rw [← prependEquiv_eq]
  exact (prependEquiv n).measurableEmbedding

private theorem pairs_preserving (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (Measure.pi fun _ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) (law n) :=
  measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)

/-- The old vectors and the new pair have independent Gaussian laws. -/
theorem measurePreserving_prepend (n : ℕ) :
    MeasurePreserving prepend ((law n).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (law (n + 1)) := by
  rw [← prependEquiv_eq]
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have h₁ := (MeasurePreserving.id μ).prod ((pairs_preserving n).symm _)
  have h₂ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm _
  have hs : MeasurePreserving Prod.swap ((law n).prod μ) (μ.prod (law n)) :=
    Measure.measurePreserving_swap
  exact (pairs_preserving (n + 1)).comp (h₂.comp (h₁.comp hs))

/-- Integrability is unchanged by exposing the first two coordinates. -/
theorem integrable_comp_prepend (F : Sample (n + 1) → ℝ) :
    Integrable (fun p ↦ F (prepend p))
      ((law n).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) ↔
      Integrable F (law (n + 1)) :=
  (measurePreserving_prepend n).integrable_comp_emb (measurableEmbedding_prepend n)

/-- Split the first Gaussian pair from an integral on the larger sample space. -/
theorem integral_comp_prepend (F : Sample (n + 1) → ℝ) :
    ∫ p, F (prepend p) ∂(law n).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ x, F x ∂law (n + 1) :=
  (measurePreserving_prepend n).integral_comp (measurableEmbedding_prepend n) F

end Chaos.Core.Entropy
