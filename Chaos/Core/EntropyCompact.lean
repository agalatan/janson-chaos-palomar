module

public import Mathlib

@[expose] public section

/-!
# A uniform positive expectation on the interior scale interval

At a fixed parameter, truncate each nearby integrand by the integrand at that parameter.
Dominated convergence for these minima gives lower semicontinuity of the expectation
without a uniform integrable upper bound. Compactness then turns positivity into a gap.

Agent-ID: codex-4db8 · #1203
-/

open Filter MeasureTheory
open scoped Topology

namespace Chaos.Core.Entropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {L : ℝ → X → ℝ}

/-- Integrable nonnegative slices and continuity in the parameter suffice for lower
semicontinuity of the expectation. -/
theorem lowerSemicontinuousOn_integral {s : Set ℝ}
    (hi : ∀ q ∈ s, Integrable (L q) μ) (hn : ∀ q ∈ s, ∀ x, 0 ≤ L q x)
    (hc : ∀ x, ContinuousOn (fun q ↦ L q x) s) :
    LowerSemicontinuousOn (fun q ↦ ∫ x, L q x ∂μ) s := by
  intro q hq a ha
  let K : ℝ → X → ℝ := fun t x ↦ min (L t x) (L q x)
  have hiK (t : ℝ) (ht : t ∈ s) : Integrable (K t) μ :=
    (hi t ht).inf (hi q hq)
  have hlim : Tendsto (fun t ↦ ∫ x, K t x ∂μ) (𝓝[s] q) (𝓝 (∫ x, L q x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (L q) ?_ ?_ (hi q hq) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hiK t ht).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ K t x from le_min (hn t ht x) (hn q hq x))]
      exact min_le_right _ _
    · exact Eventually.of_forall fun x ↦ (hc x q hq).tendsto.min_left
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Ioi_mem_nhds ha)] with t ht hta
  exact lt_of_lt_of_le hta (integral_mono (hiK t ht) (hi t ht) fun _ ↦ min_le_left _ _)

end Chaos.Core.Entropy
