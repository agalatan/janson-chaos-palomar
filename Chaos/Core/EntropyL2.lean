module

public import Chaos.Core.EntropyEquality
public import Chaos.Core.EntropyRepresentation

@[expose] public section

/-!
# Sharp comparison for the Gaussian Hilbert space

A representative in the polynomial eigenspace transfers both moments and
detects the zero class in `L²`. This yields the equality cases without choosing
a pointwise version of a general element of the closed chaos subspace.

Agent-ID: codex-4db8 · #1203
-/

open MeasureTheory MvPolynomial

namespace Chaos.Core

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n d : ℕ} {f : Lp ℝ 2 (stdGaussian n)}

lemma l2_norm_sq (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ ω, g ω ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq _ _ _ g, L2.inner_def (𝕜 := ℝ)]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

lemma chaos_representative (hf : f ∈ wienerChaos n d) :
    ∃ F : MvPolynomial (Fin n) ℝ, WienerChaos d F ∧
      (fun x ↦ eval x F) =ᵐ[stdGaussian n] f ∧
      gaussE n (F ^ 2) = ‖f‖ ^ 2 ∧
      √(gaussE n (F ^ 2)) = ‖f‖ ∧
      (F = 0 ↔ f = 0) := by
  obtain ⟨F, hF, hrep⟩ := exists_polynomial_of_mem_wienerChaos hf
  have h₂ : gaussE n (F ^ 2) = ‖f‖ ^ 2 := by
    rw [gaussE_apply, l2_norm_sq]
    simp only [map_pow]
    exact integral_congr_ae (hrep.fun_comp (fun a : ℝ ↦ a ^ 2))
  refine ⟨F, hF, hrep, h₂, ?_, ?_⟩
  · rw [h₂, Real.sqrt_sq (norm_nonneg _)]
  · constructor
    · intro h
      simpa [h] using h₂.symm
    · intro h
      by_contra hne
      have hv := gaussE_sq_pos hne
      rw [h₂, h] at hv
      simp at hv

/-- Every element of a positive-order real Wiener chaos satisfies the sharp comparison.
Equality holds precisely in order one or for the zero class. -/
theorem janson_L2 (hd : 0 < d) (hf : f ∈ wienerChaos n d) :
    (∫ x, |f x| ∂stdGaussian n) ≤ √(2 / Real.pi) * ‖f‖ ∧
    ((∫ x, |f x| ∂stdGaussian n) = √(2 / Real.pi) * ‖f‖ ↔ d = 1 ∨ f = 0) := by
  obtain ⟨F, hF, hrep, _, hs, hz⟩ := chaos_representative hf
  have h₁ : (∫ x, |f x| ∂stdGaussian n) = ∫ x, |eval x F| ∂stdGaussian n :=
    integral_congr_ae (hrep.symm.fun_comp abs)
  rw [h₁, ← hs, ← hz]
  exact ⟨hF.l1_le hd, hF.l1_eq_iff hd⟩

/-- The same comparison and equality cases with both moments written as integrals. -/
theorem janson_L2_integral (hd : 0 < d) (hf : f ∈ wienerChaos n d) :
    (∫ x, |f x| ∂stdGaussian n) ≤ √(2 / Real.pi) * √(∫ x, f x ^ 2 ∂stdGaussian n) ∧
    ((∫ x, |f x| ∂stdGaussian n) = √(2 / Real.pi) * √(∫ x, f x ^ 2 ∂stdGaussian n) ↔
      d = 1 ∨ f = 0) := by
  rw [← l2_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact janson_L2 hd hf

end Chaos.Core
