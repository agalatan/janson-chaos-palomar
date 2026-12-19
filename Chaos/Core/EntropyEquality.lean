module

public import Chaos.Core.EntropyStrict

@[expose] public section

/-!
# Equality in the sharp real comparison

At order one every derivative is constant, so the phase boundary vanishes.
In every higher order only the zero polynomial can attain equality.

Agent-ID: codex-4db8 · #1203
-/

open MeasureTheory MvPolynomial
namespace Chaos.Core

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

private theorem linear_unit (hF : WienerChaos 1 F) (hv : gaussE n (F ^ 2) = 1) :
    (∫ x, |eval x F| ∂stdGaussian n) = √(2 / Real.pi) := by
  have hc (i : Fin n) : pderiv i F = C (constantCoeff (pderiv i F)) :=
    eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero (hF.pderiv i).deg)
  have hg : gam F F = C (∑ i, constantCoeff (pderiv i F) ^ 2) := by
    rw [gam, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, sq, ← hc]
  have hm := hF.gamma_mean hv
  rw [hg, (gaussE_isGaussianExpectation n).const] at hm
  rw [hm] at hg
  have hz : phaseBoundary 1 F = 0 := by simp [phaseBoundary, hg]
  rw [hF.phaseBoundary_eq hv] at hz
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  exact (div_eq_one_iff_eq (by positivity : √(2 / Real.pi) ≠ 0)).mp he.symm

/-- Among nonzero real chaoses exactly order one attains the Gaussian constant. -/
theorem WienerChaos.l1_eq_iff (hF : WienerChaos d F) (hd : 0 < d) :
    ((∫ x, |eval x F| ∂stdGaussian n) = √(2 / Real.pi) * √(gaussE n (F ^ 2))) ↔
      d = 1 ∨ F = 0 := by
  by_cases hz : F = 0
  · simp [hz]
  have hv := gaussE_sq_pos hz
  rcases Nat.eq_or_lt_of_le hd with h | h
  · subst d
    obtain ⟨h₂, h₁⟩ := normalized_moments F hv
    have hu := linear_unit (hF.const_mul _) h₂
    rw [h₁] at hu
    exact iff_of_true ((div_eq_iff (Real.sqrt_pos.mpr hv).ne').mp hu) (Or.inl rfl)
  · exact iff_of_false (hF.l1_lt h hv).ne (not_or.mpr ⟨h.ne', hz⟩)

/-- The eigenvalue equation alone suffices. No degree or normalization hypothesis is needed. -/
theorem janson (hd : 0 < d) (he : ouL F = -((d : MvPolynomial (Fin n) ℝ) * F)) :
    (∫ x, |eval x F| ∂stdGaussian n) ≤ √(2 / Real.pi) * √(gaussE n (F ^ 2)) ∧
    ((∫ x, |eval x F| ∂stdGaussian n) = √(2 / Real.pi) * √(gaussE n (F ^ 2)) ↔
      d = 1 ∨ F = 0) :=
  ⟨(WienerChaos.of_ouL he).l1_le hd, (WienerChaos.of_ouL he).l1_eq_iff hd⟩

end Chaos.Core
