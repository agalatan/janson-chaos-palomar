module

public import Chaos.Core.WickMembership
public import Chaos.Core.EntropyEquality
public import Chaos.Core.EntropyPair

@[expose] public section

/-!
# Sharp first moments for real Gaussian chaoses and pairs

Throughout this file n is the finite dimension, k is the order, and all coordinates
are independent standard real Gaussians. The two components of a pair may depend
on the same coordinates. See `Chaos.Core.EntropyL2` for the closed Hermite subspace.

Agent-ID: codex-4db8 · #1203
-/

open MeasureTheory MvPolynomial
namespace Chaos

variable {n k : ℕ} {F G : MvPolynomial (Fin n) ℝ}

private theorem IsRealChaos.core (hF : IsRealChaos k F) : Core.WienerChaos k F :=
  ⟨hF.1, hF.2⟩

/-- Sharp real comparison in every positive order. -/
theorem real_l1_le (hk : 0 < k) (hF : IsRealChaos k F) :
    (∫ x, |eval x F| ∂gaussianMeasure n) ≤
      √(2 / Real.pi) * √(∫ x, eval x F ^ 2 ∂gaussianMeasure n) := by
  simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using hF.core.l1_le hk

/-- A nonzero higher chaos has a strict gap. -/
theorem real_l1_lt (hk : 1 < k) (hF : IsRealChaos k F)
    (hv : 0 < ∫ x, eval x F ^ 2 ∂gaussianMeasure n) :
    (∫ x, |eval x F| ∂gaussianMeasure n) <
      √(2 / Real.pi) * √(∫ x, eval x F ^ 2 ∂gaussianMeasure n) := by
  have hp : 0 < Core.gaussE n (F ^ 2) := by
    simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using hv
  simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using hF.core.l1_lt hk hp

/-- Equality holds exactly for the zero polynomial or the first chaos. -/
theorem real_l1_eq_iff (hk : 0 < k) (hF : IsRealChaos k F) :
    (∫ x, |eval x F| ∂gaussianMeasure n) =
      √(2 / Real.pi) * √(∫ x, eval x F ^ 2 ∂gaussianMeasure n) ↔ k = 1 ∨ F = 0 := by
  simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using hF.core.l1_eq_iff hk

/-- The eigenvalue equation suffices for the bound and the complete equality criterion. -/
theorem janson (hk : 0 < k) (he : ornsteinUhlenbeck F = -((k : MvPolynomial (Fin n) ℝ) * F)) :
    (∫ x, |eval x F| ∂gaussianMeasure n) ≤
      √(2 / Real.pi) * √(∫ x, eval x F ^ 2 ∂gaussianMeasure n) ∧
    ((∫ x, |eval x F| ∂gaussianMeasure n) =
      √(2 / Real.pi) * √(∫ x, eval x F ^ 2 ∂gaussianMeasure n) ↔ k = 1 ∨ F = 0) := by
  simpa only [Core.gaussE_apply, map_pow, gaussianMeasure, Core.stdGaussian] using
    Core.janson (F := F) hk he

private lemma pair_energy (F G : MvPolynomial (Fin n) ℝ) :
    Core.gaussE n (F ^ 2 + G ^ 2) =
      ∫ x, eval x F ^ 2 + eval x G ^ 2 ∂gaussianMeasure n := by
  rw [Core.gaussE_apply]
  simp only [map_add, map_pow, Core.stdGaussian, gaussianMeasure]

/-- Complex modulus comparison for two real components of the same order. -/
theorem pair_l1_le (hk : 0 < k) (hF : IsRealChaos k F) (hG : IsRealChaos k G) :
    (∫ x, √(eval x F ^ 2 + eval x G ^ 2) ∂gaussianMeasure n) ≤
      √Real.pi / 2 * √(∫ x, eval x F ^ 2 + eval x G ^ 2 ∂gaussianMeasure n) := by
  simpa only [pair_energy, gaussianMeasure, Core.stdGaussian] using
    hF.core.pair_l1_le hG.core hk

/-- Strict comparison needs positive total energy and no covariance assumption. -/
theorem pair_l1_lt (hk : 1 < k) (hF : IsRealChaos k F) (hG : IsRealChaos k G)
    (hv : 0 < ∫ x, eval x F ^ 2 + eval x G ^ 2 ∂gaussianMeasure n) :
    (∫ x, √(eval x F ^ 2 + eval x G ^ 2) ∂gaussianMeasure n) <
      √Real.pi / 2 * √(∫ x, eval x F ^ 2 + eval x G ^ 2 ∂gaussianMeasure n) := by
  have hp : 0 < Core.gaussE n (F ^ 2 + G ^ 2) := by
    rwa [pair_energy]
  simpa only [pair_energy, gaussianMeasure, Core.stdGaussian] using
    hF.core.pair_l1_lt hG.core hk hp

variable {p q : ℕ}

/-- The real comparison for an arbitrary coefficient tensor, allowing repeated indices. -/
theorem realWick_l1_le (hk : 0 < k) (T : (Fin k → Fin n) → ℝ) :
    (∫ x, |realWick T x| ∂gaussianMeasure n) ≤
      √(2 / Real.pi) * √(∫ x, realWick T x ^ 2 ∂gaussianMeasure n) :=
  real_l1_le hk (wickPolynomial_mem T)

/-- Strictness concerns the Wick sum, which can vanish even for nonzero coefficients. -/
theorem realWick_l1_lt (hk : 1 < k) (T : (Fin k → Fin n) → ℝ)
    (hv : 0 < ∫ x, realWick T x ^ 2 ∂gaussianMeasure n) :
    (∫ x, |realWick T x| ∂gaussianMeasure n) <
      √(2 / Real.pi) * √(∫ x, realWick T x ^ 2 ∂gaussianMeasure n) :=
  real_l1_lt hk (wickPolynomial_mem T) hv

/-- The complex comparison for every positive total bidegree, including mixed products. -/
theorem complexWick_l1_le (hk : 0 < p + q) (c : (Fin p → Fin n) → (Fin q → Fin n) → ℂ) :
    (∫ x, ‖complexWick c x‖ ∂gaussianMeasure (n+n)) ≤
      √Real.pi / 2 * √(∫ x, ‖complexWick c x‖ ^ 2 ∂gaussianMeasure (n+n)) := by
  simp only [complexWick, norm_evalPair_sq]
  simp only [norm_evalPair]
  exact pair_l1_le hk (complexWickPolynomial_mem c).1 (complexWickPolynomial_mem c).2

/-- Strictness for a complex Wick sum with positive second moment and total order ≥ 2. -/
theorem complexWick_l1_lt (hk : 1 < p + q) (c : (Fin p → Fin n) → (Fin q → Fin n) → ℂ)
    (hv : 0 < ∫ x, ‖complexWick c x‖ ^ 2 ∂gaussianMeasure (n+n)) :
    (∫ x, ‖complexWick c x‖ ∂gaussianMeasure (n+n)) <
      √Real.pi / 2 * √(∫ x, ‖complexWick c x‖ ^ 2 ∂gaussianMeasure (n+n)) := by
  simp only [complexWick, norm_evalPair_sq] at hv ⊢
  simp only [norm_evalPair]
  exact pair_l1_lt hk (complexWickPolynomial_mem c).1 (complexWickPolynomial_mem c).2 hv

end Chaos
