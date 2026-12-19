module

public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Dimension-free even moments of Gaussian chaos

Gaussian integration by parts relates the even moment of order `2(k+1)`
to mixed moments of the first derivatives. Young's inequality bounds these
using the same moment one chaos order lower. This gives the usual Gaussian
hypercontractive constant at even exponents, with no semigroup estimates.

Agent-ID: codex-4db8 · #1216
-/

open MeasureTheory MvPolynomial

namespace Chaos.Core

variable {n d : ℕ} {F G : MvPolynomial (Fin n) ℝ}

private lemma young_even (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (k + 1 : ℝ) * (a ^ k * b) ≤ k * a ^ (k + 1) + b ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_right ih hb
    have hs := mul_nonneg (mul_nonneg (show 0 ≤ (k + 1 : ℝ) by positivity)
      (pow_nonneg ha k)) (sq_nonneg (a - b))
    simp only [pow_succ] at h hs ⊢
    linarith only [h, hs]

private lemma gam_odd (F : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    gam ((F ^ 2) ^ k * F) F = C (2 * (k : ℝ) + 1) * ((F ^ 2) ^ k * gam F F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, gam_mul_left, ih, sq F, gam_mul_left]
    push_cast
    simp only [map_add, map_one, map_mul, map_natCast, map_ofNat]
    ring

private lemma even_ibp (hF : WienerChaos d F) (k : ℕ) :
    (d : ℝ) * gaussE n ((F ^ 2) ^ (k + 1)) =
      (2 * k + 1 : ℝ) * ∑ i, gaussE n ((F ^ 2) ^ k * (pderiv i F) ^ 2) := by
  have h := (gaussE_isGaussianExpectation n).ibp_ouL ((F ^ 2) ^ k * F) F
  have he : (F ^ 2) ^ k * F * -((d : MvPolynomial (Fin n) ℝ) * F) =
      -(C (d : ℝ) * (F ^ 2) ^ (k + 1)) := by
    rw [map_natCast, pow_succ]
    ring
  rw [hF.eig, he, map_neg, C_mul_apply, gam_odd, C_mul_apply, gam, Finset.mul_sum,
    map_sum, neg_inj] at h
  simpa only [sq] using h

private lemma gaussE_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (F G : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (k + 1 : ℝ) * (a ^ k * b * gaussE n ((F ^ 2) ^ k * G ^ 2)) ≤
      k * (a ^ (k + 1) * gaussE n ((F ^ 2) ^ (k + 1))) +
      b ^ (k + 1) * gaussE n ((G ^ 2) ^ (k + 1)) := by
  have hmono {P Q : MvPolynomial (Fin n) ℝ} (hle : ∀ x, eval x P ≤ eval x Q) :
      gaussE n P ≤ gaussE n Q :=
    integral_mono (integrable_eval _) (integrable_eval _) hle
  rw [← C_mul_apply, ← C_mul_apply, ← C_mul_apply, ← C_mul_apply, ← C_mul_apply, ← map_add]
  refine hmono fun x ↦ ?_
  simp only [map_mul, map_add, eval_C, map_pow]
  have h := young_even k (mul_nonneg ha (sq_nonneg (eval x F)))
    (mul_nonneg hb (sq_nonneg (eval x G)))
  simp only [mul_pow] at h
  linarith only [h]

private lemma mixed_even {b L : ℝ} (hb : 0 ≤ b) (F : MvPolynomial (Fin n) ℝ) (k : ℕ)
    (ih : gaussE n ((G ^ 2) ^ (k + 1)) ≤ (L * gaussE n (G ^ 2)) ^ (k + 1)) :
    (k + 1 : ℝ) * b * gaussE n ((F ^ 2) ^ k * G ^ 2) ≤
      (k * gaussE n ((F ^ 2) ^ (k + 1)) + (b * L) ^ (k + 1)) * gaussE n (G ^ 2) := by
  by_cases hz : G = 0
  · simp [hz]
  let a := gaussE n (G ^ 2)
  have ha : 0 < a := gaussE_sq_pos hz
  have h := gaussE_young ha.le hb F G k
  have h' := mul_le_mul_of_nonneg_left ih (pow_nonneg hb (k + 1))
  apply le_of_mul_le_mul_left _ (pow_pos ha k)
  simp only [mul_pow, pow_succ, a] at h h' ⊢
  linarith only [h, h']

/-- The order-`2(k+1)` Gaussian hypercontractive bound for every real chaos,
independently of the number of input coordinates. -/
theorem WienerChaos.even_moment_le (hF : WienerChaos d F) (k : ℕ) :
    gaussE n ((F ^ 2) ^ (k + 1)) ≤
      ((2 * k + 1 : ℝ) ^ d * gaussE n (F ^ 2)) ^ (k + 1) := by
  induction d generalizing F with
  | zero =>
    have hc := eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero hF.deg)
    rw [hc, ← map_pow, ← map_pow, (gaussE_isGaussianExpectation n).const,
      (gaussE_isGaussianExpectation n).const, pow_zero, one_mul]
  | succ d ih =>
    by_cases hz : F = 0
    · simp [hz]
    have hv := gaussE_sq_pos hz
    let b := (2 * k + 1 : ℝ) * gaussE n (F ^ 2)
    have hb : 0 ≤ b := by unfold b; positivity
    have hm (i : Fin n) := mixed_even hb F k (ih (hF.pderiv i))
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hm i)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    have h₀ : ∑ i, gaussE n ((MvPolynomial.pderiv i F) ^ 2) =
        ((d + 1 : ℕ) : ℝ) * gaussE n (F ^ 2) := by
      simpa using (even_ibp hF 0).symm
    rw [h₀, show b * (2 * k + 1 : ℝ) ^ d =
      (2 * k + 1 : ℝ) ^ (d + 1) * gaussE n (F ^ 2) by unfold b; rw [pow_succ]; ring] at h
    have he := even_ibp hF k
    unfold b at h
    apply le_of_mul_le_mul_left _ (mul_pos
      (show 0 < ((d + 1 : ℕ) : ℝ) by positivity) hv)
    linarith only [h, congrArg (fun z ↦ (k + 1 : ℝ) * gaussE n (F ^ 2) * z) he]

end Chaos.Core
