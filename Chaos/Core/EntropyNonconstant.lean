module

public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Nonconstant gradient energy in higher chaos

The Gaussian mean of the Laplacian of a squared eigenfunction is twice its
Dirichlet energy. Applying this identity to each first derivative shows that
the gradient energy of a normalized higher chaos has positive mean Laplacian.

Agent-ID: codex-4db8 · #1203
-/

open MvPolynomial

namespace Chaos.Core

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ}

private theorem mean_laplacian_sq {a : ℝ} (he : ouL F = C a * F) :
    (∑ i, gaussE n (pderiv i (pderiv i (F * F)))) = -2 * a * gaussE n (F * F) := by
  have hE := gaussE_isGaussianExpectation n
  have ho (i : Fin n) : gaussE n (F * pderiv i (pderiv i F)) = 0 := by
    refine hE.ortho_eigen (show a ≠ a + 2 by linarith) he ?_
    rw [ouL_pderiv, ouL_pderiv, he, pderiv_C_mul, map_add, pderiv_C_mul, map_add, map_ofNat]
    ring
  have hterm (i : Fin n) : gaussE n (pderiv i (pderiv i (F * F))) =
      gaussE n (pderiv i F * pderiv i F) + gaussE n (pderiv i F * pderiv i F) := by
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, mul_comm (pderiv i (pderiv i F)) F]
    simp only [map_add, ho, zero_add, add_zero]
  have hg := hE.ibp_ouL F F
  rw [he, mul_left_comm F, C_mul_apply, gam, map_sum] at hg
  simp only [hterm, Finset.sum_add_distrib]
  linarith

/-- At some input the gradient energy of a normalized higher chaos differs from its mean. -/
theorem WienerChaos.exists_gamma_ne (hF : WienerChaos d F) (hd : 1 < d)
    (hv : gaussE n (F ^ 2) = 1) : ∃ x : Fin n → ℝ, eval x (gam F F) ≠ (d : ℝ) := by
  have he : ouL F = C (-(d : ℝ)) * F := by
    rw [map_neg, map_natCast, neg_mul]
    exact hF.eig
  have hi (i : Fin n) : ouL (MvPolynomial.pderiv i F) =
      C (1 - (d : ℝ)) * MvPolynomial.pderiv i F := by
    rw [ouL_pderiv, he, pderiv_C_mul, map_sub, map_one, map_neg]
    ring
  have hmean : gaussE n (gam F F) = d := by
    have hg := (gaussE_isGaussianExpectation n).ibp_ouL F F
    rw [he, mul_left_comm F, C_mul_apply, ← sq, hv] at hg
    linarith
  have hlap : (∑ j, gaussE n (MvPolynomial.pderiv j (MvPolynomial.pderiv j (gam F F)))) =
      -2 * (1 - (d : ℝ)) * gaussE n (gam F F) := by
    simp only [gam, map_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mean_laplacian_sq (hi i)
  by_contra! h
  have hc : gam F F = C (d : ℝ) := MvPolynomial.funext fun x ↦ by rw [h, eval_C]
  rw [hmean, hc] at hlap
  simp only [pderiv_C, map_zero, Finset.sum_const_zero] at hlap
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  linarith [mul_pos (sub_pos.mpr hd') (zero_lt_one.trans hd')]

end Chaos.Core
