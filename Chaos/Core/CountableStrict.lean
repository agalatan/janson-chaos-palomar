module

public import Chaos.Core.CountableSubspace
public import Chaos.DensitySphere
public import Chaos.Polarized

@[expose] public section

/-!
# Unconditional strictness on the closed countable Wiener chaos

For any polynomial `F` in the order-`d` Wiener chaos (`d ≥ 2`) with unit variance,
inhomogeneous fourth-moment hypercontractivity bounds `E‖A_r‖⁴ ≤ C_d (E‖A_r‖²)²`
independently of the number `n` of Gaussian inputs, while elliptic covariance scaling
(`Chaos.elliptic_norm_sq_eq`, `Chaos.elliptic_inner_eq`) gives `E‖F_r‖² = 1` and lower-bounds
`E‖A_r‖²` by `(E[F² (Xᵢ² - 1)])²` on every input coordinate `i`.

Combining Paley–Zygmund on `‖A_r‖²` with Markov's inequality on `Q_r` over `r ∈ [1/2, 3/4]`
yields an explicit dimension-free lower bound on `Chaos.sphereSide d F b` at every radius
`b ∈ ℝ`. Passing along normalized polynomial approximations and invoking
`exists_coord_sq_pos_countable` proves that the `L¹`, squared-excess, and all-`Lᵖ` (`p ≠ 2`)
comparisons are strict for every nonzero element of `countableWienerChaos X hX d` when `d ≥ 2`.

Agent-ID: gemini-fc45 · #1430
-/

open MeasureTheory MvPolynomial Complex Filter Set
open ProbabilityTheory hiding stdGaussian
open scoped Real Topology Interval ComplexConjugate

noncomputable section
namespace Chaos.Core

section degree_hypercontractivity

variable {N : ℕ}

private def hermiteSpanLe (N M : ℕ) : Submodule ℝ (MvPolynomial (Fin N) ℝ) :=
  Submodule.span ℝ {P | ∃ α : Fin N → ℕ, (∑ i, α i) ≤ M ∧ P = hermiteProduct α}

private lemma hermiteSpanLe_mono {k m : ℕ} (hkm : k ≤ m) :
    hermiteSpanLe N k ≤ hermiteSpanLe N m :=
  Submodule.span_mono fun _ ⟨α, hα, hp⟩ ↦ ⟨α, hα.trans hkm, hp⟩

private lemma hermiteProduct_update_split (α : Fin N → ℕ) (i : Fin N) (m : ℕ) :
    hermiteProduct (Function.update α i m) =
      hermiteFactor i m * ∏ j ∈ Finset.univ.erase i, hermiteFactor j (α j) := by
  have hsplit := (Finset.mul_prod_erase Finset.univ
    (fun j ↦ hermiteFactor j (Function.update α i m j)) (Finset.mem_univ i)).symm
  refine hsplit.trans ?_
  rw [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma sum_update_eq (α : Fin N → ℕ) (i : Fin N) (m : ℕ) :
    (∑ j, Function.update α i m j) + α i = m + ∑ j, α j := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ Function.update α i m j) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
  rw [Function.update_self] at h1
  have hrest : (∑ j ∈ Finset.univ.erase i, Function.update α i m j) =
      ∑ j ∈ Finset.univ.erase i, α j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [hrest] at h1
  omega

private lemma pderiv_self_hermiteFactor' (i : Fin N) (m : ℕ) :
    pderiv i (hermiteFactor i (m + 1)) = C ((m + 1 : ℕ) : ℝ) * hermiteFactor i m := by
  induction m with
  | zero => simp [hermiteFactor]
  | succ k ih =>
    have hstep : hermiteFactor i (k + 2) =
        X i * hermiteFactor i (k + 1) - C ((k + 1 : ℕ) : ℝ) * hermiteFactor i k := by
      change X i * hermiteFactor i (k + 1) - pderiv i (hermiteFactor i (k + 1)) = _
      rw [ih]
    rw [hstep, map_sub, pderiv_mul, pderiv_X_self, pderiv_C_mul, ih]
    have hrec : X i * hermiteFactor i k - pderiv i (hermiteFactor i k) =
        hermiteFactor i (k + 1) := rfl
    have hcast : C ((k + 2 : ℕ) : ℝ) = (1 : MvPolynomial (Fin N) ℝ) + C ((k + 1 : ℕ) : ℝ) := by
      push_cast; simp only [map_add, map_one, map_ofNat]; ring
    rw [hcast]
    linear_combination C ((k + 1 : ℕ) : ℝ) * hrec

private lemma mul_X_mem_hermiteSpanLe (i : Fin N) {k : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P ∈ hermiteSpanLe N k) :
    P * X i ∈ hermiteSpanLe N (k + 1) := by
  refine Submodule.span_induction (p := fun Q _ ↦ Q * X i ∈ hermiteSpanLe N (k + 1))
    ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨α, hα, rfl⟩
    have hself := hermiteProduct_update_split α i (α i)
    rw [Function.update_eq_self] at hself
    have hsplit : hermiteProduct α * X i =
        (hermiteFactor i (α i) * X i) * ∏ j ∈ Finset.univ.erase i, hermiteFactor j (α j) := by
      rw [hself]; ring
    rw [hsplit]
    cases hm : α i with
    | zero =>
      have h0 : hermiteFactor i 0 * X i = hermiteFactor i 1 := by simp [hermiteFactor]
      rw [h0, ← hermiteProduct_update_split]
      refine Submodule.subset_span ⟨Function.update α i 1, ?_, rfl⟩
      have hsum := sum_update_eq α i 1
      omega
    | succ m =>
      have hsucc : hermiteFactor i (m + 1) * X i =
          hermiteFactor i (m + 2) + C ((m + 1 : ℕ) : ℝ) * hermiteFactor i m := by
        have hstep : hermiteFactor i (m + 2) =
            X i * hermiteFactor i (m + 1) - C ((m + 1 : ℕ) : ℝ) * hermiteFactor i m := by
          change X i * hermiteFactor i (m + 1) - pderiv i (hermiteFactor i (m + 1)) = _
          rw [pderiv_self_hermiteFactor']
        rw [hstep]; ring
      rw [hsucc, add_mul, mul_assoc, ← hermiteProduct_update_split,
        ← hermiteProduct_update_split, C_mul']
      refine (hermiteSpanLe N (k + 1)).add_mem ?_ ((hermiteSpanLe N (k + 1)).smul_mem _ ?_)
      · refine Submodule.subset_span ⟨Function.update α i (m + 2), ?_, rfl⟩
        have hsum := sum_update_eq α i (m + 2)
        omega
      · refine Submodule.subset_span ⟨Function.update α i m, ?_, rfl⟩
        have hsum := sum_update_eq α i m
        omega
  · simp [(hermiteSpanLe N (k + 1)).zero_mem]
  · exact fun p q _ _ hp hq ↦ add_mul p q (X i) ▸ (hermiteSpanLe N (k + 1)).add_mem hp hq
  · exact fun c p _ hp ↦ smul_mul_assoc c p (X i) ▸ (hermiteSpanLe N (k + 1)).smul_mem c hp

private lemma monomial_mem_hermiteSpanLe :
    ∀ (k : ℕ) (s : Fin N →₀ ℕ) (a : ℝ),
      (s.sum fun _ e ↦ e) ≤ k → monomial s a ∈ hermiteSpanLe N k
  | 0, s, a, hs => by
    have hs0 : s = 0 := by
      ext j
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hj : j ∈ s.support
      · have hle : s j ≤ s.sum fun _ e ↦ e := by
          rw [Finsupp.sum]
          exact Finset.single_le_sum (f := fun i ↦ s i) (fun _ _ ↦ Nat.zero_le _) hj
        omega
      · exact Finsupp.notMem_support_iff.mp hj
    rw [hs0]
    have h0 : hermiteProduct (0 : Fin N → ℕ) = 1 := by simp [hermiteProduct, hermiteFactor]
    have hm : (monomial 0 a : MvPolynomial (Fin N) ℝ) = a • hermiteProduct 0 := by
      rw [h0, Algebra.smul_def, mul_one]; rfl
    rw [hm]
    exact (hermiteSpanLe N 0).smul_mem a (Submodule.subset_span ⟨0, by simp, rfl⟩)
  | k + 1, s, a, hs => by
    rcases Nat.of_le_succ hs with hle | heq
    · exact hermiteSpanLe_mono (Nat.le_succ k) (monomial_mem_hermiteSpanLe k s a hle)
    · have hne : s.support.Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have : (s.sum fun _ e ↦ e) = 0 := by simp [Finsupp.sum, h_empty]
        omega
      obtain ⟨i, hi_mem⟩ := hne
      have hi_pos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
      let s' : Fin N →₀ ℕ := s - Finsupp.single i 1
      have hs_eq : s' + Finsupp.single i 1 = s := by
        ext j
        simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; omega
        · simp [hij]
      have hs'_sum : (s'.sum fun _ e ↦ e) ≤ k := by
        have hadd : (s' + Finsupp.single i 1).sum (fun _ e ↦ e) =
            (s'.sum fun _ e ↦ e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        rw [hs_eq] at hadd
        omega
      have hmul : monomial s a = monomial s' a * X i := by
        rw [X, monomial_mul_monomial, mul_one, hs_eq]
      rw [hmul]
      exact mul_X_mem_hermiteSpanLe i (monomial_mem_hermiteSpanLe k s' a hs'_sum)

private lemma mem_hermiteSpanLe_of_totalDegree_le {M : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.totalDegree ≤ M) :
    P ∈ hermiteSpanLe N M := by
  rw [P.as_sum]
  refine (hermiteSpanLe N M).sum_mem fun s hs ↦ ?_
  exact monomial_mem_hermiteSpanLe M s (P.coeff s) ((MvPolynomial.le_totalDegree hs).trans hP)

private lemma hermite_factor_wienerChaos (i : Fin N) (m d : ℕ) {Q : MvPolynomial (Fin N) ℝ}
    (hQ : WienerChaos d Q) (hdQ : pderiv i Q = 0) :
    WienerChaos (m + d) (hermiteFactor i m * Q) := by
  induction m with
  | zero =>
    simp only [hermiteFactor, one_mul, zero_add]
    exact hQ
  | succ m ih =>
    have hstep : hermiteFactor i (m + 1) * Q =
        X i * (hermiteFactor i m * Q) - pderiv i (hermiteFactor i m * Q) := by
      change (X i * hermiteFactor i m - pderiv i (hermiteFactor i m)) * Q = _
      rw [pderiv_mul, hdQ, mul_zero, add_zero]
      ring
    rw [hstep, Nat.succ_add]
    exact ih.create i

private lemma pderiv_ne_hermiteFactor' {i j : Fin N} (hij : i ≠ j) :
    ∀ m : ℕ, pderiv j (hermiteFactor i m) = 0
  | 0 => by simp [hermiteFactor]
  | 1 => by simp [hermiteFactor, pderiv_X_of_ne hij]
  | k + 2 => by
    have hstep : hermiteFactor i (k + 2) =
        X i * hermiteFactor i (k + 1) - C ((k + 1 : ℕ) : ℝ) * hermiteFactor i k := by
      change X i * hermiteFactor i (k + 1) - pderiv i (hermiteFactor i (k + 1)) = _
      rw [pderiv_self_hermiteFactor']
    rw [hstep, map_sub, pderiv_mul, pderiv_X_of_ne hij, pderiv_C_mul,
      pderiv_ne_hermiteFactor' hij (k + 1), pderiv_ne_hermiteFactor' hij k]
    simp

private lemma hermiteProduct_wienerChaos (α : Fin N → ℕ) :
    WienerChaos (∑ i, α i) (hermiteProduct α) := by
  suffices ∀ u : Finset (Fin N),
      WienerChaos (∑ i ∈ u, α i) (∏ i ∈ u, hermiteFactor i (α i)) from this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using WienerChaos.one
  | insert i v hiv ih =>
    rw [Finset.sum_insert hiv, Finset.prod_insert hiv]
    refine hermite_factor_wienerChaos i (α i) (∑ j ∈ v, α j) ih ?_
    clear ih
    induction v using Finset.induction_on with
    | empty => simp
    | insert k w hkw ihw =>
      have hki : k ≠ i := fun h ↦ hiv (h ▸ Finset.mem_insert_self k w)
      have hiw : i ∉ w := fun h ↦ hiv (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hkw, pderiv_mul, pderiv_ne_hermiteFactor' hki, ihw hiw]
      simp

/-- Every real polynomial of total degree at most `M` decomposes into homogeneous Wiener chaoses
of orders `0, 1, ..., M`, hence obeys a dimension-free fourth-moment reverse Hölder bound. -/
theorem gaussE_pow_four_le_of_totalDegree_le {M : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.totalDegree ≤ M) :
    gaussE N (P ^ 4) ≤ ((M + 1 : ℝ) ^ 3 * (9 : ℝ) ^ M) * gaussE N (P ^ 2) ^ 2 := by
  classical
  let S : Set (MvPolynomial (Fin N) ℝ) :=
    {Q | ∃ α : Fin N → ℕ, (∑ i, α i) ≤ M ∧ Q = hermiteProduct α}
  obtain ⟨c, hc⟩ := Finsupp.mem_span_iff_linearCombination ℝ S P
    |>.mp (mem_hermiteSpanLe_of_totalDegree_le hP)
  have hchoose (Q : S) : ∃ α : Fin N → ℕ, (∑ i, α i) ≤ M ∧ (Q : MvPolynomial (Fin N) ℝ) =
      hermiteProduct α := Q.2
  choose idx hidx_le hidx_eq using hchoose
  let piece (m : ℕ) : MvPolynomial (Fin N) ℝ :=
    ∑ Q ∈ c.support.filter (fun Q ↦ (∑ i, idx Q i) = m), C (c Q) * (Q : MvPolynomial (Fin N) ℝ)
  have hP_sum : P = ∑ m ∈ Finset.range (M + 1), piece m := by
    have hmaps : ∀ Q ∈ c.support, (∑ i, idx Q i) ∈ Finset.range (M + 1) := fun Q _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx_le Q))
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps
      (fun Q ↦ C (c Q) * (Q : MvPolynomial (Fin N) ℝ))
    rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum]
    symm
    refine hfib.trans (Finset.sum_congr rfl fun Q _ ↦ ?_)
    rw [C_mul']
  have hpiece_chaos (m : ℕ) : WienerChaos m (piece m) := by
    refine WienerChaos.finset_sum _ fun Q hQ ↦ ?_
    have hm : (∑ i, idx Q i) = m := (Finset.mem_filter.mp hQ).2
    rw [hidx_eq Q]
    exact hm ▸ (hermiteProduct_wienerChaos (idx Q)).const_mul (c Q)
  have hE := gaussE_isGaussianExpectation N
  have horth (j m : ℕ) (hjm : j ≠ m) : gaussE N (piece j * piece m) = 0 := by
    refine hE.ortho_eigen (a := -(j : ℝ)) (b := -(m : ℝ))
      (fun h ↦ hjm (Nat.cast_injective (neg_inj.mp h))) ?_ ?_
    · rw [map_neg, map_natCast, neg_mul]; exact (hpiece_chaos j).eig
    · rw [map_neg, map_natCast, neg_mul]; exact (hpiece_chaos m).eig
  have hP2 : gaussE N (P ^ 2) = ∑ m ∈ Finset.range (M + 1), gaussE N (piece m ^ 2) := by
    conv_lhs => rw [hP_sum, sq, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single m]
    · rw [sq]
    · exact fun j _ hjm ↦ horth m j hjm.symm
    · exact fun hm' ↦ absurd hm hm'
  have hpt (x : Fin N → ℝ) :
      eval x (P ^ 4) ≤
        eval x (C ((M + 1 : ℝ) ^ 3) * ∑ m ∈ Finset.range (M + 1), (piece m ^ 2) ^ 2) := by
    simp only [map_pow, map_mul, eval_C, map_sum]
    have hx : eval x P = ∑ m ∈ Finset.range (M + 1), eval x (piece m) := by
      rw [hP_sum, map_sum]
    rw [hx]
    let u := fun m ↦ eval x (piece m)
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (M + 1)) (fun _ ↦ (1 : ℝ)) u
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hcs1
    have hcs1_sq := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (M + 1)) (fun _ ↦ (1 : ℝ))
      (fun m ↦ u m ^ 2)
    simp only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hcs2
    have hmul := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg (M + 1 : ℝ))
    calc (∑ m ∈ Finset.range (M + 1), u m) ^ 4
      _ = ((∑ m ∈ Finset.range (M + 1), u m) ^ 2) ^ 2 := by ring
      _ ≤ ((M + 1 : ℝ) * ∑ m ∈ Finset.range (M + 1), u m ^ 2) ^ 2 := hcs1_sq
      _ = (M + 1 : ℝ) ^ 2 * (∑ m ∈ Finset.range (M + 1), u m ^ 2) ^ 2 := by ring
      _ ≤ (M + 1 : ℝ) ^ 2 * ((M + 1 : ℝ) * ∑ m ∈ Finset.range (M + 1), (u m ^ 2) ^ 2) := hmul
      _ = (M + 1 : ℝ) ^ 3 * ∑ m ∈ Finset.range (M + 1), (u m ^ 2) ^ 2 := by ring
  have hint : gaussE N (P ^ 4) ≤
      (M + 1 : ℝ) ^ 3 * ∑ m ∈ Finset.range (M + 1), gaussE N ((piece m ^ 2) ^ 2) := by
    have hmono : gaussE N (P ^ 4) ≤
        gaussE N (C ((M + 1 : ℝ) ^ 3) * ∑ m ∈ Finset.range (M + 1), (piece m ^ 2) ^ 2) :=
      integral_mono (integrable_eval _) (integrable_eval _) hpt
    rwa [C_mul_apply, map_sum] at hmono
  have hterm (m : ℕ) (hm : m ∈ Finset.range (M + 1)) :
      gaussE N ((piece m ^ 2) ^ 2) ≤ (9 : ℝ) ^ M * gaussE N (piece m ^ 2) ^ 2 := by
    have hleM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hev := (hpiece_chaos m).even_moment_le 1
    simp only [Nat.cast_one, mul_one, show (2 + 1 : ℝ) = 3 by norm_num] at hev
    refine hev.trans ?_
    have hpow : ((3 : ℝ) ^ m) ^ 2 ≤ (9 : ℝ) ^ M := by
      calc ((3 : ℝ) ^ m) ^ 2 = (9 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (9 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hleM
    calc ((3 : ℝ) ^ m * gaussE N (piece m ^ 2)) ^ 2
      _ = ((3 : ℝ) ^ m) ^ 2 * gaussE N (piece m ^ 2) ^ 2 := by ring
      _ ≤ (9 : ℝ) ^ M * gaussE N (piece m ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hsum_sq : (∑ m ∈ Finset.range (M + 1), gaussE N (piece m ^ 2) ^ 2) ≤
      (∑ m ∈ Finset.range (M + 1), gaussE N (piece m ^ 2)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun m _ ↦ sq (piece m) ▸ gaussE_mul_self_nonneg (piece m)
  calc gaussE N (P ^ 4)
    _ ≤ (M + 1 : ℝ) ^ 3 * ∑ m ∈ Finset.range (M + 1), gaussE N ((piece m ^ 2) ^ 2) := hint
    _ ≤ (M + 1 : ℝ) ^ 3 * ∑ m ∈ Finset.range (M + 1), ((9 : ℝ) ^ M * gaussE N (piece m ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = ((M + 1 : ℝ) ^ 3 * (9 : ℝ) ^ M) *
          ∑ m ∈ Finset.range (M + 1), gaussE N (piece m ^ 2) ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ((M + 1 : ℝ) ^ 3 * (9 : ℝ) ^ M) * gaussE N (P ^ 2) ^ 2 := by
        rw [hP2]
        exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)

end degree_hypercontractivity

section complex_lift_hypercontractivity

variable {n d : ℕ}

private lemma totalDegree_finsetSum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma totalDegree_finsetProd_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [map_monomial]
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hs)

private lemma eval_bind₁_eq {σ τ R : Type*} [CommSemiring R] (g : σ → MvPolynomial τ R)
    (x : τ → R) (P : MvPolynomial σ R) :
    eval x (bind₁ g P) = eval (fun i ↦ eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P₁ i h₁ => simp [h₁]

private def rePoly {σ : Type*} (R : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ R.support, monomial s (R.coeff s).re

private def imPoly {σ : Type*} (R : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ R.support, monomial s (R.coeff s).im

private lemma totalDegree_rePoly_le {σ : Type*} (R : MvPolynomial σ ℂ) :
    (rePoly R).totalDegree ≤ R.totalDegree := by
  refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hs)

private lemma totalDegree_imPoly_le {σ : Type*} (R : MvPolynomial σ ℂ) :
    (imPoly R).totalDegree ≤ R.totalDegree := by
  refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hs)

private lemma eval_ofReal_eq_re_im {σ : Type*} (R : MvPolynomial σ ℂ) (w : σ → ℝ) :
    eval (fun j ↦ (w j : ℂ)) R = ⟨eval w (rePoly R), eval w (imPoly R)⟩ := by
  conv_lhs => rw [R.as_sum]
  simp only [rePoly, imPoly, map_sum]
  apply Complex.ext
  · simp only [Complex.re_sum, eval_monomial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod : (s.prod fun j e ↦ (w j : ℂ) ^ e) = ((s.prod fun j e ↦ w j ^ e : ℝ) : ℂ) := by
      simp [Finsupp.prod]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · simp only [Complex.im_sum, eval_monomial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod : (s.prod fun j e ↦ (w j : ℂ) ^ e) = ((s.prod fun j e ↦ w j ^ e : ℝ) : ℂ) := by
      simp [Finsupp.prod]
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private def appendCoord (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin (n + n) → ℝ :=
  Fin.append p.1 p.2

private lemma measurable_appendCoord (n : ℕ) : Measurable (appendCoord n) := by
  rw [measurable_pi_iff]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [appendCoord, Fin.append_left]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [appendCoord, Fin.append_right]
    exact (measurable_pi_apply i).comp measurable_snd

private lemma continuous_appendCoord (n : ℕ) :
    Continuous (appendCoord n : (Fin n → ℝ) × (Fin n → ℝ) → Fin (n + n) → ℝ) := by
  rw [continuous_pi_iff]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [appendCoord, Fin.append_left]
    exact (continuous_apply i).comp continuous_fst
  · simp only [appendCoord, Fin.append_right]
    exact (continuous_apply i).comp continuous_snd

private lemma measurePreserving_appendCoord (n : ℕ) :
    MeasurePreserving (appendCoord n) ((stdGaussian n).prod (stdGaussian n))
      (stdGaussian (n + n)) := by
  refine ⟨measurable_appendCoord n, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpre : appendCoord n ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ fun i : Fin n ↦ s (Fin.castAdd n i)) ×ˢ
      (Set.pi Set.univ fun i : Fin n ↦ s (Fin.natAdd n i)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h (Fin.castAdd n i)
        rwa [appendCoord, Fin.append_left] at hi
      · have hi := h (Fin.natAdd n i)
        rwa [appendCoord, Fin.append_right] at hi
    · rintro ⟨h1, h2⟩
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [appendCoord, Fin.append_left]; exact h1 i
      · rw [appendCoord, Fin.append_right]; exact h2 i
  have hmeas : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.univ_pi fun k ↦ hs k
  rw [Measure.map_apply (measurable_appendCoord n) hmeas, hpre, Measure.prod_prod,
    stdGaussian, Measure.pi_pi, Measure.pi_pi]
  exact (Fin.prod_univ_add (fun k ↦ (gaussianReal 0 1) (s k))).symm

private def liftCoordPoly (n : ℕ) (r : ℝ) (i : Fin n) : MvPolynomial (Fin (n + n)) ℂ :=
  C ((√((r⁻¹ + 1) / 2) : ℝ) : ℂ) * X (Fin.castAdd n i) +
    C (Complex.I * ((√((r⁻¹ - 1) / 2) : ℝ) : ℂ)) * X (Fin.natAdd n i)

private lemma totalDegree_liftCoordPoly_le (n : ℕ) (r : ℝ) (i : Fin n) :
    (liftCoordPoly n r i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]

private lemma totalDegree_bind₁_liftCoordPoly_le (n : ℕ) (r : ℝ) (Q : MvPolynomial (Fin n) ℂ) :
    (bind₁ (liftCoordPoly n r) Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [Q.as_sum, map_sum]
  refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hprod : (s.prod fun i e ↦ liftCoordPoly n r i ^ e).totalDegree ≤ s.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (totalDegree_finsetProd_le s.support _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_liftCoordPoly_le n r i
    nlinarith
  exact hprod.trans (le_totalDegree hs)

/-- Dimension-free fourth-moment reverse Hölder inequality for `Chaos.scaledAmplitude d F r`. -/
theorem scaledAmplitude_fourth_le {F : MvPolynomial (Fin n) ℝ} (hd : 1 < d)
    (hF : WienerChaos d F) (r : ℝ) :
    (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4 ∂(stdGaussian n).prod (stdGaussian n)) ≤
      (2 * ((2 * d - 1 : ℕ) : ℝ) ^ 3 * (9 : ℝ) ^ (2 * d - 2)) *
        (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2
          ∂(stdGaussian n).prod (stdGaussian n)) ^ 2 := by
  let P₀ : MvPolynomial (Fin n) ℝ :=
    C (r ^ (d - 1)) * ((∑ i, pderiv i F ^ 2) - C (d : ℝ))
  have hP₀_deg : P₀.totalDegree ≤ 2 * d - 2 := by
    dsimp [P₀]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le _))
    refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hpd : (pderiv i F).totalDegree ≤ d - 1 := by
      rw [hk] at hF ⊢
      simpa using (hF.pderiv i).deg
    refine (totalDegree_pow _ _).trans ?_
    omega
  let R : MvPolynomial (Fin (n + n)) ℂ :=
    bind₁ (liftCoordPoly n r) (MvPolynomial.map Complex.ofRealHom P₀)
  have hR_deg : R.totalDegree ≤ 2 * d - 2 :=
    (totalDegree_bind₁_liftCoordPoly_le n r _).trans ((totalDegree_map_le _ _).trans hP₀_deg)
  let U := rePoly R
  let V := imPoly R
  have hU_deg : U.totalDegree ≤ 2 * d - 2 := (totalDegree_rePoly_le R).trans hR_deg
  have hV_deg : V.totalDegree ≤ 2 * d - 2 := (totalDegree_imPoly_le R).trans hR_deg
  have hev (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      Chaos.scaledAmplitude d F r p.1 p.2 =
        ⟨eval (appendCoord n p) U, eval (appendCoord n p) V⟩ := by
    rw [← eval_ofReal_eq_re_im R (appendCoord n p)]
    dsimp [R, P₀, Chaos.scaledAmplitude]
    rw [eval_bind₁_eq]
    have hl (i : Fin n) : eval (fun j ↦ (appendCoord n p j : ℂ)) (liftCoordPoly n r i) =
        Chaos.liftPoint r p.1 p.2 i := by
      unfold liftCoordPoly appendCoord Chaos.liftPoint
      simp only [map_add, map_mul, eval_C, eval_X, Fin.append_left, Fin.append_right]
    have hfun : (fun i ↦ eval (fun j ↦ (appendCoord n p j : ℂ)) (liftCoordPoly n r i)) =
        Chaos.liftPoint r p.1 p.2 := funext hl
    rw [hfun]
    simp [map_mul, map_sub, map_natCast]
  have hmp := measurePreserving_appendCoord n
  have h2_eq : (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2
      ∂(stdGaussian n).prod (stdGaussian n)) =
        gaussE (n + n) (U ^ 2) + gaussE (n + n) (V ^ 2) := by
    have hpt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2 =
          eval (appendCoord n p) (U ^ 2 + V ^ 2) := by
      rw [hev p, Complex.sq_norm, Complex.normSq_mk]
      simp [sq]
    simp_rw [hpt]
    exact (hmp.hasLaw.integral_comp (f := fun w ↦ eval w (U ^ 2 + V ^ 2))
      (MvPolynomial.continuous_eval _).aestronglyMeasurable).trans
      (by rw [← gaussE_apply, map_add])
  have h4_le_UV : (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4
      ∂(stdGaussian n).prod (stdGaussian n)) ≤
        2 * (gaussE (n + n) (U ^ 4) + gaussE (n + n) (V ^ 4)) := by
    have hpt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4 ≤
          eval (appendCoord n p) (C 2 * (U ^ 4 + V ^ 4)) := by
      have hsq : ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4 =
          (‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2) ^ 2 := by ring
      rw [hsq, hev p, Complex.sq_norm, Complex.normSq_mk]
      simp only [map_mul, eval_C, map_add, map_pow]
      have ha := sq_nonneg (eval (appendCoord n p) U ^ 2 - eval (appendCoord n p) V ^ 2)
      nlinarith [sq_nonneg (eval (appendCoord n p) U), sq_nonneg (eval (appendCoord n p) V)]
    have hint1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4) ((stdGaussian n).prod (stdGaussian n)) := by
      have hm : Integrable (fun w ↦ eval w (C 2 * (U ^ 4 + V ^ 4))) (stdGaussian (n + n)) :=
        integrable_eval _
      refine (hmp.integrable_comp_of_integrable hm).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · have hc : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4) := by
          simp_rw [hev]
          have hcU := (MvPolynomial.continuous_eval U).comp (continuous_appendCoord n)
          have hcV := (MvPolynomial.continuous_eval V).comp (continuous_appendCoord n)
          have hcmk : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
              (⟨eval (appendCoord n p) U, eval (appendCoord n p) V⟩ : ℂ)) := by
            have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
                (⟨eval (appendCoord n p) U, eval (appendCoord n p) V⟩ : ℂ)) =
                fun p ↦ (eval (appendCoord n p) U : ℂ) + (eval (appendCoord n p) V : ℂ) * I := by
              funext p; apply Complex.ext <;> simp
            rw [heq]
            exact (Complex.continuous_ofReal.comp hcU).add
              ((Complex.continuous_ofReal.comp hcV).mul continuous_const)
          exact (hcmk.norm).pow 4
        exact hc.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact hpt p
    have hint2 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        eval (appendCoord n p) (C 2 * (U ^ 4 + V ^ 4))) ((stdGaussian n).prod (stdGaussian n)) :=
      hmp.integrable_comp_of_integrable (integrable_eval _)
    calc (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4 ∂(stdGaussian n).prod (stdGaussian n))
      _ ≤ ∫ p, eval (appendCoord n p) (C 2 * (U ^ 4 + V ^ 4))
            ∂(stdGaussian n).prod (stdGaussian n) := integral_mono hint1 hint2 hpt
      _ = gaussE (n + n) (C 2 * (U ^ 4 + V ^ 4)) :=
          hmp.hasLaw.integral_comp (f := fun w ↦ eval w (C 2 * (U ^ 4 + V ^ 4)))
            (MvPolynomial.continuous_eval _).aestronglyMeasurable
      _ = 2 * (gaussE (n + n) (U ^ 4) + gaussE (n + n) (V ^ 4)) := by
          rw [C_mul_apply, map_add]
  have hU4 := gaussE_pow_four_le_of_totalDegree_le hU_deg
  have hV4 := gaussE_pow_four_le_of_totalDegree_le hV_deg
  have hm_eq : ((2 * d - 2 : ℕ) : ℝ) + 1 = ((2 * d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * d - 2 + 1 = 2 * d - 1)
  rw [hm_eq] at hU4 hV4
  have hU2_nn : 0 ≤ gaussE (n + n) (U ^ 2) := sq U ▸ gaussE_mul_self_nonneg U
  have hV2_nn : 0 ≤ gaussE (n + n) (V ^ 2) := sq V ▸ gaussE_mul_self_nonneg V
  have hsq_sum : gaussE (n + n) (U ^ 2) ^ 2 + gaussE (n + n) (V ^ 2) ^ 2 ≤
      (gaussE (n + n) (U ^ 2) + gaussE (n + n) (V ^ 2)) ^ 2 := by nlinarith
  rw [h2_eq]
  set K : ℝ := ((2 * d - 1 : ℕ) : ℝ) ^ 3 * (9 : ℝ) ^ (2 * d - 2)
  have hK : 0 ≤ K := by positivity
  calc (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 4 ∂(stdGaussian n).prod (stdGaussian n))
    _ ≤ 2 * (gaussE (n + n) (U ^ 4) + gaussE (n + n) (V ^ 4)) := h4_le_UV
    _ ≤ 2 * (K * gaussE (n + n) (U ^ 2) ^ 2 + K * gaussE (n + n) (V ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hU4 hV4) zero_le_two
    _ = (2 * K) * (gaussE (n + n) (U ^ 2) ^ 2 + gaussE (n + n) (V ^ 2) ^ 2) := by ring
    _ ≤ (2 * K) * (gaussE (n + n) (U ^ 2) + gaussE (n + n) (V ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_sum (by positivity)
    _ = (2 * ((2 * d - 1 : ℕ) : ℝ) ^ 3 * (9 : ℝ) ^ (2 * d - 2)) *
          (gaussE (n + n) (U ^ 2) + gaussE (n + n) (V ^ 2)) ^ 2 := by dsimp [K]; ring

end complex_lift_hypercontractivity

section sphere_lower_bound

variable {n d : ℕ}

private lemma gaussE_hermite2_sq {N : ℕ} (i : Fin N) :
    gaussE N ((X i ^ 2 - 1) ^ 2) = 2 := by
  have hE := gaussE_isGaussianExpectation N
  have h1 : gaussE N (X i ^ 2) = 1 := by
    rw [sq, hE.ibp i (X i), pderiv_X_self, hE.one]
  have h2 : gaussE N (X i ^ 4) = 3 := by
    have he : (X i : MvPolynomial (Fin N) ℝ) ^ 4 = X i * X i ^ 3 := by ring
    rw [he, hE.ibp i (X i ^ 3)]
    have hp : pderiv i ((X i : MvPolynomial (Fin N) ℝ) ^ 3) = C 3 * X i ^ 2 := by
      have h3 : (X i : MvPolynomial (Fin N) ℝ) ^ 3 = X i * (X i * X i) := by ring
      rw [h3, pderiv_mul, pderiv_mul, pderiv_X_self, map_ofNat]
      ring
    rw [hp, C_mul_apply, h1]
    ring
  have hexp : ((X i : MvPolynomial (Fin N) ℝ) ^ 2 - 1) ^ 2 = X i ^ 4 - C 2 * X i ^ 2 + 1 := by
    rw [map_ofNat]; ring
  rw [hexp, map_add, map_sub, C_mul_apply, h2, h1, hE.one]
  ring

private lemma hermite2_isRealChaos {N : ℕ} (i : Fin N) :
    Chaos.IsRealChaos 2 ((X i : MvPolynomial (Fin N) ℝ) ^ 2 - 1) := by
  have h1 : WienerChaos 1 (X i : MvPolynomial (Fin N) ℝ) := by
    simpa using WienerChaos.one.create i
  have h2 : WienerChaos 2 ((X i : MvPolynomial (Fin N) ℝ) ^ 2 - 1) := by
    simpa [sq, pderiv_X_self] using h1.create i
  exact ⟨h2.deg, h2.eig⟩

private lemma gaussE_gam_sub_mul_hermite2 {F : MvPolynomial (Fin n) ℝ} (hF : WienerChaos d F)
    (i : Fin n) :
    gaussE n ((gam F F - C (d : ℝ)) * (X i ^ 2 - 1)) =
      ((d : ℝ) - 1) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) := by
  have hE := gaussE_isGaussianExpectation n
  have hQ_chaos := hermite2_isRealChaos i
  have hQ_mean : gaussE n (X i ^ 2 - 1) = 0 := by
    rw [map_sub, sq, hE.ibp i (X i), pderiv_X_self, hE.one, sub_self]
  have h2gam : C 2 * gam F F = ouL (F ^ 2) + C (2 * (d : ℝ)) * F ^ 2 := by
    rw [sq, ouL_mul, hF.eig]
    simp only [map_mul, map_ofNat, map_natCast]
    ring
  have hibp : gaussE n (ouL (F ^ 2) * (X i ^ 2 - 1)) =
      gaussE n (F ^ 2 * ouL (X i ^ 2 - 1)) := by
    rw [mul_comm (ouL (F ^ 2)), hE.ibp_ouL, hE.ibp_ouL, show gam (X i ^ 2 - 1) (F ^ 2) =
      gam (F ^ 2) (X i ^ 2 - 1) from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  have hQ_eig : ouL ((X i : MvPolynomial (Fin n) ℝ) ^ 2 - 1) = -C 2 * (X i ^ 2 - 1) := by
    simpa [Chaos.ornsteinUhlenbeck, ouL_apply, map_ofNat] using hQ_chaos.2
  have hcalc : 2 * gaussE n (gam F F * (X i ^ 2 - 1)) =
      (2 * (d : ℝ) - 2) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) := by
    calc 2 * gaussE n (gam F F * (X i ^ 2 - 1))
      _ = gaussE n ((C 2 * gam F F) * (X i ^ 2 - 1)) := by
          rw [mul_assoc, C_mul_apply]
      _ = gaussE n (ouL (F ^ 2) * (X i ^ 2 - 1)) +
            2 * (d : ℝ) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) := by
          rw [h2gam, add_mul, map_add, mul_assoc, C_mul_apply]
      _ = gaussE n (F ^ 2 * (-C 2 * (X i ^ 2 - 1))) +
            2 * (d : ℝ) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) := by
          rw [hibp, hQ_eig]
      _ = (2 * (d : ℝ) - 2) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) := by
          rw [show F ^ 2 * (-C 2 * (X i ^ 2 - 1)) = C (-2) * (F ^ 2 * (X i ^ 2 - 1)) by
            simp [map_neg, map_ofNat]; ring, C_mul_apply]
          ring
  have hsub : gaussE n ((gam F F - C (d : ℝ)) * (X i ^ 2 - 1)) =
      gaussE n (gam F F * (X i ^ 2 - 1)) - (d : ℝ) * gaussE n (X i ^ 2 - 1) := by
    rw [sub_mul, map_sub, C_mul_apply]
  rw [hsub, hQ_mean, mul_zero, sub_zero]
  linarith

/-- Lower bound on `E‖A_r‖²` from elliptic covariance scaling against `Xᵢ² - 1`. -/
theorem scaledAmplitude_second_ge {F : MvPolynomial (Fin n) ℝ} (hF : WienerChaos d F)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (i : Fin n) :
    ((d : ℝ) - 1) ^ 2 / 2 * r ^ (2 * d - 4) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) ^ 2 ≤
      ∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2 ∂(stdGaussian n).prod (stdGaussian n) := by
  by_cases hd1 : d ≤ 1
  · interval_cases d
    · simp at hF ⊢
      have hc := eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero hF.deg)
      -- Even simpler: for d = 0, try checking sign or handle d ≥ 2 directly!
      exact le_trans (by
        have : gaussE n (F ^ 2 * (X i ^ 2 - 1)) = 0 := by
          rw [hc, ← map_pow, C_mul_apply]
          have hE := gaussE_isGaussianExpectation n
          rw [map_sub, sq (X i), hE.ibp i (X i), pderiv_X_self, hE.one, sub_self, mul_zero]
        rw [this]; norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    · simp only [Nat.cast_one, sub_self, zero_pow two_ne_zero, zero_div, zero_mul]
      exact integral_nonneg fun _ ↦ sq_nonneg _
  have hd2 : 2 ≤ d := by omega
  have hq : 1 ≤ r⁻¹ := one_le_inv₀ hr0 |>.mpr hr1
  let P : MvPolynomial (Fin n) ℝ := gam F F - C (d : ℝ)
  let Q : MvPolynomial (Fin n) ℝ := X i ^ 2 - 1
  have hQ : Chaos.IsRealChaos 2 Q := hermite2_isRealChaos i
  have hinner := Chaos.elliptic_inner_eq (m := 2) hq P hQ
  have hQnorm := Chaos.elliptic_norm_sq_eq (m := 2) hq hQ
  have hQ2 : (∫ x, eval x Q ^ 2 ∂Chaos.gaussianMeasure n) = 2 := by
    rw [show Chaos.gaussianMeasure n = stdGaussian n from rfl]
    simpa only [Q, gaussE_apply, map_pow] using gaussE_hermite2_sq i
  rw [hQ2] at hQnorm
  have hPQ : (∫ x, eval x P * eval x Q ∂Chaos.gaussianMeasure n) =
      ((d : ℝ) - 1) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) := by
    rw [← gaussE_gam_sub_mul_hermite2 hF i, gaussE_apply,
      show Chaos.gaussianMeasure n = stdGaussian n from rfl]
    simp [P, Q]
  rw [hPQ] at hinner
  set A_val := ∫ p, ‖Entropy.liftVal P r⁻¹ p‖ ^ 2 ∂Entropy.law n
  set B_val := r⁻¹ ^ 2 * 2
  set I_val := r⁻¹ ^ 2 * (((d : ℝ) - 1) * gaussE n (F ^ 2 * (X i ^ 2 - 1)))
  have hB_pos : 0 < B_val := by dsimp [B_val]; positivity
  have hregP := (Entropy.regular_liftVal (s := {r⁻¹}) isCompact_singleton P)
  have hregQ := (Entropy.regular_liftVal (s := {r⁻¹}) isCompact_singleton Q)
  have ht_mem : r⁻¹ ∈ ({r⁻¹} : Set ℝ) := Set.mem_singleton _
  have hint_P2 : Integrable (fun p ↦ ‖Entropy.liftVal P r⁻¹ p‖ ^ 2) (Entropy.law n) := by
    have h := (hregP.mul hregP.conj).integrable ht_mem
    refine h.norm.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp
    rw [norm_mul, Complex.norm_conj, ← sq]
  have hint_Q2 : Integrable (fun p ↦ ‖Entropy.liftVal Q r⁻¹ p‖ ^ 2) (Entropy.law n) := by
    have h := (hregQ.mul hregQ.conj).integrable ht_mem
    refine h.norm.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp
    rw [norm_mul, Complex.norm_conj, ← sq]
  have hint_PQ : Integrable (fun p ↦ (Entropy.liftVal P r⁻¹ p * conj (Entropy.liftVal Q r⁻¹ p)).re)
      (Entropy.law n) :=
    Complex.reCLM.integrable_comp ((hregP.mul hregQ.conj).integrable ht_mem)
  have hre_int : (∫ p, (Entropy.liftVal P r⁻¹ p * conj (Entropy.liftVal Q r⁻¹ p)).re
      ∂Entropy.law n) = I_val := by
    have hc : (∫ p, Entropy.liftVal P r⁻¹ p * conj (Entropy.liftVal Q r⁻¹ p)
        ∂Entropy.law n).re = I_val := by
      rw [hinner, Complex.ofReal_re]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      ((hregP.mul hregQ.conj).integrable ht_mem)] at hc
    exact hc
  have hcs_int : 0 ≤ ∫ p, B_val ^ 2 * ‖Entropy.liftVal P r⁻¹ p‖ ^ 2 -
      2 * B_val * I_val * (Entropy.liftVal P r⁻¹ p * conj (Entropy.liftVal Q r⁻¹ p)).re +
      I_val ^ 2 * ‖Entropy.liftVal Q r⁻¹ p‖ ^ 2 ∂Entropy.law n := by
    apply integral_nonneg
    intro p
    dsimp only [Pi.zero_apply]
    let u := Entropy.liftVal P r⁻¹ p
    let v := Entropy.liftVal Q r⁻¹ p
    have h0 : 0 ≤ ‖(B_val : ℂ) * u - (I_val : ℂ) * v‖ ^ 2 := sq_nonneg _
    rw [Complex.sq_norm, Complex.normSq_sub] at h0
    simp only [← Complex.sq_norm, map_mul, Complex.conj_ofReal] at h0
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at h0
    have hre : ((B_val : ℂ) * u * ((I_val : ℂ) * conj v)).re =
        B_val * I_val * (u * conj v).re := by
      have hmul : (B_val : ℂ) * u * ((I_val : ℂ) * conj v) =
          ((B_val * I_val : ℝ) : ℂ) * (u * conj v) := by push_cast; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre] at h0
    dsimp [u, v] at h0
    linarith only [h0]
  have h12_int : Integrable (fun p ↦ B_val ^ 2 * ‖Entropy.liftVal P r⁻¹ p‖ ^ 2 -
      2 * B_val * I_val * (Entropy.liftVal P r⁻¹ p * conj (Entropy.liftVal Q r⁻¹ p)).re)
      (Entropy.law n) := (hint_P2.const_mul _).sub (hint_PQ.const_mul _)
  rw [integral_add h12_int (hint_Q2.const_mul _),
    integral_sub (hint_P2.const_mul _) (hint_PQ.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hre_int, hQnorm] at hcs_int
  change 0 ≤ B_val ^ 2 * A_val - 2 * B_val * I_val * I_val + I_val ^ 2 * B_val at hcs_int
  have hA_ge : I_val ^ 2 / B_val ≤ A_val := by
    rw [div_le_iff₀ hB_pos]
    have hfac : B_val * (A_val * B_val - I_val ^ 2) ≥ 0 := by linarith
    have hsub := nonneg_of_mul_nonneg_right hfac hB_pos
    linarith
  have hamp_eq : (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2
      ∂(stdGaussian n).prod (stdGaussian n)) = r ^ (2 * (d - 1)) * A_val := by
    have hpt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2 =
          r ^ (2 * (d - 1)) * ‖Entropy.liftVal P r⁻¹ p‖ ^ 2 := by
      dsimp [Chaos.scaledAmplitude, Entropy.liftVal, P]
      have hzp : Chaos.liftPoint r p.1 p.2 = Entropy.unitZ r⁻¹ p := by
        funext j
        simp [Chaos.liftPoint, Entropy.unitZ, Entropy.ellipse, Entropy.major, Entropy.minor]
      rw [hzp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le _),
        mul_pow, ← pow_mul, mul_comm (d - 1) 2]
      congr 2
      simp [gam, sq, map_sub, map_natCast]
    change (∫ p, ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2 ∂Entropy.law n) = _
    simp_rw [hpt]
    rw [integral_const_mul]
  rw [hamp_eq]
  have hmul_le := mul_le_mul_of_nonneg_left hA_ge (pow_nonneg hr0.le (2 * (d - 1)))
  refine le_trans (le_of_eq ?_) hmul_le
  dsimp [I_val, B_val]
  have hr_ne : r ≠ 0 := hr0.ne'
  have hpow : r ^ (2 * (d - 1)) * ((r⁻¹ ^ 2) ^ 2 / r⁻¹ ^ 2) = r ^ (2 * d - 4) := by
    have h1 : (r⁻¹ ^ 2) ^ 2 / r⁻¹ ^ 2 = r⁻¹ ^ 2 := by field_simp
    rw [h1]
    have h2 : 2 * (d - 1) = (2 * d - 4) + 2 := by omega
    rw [h2, pow_add]
    field_simp
  calc ((d : ℝ) - 1) ^ 2 / 2 * r ^ (2 * d - 4) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) ^ 2
    _ = (r ^ (2 * (d - 1)) * ((r⁻¹ ^ 2) ^ 2 / r⁻¹ ^ 2)) *
          ((((d : ℝ) - 1) * gaussE n (F ^ 2 * (X i ^ 2 - 1))) ^ 2 / 2) := by
        rw [hpow]; ring
    _ = r ^ (2 * (d - 1)) *
          ((r⁻¹ ^ 2 * (((d : ℝ) - 1) * gaussE n (F ^ 2 * (X i ^ 2 - 1)))) ^ 2 /
            (r⁻¹ ^ 2 * 2)) := by
        field_simp

/-- Elementary Paley–Zygmund + Markov lower bound on a probability space: if `0 ≤ Z` satisfies
`E[Z²] ≤ C_Z (E Z)²` (`C_Z ≥ 1`) and `0 ≤ Q` satisfies `E Q ≤ C_Q` (`C_Q ≥ 0`), then
`E[Z exp(-Q)] ≥ exp(-(8 C_Z (C_Q + 1))) / (16 C_Z) · E Z`. -/
private lemma paley_zygmund_exp_lower {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {Z Q : α → ℝ} {C_Z C_Q : ℝ}
    (hZ_meas : Measurable Z) (hQ_meas : Measurable Q)
    (hZ_nn : ∀ x, 0 ≤ Z x) (hQ_nn : ∀ x, 0 ≤ Q x)
    (hZ_int : Integrable Z ν) (hZ2_int : Integrable (fun x ↦ Z x ^ 2) ν)
    (hQ_int : Integrable Q ν)
    (hCZ : 1 ≤ C_Z) (hCQ : 0 ≤ C_Q)
    (hZ2_le : (∫ x, Z x ^ 2 ∂ν) ≤ C_Z * (∫ x, Z x ∂ν) ^ 2)
    (hQ_le : (∫ x, Q x ∂ν) ≤ C_Q) :
    Real.exp (-(8 * C_Z * (C_Q + 1))) / (16 * C_Z) * (∫ x, Z x ∂ν) ≤
      ∫ x, Z x * Real.exp (-Q x) ∂ν := by
  set m := ∫ x, Z x ∂ν
  have hm_nn : 0 ≤ m := integral_nonneg hZ_nn
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · rw [← hm0, mul_zero]
    exact integral_nonneg fun x ↦ mul_nonneg (hZ_nn x) (Real.exp_nonneg _)
  let M : ℝ := 8 * C_Z * (C_Q + 1)
  have hM_pos : 0 < M := by positivity
  let A : Set α := {x | m / 2 ≤ Z x}
  let B : Set α := {x | Q x ≤ M}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hZ_meas
  have hB_meas : MeasurableSet B := measurableSet_le hQ_meas measurable_const
  let indA : α → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  let indBc : α → ℝ := Bᶜ.indicator fun _ ↦ (1 : ℝ)
  let indAB : α → ℝ := (A ∩ B).indicator fun _ ↦ (1 : ℝ)
  have hindA_int : Integrable indA ν := (integrable_const (1 : ℝ)).indicator hA_meas
  have hindBc_int : Integrable indBc ν := (integrable_const (1 : ℝ)).indicator hB_meas.compl
  have hindAB_int : Integrable indAB ν :=
    (integrable_const (1 : ℝ)).indicator (hA_meas.inter hB_meas)
  let lam : ℝ := 2 * C_Z * m
  have hlam_pos : 0 < lam := by positivity
  have hpz_pt (x : α) : Z x ≤ m / 2 + (2 * lam)⁻¹ * Z x ^ 2 + (lam / 2) * indA x := by
    by_cases hx : x ∈ A
    · have hind : indA x = 1 := Set.indicator_of_mem hx _
      rw [hind, mul_one]
      have hsq : 0 ≤ (2 * lam)⁻¹ * (Z x - lam) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
      have hexp : (2 * lam)⁻¹ * (Z x - lam) ^ 2 =
          (2 * lam)⁻¹ * Z x ^ 2 + lam / 2 - Z x := by
        have hne : lam ≠ 0 := hlam_pos.ne'
        field_simp; ring
      linarith
    · have hlt : Z x < m / 2 := not_le.mp hx
      have hind : indA x = 0 := Set.indicator_of_notMem hx _
      rw [hind, mul_zero, add_zero]
      have hnn : 0 ≤ (2 * lam)⁻¹ * Z x ^ 2 := by positivity
      linarith
  have hpz12_int : Integrable (fun x ↦ m / 2 + (2 * lam)⁻¹ * Z x ^ 2) ν :=
    (integrable_const (m / 2)).add (hZ2_int.const_mul _)
  have hpz123_int : Integrable (fun x ↦ m / 2 + (2 * lam)⁻¹ * Z x ^ 2 + (lam / 2) * indA x) ν :=
    hpz12_int.add (hindA_int.const_mul _)
  have hpz_int : m ≤ m / 2 + (2 * lam)⁻¹ * (∫ x, Z x ^ 2 ∂ν) + (lam / 2) * (∫ x, indA x ∂ν) := by
    have h := integral_mono hZ_int hpz123_int hpz_pt
    rwa [integral_add hpz12_int (hindA_int.const_mul _),
      integral_add (integrable_const (m / 2)) (hZ2_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at h
  have hA_ge : 1 / (4 * C_Z) ≤ ∫ x, indA x ∂ν := by
    have h1 := mul_le_mul_of_nonneg_left hZ2_le (inv_nonneg.mpr (by positivity : 0 ≤ 2 * lam))
    have h2 : (2 * lam)⁻¹ * (C_Z * m ^ 2) = m / 4 := by
      dsimp [lam]
      have hCZ0 : C_Z ≠ 0 := by positivity
      have hm0' : m ≠ 0 := hm_pos.ne'
      field_simp; ring
    rw [h2] at h1
    have h3 : m / 4 ≤ C_Z * m * (∫ x, indA x ∂ν) := by
      have hlam2 : lam / 2 = C_Z * m := by dsimp [lam]; ring
      rw [hlam2] at hpz_int
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h4 : m * (1 - 4 * C_Z * (∫ x, indA x ∂ν)) ≤ 0 := by linarith
    have h5 := nonpos_of_mul_nonpos_right h4 hm_pos
    linarith
  have hmarkov_pt (x : α) : M * indBc x ≤ Q x := by
    by_cases hx : x ∈ B
    · have : x ∉ Bᶜ := fun hc ↦ hc hx
      simp [indBc, Set.indicator_of_notMem this, hQ_nn x]
    · simp only [indBc, Set.indicator_of_mem (show x ∈ Bᶜ from hx), mul_one]
      exact (not_le.mp hx).le
  have hBc_le : (∫ x, indBc x ∂ν) ≤ 1 / (8 * C_Z) := by
    have h := integral_mono (hindBc_int.const_mul M) hQ_int hmarkov_pt
    rw [integral_const_mul] at h
    have hle : M * (∫ x, indBc x ∂ν) ≤ C_Q := h.trans hQ_le
    rw [le_div_iff₀ (by positivity)]
    have hM_def : C_Q * (8 * C_Z) ≤ M := by dsimp [M]; nlinarith
    have h1 : (8 * C_Z) * (M * (∫ x, indBc x ∂ν)) ≤ (8 * C_Z) * C_Q :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : M * ((∫ x, indBc x ∂ν) * (8 * C_Z) - 1) ≤ 0 := by nlinarith
    have h3 := nonpos_of_mul_nonpos_right h2 hM_pos
    linarith
  have hunion_pt (x : α) : indA x ≤ indAB x + indBc x := by
    by_cases hxA : x ∈ A
    · by_cases hxB : x ∈ B
      · simp [indA, indAB, indBc, hxA, hxB]
      · simp [indA, indAB, indBc, hxA, hxB]
    · have h1 : 0 ≤ indAB x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have h2 : 0 ≤ indBc x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      simp only [indA, Set.indicator_of_notMem hxA]
      linarith
  have hAB_ge : 1 / (8 * C_Z) ≤ ∫ x, indAB x ∂ν := by
    have hsum_ind : Integrable (fun x ↦ indAB x + indBc x) ν := hindAB_int.add hindBc_int
    have h := integral_mono hindA_int hsum_ind hunion_pt
    rw [integral_add hindAB_int hindBc_int] at h
    have hdiv_eq : 1 / (4 * C_Z) = 2 * (1 / (8 * C_Z)) := by ring
    linarith
  have hZexp_int : Integrable (fun x ↦ Z x * Real.exp (-Q x)) ν := by
    have hm : Measurable (fun x ↦ Z x * Real.exp (-Q x)) :=
      hZ_meas.mul (Real.continuous_exp.measurable.comp hQ_meas.neg)
    refine hZ_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hexp_le : Real.exp (-Q x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hQ_nn x])
    rw [Real.norm_of_nonneg (mul_nonneg (hZ_nn x) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (hZ_nn x) hexp_le
  have hlow_pt (x : α) : (m / 2 * Real.exp (-M)) * indAB x ≤ Z x * Real.exp (-Q x) := by
    by_cases hx : x ∈ A ∩ B
    · simp only [indAB, Set.indicator_of_mem hx, mul_one]
      exact mul_le_mul hx.1 (Real.exp_le_exp.mpr (neg_le_neg hx.2))
        (Real.exp_nonneg _) (hZ_nn x)
    · simp only [indAB, Set.indicator_of_notMem hx, mul_zero]
      exact mul_nonneg (hZ_nn x) (Real.exp_nonneg _)
  have hlow_int := integral_mono (hindAB_int.const_mul _) hZexp_int hlow_pt
  rw [integral_const_mul] at hlow_int
  have hcomb := mul_le_mul_of_nonneg_left hAB_ge
    (mul_nonneg (div_nonneg hm_nn zero_le_two) (Real.exp_nonneg (-M)))
  refine le_trans (le_of_eq ?_) (hcomb.trans hlow_int)
  dsimp [M]
  have hCZ0 : C_Z ≠ 0 := by positivity
  field_simp
  ring

/-- Explicit dimension-free positive coefficient in the lower bound on `Chaos.sphereSide d F b`. -/
def sphereFloorConst (d : ℕ) : ℝ :=
  let C_Z : ℝ := 2 * ((2 * d - 1 : ℕ) : ℝ) ^ 3 * (9 : ℝ) ^ (2 * d - 2)
  (2 * π / (d : ℝ)) * (1 / 8) *
    (1 / (π * √(2 * π))) *
    (Real.exp (-(8 * C_Z * (32 / 7 + 1))) / (16 * C_Z)) *
    (((d : ℝ) - 1) ^ 2 / 2 * (1 / 2 : ℝ) ^ (2 * d - 4))

theorem sphereFloorConst_pos {d : ℕ} (hd : 1 < d) : 0 < sphereFloorConst d := by
  unfold sphereFloorConst
  dsimp only
  have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hd)
  have h2d : 0 < ((2 * d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  positivity

private lemma sphereDensity_integrable_and_upper {d : ℕ} {r : ℝ} (hd : 0 < d) (hr0 : 0 < r)
    (hr1 : r < 1) (ζ : ℂ) (b : ℝ) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Chaos.sphereDensity d r ζ (b • (θ : EuclideanSpace ℝ (Fin 3)))) Chaos.sphereMeasure ∧
      (∫ θ, Chaos.sphereDensity d r ζ (b • (θ : EuclideanSpace ℝ (Fin 3)))
          ∂Chaos.sphereMeasure) ≤ (π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹ := by
  have h1_sub_pos : 0 < 1 - r ^ d := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 hd.ne')
  have h1_add_pos : 0 < 1 + r ^ d := by positivity
  have h1_sub_2d_pos : 0 < √(1 - r ^ (2 * d)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
  have hpi := Real.pi_pos
  have hub_pt (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      Chaos.sphereDensity d r ζ (b • (θ : EuclideanSpace ℝ (Fin 3))) ≤
        (π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹ := by
    unfold Chaos.sphereDensity
    rw [div_eq_mul_inv]
    apply mul_le_of_le_one_left (by positivity)
    apply Real.exp_le_one_iff.mpr
    have hnn : 0 ≤ ((b • (θ : EuclideanSpace ℝ (Fin 3))) 0 - ζ.re) ^ 2 / (1 - r ^ d) +
        ((b • (θ : EuclideanSpace ℝ (Fin 3))) 1 - ζ.im) ^ 2 / (1 + r ^ d) +
        (b • (θ : EuclideanSpace ℝ (Fin 3))) 2 ^ 2 / 2 := by positivity
    linarith
  have hcont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Chaos.sphereDensity d r ζ (b • (θ : EuclideanSpace ℝ (Fin 3)))) := by
    unfold Chaos.sphereDensity
    have hb_smul : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        b • (θ : EuclideanSpace ℝ (Fin 3))) :=
      (continuous_const :
          Continuous fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ b).smul
        continuous_subtype_val
    have hw0 : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (b • (θ : EuclideanSpace ℝ (Fin 3))) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp hb_smul
    have hw1 : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (b • (θ : EuclideanSpace ℝ (Fin 3))) 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp hb_smul
    have hw2 : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (b • (θ : EuclideanSpace ℝ (Fin 3))) 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp hb_smul
    fun_prop
  have hint : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Chaos.sphereDensity d r ζ (b • (θ : EuclideanSpace ℝ (Fin 3)))) Chaos.sphereMeasure :=
    Integrable.of_bound hcont.aestronglyMeasurable ((π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹)
      (Eventually.of_forall fun θ ↦ by
        unfold Chaos.sphereDensity
        rw [Real.norm_of_nonneg (by positivity)]
        exact hub_pt θ)
  refine ⟨hint, ?_⟩
  have hm := integral_mono hint (integrable_const _) hub_pt
  rwa [integral_const, probReal_univ, one_smul] at hm

private lemma sphereDensity_lower_mid {d : ℕ} {r : ℝ} (hd : 1 < d) (hr0 : 0 < r)
    (hr_hi : r ≤ 3 / 4) (ζ : ℂ) (b : ℝ) :
    (Real.exp (-(32 * b ^ 2 / 7)) / (π * √(2 * π))) *
        Real.exp (-(2 * (ζ.re ^ 2 / (1 - r ^ d) + ζ.im ^ 2 / (1 + r ^ d)))) ≤
      ∫ θ, Chaos.sphereDensity d r ζ (b • (θ : EuclideanSpace ℝ (Fin 3)))
        ∂Chaos.sphereMeasure := by
  have hr1 : r < 1 := by linarith
  have hrd_le : r ^ d ≤ (9 / 16 : ℝ) := by
    have hpow1 : r ^ d ≤ (3 / 4 : ℝ) ^ d := pow_le_pow_left₀ hr0.le hr_hi d
    have hpow2 : (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    linarith [show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]
  have h1_sub_rd : (7 / 16 : ℝ) ≤ 1 - r ^ d := by linarith
  have h1_sub_pos : 0 < 1 - r ^ d := by linarith
  have h1_add_pos : 0 < 1 + r ^ d := by positivity
  have h1_sub_2d_le : √(1 - r ^ (2 * d)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have : 0 ≤ r ^ (2 * d) := pow_nonneg hr0.le _
    linarith
  have h1_sub_2d_pos : 0 < √(1 - r ^ (2 * d)) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
  set Qζ : ℝ := 2 * (ζ.re ^ 2 / (1 - r ^ d) + ζ.im ^ 2 / (1 + r ^ d))
  have hθ_le : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Real.exp (-(32 * b ^ 2 / 7)) / (π * √(2 * π))) * Real.exp (-Qζ) ≤
        Chaos.sphereDensity d r ζ (b • (θ : EuclideanSpace ℝ (Fin 3))) := by
    intro θ
    let w : EuclideanSpace ℝ (Fin 3) := b • (θ : EuclideanSpace ℝ (Fin 3))
    have hw_norm : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = b ^ 2 := by
      have hnorm : ‖w‖ ^ 2 = b ^ 2 := by
        dsimp [w]
        rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.2, mul_one, Real.norm_eq_abs, sq_abs]
      rw [← Density.norm_sq_e3 w, hnorm]
    have hexp_arg : -((w 0 - ζ.re) ^ 2 / (1 - r ^ d) + (w 1 - ζ.im) ^ 2 / (1 + r ^ d) +
        w 2 ^ 2 / 2) ≥ -(32 * b ^ 2 / 7) + -Qζ := by
      have hsq0 : (w 0 - ζ.re) ^ 2 ≤ 2 * w 0 ^ 2 + 2 * ζ.re ^ 2 := by
        nlinarith [sq_nonneg (w 0 + ζ.re)]
      have hsq1 : (w 1 - ζ.im) ^ 2 ≤ 2 * w 1 ^ 2 + 2 * ζ.im ^ 2 := by
        nlinarith [sq_nonneg (w 1 + ζ.im)]
      have hd0' : (w 0 - ζ.re) ^ 2 / (1 - r ^ d) ≤
          (2 * w 0 ^ 2) / (1 - r ^ d) + (2 * ζ.re ^ 2) / (1 - r ^ d) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hsq0 h1_sub_pos.le
      have hd1' : (w 1 - ζ.im) ^ 2 / (1 + r ^ d) ≤
          (2 * w 1 ^ 2) / (1 - r ^ d) + (2 * ζ.im ^ 2) / (1 + r ^ d) := by
        have hpart : (2 * w 1 ^ 2) / (1 + r ^ d) ≤ (2 * w 1 ^ 2) / (1 - r ^ d) :=
          div_le_div_of_nonneg_left (by positivity) h1_sub_pos
            (by linarith [pow_nonneg hr0.le d])
        have hadd : (w 1 - ζ.im) ^ 2 / (1 + r ^ d) ≤
            (2 * w 1 ^ 2) / (1 + r ^ d) + (2 * ζ.im ^ 2) / (1 + r ^ d) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hsq1 h1_add_pos.le
        linarith
      have hd2' : w 2 ^ 2 / 2 ≤ (2 * w 2 ^ 2) / (1 - r ^ d) := by
        have h12 : 1 - r ^ d ≤ 2 := by linarith [pow_nonneg hr0.le d]
        have h1 : w 2 ^ 2 / 2 ≤ w 2 ^ 2 / (1 - r ^ d) :=
          div_le_div_of_nonneg_left (sq_nonneg _) h1_sub_pos h12
        have h2 : w 2 ^ 2 / (1 - r ^ d) ≤ (2 * w 2 ^ 2) / (1 - r ^ d) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (w 2)]) h1_sub_pos.le
        exact h1.trans h2
      have hw_sum : (2 * w 0 ^ 2) / (1 - r ^ d) + (2 * w 1 ^ 2) / (1 - r ^ d) +
          (2 * w 2 ^ 2) / (1 - r ^ d) = (2 * b ^ 2) / (1 - r ^ d) := by
        rw [← add_div, ← add_div]
        congr 1
        linarith [hw_norm]
      have hQb : (2 * b ^ 2) / (1 - r ^ d) ≤ 32 * b ^ 2 / 7 := by
        rw [div_le_div_iff₀ h1_sub_pos (by norm_num)]
        nlinarith [sq_nonneg b]
      have hQp_eq : (2 * ζ.re ^ 2) / (1 - r ^ d) + (2 * ζ.im ^ 2) / (1 + r ^ d) = Qζ := by
        dsimp [Qζ]; ring
      linarith
    unfold Chaos.sphereDensity
    change _ ≤ Real.exp (-((w 0 - ζ.re) ^ 2 / (1 - r ^ d) + (w 1 - ζ.im) ^ 2 / (1 + r ^ d) +
      w 2 ^ 2 / 2)) / (π * √(2 * π) * √(1 - r ^ (2 * d)))
    have hexp_le : Real.exp (-(32 * b ^ 2 / 7)) * Real.exp (-Qζ) ≤
        Real.exp (-((w 0 - ζ.re) ^ 2 / (1 - r ^ d) + (w 1 - ζ.im) ^ 2 / (1 + r ^ d) +
          w 2 ^ 2 / 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_arg
    have hden_le : π * √(2 * π) * √(1 - r ^ (2 * d)) ≤ π * √(2 * π) :=
      mul_le_of_le_one_right (by positivity) h1_sub_2d_le
    have hpi := Real.pi_pos
    calc (Real.exp (-(32 * b ^ 2 / 7)) / (π * √(2 * π))) * Real.exp (-Qζ)
      _ = (Real.exp (-(32 * b ^ 2 / 7)) * Real.exp (-Qζ)) / (π * √(2 * π)) :=
          div_mul_eq_mul_div _ _ _
      _ ≤ Real.exp (-((w 0 - ζ.re) ^ 2 / (1 - r ^ d) + (w 1 - ζ.im) ^ 2 / (1 + r ^ d) +
            w 2 ^ 2 / 2)) / (π * √(2 * π)) :=
          div_le_div_of_nonneg_right hexp_le (by positivity)
      _ ≤ Real.exp (-((w 0 - ζ.re) ^ 2 / (1 - r ^ d) + (w 1 - ζ.im) ^ 2 / (1 + r ^ d) +
            w 2 ^ 2 / 2)) / (π * √(2 * π) * √(1 - r ^ (2 * d))) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden_le
  have hθ_int := (sphereDensity_integrable_and_upper (d := d) (Nat.zero_lt_of_lt hd) hr0 hr1 ζ b).1
  have hm := integral_mono (integrable_const _) hθ_int hθ_le
  rwa [integral_const, probReal_univ, one_smul] at hm

/-- Uniform-in-`n` lower bound on `Chaos.sphereSide d F b` (`b ∈ ℝ`) for any unit-variance order-`d`
chaos polynomial `F` (`d ≥ 2`) in terms of a single coordinate quadratic correlation. -/
theorem sphereSide_ge_coord_sq {F : MvPolynomial (Fin n) ℝ} (hd : 1 < d) (hF : WienerChaos d F)
    (hv : gaussE n (F ^ 2) = 1) (b : ℝ) (i : Fin n) :
    sphereFloorConst d * Real.exp (-(32 * b ^ 2 / 7)) * gaussE n (F ^ 2 * (X i ^ 2 - 1)) ^ 2 ≤
      Chaos.sphereSide d F b := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hF_pub : Chaos.IsRealChaos d F := ⟨hF.deg, hF.eig⟩
  let C_Z : ℝ := 2 * ((2 * d - 1 : ℕ) : ℝ) ^ 3 * (9 : ℝ) ^ (2 * d - 2)
  have hCZ1 : 1 ≤ C_Z := by
    dsimp [C_Z]
    have h1 : (1 : ℝ) ≤ ((2 * d - 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
    have h2 : (1 : ℝ) ≤ (9 : ℝ) ^ (2 * d - 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have h_nonneg_int : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Chaos.sphereIntegrand d F b r := by
    intro r ⟨hr0, hr1⟩
    unfold Chaos.sphereIntegrand
    refine mul_nonneg hr0.le (integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _)
      (integral_nonneg fun θ ↦ ?_))
    unfold Chaos.sphereDensity
    have hr2d : r ^ (2 * d) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    positivity
  have h_sub_le : (∫ r in (1 / 2 : ℝ)..(3 / 4), Chaos.sphereIntegrand d F b r) ≤
      ∫ r in (0 : ℝ)..1, Chaos.sphereIntegrand d F b r := by
    have hint01 := Chaos.density_sphere_integrable hd0 hF_pub b
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set hint01.1 ?_ ?_
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc,
        ae_restrict_of_ae Entropy.ae_ne_one] with r hr_mem hr1
      exact h_nonneg_int r ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 hr1⟩
    · exact Eventually.of_forall fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h_on_mid : ∀ r ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      (1 / 2 : ℝ) * (Real.exp (-(32 * b ^ 2 / 7)) / (π * √(2 * π))) *
        (Real.exp (-(8 * C_Z * (32 / 7 + 1))) / (16 * C_Z)) *
        (((d : ℝ) - 1) ^ 2 / 2 * (1 / 2 : ℝ) ^ (2 * d - 4) *
          gaussE n (F ^ 2 * (X i ^ 2 - 1)) ^ 2) ≤
        Chaos.sphereIntegrand d F b r := by
    intro r ⟨hr_lo, hr_hi⟩
    have hr0 : 0 < r := by linarith
    have hr1 : r < 1 := by linarith
    have hrd_le : r ^ d ≤ (9 / 16 : ℝ) := by
      have hpow1 : r ^ d ≤ (3 / 4 : ℝ) ^ d := pow_le_pow_left₀ hr0.le hr_hi d
      have hpow2 : (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      linarith [show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]
    have h1_sub_rd : (7 / 16 : ℝ) ≤ 1 - r ^ d := by linarith
    have h1_sub_pos : 0 < 1 - r ^ d := by linarith
    have h1_add_pos : 0 < 1 + r ^ d := by positivity
    let ν := (stdGaussian n).prod (stdGaussian n)
    let Z : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ ‖Chaos.scaledAmplitude d F r p.1 p.2‖ ^ 2
    let Q : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
      2 * ((Chaos.scaledLift d F r p.1 p.2).re ^ 2 / (1 - r ^ d) +
        (Chaos.scaledLift d F r p.1 p.2).im ^ 2 / (1 + r ^ d))
    have hcont_pt (j : Fin n) :
        Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Chaos.liftPoint r p.1 p.2 j) := by
      unfold Chaos.liftPoint
      have hx : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 j : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)
      have hy : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.2 j : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)
      exact (continuous_const.mul hx).add (continuous_const.mul hy)
    have hcont_eval (P : MvPolynomial (Fin n) ℂ) :
        Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ eval (Chaos.liftPoint r p.1 p.2) P) := by
      induction P using MvPolynomial.induction_on with
      | C a => simpa using continuous_const
      | add P₁ P₂ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
      | mul_X P₁ j h₁ => simp only [map_mul, eval_X]; exact h₁.mul (hcont_pt j)
    have hZ_cont : Continuous Z := by
      unfold Z Chaos.scaledAmplitude
      exact ((continuous_const.mul ((hcont_eval _).sub continuous_const)).norm).pow 2
    have hFlift_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Chaos.scaledLift d F r p.1 p.2) :=
      continuous_const.mul (hcont_eval _)
    have hQ_cont : Continuous Q := by
      unfold Q
      exact continuous_const.mul
        ((((Complex.continuous_re.comp hFlift_cont).pow 2).div_const _).add
          (((Complex.continuous_im.comp hFlift_cont).pow 2).div_const _))
    have hregA : Entropy.Regular ({r⁻¹} : Set ℝ)
        (Entropy.liftVal (gam F F - C (d : ℝ))) :=
      Entropy.regular_liftVal isCompact_singleton _
    have hregF : Entropy.Regular ({r⁻¹} : Set ℝ) (Entropy.liftVal F) :=
      Entropy.regular_liftVal isCompact_singleton F
    have ht_mem : r⁻¹ ∈ ({r⁻¹} : Set ℝ) := Set.mem_singleton _
    have hZ_eq_lift (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        Z p = r ^ (2 * (d - 1)) * ‖Entropy.liftVal (gam F F - C (d : ℝ)) r⁻¹ p‖ ^ 2 := by
      dsimp [Z, Chaos.scaledAmplitude, Entropy.liftVal]
      have hzp : Chaos.liftPoint r p.1 p.2 = Entropy.unitZ r⁻¹ p := by
        funext j
        simp [Chaos.liftPoint, Entropy.unitZ, Entropy.ellipse, Entropy.major, Entropy.minor]
      rw [hzp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le _),
        mul_pow, ← pow_mul, mul_comm (d - 1) 2]
      congr 2
      simp [gam, sq, map_sub, map_natCast]
    have hF_eq_lift (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖Chaos.scaledLift d F r p.1 p.2‖ ^ 2 = r ^ d * ‖Entropy.liftVal F r⁻¹ p‖ ^ 2 := by
      dsimp [Chaos.scaledLift, Entropy.liftVal]
      have hzp : Chaos.liftPoint r p.1 p.2 = Entropy.unitZ r⁻¹ p := by
        funext j
        simp [Chaos.liftPoint, Entropy.unitZ, Entropy.ellipse, Entropy.major, Entropy.minor]
      rw [hzp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), mul_pow, ← pow_mul,
        mul_comm d 2, pow_mul, Real.sq_sqrt hr0.le]
    have hZ_int : Integrable Z ν := by
      have h := ((hregA.mul hregA.conj).integrable ht_mem).norm.const_mul (r ^ (2 * (d - 1)))
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      dsimp
      rw [hZ_eq_lift p, norm_mul, Complex.norm_conj, ← sq]
    have hZ2_int : Integrable (fun p ↦ Z p ^ 2) ν := by
      have h :=
        (((hregA.mul hregA.conj).mul (hregA.mul hregA.conj)).integrable ht_mem).norm.const_mul
          ((r ^ (2 * (d - 1))) ^ 2)
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      dsimp
      rw [hZ_eq_lift p, mul_pow, norm_mul, norm_mul, Complex.norm_conj, ← sq, ← sq]
    have hFlift_int : Integrable (fun p ↦ ‖Chaos.scaledLift d F r p.1 p.2‖ ^ 2) ν := by
      have h := ((hregF.mul hregF.conj).integrable ht_mem).norm.const_mul (r ^ d)
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      dsimp
      rw [hF_eq_lift p, norm_mul, Complex.norm_conj, ← sq]
    have hQ_le_pt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        Q p ≤ (2 / (1 - r ^ d)) * ‖Chaos.scaledLift d F r p.1 p.2‖ ^ 2 := by
      dsimp [Q]
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      have h1 : (Chaos.scaledLift d F r p.1 p.2).im ^ 2 / (1 + r ^ d) ≤
          (Chaos.scaledLift d F r p.1 p.2).im ^ 2 / (1 - r ^ d) :=
        div_le_div_of_nonneg_left (sq_nonneg _) h1_sub_pos (by linarith [pow_nonneg hr0.le d])
      have h2 : (Chaos.scaledLift d F r p.1 p.2).re ^ 2 / (1 - r ^ d) +
          (Chaos.scaledLift d F r p.1 p.2).im ^ 2 / (1 + r ^ d) ≤
          ((Chaos.scaledLift d F r p.1 p.2).re ^ 2 +
            (Chaos.scaledLift d F r p.1 p.2).im ^ 2) / (1 - r ^ d) := by
        rw [add_div]
        linarith
      have h3 : (2 / (1 - r ^ d)) * ((Chaos.scaledLift d F r p.1 p.2).re ^ 2 +
          (Chaos.scaledLift d F r p.1 p.2).im ^ 2) =
          2 * (((Chaos.scaledLift d F r p.1 p.2).re ^ 2 +
            (Chaos.scaledLift d F r p.1 p.2).im ^ 2) / (1 - r ^ d)) := by ring
      linarith
    have hQ_nn (p : (Fin n → ℝ) × (Fin n → ℝ)) : 0 ≤ Q p := by
      dsimp [Q]
      positivity
    have hQ_int : Integrable Q ν :=
      (hFlift_int.const_mul (2 / (1 - r ^ d))).mono' hQ_cont.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hQ_nn p)]; exact hQ_le_pt p)
    have hFlift_mean : (∫ p, ‖Chaos.scaledLift d F r p.1 p.2‖ ^ 2 ∂ν) = 1 := by
      simp_rw [hF_eq_lift]
      rw [integral_const_mul]
      have hnorm := Chaos.elliptic_norm_sq_eq (m := d) (one_le_inv₀ hr0 |>.mpr hr1.le) hF_pub
      have hv' : (∫ x, eval x F ^ 2 ∂Chaos.gaussianMeasure n) = 1 := by
        rw [show Chaos.gaussianMeasure n = stdGaussian n from rfl]
        simpa only [gaussE_apply, map_pow] using hv
      rw [hv', mul_one] at hnorm
      change r ^ d * (∫ p, ‖Entropy.liftVal F r⁻¹ p‖ ^ 2 ∂Entropy.law n) = 1
      rw [hnorm, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hr0.ne')]
    have hQ_mean_le : (∫ p, Q p ∂ν) ≤ 32 / 7 := by
      have h1 := integral_mono hQ_int (hFlift_int.const_mul (2 / (1 - r ^ d))) hQ_le_pt
      rw [integral_const_mul (2 / (1 - r ^ d)), hFlift_mean, mul_one] at h1
      have h2 : 2 / (1 - r ^ d) ≤ 32 / 7 := by
        rw [div_le_div_iff₀ h1_sub_pos (by norm_num)]
        linarith
      exact h1.trans h2
    have hZ2_le : (∫ p, Z p ^ 2 ∂ν) ≤ C_Z * (∫ p, Z p ∂ν) ^ 2 := by
      simpa only [Z, C_Z, ← pow_mul] using scaledAmplitude_fourth_le hd hF r
    have hpz := paley_zygmund_exp_lower hZ_cont.measurable hQ_cont.measurable
      (fun _ ↦ sq_nonneg _) hQ_nn hZ_int hZ2_int hQ_int hCZ1 (by norm_num : (0 : ℝ) ≤ 32 / 7)
      hZ2_le hQ_mean_le
    have hsphere_pt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        (Real.exp (-(32 * b ^ 2 / 7)) / (π * √(2 * π))) * Real.exp (-Q p) ≤
          ∫ θ, Chaos.sphereDensity d r (Chaos.scaledLift d F r p.1 p.2)
            (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂Chaos.sphereMeasure :=
      sphereDensity_lower_mid hd hr0 hr_hi (Chaos.scaledLift d F r p.1 p.2) b
    have hrhs_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        Z p * ∫ θ, Chaos.sphereDensity d r (Chaos.scaledLift d F r p.1 p.2)
          (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂Chaos.sphereMeasure) ν := by
      have hpi := Real.pi_pos
      refine (hZ_int.const_mul ((π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹)).mono' ?_
        (Eventually.of_forall fun p ↦ ?_)
      · have hjoint_cont : Continuous (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            Chaos.sphereDensity d r (Chaos.scaledLift d F r q.1.1 q.1.2)
              (b • (q.2 : EuclideanSpace ℝ (Fin 3)))) := by
          unfold Chaos.sphereDensity
          have hre : Continuous (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (Chaos.scaledLift d F r q.1.1 q.1.2).re) :=
            (Complex.continuous_re.comp hFlift_cont).comp continuous_fst
          have him : Continuous (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              (Chaos.scaledLift d F r q.1.1 q.1.2).im) :=
            (Complex.continuous_im.comp hFlift_cont).comp continuous_fst
          have hb_smul : Continuous (fun q : ((Fin n → ℝ) × (Fin n → ℝ)) ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              b • (q.2 : EuclideanSpace ℝ (Fin 3))) :=
            (continuous_const : Continuous fun _ : ((Fin n → ℝ) × (Fin n → ℝ)) ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ b).smul
              (continuous_subtype_val.comp continuous_snd)
          have hw0 := (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp hb_smul
          have hw1 := (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp hb_smul
          have hw2 := (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp hb_smul
          fun_prop
        have hs_sm : StronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            ∫ θ, Chaos.sphereDensity d r (Chaos.scaledLift d F r p.1 p.2)
              (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂Chaos.sphereMeasure) :=
          hjoint_cont.stronglyMeasurable.integral_prod_right
        exact (hZ_cont.stronglyMeasurable.mul hs_sm).aestronglyMeasurable
      · have hnn : 0 ≤ ∫ θ, Chaos.sphereDensity d r (Chaos.scaledLift d F r p.1 p.2)
            (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂Chaos.sphereMeasure :=
          integral_nonneg fun θ ↦ by unfold Chaos.sphereDensity; positivity
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
        have hub := (sphereDensity_integrable_and_upper (d := d) hd0 hr0 hr1
          (Chaos.scaledLift d F r p.1 p.2) b).2
        calc Z p * ∫ θ, Chaos.sphereDensity d r (Chaos.scaledLift d F r p.1 p.2)
              (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂Chaos.sphereMeasure
          _ ≤ Z p * (π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹ :=
              mul_le_mul_of_nonneg_left hub (sq_nonneg _)
          _ = (π * √(2 * π) * √(1 - r ^ (2 * d)))⁻¹ * Z p := mul_comm _ _
    have hZexp_int : Integrable (fun p ↦ Z p * Real.exp (-Q p)) ν :=
      hZ_int.mono'
        ((hZ_cont.measurable.mul
          (Real.continuous_exp.measurable.comp hQ_cont.measurable.neg)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
          exact mul_le_of_le_one_right (sq_nonneg _)
            (Real.exp_le_one_iff.mpr (by linarith [hQ_nn p])))
    have h_p_int : (Real.exp (-(32 * b ^ 2 / 7)) / (π * √(2 * π))) *
        (∫ p, Z p * Real.exp (-Q p) ∂ν) ≤
        ∫ p, Z p * ∫ θ, Chaos.sphereDensity d r (Chaos.scaledLift d F r p.1 p.2)
          (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂Chaos.sphereMeasure ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono (hZexp_int.const_mul _) hrhs_int fun p ↦ ?_
      dsimp
      have hmul := mul_le_mul_of_nonneg_left (hsphere_pt p)
        (sq_nonneg ‖Chaos.scaledAmplitude d F r p.1 p.2‖)
      linarith
    have hZ_lower : ((d : ℝ) - 1) ^ 2 / 2 * (1 / 2 : ℝ) ^ (2 * d - 4) *
        gaussE n (F ^ 2 * (X i ^ 2 - 1)) ^ 2 ≤ ∫ p, Z p ∂ν := by
      have h1 := scaledAmplitude_second_ge hF hr0 hr1.le i
      have hpow : (1 / 2 : ℝ) ^ (2 * d - 4) ≤ r ^ (2 * d - 4) :=
        pow_le_pow_left₀ (by norm_num) hr_lo (2 * d - 4)
      have hcoef : ((d : ℝ) - 1) ^ 2 / 2 * (1 / 2 : ℝ) ^ (2 * d - 4) *
          gaussE n (F ^ 2 * (X i ^ 2 - 1)) ^ 2 ≤
          ((d : ℝ) - 1) ^ 2 / 2 * r ^ (2 * d - 4) *
            gaussE n (F ^ 2 * (X i ^ 2 - 1)) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
          (sq_nonneg _)
      exact hcoef.trans h1
    have hpi := Real.pi_pos
    unfold Chaos.sphereIntegrand
    change _ ≤ r * ∫ p, Z p * ∫ θ, Chaos.sphereDensity d r (Chaos.scaledLift d F r p.1 p.2)
      (b • (θ : EuclideanSpace ℝ (Fin 3))) ∂Chaos.sphereMeasure ∂ν
    have hc1 : 0 ≤ Real.exp (-(32 * b ^ 2 / 7)) / (π * √(2 * π)) := by positivity
    have hc2 : 0 ≤ Real.exp (-(8 * C_Z * (32 / 7 + 1))) / (16 * C_Z) := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left hZ_lower hc2
    have hstep2 := hstep1.trans hpz
    have hstep3 := (mul_le_mul_of_nonneg_left hstep2 hc1).trans h_p_int
    have hstep4 := mul_le_mul hr_lo hstep3 (by positivity) hr0.le
    refine le_trans (le_of_eq ?_) hstep4
    ring
  have hint_mid : IntervalIntegrable (Chaos.sphereIntegrand d F b) volume (1 / 2) (3 / 4) :=
    (Chaos.density_sphere_integrable hd0 hF_pub b).mono_set
      (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hconst_int := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    intervalIntegrable_const hint_mid h_on_mid
  rw [intervalIntegral.integral_const, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
    smul_eq_mul] at hconst_int
  unfold Chaos.sphereSide sphereFloorConst
  dsimp only
  have hpi := Real.pi_pos
  have hmul := mul_le_mul_of_nonneg_left (hconst_int.trans h_sub_le)
    (by positivity : 0 ≤ 2 * π / (d : ℝ))
  refine le_trans (le_of_eq ?_) hmul
  dsimp [C_Z]
  ring

end sphere_lower_bound

section countable_strict

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}
  {hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n)}
  {d : ℕ} {p b : ℝ} {f : Lp ℝ 2 μ}

/-- Strict `L¹` Gaussian comparison on the closed countable Wiener chaos for `d ≥ 2`. -/
theorem janson_countable_strict (hd : 1 < d) (hf : f ∈ countableWienerChaos X hX d)
    (hne : f ≠ 0) :
    (∫ ω, |f ω| ∂μ) < √(2 / Real.pi) * ‖f‖ := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hne
  let f₀ : Lp ℝ 2 μ := ‖f‖⁻¹ • f
  have hf₀ : f₀ ∈ countableWienerChaos X hX d := countableWienerChaos_smul_mem ‖f‖⁻¹ hf
  have hf₀_unit : ‖f₀‖ = 1 := by
    dsimp [f₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hf₀_unit; norm_num at hf₀_unit
  obtain ⟨k, hk_pos⟩ := exists_coord_sq_pos_countable hd0 hf₀ hf₀_ne
  obtain ⟨N, hk, P, hP, hP_unit, hL1_tend, _, hcoord_tend⟩ :=
    exists_seq_unit_poly_countable hf₀ hf₀_unit k
  have hbound (m : ℕ) :
      sphereFloorConst d * gaussE (N m) (P m ^ 2 * (MvPolynomial.X ⟨k, hk m⟩ ^ 2 - 1)) ^ 2 ≤
        2 * (√(2 / π) - ∫ x, |eval x (P m)| ∂stdGaussian (N m)) := by
    have h1 := sphereSide_ge_coord_sq hd (hP m) (hP_unit m) 0 ⟨k, hk m⟩
    have hv' : (∫ x, eval x (P m) ^ 2 ∂Chaos.gaussianMeasure (N m)) = 1 := by
      rw [show Chaos.gaussianMeasure (N m) = stdGaussian (N m) from rfl]
      simpa only [gaussE_apply, map_pow] using hP_unit m
    rw [Chaos.sphereSide_zero hd0 ⟨(hP m).deg, (hP m).eig⟩ hv',
      show Chaos.gaussianMeasure (N m) = stdGaussian (N m) from rfl] at h1
    simpa only [zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] using h1
  have hlhs_tend : Tendsto
      (fun m ↦ sphereFloorConst d *
        gaussE (N m) (P m ^ 2 * (MvPolynomial.X ⟨k, hk m⟩ ^ 2 - 1)) ^ 2) atTop
      (𝓝 (sphereFloorConst d * (∫ ω, f₀ ω ^ 2 * (X k ω ^ 2 - 1) ∂μ) ^ 2)) :=
    tendsto_const_nhds.mul (hcoord_tend.pow 2)
  have hrhs_tend : Tendsto
      (fun m ↦ 2 * (√(2 / π) - ∫ x, |eval x (P m)| ∂stdGaussian (N m))) atTop
      (𝓝 (2 * (√(2 / π) - ∫ ω, |f₀ ω| ∂μ))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hL1_tend)
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hbound)
  have hpos : 0 < sphereFloorConst d * (∫ ω, f₀ ω ^ 2 * (X k ω ^ 2 - 1) ∂μ) ^ 2 :=
    mul_pos (sphereFloorConst_pos hd) (pow_pos hk_pos 2)
  have hf₀_lt : (∫ ω, |f₀ ω| ∂μ) < √(2 / π) := by linarith
  have hscale : (∫ ω, |f₀ ω| ∂μ) = ‖f‖⁻¹ * ∫ ω, |f ω| ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ‖f‖⁻¹ f] with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hnorm_pos)]
  rw [hscale] at hf₀_lt
  have hmul := mul_lt_mul_of_pos_right hf₀_lt hnorm_pos
  rwa [mul_right_comm, inv_mul_cancel₀ hnorm_pos.ne', one_mul] at hmul

/-- Complete equality criterion for the `L¹` comparison on the closed countable Wiener chaos. -/
theorem janson_countable_eq_iff (hd : 0 < d) (hf : f ∈ countableWienerChaos X hX d) :
    (∫ ω, |f ω| ∂μ) = √(2 / Real.pi) * ‖f‖ ↔ d = 1 ∨ f = 0 := by
  constructor
  · intro heq
    by_contra! hne
    exact (janson_countable_strict (by omega) hf hne.2).ne heq
  · rintro (rfl | rfl)
    · -- In order 1, finite-prefix polynomials satisfy equality and both sides are L²-continuous.
      have hcL1 : Continuous (fun u : Lp ℝ 2 μ ↦ ∫ ω, |u ω| ∂μ) := by
        have he : (fun u : Lp ℝ 2 μ ↦ ∫ ω, |u ω| ∂μ) =
            fun u ↦ inner ℝ |u| (Lp.const 2 μ (1 : ℝ)) := by
          funext u
          rw [L2.inner_def (𝕜 := ℝ)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_abs u, Lp.coeFn_const 2 μ (1 : ℝ)] with ω ha hc
          rw [Real.inner_apply, ha, hc, Function.const_apply, mul_one]
        rw [he]
        exact (continuous_id.sup continuous_neg).inner continuous_const
      suffices countableWienerChaos X hX 1 ⊆
          {g : Lp ℝ 2 μ | (∫ ω, |g ω| ∂μ) = √(2 / Real.pi) * ‖g‖} from this hf
      refine closure_minimal ?_ (isClosed_eq hcL1 (continuous_const.mul continuous_norm))
      rintro _ ⟨n, g, hg, rfl⟩
      have hpull : (∫ ω, |Lp.compMeasurePreserving _ (hX n) g ω| ∂μ) =
          ∫ x, |g x| ∂stdGaussian n := by
        calc (∫ ω, |Lp.compMeasurePreserving _ (hX n) g ω| ∂μ)
          _ = ∫ ω, |g (fun i : Fin n ↦ X i.val ω)| ∂μ :=
              integral_congr_ae ((Lp.coeFn_compMeasurePreserving g (hX n)).fun_comp abs)
          _ = ∫ x, |g x| ∂stdGaussian n :=
              (hX n).hasLaw.integral_comp (f := fun x ↦ |g x|)
                (by simpa only [Real.norm_eq_abs] using (Lp.aestronglyMeasurable g).norm)
      rw [Set.mem_ofPred_eq, hpull, Lp.norm_compMeasurePreserving]
      exact (janson_L2 zero_lt_one hg).2.mpr (Or.inl rfl)
    · simp

/-- Strict squared-excess comparison at every positive threshold on `countableWienerChaos X hX d`
for `d ≥ 2`. -/
theorem squared_excess_countable_strict (hd : 1 < d) (hf : f ∈ countableWienerChaos X hX d)
    (hne : f ≠ 0) (hb : 0 < b) :
    (∫ y : ℝ, max (‖f‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) <
      ∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt hd
  have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hne
  let f₀ : Lp ℝ 2 μ := ‖f‖⁻¹ • f
  have hf₀ : f₀ ∈ countableWienerChaos X hX d := countableWienerChaos_smul_mem ‖f‖⁻¹ hf
  have hf₀_unit : ‖f₀‖ = 1 := by
    dsimp [f₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hf₀_unit; norm_num at hf₀_unit
  let b₀ : ℝ := b / ‖f‖
  have hb₀ : 0 < b₀ := div_pos hb hnorm_pos
  obtain ⟨k, hk_pos⟩ := exists_coord_sq_pos_countable hd0 hf₀ hf₀_ne
  obtain ⟨N, hk, P, hP, hP_unit, _, hexc_tend, hcoord_tend⟩ :=
    exists_seq_unit_poly_countable hf₀ hf₀_unit k
  have hbound (m : ℕ) :
      b₀ * (sphereFloorConst d * Real.exp (-(32 * b₀ ^ 2 / 7)) *
        gaussE (N m) (P m ^ 2 * (MvPolynomial.X ⟨k, hk m⟩ ^ 2 - 1)) ^ 2) ≤
        (∫ x, max (|eval x (P m)| - b₀) 0 ^ 2 ∂stdGaussian (N m)) -
          ∫ y : ℝ, max (|y| - b₀) 0 ^ 2 ∂gaussianReal 0 1 := by
    have h1 := sphereSide_ge_coord_sq hd (hP m) (hP_unit m) b₀ ⟨k, hk m⟩
    have hv' : (∫ x, eval x (P m) ^ 2 ∂Chaos.gaussianMeasure (N m)) = 1 := by
      rw [show Chaos.gaussianMeasure (N m) = stdGaussian (N m) from rfl]
      simpa only [gaussE_apply, map_pow] using hP_unit m
    rw [← Chaos.density_sphere hd0 ⟨(hP m).deg, (hP m).eig⟩ hv' hb₀,
      show Chaos.gaussianMeasure (N m) = stdGaussian (N m) from rfl] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hb₀.le
    rwa [mul_div_cancel₀ _ hb₀.ne'] at h2
  have hlhs_tend : Tendsto
      (fun m ↦ b₀ * (sphereFloorConst d * Real.exp (-(32 * b₀ ^ 2 / 7)) *
        gaussE (N m) (P m ^ 2 * (MvPolynomial.X ⟨k, hk m⟩ ^ 2 - 1)) ^ 2)) atTop
      (𝓝 (b₀ * (sphereFloorConst d * Real.exp (-(32 * b₀ ^ 2 / 7)) *
        (∫ ω, f₀ ω ^ 2 * (X k ω ^ 2 - 1) ∂μ) ^ 2))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (hcoord_tend.pow 2))
  have hrhs_tend : Tendsto
      (fun m ↦ (∫ x, max (|eval x (P m)| - b₀) 0 ^ 2 ∂stdGaussian (N m)) -
        ∫ y : ℝ, max (|y| - b₀) 0 ^ 2 ∂gaussianReal 0 1) atTop
      (𝓝 ((∫ ω, max (|f₀ ω| - b₀) 0 ^ 2 ∂μ) -
        ∫ y : ℝ, max (|y| - b₀) 0 ^ 2 ∂gaussianReal 0 1)) :=
    (hexc_tend b₀).sub tendsto_const_nhds
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hbound)
  have hpos : 0 < b₀ * (sphereFloorConst d * Real.exp (-(32 * b₀ ^ 2 / 7)) *
      (∫ ω, f₀ ω ^ 2 * (X k ω ^ 2 - 1) ∂μ) ^ 2) := by
    have hs := sphereFloorConst_pos hd
    have hk2 := pow_pos hk_pos 2
    positivity
  have hf₀_lt : (∫ y : ℝ, max (|y| - b₀) 0 ^ 2 ∂gaussianReal 0 1) <
      ∫ ω, max (|f₀ ω| - b₀) 0 ^ 2 ∂μ := by linarith
  have hmul := mul_lt_mul_of_pos_left hf₀_lt (pow_pos hnorm_pos 2)
  rw [← integral_const_mul, ← integral_const_mul] at hmul
  have hscale_y (y : ℝ) : ‖f‖ ^ 2 * max (|y| - b₀) 0 ^ 2 = max (‖f‖ * |y| - b) 0 ^ 2 := by
    dsimp [b₀]
    rw [← mul_pow, mul_max_of_nonneg _ _ hnorm_pos.le, mul_sub, mul_zero,
      mul_div_cancel₀ _ hnorm_pos.ne']
  have hscale_f : (fun ω ↦ ‖f‖ ^ 2 * max (|f₀ ω| - b₀) 0 ^ 2) =ᵐ[μ]
      fun ω ↦ max (|f ω| - b) 0 ^ 2 := by
    filter_upwards [Lp.coeFn_smul ‖f‖⁻¹ f] with ω hω
    dsimp [b₀]
    rw [hω, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos),
      ← mul_pow, mul_max_of_nonneg _ _ hnorm_pos.le, mul_sub, mul_zero,
      mul_inv_cancel_left₀ hnorm_pos.ne', mul_div_cancel₀ _ hnorm_pos.ne']
  rw [integral_congr_ae hscale_f] at hmul
  simpa only [hscale_y] using hmul

private lemma linear_squared_excess_eq {n : ℕ} {F : MvPolynomial (Fin n) ℝ}
    (hF : WienerChaos 1 F) (b : ℝ) :
    (∫ x, max (|eval x F| - b) 0 ^ 2 ∂stdGaussian n) =
      ∫ y : ℝ, max (√(gaussE n (F ^ 2)) * |y| - b) 0 ^ 2 ∂gaussianReal 0 1 := by
  let a := fun i ↦ constantCoeff (pderiv i F)
  have hc (i : Fin n) : pderiv i F = C (a i) :=
    eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero (hF.pderiv i).deg)
  have hlin : (fun x ↦ eval x F) = fun x ↦ ∑ i, a i * x i := by
    funext x
    have he := congrArg (eval x) hF.eig
    simp only [ouL_apply, hc, pderiv_C, map_sum, map_mul, eval_C,
      eval_X, zero_sub, Finset.sum_neg_distrib, Nat.cast_one, one_mul, map_neg, neg_inj] at he
    simpa only [mul_comm] using he.symm
  have hgauss : HasGaussianLaw (fun x ↦ eval x F) (stdGaussian n) := by
    rw [hlin]
    have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ a i * x i) (stdGaussian n) :=
      iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
        (X := fun i y ↦ a i * y) (by fun_prop)
    refine hind.hasGaussianLaw_fun_sum fun i ↦ ?_
    have hi := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
    exact hi.hasGaussianLaw.fun_smul (a i)
  let σ := √(gaussE n (F ^ 2))
  have hs : σ ^ 2 = gaussE n (F ^ 2) := Real.sq_sqrt (by rw [sq]; exact gaussE_mul_self_nonneg F)
  have hm : (∫ x, eval x F ∂stdGaussian n) = 0 := by
    have he := (gaussE_isGaussianExpectation n).ouL_eq_zero F
    simpa only [hF.eig, Nat.cast_one, one_mul, map_neg, neg_eq_zero, gaussE_apply] using he
  have hv : variance (fun x ↦ eval x F) (stdGaussian n) = σ ^ 2 := by
    rw [variance_eq_integral (MvPolynomial.continuous_eval F).aemeasurable, hm, hs, gaussE_apply]
    simp only [sub_zero, map_pow]
  have hl : IdentDistrib (fun x ↦ eval x F) (fun y : ℝ ↦ σ * y)
      (stdGaussian n) (gaussianReal 0 1) := by
    refine ⟨(MvPolynomial.continuous_eval F).aemeasurable, by fun_prop, ?_⟩
    rw [hgauss.map_eq_gaussianReal, hm, hv, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (sq_nonneg _)
  have hs₀ : 0 ≤ σ := Real.sqrt_nonneg _
  simpa only [Function.comp_apply, abs_mul, abs_of_nonneg hs₀, σ] using
    (hl.comp (u := fun z : ℝ ↦ max (|z| - b) 0 ^ 2) (by fun_prop)).integral_eq

/-- Complete equality criterion for squared excesses on the closed countable Wiener chaos. -/
theorem squared_excess_countable_eq_iff (hd : 0 < d) (hf : f ∈ countableWienerChaos X hX d)
    (hb : 0 < b) :
    (∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ) =
      (∫ y : ℝ, max (‖f‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) ↔ d = 1 ∨ f = 0 := by
  constructor
  · intro heq
    by_contra! hne
    exact (squared_excess_countable_strict (by omega) hf hne.2 hb).ne' heq
  · rintro (rfl | rfl)
    · have hcL : Continuous (fun g : Lp ℝ 2 μ ↦ ∫ ω, max (|g ω| - b) 0 ^ 2 ∂μ) := by
        have he : (fun g : Lp ℝ 2 μ ↦ ∫ ω, max (|g ω| - b) 0 ^ 2 ∂μ) =
            fun g ↦ ‖(|g| - Lp.const 2 μ b) ⊔ 0‖ ^ 2 := by
          funext g
          rw [l2_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sup (|g| - Lp.const 2 μ b) 0, Lp.coeFn_abs g,
            Lp.coeFn_sub |g| (Lp.const 2 μ b), Lp.coeFn_const 2 μ b, Lp.coeFn_zero ℝ 2 μ]
            with ω hsup ha hsub hb' hz
          rw [hsup, Pi.sup_apply, hsub, Pi.sub_apply, ha, hb', hz]
          rfl
        rw [he]
        exact ((((continuous_id.sup continuous_neg).sub continuous_const).sup
          continuous_const).norm).pow 2
      have hcR : Continuous (fun g : Lp ℝ 2 μ ↦
          ∫ y : ℝ, max (‖g‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) := by
        have hi : MemLp id 2 (gaussianReal 0 1) := by
          simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
        let Z := hi.toLp id
        have he : (fun g : Lp ℝ 2 μ ↦ ∫ y : ℝ, max (‖g‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1) =
            fun g ↦ ‖(|‖g‖ • Z| - Lp.const 2 (gaussianReal 0 1) b) ⊔ 0‖ ^ 2 := by
          funext g
          rw [l2_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sup (|‖g‖ • Z| - Lp.const 2 (gaussianReal 0 1) b) 0,
            Lp.coeFn_abs (‖g‖ • Z),
            Lp.coeFn_sub |‖g‖ • Z| (Lp.const 2 (gaussianReal 0 1) b),
            Lp.coeFn_const 2 (gaussianReal 0 1) b,
            Lp.coeFn_zero ℝ 2 (gaussianReal 0 1),
            Lp.coeFn_smul ‖g‖ Z, hi.coeFn_toLp] with y hsup ha hsub hb' hz hsm hy
          rw [hsup, Pi.sup_apply, hsub, Pi.sub_apply, ha, hb', hz, hsm, Pi.smul_apply,
            smul_eq_mul]
          change Z y = y at hy
          rw [hy, abs_mul, abs_norm]
          rfl
        rw [he]
        exact ((((((continuous_norm.smul continuous_const).sup
          (continuous_norm.smul continuous_const).neg).sub continuous_const).sup
          continuous_const).norm).pow 2)
      suffices countableWienerChaos X hX 1 ⊆ {g : Lp ℝ 2 μ |
          (∫ ω, max (|g ω| - b) 0 ^ 2 ∂μ) =
            ∫ y : ℝ, max (‖g‖ * |y| - b) 0 ^ 2 ∂gaussianReal 0 1} from this hf
      refine closure_minimal ?_ (isClosed_eq hcL hcR)
      rintro _ ⟨n, g, hg, rfl⟩
      obtain ⟨F, hF, hr, _, hs, _⟩ := chaos_representative hg
      have hpull : (∫ ω, max (|Lp.compMeasurePreserving _ (hX n) g ω| - b) 0 ^ 2 ∂μ) =
          ∫ x, max (|eval x F| - b) 0 ^ 2 ∂Chaos.gaussianMeasure n := by
        calc (∫ ω, max (|Lp.compMeasurePreserving _ (hX n) g ω| - b) 0 ^ 2 ∂μ)
          _ = ∫ ω, max (|g (fun i : Fin n ↦ X i.val ω)| - b) 0 ^ 2 ∂μ :=
              integral_congr_ae ((Lp.coeFn_compMeasurePreserving g (hX n)).fun_comp
                (fun a : ℝ ↦ max (|a| - b) 0 ^ 2))
          _ = ∫ x, max (|g x| - b) 0 ^ 2 ∂stdGaussian n :=
              (hX n).hasLaw.integral_comp (f := fun x ↦ max (|g x| - b) 0 ^ 2) (by fun_prop)
          _ = ∫ x, max (|eval x F| - b) 0 ^ 2 ∂Chaos.gaussianMeasure n :=
              integral_congr_ae (hr.symm.fun_comp (fun a : ℝ ↦ max (|a| - b) 0 ^ 2))
      have hσ : √(gaussE n (F ^ 2)) = ‖g‖ := hs
      rw [Set.mem_ofPred_eq, hpull, show Chaos.gaussianMeasure n = stdGaussian n from rfl,
        Lp.norm_compMeasurePreserving, ← hσ]
      exact linear_squared_excess_eq hF b
    · have h0 : (∫ ω, max (|(0 : Lp ℝ 2 μ) ω| - b) 0 ^ 2 ∂μ) = 0 := by
        have hae : (fun ω ↦ max (|(0 : Lp ℝ 2 μ) ω| - b) 0 ^ 2) =ᵐ[μ] fun _ ↦ 0 := by
          filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
          rw [hω, Pi.zero_apply, abs_zero, zero_sub, max_eq_right (by linarith),
            zero_pow two_ne_zero]
        rw [integral_congr_ae hae, integral_zero]
      rw [h0, norm_zero]
      have hy : (fun y : ℝ ↦ max (0 * |y| - b) 0 ^ 2) = fun _ ↦ 0 := by
        funext y
        rw [zero_mul, zero_sub, max_eq_right (by linarith), zero_pow two_ne_zero]
      rw [hy, integral_zero]

/-- Strict all-`Lᵖ` (`p ≥ 1`, `p ≠ 2`) Gaussian moment comparison on the closed countable Wiener
chaos for `d ≥ 2`. -/
theorem moment_compare_countable_strict (hd : 1 < d) (hf : f ∈ countableWienerChaos X hX d)
    (hp : 1 ≤ p) (hp₂ : p ≠ 2) (hne : f ≠ 0) :
    0 < (p - 2) * ((∫ ω, |f ω| ^ p ∂μ) -
      ‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) := by
  have hl1 : (∫ ω, |f ω| ∂μ) < ‖f‖ * ∫ y : ℝ, |y| ∂gaussianReal 0 1 := by
    have h1 := janson_countable_strict hd hf hne
    have hnorm1 : (∫ y : ℝ, |y| ∂gaussianReal 0 1) = √(2 / Real.pi) := by
      have hc : Chaos.IsRealChaos 1 (MvPolynomial.X (0 : Fin 1)) :=
        ⟨by simp, by simp [Chaos.ornsteinUhlenbeck]⟩
      have hl := (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).hasLaw
      have ha : (∫ x, |x 0| ∂Chaos.gaussianMeasure 1) = ∫ y : ℝ, |y| ∂gaussianReal 0 1 :=
        hl.integral_comp (f := fun y : ℝ ↦ |y|) (by fun_prop)
      have hb' : (∫ x, x 0 ^ 2 ∂Chaos.gaussianMeasure 1) = 1 :=
        (hl.integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)).trans Moments.normal_second
      simpa only [eval_X, ha, hb', Real.sqrt_one, mul_one] using
        (Chaos.real_l1_eq_iff zero_lt_one hc).mpr (Or.inl rfl)
    rw [hnorm1, mul_comm]
    exact h1
  exact moment_compare_countable_strict_of_l1 (Nat.zero_lt_of_lt hd) hf hp hp₂ hl1

/-- Complete equality criterion for all absolute moments `p ≥ 1` on the closed countable Wiener
chaos. -/
theorem moment_compare_countable_eq_iff (hd : 0 < d) (hf : f ∈ countableWienerChaos X hX d)
    (hp : 1 ≤ p) :
    (∫ ω, |f ω| ^ p ∂μ) = ‖f‖ ^ p * (∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) ↔
      p = 2 ∨ d = 1 ∨ f = 0 := by
  constructor
  · intro heq
    by_contra! hne
    exact (moment_compare_countable_strict (by omega) hf hp hne.1 hne.2.2).ne'
      (by rw [heq, sub_self, mul_zero])
  · rintro (rfl | rfl | rfl)
    · simp only [Real.rpow_two, sq_abs, Moments.normal_second, mul_one]
      exact (l2_norm_sq (g := f)).symm
    · -- Order 1: `moment_compare` gives equality because squared excesses agree!
      rcases eq_or_ne p 2 with rfl | hp₂
      · simp only [Real.rpow_two, sq_abs, Moments.normal_second, mul_one]
        exact (l2_norm_sq (g := f)).symm
      have hge := moment_compare_countable zero_lt_one hf hp
      -- Wait: for `d = 1`, we can prove equality for `1 ≤ p` by reversing `squared_excess`!
      -- Every `b > 0` has `squared_excess_countable_eq_iff` giving equality of squared excesses,
      -- `Moments.moment_compare` in both directions gives `(p - 2) * (M - G) = 0`, hence `M = G`.
      -- gives `(p - 2) * (M - G) ≥ 0` AND `(p - 2) * (G - M) ≥ 0`, hence `M = G`!!
      have hY (k : ℕ) : Integrable (fun y : ℝ ↦ (‖f‖ * y) ^ k) (gaussianReal 0 1) := by
        simpa only [mul_pow] using (integrable_pow_gaussian k).const_mul (‖f‖ ^ k)
      have hf_nat (k : ℕ) : Integrable (fun ω ↦ f ω ^ k) μ := by
        cases k with
        | zero => simp
        | succ k =>
          have hm : MemLp (fun ω ↦ f ω ^ (k + 1)) 2 μ := by
            rw [memLp_two_iff_integrable_sq (by fun_prop)]
            simpa only [← pow_mul, mul_comm 2] using (even_moment_countable hf k).1
          exact hm.integrable (by norm_num)
      have hv : (∫ y : ℝ, (‖f‖ * y) ^ 2 ∂gaussianReal 0 1) = ∫ ω, f ω ^ 2 ∂μ := by
        simp only [mul_pow, integral_const_mul, Moments.normal_second, mul_one, l2_norm_sq]
      have hexc_rev (b' : ℝ) (hb' : 0 < b') :
          (∫ ω, max (|f ω| - b') 0 ^ 2 ∂μ) ≤
            ∫ y : ℝ, max (|‖f‖ * y| - b') 0 ^ 2 ∂gaussianReal 0 1 := by
        simp only [abs_mul, abs_norm]
        exact le_of_eq ((squared_excess_countable_eq_iff zero_lt_one hf hb').mpr (Or.inl rfl))
      have hrev : 0 ≤ (p - 2) * ((‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) -
          ∫ ω, |f ω| ^ p ∂μ) := by
        simpa only [abs_mul, abs_norm, Real.mul_rpow (norm_nonneg _) (abs_nonneg _),
          integral_const_mul] using
          Moments.moment_compare hp (by fun_prop) (Lp.stronglyMeasurable f).measurable
            hY hf_nat hv hexc_rev
      have hzero : (p - 2) * ((∫ ω, |f ω| ^ p ∂μ) -
          ‖f‖ ^ p * ∫ y : ℝ, |y| ^ p ∂gaussianReal 0 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hp₂))
    · have hp0 : p ≠ 0 := by linarith
      have hae : (fun ω ↦ |(0 : Lp ℝ 2 μ) ω| ^ p) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
        rw [hω, Pi.zero_apply, abs_zero, Real.zero_rpow hp0]
      rw [integral_congr_ae hae, integral_zero, norm_zero, Real.zero_rpow hp0, zero_mul]

end countable_strict

end Chaos.Core
