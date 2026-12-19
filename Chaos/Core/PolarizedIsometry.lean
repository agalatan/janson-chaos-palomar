module

public import Chaos.Core.EntropyRegular
public import Chaos.Core.EntropyStein
public import Chaos.Core.EntropyPolynomial
public import Chaos.Core.EntropySplit
public import Chaos.Core.EntropyFresh
public import Chaos.Core.EntropyReal

@[expose] public section

/-!
# Elliptic Gaussian covariance scaling and inner-product invariance on Wiener chaos

Under the unit-weight elliptic complex Gaussian deformation
`z_i(q) = √((q+1)/2) x_i + i √((q-1)/2) y_i` (`q ≥ 1`), pairing any real polynomial `P` against
the conjugate of a homogeneous order-`m` real Wiener chaos `Q` scales simply by `q^m`:
  `E[P(Z_q) · conj(Q(Z_q))] = q^m · E[P(X) · Q(X)]`.
In particular, homogeneous Wiener chaoses satisfy the exact `L²` scaling
`E[‖M(Z_q)‖²] = q^m E[M(X)²]` and preserve pairwise orthogonality at every scale `q ≥ 1`.

Agent-ID: gemini-753f · #1264
-/

noncomputable section
namespace Chaos.Core.Entropy

open MeasureTheory MvPolynomial Complex Filter
open scoped ComplexConjugate Topology

variable {n m d : ℕ}

/-- Unit-weight complex elliptic Gaussian vector at scale `q`. -/
def unitZ (q : ℝ) (x : Sample n) (i : Fin n) : ℂ := ellipse 1 q (x.1 i) (x.2 i)

/-- Unit-weight velocity of the elliptic Gaussian vector with respect to `q`. -/
def unitV (q : ℝ) (x : Sample n) (i : Fin n) : ℂ := speed 1 q (x.1 i) (x.2 i)

/-- Evaluation of a real polynomial lifted to complex coefficients along `unitZ q`. -/
def liftVal (P : MvPolynomial (Fin n) ℝ) (q : ℝ) (x : Sample n) : ℂ :=
  eval (unitZ q x) (MvPolynomial.map Complex.ofRealHom P)

lemma regular_liftVal {s : Set ℝ} (hs : IsCompact s) (P : MvPolynomial (Fin n) ℝ) :
    Regular s (liftVal P) :=
  Regular.eval (z := unitZ) (MvPolynomial.map Complex.ofRealHom P)
    (Regular.ellipse hs (fun _ ↦ 1))

lemma hasDerivAt_liftVal {q : ℝ} (hq : 1 < q) (P : MvPolynomial (Fin n) ℝ) (x : Sample n) :
    HasDerivAt (fun t ↦ liftVal P t x)
      (∑ i, liftVal (pderiv i P) q x * unitV q x i) q := by
  have h := hasDerivAt_eval (MvPolynomial.map Complex.ofRealHom P)
    (z := fun t ↦ unitZ t x) (z' := unitV q x)
    (fun i ↦ hasDerivAt_ellipse zero_lt_one hq _ _)
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_map]
  rfl

private def pairVal (P Q : MvPolynomial (Fin n) ℝ) (q : ℝ) (x : Sample n) : ℂ :=
  liftVal P q x * conj (liftVal Q q x)

private def pairU (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  liftVal (pderiv i P) q x * conj (liftVal Q q x)

private def pairB (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  liftVal P q x * conj (liftVal (pderiv i Q) q x)

private def pairT (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  liftVal (pderiv i P) q x * conj (liftVal (pderiv i Q) q x)

private def pairD (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  liftVal P q x * conj (liftVal (pderiv i (pderiv i Q)) q x)

private def pairDeriv (P Q : MvPolynomial (Fin n) ℝ) (q : ℝ) (x : Sample n) : ℂ :=
  ∑ i, (unitV q x i * pairU P Q i q x + conj (unitV q x i) * pairB P Q i q x)

private lemma hasDerivAt_pairVal {q : ℝ} (hq : 1 < q) (P Q : MvPolynomial (Fin n) ℝ)
    (x : Sample n) :
    HasDerivAt (fun t ↦ pairVal P Q t x) (pairDeriv P Q q x) q := by
  have hp := hasDerivAt_liftVal hq P x
  have hq' := conj_path (hasDerivAt_liftVal hq Q x)
  refine (hp.mul hq').congr_deriv ?_
  unfold pairDeriv pairU pairB
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma regular_pairDeriv {s : Set ℝ} (hs : IsCompact s) (hl : ∀ t ∈ s, 1 < t)
    (P Q : MvPolynomial (Fin n) ℝ) : Regular s (pairDeriv P Q) := by
  refine Regular.sum Finset.univ fun i _ ↦ ?_
  have hv := Regular.speed hs hl (fun _ : Fin n ↦ 1) (fun _ ↦ zero_lt_one) i
  have hu := (regular_liftVal hs (pderiv i P)).mul (regular_liftVal hs Q).conj
  have hb := (regular_liftVal hs P).mul (regular_liftVal hs (pderiv i Q)).conj
  exact (hv.mul hu).add (hv.conj.mul hb)

private lemma hasDerivAt_pairMean {q : ℝ} (hq : 1 < q) (P Q : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun t ↦ ∫ x, pairVal P Q t x ∂law n) (∫ x, pairDeriv P Q q x ∂law n) q := by
  obtain ⟨r, hr, hrq⟩ := exists_between hq
  have hs : Set.Icc r (q + 1) ∈ 𝓝 q := Icc_mem_nhds hrq (by linarith)
  have hl : ∀ t ∈ Set.Icc r (q + 1), 1 < t := fun _ ht ↦ hr.trans_le ht.1
  have hg : Regular (Set.Icc r (q + 1)) (pairVal P Q) :=
    (regular_liftVal isCompact_Icc P).mul (regular_liftVal isCompact_Icc Q).conj
  have hd := regular_pairDeriv isCompact_Icc hl P Q
  exact hg.bound.hasDerivAt_integral hd.bound hs hg.2 (hd.continuous (mem_of_mem_nhds hs))
    (fun x t ht ↦ hasDerivAt_pairVal (hl t ht) P Q x)

private lemma liftVal_direction (P : MvPolynomial (Fin n) ℝ) (q : ℝ) (i : Fin n)
    {c : ℝ → Sample n} {t : ℝ} {s : ℂ}
    (hz : ∀ j, HasDerivAt (fun r ↦ unitZ q (c r) j) (if j = i then s else 0) t) :
    HasDerivAt (fun r ↦ liftVal P q (c r)) (liftVal (pderiv i P) q (c t) * s) t := by
  refine (hasDerivAt_eval (MvPolynomial.map Complex.ofRealHom P) (z := fun r ↦ unitZ q (c r))
    (z' := fun j ↦ if j = i then s else 0) hz).congr_deriv ?_
  rw [Finset.sum_eq_single i]
  · simp [liftVal, pderiv_map]
  · intro j _ hji
    simp [hji]
  · simp

private lemma unitZ_fst (q : ℝ) (i : Fin n) (x : Sample n) (j : Fin n) :
    HasDerivAt (fun t ↦ unitZ q (Function.update x.1 i t, x.2) j)
      (if j = i then (major 1 q : ℂ) else 0) (x.1 i) := by
  by_cases h : j = i
  · subst j
    simp only [unitZ, ellipse, Function.update_self, ↓reduceIte]
    simpa only [ofReal_one, mul_one] using!
      (((hasDerivAt_id' (x.1 i)).ofReal_comp.const_mul (major 1 q : ℂ)).add_const
        (I * minor 1 q * x.2 i))
  · simp only [unitZ, Function.update_of_ne h, ite_eq_right h]
    exact hasDerivAt_const _ _

private lemma unitZ_snd (q : ℝ) (i : Fin n) (x : Sample n) (j : Fin n) :
    HasDerivAt (fun t ↦ unitZ q (x.1, Function.update x.2 i t) j)
      (if j = i then I * minor 1 q else 0) (x.2 i) := by
  by_cases h : j = i
  · subst j
    simp only [unitZ, ellipse, Function.update_self, ↓reduceIte]
    simpa only [ofReal_one, mul_one] using!
      (((hasDerivAt_id' (x.2 i)).ofReal_comp.const_mul (I * minor 1 q)).const_add
        (major 1 q * (x.1 i : ℂ)))
  · simp only [unitZ, Function.update_of_ne h, ite_eq_right h]
    exact hasDerivAt_const _ _

private lemma pairVal_fst (P Q : MvPolynomial (Fin n) ℝ) (q : ℝ) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ pairVal P Q q (Function.update x.1 i t, x.2))
      (alongX (major 1 q) (pairU P Q i q x) (pairB P Q i q x)) (x.1 i) := by
  have hp := liftVal_direction P q i (c := fun t ↦ (Function.update x.1 i t, x.2))
    (unitZ_fst q i x)
  have hq := conj_path (liftVal_direction Q q i (c := fun t ↦ (Function.update x.1 i t, x.2))
    (unitZ_fst q i x))
  refine (hp.mul hq).congr_deriv ?_
  simp only [Function.update_eq_self, map_mul, conj_ofReal, alongX, pairU, pairB]
  ring

private lemma pairVal_snd (P Q : MvPolynomial (Fin n) ℝ) (q : ℝ) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ pairVal P Q q (x.1, Function.update x.2 i t))
      (alongY (minor 1 q) (pairU P Q i q x) (pairB P Q i q x)) (x.2 i) := by
  have hp := liftVal_direction P q i (c := fun t ↦ (x.1, Function.update x.2 i t))
    (unitZ_snd q i x)
  have hq := conj_path (liftVal_direction Q q i (c := fun t ↦ (x.1, Function.update x.2 i t))
    (unitZ_snd q i x))
  refine (hp.mul hq).congr_deriv ?_
  simp only [Function.update_eq_self, map_mul, conj_I, conj_ofReal, alongY, pairU, pairB]
  ring

private lemma pairB_fst (P Q : MvPolynomial (Fin n) ℝ) (q : ℝ) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ pairB P Q i q (Function.update x.1 i t, x.2))
      (alongX (major 1 q) (pairT P Q i q x) (pairD P Q i q x)) (x.1 i) :=
  pairVal_fst P (pderiv i Q) q i x

private lemma pairB_snd (P Q : MvPolynomial (Fin n) ℝ) (q : ℝ) (i : Fin n) (x : Sample n) :
    HasDerivAt (fun t ↦ pairB P Q i q (x.1, Function.update x.2 i t))
      (alongY (minor 1 q) (pairT P Q i q x) (pairD P Q i q x)) (x.2 i) :=
  pairVal_snd P (pderiv i Q) q i x

private def pairRem (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) (q : ℝ) (x : Sample n) : ℂ :=
  rotation 1 q * ((x.2 i : ℂ) * alongX (major 1 q) (pairU P Q i q x) (pairB P Q i q x) -
    (x.1 i : ℂ) * alongY (minor 1 q) (pairU P Q i q x) (pairB P Q i q x)) -
    (correction 1 q (x.1 i) (x.2 i) * pairB P Q i q x - pairD P Q i q x)

private lemma integral_pairRem {q : ℝ} (hq : 1 < q) (P Q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    Integrable (pairRem P Q i q) (law n) ∧ (∫ x, pairRem P Q i q x ∂law n) = 0 := by
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hg : Regular ({q} : Set ℝ) (pairVal P Q) :=
    (regular_liftVal hs P).mul (regular_liftVal hs Q).conj
  have hu : Regular ({q} : Set ℝ) (pairU P Q i) :=
    (regular_liftVal hs (pderiv i P)).mul (regular_liftVal hs Q).conj
  have hb : Regular ({q} : Set ℝ) (pairB P Q i) :=
    (regular_liftVal hs P).mul (regular_liftVal hs (pderiv i Q)).conj
  have ht' : Regular ({q} : Set ℝ) (pairT P Q i) :=
    (regular_liftVal hs (pderiv i P)).mul (regular_liftVal hs (pderiv i Q)).conj
  have hd : Regular ({q} : Set ℝ) (pairD P Q i) :=
    (regular_liftVal hs P).mul (regular_liftVal hs (pderiv i (pderiv i Q))).conj
  let a := major 1 q
  let b := minor 1 q
  have hx := Regular.fst (s := ({q} : Set ℝ)) i
  have hy := Regular.snd (s := ({q} : Set ℝ)) i
  have ha := Regular.const (n := n) (s := ({q} : Set ℝ)) (a : ℂ)
  have hc := Regular.const (n := n) (s := ({q} : Set ℝ)) (I * b)
  have hyGx := (hy.mul ((ha.mul hu).add (ha.mul hb))).integrable ht
  have hxGy := (hx.mul ((hc.mul hu).sub (hc.mul hb))).integrable ht
  have hr := integral_rotation i (pairVal P Q q)
    (fun x ↦ alongX a (pairU P Q i q x) (pairB P Q i q x))
    (fun x ↦ alongY b (pairU P Q i q x) (pairB P Q i q x))
    ((hy.mul hg).integrable ht) ((hx.mul hg).integrable ht) hyGx hxGy
    ((hx.mul (hy.mul hg)).integrable ht) (pairVal_fst P Q q i) (pairVal_snd P Q q i)
  have hi := integral_scale i a b (pairB P Q i q)
    (fun x ↦ alongX a (pairT P Q i q x) (pairD P Q i q x))
    (fun x ↦ alongY b (pairT P Q i q x) (pairD P Q i q x))
    (hb.integrable ht) (((ha.mul ht').add (ha.mul hd)).integrable ht)
    (((hc.mul ht').sub (hc.mul hd)).integrable ht)
    ((hx.mul hb).integrable ht) ((hy.mul hb).integrable ht)
    (pairB_fst P Q q i) (pairB_snd P Q q i)
  have hcorr : Integrable (fun x ↦ correction 1 q (x.1 i) (x.2 i) * pairB P Q i q x) (law n) := by
    have hc' := (((hx.mul (Regular.const (2 * (a : ℂ))⁻¹)).add
      (((Regular.const I).mul hy).mul (Regular.const (2 * (b : ℂ))⁻¹))).mul hb).integrable ht
    simpa only [correction, div_eq_mul_inv, a, b] using hc'
  have ha0 : 0 < a := major_pos _ hq.le
  have hb0 : 0 < b := minor_pos zero_lt_one hq
  simp only [recover_bar ha0 hb0] at hi
  have hrot := (hyGx.sub' hxGy).const_mul (rotation 1 q)
  have hdif := hcorr.sub' (hd.integrable ht)
  refine ⟨hrot.sub hdif, ?_⟩
  unfold pairRem alongX alongY
  rw [integral_sub hrot hdif, integral_const_mul, integral_sub hcorr (hd.integrable ht)]
  rw [show (∫ x, correction 1 q (x.1 i) (x.2 i) * pairB P Q i q x ∂law n) =
    ∫ x, pairD P Q i q x ∂law n from hi]
  unfold a b alongX alongY at hr
  unfold law
  rw [hr, mul_zero, sub_self, sub_zero]

private lemma pair_scale_eq {q : ℝ} (hq : 1 < q) (P : MvPolynomial (Fin n) ℝ)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : WienerChaos m Q) (x : Sample n) :
    (q : ℂ) * pairDeriv P Q q x - (m : ℂ) * pairVal P Q q x =
      ∑ i, pairRem P Q i q x := by
  have heig : ∑ i, (unitZ q x i * liftVal (pderiv i Q) q x -
      liftVal (pderiv i (pderiv i Q)) q x) = (m : ℂ) * liftVal Q q x := by
    have h := congrArg (fun R ↦ eval (unitZ q x) (MvPolynomial.map Complex.ofRealHom R))
      (neg_eq_iff_eq_neg.mpr hQ.eig)
    simpa only [ouL_apply, ← Finset.sum_neg_distrib, neg_sub, map_sum, map_sub, map_mul,
      map_X, eval_X, map_natCast, liftVal] using h
  have hconj := congrArg (conj : ℂ → ℂ) heig
  simp only [map_sum, map_sub, map_mul, map_natCast] at hconj
  have hsum : (m : ℂ) * pairVal P Q q x =
      ∑ i, (conj (unitZ q x i) * pairB P Q i q x - pairD P Q i q x) := by
    unfold pairVal pairB pairD
    rw [← mul_left_comm (liftVal P q x), ← hconj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  unfold pairDeriv
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := split_speed zero_lt_one hq (x.1 i) (x.2 i) (pairU P Q i q x) (pairB P Q i q x)
  simp only [Nat.cast_one, one_mul] at hs
  change (q : ℂ) * (speed 1 q (x.1 i) (x.2 i) * pairU P Q i q x +
    conj (speed 1 q (x.1 i) (x.2 i)) * pairB P Q i q x) - _ = _
  rw [hs]
  unfold pairRem unitZ
  ring

private lemma pair_mean_ode {q : ℝ} (hq : 1 < q) (P : MvPolynomial (Fin n) ℝ)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : WienerChaos m Q) :
    (q : ℂ) * (∫ x, pairDeriv P Q q x ∂law n) - (m : ℂ) * (∫ x, pairVal P Q q x ∂law n) = 0 := by
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have hl : ∀ t ∈ ({q} : Set ℝ), 1 < t := by simpa
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have hp := ((regular_pairDeriv hs hl P Q).integrable ht).const_mul (q : ℂ)
  have hg : Integrable (fun x ↦ (m : ℂ) * pairVal P Q q x) (law n) :=
    (((regular_liftVal hs P).mul (regular_liftVal hs Q).conj).integrable ht).const_mul (m : ℂ)
  have hi (i : Fin n) := (integral_pairRem hq P Q i).1
  have hz : (∫ x, ∑ i, pairRem P Q i q x ∂law n) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    exact Finset.sum_eq_zero fun i _ ↦ (integral_pairRem hq P Q i).2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hp hg, ← hz]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ pair_scale_eq hq P hQ x)

private lemma hasDerivAt_scaled_pair {q : ℝ} (hq : 1 < q) (P : MvPolynomial (Fin n) ℝ)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : WienerChaos m Q) :
    HasDerivAt (fun t : ℝ ↦ (∫ x, pairVal P Q t x ∂law n) / (t : ℂ) ^ m) 0 q := by
  have hp : 0 < q := by linarith
  have hq_c : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hm := hasDerivAt_pairMean hq P Q
  have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ m) ((m : ℂ) * (q : ℂ) ^ (m - 1)) q := by
    simpa using (hasDerivAt_pow m q).ofReal_comp
  refine (hm.div hpow (pow_ne_zero m hq_c)).congr_deriv ?_
  have hode := sub_eq_zero.mp (pair_mean_ode hq P hQ)
  cases m with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul, pow_zero, mul_one, mul_zero, sub_zero,
      one_pow, div_one] at hode ⊢
    exact (mul_eq_zero.mp hode).resolve_left hq_c
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [div_eq_zero_iff]
    left
    linear_combination (q : ℂ) ^ k * hode

/-- Along the elliptic complex Gaussian flow `Z_q` (`q ≥ 1`), pairing any real polynomial `P`
against the conjugate of an order-`m` Wiener chaos `Q` scales by `q^m`. -/
theorem elliptic_inner_eq {q : ℝ} (hq : 1 ≤ q) (P : MvPolynomial (Fin n) ℝ)
    {Q : MvPolynomial (Fin n) ℝ} (hQ : WienerChaos m Q) :
    (∫ x, liftVal P q x * conj (liftVal Q q x) ∂law n) =
      ((q ^ m * ∫ x, eval x P * eval x Q ∂stdGaussian n : ℝ) : ℂ) := by
  let S : ℝ → ℂ := fun t ↦ (∫ x, pairVal P Q t x ∂law n) / (t : ℂ) ^ m
  have hS1 : S 1 = ((∫ x, eval x P * eval x Q ∂stdGaussian n : ℝ) : ℂ) := by
    have hz (x : Sample n) : unitZ 1 x = fun i ↦ (x.1 i : ℂ) := by
      funext i; exact ellipse_one _ _ _
    have hval (R : MvPolynomial (Fin n) ℝ) (x : Sample n) :
        liftVal R 1 x = (eval x.1 R : ℂ) := by
      change eval (unitZ 1 x) (MvPolynomial.map Complex.ofRealHom R) = _
      rw [hz, eval_map]
      exact (eval₂_comp ofRealHom x.1 R).symm
    have hpv (x : Sample n) : pairVal P Q 1 x = ((eval x.1 P * eval x.1 Q : ℝ) : ℂ) := by
      simp [pairVal, hval]
    simp only [S, ofReal_one, one_pow, div_one, hpv, integral_complex_ofReal]
    congr 1
    rw [law, integral_fun_fst (fun x : Fin n → ℝ ↦ eval x P * eval x Q), probReal_univ, one_smul]
  change (∫ x, pairVal P Q q x ∂law n) = _
  rcases hq.eq_or_lt with rfl | hq'
  · simpa only [S, ofReal_one, one_pow, div_one, one_mul] using hS1
  have hlim1 : Tendsto S (𝓝[>] 1) (𝓝 (S 1)) := by
    have hg : Regular (Set.Icc 1 2) (pairVal P Q) :=
      (regular_liftVal isCompact_Icc P).mul (regular_liftVal isCompact_Icc Q).conj
    have hmem : ∀ᶠ t in 𝓝[>] (1 : ℝ), t ∈ Set.Icc (1 : ℝ) 2 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with t ht ht'
      exact ⟨le_of_lt ht, le_of_lt ht'⟩
    have hint : Tendsto (fun t ↦ ∫ x, pairVal P Q t x ∂law n) (𝓝[>] 1)
        (𝓝 (∫ x, pairVal P Q 1 x ∂law n)) := by
      refine hg.bound.tendsto_integral hmem hg.2 fun x ↦ ?_
      have hc (R : MvPolynomial (Fin n) ℝ) : Continuous (fun t ↦ liftVal R t x) :=
        (MvPolynomial.continuous_eval _).comp (continuous_pi fun i ↦ by
          unfold unitZ ellipse major minor; fun_prop)
      exact ((hc P).mul (continuous_conj.comp (hc Q))).continuousAt.continuousWithinAt
    have hden : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ m) (𝓝[>] 1) (𝓝 ((1 : ℂ) ^ m)) :=
      ((continuous_ofReal.pow m).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact hint.div hden (by simp)
  have hconst_pt : ∀ r, 1 < r → r < q → S r = S q := by
    intro r hr1 hrq
    have hre : (S q).re - (S r).re = 0 := by
      have hd : ∀ t, 1 < t → HasDerivAt (fun u ↦ (S u).re) 0 t := fun t ht ↦
        reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_scaled_pair ht P hQ)
      have hc : ContinuousOn (fun u ↦ (S u).re) (Set.Icc r q) := fun t ht ↦
        (hd t (hr1.trans_le ht.1)).continuousAt.continuousWithinAt
      obtain ⟨c, _, hmv⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (S u).re) (fun _ ↦ 0)
        hrq hc (fun t ht ↦ hd t (hr1.trans ht.1))
      exact (div_eq_zero_iff.mp hmv.symm).resolve_right (sub_ne_zero.mpr hrq.ne')
    have him : (S q).im - (S r).im = 0 := by
      have hd : ∀ t, 1 < t → HasDerivAt (fun u ↦ (S u).im) 0 t := fun t ht ↦
        imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_scaled_pair ht P hQ)
      have hc : ContinuousOn (fun u ↦ (S u).im) (Set.Icc r q) := fun t ht ↦
        (hd t (hr1.trans_le ht.1)).continuousAt.continuousWithinAt
      obtain ⟨c, _, hmv⟩ := exists_hasDerivAt_eq_slope (fun u ↦ (S u).im) (fun _ ↦ 0)
        hrq hc (fun t ht ↦ hd t (hr1.trans ht.1))
      exact (div_eq_zero_iff.mp hmv.symm).resolve_right (sub_ne_zero.mpr hrq.ne')
    exact Complex.ext (sub_eq_zero.mp hre).symm (sub_eq_zero.mp him).symm
  have hlim2 : Tendsto S (𝓝[>] 1) (𝓝 (S q)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq')]
      with r hr1 hrq
    exact (hconst_pt r hr1 hrq).symm
  have heq : S q = S 1 := tendsto_nhds_unique hlim2 hlim1
  have hq0 : (q : ℂ) ^ m ≠ 0 := pow_ne_zero m (ofReal_ne_zero.mpr (zero_lt_one.trans hq').ne')
  have hmul : ∫ x, pairVal P Q q x ∂law n = (q : ℂ) ^ m * S 1 :=
    (div_eq_iff hq0).mp heq |>.trans (mul_comm _ _)
  rw [hmul, hS1]
  push_cast
  rfl

/-- Exact `L²` norm scaling of a homogeneous real Wiener chaos along the elliptic flow. -/
theorem elliptic_norm_sq_eq {q : ℝ} (hq : 1 ≤ q) {M : MvPolynomial (Fin n) ℝ}
    (hM : WienerChaos m M) :
    (∫ x, ‖liftVal M q x‖ ^ 2 ∂law n) = q ^ m * ∫ x, eval x M ^ 2 ∂stdGaussian n := by
  have h := congrArg Complex.re (elliptic_inner_eq hq M hM)
  have hnorm (x : Sample n) : (liftVal M q x * conj (liftVal M q x)).re = ‖liftVal M q x‖ ^ 2 := by
    rw [mul_conj, normSq_eq_norm_sq, ofReal_re]
  have hint : Integrable (fun x ↦ liftVal M q x * conj (liftVal M q x)) (law n) :=
    ((regular_liftVal isCompact_singleton M).mul
      (regular_liftVal isCompact_singleton M).conj).integrable (Set.mem_singleton q)
  simp_rw [← hnorm]
  rw [show (∫ x, (liftVal M q x * conj (liftVal M q x)).re ∂law n) =
    (∫ x, liftVal M q x * conj (liftVal M q x) ∂law n).re from integral_re hint]
  simpa only [ofReal_re, sq] using h

/-- Exact `L²` norm scaling of an embedded real Wiener chaos `oldVars n M` on the fresh-variable
sample space `law (n + 1)`. -/
theorem fresh_liftVal_norm_sq {F M : MvPolynomial (Fin n) ℝ} (hF : WienerChaos d F)
    (hd : 0 < d) {ε : ℝ} (he : 0 < ε) {q : ℝ} (hq : 1 ≤ q) (hM : WienerChaos m M) :
    (∫ z, ‖(freshFlow hF hd he).val (oldVars n M) q z‖ ^ 2 ∂law (n + 1)) =
      q ^ m * ∫ x, eval x M ^ 2 ∂stdGaussian n := by
  let f := freshFlow hF hd he
  have hval (p : Sample n × ℝ × ℝ) :
      f.val (oldVars n M) q (prepend p) = liftVal M q p.1 := by
    change eval _ (rename Fin.succ (MvPolynomial.map Complex.ofRealHom M)) = _
    rw [eval_rename]
    have hz : f.Z q (prepend p) ∘ Fin.succ = unitZ q p.1 := by
      funext i
      simp [Flow.Z, f, freshFlow, freshWeight, prepend, unitZ]
    rw [hz]
    rfl
  rw [← integral_comp_prepend (fun z ↦ ‖f.val (oldVars n M) q z‖ ^ 2)]
  simp_rw [hval]
  rw [integral_fun_fst (fun x : Sample n ↦ ‖liftVal M q x‖ ^ 2), probReal_univ, one_smul]
  exact elliptic_norm_sq_eq hq hM

end Chaos.Core.Entropy
