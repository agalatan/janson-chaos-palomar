module

public import Chaos.Core.MomentCountable

@[expose] public section

/-!
# Closed Hermite submodule and coordinate variance floor on countable Wiener chaos

Finite-prefix Hermite products lift coherently as the prefix length grows by padding
multi-indices with zeros (`He₀ = 1`). Consequently `countableWienerChaos X hX d` is a
closed `ℝ`-linear subspace of `L²(μ)` coinciding with the `L²`-closed linear span of all
multivariate Hermite products of total degree `d` in the countable Gaussian sequence `X`.

Every nonzero element `f` of a positive-order countable chaos has a nonzero inner product
with at least one Hermite basis product `H_α` (`∑ αᵢ = d`), hence at least one coordinate
`k` with `α_k ≥ 1` carries strictly positive quadratic correlation `E[f² (X_k² - 1)] > 0`.

Agent-ID: gemini-fc45 · #1430
-/

open MeasureTheory MvPolynomial Filter
open ProbabilityTheory hiding stdGaussian
open scoped Topology

noncomputable section
namespace Chaos.Core

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Zero-pad a multi-index from `Fin n₁` to `Fin n₂` when `n₁ ≤ n₂`. -/
def extendAlpha {n₁ n₂ : ℕ} (_ : n₁ ≤ n₂) (α : Fin n₁ → ℕ) (j : Fin n₂) : ℕ :=
  if hj : j.val < n₁ then α ⟨j.val, hj⟩ else 0

private lemma extendAlpha_castLE {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (α : Fin n₁ → ℕ) (i : Fin n₁) :
    extendAlpha h α (Fin.castLE h i) = α i := by
  simp [extendAlpha, i.isLt]

private lemma sum_extendAlpha {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (α : Fin n₁ → ℕ) :
    (∑ j : Fin n₂, extendAlpha h α j) = ∑ i : Fin n₁, α i := by
  let emb : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb h
  have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin n₂)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ extendAlpha_castLE h α i
  · intro j _ hj
    have hnot : ¬ j.val < n₁ := fun hlt ↦
      hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [extendAlpha, hnot]

private lemma eval_hermiteProduct_extendAlpha {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (α : Fin n₁ → ℕ)
    (x : Fin n₂ → ℝ) :
    eval x (hermiteProduct (extendAlpha h α)) =
      eval (fun i : Fin n₁ ↦ x (Fin.castLE h i)) (hermiteProduct α) := by
  rw [eval_hermiteProduct, eval_hermiteProduct]
  let emb : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb h
  have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin n₂)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change ((Polynomial.hermite (extendAlpha h α (Fin.castLE h i))).map
      (Int.castRingHom ℝ)).eval (x (Fin.castLE h i)) = _
    rw [extendAlpha_castLE]
  · intro j _ hj
    have hnot : ¬ j.val < n₁ := fun hlt ↦
      hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [extendAlpha, hnot, Polynomial.hermite_zero]

section prefix_lift

variable {X : ℕ → Ω → ℝ}
  {hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n)}

private lemma comp_smul_eq (n : ℕ) (c : ℝ) (f : Lp ℝ 2 (stdGaussian n)) :
    Lp.compMeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) (hX n) (c • f) =
      c • Lp.compMeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) (hX n) f :=
  (Lp.compMeasurePreservingₗ ℝ (fun ω (i : Fin n) ↦ X i.val ω) (hX n)).map_smul c f

private lemma comp_hermiteMultiLp_extendAlpha {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (α : Fin n₁ → ℕ) :
    Lp.compMeasurePreserving (fun ω (j : Fin n₂) ↦ X j.val ω) (hX n₂)
      (hermiteMultiLp (extendAlpha h α)) =
    Lp.compMeasurePreserving (fun ω (i : Fin n₁) ↦ X i.val ω) (hX n₁)
      (hermiteMultiLp α) := by
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving (hermiteMultiLp (extendAlpha h α)) (hX n₂)
  have h₂ := Lp.coeFn_compMeasurePreserving (hermiteMultiLp α) (hX n₁)
  have hc₁ : (hermiteMultiLp (extendAlpha h α) : (Fin n₂ → ℝ) → ℝ) =ᵐ[stdGaussian n₂]
      fun x ↦ eval x (hermiteProduct (extendAlpha h α)) := MemLp.coeFn_toLp _
  have hc₂ : (hermiteMultiLp α : (Fin n₁ → ℝ) → ℝ) =ᵐ[stdGaussian n₁]
      fun x ↦ eval x (hermiteProduct α) := MemLp.coeFn_toLp _
  have hp₁ := (hX n₂).quasiMeasurePreserving.ae_eq_comp hc₁
  have hp₂ := (hX n₁).quasiMeasurePreserving.ae_eq_comp hc₂
  filter_upwards [h₁, h₂, hp₁, hp₂] with ω a₁ a₂ b₁ b₂
  rw [a₁, a₂]
  dsimp [Function.comp_def] at b₁ b₂ ⊢
  rw [b₁, b₂, eval_hermiteProduct_extendAlpha]
  rfl

/-- Every element of a finite-prefix chaos lifts to any longer prefix with the same pullback. -/
theorem exists_wienerChaos_lift {n₁ n₂ d : ℕ} (h : n₁ ≤ n₂)
    {f : Lp ℝ 2 (stdGaussian n₁)} (hf : f ∈ wienerChaos n₁ d) :
    ∃ f' : Lp ℝ 2 (stdGaussian n₂), f' ∈ wienerChaos n₂ d ∧
      Lp.compMeasurePreserving (fun ω (j : Fin n₂) ↦ X j.val ω) (hX n₂) f' =
        Lp.compMeasurePreserving (fun ω (i : Fin n₁) ↦ X i.val ω) (hX n₁) f := by
  classical
  let S₁ : Set (Lp ℝ 2 (stdGaussian n₁)) :=
    {g | ∃ α : Fin n₁ → ℕ, (∑ i, α i) = d ∧ g = hermiteMultiLp α}
  have hs : S₁.Finite := by
    refine (Set.finite_range (fun b : Fin n₁ → Fin (d + 1) ↦
      hermiteMultiLp (fun i ↦ (b i).val))).subset ?_
    rintro g ⟨α, hα, rfl⟩
    refine ⟨fun i ↦ ⟨α i, Nat.lt_succ_of_le ?_⟩, rfl⟩
    rw [← hα]
    exact Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have : FiniteDimensional ℝ (Submodule.span ℝ S₁) := FiniteDimensional.span_of_finite ℝ hs
  change f ∈ (Submodule.span ℝ S₁).topologicalClosure at hf
  rw [(Submodule.span ℝ S₁).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq] at hf
  refine Submodule.span_induction
    (p := fun (g : Lp ℝ 2 (stdGaussian n₁)) _ ↦ ∃ f' : Lp ℝ 2 (stdGaussian n₂),
      f' ∈ wienerChaos n₂ d ∧
      Lp.compMeasurePreserving _ (hX n₂) f' = Lp.compMeasurePreserving _ (hX n₁) g)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    refine ⟨hermiteMultiLp (extendAlpha h α), ?_, comp_hermiteMultiLp_extendAlpha h α⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact ⟨extendAlpha h α, (sum_extendAlpha h α).trans hα, rfl⟩
  · exact ⟨0, (wienerChaos n₂ d).zero_mem, by simp⟩
  · rintro g₁ g₂ _ _ ⟨f₁, hf₁, he₁⟩ ⟨f₂, hf₂, he₂⟩
    refine ⟨f₁ + f₂, (wienerChaos n₂ d).add_mem hf₁ hf₂, ?_⟩
    rw [map_add, map_add, he₁, he₂]
  · rintro c g _ ⟨f', hf', he⟩
    refine ⟨c • f', (wienerChaos n₂ d).smul_mem c hf', ?_⟩
    rw [comp_smul_eq, comp_smul_eq, he]

/-- The unclosed union of finite-prefix chaoses is already an `ℝ`-submodule of `L²(μ)`. -/
def countablePreChaos (X : ℕ → Ω → ℝ)
    (hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n))
    (d : ℕ) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {g | ∃ n : ℕ, ∃ f : Lp ℝ 2 (stdGaussian n),
    f ∈ wienerChaos n d ∧ Lp.compMeasurePreserving _ (hX n) f = g}
  zero_mem' := ⟨0, 0, (wienerChaos 0 d).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, f₁, hf₁, rfl⟩ ⟨n₂, f₂, hf₂, rfl⟩
    obtain ⟨f₁', hf₁', he₁⟩ := exists_wienerChaos_lift (hX := hX) (Nat.le_max_left n₁ n₂) hf₁
    obtain ⟨f₂', hf₂', he₂⟩ := exists_wienerChaos_lift (hX := hX) (Nat.le_max_right n₁ n₂) hf₂
    refine ⟨max n₁ n₂, f₁' + f₂', (wienerChaos _ d).add_mem hf₁' hf₂', ?_⟩
    rw [map_add, he₁, he₂]
  smul_mem' := by
    rintro c _ ⟨n, f, hf, rfl⟩
    exact ⟨n, c • f, (wienerChaos n d).smul_mem c hf, comp_smul_eq n c f⟩

/-- The order-`d` countable Wiener chaos as a closed `ℝ`-submodule of `L²(μ)`. -/
def countableChaosSubmodule (X : ℕ → Ω → ℝ)
    (hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n))
    (d : ℕ) : Submodule ℝ (Lp ℝ 2 μ) :=
  (countablePreChaos X hX d).topologicalClosure

@[simp]
theorem coe_countableChaosSubmodule (d : ℕ) :
    (countableChaosSubmodule X hX d : Set (Lp ℝ 2 μ)) = countableWienerChaos X hX d := rfl

@[simp]
theorem mem_countableChaosSubmodule_iff {d : ℕ} {f : Lp ℝ 2 μ} :
    f ∈ countableChaosSubmodule X hX d ↔ f ∈ countableWienerChaos X hX d := Iff.rfl

/-- `countableChaosSubmodule X hX d` coincides with the `L²`-closed linear span of all
multivariate Hermite products of total degree `d` in the countable sequence `X`. -/
theorem countableChaosSubmodule_eq_hermiteClosure (d : ℕ) :
    countableChaosSubmodule X hX d =
      (Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ n : ℕ, ∃ α : Fin n → ℕ,
        (∑ i, α i) = d ∧
          Lp.compMeasurePreserving _ (hX n) (hermiteMultiLp α) = g}).topologicalClosure := by
  let H := Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ n : ℕ, ∃ α : Fin n → ℕ,
    (∑ i, α i) = d ∧ Lp.compMeasurePreserving _ (hX n) (hermiteMultiLp α) = g}
  apply SetLike.ext'
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ H.isClosed_topologicalClosure
    rintro _ ⟨n, f, hf, rfl⟩
    let Tₗ : Lp ℝ 2 (stdGaussian n) →ₗ[ℝ] Lp ℝ 2 μ :=
      Lp.compMeasurePreservingₗ ℝ (fun ω (i : Fin n) ↦ X i.val ω) (hX n)
    have hT_cont : Continuous Tₗ := by
      refine (isometry_iff_dist_eq.mpr fun a b ↦ ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact Lp.norm_compMeasurePreserving (a - b) (hX n)
    have hsub : (wienerChaos n d : Set (Lp ℝ 2 (stdGaussian n))) ⊆
        Tₗ ⁻¹' (H.topologicalClosure : Set (Lp ℝ 2 μ)) := by
      refine closure_minimal ?_ (H.isClosed_topologicalClosure.preimage hT_cont)
      let K_pre : Submodule ℝ (Lp ℝ 2 (stdGaussian n)) := H.topologicalClosure.comap Tₗ
      show ((Submodule.span ℝ _ : Submodule ℝ (Lp ℝ 2 (stdGaussian n))) :
          Set (Lp ℝ 2 (stdGaussian n))) ⊆ (K_pre : Set (Lp ℝ 2 (stdGaussian n)))
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨α, hα, rfl⟩
      exact Submodule.le_topologicalClosure H (Submodule.subset_span ⟨n, α, hα, rfl⟩)
    exact hsub hf
  · refine closure_mono ?_
    change (H : Set (Lp ℝ 2 μ)) ⊆ (countablePreChaos X hX d : Set (Lp ℝ 2 μ))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, α, hα, rfl⟩
    refine ⟨n, hermiteMultiLp α, ?_, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, hα, rfl⟩)

theorem countableWienerChaos_zero_mem (d : ℕ) :
    (0 : Lp ℝ 2 μ) ∈ countableWienerChaos X hX d :=
  (countableChaosSubmodule X hX d).zero_mem

theorem countableWienerChaos_add_mem {d : ℕ} {f g : Lp ℝ 2 μ}
    (hf : f ∈ countableWienerChaos X hX d) (hg : g ∈ countableWienerChaos X hX d) :
    f + g ∈ countableWienerChaos X hX d :=
  (countableChaosSubmodule X hX d).add_mem hf hg

theorem countableWienerChaos_sub_mem {d : ℕ} {f g : Lp ℝ 2 μ}
    (hf : f ∈ countableWienerChaos X hX d) (hg : g ∈ countableWienerChaos X hX d) :
    f - g ∈ countableWienerChaos X hX d :=
  (countableChaosSubmodule X hX d).sub_mem hf hg

theorem countableWienerChaos_smul_mem {d : ℕ} (c : ℝ) {f : Lp ℝ 2 μ}
    (hf : f ∈ countableWienerChaos X hX d) :
    c • f ∈ countableWienerChaos X hX d :=
  (countableChaosSubmodule X hX d).smul_mem c hf

theorem countableWienerChaos_sum_mem {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → Lp ℝ 2 μ}
    (hf : ∀ i ∈ s, f i ∈ countableWienerChaos X hX d) :
    (∑ i ∈ s, f i) ∈ countableWienerChaos X hX d :=
  (countableChaosSubmodule X hX d).sum_mem hf

/-- A nonzero element of `countableWienerChaos X hX d` pairs nontrivially with at least one
multivariate Hermite basis product of total degree `d`. -/
theorem exists_hermite_inner_ne_zero {d : ℕ} {f : Lp ℝ 2 μ}
    (hf : f ∈ countableWienerChaos X hX d) (hne : f ≠ 0) :
    ∃ (n : ℕ) (α : Fin n → ℕ), (∑ i, α i) = d ∧
      inner ℝ f (Lp.compMeasurePreserving _ (hX n) (hermiteMultiLp α)) ≠ 0 := by
  by_contra! hall
  let H := Submodule.span ℝ {g : Lp ℝ 2 μ | ∃ n : ℕ, ∃ α : Fin n → ℕ,
    (∑ i, α i) = d ∧ Lp.compMeasurePreserving _ (hX n) (hermiteMultiLp α) = g}
  have hmem : f ∈ (H.topologicalClosure : Set (Lp ℝ 2 μ)) := by
    rw [← countableChaosSubmodule_eq_hermiteClosure]
    exact hf
  have horth : (H.topologicalClosure : Set (Lp ℝ 2 μ)) ⊆ {g : Lp ℝ 2 μ | inner ℝ f g = 0} := by
    refine closure_minimal ?_
      (isClosed_eq ((continuous_const (y := f)).inner continuous_id) continuous_const)
    let K : Submodule ℝ (Lp ℝ 2 μ) :=
      { carrier := {g : Lp ℝ 2 μ | inner ℝ f g = 0}
        zero_mem' := inner_zero_right f
        add_mem' := fun {a b} ha hb ↦ by
          change inner ℝ f a = 0 at ha
          change inner ℝ f b = 0 at hb
          change inner ℝ f (a + b) = 0
          rw [inner_add_right, ha, hb, add_zero]
        smul_mem' := fun c {a} ha ↦ by
          change inner ℝ f a = 0 at ha
          change inner ℝ f (c • a) = 0
          rw [inner_smul_right, ha, mul_zero] }
    change (H : Set (Lp ℝ 2 μ)) ⊆ (K : Set (Lp ℝ 2 μ))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, α, hα, rfl⟩
    exact hall n α hα
  exact hne (inner_self_eq_zero.mp (horth hmem))

end prefix_lift

section polynomial_identities

variable {N d : ℕ}

/-- Pairing the square of an order-`d` chaos polynomial with `Xᵢ² - 1` recovers twice the
`L²` energy of its `i`-th partial derivative. -/
theorem gaussE_sq_mul_hermite2 {P : MvPolynomial (Fin N) ℝ} (hd : 0 < d) (hP : WienerChaos d P)
    (i : Fin N) :
    gaussE N (P ^ 2 * (X i ^ 2 - 1)) = 2 * gaussE N (pderiv i P ^ 2) := by
  have hE := gaussE_isGaussianExpectation N
  have h1 : gaussE N (X i * (X i * P ^ 2)) = gaussE N (pderiv i (X i * P ^ 2)) :=
    hE.ibp i (X i * P ^ 2)
  have hd1 : pderiv i (X i * P ^ 2) = P ^ 2 + C 2 * (X i * (P * pderiv i P)) := by
    rw [pderiv_mul, pderiv_X_self, sq, pderiv_mul, map_ofNat]
    ring
  rw [hd1, map_add, C_mul_apply] at h1
  have h2 : gaussE N (X i * (P * pderiv i P)) = gaussE N (pderiv i (P * pderiv i P)) :=
    hE.ibp i (P * pderiv i P)
  have hd2 : pderiv i (P * pderiv i P) = pderiv i P ^ 2 + P * pderiv i (pderiv i P) := by
    rw [pderiv_mul, sq]
  rw [hd2, map_add] at h2
  have horth : gaussE N (P * pderiv i (pderiv i P)) = 0 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2'
    · have hc := eq_C_of_totalDegree_eq_zero (Nat.eq_zero_of_le_zero (hP.pderiv i).deg)
      rw [hc, pderiv_C, mul_zero, map_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
      have hk : WienerChaos k (pderiv i (pderiv i P)) := (hP.pderiv i).pderiv i
      refine hE.ortho_eigen (a := -((k + 2 : ℕ) : ℝ)) (b := -(k : ℝ))
        (by push_cast; linarith) ?_ ?_
      · rw [map_neg, map_natCast, neg_mul]; exact hP.eig
      · rw [map_neg, map_natCast, neg_mul]; exact hk.eig
  have hrew : P ^ 2 * (X i ^ 2 - 1) = X i * (X i * P ^ 2) - P ^ 2 := by ring
  rw [hrew, map_sub]
  linarith

private lemma pderiv_self_hermite (i : Fin N) (m : ℕ) :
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
      push_cast
      simp only [map_add, map_one, map_ofNat]
      ring
    rw [hcast]
    linear_combination C ((k + 1 : ℕ) : ℝ) * hrec

private lemma pderiv_ne_hermite {i j : Fin N} (hij : i ≠ j) :
    ∀ m : ℕ, pderiv j (hermiteFactor i m) = 0
  | 0 => by simp [hermiteFactor]
  | 1 => by simp [hermiteFactor, pderiv_X_of_ne hij]
  | k + 2 => by
    have hstep : hermiteFactor i (k + 2) =
        X i * hermiteFactor i (k + 1) - C ((k + 1 : ℕ) : ℝ) * hermiteFactor i k := by
      change X i * hermiteFactor i (k + 1) - pderiv i (hermiteFactor i (k + 1)) = _
      rw [pderiv_self_hermite]
    rw [hstep, map_sub, pderiv_mul, pderiv_X_of_ne hij, pderiv_C_mul,
      pderiv_ne_hermite hij (k + 1), pderiv_ne_hermite hij k]
    simp

private lemma pderiv_erase_hermite (α : Fin N → ℕ) (i : Fin N) :
    pderiv i (∏ j ∈ Finset.univ.erase i, hermiteFactor j (α j)) = 0 := by
  suffices ∀ u : Finset (Fin N), i ∉ u → pderiv i (∏ j ∈ u, hermiteFactor j (α j)) = 0 from
    this (Finset.univ.erase i) (fun h ↦ (Finset.mem_erase.mp h).1 rfl)
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | insert k v hkv ih =>
    intro hiu
    have hki : k ≠ i := fun h ↦ hiu (h ▸ Finset.mem_insert_self k v)
    have hiv : i ∉ v := fun h ↦ hiu (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hkv, pderiv_mul, pderiv_ne_hermite hki, ih hiv]
    simp

private lemma pderiv_hermiteProduct_succ (α : Fin N → ℕ) (i : Fin N) (m : ℕ)
    (hm : α i = m + 1) :
    pderiv i (hermiteProduct α) =
      C ((m + 1 : ℕ) : ℝ) * hermiteProduct (Function.update α i m) := by
  have hsplit1 := (Finset.mul_prod_erase Finset.univ
    (fun j ↦ hermiteFactor j (α j)) (Finset.mem_univ i)).symm
  have hsplit2 := (Finset.mul_prod_erase Finset.univ
    (fun j ↦ hermiteFactor j (Function.update α i m j)) (Finset.mem_univ i)).symm
  have hrest : (∏ j ∈ Finset.univ.erase i, hermiteFactor j (Function.update α i m j)) =
      ∏ j ∈ Finset.univ.erase i, hermiteFactor j (α j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change pderiv i (∏ j, hermiteFactor j (α j)) =
    C ((m + 1 : ℕ) : ℝ) * ∏ j, hermiteFactor j (Function.update α i m j)
  rw [hsplit1, hsplit2, Function.update_self, hrest, hm, pderiv_mul,
    pderiv_self_hermite, pderiv_erase_hermite, mul_zero, add_zero, mul_assoc]

private lemma hermiteFactor_ode (i : Fin N) :
    ∀ m : ℕ, X i * pderiv i (hermiteFactor i m) - pderiv i (pderiv i (hermiteFactor i m)) =
      C (m : ℝ) * hermiteFactor i m
  | 0 => by simp [hermiteFactor]
  | m + 1 => by
    rw [pderiv_self_hermite, pderiv_C_mul]
    have hdef : hermiteFactor i (m + 1) =
        X i * hermiteFactor i m - pderiv i (hermiteFactor i m) := rfl
    rw [hdef]
    ring

private lemma hermiteProduct_ode (α : Fin N → ℕ) (i : Fin N) :
    X i * pderiv i (hermiteProduct α) - pderiv i (pderiv i (hermiteProduct α)) =
      C (α i : ℝ) * hermiteProduct α := by
  let R := ∏ j ∈ Finset.univ.erase i, hermiteFactor j (α j)
  have hR : pderiv i R = 0 := pderiv_erase_hermite α i
  have hsplit : hermiteProduct α = hermiteFactor i (α i) * R :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ hermiteFactor j (α j)) (Finset.mem_univ i)).symm
  have hp1 : pderiv i (hermiteProduct α) = pderiv i (hermiteFactor i (α i)) * R := by
    rw [hsplit, pderiv_mul, hR, mul_zero, add_zero]
  have hp2 : pderiv i (pderiv i (hermiteProduct α)) =
      pderiv i (pderiv i (hermiteFactor i (α i))) * R := by
    rw [hp1, pderiv_mul, hR, mul_zero, add_zero]
  rw [hp2, hp1, hsplit, ← mul_assoc, ← sub_mul, hermiteFactor_ode, mul_assoc]

private lemma gaussE_pderiv_hermiteProduct (P : MvPolynomial (Fin N) ℝ) (α : Fin N → ℕ)
    (i : Fin N) :
    gaussE N (pderiv i P * pderiv i (hermiteProduct α)) =
      (α i : ℝ) * gaussE N (P * hermiteProduct α) := by
  have hE := gaussE_isGaussianExpectation N
  have hibp := hE.ibp i (P * pderiv i (hermiteProduct α))
  rw [pderiv_mul, map_add] at hibp
  have hrew : X i * (P * pderiv i (hermiteProduct α)) - P * pderiv i (pderiv i (hermiteProduct α)) =
      P * (X i * pderiv i (hermiteProduct α) - pderiv i (pderiv i (hermiteProduct α))) := by ring
  have hdiff : gaussE N (pderiv i P * pderiv i (hermiteProduct α)) =
      gaussE N (P * (X i * pderiv i (hermiteProduct α) -
        pderiv i (pderiv i (hermiteProduct α)))) := by
    rw [← hrew, map_sub]
    linarith
  rw [hdiff, hermiteProduct_ode, show P * (C (α i : ℝ) * hermiteProduct α) =
    C (α i : ℝ) * (P * hermiteProduct α) by ring, C_mul_apply]

private lemma hermite_int_natDegree_and_coeff :
    ∀ m : ℕ, (Polynomial.hermite m).natDegree ≤ m ∧ (Polynomial.hermite m).coeff m = 1
  | 0 => by simp [Polynomial.hermite_zero]
  | m + 1 => by
    obtain ⟨hdeg, hcoeff⟩ := hermite_int_natDegree_and_coeff m
    rw [Polynomial.hermite_succ]
    have hd_deg : (Polynomial.derivative (Polynomial.hermite m)).natDegree ≤ m :=
      (Polynomial.natDegree_derivative_le _).trans
        ((Nat.sub_le_sub_right hdeg 1).trans (Nat.sub_le m 1))
    have hX_deg : (Polynomial.X * Polynomial.hermite m).natDegree ≤ m + 1 := by
      by_cases h0 : Polynomial.hermite m = 0
      · simp [h0]
      · rw [Polynomial.natDegree_X_mul h0]
        omega
    refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le hX_deg (hd_deg.trans (Nat.le_succ m))),
      ?_⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, hcoeff, Polynomial.coeff_derivative]
    have hhi : (Polynomial.hermite m).coeff (m + 1 + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hhi]

private lemma hermiteProduct_ne_zero (β : Fin N → ℕ) : hermiteProduct β ≠ 0 := by
  have hex (j : Fin N) :
      ∃ t : ℝ, ((Polynomial.hermite (β j)).map (Int.castRingHom ℝ)).eval t ≠ 0 := by
    by_contra! hall
    have hne : (Polynomial.hermite (β j)).map (Int.castRingHom ℝ) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p ↦ p.coeff (β j)) h0
      rw [Polynomial.coeff_map, (hermite_int_natDegree_and_coeff (β j)).2, map_one,
        Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    exact hne (Polynomial.funext fun t ↦ by simp [hall t])
  choose t ht using hex
  intro h0
  have hev := congrArg (eval t) h0
  rw [eval_hermiteProduct, map_zero] at hev
  exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ ht j) hev

/-- Lower bound on `E[P² (Xᵢ² - 1)]` via a single Hermite product coefficient when `αᵢ > 0`. -/
theorem gaussE_sq_mul_hermite2_ge {P : MvPolynomial (Fin N) ℝ} (hd : 0 < d)
    (hP : WienerChaos d P) {α : Fin N → ℕ} {i : Fin N} (hi : 0 < α i) :
    2 / ‖hermiteMultiLp (Function.update α i (α i - 1))‖ ^ 2 *
      gaussE N (P * hermiteProduct α) ^ 2 ≤
        gaussE N (P ^ 2 * (X i ^ 2 - 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, α i = m + 1 := ⟨α i - 1, by omega⟩
  let β := Function.update α i m
  have hβ_eq : Function.update α i (α i - 1) = β := by simp [β, hm]
  rw [hβ_eq]
  have hnorm : ‖hermiteMultiLp β‖ ^ 2 = gaussE N (hermiteProduct β ^ 2) := by
    rw [l2_norm_sq, gaussE_apply]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_eval (hermiteProduct β))] with x hx
    dsimp [hermiteMultiLp]
    rw [hx, map_pow]
  have hpos : 0 < gaussE N (hermiteProduct β ^ 2) := gaussE_sq_pos (hermiteProduct_ne_zero β)
  have hp_eq : pderiv i (hermiteProduct α) = C ((m + 1 : ℕ) : ℝ) * hermiteProduct β :=
    pderiv_hermiteProduct_succ α i m hm
  have hpd_norm : gaussE N (pderiv i (hermiteProduct α) ^ 2) =
      ((m + 1 : ℕ) : ℝ) ^ 2 * gaussE N (hermiteProduct β ^ 2) := by
    rw [hp_eq, show (C ((m + 1 : ℕ) : ℝ) * hermiteProduct β) ^ 2 =
      C (((m + 1 : ℕ) : ℝ) ^ 2) * hermiteProduct β ^ 2 by simp [map_pow]; ring, C_mul_apply]
  have hcs : gaussE N (pderiv i P * pderiv i (hermiteProduct α)) ^ 2 ≤
      gaussE N (pderiv i P ^ 2) * gaussE N (pderiv i (hermiteProduct α) ^ 2) := by
    let a := gaussE N (pderiv i (hermiteProduct α) ^ 2)
    let b := gaussE N (pderiv i P * pderiv i (hermiteProduct α))
    have ha : 0 < a := by dsimp [a]; rw [hpd_norm]; positivity
    have hnn := gaussE_mul_self_nonneg (C a * pderiv i P - C b * pderiv i (hermiteProduct α))
    have hexp : (C a * pderiv i P - C b * pderiv i (hermiteProduct α)) *
        (C a * pderiv i P - C b * pderiv i (hermiteProduct α)) =
        C (a ^ 2) * pderiv i P ^ 2 -
          C (2 * a * b) * (pderiv i P * pderiv i (hermiteProduct α)) +
          C (b ^ 2) * pderiv i (hermiteProduct α) ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]
      ring
    rw [hexp, map_add, map_sub, C_mul_apply, C_mul_apply, C_mul_apply] at hnn
    change 0 ≤ a ^ 2 * gaussE N (pderiv i P ^ 2) - 2 * a * b * b + b ^ 2 * a at hnn
    have hdiv : a * (a * gaussE N (pderiv i P ^ 2) - b ^ 2) ≥ 0 := by linarith
    have hsub := nonneg_of_mul_nonneg_right hdiv ha
    linarith
  rw [gaussE_pderiv_hermiteProduct, hm, hpd_norm] at hcs
  have hm_pos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hcs' : gaussE N (P * hermiteProduct α) ^ 2 ≤
      gaussE N (pderiv i P ^ 2) * gaussE N (hermiteProduct β ^ 2) := by
    exact le_of_mul_le_mul_left (by linarith) hm_pos
  rw [gaussE_sq_mul_hermite2 hd hP i, hnorm, div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

end polynomial_identities

section countable_floor

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
  {hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n)}

private lemma update_extendAlpha {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (α : Fin n₁ → ℕ)
    (i : Fin n₁) (m : ℕ) :
    Function.update (extendAlpha h α) (Fin.castLE h i) m =
      extendAlpha h (Function.update α i m) := by
  ext j
  by_cases hj : j = Fin.castLE h i
  · subst hj
    simp [extendAlpha_castLE]
  · rw [Function.update_of_ne hj]
    by_cases hlt : j.val < n₁
    · have hne : (⟨j.val, hlt⟩ : Fin n₁) ≠ i := fun he ↦
        hj (Fin.ext (by simpa using congrArg Fin.val he))
      simp [extendAlpha, hlt, Function.update_of_ne hne]
    · simp [extendAlpha, hlt]

omit [IsProbabilityMeasure μ] in
private lemma norm_hermiteMultiLp_extendAlpha
    (hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n))
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (β : Fin n₁ → ℕ) :
    ‖hermiteMultiLp (extendAlpha h β)‖ = ‖hermiteMultiLp β‖ := by
  rw [← Lp.norm_compMeasurePreserving (hermiteMultiLp (extendAlpha h β)) (hX n₂),
    comp_hermiteMultiLp_extendAlpha (hX := hX) h β,
    Lp.norm_compMeasurePreserving (hermiteMultiLp β) (hX n₁)]

omit [IsProbabilityMeasure μ] in
private lemma integrable_coord_hermite2_sq
    (hX : ∀ n : ℕ, MeasurePreserving (fun ω (i : Fin n) ↦ X i.val ω) μ (stdGaussian n)) (k : ℕ) :
    Integrable (fun ω ↦ (X k ω ^ 2 - 1) ^ 2) μ ∧
      (∫ ω, (X k ω ^ 2 - 1) ^ 2 ∂μ) = ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 := by
  have hmp2 : MeasurePreserving (fun x : Fin (k + 1) → ℝ ↦ x ⟨k, Nat.lt_succ_self k⟩)
      (stdGaussian (k + 1)) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) ⟨k, Nat.lt_succ_self k⟩
  have hmp : MeasurePreserving (X k) μ (gaussianReal 0 1) := by
    simpa [Function.comp_def] using hmp2.comp (hX (k + 1))
  have hint_g : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
    have h4 := integrable_pow_gaussian 4
    have h2 := (integrable_pow_gaussian 2).const_mul 2
    have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
    exact ((h4.sub h2).add h0).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
  exact ⟨hmp.integrable_comp_of_integrable hint_g,
    hmp.hasLaw.integral_comp (f := fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (by fun_prop)⟩

omit [IsProbabilityMeasure μ] in
private lemma tendsto_coord_hermite2 {d : ℕ} {f : Lp ℝ 2 μ} {g : ℕ → Lp ℝ 2 μ}
    (hf : f ∈ countableWienerChaos X hX d) (hg : ∀ m, g m ∈ countableWienerChaos X hX d)
    (ht : Tendsto g atTop (𝓝 f)) (k : ℕ) :
    Tendsto (fun m ↦ ∫ ω, g m ω ^ 2 * (X k ω ^ 2 - 1) ∂μ) atTop
      (𝓝 (∫ ω, f ω ^ 2 * (X k ω ^ 2 - 1) ∂μ)) := by
  obtain ⟨hQ_int, _⟩ := integrable_coord_hermite2_sq hX k
  set C_Q : ℝ := ∫ ω, (X k ω ^ 2 - 1) ^ 2 ∂μ
  have hCQ_nn : 0 ≤ C_Q := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_prod (h : Lp ℝ 2 μ) (hh : h ∈ countableWienerChaos X hX d) :
      Integrable (fun ω ↦ h ω ^ 2 * (X k ω ^ 2 - 1)) μ := by
    have h4 : Integrable (fun ω ↦ (h ω ^ 2) ^ 2) μ := by
      simpa using (even_moment_countable hh 1).1
    refine ((h4.add hQ_int).const_mul (1 / 2)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have hmX : Measurable (X k) := by
        have hmp1 := (hX (k + 1)).measurable
        have hmp2 : Measurable (fun x : Fin (k + 1) → ℝ ↦ x ⟨k, Nat.lt_succ_self k⟩) :=
          measurable_pi_apply _
        simpa [Function.comp_def] using hmp2.comp hmp1
      exact (((Lp.stronglyMeasurable h).measurable.pow_const 2).mul
        ((hmX.pow_const 2).sub measurable_const)).aestronglyMeasurable
    · dsimp [Pi.add_apply]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (h ω ^ 2 - |X k ω ^ 2 - 1|), sq_abs (X k ω ^ 2 - 1)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (C_Q + 1))
  have hη : 0 < η := by positivity
  let M : ℝ := ((3 : ℝ) ^ d * (2 * ‖f‖ + 1) ^ 2) ^ 2 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε * η / (2 * M)
  have hδ : 0 < δ := by positivity
  have hnorm_tend : Tendsto (fun m ↦ ‖g m - f‖) atTop (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp ht
  have h1 : ∀ᶠ m in atTop, ‖g m - f‖ < 1 :=
    hnorm_tend.eventually (gt_mem_nhds zero_lt_one)
  have h4_tend : Tendsto (fun m ↦ ((3 : ℝ) ^ d * ‖g m - f‖ ^ 2) ^ 2) atTop (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ ((3 : ℝ) ^ d * r ^ 2) ^ 2) := by fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp hnorm_tend
  have h2 : ∀ᶠ m in atTop, ((3 : ℝ) ^ d * ‖g m - f‖ ^ 2) ^ 2 < 2 * η * δ * (ε / 3) :=
    h4_tend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (h1.and h2)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨hm1, hm2⟩ := hm₀ m hm
  rw [Real.dist_eq, ← integral_sub (hint_prod (g m) (hg m)) (hint_prod f hf)]
  have hsub_mem : g m - f ∈ countableWienerChaos X hX d :=
    countableWienerChaos_sub_mem (hg m) hf
  have hadd_mem : g m + f ∈ countableWienerChaos X hX d :=
    countableWienerChaos_add_mem (hg m) hf
  have hsub4 : (∫ ω, ((g m - f) ω ^ 2) ^ 2 ∂μ) ≤ ((3 : ℝ) ^ d * ‖g m - f‖ ^ 2) ^ 2 := by
    simpa only [Nat.cast_one, mul_one, show (2 + 1 : ℝ) = 3 by norm_num] using
      (even_moment_countable hsub_mem 1).2
  have hadd4 : (∫ ω, ((g m + f) ω ^ 2) ^ 2 ∂μ) ≤ ((3 : ℝ) ^ d * ‖g m + f‖ ^ 2) ^ 2 := by
    simpa only [Nat.cast_one, mul_one, show (2 + 1 : ℝ) = 3 by norm_num] using
      (even_moment_countable hadd_mem 1).2
  have hadd_norm : ‖g m + f‖ ≤ 2 * ‖f‖ + 1 := by
    have htri : ‖g m + f‖ = ‖(g m - f) + (2 : ℝ) • f‖ := by
      congr 1
      rw [two_smul ℝ f]
      abel
    calc ‖g m + f‖ = ‖(g m - f) + (2 : ℝ) • f‖ := htri
      _ ≤ ‖g m - f‖ + ‖(2 : ℝ) • f‖ := norm_add_le (g m - f) ((2 : ℝ) • f)
      _ ≤ 1 + 2 * ‖f‖ := by rw [norm_smul, Real.norm_ofNat]; linarith
      _ = 2 * ‖f‖ + 1 := by ring
  have hadd4_le : (∫ ω, ((g m + f) ω ^ 2) ^ 2 ∂μ) ≤ M := by
    refine hadd4.trans ?_
    have hbase : (3 : ℝ) ^ d * ‖g m + f‖ ^ 2 ≤ (3 : ℝ) ^ d * (2 * ‖f‖ + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hadd_norm 2) (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) hbase 2
    dsimp [M]
    linarith
  have hpt : ∀ᵐ ω ∂μ,
      ‖g m ω ^ 2 * (X k ω ^ 2 - 1) - f ω ^ 2 * (X k ω ^ 2 - 1)‖ ≤
        (4 * η * δ)⁻¹ * ((g m - f) ω ^ 2) ^ 2 +
        (δ / (4 * η)) * ((g m + f) ω ^ 2) ^ 2 +
        (η / 2) * (X k ω ^ 2 - 1) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (g m) f, Lp.coeFn_add (g m) f] with ω hsub_ω hadd_ω
    rw [Real.norm_eq_abs, hsub_ω, hadd_ω, Pi.sub_apply, Pi.add_apply]
    have hfac : g m ω ^ 2 * (X k ω ^ 2 - 1) - f ω ^ 2 * (X k ω ^ 2 - 1) =
        ((g m ω - f ω) * (g m ω + f ω)) * (X k ω ^ 2 - 1) := by ring
    rw [hfac, abs_mul]
    set u := (g m ω - f ω) * (g m ω + f ω)
    set v := X k ω ^ 2 - 1
    have h_uv : |u| * |v| ≤ (2 * η)⁻¹ * u ^ 2 + (η / 2) * v ^ 2 := by
      have hdiv : 0 ≤ (2 * η)⁻¹ * (|u| - η * |v|) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
      have hexp : (2 * η)⁻¹ * (|u| - η * |v|) ^ 2 =
          (2 * η)⁻¹ * u ^ 2 + (η / 2) * v ^ 2 - |u| * |v| := by
        have hη0 : η ≠ 0 := hη.ne'
        rw [sub_sq, sq_abs u, mul_pow η |v|, sq_abs v]
        field_simp
        ring
      linarith
    have h_u2 : u ^ 2 ≤ (2 * δ)⁻¹ * ((g m ω - f ω) ^ 2) ^ 2 +
        (δ / 2) * ((g m ω + f ω) ^ 2) ^ 2 := by
      have hdiv : 0 ≤ (2 * δ)⁻¹ * ((g m ω - f ω) ^ 2 - δ * (g m ω + f ω) ^ 2) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
      have hexp : (2 * δ)⁻¹ * ((g m ω - f ω) ^ 2 - δ * (g m ω + f ω) ^ 2) ^ 2 =
          (2 * δ)⁻¹ * ((g m ω - f ω) ^ 2) ^ 2 + (δ / 2) * ((g m ω + f ω) ^ 2) ^ 2 - u ^ 2 := by
        have hδ0 : δ ≠ 0 := hδ.ne'
        dsimp [u]
        field_simp
        ring
      linarith
    have h_comb := mul_le_mul_of_nonneg_left h_u2 (inv_nonneg.mpr (by positivity : 0 ≤ 2 * η))
    have hrew1 : (2 * η)⁻¹ * ((2 * δ)⁻¹ * ((g m ω - f ω) ^ 2) ^ 2 +
        (δ / 2) * ((g m ω + f ω) ^ 2) ^ 2) =
        (4 * η * δ)⁻¹ * ((g m ω - f ω) ^ 2) ^ 2 +
        (δ / (4 * η)) * ((g m ω + f ω) ^ 2) ^ 2 := by
      have hη0 : η ≠ 0 := hη.ne'
      have hδ0 : δ ≠ 0 := hδ.ne'
      field_simp
      ring
    rw [hrew1] at h_comb
    linarith
  have hint1 : Integrable (fun ω ↦ (4 * η * δ)⁻¹ * ((g m - f) ω ^ 2) ^ 2) μ :=
    (even_moment_countable hsub_mem 1).1.const_mul _
  have hint2 : Integrable (fun ω ↦ (δ / (4 * η)) * ((g m + f) ω ^ 2) ^ 2) μ :=
    (even_moment_countable hadd_mem 1).1.const_mul _
  have hint12 : Integrable (fun ω ↦
      (4 * η * δ)⁻¹ * ((g m - f) ω ^ 2) ^ 2 +
      (δ / (4 * η)) * ((g m + f) ω ^ 2) ^ 2) μ := hint1.add hint2
  have hint3 : Integrable (fun ω ↦ (η / 2) * (X k ω ^ 2 - 1) ^ 2) μ :=
    hQ_int.const_mul _
  have hmaj_int : Integrable (fun ω ↦
      (4 * η * δ)⁻¹ * ((g m - f) ω ^ 2) ^ 2 +
      (δ / (4 * η)) * ((g m + f) ω ^ 2) ^ 2 +
      (η / 2) * (X k ω ^ 2 - 1) ^ 2) μ := hint12.add hint3
  have hnorm_int := norm_integral_le_of_norm_le hmaj_int hpt
  rw [Real.norm_eq_abs] at hnorm_int
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hnorm_int
  have hb1 : (4 * η * δ)⁻¹ * (∫ ω, ((g m - f) ω ^ 2) ^ 2 ∂μ) < ε / 6 := by
    have hle := mul_le_mul_of_nonneg_left hsub4 (inv_nonneg.mpr (by positivity : 0 ≤ 4 * η * δ))
    have hlt : (4 * η * δ)⁻¹ * ((3 : ℝ) ^ d * ‖g m - f‖ ^ 2) ^ 2 <
        (4 * η * δ)⁻¹ * (2 * η * δ * (ε / 3)) :=
      mul_lt_mul_of_pos_left hm2 (inv_pos.mpr (by positivity))
    have heq : (4 * η * δ)⁻¹ * (2 * η * δ * (ε / 3)) = ε / 6 := by
      have hη0 : η ≠ 0 := hη.ne'
      have hδ0 : δ ≠ 0 := hδ.ne'
      field_simp
      ring
    linarith
  have hb2 : (δ / (4 * η)) * (∫ ω, ((g m + f) ω ^ 2) ^ 2 ∂μ) ≤ ε / 8 := by
    have hle := mul_le_mul_of_nonneg_left hadd4_le (by positivity : 0 ≤ δ / (4 * η))
    have heq : (δ / (4 * η)) * M = ε / 8 := by
      dsimp [δ]
      have hη0 : η ≠ 0 := hη.ne'
      have hM0 : M ≠ 0 := hM.ne'
      field_simp
      ring
    linarith
  have hb3 : (η / 2) * C_Q < ε / 4 := by
    dsimp [η]
    have hpos : 0 < C_Q + 1 := by linarith
    rw [div_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

omit [IsProbabilityMeasure μ] in
/-- Every nonzero element `f` of a positive-order countable Wiener chaos has strictly positive
quadratic correlation `E[f² (X_k² - 1)] > 0` with at least one input coordinate `X_k`, and is
approximated in `L²(μ)` by finite-prefix chaos polynomials containing coordinate `k`. -/
theorem exists_coord_sq_pos_countable {d : ℕ} {f : Lp ℝ 2 μ} (hd : 0 < d)
    (hf : f ∈ countableWienerChaos X hX d) (hne : f ≠ 0) :
    ∃ k : ℕ, 0 < ∫ ω, f ω ^ 2 * (X k ω ^ 2 - 1) ∂μ := by
  obtain ⟨n, α, hα, hinner⟩ := exists_hermite_inner_ne_zero hf hne
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), 0 < α i := by
    by_contra! hall
    have hsum0 : (∑ i : Fin n, α i) = 0 :=
      Finset.sum_eq_zero fun i hi_mem ↦ Nat.eq_zero_of_le_zero (hall i hi_mem)
    omega
  refine ⟨i.val, ?_⟩
  obtain ⟨g, hg_mem, hgt⟩ := mem_closure_iff_seq_limit.mp hf
  have hg_chaos (m : ℕ) : g m ∈ countableWienerChaos X hX d := subset_closure (hg_mem m)
  let H_α : Lp ℝ 2 μ := Lp.compMeasurePreserving _ (hX n) (hermiteMultiLp α)
  let β₀ : Fin n → ℕ := Function.update α i (α i - 1)
  have hβ₀_pos : 0 < ‖hermiteMultiLp β₀‖ ^ 2 := by
    have hnorm : ‖hermiteMultiLp β₀‖ ^ 2 = gaussE n (hermiteProduct β₀ ^ 2) := by
      rw [l2_norm_sq, gaussE_apply]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_eval (hermiteProduct β₀))] with x hx
      dsimp [hermiteMultiLp]
      rw [hx, map_pow]
    rw [hnorm]
    exact gaussE_sq_pos (hermiteProduct_ne_zero β₀)
  have hfloor (m : ℕ) :
      2 / ‖hermiteMultiLp β₀‖ ^ 2 * (inner ℝ (g m) H_α) ^ 2 ≤
        ∫ ω, g m ω ^ 2 * (X i.val ω ^ 2 - 1) ∂μ := by
    obtain ⟨n_m, h_m, hh_m, he_gm⟩ := hg_mem m
    rw [← he_gm]
    let N := max n n_m
    have hnN : n ≤ N := Nat.le_max_left n n_m
    have hmN : n_m ≤ N := Nat.le_max_right n n_m
    obtain ⟨h_m', hh_m', he_m⟩ := exists_wienerChaos_lift (hX := hX) hmN hh_m
    obtain ⟨P, hP, hrep⟩ := exists_polynomial_of_mem_wienerChaos hh_m'
    let iN : Fin N := Fin.castLE hnN i
    let αN : Fin N → ℕ := extendAlpha hnN α
    have hiN : 0 < αN iN := by
      change 0 < extendAlpha hnN α (Fin.castLE hnN i)
      rw [extendAlpha_castLE]
      exact hi
    have hpoly := gaussE_sq_mul_hermite2_ge hd hP (α := αN) (i := iN) hiN
    have hupd : Function.update αN iN (αN iN - 1) = extendAlpha hnN β₀ := by
      dsimp [αN, iN, β₀]
      rw [extendAlpha_castLE]
      exact update_extendAlpha hnN α i (α i - 1)
    rw [hupd, norm_hermiteMultiLp_extendAlpha hX hnN β₀] at hpoly
    have hinner_eq : gaussE N (P * hermiteProduct αN) =
        inner ℝ (Lp.compMeasurePreserving _ (hX n_m) h_m) H_α := by
      rw [← he_m]
      dsimp [H_α]
      rw [← comp_hermiteMultiLp_extendAlpha (hX := hX) hnN α]
      have hiso : inner ℝ
          (Lp.compMeasurePreserving (fun ω (j : Fin N) ↦ X j.val ω) (hX N) h_m')
          (Lp.compMeasurePreserving (fun ω (j : Fin N) ↦ X j.val ω) (hX N) (hermiteMultiLp αN)) =
          inner ℝ h_m' (hermiteMultiLp αN) := by
        let u := Lp.compMeasurePreserving (fun ω (j : Fin N) ↦ X j.val ω) (hX N) h_m'
        let v := Lp.compMeasurePreserving (fun ω (j : Fin N) ↦ X j.val ω) (hX N) (hermiteMultiLp αN)
        have hadd : u + v =
            Lp.compMeasurePreserving (fun ω (j : Fin N) ↦ X j.val ω) (hX N)
              (h_m' + hermiteMultiLp αN) := (map_add _ _ _).symm
        have hn1 : ‖u + v‖ ^ 2 = ‖h_m' + hermiteMultiLp αN‖ ^ 2 := by
          rw [hadd, Lp.norm_compMeasurePreserving]
        have hn2 : ‖u‖ ^ 2 = ‖h_m'‖ ^ 2 := by rw [Lp.norm_compMeasurePreserving]
        have hn3 : ‖v‖ ^ 2 = ‖hermiteMultiLp αN‖ ^ 2 := by rw [Lp.norm_compMeasurePreserving]
        rw [norm_add_sq_real, norm_add_sq_real] at hn1
        linarith
      rw [hiso, L2.inner_def (𝕜 := ℝ), gaussE_apply]
      refine integral_congr_ae ?_
      filter_upwards [hrep, MemLp.coeFn_toLp (memLp_eval (hermiteProduct αN))] with x hx₁ hx₂
      dsimp [hermiteMultiLp] at hx₂ ⊢
      simp only [conj_trivial]
      rw [← hx₁, hx₂, map_mul, mul_comm]
    have hrhs_eq : gaussE N (P ^ 2 * (MvPolynomial.X iN ^ 2 - 1)) =
        ∫ ω, (Lp.compMeasurePreserving _ (hX n_m) h_m) ω ^ 2 * (X i.val ω ^ 2 - 1) ∂μ := by
      rw [← he_m]
      have hcoe := Lp.coeFn_compMeasurePreserving h_m' (hX N)
      have hrep_ω := (hX N).quasiMeasurePreserving.ae_eq_comp hrep
      have hae : (fun ω ↦ (Lp.compMeasurePreserving _ (hX N) h_m') ω ^ 2 *
          (X i.val ω ^ 2 - 1)) =ᵐ[μ]
          fun ω ↦ eval (fun j : Fin N ↦ X j.val ω) (P ^ 2 * (MvPolynomial.X iN ^ 2 - 1)) := by
        filter_upwards [hcoe, hrep_ω] with ω h₁ h₂
        rw [h₁]
        dsimp [Function.comp_def] at h₂ ⊢
        rw [← h₂]
        simp [iN]
      rw [integral_congr_ae hae, gaussE_apply]
      exact ((hX N).hasLaw.integral_comp
        (f := fun x ↦ eval x (P ^ 2 * (MvPolynomial.X iN ^ 2 - 1)))
        (MvPolynomial.continuous_eval _).aestronglyMeasurable).symm
    rwa [hinner_eq, hrhs_eq] at hpoly
  have hlhs_tend : Tendsto
      (fun m ↦ 2 / ‖hermiteMultiLp β₀‖ ^ 2 * (inner ℝ (g m) H_α) ^ 2) atTop
      (𝓝 (2 / ‖hermiteMultiLp β₀‖ ^ 2 * (inner ℝ f H_α) ^ 2)) := by
    have hc : Continuous (fun u : Lp ℝ 2 μ ↦
        2 / ‖hermiteMultiLp β₀‖ ^ 2 * (inner ℝ u H_α) ^ 2) :=
      continuous_const.mul ((continuous_id.inner continuous_const).pow 2)
    exact (hc.tendsto f).comp hgt
  have hrhs_tend := tendsto_coord_hermite2 hf hg_chaos hgt i.val
  have hlim_le := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hfloor)
  have hpos_lim : 0 < 2 / ‖hermiteMultiLp β₀‖ ^ 2 * (inner ℝ f H_α) ^ 2 := by
    have hsq : 0 < (inner ℝ f H_α) ^ 2 := sq_pos_of_ne_zero hinner
    positivity
  exact hpos_lim.trans_le hlim_le

/-- Normalized polynomial approximation in `countableWienerChaos X hX d` fixing a chosen input
coordinate `k`: produces unit-variance chaos polynomials `P m` on `Fin (N m)` (`k < N m`)
whose `L¹` norm, squared excess at any threshold `b`, and quadratic coordinate correlation
at `k` all converge to those of `f`. -/
theorem exists_seq_unit_poly_countable {d : ℕ} {f : Lp ℝ 2 μ}
    (hf : f ∈ countableWienerChaos X hX d) (hunit : ‖f‖ = 1) (k : ℕ) :
    ∃ (N : ℕ → ℕ) (hk : ∀ m, k < N m) (P : ∀ m, MvPolynomial (Fin (N m)) ℝ),
      (∀ m, WienerChaos d (P m)) ∧
      (∀ m, gaussE (N m) (P m ^ 2) = 1) ∧
      Tendsto (fun m ↦ ∫ x, |eval x (P m)| ∂stdGaussian (N m)) atTop
        (𝓝 (∫ ω, |f ω| ∂μ)) ∧
      (∀ b : ℝ, Tendsto (fun m ↦ ∫ x, max (|eval x (P m)| - b) 0 ^ 2 ∂stdGaussian (N m)) atTop
        (𝓝 (∫ ω, max (|f ω| - b) 0 ^ 2 ∂μ))) ∧
      Tendsto (fun m ↦ gaussE (N m) (P m ^ 2 * (MvPolynomial.X ⟨k, hk m⟩ ^ 2 - 1))) atTop
        (𝓝 (∫ ω, f ω ^ 2 * (X k ω ^ 2 - 1) ∂μ)) := by
  obtain ⟨g₀, hg₀_mem, hgt₀⟩ := mem_closure_iff_seq_limit.mp hf
  have hnorm_tend : Tendsto (fun m ↦ ‖g₀ m‖) atTop (𝓝 1) := by
    rw [← hunit]
    exact continuous_norm.continuousAt.tendsto.comp hgt₀
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (hnorm_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let g : ℕ → Lp ℝ 2 μ := fun m ↦ ‖g₀ (m + m₀)‖⁻¹ • g₀ (m + m₀)
  have hg_pos (m : ℕ) : 0 < ‖g₀ (m + m₀)‖ := by linarith [hm₀ (m + m₀) (Nat.le_add_left m₀ m)]
  have hg_tend : Tendsto g atTop (𝓝 f) := by
    have hshift : Tendsto (fun m ↦ g₀ (m + m₀)) atTop (𝓝 f) :=
      hgt₀.comp (tendsto_add_atTop_nat m₀)
    have hinv : Tendsto (fun m ↦ ‖g₀ (m + m₀)‖⁻¹) atTop (𝓝 1) := by
      simpa using (hnorm_tend.comp (tendsto_add_atTop_nat m₀)).inv₀ one_ne_zero
    simpa [g] using hinv.smul hshift
  have hlift (m : ℕ) :
      ∃ (Nm : ℕ) (hkm : k < Nm) (Pm : MvPolynomial (Fin Nm) ℝ),
        WienerChaos d Pm ∧ gaussE Nm (Pm ^ 2) = 1 ∧
        Lp.compMeasurePreserving _ (hX Nm) ((memLp_eval Pm).toLp (fun x ↦ eval x Pm)) = g m := by
    obtain ⟨n₁, h₁, hh₁, he₁⟩ := hg₀_mem (m + m₀)
    let Nm := max n₁ (k + 1)
    have hn₁ : n₁ ≤ Nm := Nat.le_max_left _ _
    have hkm : k < Nm := Nat.lt_of_succ_le (Nat.le_max_right _ _)
    obtain ⟨h₂, hh₂, he₂⟩ := exists_wienerChaos_lift (hX := hX) hn₁ hh₁
    let c := ‖g₀ (m + m₀)‖⁻¹
    let h₃ : Lp ℝ 2 (stdGaussian Nm) := c • h₂
    have hh₃ : h₃ ∈ wienerChaos Nm d := (wienerChaos Nm d).smul_mem c hh₂
    obtain ⟨Pm, hPm, hrep, hsq, _, _⟩ := chaos_representative hh₃
    have hpull : Lp.compMeasurePreserving _ (hX Nm) h₃ = g m := by
      dsimp [h₃, g, c]
      rw [comp_smul_eq, he₂, he₁]
    have htoLp : (memLp_eval Pm).toLp (fun x ↦ eval x Pm) = h₃ :=
      Lp.ext ((MemLp.coeFn_toLp (memLp_eval Pm)).trans hrep)
    have hunit_m : gaussE Nm (Pm ^ 2) = 1 := by
      rw [hsq, ← Lp.norm_compMeasurePreserving h₃ (hX Nm), hpull]
      dsimp [g]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hg_pos m).ne', one_pow]
    exact ⟨Nm, hkm, Pm, hPm, hunit_m, htoLp.symm ▸ hpull⟩
  choose N hk P hP hP_unit hP_pull using hlift
  have hg_chaos (m : ℕ) : g m ∈ countableWienerChaos X hX d := by
    rw [← hP_pull m]
    exact subset_closure ⟨N m, _, (hP m).toLp_mem_wienerChaos, rfl⟩
  refine ⟨N, hk, P, hP, hP_unit, ?_, ?_, ?_⟩
  · have hcL1 : Continuous (fun u : Lp ℝ 2 μ ↦ ∫ ω, |u ω| ∂μ) := by
      have he : (fun u : Lp ℝ 2 μ ↦ ∫ ω, |u ω| ∂μ) =
          fun u ↦ inner ℝ |u| (Lp.const 2 μ (1 : ℝ)) := by
        funext u
        rw [L2.inner_def (𝕜 := ℝ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs u, Lp.coeFn_const 2 μ (1 : ℝ)] with ω ha hc
        rw [Real.inner_apply, ha, hc, Function.const_apply, mul_one]
      rw [he]
      exact (continuous_id.sup continuous_neg).inner continuous_const
    refine ((hcL1.tendsto f).comp hg_tend).congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp
    rw [← hP_pull m]
    let u_m := (memLp_eval (P m)).toLp (fun x ↦ eval x (P m))
    have hcoe := Lp.coeFn_compMeasurePreserving u_m (hX (N m))
    have hrep := (hX (N m)).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp (memLp_eval (P m)))
    calc (∫ ω, |Lp.compMeasurePreserving _ (hX (N m)) u_m ω| ∂μ)
      _ = ∫ ω, |eval (fun i : Fin (N m) ↦ X i.val ω) (P m)| ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe, hrep] with ω h₁ h₂
          rw [h₁]
          dsimp [u_m, Function.comp_def] at h₂ ⊢
          rw [h₂]
      _ = ∫ x, |eval x (P m)| ∂stdGaussian (N m) :=
          (hX (N m)).hasLaw.integral_comp (f := fun x ↦ |eval x (P m)|)
            (MvPolynomial.continuous_eval (P m)).abs.aestronglyMeasurable
  · intro b
    have hcexc : Continuous (fun u : Lp ℝ 2 μ ↦ ∫ ω, max (|u ω| - b) 0 ^ 2 ∂μ) := by
      have he : (fun u : Lp ℝ 2 μ ↦ ∫ ω, max (|u ω| - b) 0 ^ 2 ∂μ) =
          fun u ↦ ‖(|u| - Lp.const 2 μ b) ⊔ 0‖ ^ 2 := by
        funext u
        rw [l2_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sup (|u| - Lp.const 2 μ b) 0, Lp.coeFn_abs u,
          Lp.coeFn_sub |u| (Lp.const 2 μ b), Lp.coeFn_const 2 μ b, Lp.coeFn_zero ℝ 2 μ]
          with ω hsup ha hsub hb' hz
        rw [hsup, Pi.sup_apply, hsub, Pi.sub_apply, ha, hb', hz]
        rfl
      rw [he]
      exact ((((continuous_id.sup continuous_neg).sub continuous_const).sup
        continuous_const).norm).pow 2
    refine ((hcexc.tendsto f).comp hg_tend).congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp
    rw [← hP_pull m]
    let u_m := (memLp_eval (P m)).toLp (fun x ↦ eval x (P m))
    have hcoe := Lp.coeFn_compMeasurePreserving u_m (hX (N m))
    have hrep := (hX (N m)).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp (memLp_eval (P m)))
    have hcont_exc : Continuous (fun x : Fin (N m) → ℝ ↦ max (|eval x (P m)| - b) 0 ^ 2) :=
      ((((MvPolynomial.continuous_eval (P m)).abs.sub continuous_const).max continuous_const).pow 2)
    calc (∫ ω, max (|Lp.compMeasurePreserving _ (hX (N m)) u_m ω| - b) 0 ^ 2 ∂μ)
      _ = ∫ ω, max (|eval (fun i : Fin (N m) ↦ X i.val ω) (P m)| - b) 0 ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe, hrep] with ω h₁ h₂
          rw [h₁]
          dsimp [u_m, Function.comp_def] at h₂ ⊢
          rw [h₂]
      _ = ∫ x, max (|eval x (P m)| - b) 0 ^ 2 ∂stdGaussian (N m) :=
          (hX (N m)).hasLaw.integral_comp (f := fun x ↦ max (|eval x (P m)| - b) 0 ^ 2)
            hcont_exc.aestronglyMeasurable
  · refine (tendsto_coord_hermite2 hf hg_chaos hg_tend k).congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp
    rw [← hP_pull m]
    let u_m := (memLp_eval (P m)).toLp (fun x ↦ eval x (P m))
    have hcoe := Lp.coeFn_compMeasurePreserving u_m (hX (N m))
    have hrep := (hX (N m)).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp (memLp_eval (P m)))
    let Q_m : MvPolynomial (Fin (N m)) ℝ := P m ^ 2 * (MvPolynomial.X ⟨k, hk m⟩ ^ 2 - 1)
    calc (∫ ω, (Lp.compMeasurePreserving _ (hX (N m)) u_m ω) ^ 2 * (X k ω ^ 2 - 1) ∂μ)
      _ = ∫ ω, eval (fun i : Fin (N m) ↦ X i.val ω) Q_m ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe, hrep] with ω h₁ h₂
          rw [h₁]
          dsimp [u_m, Q_m, Function.comp_def] at h₂ ⊢
          rw [h₂]
          simp
      _ = gaussE (N m) Q_m :=
          (hX (N m)).hasLaw.integral_comp (f := fun x ↦ eval x Q_m)
            (MvPolynomial.continuous_eval Q_m).aestronglyMeasurable

end countable_floor

end Chaos.Core
