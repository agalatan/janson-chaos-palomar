module

public import Chaos.Core.Gaussian

@[expose] public section

/-!
# Uniform Gaussian domination for the entropy interpolation

Two independent standard Gaussian vectors provide one fixed sample space for all parameters,
including the degenerate endpoints. A product of two nonnegative polynomial evaluations bounds
the integrand. This choice is closed under multiplication and gives all moments by Fubini.

Agent-ID: codex-4db8 · #1203
-/

open Filter MeasureTheory MvPolynomial
open scoped ComplexConjugate Topology

noncomputable section

namespace Chaos.Core.Entropy

/-- Two independent copies of the real Gaussian coordinates. -/
abbrev Sample (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The reference measure remains fixed along the interpolation. -/
def law (n : ℕ) : Measure (Sample n) := (stdGaussian n).prod (stdGaussian n)

instance (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

variable {n : ℕ} {s : Set ℝ} {f g : ℝ → Sample n → ℂ}

/-- A polynomial majorant uniform in the parameter on `s`. Measurability is only needed
when passing to an integral. -/
def Bound (s : Set ℝ) (f : ℝ → Sample n → ℂ) : Prop :=
  ∃ P Q : MvPolynomial (Fin n) ℝ, (∀ x, 0 ≤ eval x P) ∧ (∀ y, 0 ≤ eval y Q) ∧
    ∀ t ∈ s, ∀ z, ‖f t z‖ ≤ eval z.1 P * eval z.2 Q

namespace Bound

lemma mono (hf : Bound s f) (h : ∀ t ∈ s, ∀ z, ‖g t z‖ ≤ ‖f t z‖) : Bound s g := by
  obtain ⟨P, Q, hP, hQ, hb⟩ := hf
  exact ⟨P, Q, hP, hQ, fun t ht z ↦ (h t ht z).trans (hb t ht z)⟩

lemma restrict {u : Set ℝ} (hf : Bound s f) (hu : u ⊆ s) : Bound u f := by
  obtain ⟨P, Q, hP, hQ, hb⟩ := hf
  exact ⟨P, Q, hP, hQ, fun t ht ↦ hb t (hu ht)⟩

lemma of_le (M : ℝ) (h : ∀ t ∈ s, ∀ z, ‖f t z‖ ≤ M) : Bound s f := by
  refine ⟨C |M|, 1, fun x ↦ by simp, fun y ↦ by simp, fun t ht z ↦ ?_⟩
  simpa only [eval_C, map_one, mul_one] using (h t ht z).trans (le_abs_self M)

lemma const (c : ℂ) : Bound s (fun _ (_ : Sample n) ↦ c) :=
  of_le ‖c‖ fun _ _ _ ↦ le_rfl

/-- Continuous scalar coefficients on a compact parameter set are uniformly bounded. -/
lemma of_continuousOn {u : ℝ → ℂ} (hs : IsCompact s) (hu : ContinuousOn u s) :
    Bound s (fun t (_ : Sample n) ↦ u t) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hu
  exact of_le M fun t ht _ ↦ hM t ht

private lemma abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]

lemma fst (i : Fin n) : Bound s (fun _ (z : Sample n) ↦ (z.1 i : ℂ)) := by
  refine ⟨1 + X i ^ 2, 1, ?_, fun _ ↦ by simp, fun _ _ z ↦ ?_⟩
  · intro x
    simp only [map_add, map_one, map_pow, eval_X]
    positivity
  · simpa only [Complex.norm_real, Real.norm_eq_abs, map_add, map_one, map_pow, eval_X,
      mul_one] using abs_le_one_add_sq (z.1 i)

lemma snd (i : Fin n) : Bound s (fun _ (z : Sample n) ↦ (z.2 i : ℂ)) := by
  refine ⟨1, 1 + X i ^ 2, fun _ ↦ by simp, ?_, fun _ _ z ↦ ?_⟩
  · intro y
    simp only [map_add, map_one, map_pow, eval_X]
    positivity
  · simpa only [Complex.norm_real, Real.norm_eq_abs, map_add, map_one, map_pow, eval_X,
      one_mul] using abs_le_one_add_sq (z.2 i)

lemma add (hf : Bound s f) (hg : Bound s g) : Bound s (fun t z ↦ f t z + g t z) := by
  obtain ⟨P, Q, hP, hQ, hb⟩ := hf
  obtain ⟨R, S, hR, hS, hc⟩ := hg
  refine ⟨P + R, Q + S, fun x ↦ ?_, fun y ↦ ?_, fun t ht z ↦ ?_⟩
  · rw [map_add]
    exact add_nonneg (hP x) (hR x)
  · rw [map_add]
    exact add_nonneg (hQ y) (hS y)
  · refine (norm_add_le _ _).trans ((add_le_add (hb t ht z) (hc t ht z)).trans ?_)
    rw [map_add, map_add, add_mul, mul_add, mul_add]
    exact add_le_add (le_add_of_nonneg_right (mul_nonneg (hP _) (hS _)))
      (le_add_of_nonneg_left (mul_nonneg (hR _) (hQ _)))

lemma neg (hf : Bound s f) : Bound s (fun t z ↦ -f t z) :=
  hf.mono fun _ _ _ ↦ (norm_neg _).le

lemma sub (hf : Bound s f) (hg : Bound s g) : Bound s (fun t z ↦ f t z - g t z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma «conj» (hf : Bound s f) : Bound s (fun t z ↦ conj (f t z)) :=
  hf.mono fun _ _ _ ↦ (Complex.norm_conj _).le

lemma mul (hf : Bound s f) (hg : Bound s g) : Bound s (fun t z ↦ f t z * g t z) := by
  obtain ⟨P, Q, hP, hQ, hb⟩ := hf
  obtain ⟨R, S, hR, hS, hc⟩ := hg
  refine ⟨P * R, Q * S, fun x ↦ ?_, fun y ↦ ?_, fun t ht z ↦ ?_⟩
  · rw [map_mul]
    exact mul_nonneg (hP x) (hR x)
  · rw [map_mul]
    exact mul_nonneg (hQ y) (hS y)
  · rw [norm_mul, map_mul, map_mul, mul_mul_mul_comm]
    exact mul_le_mul (hb t ht z) (hc t ht z) (norm_nonneg _) (mul_nonneg (hP _) (hQ _))

lemma pow (hf : Bound s f) (k : ℕ) : Bound s (fun t z ↦ f t z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (n := n) (s := s) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma sum {ι : Type*} (u : Finset ι) {F : ι → ℝ → Sample n → ℂ}
    (h : ∀ i ∈ u, Bound s (F i)) : Bound s (fun t z ↦ ∑ i ∈ u, F i t z) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (n := n) (s := s) 0)
  | insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- One envelope works for all parameter values and all moment orders. -/
lemma moments (hf : Bound s f) :
    ∃ b : Sample n → ℝ, (∀ k : ℕ, Integrable (fun z ↦ b z ^ k) (law n)) ∧
      ∀ t ∈ s, ∀ z, ‖f t z‖ ≤ b z := by
  obtain ⟨P, Q, _, _, hb⟩ := hf
  refine ⟨fun z ↦ eval z.1 P * eval z.2 Q, fun k ↦ ?_, hb⟩
  simpa only [law, map_pow, mul_pow] using
    (integrable_eval (P ^ k)).mul_prod (integrable_eval (Q ^ k))

lemma envelope (hf : Bound s f) :
    ∃ b : Sample n → ℝ, Integrable b (law n) ∧ ∀ t ∈ s, ∀ z, ‖f t z‖ ≤ b z := by
  obtain ⟨b, hb, h⟩ := hf.moments
  exact ⟨b, by simpa only [pow_one] using hb 1, h⟩

lemma integrable {t : ℝ} (hf : Bound s f) (ht : t ∈ s) (hc : Continuous (f t)) :
    Integrable (f t) (law n) := by
  obtain ⟨_, hb, h⟩ := hf.envelope
  exact hb.mono' hc.aestronglyMeasurable (Eventually.of_forall (h t ht))

/-- Pass to an endpoint or an interior parameter limit under the fixed Gaussian law. -/
lemma tendsto_integral {l : Filter ℝ} [l.IsCountablyGenerated] {g : Sample n → ℂ}
    (hf : Bound s f) (hs : ∀ᶠ t in l, t ∈ s) (hc : ∀ t ∈ s, Continuous (f t))
    (h : ∀ z, Tendsto (fun t ↦ f t z) l (𝓝 (g z))) :
    Tendsto (fun t ↦ ∫ z, f t z ∂law n) l (𝓝 (∫ z, g z ∂law n)) := by
  obtain ⟨b, hb, hle⟩ := hf.envelope
  exact tendsto_integral_filter_of_dominated_convergence b
    (hs.mono fun t ht ↦ (hc t ht).aestronglyMeasurable)
    (hs.mono fun t ht ↦ Eventually.of_forall (hle t ht)) hb (Eventually.of_forall h)

/-- A local uniform bound on the derivative justifies differentiation of the expectation. -/
lemma hasDerivAt_integral {t : ℝ} (hf : Bound s f) (hg : Bound s g) (hs : s ∈ 𝓝 t)
    (hc : ∀ r ∈ s, Continuous (f r)) (hd : Continuous (g t))
    (h : ∀ z, ∀ r ∈ s, HasDerivAt (fun a ↦ f a z) (g r z) r) :
    HasDerivAt (fun a ↦ ∫ z, f a z ∂law n) (∫ z, g t z ∂law n) t := by
  obtain ⟨b, hb, hle⟩ := hg.envelope
  have ht := mem_of_mem_nhds hs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) hs
    (Filter.eventually_of_mem hs fun r hr ↦ (hc r hr).aestronglyMeasurable)
    (hf.integrable ht (hc t ht)) hd.aestronglyMeasurable
    (Eventually.of_forall fun z r hr ↦ hle r hr z) hb (Eventually.of_forall h)).2

/-- Substitution into a complex polynomial preserves a uniform polynomial majorant. -/
lemma eval {ι : Type*} {z : ℝ → Sample n → ι → ℂ} (P : MvPolynomial ι ℂ)
    (hz : ∀ i, Bound s (fun t x ↦ z t x i)) :
    Bound s (fun t x ↦ MvPolynomial.eval (z t x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (const (n := n) (s := s) a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (hz i)

end Bound
end Chaos.Core.Entropy
