module

public import Chaos.Core.EntropyGrowth
public import Chaos.Core.EntropyScale

@[expose] public section

/-!
# Regular Gaussian integrands for the entropy interpolation

Polynomial domination is uniform in the parameter. Continuity here concerns the sample
variables at each fixed parameter, so endpoint continuity in the parameter is a separate step.

Agent-ID: codex-4db8 · #1203
-/

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Chaos.Core.Entropy

variable {n : ℕ} {s : Set ℝ} {f g : ℝ → Sample n → ℂ}

/-- A continuous function of the sample with a uniform polynomial majorant. -/
def Regular (s : Set ℝ) (f : ℝ → Sample n → ℂ) : Prop :=
  Bound s f ∧ ∀ t ∈ s, Continuous (f t)

namespace Regular

lemma bound (hf : Regular s f) : Bound s f := hf.1

lemma continuous {t : ℝ} (hf : Regular s f) (ht : t ∈ s) : Continuous (f t) := hf.2 t ht

lemma integrable {t : ℝ} (hf : Regular s f) (ht : t ∈ s) : Integrable (f t) (law n) :=
  hf.bound.integrable ht (hf.continuous ht)

lemma restrict {u : Set ℝ} (hf : Regular s f) (hu : u ⊆ s) : Regular u f :=
  ⟨hf.bound.restrict hu, fun _ ht ↦ hf.continuous (hu ht)⟩

lemma const (c : ℂ) : Regular s (fun _ (_ : Sample n) ↦ c) :=
  ⟨Bound.const c, fun _ _ ↦ continuous_const⟩

lemma of_continuousOn {u : ℝ → ℂ} (hs : IsCompact s) (hu : ContinuousOn u s) :
    Regular s (fun t (_ : Sample n) ↦ u t) :=
  ⟨Bound.of_continuousOn hs hu, fun _ _ ↦ continuous_const⟩

lemma fst (i : Fin n) : Regular s (fun _ (z : Sample n) ↦ (z.1 i : ℂ)) :=
  ⟨Bound.fst i, fun _ _ ↦ by fun_prop⟩

lemma snd (i : Fin n) : Regular s (fun _ (z : Sample n) ↦ (z.2 i : ℂ)) :=
  ⟨Bound.snd i, fun _ _ ↦ by fun_prop⟩

lemma add (hf : Regular s f) (hg : Regular s g) : Regular s (fun t z ↦ f t z + g t z) :=
  ⟨hf.bound.add hg.bound, fun _ ht ↦ (hf.continuous ht).add (hg.continuous ht)⟩

lemma sub (hf : Regular s f) (hg : Regular s g) : Regular s (fun t z ↦ f t z - g t z) :=
  ⟨hf.bound.sub hg.bound, fun _ ht ↦ (hf.continuous ht).sub (hg.continuous ht)⟩

lemma mul (hf : Regular s f) (hg : Regular s g) : Regular s (fun t z ↦ f t z * g t z) :=
  ⟨hf.bound.mul hg.bound, fun _ ht ↦ (hf.continuous ht).mul (hg.continuous ht)⟩

lemma neg (hf : Regular s f) : Regular s (fun t z ↦ -f t z) :=
  ⟨hf.bound.neg, fun _ ht ↦ (hf.continuous ht).neg⟩

lemma pow (hf : Regular s f) (k : ℕ) : Regular s (fun t z ↦ f t z ^ k) :=
  ⟨hf.bound.pow k, fun _ ht ↦ (hf.continuous ht).pow k⟩

lemma «conj» (hf : Regular s f) : Regular s (fun t z ↦ conj (f t z)) :=
  ⟨hf.bound.conj, fun _ ht ↦ Complex.continuous_conj.comp (hf.continuous ht)⟩

lemma sum {ι : Type*} (u : Finset ι) {F : ι → ℝ → Sample n → ℂ}
    (h : ∀ i ∈ u, Regular s (F i)) : Regular s (fun t z ↦ ∑ i ∈ u, F i t z) :=
  ⟨Bound.sum u (fun i hi ↦ (h i hi).bound),
    fun _ ht ↦ continuous_finsetSum u fun i hi ↦ (h i hi).continuous ht⟩

lemma eval {ι : Type*} {z : ℝ → Sample n → ι → ℂ} (P : MvPolynomial ι ℂ)
    (hz : ∀ i, Regular s (fun t x ↦ z t x i)) :
    Regular s (fun t x ↦ MvPolynomial.eval (z t x) P) :=
  ⟨Bound.eval P (fun i ↦ (hz i).bound), fun _ ht ↦
    (MvPolynomial.continuous_eval P).comp (continuous_pi fun i ↦ (hz i).continuous ht)⟩

/-- A positive lower bound on the denominator controls the reciprocal uniformly. -/
lemma div (hf : Regular s f) (hg : Regular s g) {δ : ℝ} (hδ : 0 < δ)
    (hgδ : ∀ t ∈ s, ∀ z, δ ≤ ‖g t z‖) : Regular s (fun t z ↦ f t z / g t z) := by
  have hi : Bound s (fun t z ↦ (g t z)⁻¹) := by
    refine Bound.of_le δ⁻¹ fun t ht z ↦ ?_
    rw [norm_inv]
    exact inv_anti₀ hδ (hgδ t ht z)
  refine ⟨by simpa only [div_eq_mul_inv] using hf.bound.mul hi, fun t ht ↦ ?_⟩
  exact (hf.continuous ht).div₀ (hg.continuous ht)
    fun z ↦ norm_pos_iff.mp (hδ.trans_le (hgδ t ht z))

/-- The ellipse has no singularity at the real boundary. -/
lemma ellipse (hs : IsCompact s) (w : Fin n → ℕ) (i : Fin n) :
    Regular s (fun q z ↦ Entropy.ellipse (w i) q (z.1 i) (z.2 i)) := by
  have ha : Continuous (fun q ↦ (major (w i) q : ℂ)) := by unfold major; fun_prop
  have hb : Continuous (fun q ↦ (minor (w i) q : ℂ)) := by unfold minor; fun_prop
  exact ((of_continuousOn hs ha.continuousOn).mul (fst i)).add
    (((const Complex.I).mul (of_continuousOn hs hb.continuousOn)).mul (snd i))

/-- On compact subsets of the open range, each speed coefficient is continuous. -/
lemma speed (hs : IsCompact s) (hs1 : ∀ q ∈ s, 1 < q) (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (i : Fin n) :
    Regular s (fun q z ↦ Entropy.speed (w i) q (z.1 i) (z.2 i)) := by
  have coeff (u : ℝ → ℝ) (hu : Continuous u) (hp : ∀ q ∈ s, 0 < u q) :
      ContinuousOn (fun q : ℝ ↦ (w i : ℂ) * (q : ℂ) ^ (w i - 1) / (4 * u q)) s := by
    refine ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun q hq ↦ ?_
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (hp q hq).ne')
  have ha := coeff (major (w i)) (by unfold major; fun_prop)
    (fun q hq ↦ major_pos _ (hs1 q hq).le)
  have hb := coeff (minor (w i)) (by unfold minor; fun_prop)
    (fun q hq ↦ minor_pos (hw i) (hs1 q hq))
  exact ((of_continuousOn hs ha).mul (fst i)).add
    (((const Complex.I).mul (of_continuousOn hs hb)).mul (snd i))

end Regular
end Chaos.Core.Entropy
