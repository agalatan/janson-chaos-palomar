module

public import Chaos.Core.EntropyReal
public import Chaos.Core.EntropyCompact
public import Chaos.Core.EntropySplit
public import Chaos.Core.PhaseBox
public import Chaos.Core.EntropyNonconstant

@[expose] public section

/-!
# A positive lower bound independent of regularization

Restrict the scale to [2,3]. Integrating the fresh pair first recovers a
strictly positive lower bound on each slice. Lower semicontinuity then makes
the bound uniform over the scale interval. No limit of strict inequalities is used.

Agent-ID: codex-4db8 · #1203
-/

noncomputable section
namespace Chaos.Core.Entropy
open EntropyKernel Complex MeasureTheory ProbabilityTheory MvPolynomial
open scoped NNReal

variable {n d : ℕ} {F : MvPolynomial (Fin n) ℝ} {q ε : ℝ}

theorem Flow.integrable_mass (f : Flow n) (hq : 1 ≤ q) :
    Integrable (fun x ↦ mass (f.h q x) (f.a q x) (f.reg q)) (law n) := by
  have he := f.reg_pos hq
  have hs : IsCompact ({q} : Set ℝ) := isCompact_singleton
  have ht : q ∈ ({q} : Set ℝ) := Set.mem_singleton q
  have ha := f.regular_val hs f.A
  have hh : Continuous (f.h q) := (f.regular_val hs f.H).continuous ht
  have hc : Continuous (f.a q) := ha.continuous ht
  have hi := ((((ha.pow 2).integrable ht).norm.const_mul (2 : ℝ)).mul_const
    (f.reg q ^ 2)).div_const (f.reg q ^ 3)
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · unfold mass
    apply Continuous.aestronglyMeasurable
    exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _ he)]
    simp only [norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ he.le (le_add_of_nonneg_left (sq_nonneg _)) 3)

def oldZ (q : ℝ) (x : Sample n) (i : Fin n) : ℂ := ellipse 1 q (x.1 i) (x.2 i)

def oldVal (P : MvPolynomial (Fin n) ℝ) (q : ℝ) (x : Sample n) : ℂ :=
  eval (oldZ q x) (MvPolynomial.map ofRealHom P)

def amp (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (q : ℝ) (x : Sample n) : ℂ :=
  oldVal (gam F F) q x - d

theorem old_cont (P : MvPolynomial (Fin n) ℝ) :
    Continuous (Function.uncurry (oldVal P)) :=
  (MvPolynomial.continuous_eval _).comp (continuous_pi fun i ↦ by
    change Continuous (fun p : ℝ × Sample n ↦ ellipse 1 p.1 (p.2.1 i) (p.2.2 i))
    unfold ellipse major minor
    fun_prop)

theorem fresh_val (hF : WienerChaos d F) (hd : 0 < d) (he : 0 < ε)
    (q : ℝ) (p : Sample n × ℝ × ℝ) (P : MvPolynomial (Fin n) ℝ) :
    (freshFlow hF hd he).val (oldVars n P) q (prepend p) = oldVal P q p.1 := by
  change eval _ (rename Fin.succ (MvPolynomial.map ofRealHom P)) = _
  rw [eval_rename]
  have hz : (freshFlow hF hd he).Z q (prepend p) ∘ Fin.succ = oldZ q p.1 := by
    funext i
    simp [Flow.Z, freshFlow, freshWeight, prepend, oldZ]
  rw [hz]
  rfl

theorem split_mass (hF : WienerChaos d F) (hd : 0 < d) (he : 0 < ε)
    (q : ℝ) (p : Sample n × ℝ × ℝ) :
    let f := freshFlow hF hd he
    mass (f.h q (prepend p)) (f.a q (prepend p)) (f.reg q) =
      mass (PhaseBox.shift (oldVal F q p.1) (major d q) (minor d q) p.2)
        (amp F d q p.1) (ε * q ^ d) := by
  let f := freshFlow hF hd he
  have hz : f.Z q (prepend p) 0 = ellipse d q p.2.1 p.2.2 := by
    simp [Flow.Z, f, freshFlow, freshWeight, prepend]
  have hh : f.h q (prepend p) =
      PhaseBox.shift (oldVal F q p.1) (major d q) (minor d q) p.2 := by
    change eval (f.Z q (prepend p)) (oldVars n F + C I * X 0) = _
    rw [map_add, map_mul, eval_C, eval_X, hz]
    change f.val (oldVars n F) q (prepend p) + _ = _
    rw [fresh_val hF hd he q p F]
    unfold PhaseBox.shift ellipse
    push_cast
    rw [mul_add, mul_assoc I (minor d q : ℂ), ← mul_assoc I I, I_mul_I]
    ring
  have ha : f.a q (prepend p) = amp F d q p.1 := by
    have hs : f.A = oldVars n (gam F F) - d := freshPoly_square F d
    unfold Flow.a Flow.val
    rw [hs, map_sub, map_natCast]
    exact congrArg (· - (d : ℂ)) (fresh_val hF hd he q p (gam F F))
  change mass (f.h q (prepend p)) (f.a q (prepend p)) _ = _
  rw [hh, ha]
  rfl

private theorem amp_support (hF : WienerChaos d F) (hd : 1 < d) (hv : gaussE n (F ^ 2) = 1)
    (hq : 1 < q) : 0 < law n (Function.support (amp F d q)) := by
  have hc : Continuous (amp F d q) :=
    ((old_cont (gam F F)).comp (Continuous.prodMk_right q)).sub continuous_const
  refine hc.isOpen_support.measure_pos (law n) ?_
  obtain ⟨x, hx⟩ := hF.exists_gamma_ne hd hv
  let p : Sample n := (fun i ↦ x i / major 1 q, 0)
  have he : oldZ q p = fun i ↦ (x i : ℂ) := by
    funext i
    simp only [oldZ, p, ellipse, Pi.zero_apply, ofReal_zero, mul_zero, add_zero,
      ← ofReal_mul, mul_div_cancel₀ _ (major_pos 1 hq.le).ne']
  refine ⟨p, ?_⟩
  rw [Function.mem_support, amp, oldVal, he, eval_map]
  have ht : eval₂ ofRealHom (fun i ↦ (x i : ℂ)) (gam F F) = (eval x (gam F F) : ℂ) :=
    (eval₂_comp ofRealHom x _).symm
  rw [ht]
  exact sub_ne_zero.mpr (by exact_mod_cast hx)

private def lowerFn (F : MvPolynomial (Fin n) ℝ) (d : ℕ) (q : ℝ) (x : Sample n) : ℝ :=
  PhaseBox.lower (oldVal F q x) (amp F d q x) (major d q) (minor d q)

private theorem lower_bound {h A : Sample n → ℂ} {a b e : ℝ} {K : Sample (n+1) → ℝ}
    (hh : Continuous h) (hA : Continuous A) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (heu : e ≤ 1) (hs : 0 < law n (Function.support A))
    (hi : Integrable K (law (n+1)))
    (hk : ∀ p, K (prepend p) = mass (PhaseBox.shift (h p.1) a b p.2) (A p.1) e) :
    0 < (∫ x, PhaseBox.lower (h x) (A x) a b ∂law n) ∧
      (∫ x, PhaseBox.lower (h x) (A x) a b ∂law n) ≤ ∫ x, K x ∂law (n+1) := by
  have hi' := (integrable_comp_prepend K).mpr hi
  rw [← integral_comp_prepend K, funext hk]
  rw [funext hk] at hi'
  exact PhaseBox.integrated_mass (μ := law n) (ε := fun _ ↦ e)
    (a := fun _ ↦ a) (b := fun _ ↦ b) (h := h) (A := A)
    hh.measurable hA.measurable measurable_const measurable_const
    (Filter.Eventually.of_forall fun _ ↦ ha) (Filter.Eventually.of_forall fun _ ↦ hb)
    (Filter.Eventually.of_forall fun _ ↦ ⟨he, heu⟩) hs hi'

private theorem lower_nonneg (h A : ℂ) (a b : ℝ) : 0 ≤ PhaseBox.lower h A a b := by
  unfold PhaseBox.lower
  positivity

private theorem cont_q {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {g : α → β → γ} (hc : Continuous (Function.uncurry g)) (x : β) :
    Continuous (fun q ↦ g q x) := hc.comp (Continuous.prodMk_left x)

private theorem cont_x {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {g : α → β → γ} (hc : Continuous (Function.uncurry g)) (q : α) :
    Continuous (g q) := hc.comp (Continuous.prodMk_right q)

private theorem lower_pos_le (hF : WienerChaos d F) (hd : 1 < d)
    (hv : gaussE n (F ^ 2) = 1) (he : 0 < ε) (he' : ε ≤ 1 / 3 ^ d)
    (hq : q ∈ Set.Icc (2:ℝ) 3) :
    let f := freshFlow hF (by omega) he
    0 < (∫ x, lowerFn F d q x ∂law n) ∧
      (∫ x, lowerFn F d q x ∂law n) ≤
        ∫ x, mass (f.h q x) (f.a q x) (f.reg q) ∂law (n+1) := by
  let f := freshFlow hF (by omega) he
  have ht : 1 < q := lt_of_lt_of_le (by norm_num) hq.1
  have hq0 : 0 < q := zero_lt_one.trans ht
  have hu : ε * q ^ d ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq.2 d) he.le).trans ?_
    exact (le_div_iff₀ (by positivity : 0 < (3:ℝ) ^ d)).mp he'
  have hh := cont_x (old_cont F) q
  have ha : Continuous (amp F d q) :=
    (cont_x (old_cont (gam F F)) q).sub (continuous_const (y := (d : ℂ)))
  unfold lowerFn
  exact lower_bound (h := oldVal F q) (A := amp F d q) (a := major d q) (b := minor d q) (e := ε * q ^ d) (K := fun x ↦ mass (f.h q x) (f.a q x) (f.reg q))
    hh ha (major_pos d ht.le) (minor_pos (by omega : 0 < d) ht)
    (mul_pos he (pow_pos hq0 d)) hu (amp_support hF hd hv ht)
    (f.integrable_mass ht.le) (split_mass hF (by omega) he q)

set_option maxHeartbeats 600000 in
/-- After integrating the fresh coordinates, a lower bound survives uniformly
in both the interior scale and all sufficiently small regularizations. -/
theorem uniform_mass (hF : WienerChaos d F) (hd : 1 < d) (hv : gaussE n (F ^ 2) = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 / 3 ^ d → ∀ q ∈ Set.Icc (2:ℝ) 3,
      let f := freshFlow hF (by omega) he
      c ≤ ∫ x, mass (f.h q x) (f.a q x) (f.reg q) ∂law (n+1) := by
  have hp (q : ℝ) (hq : q ∈ Set.Icc (2:ℝ) 3) : 0 < ∫ x, lowerFn F d q x ∂law n :=
    (lower_pos_le hF hd hv (ε := 1 / 3 ^ d) (by positivity) le_rfl hq).1
  have hi (q : ℝ) (hq : q ∈ Set.Icc (2:ℝ) 3) : Integrable (lowerFn F d q) (law n) :=
    Integrable.of_integral_ne_zero (hp q hq).ne'
  have hn (q : ℝ) (_ : q ∈ Set.Icc (2:ℝ) 3) (x : Sample n) : 0 ≤ lowerFn F d q x :=
    lower_nonneg _ _ _ _
  have hc (x : Sample n) : ContinuousOn (fun q ↦ lowerFn F d q x) (Set.Icc (2:ℝ) 3) := by
    have hh := cont_q (old_cont F) x
    have ha : Continuous (fun q ↦ amp F d q x) :=
      (cont_q (old_cont (gam F F)) x).sub (continuous_const (y := (d : ℂ)))
    have hm : Continuous (major d) := by unfold major; fun_prop
    have hb : Continuous (minor d) := by unfold minor; fun_prop
    have h₁ : ∀ t ∈ Set.Icc (2:ℝ) 3, major d t ≠ 0 :=
      fun t ht ↦ (major_pos _ (le_trans (by norm_num) ht.1)).ne'
    have h₂ : ∀ t ∈ Set.Icc (2:ℝ) 3, minor d t ≠ 0 :=
      fun t ht ↦ (minor_pos (by omega) (lt_of_lt_of_le (by norm_num) ht.1)).ne'
    have hg : Continuous (gaussianPDFReal 0 1) := by
      rw [gaussianPDFReal_def]
      fun_prop
    unfold lowerFn PhaseBox.lower
    have hw : ∀ t ∈ Set.Icc (2:ℝ) 3, 27 * max 1 (max (major d t) (minor d t)) ^ 2 ≠ 0 :=
      fun t _ ↦ by positivity
    have hu := ((continuous_im.comp hh).neg.continuousOn.div₀ hm.continuousOn h₁).abs
    have hv' := ((continuous_re.comp hh).continuousOn.div₀ hb.continuousOn h₂).abs
    have hg' := hg.comp_continuousOn ((hu.sup hv').add (continuousOn_const (c := (1 : ℝ))))
    exact (((continuousOn_const (c := (8 : ℝ))).mul (hg'.pow 2)).mul (ha.norm.pow 2).continuousOn).div₀
      (by fun_prop) hw
  have hsc := lowerSemicontinuousOn_integral hi hn hc
  obtain ⟨r, hr, hmin⟩ := hsc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num)) isCompact_Icc
  exact ⟨_, hp r hr, fun _ he he' _ hq ↦ (isMinOn_iff.mp hmin _ hq).trans
    (lower_pos_le hF hd hv he he' hq).2⟩

end Chaos.Core.Entropy
