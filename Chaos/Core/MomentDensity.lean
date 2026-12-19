module

public import Mathlib

@[expose] public section

/-!
# Density of cubic resolvents

Under the change of variables `x = 1 / (1 + s)`, the ratios to the kernel
at scale one are scalar multiples of `(1 + t x)⁻³`, for `t ≥ 0`.
Differentiating in the Banach algebra of continuous functions on the unit
interval puts every monomial in their closed linear span.

Agent-ID: codex-4db8 · #1216
-/

open Filter Set Topology

noncomputable section
namespace Chaos.Core.Moments

open scoped unitInterval

private def coord : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private def resolvent (t : ℝ) : C(I, ℝ) := Ring.inverse (1 + t • coord)

private lemma coord_unit {t : ℝ} (ht : 0 ≤ t) : IsUnit (1 + t • coord) := by
  refine ContinuousMap.isUnit_iff_forall_ne_zero _ |>.mpr fun x ↦ ?_
  change (1 : ℝ) + t * x.val ≠ 0
  exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht x.property.1)).ne'

private lemma resolvent_apply {t : ℝ} (ht : 0 ≤ t) (x : I) :
    resolvent t x = (1 + t * x.val)⁻¹ := by
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (coord_unit ht)) x
  change (1 + t * x.val) * resolvent t x = 1 at h
  exact eq_inv_of_mul_eq_one_right h

private lemma deriv_resolvent {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt resolvent (-(resolvent t * coord * resolvent t)) t := by
  have h : HasDerivAt (fun u : ℝ ↦ 1 + u • coord) coord t := by
    simpa using ((hasDerivAt_id' t).smul_const coord).const_add (1 : C(I, ℝ))
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ C(I, ℝ) (resolvent t) (resolvent t))
      (1 + t • coord) := by
    unfold resolvent
    obtain ⟨u, hu⟩ := coord_unit ht
    rw [← hu, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  exact hi.comp_hasDerivAt t h

private def term (n : ℕ) (t : ℝ) : C(I, ℝ) := coord ^ n * resolvent t ^ (n + 3)

private lemma deriv_term (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (term n) (-((n : ℝ) + 3) • term (n + 1) t) t := by
  convert! ((deriv_resolvent ht).fun_pow (n + 3)).const_mul (coord ^ n) using 1
  unfold term
  rw [Algebra.smul_def, map_neg, map_add, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_ofNat,
    show n + 3 - 1 = n + 2 from rfl]
  ring

private def kernels : Submodule ℝ C(I, ℝ) :=
  Submodule.span ℝ (range fun t : Ici (0 : ℝ) ↦ term 0 t.val)

private lemma term_mem (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    term n t ∈ kernels.topologicalClosure := by
  induction n generalizing t with
  | zero =>
    exact kernels.le_topologicalClosure (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
  | succ n ih =>
    have hn : -((n : ℝ) + 3) ≠ 0 := neg_ne_zero.mpr (by positivity)
    apply (kernels.topologicalClosure.smul_mem_iff hn).mp
    apply kernels.isClosed_topologicalClosure.mem_of_tendsto
      (deriv_term n ht).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact kernels.topologicalClosure.smul_mem _
      (kernels.topologicalClosure.sub_mem (ih (add_nonneg ht (le_of_lt hu))) (ih ht))

private lemma continuous_mem (g : C(I, ℝ)) : g ∈ kernels.topologicalClosure := by
  have hp : (polynomialFunctions I : Set C(I, ℝ)) ⊆ (kernels.topologicalClosure : Set C(I, ℝ)) := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    change Polynomial.toContinuousMapOnAlgHom I p ∈ kernels.topologicalClosure
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact kernels.topologicalClosure.add_mem hp hq
    | monomial n a =>
      have he : Polynomial.toContinuousMapOnAlgHom I (Polynomial.monomial n a) =
          a • term n 0 := by
        ext x
        simp [term, coord, resolvent_apply le_rfl]
      rw [he]
      exact kernels.topologicalClosure.smul_mem a (term_mem n le_rfl)
  exact closure_minimal hp kernels.isClosed_topologicalClosure
    (continuousMap_mem_polynomialFunctions_closure 0 1 g)

private lemma interval_approx (g : C(I, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (b t : Fin m → ℝ), (∀ i, 0 ≤ t i) ∧
      ∀ x : I, |g x - ∑ i, b i * ((1 + t i * x.val)⁻¹) ^ 3| ≤ ε := by
  classical
  obtain ⟨h, hh, hd⟩ := Metric.mem_closure_iff.mp
    (show g ∈ closure (kernels : Set C(I, ℝ)) from continuous_mem g) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show h ∈ Submodule.span ℝ (range fun t : Ici (0 : ℝ) ↦ term 0 t.val) from hh)
  let e := (Fintype.equivFin ↥c.support).symm
  have hs : ∑ i, c (e i).val • term 0 (e i).val.val = h := by
    rw [Equiv.sum_comp e (fun x : ↥c.support ↦ c x.val • term 0 x.val.val),
      Finset.univ_eq_attach, Finset.sum_attach c.support (fun i ↦ c i • term 0 i.val)]
    exact hc
  refine ⟨_, fun i ↦ c (e i).val, fun i ↦ (e i).val.val, fun i ↦ (e i).val.property, fun x ↦ ?_⟩
  have hx : |g x - h x| ≤ ε := by
    rw [dist_eq_norm] at hd
    exact (ContinuousMap.norm_coe_le_norm (g - h) x).trans hd.le
  have hx' := congrArg (ContinuousMap.evalAlgHom ℝ ℝ x) hs
  rw [map_sum] at hx'
  simp only [ContinuousMap.evalAlgHom_apply, ContinuousMap.smul_apply, smul_eq_mul, term,
    pow_zero, one_mul, zero_add, ContinuousMap.pow_apply] at hx'
  refine le_of_eq_of_le ?_ hx
  congr 2
  rw [← hx']
  exact Finset.sum_congr rfl fun i _ ↦ by rw [resolvent_apply (e i).val.property]

private lemma compactify {g : ℝ → ℝ} (hg : Continuous g) (hlim : Tendsto g atTop (𝓝 0)) :
    ∃ G : C(I, ℝ), ∀ x : I, x.val ≠ 0 → G x = g (x.val⁻¹ - 1) := by
  let G := Function.update (fun x : ℝ ↦ g (x⁻¹ - 1)) 0 0
  have hc : ContinuousOn G I := by
    intro x hx
    by_cases h : x = 0
    · subst x
      apply continuousWithinAt_update_same.mpr
      have ht : Tendsto (fun u : ℝ ↦ u⁻¹ - 1) (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_inv_nhdsGT_zero
      exact (hlim.comp ht).mono_left (nhdsWithin_mono _ fun y hy ↦
        lt_of_le_of_ne hy.1.1 (Ne.symm hy.2))
    · have hcont : ContinuousAt (fun y : ℝ ↦ g (y⁻¹ - 1)) x :=
        hg.continuousAt.comp ((continuousAt_id.inv₀ h).sub continuousAt_const)
      refine (hcont.congr ?_).continuousWithinAt
      filter_upwards [eventually_ne_nhds h] with z hz
      exact (Function.update_of_ne hz 0 (fun y : ℝ ↦ g (y⁻¹ - 1))).symm
  exact ⟨⟨fun x ↦ G x, continuousOn_iff_continuous_domRestrict.mp hc⟩,
    fun x hx ↦ Function.update_of_ne hx 0 (fun y : ℝ ↦ g (y⁻¹ - 1))⟩

private lemma scale_term {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (b : ℝ) :
    b * ((1 + t * (s + 1)⁻¹)⁻¹) ^ 3 =
      (s + 1) ^ 3 * (b / (2 * (1 + t) ^ 2) * (2 * (1 + t) ^ 2 / (s + (1 + t)) ^ 3)) := by
  have he : 1 + t * (s + 1)⁻¹ = (s + (1 + t)) / (s + 1) := by
    field_simp
    ring
  rw [he, inv_div]
  field_simp

/-- Finite linear combinations of cubic resolvents approximate any continuous test
decaying faster than the kernel at scale one, with error measured in units of that kernel. -/
theorem kernel_density {f : ℝ → ℝ} (hf : Continuous f)
    (hlim : Tendsto (fun s ↦ (s + 1) ^ 3 * f s) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c a : Fin m → ℝ), (∀ i, 0 < a i) ∧
      ∀ s : ℝ, 0 ≤ s →
        |f s - ∑ i, c i * (2 * a i ^ 2 / (s + a i) ^ 3)| ≤ ε * (2 * 1 ^ 2 / (s + 1) ^ 3) := by
  obtain ⟨G, hG⟩ := compactify (by fun_prop) hlim
  obtain ⟨m, b, t, ht, h⟩ := interval_approx G (show 0 < ε * 2 by positivity)
  refine ⟨m, fun i ↦ b i / (2 * (1 + t i) ^ 2), fun i ↦ 1 + t i,
    fun i ↦ add_pos_of_pos_of_nonneg one_pos (ht i), fun s hs ↦ ?_⟩
  have hp : 0 < s + 1 := by positivity
  let x : I := ⟨(s + 1)⁻¹, inv_nonneg.mpr hp.le, inv_le_one_of_one_le₀ (by linarith)⟩
  have hxs : x.val⁻¹ - 1 = s := by simp [x]
  have hx := h x
  rw [hG x (inv_ne_zero hp.ne'), hxs] at hx
  have he : ∑ i, b i * ((1 + t i * x.val)⁻¹) ^ 3 =
      (s + 1) ^ 3 * ∑ i, b i / (2 * (1 + t i) ^ 2) *
        (2 * (1 + t i) ^ 2 / (s + (1 + t i)) ^ 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ scale_term hs (ht i) (b i)
  rw [he, ← mul_sub, abs_mul, abs_of_pos (pow_pos hp 3)] at hx
  rw [one_pow, mul_one, ← mul_div_assoc, le_div_iff₀ (pow_pos hp 3), mul_comm]
  exact hx

/-- A kernel combination above the test everywhere on the nonnegative axis,
with the same weighted error bound. -/
theorem kernel_majorant {f : ℝ → ℝ} (hf : Continuous f)
    (hlim : Tendsto (fun s ↦ (s + 1) ^ 3 * f s) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c a : Fin m → ℝ), (∀ i, 0 < a i) ∧
      ∀ s : ℝ, 0 ≤ s →
        0 ≤ (∑ i, c i * (2 * a i ^ 2 / (s + a i) ^ 3)) - f s ∧
        (∑ i, c i * (2 * a i ^ 2 / (s + a i) ^ 3)) - f s ≤ ε * (2 * 1 ^ 2 / (s + 1) ^ 3) := by
  obtain ⟨m, c, a, ha, h⟩ := kernel_density hf hlim (half_pos hε)
  refine ⟨m + 1, Fin.cons (ε / 2) c, Fin.cons 1 a, fun i ↦ Fin.cases one_pos ha i, fun s hs ↦ ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  obtain ⟨hl, hu⟩ := abs_le.mp (h s hs)
  constructor <;> linarith only [hl, hu]

end Chaos.Core.Moments
