module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Zero Sets of Real-Analytic Functions

This module establishes the topological and measure-theoretic smallness of zero sets of
non-identically-zero analytic functions (Mityagin's theorem and its Haar-measure generalization):

1. Over any nontrivially normed field `𝕜`, the zero set of an analytic function on a preconnected
   set that does not vanish identically has empty interior
   (`AnalyticOnNhd.interior_setOf_eq_zero_eq_empty`).
2. In one variable over any second-countable nontrivially normed field `𝕜`, the zero set is
   countable (`AnalyticOnNhd.countable_setOf_eq_zero`).
3. On `Fin n → ℝ` with Lebesgue measure (`AnalyticOnNhd.volume_setOf_eq_zero_pi`) and, more
   generally, on any finite-dimensional real normed space equipped with an additive Haar measure
   (`AnalyticOnNhd.measure_setOf_eq_zero`), the zero set of a non-identically-zero real-analytic
   function on a preconnected set has measure zero.
4. Concrete witnesses in `Fin 2 → ℝ` verify the positive conclusion for `(x 0) ^ 2 - (x 1) ^ 2`
   and sharpness of the non-identically-zero hypothesis on the open unit square.

## Main declarations

* `AnalyticOnNhd.interior_setOf_eq_zero_eq_empty`: the zero set of a non-identically-zero analytic
  function on a preconnected set has empty interior.
* `AnalyticOnNhd.countable_setOf_eq_zero`: in one variable over a second-countable nontrivially
  normed field, the zero set of a non-identically-zero analytic function on a preconnected set is
  countable.
* `AnalyticOnNhd.volume_setOf_eq_zero_pi`: Mityagin's theorem on `Fin n → ℝ` with Lebesgue measure.
* `AnalyticOnNhd.measure_setOf_eq_zero`: Haar-measure zero-set theorem on finite-dimensional real
  normed spaces.
* `AnalyticOnNhd.volume_and_interior_setOf_sq_sub_sq_eq_zero`: positive witness in `ℝ²`.
* `AnalyticOnNhd.volume_and_interior_setOf_zero_fun_unitBox`: negative sharpness witness in `ℝ²`.

## References

* Francesco Calabrò, Gianluca Fabiani, Constantinos Siettos, *Extreme learning machine
  collocation for the numerical solution of elliptic PDEs with sharp gradients*,
  arXiv:2012.05871 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace AnalyticOnNhd

/-- If `f : E → F` is analytic on a neighborhood of every point of a preconnected set `U` over a
nontrivially normed field `𝕜` and does not vanish identically on `U`, then its zero set
`{x ∈ U | f x = 0}` has empty interior. -/
theorem interior_setOf_eq_zero_eq_empty
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (hconn : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0) :
    interior {x ∈ U | f x = 0} = ∅ := by
  by_contra h
  obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp h
  have hyU : y ∈ U := (interior_subset hy).1
  have hfeq : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact (interior_subset hz).2
  obtain ⟨x, hxU, hfx⟩ := hne
  exact hfx (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hyU hfeq hxU)

/-- If `f : 𝕜 → F` is analytic on a neighborhood of every point of a preconnected set `U` in a
second-countable nontrivially normed field `𝕜` and does not vanish identically on `U`, then its
zero set `{x ∈ U | f x = 0}` is countable. -/
theorem countable_setOf_eq_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [SecondCountableTopology 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {U : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hconn : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0) :
    {x ∈ U | f x = 0}.Countable := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hconn with hzero | hcod
  · obtain ⟨x, hxU, hfx⟩ := hne
    exact False.elim (hfx (hzero hxU))
  · have hdis : DiscreteTopology {x ∈ U | f x = 0} := by
      rw [discreteTopology_subtype_iff]
      rintro x ⟨hxU, _⟩
      have hmem := (mem_codiscreteWithin.mp hcod) x hxU
      rw [disjoint_principal_right] at hmem
      rw [← disjoint_iff, disjoint_principal_right]
      filter_upwards [hmem] with y hy hyZ
      exact hy ⟨hyZ.1, fun hne' ↦ hne' hyZ.2⟩
    exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

/-- Continuous linear map inserting a scalar at coordinate `0` and zeros elsewhere in
`Fin (n + 1) → ℝ`. -/
private def consHeadCLM (n : ℕ) : ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Fin.cases (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0) i

/-- Continuous linear map inserting `0` at coordinate `0` and shifting `y : Fin n → ℝ` to the tail
coordinates in `Fin (n + 1) → ℝ`. -/
private def consTailCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Fin.cases 0 (fun j ↦ ContinuousLinearMap.proj j) i

private lemma consHeadCLM_add_consTailCLM {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    consHeadCLM n t + consTailCLM n y = Fin.cons (α := fun _ ↦ ℝ) t y := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [consHeadCLM, consTailCLM]

private lemma analyticAt_finCons_left {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) s y) t := by
  have hfun : (fun s : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) s y) =
      fun s ↦ consHeadCLM n s + consTailCLM n y := by
    ext s i
    exact congrFun (consHeadCLM_add_consTailCLM s y).symm i
  rw [hfun]
  exact ((consHeadCLM n).analyticAt t).add analyticAt_const

private lemma analyticAt_finCons_right {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    AnalyticAt ℝ (fun z : Fin n → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t z) y := by
  have hfun : (fun z : Fin n → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) t z) =
      fun z ↦ consHeadCLM n t + consTailCLM n z := by
    ext z i
    exact congrFun (consHeadCLM_add_consTailCLM t z).symm i
  rw [hfun]
  exact analyticAt_const.add ((consTailCLM n).analyticAt y)

private lemma continuous_finCons {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · simpa using continuous_fst
  · intro j
    simpa [Function.comp_def] using (continuous_apply j).comp continuous_snd

/-- Inductive open-box case of Mityagin's theorem on `Fin n → ℝ`. -/
private theorem volume_setOf_eq_zero_pi_box :
    ∀ {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : (Fin n → ℝ) → F} {a b : Fin n → ℝ},
      AnalyticOnNhd ℝ f (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) →
      (∃ x ∈ Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)), f x ≠ 0) →
      (volume : Measure (Fin n → ℝ))
        {x ∈ Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)) | f x = 0} = 0
  | 0, F, _, _, f, a, b, _, hne => by
    obtain ⟨x₀, _, hfx₀⟩ := hne
    have hempty : {x ∈ Set.univ.pi (fun i : Fin 0 ↦ Set.Ioo (a i) (b i)) | f x = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _
      rw [Subsingleton.elim x x₀]
      exact hfx₀
    rw [hempty, measure_empty]
  | n + 1, F, _, _, f, a, b, hf, hne => by
    let B : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)
    let I₀ : Set ℝ := Set.Ioo (a 0) (b 0)
    let B' : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (a i.succ) (b i.succ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he_apply : ∀ x : Fin (n + 1) → ℝ, e x = (x 0, fun i : Fin n ↦ x i.succ) := by
      intro x
      exact Prod.ext rfl rfl
    let Z : Set (Fin (n + 1) → ℝ) := {x ∈ B | f x = 0}
    let Z' : Set (ℝ × (Fin n → ℝ)) :=
      {p ∈ I₀ ×ˢ B' | f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) = 0}
    have hpre : e ⁻¹' Z' = Z := by
      ext x
      have hx_eq : Fin.cons (α := fun _ ↦ ℝ) (x 0) (fun i : Fin n ↦ x i.succ) = x := by
        ext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      simp only [mem_preimage, he_apply, Z', Z, B, I₀, B', mem_ofPred_eq, mem_prod, mem_univ_pi,
        hx_eq, Fin.forall_fin_succ]
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hvol_eq : (volume : Measure (Fin (n + 1) → ℝ)) Z = (volume.prod volume) Z' := by
      rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding]
    have hmem_B : ∀ {t : ℝ} {y : Fin n → ℝ},
        t ∈ I₀ → y ∈ B' → Fin.cons (α := fun _ ↦ ℝ) t y ∈ B := by
      intro t y ht hy
      simp only [B, mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨ht, fun i ↦ hy i trivial⟩
    have hZ'_meas : MeasurableSet Z' := by
      have hopen_prod : IsOpen (I₀ ×ˢ B') :=
        isOpen_Ioo.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
      have hcont : ContinuousOn
          (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)) (I₀ ×ˢ B') :=
        hf.continuousOn.comp continuous_finCons.continuousOn fun p hp ↦ hmem_B hp.1 hp.2
      have hopen_ne : IsOpen ((I₀ ×ˢ B') ∩
          (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)) ⁻¹' ({0}ᶜ)) :=
        hcont.isOpen_inter_preimage hopen_prod isOpen_compl_singleton
      have hdiff : Z' = (I₀ ×ˢ B') \ ((I₀ ×ˢ B') ∩
          (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)) ⁻¹' ({0}ᶜ)) := by
        ext p
        simp [Z']
      rw [hdiff]
      exact hopen_prod.measurableSet.diff hopen_ne.measurableSet
    obtain ⟨x₀, hx₀B, hfx₀⟩ := hne
    let t₀ : ℝ := x₀ 0
    let y₀ : Fin n → ℝ := fun i ↦ x₀ i.succ
    have ht₀ : t₀ ∈ I₀ := hx₀B 0 trivial
    have hy₀ : y₀ ∈ B' := fun i _ ↦ hx₀B i.succ trivial
    have hx₀_eq : Fin.cons (α := fun _ ↦ ℝ) t₀ y₀ = x₀ := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    let h₀ : (Fin n → ℝ) → F := fun y ↦ f (Fin.cons (α := fun _ ↦ ℝ) t₀ y)
    have hh₀_an : AnalyticOnNhd ℝ h₀ B' := fun y hy ↦
      (hf (Fin.cons (α := fun _ ↦ ℝ) t₀ y) (hmem_B ht₀ hy)).comp (analyticAt_finCons_right t₀ y)
    have hh₀_ne : ∃ y ∈ B', h₀ y ≠ 0 := ⟨y₀, hy₀, by simpa [h₀, hx₀_eq] using hfx₀⟩
    have hbad_null : (volume : Measure (Fin n → ℝ)) {y ∈ B' | h₀ y = 0} = 0 :=
      volume_setOf_eq_zero_pi_box hh₀_an hh₀_ne
    have hae_slice : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)),
        (volume : Measure ℝ) ((fun t : ℝ ↦ (t, y)) ⁻¹' Z') = 0 := by
      have hae : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y ∉ {y ∈ B' | h₀ y = 0} :=
        ae_iff.mpr (by simpa using hbad_null)
      filter_upwards [hae] with y hy
      by_cases hyB' : y ∈ B'
      · have hne_y : h₀ y ≠ 0 := fun hzero ↦ hy ⟨hyB', hzero⟩
        have hslice_eq : (fun t : ℝ ↦ (t, y)) ⁻¹' Z' =
            {t ∈ I₀ | f (Fin.cons (α := fun _ ↦ ℝ) t y) = 0} := by
          ext t
          simp [Z', hyB']
        rw [hslice_eq]
        have hφ_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ f (Fin.cons (α := fun _ ↦ ℝ) t y)) I₀ :=
          fun t ht ↦ AnalyticAt.comp (g := f) (f := fun s : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) s y)
            (hf (Fin.cons (α := fun _ ↦ ℝ) t y) (hmem_B ht hyB')) (analyticAt_finCons_left t y)
        have hφ_ctbl : {t ∈ I₀ | f (Fin.cons (α := fun _ ↦ ℝ) t y) = 0}.Countable :=
          hφ_an.countable_setOf_eq_zero isPreconnected_Ioo ⟨t₀, ht₀, hne_y⟩
        exact hφ_ctbl.measure_zero volume
      · have hempty : (fun t : ℝ ↦ (t, y)) ⁻¹' Z' = ∅ := by
          ext t
          simp [Z', hyB']
        simp [hempty]
    rw [hvol_eq, Measure.prod_apply_symm hZ'_meas]
    simpa using lintegral_congr_ae hae_slice

/-- Mityagin's zero-set theorem on `Fin n → ℝ` for complete targets. -/
private theorem volume_setOf_eq_zero_pi_complete {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (Fin n → ℝ) → F} {U : Set (Fin n → ℝ)}
    (hf : AnalyticOnNhd ℝ f U) (hconn : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0) :
    (volume : Measure (Fin n → ℝ)) {x ∈ U | f x = 0} = 0 := by
  obtain ⟨x₀, hx₀U, hfx₀⟩ := hne
  let V : Set (Fin n → ℝ) := connectedComponentIn {y | AnalyticAt ℝ f y} x₀
  have hV_open : IsOpen V := (isOpen_analyticAt ℝ f).connectedComponentIn
  have hV_conn : IsPreconnected V := isPreconnected_connectedComponentIn
  have hUV : U ⊆ V := hconn.subset_connectedComponentIn hx₀U hf
  have hfV : AnalyticOnNhd ℝ f V := connectedComponentIn_subset _ _
  have hneV : ∃ x ∈ V, f x ≠ 0 := ⟨x₀, hUV hx₀U, hfx₀⟩
  let QBox : (Fin n → ℚ) × (Fin n → ℚ) → Set (Fin n → ℝ) :=
    fun pq ↦ Set.univ.pi fun i ↦ Set.Ioo (pq.1 i : ℝ) (pq.2 i : ℝ)
  let I := {pq : (Fin n → ℚ) × (Fin n → ℚ) // QBox pq ⊆ V}
  have hcover : {x ∈ U | f x = 0} ⊆ ⋃ pq : I, {x ∈ QBox pq.val | f x = 0} := by
    rintro x ⟨hxU, hfx⟩
    have hxV : x ∈ V := hUV hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open x hxV
    have hlt : ∀ i : Fin n, ∃ p : ℚ, x i - ε < (p : ℝ) ∧ (p : ℝ) < x i :=
      fun i ↦ exists_rat_btwn (sub_lt_self (x i) hε)
    have hgt : ∀ i : Fin n, ∃ q : ℚ, x i < (q : ℝ) ∧ (q : ℝ) < x i + ε :=
      fun i ↦ exists_rat_btwn (lt_add_of_pos_right (x i) hε)
    choose p hp_lo hp_hi using hlt
    choose q hq_lo hq_hi using hgt
    have hsub : QBox (p, q) ⊆ V := by
      intro y hy
      refine hball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, abs_lt]
      have hyi := hy i trivial
      constructor
      · linarith [hp_lo i, hyi.1]
      · linarith [hq_hi i, hyi.2]
    refine mem_iUnion.mpr ⟨⟨(p, q), hsub⟩, ?_, hfx⟩
    intro i _
    exact ⟨hp_hi i, hq_lo i⟩
  refine measure_mono_null hcover (measure_iUnion_null fun pq ↦ ?_)
  rcases (QBox pq.val).eq_empty_or_nonempty with hemp | hnonemp
  · simp [hemp]
  · have hne_box : ∃ x ∈ QBox pq.val, f x ≠ 0 := by
      by_contra h
      push Not at h
      have hsub_zero : QBox pq.val ⊆ {x ∈ V | f x = 0} := fun x hx ↦ ⟨pq.property hx, h x hx⟩
      have hopen_box : IsOpen (QBox pq.val) := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      have hsub_int : QBox pq.val ⊆ interior {x ∈ V | f x = 0} :=
        interior_maximal hsub_zero hopen_box
      rw [hfV.interior_setOf_eq_zero_eq_empty hV_conn hneV, subset_empty_iff] at hsub_int
      exact hnonemp.ne_empty hsub_int
    exact volume_setOf_eq_zero_pi_box (hfV.mono pq.property) hne_box

/-- **Mityagin's zero-set theorem on `Fin n → ℝ`**: if `f : (Fin n → ℝ) → F` is real-analytic on
a neighborhood of every point of a preconnected set `U ⊆ Fin n → ℝ` and does not vanish identically
on `U`, then its zero set `{x ∈ U | f x = 0}` has Lebesgue measure zero. -/
theorem volume_setOf_eq_zero_pi {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℝ) → F} {U : Set (Fin n → ℝ)}
    (hf : AnalyticOnNhd ℝ f U) (hconn : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0) :
    (volume : Measure (Fin n → ℝ)) {x ∈ U | f x = 0} = 0 := by
  let ι : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hι_inj : Function.Injective ι := UniformSpace.Completion.coe_injective F
  have hcomp : AnalyticOnNhd ℝ (ι ∘ f) U := fun x hx ↦ (ι.analyticAt (f x)).comp (hf x hx)
  have hne' : ∃ x ∈ U, (ι ∘ f) x ≠ 0 := by
    obtain ⟨x, hxU, hfx⟩ := hne
    exact ⟨x, hxU, fun h ↦ hfx (hι_inj (by simpa [Function.comp_apply] using h))⟩
  have hset : {x ∈ U | (ι ∘ f) x = 0} = {x ∈ U | f x = 0} := by
    ext x
    simp only [mem_ofPred_eq, Function.comp_apply]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ hι_inj (by simpa using h), fun h ↦ by simp [h]⟩
  rw [← hset]
  exact volume_setOf_eq_zero_pi_complete hcomp hconn hne'

/-- **Haar-measure zero-set theorem for real-analytic functions**: if `E` is a finite-dimensional
real normed space equipped with an additive Haar measure `μ`, `F` is a real normed space, and
`f : E → F` is real-analytic on a neighborhood of every point of a preconnected set `U ⊆ E` without
vanishing identically on `U`, then `μ {x ∈ U | f x = 0} = 0`. -/
theorem measure_setOf_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd ℝ f U) (hconn : IsPreconnected U) (hne : ∃ x ∈ U, f x ≠ 0) :
    μ {x ∈ U | f x = 0} = 0 := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let g : (Fin (Module.finrank ℝ E) → ℝ) → F := f ∘ e.symm
  have hg : AnalyticOnNhd ℝ g (e '' U) := by
    rintro _ ⟨x, hxU, rfl⟩
    exact (by simpa using hf x hxU : AnalyticAt ℝ f (e.symm (e x))).comp
      (e.symm.toContinuousLinearMap.analyticAt (e x))
  have hconn' : IsPreconnected (e '' U) := hconn.image e e.continuous.continuousOn
  have hne' : ∃ y ∈ e '' U, g y ≠ 0 := by
    obtain ⟨x, hxU, hfx⟩ := hne
    exact ⟨e x, mem_image_of_mem e hxU, by simpa [g] using hfx⟩
  have hvol : (volume : Measure (Fin (Module.finrank ℝ E) → ℝ)) {y ∈ e '' U | g y = 0} = 0 :=
    hg.volume_setOf_eq_zero_pi hconn' hne'
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hac : μ.map e ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure (μ.map e) volume
  have hmap_zero : (μ.map e) {y ∈ e '' U | g y = 0} = 0 := hac hvol
  have hpre : e ⁻¹' {y ∈ e '' U | g y = 0} = {x ∈ U | f x = 0} := by
    ext x
    simp [g]
  rw [← hpre]
  simpa [Homeomorph.toMeasurableEquiv_coe] using
    (e.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) {y ∈ e '' U | g y = 0}).symm.trans
      hmap_zero

/-- Positive witness in `ℝ²`: the real-analytic polynomial `(x 0) ^ 2 - (x 1) ^ 2` vanishes on a
nonempty set of Lebesgue measure zero with empty interior. -/
theorem volume_and_interior_setOf_sq_sub_sq_eq_zero :
    (volume : Measure (Fin 2 → ℝ))
        {x ∈ (Set.univ : Set (Fin 2 → ℝ)) | (x 0) ^ 2 - (x 1) ^ 2 = 0} = 0 ∧
      interior {x ∈ (Set.univ : Set (Fin 2 → ℝ)) | (x 0) ^ 2 - (x 1) ^ 2 = 0} = ∅ := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
  have hf : AnalyticOnNhd ℝ f Set.univ := fun x _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt x).pow 2).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt x).pow 2)
  have hne : ∃ x ∈ (Set.univ : Set (Fin 2 → ℝ)), f x ≠ 0 := by
    refine ⟨![1, 0], mem_univ _, ?_⟩
    simp [f]
  exact ⟨hf.volume_setOf_eq_zero_pi isPreconnected_univ hne,
    hf.interior_setOf_eq_zero_eq_empty isPreconnected_univ hne⟩

/-- Negative sharpness witness in `ℝ²`: when the non-identically-zero hypothesis is dropped, the
zero function on the open unit square `(0, 1)²` has zero set of Lebesgue measure `1` (hence
nonzero) and nonempty interior. -/
theorem volume_and_interior_setOf_zero_fun_unitBox :
    (volume : Measure (Fin 2 → ℝ))
        {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) |
          (0 : (Fin 2 → ℝ) → ℝ) x = 0} = 1 ∧
      (interior {x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) |
          (0 : (Fin 2 → ℝ) → ℝ) x = 0}).Nonempty := by
  let U : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1
  have hset : {x ∈ U | (0 : (Fin 2 → ℝ) → ℝ) x = 0} = U := by
    ext x
    simp
  rw [hset]
  constructor
  · simp [U, Real.volume_pi_Ioo]
  · have hopen : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    rw [hopen.interior_eq]
    refine ⟨fun _ ↦ (1 : ℝ) / 2, fun _ _ ↦ ?_⟩
    norm_num

end AnalyticOnNhd
