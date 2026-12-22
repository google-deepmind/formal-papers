/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Granas–Dugundji Nonlinear Alternative via Schauder's Fixed-Point Theorem

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves the
Granas–Dugundji nonlinear alternative on closed convex subsets of real normed spaces using
`TauCeti.schauderFixedPoint_closedConvex_continuousOn` and a continuous `Metric.infDist` Urysohn
cutoff between the Leray–Schauder ray-solution locus and the complement of the relatively open
neighborhood. Neither boundedness of the convex set $C$ nor completeness of the ambient normed
space $X$ is required in the general theorems.

## Main results

- `TauCeti.granasDugundji_nonlinearAlternative_subtype`: the Granas–Dugundji nonlinear alternative
  for a continuous map $f : X \to X$ on the closure of an open subset $U$ of a closed convex
  subset $C \subseteq X$ containing $0$, with $f(\overline{U}) \subseteq C$ and compact
  $\overline{f(\overline{U})}$.
- `TauCeti.granasDugundji_nonlinearAlternative_relOpen`: ambient relatively-open formulation for
  $O \subseteq C$ with relative boundary $\overline{O} \setminus O$.
- `TauCeti.granasDugundji_nonlinearAlternative_bounded`: specialization to a bounded closed convex
  set $C$ and an operator sending bounded subsets of $C$ to relatively compact sets.
- `TauCeti.granasDugundji_nonlinearAlternative_open`,
  `TauCeti.granasDugundji_nonlinearAlternative_univ`: ambient open-neighborhood formulation for
  $0 \in U \subseteq X$ with frontier $\partial U$, and its full-space specialization $C = X$.
- `TauCeti.exists_witness_granasDugundji_empty_interior`,
  `TauCeti.exists_witness_granasDugundji_boundary_alternative`,
  `TauCeti.exists_counterexample_granasDugundji_without_zero`: non-vacuity realization on a closed
  convex subset of $\mathbb{R} \times \mathbb{R}$ with empty ambient interior, boundary-ray
  realization where the fixed-point alternative fails, and sharpness counterexample showing that the
  assumption $0 \in U$ cannot be omitted.

## References

- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003, Chapter II,
  Section 5, doi:10.1007/978-0-387-21593-8.
- R. P. Agarwal, M. Meehan, and D. O'Regan, *Fixed Point Theory and Applications*, Cambridge
  University Press, Cambridge, 2001, ISBN 9780521802505, doi:10.1017/cbo9780511543005.
- J. Leray and J. Schauder, *Topologie et équations fonctionnelles*, Ann. Sci. École Norm. Sup.
  **51** (1934), 45–78, doi:10.24033/asens.836.
* Tanzeela Kanwal, Azhar Hussain, İbrahim Avcı, Sina Etemad, Shahram Rezapour, et al., *Dynamics
  of a Model of Polluted Lakes via Fractal-Fractional Operators with Two Different Numerical
  Algorithms*, arXiv:2406.12856 (2024) (source licensed under CC BY 4.0).

## Tags

Granas–Dugundji alternative, Leray–Schauder alternative, Schauder fixed-point theorem,
nonlinear alternative, relatively open subset, Urysohn cutoff
-/

public section

open Filter Metric Set Topology

namespace TauCeti

section NonlinearAlternative

private lemma isClosed_rayLocus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {U : Set C} {f : X → X} (hf_cont : ContinuousOn f ((↑) '' closure U)) :
    IsClosed {y ∈ closure U | ∃ μ ∈ Set.Icc (0 : ℝ) 1, (y : X) = μ • f y} := by
  rw [← isSeqClosed_iff_isClosed]
  intro y_seq y hyA hy_lim
  have hy_cl : y ∈ closure U :=
    isClosed_closure.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ (hyA k).1)
  choose μ_seq hμ_mem hμ_eq using fun k ↦ (hyA k).2
  obtain ⟨μ, hμ, φ, hφ, hμ_lim⟩ := isCompact_Icc.tendsto_subseq hμ_mem
  have hy_val_lim : Tendsto (fun k ↦ (y_seq (φ k) : X)) atTop (𝓝 (y : X)) :=
    (continuous_subtypeVal.tendsto y).comp (hy_lim.comp hφ.tendsto_atTop)
  have hy_mem : ∀ k, (y_seq (φ k) : X) ∈ ((↑) : C → X) '' closure U :=
    fun k ↦ ⟨y_seq (φ k), (hyA (φ k)).1, rfl⟩
  have hf_lim : Tendsto (fun k ↦ f (y_seq (φ k) : X)) atTop (𝓝 (f (y : X))) :=
    (hf_cont (y : X) ⟨y, hy_cl, rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hy_val_lim, Eventually.of_forall hy_mem⟩)
  have hprod_lim : Tendsto (fun k ↦ μ_seq (φ k) • f (y_seq (φ k) : X)) atTop
      (𝓝 (μ • f (y : X))) :=
    hμ_lim.smul hf_lim
  have hsub_lim : Tendsto (fun k ↦ μ_seq (φ k) • f (y_seq (φ k) : X)) atTop (𝓝 (y : X)) :=
    hy_val_lim.congr fun k ↦ hμ_eq (φ k)
  exact ⟨hy_cl, μ, hμ, tendsto_nhds_unique hsub_lim hprod_lim⟩

private lemma exists_fixedPoint_rayCutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0C : (0 : X) ∈ C)
    {U : Set C} (hU : IsOpen U) (h0U : (⟨0, h0C⟩ : C) ∈ U) {f : X → X}
    (hf_cont : ContinuousOn f ((↑) '' closure U)) (hf_maps : MapsTo f ((↑) '' closure U) C)
    (hf_comp : IsCompact (closure (f '' ((↑) '' closure U))))
    (hA_sub : {y ∈ closure U | ∃ μ ∈ Set.Icc (0 : ℝ) 1, (y : X) = μ • f y} ⊆ U)
    (hUc : Uᶜ.Nonempty) :
    ∃ y ∈ (↑) '' closure U, f y = y := by
  -- Step 1: Embed `A` and `Uᶜ` as disjoint nonempty closed sets `A'`, `B'` in `X` and define `τ`.
  let A : Set C := {y ∈ closure U | ∃ μ ∈ Set.Icc (0 : ℝ) 1, (y : X) = μ • f y}
  let A' : Set X := ((↑) : C → X) '' A
  let B' : Set X := ((↑) : C → X) '' Uᶜ
  have hC_emb : IsClosedEmbedding ((↑) : C → X) := hC_closed.isClosedEmbedding_subtypeVal
  have hA'_closed : IsClosed A' := hC_emb.isClosed_iff_image_isClosed.1 (isClosed_rayLocus hf_cont)
  have hB'_closed : IsClosed B' := hC_emb.isClosed_iff_image_isClosed.1 hU.isClosed_compl
  have h0A : (⟨0, h0C⟩ : C) ∈ A :=
    ⟨subset_closure h0U, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hA'_ne : A'.Nonempty := ⟨0, ⟨⟨0, h0C⟩, h0A, rfl⟩⟩
  have hB'_ne : B'.Nonempty := hUc.image _
  have hdenom_pos : ∀ x : X, 0 < Metric.infDist x A' + Metric.infDist x B' := by
    intro x
    have h1 : 0 ≤ Metric.infDist x A' := Metric.infDist_nonneg
    have h2 : 0 ≤ Metric.infDist x B' := Metric.infDist_nonneg
    rcases lt_or_eq_of_le (add_nonneg h1 h2) with hpos | hzero
    · exact hpos
    · exfalso
      have h10 : Metric.infDist x A' = 0 := by linarith
      have h20 : Metric.infDist x B' = 0 := by linarith
      obtain ⟨a, haA, rfl⟩ := (hA'_closed.mem_iff_infDist_zero hA'_ne).2 h10
      obtain ⟨b, hbUc, hba⟩ := (hB'_closed.mem_iff_infDist_zero hB'_ne).2 h20
      have hab : a = b := Subtype.val_injective hba.symm
      exact hbUc (hab ▸ hA_sub haA)
  let τ : X → ℝ := fun x ↦ Metric.infDist x B' / (Metric.infDist x A' + Metric.infDist x B')
  have hτ_cont : Continuous τ :=
    (Metric.continuous_infDist_pt B').div
      ((Metric.continuous_infDist_pt A').add (Metric.continuous_infDist_pt B'))
      (fun x ↦ (hdenom_pos x).ne')
  have hτ_mem : ∀ x, τ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have hd : 0 < Metric.infDist x A' + Metric.infDist x B' := hdenom_pos x
    refine ⟨div_nonneg Metric.infDist_nonneg hd.le, (div_le_one hd).2 ?_⟩
    linarith [Metric.infDist_nonneg (x := x) (s := A')]
  have hτ_A' : ∀ x ∈ A', τ x = 1 := by
    intro x hx
    have h10 : Metric.infDist x A' = 0 := Metric.infDist_zero_of_mem hx
    have h2p : 0 < Metric.infDist x B' := by
      have hd := hdenom_pos x
      linarith
    simp only [τ, h10, zero_add, div_self h2p.ne']
  have hτ_B' : ∀ x ∈ B', τ x = 0 := by
    intro x hx
    have h20 : Metric.infDist x B' = 0 := Metric.infDist_zero_of_mem hx
    simp only [τ, h20, zero_div]
  -- Step 2: Extend `τ • f` by `0` outside `closure U` and verify Schauder's hypotheses on `C`.
  classical
  let g : X → X := fun x ↦ if x ∈ ((↑) : C → X) '' closure U then τ x • f x else 0
  have hg_maps : MapsTo g C C := by
    intro x _
    by_cases hxcl : x ∈ ((↑) : C → X) '' closure U
    · simp only [g, hxcl, ↓reduceIte]
      have hτx := hτ_mem x
      have hcomb : τ x • f x = (1 - τ x) • (0 : X) + τ x • f x := by
        rw [smul_zero, zero_add]
      rw [hcomb]
      exact hC_conv h0C (hf_maps hxcl) (sub_nonneg.2 hτx.2) hτx.1 (sub_add_cancel 1 (τ x))
    · simp only [g, hxcl, ↓reduceIte]
      exact h0C
  have hg_cont : ContinuousOn g C := by
    have hcl_closed : IsClosed (((↑) : C → X) '' closure U) :=
      hC_emb.isClosed_iff_image_isClosed.1 isClosed_closure
    have hg_cl : ContinuousOn g (((↑) : C → X) '' closure U) :=
      (hτ_cont.continuousOn.smul hf_cont).congr fun x hx ↦ by
        simp only [g, hx, ↓reduceIte]; rfl
    have hg_B' : ContinuousOn g B' :=
      (continuousOn_const (c := (0 : X))).congr fun x hx ↦ by
        by_cases hxcl : x ∈ ((↑) : C → X) '' closure U
        · simp only [g, hxcl, ↓reduceIte, hτ_B' x hx, zero_smul]
        · simp only [g, hxcl, ↓reduceIte]
    have hunion : (((↑) : C → X) '' closure U) ∪ B' = C := by
      ext x
      constructor
      · rintro (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) <;> exact y.property
      · intro hxC
        by_cases hxU : (⟨x, hxC⟩ : C) ∈ U
        · exact Or.inl ⟨⟨x, hxC⟩, subset_closure hxU, rfl⟩
        · exact Or.inr ⟨⟨x, hxC⟩, hxU, rfl⟩
    rw [← hunion]
    exact hg_cl.union_of_isClosed hg_B' hcl_closed hB'_closed
  have hg_comp : IsCompact (closure (g '' C)) := by
    let S : Set X :=
      insert 0 ((fun p : ℝ × X ↦ p.1 • p.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ closure (f '' ((↑) '' closure U))))
    have hS_comp : IsCompact S :=
      ((isCompact_Icc.prod hf_comp).image (continuous_fst.smul continuous_snd)).insert 0
    have hg_img : g '' C ⊆ S := by
      rintro _ ⟨x, -, rfl⟩
      by_cases hxcl : x ∈ ((↑) : C → X) '' closure U
      · right
        refine ⟨(τ x, f x), ⟨hτ_mem x, subset_closure (mem_image_of_mem f hxcl)⟩, ?_⟩
        simp only [g, hxcl, ↓reduceIte]
      · left
        simp only [g, hxcl, ↓reduceIte]
    exact hS_comp.of_isClosed_subset isClosed_closure (closure_minimal hg_img hS_comp.isClosed)
  -- Step 3: Apply Schauder's theorem to `g`; deduce the fixed point lies in `A'` where `τ = 1`.
  obtain ⟨y, -, hy_fix⟩ := schauderFixedPoint_closedConvex_continuousOn hC_closed hC_conv
    ⟨0, h0C⟩ hg_cont hg_maps hg_comp
  have hy_cl : y ∈ ((↑) : C → X) '' closure U := by
    by_contra hy_not
    have hy0 : y = 0 := by
      have hgy := hy_fix.eq
      simp only [g, hy_not, ↓reduceIte] at hgy
      exact hgy.symm
    exact hy_not ⟨⟨0, h0C⟩, subset_closure h0U, hy0.symm⟩
  have hy_smul : y = τ y • f y := by
    have hgy := hy_fix.eq
    simp only [g, hy_cl, ↓reduceIte] at hgy
    exact hgy.symm
  obtain ⟨y', hy'_cl, rfl⟩ := hy_cl
  have hy'_A : y' ∈ A := ⟨hy'_cl, τ (y' : X), hτ_mem _, hy_smul⟩
  have hτ_one : τ (y' : X) = 1 := hτ_A' _ ⟨y', hy'_A, rfl⟩
  rw [hτ_one, one_smul] at hy_smul
  exact ⟨(y' : X), ⟨y', hy'_cl, rfl⟩, hy_smul.symm⟩

/-- **Granas--Dugundji nonlinear alternative** (relative-open subtype form): let $C \subseteq X$
be a closed convex subset of a real normed space with $0 \in C$, let $U \subseteq C$ be open in
the subspace topology of $C$ with $0 \in U$, and let $f : X \to X$ be continuous on $\overline{U}$
(viewed in $X$) with $f(\overline{U}) \subseteq C$ and compact $\overline{f(\overline{U})}$. Then
either $f$ has a fixed point in $\overline{U}$, or there exist $y \in \partial_C U$ and
$\mu \in (0, 1)$ with $y = \mu f(y)$. Neither boundedness of $C$ nor completeness of $X$ is
required. -/
theorem granasDugundji_nonlinearAlternative_subtype {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0C : (0 : X) ∈ C)
    {U : Set C} (hU : IsOpen U) (h0U : (⟨0, h0C⟩ : C) ∈ U) {f : X → X}
    (hf_cont : ContinuousOn f ((↑) '' closure U))
    (hf_maps : MapsTo f ((↑) '' closure U) C)
    (hf_comp : IsCompact (closure (f '' ((↑) '' closure U)))) :
    (∃ y ∈ (↑) '' closure U, f y = y) ∨
      (∃ y ∈ (↑) '' frontier U, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y) := by
  let A : Set C := {y ∈ closure U | ∃ μ ∈ Set.Icc (0 : ℝ) 1, (y : X) = μ • f y}
  by_cases hAfr : (A ∩ frontier U).Nonempty
  · obtain ⟨y, hyA, hyfr⟩ := hAfr
    obtain ⟨μ, ⟨hμ0, hμ1⟩, hy_eq⟩ := hyA.2
    rcases eq_or_lt_of_le hμ0 with rfl | hμ0_pos
    · exfalso
      rw [zero_smul] at hy_eq
      have hy0 : y = ⟨0, h0C⟩ := Subtype.ext hy_eq
      have hyU : y ∈ U := hy0 ▸ h0U
      have hy_notU : y ∉ U := by
        have hfr := hyfr.2
        rwa [hU.interior_eq] at hfr
      exact hy_notU hyU
    · rcases eq_or_lt_of_le hμ1 with rfl | hμ1_lt
      · refine Or.inl ⟨(y : X), ⟨y, hyA.1, rfl⟩, ?_⟩
        rw [one_smul] at hy_eq
        exact hy_eq.symm
      · exact Or.inr ⟨(y : X), ⟨y, hyfr, rfl⟩, μ, ⟨hμ0_pos, hμ1_lt⟩, hy_eq⟩
  · have hA_sub : A ⊆ U := by
      intro y hyA
      by_contra hyU
      have hyfr : y ∈ frontier U := ⟨hyA.1, by rwa [hU.interior_eq]⟩
      exact hAfr ⟨y, hyA, hyfr⟩
    by_cases hUc : Uᶜ.Nonempty
    · exact Or.inl (exists_fixedPoint_rayCutoff hC_closed hC_conv h0C hU h0U hf_cont hf_maps
        hf_comp hA_sub hUc)
    · have hU_univ : U = univ := by
        rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
        exact hUc
      have himg_cl : ((↑) : C → X) '' closure U = C := by
        rw [hU_univ, closure_univ, image_univ, Subtype.range_coe]
      have hf_cont' : ContinuousOn f C := himg_cl ▸ hf_cont
      have hf_maps' : MapsTo f C C := fun x hx ↦ hf_maps (himg_cl.symm ▸ hx)
      have hf_comp' : IsCompact (closure (f '' C)) := himg_cl ▸ hf_comp
      obtain ⟨y, hyC, hyfix⟩ := schauderFixedPoint_closedConvex_continuousOn hC_closed hC_conv
        ⟨0, h0C⟩ hf_cont' hf_maps' hf_comp'
      exact Or.inl ⟨y, himg_cl.symm ▸ hyC, hyfix.eq⟩

/-- **Granas--Dugundji nonlinear alternative** (ambient relatively-open subset form): let
$C \subseteq X$ be closed and convex in a real normed space with $0 \in C$, and let
$O \subseteq C$ be relatively open in $C$ with $0 \in O$. If $f : X \to X$ is continuous on
$\overline{O}$, maps $\overline{O}$ into $C$, and has compact $\overline{f(\overline{O})}$, then
either $f$ has a fixed point in $\overline{O}$, or there exist $y \in \overline{O} \setminus O$ and
$\mu \in (0, 1)$ with $y = \mu f(y)$. Neither boundedness of $C$ nor completeness of $X$ is
required. -/
theorem granasDugundji_nonlinearAlternative_relOpen {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {O C : Set X}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0C : (0 : X) ∈ C)
    (hO_sub : O ⊆ C) (hO_open : IsOpen ((Subtype.val : C → X) ⁻¹' O))
    (h0O : (0 : X) ∈ O) {f : X → X} (hf_cont : ContinuousOn f (closure O))
    (hf_maps : MapsTo f (closure O) C)
    (hf_comp : IsCompact (closure (f '' closure O))) :
    (∃ y ∈ closure O, f y = y) ∨
      (∃ y ∈ closure O \ O, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y) := by
  let U : Set C := (Subtype.val : C → X) ⁻¹' O
  have himg_U : ((↑) : C → X) '' U = O := by
    rw [Subtype.image_preimage_val, inter_eq_right.2 hO_sub]
  have hC_emb : IsClosedEmbedding ((↑) : C → X) := hC_closed.isClosedEmbedding_subtypeVal
  have himg_cl : ((↑) : C → X) '' closure U = closure O := by
    apply Subset.antisymm
    · rw [← himg_U]
      exact image_closure_subset_closure_image continuous_subtypeVal
    · exact closure_minimal (himg_U ▸ image_mono subset_closure)
        (hC_emb.isClosed_iff_image_isClosed.1 isClosed_closure)
  have himg_fr : ((↑) : C → X) '' frontier U = closure O \ O := by
    rw [frontier, hO_open.interior_eq, image_sdiff Subtype.val_injective, himg_cl, himg_U]
  have hres := granasDugundji_nonlinearAlternative_subtype hC_closed hC_conv h0C hO_open
    h0O (himg_cl.symm ▸ hf_cont) (himg_cl.symm ▸ hf_maps) (himg_cl.symm ▸ hf_comp)
  rwa [himg_cl, himg_fr] at hres

/-- **Granas--Dugundji nonlinear alternative** (bounded convex domain specialization): let
$C \subseteq X$ be a closed, convex, and bounded subset of a real normed space with $0 \in C$,
let $U \subseteq C$ be open in $C$ with $0 \in U$, and let $f : X \to X$ be continuous on
$\overline{U}$, map $\overline{U}$ into $C$, and send bounded subsets of $C$ to sets with compact
closure. Then either $f$ has a fixed point in $\overline{U}$, or there exist $y \in \partial_C U$
and $\mu \in (0, 1)$ with $y = \mu f(y)$. -/
theorem granasDugundji_nonlinearAlternative_bounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C)
    (h0C : (0 : X) ∈ C) {U : Set C} (hU : IsOpen U) (h0U : (⟨0, h0C⟩ : C) ∈ U)
    {f : X → X} (hf_cont : ContinuousOn f ((↑) '' closure U))
    (hf_maps : MapsTo f ((↑) '' closure U) C)
    (hf_comp : ∀ s ⊆ C, Bornology.IsBounded s → IsCompact (closure (f '' s))) :
    (∃ y ∈ (↑) '' closure U, f y = y) ∨
      (∃ y ∈ (↑) '' frontier U, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y) :=
  granasDugundji_nonlinearAlternative_subtype hC_closed hC_conv h0C hU h0U hf_cont hf_maps
    (hf_comp _ (Subtype.coe_image_subset C _) (hC_bdd.subset (Subtype.coe_image_subset C _)))

/-- **Granas--Dugundji nonlinear alternative** (ambient open-set form): let $C \subseteq X$ be a
closed convex subset of a real normed space with $0 \in C$, and let $U \subseteq X$ be open in
$X$ with $0 \in U$. If $f : X \to X$ is continuous on $\overline{U}$, maps $\overline{U}$ into
$C$, and has compact $\overline{f(\overline{U})}$, then either $f$ has a fixed point in
$\overline{U}$, or there exist $y \in \partial U$ and $\mu \in (0, 1)$ with $y = \mu f(y)$. -/
theorem granasDugundji_nonlinearAlternative_open {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (h0C : (0 : X) ∈ C)
    {U : Set X} (hU : IsOpen U) (h0U : (0 : X) ∈ U) {f : X → X}
    (hf_cont : ContinuousOn f (closure U)) (hf_maps : MapsTo f (closure U) C)
    (hf_comp : IsCompact (closure (f '' closure U))) :
    (∃ y ∈ closure U, f y = y) ∨
      (∃ y ∈ frontier U, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y) := by
  have hO_open : IsOpen ((Subtype.val : C → X) ⁻¹' (U ∩ C)) := by
    have hpre : (Subtype.val : C → X) ⁻¹' (U ∩ C) = (Subtype.val : C → X) ⁻¹' U := by
      ext ⟨x, hx⟩
      simp
    rw [hpre]
    exact hU.preimage continuous_subtypeVal
  have hcl_sub : closure (U ∩ C) ⊆ closure U := closure_mono inter_subset_left
  have hcomp_sub : IsCompact (closure (f '' closure (U ∩ C))) :=
    hf_comp.of_isClosed_subset isClosed_closure (closure_mono (image_mono hcl_sub))
  rcases granasDugundji_nonlinearAlternative_relOpen hC_closed hC_conv h0C inter_subset_right
      hO_open ⟨h0U, h0C⟩ (hf_cont.mono hcl_sub) (hf_maps.mono_left hcl_sub) hcomp_sub with
    ⟨y, hycl, hyfix⟩ | ⟨y, ⟨hycl, hynot⟩, μ, hμ, hyeq⟩
  · exact Or.inl ⟨y, hcl_sub hycl, hyfix⟩
  · refine Or.inr ⟨y, ⟨hcl_sub hycl, ?_⟩, μ, hμ, hyeq⟩
    have hyC : y ∈ C := closure_minimal inter_subset_right hC_closed hycl
    have hynotU : y ∉ U := fun hyU ↦ hynot ⟨hyU, hyC⟩
    rwa [hU.interior_eq]

/-- **Granas--Dugundji nonlinear alternative** (full-space ambient open-set form): let
$U \subseteq X$ be an open neighborhood of $0$ in a real normed space $X$, and let $f : X \to X$
be continuous on $\overline{U}$ with compact $\overline{f(\overline{U})}$. Then either $f$ has a
fixed point in $\overline{U}$, or there exist $y \in \partial U$ and $\mu \in (0, 1)$ with
$y = \mu f(y)$. -/
theorem granasDugundji_nonlinearAlternative_univ {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    (hU : IsOpen U) (h0U : (0 : X) ∈ U) {f : X → X}
    (hf_cont : ContinuousOn f (closure U))
    (hf_comp : IsCompact (closure (f '' closure U))) :
    (∃ y ∈ closure U, f y = y) ∨
      (∃ y ∈ frontier U, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y) :=
  granasDugundji_nonlinearAlternative_open isClosed_univ convex_univ (mem_univ 0) hU h0U
    hf_cont (mapsTo_univ f (closure U)) hf_comp

end NonlinearAlternative

section Witnesses

/-- Non-vacuity witness on a closed convex set with empty ambient interior: in
$\mathbb{R} \times \mathbb{R}$, the horizontal segment $C = [-1, 1] \times \{0\}$ is closed and
convex with $0 \in C$ and $\mathrm{int}(C) = \emptyset$. On the relatively open neighborhood
$O = \{p \in C \mid |p_1| < 1 / 2\}$, the non-constant affine contraction
$f(x, y) = (-x / 2 + 1 / 4, 0)$ satisfies all hypotheses of
`granasDugundji_nonlinearAlternative_relOpen`, admits a fixed point in $\overline{O}$, and admits
no Leray--Schauder ray solution on $\overline{O} \setminus O$. -/
theorem exists_witness_granasDugundji_empty_interior :
    ∃ (C O : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ),
      IsClosed C ∧ Convex ℝ C ∧ (0 : ℝ × ℝ) ∈ C ∧ interior C = ∅ ∧
        O ⊆ C ∧ IsOpen ((Subtype.val : C → ℝ × ℝ) ⁻¹' O) ∧ (0 : ℝ × ℝ) ∈ O ∧
        ContinuousOn f (closure O) ∧ MapsTo f (closure O) C ∧
        IsCompact (closure (f '' closure O)) ∧
        f (0, 0) ≠ f (1 / 2, 0) ∧
        (∃ y ∈ closure O, f y = y) ∧
        (¬ ∃ y ∈ closure O \ O, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y) := by
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 = 0}
  let O : Set (ℝ × ℝ) := {p ∈ C | |p.1| < 1 / 2}
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1 / 2 + 1 / 4, 0)
  have hC_eq : C = Set.Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    ext p
    simp [C]
  have hC_comp : IsCompact C := by
    rw [hC_eq]
    exact isCompact_Icc.prod isCompact_singleton
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]
    exact (convex_Icc (-1 : ℝ) 1).prod (convex_singleton (0 : ℝ))
  have h0C : (0 : ℝ × ℝ) ∈ C := ⟨⟨by norm_num, by norm_num⟩, rfl⟩
  have hC_int : interior C = ∅ := by
    ext p
    simp only [mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    have hpC : p ∈ C := interior_subset hp
    have hq_mem : (p.1, ε / 2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hε, ?_⟩
      rw [hpC.2, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hqC : (p.1, ε / 2) ∈ C := interior_subset (hball hq_mem)
    have hq0 : ε / 2 = 0 := hqC.2
    linarith
  have hO_sub : O ⊆ C := fun _ h ↦ h.1
  have hO_open : IsOpen ((Subtype.val : C → ℝ × ℝ) ⁻¹' O) := by
    have hpre : (Subtype.val : C → ℝ × ℝ) ⁻¹' O =
        (fun p : C ↦ |p.val.1|) ⁻¹' Set.Iio (1 / 2 : ℝ) := by
      ext ⟨p, hp⟩
      simp [O]
    rw [hpre]
    exact isOpen_Iio.preimage (continuous_abs.comp (continuous_fst.comp continuous_subtypeVal))
  have h0O : (0 : ℝ × ℝ) ∈ O := ⟨h0C, by simp⟩
  have hcl_sub : closure O ⊆ {p : ℝ × ℝ | |p.1| ≤ 1 / 2 ∧ p.2 = 0} := by
    refine closure_minimal (fun p hp ↦ ⟨hp.2.le, hp.1.2⟩) ?_
    have hset_eq : {p : ℝ × ℝ | |p.1| ≤ 1 / 2 ∧ p.2 = 0} =
        ((fun x : ℝ ↦ |x|) ∘ Prod.fst) ⁻¹' Set.Iic (1 / 2 : ℝ) ∩ Prod.snd ⁻¹' {0} := by
      ext p
      simp
    rw [hset_eq]
    exact (isClosed_Iic.preimage (continuous_abs.comp continuous_fst)).inter
      (isClosed_singleton.preimage continuous_snd)
  have hf_cont_glob : Continuous f :=
    ((continuous_fst.neg.div_const 2).add continuous_const).prodMk continuous_const
  have hf_cont : ContinuousOn f (closure O) := hf_cont_glob.continuousOn
  have hf_maps : MapsTo f (closure O) C := by
    intro p hp
    obtain ⟨habs, _⟩ := hcl_sub hp
    rw [abs_le] at habs
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> dsimp only [f] <;> linarith
  have hcl_comp : IsCompact (closure O) :=
    hC_comp.of_isClosed_subset isClosed_closure (closure_minimal hO_sub hC_closed)
  have hf_comp : IsCompact (closure (f '' closure O)) := by
    have himg : IsCompact (f '' closure O) := hcl_comp.image hf_cont_glob
    rwa [himg.isClosed.closure_eq]
  have h_no_bdry : ¬ ∃ y ∈ closure O \ O, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y := by
    rintro ⟨y, ⟨hycl, hynot⟩, μ, ⟨hμ0, _⟩, hy_eq⟩
    obtain ⟨habs, _⟩ := hcl_sub hycl
    have hyC : y ∈ C := closure_minimal hO_sub hC_closed hycl
    have hnot_lt : ¬ |y.1| < 1 / 2 := fun hlt ↦ hynot ⟨hyC, hlt⟩
    have habs_eq : |y.1| = 1 / 2 := le_antisymm habs (not_lt.1 hnot_lt)
    have hfst : y.1 = μ * (-y.1 / 2 + 1 / 4) := congrArg Prod.fst hy_eq
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 habs_eq with hy1 | hy1
    · rw [hy1] at hfst
      linarith
    · rw [hy1] at hfst
      nlinarith
  have h_alt := granasDugundji_nonlinearAlternative_relOpen hC_closed hC_conv h0C hO_sub hO_open
    h0O hf_cont hf_maps hf_comp
  have h_fix : ∃ y ∈ closure O, f y = y := h_alt.resolve_right h_no_bdry
  refine ⟨C, O, f, hC_closed, hC_conv, h0C, hC_int, hO_sub, hO_open, h0O, hf_cont, hf_maps,
    hf_comp, ?_, h_fix, h_no_bdry⟩
  intro heq
  have hfst := congrArg Prod.fst heq
  norm_num [f] at hfst

/-- Non-vacuity witness for the Leray--Schauder boundary alternative: on the open unit interval
$U = (-1, 1) \subseteq \mathbb{R}$, the constant map $f(x) = 2$ satisfies every hypothesis of
`granasDugundji_nonlinearAlternative_univ` while admitting no fixed point in $[-1, 1]$ and
realizing the boundary ray alternative at $y = 1 \in \partial U$ with $\mu = 1 / 2$. -/
theorem exists_witness_granasDugundji_boundary_alternative :
    ∃ (U : Set ℝ) (f : ℝ → ℝ),
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContinuousOn f (closure U) ∧
        IsCompact (closure (f '' closure U)) ∧
        (¬ ∃ y ∈ closure U, f y = y) ∧
        (∃ y ∈ frontier U, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y) := by
  let U : Set ℝ := Metric.ball (0 : ℝ) 1
  let f : ℝ → ℝ := fun _ ↦ 2
  have hU : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : ℝ) ∈ U := Metric.mem_ball_self zero_lt_one
  have hf_cont : ContinuousOn f (closure U) := continuousOn_const
  have hf_comp : IsCompact (closure (f '' closure U)) :=
    (isCompact_singleton (x := (2 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨_, _, hy⟩ ↦ hy.symm) isClosed_singleton)
  have h_no_fix : ¬ ∃ y ∈ closure U, f y = y := by
    rintro ⟨y, hycl, hfy⟩
    have hy1 : dist y 0 ≤ 1 := Metric.mem_closedBall.1 (closure_ball_subset_closedBall hycl)
    rw [Real.dist_eq, sub_zero] at hy1
    have hy2 : (2 : ℝ) = y := hfy
    linarith [(abs_le.1 hy1).2, hy2]
  have h_alt := granasDugundji_nonlinearAlternative_univ hU h0U hf_cont hf_comp
  exact ⟨U, f, hU, h0U, hf_cont, hf_comp, h_no_fix, h_alt.resolve_left h_no_fix⟩

/-- Sharpness counterexample showing that the hypothesis $0 \in U$ cannot be dropped from the
Granas--Dugundji nonlinear alternative: on $C = [-2, 2] \subseteq \mathbb{R}$ and the nonempty
relatively open set $U = \{x \in C \mid 1 < x\}$ (which omits $0$), the constant map $f(x) = -1$
satisfies every other hypothesis yet admits neither a fixed point in $\overline{U}$ nor a
boundary solution $y = \mu f(y)$ on $\partial_C U$ with $\mu \in (0, 1)$. -/
theorem exists_counterexample_granasDugundji_without_zero :
    ∃ (C : Set ℝ) (h0C : (0 : ℝ) ∈ C) (U : Set C) (f : ℝ → ℝ),
      IsClosed C ∧ Convex ℝ C ∧ IsOpen U ∧ U.Nonempty ∧ (⟨0, h0C⟩ : C) ∉ U ∧
        ContinuousOn f ((↑) '' closure U) ∧ MapsTo f ((↑) '' closure U) C ∧
        IsCompact (closure (f '' ((↑) '' closure U))) ∧
        ¬ ((∃ y ∈ (↑) '' closure U, f y = y) ∨
          (∃ y ∈ (↑) '' frontier U, ∃ μ ∈ Set.Ioo (0 : ℝ) 1, y = μ • f y)) := by
  let C : Set ℝ := Set.Icc (-2 : ℝ) 2
  have h0C : (0 : ℝ) ∈ C := by norm_num [C]
  let U : Set C := {x : C | (1 : ℝ) < x}
  let f : ℝ → ℝ := fun _ ↦ -1
  have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtypeVal
  have hU_ne : U.Nonempty := ⟨⟨2, by norm_num [C]⟩, by norm_num [U]⟩
  have h0_notU : (⟨0, h0C⟩ : C) ∉ U := by norm_num [U]
  have hmaps : MapsTo f ((↑) '' closure U) C := fun _ _ ↦ by norm_num [C, f]
  have hcomp : IsCompact (closure (f '' ((↑) '' closure U))) :=
    (isCompact_singleton (x := (-1 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨_, _, hy⟩ ↦ hy.symm) isClosed_singleton)
  have hcl_ge : ∀ y ∈ ((↑) : C → ℝ) '' closure U, (1 : ℝ) ≤ y := by
    rintro y ⟨x, hxcl, rfl⟩
    have hsub : closure U ⊆ {x : C | (1 : ℝ) ≤ x} :=
      closure_minimal (fun z (hz : (1 : ℝ) < z) ↦ (hz.le : (1 : ℝ) ≤ z))
        (isClosed_Ici.preimage continuous_subtypeVal)
    exact hsub hxcl
  refine ⟨C, h0C, U, f, isClosed_Icc, convex_Icc (-2) 2, hU_open, hU_ne, h0_notU,
    continuousOn_const, hmaps, hcomp, ?_⟩
  rintro (⟨y, hycl, hfy⟩ | ⟨y, hyfr, μ, hμ, hyeq⟩)
  · have hy1 := hcl_ge y hycl
    have hf1 : (-1 : ℝ) = y := hfy
    linarith [hf1]
  · obtain ⟨x, hxfr, rfl⟩ := hyfr
    have hx1 := hcl_ge x ⟨x, frontier_subset_closure hxfr, rfl⟩
    have hμ_eq : (x : ℝ) = μ * (-1) := hyeq
    linarith [hμ.1]

end Witnesses

end TauCeti
