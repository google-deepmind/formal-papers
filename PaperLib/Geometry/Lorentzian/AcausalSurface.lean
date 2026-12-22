/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Chronology

import PaperLib.Geometry.Lorentzian.ChronologyPushUp
import PaperLib.Geometry.Lorentzian.HalfInextendibleCurve
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import PaperLib.Geometry.Lorentzian.TimelikeFlow

/-!
# Acausal Hypersurfaces, Edge Points, and Causal Push-Up

Develops acausal subsets, edge sets (`edgeSet`), acausal hypersurfaces and edgeless acausal sets,
Lipschitz causal futures and pasts (`J^±`), O'Neill's causal push-up theorem for acausal sets
(`J^±(S) \ S ⊆ I^±(S)` away from `edge(S)`), and a 2D Minkowski non-vacuity witness, under
standard Lean axioms.

## Main declarations

* `Manifold.IsAcausal`: acausality with respect to locally Lipschitz future-pointing causal curves.
* `Manifold.edgeSet`: O'Neill's edge set of a subset `S ⊆ X`.
* `Manifold.IsAcausalHypersurface`, `Manifold.IsEdgelessAcausal`: acausal hypersurfaces (`S`
  disjoint from `edgeSet τ_or S`) and edgeless acausal sets (`edgeSet τ_or S = ∅`), including
  level sets of time functions (`Manifold.edgeSet_levelSet_eq_empty`).
* `Manifold.lipCausalFuture`, `Manifold.lipCausalPast`, `Manifold.lipCausalFutureSet`,
  `Manifold.lipCausalPastSet`: Lipschitz causal futures and pasts `J^±(x)` and `J^±(S)`.
* `Manifold.mem_chronoFutureSet_of_lipCausalLe_not_mem_edgeSet`,
  `Manifold.lipCausalFutureSet_diff_subset_chronoFutureSet`,
  `Manifold.lipCausalPastSet_diff_subset_chronoPastSet`: O'Neill Proposition 14.29
  (`J^±(S) \ S ⊆ I^±(S)`).
* `Manifold.exists_edgelessAcausal_levelSet_minkowski_witness`: non-vacuity witness on `2`-D
  Minkowski space.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

section AcausalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

private theorem isFutureTimelikeCurveOnIn_reverse_reverseTimeOrientation
    {τ_or : TimeOrientation g} {U : Set X} {γ : ℝ → X} {a b : ℝ}
    (h : IsFutureTimelikeCurveOnIn τ_or U γ a b) :
    IsFutureTimelikeCurveOnIn (Lorentzian.reverseTimeOrientation τ_or) U
      (fun t ↦ γ (a + b - t)) a b :=
  (isFutureTimelikeCurveOnIn_iff _ _ _ _ _).mpr
    ⟨h.isFutureTimelikeCurveOn.reverse,
      fun _ ht ↦ h.mapsTo ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-! ### 1. Acausal Sets -/

/-- A subset `S ⊆ X` is **acausal** with respect to `τ_or` if no locally Lipschitz
future-pointing causal curve on `[a, b]` has both endpoints in `S`. -/
def IsAcausal (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  ∀ γ : ℝ → X, ∀ a b : ℝ, IsLipFutureCausalCurveOn τ_or γ a b → γ a ∈ S → γ b ∈ S → False

theorem isAcausal_def (τ_or : TimeOrientation g) (S : Set X) :
    IsAcausal τ_or S ↔
      ∀ γ : ℝ → X, ∀ a b : ℝ, IsLipFutureCausalCurveOn τ_or γ a b →
        γ a ∈ S → γ b ∈ S → False := Iff.rfl

@[simp, grind =]
theorem isAcausal_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsAcausal τ_or S ↔
      ∀ γ : ℝ → X, ∀ a b : ℝ, IsLipFutureCausalCurveOn τ_or γ a b →
        γ a ∈ S → γ b ∈ S → False := Iff.rfl

theorem IsAcausal.eq_of_lipCausalLe {τ_or : TimeOrientation g} {S : Set X}
    (hS : IsAcausal τ_or S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxy : LipCausalLe τ_or x y) :
    x = y := by
  rcases (lipCausalLe_iff τ_or x y).mp hxy with rfl | ⟨γ, a, b, hγ, ha, hb⟩
  · rfl
  · exact (hS γ a b hγ (ha ▸ hx) (hb ▸ hy)).elim

theorem isAcausal_iff_eq_of_lipCausalLe {τ_or : TimeOrientation g}
    (hc : IsLipCausalSpacetime τ_or) (S : Set X) :
    IsAcausal τ_or S ↔ ∀ x ∈ S, ∀ y ∈ S, LipCausalLe τ_or x y → x = y := by
  refine ⟨fun hS _ hx _ hy hxy ↦ hS.eq_of_lipCausalLe hx hy hxy, fun h γ a b hγ ha hb ↦ ?_⟩
  exact (isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve τ_or).mp hc γ a b hγ
    (h (γ a) ha (γ b) hb ((lipCausalLe_iff τ_or _ _).mpr (Or.inr ⟨γ, a, b, hγ, rfl, rfl⟩)))

theorem IsAcausal.mono {τ_or : TimeOrientation g} {S T : Set X}
    (hT : IsAcausal τ_or T) (hST : S ⊆ T) : IsAcausal τ_or S :=
  fun γ a b hγ ha hb ↦ hT γ a b hγ (hST ha) (hST hb)

theorem isAcausal_levelSet {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) (a : ℝ) : IsAcausal τ_or (τ ⁻¹' {a}) := by
  intro γ u v hγ hu hv
  have hlt : τ (γ u) < τ (γ v) := hτ.strictMono_of_isLipFutureCausalCurveOn hγ
    (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le) hγ.lt
  have h1 : τ (γ u) = a := mem_singleton_iff.mp (mem_preimage.mp hu)
  have h2 : τ (γ v) = a := mem_singleton_iff.mp (mem_preimage.mp hv)
  linarith

theorem isAcausal_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsAcausal (Lorentzian.reverseTimeOrientation τ_or) S ↔ IsAcausal τ_or S := by
  have hfwd : ∀ (τ' : TimeOrientation g),
      IsAcausal (Lorentzian.reverseTimeOrientation τ') S → IsAcausal τ' S := by
    intro τ' h γ a b hγ ha hb
    refine h (fun t ↦ γ (a + b - t)) a b
      (isLipFutureCausalCurveOn_reverse_reverseTimeOrientation hγ) ?_ ?_
    · simpa using hb
    · simpa using ha
  refine ⟨hfwd τ_or, fun h ↦ ?_⟩
  have h' := hfwd (Lorentzian.reverseTimeOrientation τ_or)
  rw [Lorentzian.reverseTimeOrientation_involutive] at h'
  exact h' h

/-! ### 2. Edge Points -/

/-- The **edge set** `edgeSet τ_or S` consists of points `p ∈ closure S` such that every
neighborhood `U ∈ 𝓝 p` contains a piecewise-smooth future-pointing timelike curve from
`chronoPastIn τ_or U p` to `chronoFutureIn τ_or U p` disjoint from `S`. -/
def edgeSet (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  {p ∈ closure S | ∀ U ∈ 𝓝 p, ∃ (γ : ℝ → X) (a b : ℝ),
    IsFutureTimelikeCurveOnIn τ_or U γ a b ∧
    γ a ∈ chronoPastIn τ_or U p ∧ γ b ∈ chronoFutureIn τ_or U p ∧
    Disjoint (γ '' Icc a b) S}

theorem edgeSet_def (τ_or : TimeOrientation g) (S : Set X) :
    edgeSet τ_or S =
      {p ∈ closure S | ∀ U ∈ 𝓝 p, ∃ (γ : ℝ → X) (a b : ℝ),
        IsFutureTimelikeCurveOnIn τ_or U γ a b ∧
        γ a ∈ chronoPastIn τ_or U p ∧ γ b ∈ chronoFutureIn τ_or U p ∧
        Disjoint (γ '' Icc a b) S} := by rfl

@[simp, grind =]
theorem mem_edgeSet_iff (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ edgeSet τ_or S ↔
      p ∈ closure S ∧ ∀ U ∈ 𝓝 p, ∃ (γ : ℝ → X) (a b : ℝ),
        IsFutureTimelikeCurveOnIn τ_or U γ a b ∧
        γ a ∈ chronoPastIn τ_or U p ∧ γ b ∈ chronoFutureIn τ_or U p ∧
        Disjoint (γ '' Icc a b) S := Iff.rfl

theorem mem_edgeSet_iff_open (τ_or : TimeOrientation g) (S : Set X) (p : X) :
    p ∈ edgeSet τ_or S ↔
      p ∈ closure S ∧ ∀ U : Set X, IsOpen U → p ∈ U → ∃ (γ : ℝ → X) (a b : ℝ),
        IsFutureTimelikeCurveOnIn τ_or U γ a b ∧
        γ a ∈ chronoPastIn τ_or U p ∧ γ b ∈ chronoFutureIn τ_or U p ∧
        Disjoint (γ '' Icc a b) S := by
  refine and_congr_right fun _ ↦ ⟨fun h U hU hpU ↦ h U (hU.mem_nhds hpU), fun h U hU ↦ ?_⟩
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
  obtain ⟨γ, a, b, hγ, ha, hb, hdisj⟩ := h V hV hpV
  exact ⟨γ, a, b, hγ.mono_set hVU, chronoPastIn_mono τ_or hVU p ha,
    chronoFutureIn_mono τ_or hVU p hb, hdisj⟩

theorem edgeSet_subset_closure (τ_or : TimeOrientation g) (S : Set X) :
    edgeSet τ_or S ⊆ closure S :=
  fun _ hp ↦ hp.1

@[simp]
theorem edgeSet_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    edgeSet (Lorentzian.reverseTimeOrientation τ_or) S = edgeSet τ_or S := by
  have hfwd : ∀ (τ' : TimeOrientation g),
      edgeSet τ' S ⊆ edgeSet (Lorentzian.reverseTimeOrientation τ') S := by
    intro τ' p ⟨hp_cl, hp_edge⟩
    refine ⟨hp_cl, fun U hU ↦ ?_⟩
    obtain ⟨γ, a, b, hγ, ha, hb, hdisj⟩ := hp_edge U hU
    refine ⟨fun t ↦ γ (a + b - t), a, b,
      isFutureTimelikeCurveOnIn_reverse_reverseTimeOrientation hγ, ?_, ?_, ?_⟩
    · simp only [add_sub_cancel_left, mem_chronoPastIn_iff,
        chronoLtIn_reverseTimeOrientation_iff]
      exact (mem_chronoFutureIn_iff τ' U p (γ b)).mp hb
    · simp only [add_sub_cancel_right, mem_chronoFutureIn_iff,
        chronoLtIn_reverseTimeOrientation_iff]
      exact (mem_chronoPastIn_iff τ' U p (γ a)).mp ha
    · refine hdisj.mono_left ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨a + b - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  refine Subset.antisymm ?_ (hfwd τ_or)
  have hback := hfwd (Lorentzian.reverseTimeOrientation τ_or)
  rwa [Lorentzian.reverseTimeOrientation_involutive] at hback

/-! ### 3. Acausal Hypersurfaces and Edgelessness -/

/-- A subset `S ⊆ X` is an **acausal hypersurface** if it is acausal and disjoint from its own
edge set (`Disjoint S (edgeSet τ_or S)`). -/
def IsAcausalHypersurface (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausal τ_or S ∧ Disjoint S (edgeSet τ_or S)

/-- A subset `S ⊆ X` is **edgeless acausal** if it is acausal and has empty edge set. -/
def IsEdgelessAcausal (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausal τ_or S ∧ edgeSet τ_or S = ∅

theorem isAcausalHypersurface_def (τ_or : TimeOrientation g) (S : Set X) :
    IsAcausalHypersurface τ_or S ↔ IsAcausal τ_or S ∧ Disjoint S (edgeSet τ_or S) := Iff.rfl

@[simp, grind =]
theorem isAcausalHypersurface_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsAcausalHypersurface τ_or S ↔ IsAcausal τ_or S ∧ Disjoint S (edgeSet τ_or S) := Iff.rfl

theorem IsAcausalHypersurface.isAcausal {τ_or : TimeOrientation g} {S : Set X}
    (h : IsAcausalHypersurface τ_or S) : IsAcausal τ_or S := h.1

theorem IsAcausalHypersurface.disjoint_edgeSet {τ_or : TimeOrientation g} {S : Set X}
    (h : IsAcausalHypersurface τ_or S) : Disjoint S (edgeSet τ_or S) := h.2

theorem isEdgelessAcausal_def (τ_or : TimeOrientation g) (S : Set X) :
    IsEdgelessAcausal τ_or S ↔ IsAcausal τ_or S ∧ edgeSet τ_or S = ∅ := Iff.rfl

@[simp, grind =]
theorem isEdgelessAcausal_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsEdgelessAcausal τ_or S ↔ IsAcausal τ_or S ∧ edgeSet τ_or S = ∅ := Iff.rfl

theorem IsEdgelessAcausal.isAcausal {τ_or : TimeOrientation g} {S : Set X}
    (h : IsEdgelessAcausal τ_or S) : IsAcausal τ_or S := h.1

theorem IsEdgelessAcausal.edgeSet_eq_empty {τ_or : TimeOrientation g} {S : Set X}
    (h : IsEdgelessAcausal τ_or S) : edgeSet τ_or S = ∅ := h.2

theorem IsEdgelessAcausal.isAcausalHypersurface {τ_or : TimeOrientation g} {S : Set X}
    (h : IsEdgelessAcausal τ_or S) : IsAcausalHypersurface τ_or S :=
  ⟨h.1, by rw [h.2]; exact disjoint_empty S⟩

theorem isAcausalHypersurface_iff_isEdgelessAcausal_of_isClosed {τ_or : TimeOrientation g}
    {S : Set X} (hS : IsClosed S) :
    IsAcausalHypersurface τ_or S ↔ IsEdgelessAcausal τ_or S := by
  refine ⟨fun ⟨hac, hdisj⟩ ↦ ⟨hac, ?_⟩, IsEdgelessAcausal.isAcausalHypersurface⟩
  have hsub : edgeSet τ_or S ⊆ S := (edgeSet_subset_closure τ_or S).trans_eq hS.closure_eq
  rw [← inter_eq_self_of_subset_right hsub]
  exact hdisj.inter_eq

/-- Level sets of any time function have empty edge set (O'Neill Cor. 14.26). -/
theorem edgeSet_levelSet_eq_empty {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) (a : ℝ) : edgeSet τ_or (τ ⁻¹' {a}) = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  rw [mem_edgeSet_iff] at hp
  have hp_cl : p ∈ τ ⁻¹' {a} := by
    have hcl := hp.1
    rwa [(isClosed_singleton.preimage hτ.continuous).closure_eq] at hcl
  have hpa : τ p = a := mem_singleton_iff.mp (mem_preimage.mp hp_cl)
  obtain ⟨γ, u, v, hγ, hu, hv, hdisj⟩ := hp.2 univ univ_mem
  have hu_lt : τ (γ u) < a := by
    rw [← hpa]
    exact Manifold.IsTimeFunction.lt_of_chronoLt hτ ((chronoLtIn_univ_iff τ_or (γ u) p).mp
      ((mem_chronoPastIn_iff τ_or univ p (γ u)).mp hu))
  have hv_gt : a < τ (γ v) := by
    rw [← hpa]
    exact Manifold.IsTimeFunction.lt_of_chronoLt hτ ((chronoLtIn_univ_iff τ_or p (γ v)).mp
      ((mem_chronoFutureIn_iff τ_or univ p (γ v)).mp hv))
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc hγ.isFutureTimelikeCurveOn.lt.le
    (hτ.continuous.comp_continuousOn hγ.isFutureTimelikeCurveOn.continuousOn)
    ⟨hu_lt.le, hv_gt.le⟩
  exact hdisj.notMem_of_mem_left ⟨t, ht_icc, rfl⟩ (by simpa using ht_eq)

theorem isEdgelessAcausal_levelSet {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) (a : ℝ) : IsEdgelessAcausal τ_or (τ ⁻¹' {a}) :=
  ⟨isAcausal_levelSet hτ a, edgeSet_levelSet_eq_empty hτ a⟩

theorem isAcausalHypersurface_levelSet {τ_or : TimeOrientation g} {τ : X → ℝ}
    (hτ : IsTimeFunction τ_or τ) (a : ℝ) : IsAcausalHypersurface τ_or (τ ⁻¹' {a}) :=
  (isEdgelessAcausal_levelSet hτ a).isAcausalHypersurface

/-! ### 4. Lipschitz Causal Futures and Pasts -/

/-- The **Lipschitz causal future** `J⁺(x)` of a point `x : X`. -/
def lipCausalFuture (τ_or : TimeOrientation g) (x : X) : Set X := {y | LipCausalLe τ_or x y}

/-- The **Lipschitz causal past** `J⁻(x)` of a point `x : X`. -/
def lipCausalPast (τ_or : TimeOrientation g) (x : X) : Set X := {y | LipCausalLe τ_or y x}

/-- The **Lipschitz causal future** `J⁺(S)` of a subset `S ⊆ X`. -/
def lipCausalFutureSet (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  {y | ∃ x ∈ S, LipCausalLe τ_or x y}

/-- The **Lipschitz causal past** `J⁻(S)` of a subset `S ⊆ X`. -/
def lipCausalPastSet (τ_or : TimeOrientation g) (S : Set X) : Set X :=
  {y | ∃ x ∈ S, LipCausalLe τ_or y x}

theorem lipCausalFuture_def (τ_or : TimeOrientation g) (x : X) :
    lipCausalFuture τ_or x = {y | LipCausalLe τ_or x y} := by rfl

theorem lipCausalPast_def (τ_or : TimeOrientation g) (x : X) :
    lipCausalPast τ_or x = {y | LipCausalLe τ_or y x} := by rfl

theorem lipCausalFutureSet_def (τ_or : TimeOrientation g) (S : Set X) :
    lipCausalFutureSet τ_or S = {y | ∃ x ∈ S, LipCausalLe τ_or x y} := by rfl

theorem lipCausalPastSet_def (τ_or : TimeOrientation g) (S : Set X) :
    lipCausalPastSet τ_or S = {y | ∃ x ∈ S, LipCausalLe τ_or y x} := by rfl

@[simp, grind =]
theorem mem_lipCausalFuture_iff (τ_or : TimeOrientation g) (x y : X) :
    y ∈ lipCausalFuture τ_or x ↔ LipCausalLe τ_or x y := Iff.rfl

@[simp, grind =]
theorem mem_lipCausalPast_iff (τ_or : TimeOrientation g) (x y : X) :
    y ∈ lipCausalPast τ_or x ↔ LipCausalLe τ_or y x := Iff.rfl

@[simp, grind =]
theorem mem_lipCausalFutureSet_iff (τ_or : TimeOrientation g) (S : Set X) (y : X) :
    y ∈ lipCausalFutureSet τ_or S ↔ ∃ x ∈ S, LipCausalLe τ_or x y := Iff.rfl

@[simp, grind =]
theorem mem_lipCausalPastSet_iff (τ_or : TimeOrientation g) (S : Set X) (y : X) :
    y ∈ lipCausalPastSet τ_or S ↔ ∃ x ∈ S, LipCausalLe τ_or y x := Iff.rfl

theorem mem_lipCausalFuture_self (τ_or : TimeOrientation g) (x : X) :
    x ∈ lipCausalFuture τ_or x :=
  LipCausalLe.refl τ_or x

theorem mem_lipCausalPast_self (τ_or : TimeOrientation g) (x : X) :
    x ∈ lipCausalPast τ_or x :=
  LipCausalLe.refl τ_or x

theorem subset_lipCausalFutureSet (τ_or : TimeOrientation g) (S : Set X) :
    S ⊆ lipCausalFutureSet τ_or S :=
  fun x hx ↦ ⟨x, hx, LipCausalLe.refl τ_or x⟩

theorem subset_lipCausalPastSet (τ_or : TimeOrientation g) (S : Set X) :
    S ⊆ lipCausalPastSet τ_or S :=
  fun x hx ↦ ⟨x, hx, LipCausalLe.refl τ_or x⟩

theorem lipCausalFutureSet_mono (τ_or : TimeOrientation g) {S T : Set X} (hST : S ⊆ T) :
    lipCausalFutureSet τ_or S ⊆ lipCausalFutureSet τ_or T :=
  fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hST hx, hxy⟩

theorem lipCausalPastSet_mono (τ_or : TimeOrientation g) {S T : Set X} (hST : S ⊆ T) :
    lipCausalPastSet τ_or S ⊆ lipCausalPastSet τ_or T :=
  fun _ ⟨x, hx, hyx⟩ ↦ ⟨x, hST hx, hyx⟩

theorem chronoFutureSet_subset_lipCausalFutureSet (τ_or : TimeOrientation g) (S : Set X) :
    Lorentzian.chronoFutureSet τ_or S ⊆ lipCausalFutureSet τ_or S := by
  intro q hq
  obtain ⟨x, hx, hxy⟩ := (Lorentzian.mem_chronoFutureSet_iff τ_or S q).mp hq
  exact (mem_lipCausalFutureSet_iff τ_or S q).mpr ⟨x, hx, hxy.lipCausalLe⟩

theorem chronoPastSet_subset_lipCausalPastSet (τ_or : TimeOrientation g) (S : Set X) :
    Lorentzian.chronoPastSet τ_or S ⊆ lipCausalPastSet τ_or S := by
  intro q hq
  obtain ⟨x, hx, hyx⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or S q).mp hq
  exact (mem_lipCausalPastSet_iff τ_or S q).mpr ⟨x, hx, hyx.lipCausalLe⟩

theorem lipCausalLe_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (x y : X) :
    LipCausalLe (Lorentzian.reverseTimeOrientation τ_or) x y ↔ LipCausalLe τ_or y x := by
  have hfwd : ∀ (τ' : TimeOrientation g) {p q : X},
      LipCausalLe τ' p q → LipCausalLe (Lorentzian.reverseTimeOrientation τ') q p := by
    intro τ' p q hpq
    rcases (lipCausalLe_iff τ' p q).mp hpq with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
    · exact LipCausalLe.refl _ _
    · exact (lipCausalLe_iff (Lorentzian.reverseTimeOrientation τ') (γ b) (γ a)).mpr
        (Or.inr ⟨fun t ↦ γ (a + b - t), a, b,
          isLipFutureCausalCurveOn_reverse_reverseTimeOrientation hγ, by simp, by simp⟩)
  refine ⟨fun h ↦ ?_, hfwd τ_or⟩
  have h' := hfwd (Lorentzian.reverseTimeOrientation τ_or) h
  rwa [Lorentzian.reverseTimeOrientation_involutive] at h'

@[simp]
theorem lipCausalFutureSet_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    lipCausalFutureSet (Lorentzian.reverseTimeOrientation τ_or) S = lipCausalPastSet τ_or S := by
  ext y
  simp only [mem_lipCausalFutureSet_iff, mem_lipCausalPastSet_iff,
    lipCausalLe_reverseTimeOrientation_iff]

@[simp]
theorem lipCausalPastSet_reverseTimeOrientation (τ_or : TimeOrientation g) (S : Set X) :
    lipCausalPastSet (Lorentzian.reverseTimeOrientation τ_or) S = lipCausalFutureSet τ_or S := by
  ext y
  simp only [mem_lipCausalPastSet_iff, mem_lipCausalFutureSet_iff,
    lipCausalLe_reverseTimeOrientation_iff]

end AcausalDefs

/-! ### 5. O'Neill Proposition 14.29 (`J^±(S) \ S ⊆ I^±(S)`) -/

section AcausalPushUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- If `S` is acausal, `p ∈ S \ edgeSet τ_or S`, and `q ∈ J⁺(p) \ S`, then `q ∈ I⁺(S)`. -/
theorem mem_chronoFutureSet_of_lipCausalLe_not_mem_edgeSet (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsAcausal τ_or S) {p q : X}
    (hpS : p ∈ S) (hp_edge : p ∉ edgeSet τ_or S) (hpq : LipCausalLe τ_or p q) (hqS : q ∉ S) :
    q ∈ Lorentzian.chronoFutureSet τ_or S := by
  have hpq_ne : p ≠ q := fun h ↦ hqS (h ▸ hpS)
  obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
    ((lipCausalLe_iff τ_or p q).mp hpq).resolve_left hpq_ne
  have hp_cl : p ∈ closure S := subset_closure hpS
  have hnot_edge : ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ∀ (α : ℝ → X) (u v : ℝ), IsFutureTimelikeCurveOnIn τ_or V α u v →
        α u ∈ chronoPastIn τ_or V p → α v ∈ chronoFutureIn τ_or V p →
        ∃ s ∈ Icc u v, α s ∈ S := by
    rw [mem_edgeSet_iff_open] at hp_edge
    push Not at hp_edge
    obtain ⟨V, hV, hpV, hV_prop⟩ := hp_edge hp_cl
    refine ⟨V, hV, hpV, fun α u v hα hau hbv ↦ ?_⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hsS⟩ := Set.not_disjoint_iff.mp (hV_prop α u v hα hau hbv)
    exact ⟨s, hs, hsS⟩
  obtain ⟨V, hV, hpV, hV_meet⟩ := hnot_edge
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  have hflow_cont : Continuous (fun z : ℝ × X ↦ timelikeFlow τ_or g_R z.1 z.2) :=
    continuous_timelikeFlow_uncurry τ_or g_R hcomp
  have h0p : timelikeFlow τ_or g_R 0 p ∈ V := by rwa [timelikeFlow_zero]
  obtain ⟨u_T, hu_T, W₀, hW₀, hmap_V⟩ :=
    mem_nhds_prod_iff.mp ((hV.preimage hflow_cont).mem_nhds h0p)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hu_T
  set T : ℝ := δ / 2
  have hT_pos : 0 < T := half_pos hδ_pos
  have hT_Icc : ∀ s ∈ Icc (-T) T, s ∈ u_T := fun s hs ↦ hδ_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hT_eq : T = δ / 2 := rfl
    exact ⟨by linarith [hs.1, hT_eq], by linarith [hs.2, hT_eq]⟩)
  have hp_past : timelikeFlow τ_or g_R T p ∈ chronoPastIn τ_or V p := by
    have hmaps : MapsTo (fun s ↦ timelikeFlow τ_or g_R s p) (Icc 0 T) V := fun s hs ↦
      hmap_V (mk_mem_prod (hT_Icc s ⟨by linarith [hs.1], hs.2⟩) (mem_of_mem_nhds hW₀))
    have hlt := chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp hT_pos hmaps
    simpa only [timelikeFlow_zero, mem_chronoPastIn_iff] using hlt
  have hp_fut : timelikeFlow τ_or g_R (-T) p ∈ chronoFutureIn τ_or V p := by
    have hmaps : MapsTo (fun s ↦ timelikeFlow τ_or g_R s p) (Icc (-T) 0) V := fun s hs ↦
      hmap_V (mk_mem_prod (hT_Icc s ⟨hs.1, by linarith [hs.2]⟩) (mem_of_mem_nhds hW₀))
    have hlt := chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp (neg_lt_zero.mpr hT_pos) hmaps
    simpa only [timelikeFlow_zero, mem_chronoFutureIn_iff] using hlt
  have hW₁_nhds : W₀ ∩
      (fun r ↦ timelikeFlow τ_or g_R T r) ⁻¹' chronoPastIn τ_or V p ∩
      (fun r ↦ timelikeFlow τ_or g_R (-T) r) ⁻¹' chronoFutureIn τ_or V p ∈ 𝓝 p :=
    inter_mem
      (inter_mem hW₀
        (((contMDiff_timelikeFlow_right τ_or g_R hcomp T).continuous.continuousAt.preimage_mem_nhds
          ((isOpen_chronoPastIn τ_or hV p).mem_nhds hp_past))))
      ((contMDiff_timelikeFlow_right τ_or g_R hcomp (-T)).continuous.continuousAt.preimage_mem_nhds
        ((isOpen_chronoFutureIn τ_or hV p).mem_nhds hp_fut))
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp hW₁_nhds
  have hγ_nhds : γ ⁻¹' W ∈ 𝓝[Icc a b] a :=
    (hγ.continuousOn a (left_mem_Icc.mpr hγ.lt.le)).preimage_mem_nhdsWithin
      (hW_open.mem_nhds (ha ▸ hpW))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hγ_nhds
  set t₀ : ℝ := min b (a + ε / 2)
  have hat₀ : a < t₀ := lt_min hγ.lt (by linarith)
  have ht₀b : t₀ ≤ b := min_le_left _ _
  have ht₀_W : γ t₀ ∈ W := by
    refine hε_sub ⟨?_, ⟨hat₀.le, ht₀b⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hat₀.le)]
    have : t₀ ≤ a + ε / 2 := min_le_right _ _
    linarith
  let α : ℝ → X := fun s ↦ timelikeFlow τ_or g_R (-s) (γ t₀)
  have hα_curve : IsFutureTimelikeCurveOnIn τ_or V α (-T) T := by
    refine (isFutureTimelikeCurveOnIn_iff _ _ _ _ _).mpr
      ⟨Lorentzian.IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn
          (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp (γ t₀)) (by linarith),
        fun s hs ↦ hmap_V (mk_mem_prod (hT_Icc (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
          (hW_sub ht₀_W).1.1)⟩
  have hα_past : α (-T) ∈ chronoPastIn τ_or V p := by
    have hpast : timelikeFlow τ_or g_R T (γ t₀) ∈ chronoPastIn τ_or V p := (hW_sub ht₀_W).1.2
    simpa only [α, neg_neg] using hpast
  have hα_fut : α T ∈ chronoFutureIn τ_or V p := (hW_sub ht₀_W).2
  obtain ⟨s_star, hs_Icc, hs_S⟩ := hV_meet α (-T) T hα_curve hα_past hα_fut
  have hp_t₀ : LipCausalLe τ_or p (γ t₀) :=
    (lipCausalLe_iff τ_or p (γ t₀)).mpr
      (Or.inr ⟨γ, a, t₀, hγ.mono le_rfl hat₀ ht₀b, ha, rfl⟩)
  have hs_lt : s_star < 0 := by
    by_contra hge
    have hs_nn : 0 ≤ s_star := not_lt.mp hge
    rcases hs_nn.eq_or_lt with rfl | hs_pos
    · have hγt₀_S : γ t₀ ∈ S := by simpa only [α, neg_zero, timelikeFlow_zero] using hs_S
      exact hS γ a t₀ (hγ.mono le_rfl hat₀ ht₀b) (ha ▸ hpS) hγt₀_S
    · have ht₀_α : Lorentzian.ChronoLt τ_or (γ t₀) (α s_star) := by
        simpa only [α, timelikeFlow_zero] using
          chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr hs_pos) (γ t₀)
      obtain ⟨δ, u, v, hδ, hdu, hdv⟩ :=
        (Lorentzian.chronoLt_iff _ _ _).mp (Manifold.LipCausalLe.trans_chronoLt hg hp_t₀ ht₀_α)
      exact hS δ u v hδ.isLipFutureCausalCurveOn (hdu ▸ hpS) (hdv ▸ hs_S)
  have hα_t₀ : Lorentzian.ChronoLt τ_or (α s_star) (γ t₀) := by
    simpa only [α, timelikeFlow_zero] using
      chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_pos.mpr hs_lt) (γ t₀)
  have ht₀_q : LipCausalLe τ_or (γ t₀) q := by
    rcases ht₀b.eq_or_lt with ht₀b_eq | ht₀b_lt
    · rw [ht₀b_eq, hb]; exact LipCausalLe.refl _ _
    · exact (lipCausalLe_iff τ_or (γ t₀) q).mpr
        (Or.inr ⟨γ, t₀, b, hγ.mono hat₀.le ht₀b_lt le_rfl, rfl, hb⟩)
  exact (Lorentzian.mem_chronoFutureSet_iff τ_or S q).mpr
    ⟨α s_star, hs_S, Manifold.ChronoLt.trans_lipCausalLe hg hα_t₀ ht₀_q⟩

/-- **O'Neill Proposition 14.29 (future)**: for any acausal hypersurface `S`,
`J⁺(S) \ S ⊆ I⁺(S)`. -/
theorem lipCausalFutureSet_diff_subset_chronoFutureSet (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsAcausalHypersurface τ_or S) :
    lipCausalFutureSet τ_or S \ S ⊆ Lorentzian.chronoFutureSet τ_or S := by
  rintro q ⟨⟨p, hpS, hpq⟩, hqS⟩
  exact mem_chronoFutureSet_of_lipCausalLe_not_mem_edgeSet hg hS.isAcausal hpS
    (hS.disjoint_edgeSet.notMem_of_mem_left hpS) hpq hqS

/-- **O'Neill Proposition 14.29 (past)**: for any acausal hypersurface `S`,
`J⁻(S) \ S ⊆ I⁻(S)`. -/
theorem lipCausalPastSet_diff_subset_chronoPastSet (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsAcausalHypersurface τ_or S) :
    lipCausalPastSet τ_or S \ S ⊆ Lorentzian.chronoPastSet τ_or S := by
  have hS_rev : IsAcausalHypersurface (Lorentzian.reverseTimeOrientation τ_or) S :=
    ⟨(isAcausal_reverseTimeOrientation_iff τ_or S).mpr hS.isAcausal, by
      rw [edgeSet_reverseTimeOrientation]; exact hS.disjoint_edgeSet⟩
  have hsub := lipCausalFutureSet_diff_subset_chronoFutureSet hg hS_rev
  rw [lipCausalFutureSet_reverseTimeOrientation] at hsub
  rwa [Lorentzian.chronoFutureSet_reverse_eq_chronoPastSet] at hsub

end AcausalPushUp

/-! ### 6. Non-Vacuity Minkowski Witness -/

section MinkowskiWitness

/-- Non-vacuity witness on `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)`: the
time-function slice `S = {(x, t) | t = 0}` is edgeless acausal, contains `(0, 0)`, and the point
`(1, 1) ∈ J⁺(S) \ S` (reached along the null ray `t ↦ (t, t)`) lies in `I⁺(S)`. -/
theorem exists_edgelessAcausal_levelSet_minkowski_witness :
    let S : Set (ℝ × ℝ) := (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {0}
    IsEdgelessAcausal minkowskiTimeOrientation2 S ∧
      ((0 : ℝ), (0 : ℝ)) ∈ S ∧
      ((1 : ℝ), (1 : ℝ)) ∈ lipCausalFutureSet minkowskiTimeOrientation2 S \ S ∧
      ((1 : ℝ), (1 : ℝ)) ∈ Lorentzian.chronoFutureSet minkowskiTimeOrientation2 S := by
  intro S
  obtain ⟨hτ, -, -⟩ := minkowski_snd_steepTemporal_and_wickMetric
  have htime : IsTimeFunction minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ) :=
    IsTemporalFunction.isTimeFunction isLorentzianMetric_minkowskiMetric2 hτ.isTemporalFunction
  have hS_edgeless : IsEdgelessAcausal minkowskiTimeOrientation2 S :=
    isEdgelessAcausal_levelSet htime 0
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ S := by simp [S]
  have h1_not_mem : ((1 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
  have hle : LipCausalLe minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) := by
    let γ : ℝ → ℝ × ℝ := fun t ↦ (t, t)
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mpr (contDiff_id.prodMk contDiff_id).contDiffOn
    have hfc : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ 0 1 := by
      refine .of_contMDiffOn zero_lt_one hsm fun t ht ↦ ?_
      have hd : derivWithin γ (Icc 0 1) t = (1, 1) := by
        have hγ_eq : (fun y : ℝ ↦ id y • ((1 : ℝ), (1 : ℝ))) = γ :=
          funext fun y ↦ Prod.ext (mul_one y) (mul_one y)
        simpa only [hγ_eq, one_smul] using
          ((hasDerivWithinAt_id t (Icc 0 1)).smul_const ((1 : ℝ), (1 : ℝ))).derivWithin
            (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hd]
      norm_num
    exact (lipCausalLe_iff minkowskiTimeOrientation2 _ _).mpr
      (Or.inr ⟨γ, 0, 1, hfc.isLipFutureCausalCurveOn, rfl, rfl⟩)
  have h_diff : ((1 : ℝ), (1 : ℝ)) ∈ lipCausalFutureSet minkowskiTimeOrientation2 S \ S :=
    ⟨⟨(0, 0), h0_mem, hle⟩, h1_not_mem⟩
  exact ⟨hS_edgeless, h0_mem, h_diff,
    lipCausalFutureSet_diff_subset_chronoFutureSet isLorentzianMetric_minkowskiMetric2
      hS_edgeless.isAcausalHypersurface h_diff⟩

end MinkowskiWitness

end Manifold

end
