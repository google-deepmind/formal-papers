/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.WeakPPoint
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactness.FeeblyCompact
public import PaperLib.Topology.Connected.UltrafilterTree
public import PaperLib.Topology.Maps.Condensation
public import PaperLib.Topology.Metrizable.CardinalInvariants

import PaperLib.Topology.Metrizable.TychonoffCube
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# $\omega$-Bounded Stone–Čech Remainders and Topological $\omega$-Resolvability

This module develops topological $\omega$-resolvability (`TopologicalSpace.IsOmegaResolvable`),
the Cantor-tree continuum cardinality lower bound for nonempty open subsets of crowded countably
compact regular Hausdorff spaces, Comfort–García-Ferreira's $\omega$-resolvability criterion under
topological weight at most $\mathfrak{c}$, Dow–Gubbi–Szymański's $\omega$-bounded Stone–Čech
remainder theorem for Arhangel'skiĭ–Franklin ultrafilter tree spaces parameterized by weak
$p$-points on $\mathbb{N}$, density, crowdedness, nowhere separability, and $\omega$-resolvability
of Stone–Čech remainders, and the unconditional construction of a countable topological sum of
nowhere separable Tychonoff spaces condensing onto an infinite compact Hausdorff separable
extremally disconnected space.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `TopologicalSpace.IsOmegaResolvable`: a topological space admitting a countable partition into
  pairwise disjoint dense subsets.
- `TopologicalSpace.UltrafilterTreeSpace.nodeProj`: continuous node projection from
  `UltrafilterTreeSpace U` to `Ultrafilter ℕ`.

## Main results

- `TopologicalSpace.isOmegaResolvable_iff_exists_pairwise_disjoint_dense`,
  `Homeomorph.isOmegaResolvable_iff`, `TopologicalSpace.not_isOmegaResolvable_of_isOpen_singleton`:
  characterization via pairwise disjoint dense sequences, homeomorphism invariance, and
  isolated-point obstruction.
- `TopologicalSpace.continuum_le_cardinalMk_of_isOpen_of_countablyCompact`,
  `TopologicalSpace.isOmegaResolvable_of_countablyCompact_weight_le_continuum`: Cantor-tree
  continuum cardinality bound $\mathfrak{c} \le \#U$ for nonempty open subsets and
  Comfort–García-Ferreira's $\omega$-resolvability criterion when $w(Z) \le \mathfrak{c}$.
- `TopologicalSpace.omegaBoundedSpace_subtype_of_closure_subset`,
  `TopologicalSpace.UltrafilterTreeSpace.continuous_nodeProj`,
  `TopologicalSpace.UltrafilterTreeSpace.closure_subset_remainder_of_countable`,
  `TopologicalSpace.UltrafilterTreeSpace.omegaBoundedSpace_remainder`,
  `TopologicalSpace.UltrafilterTreeSpace.countablyCompactSpace_remainder`: Dow–Gubbi–Szymański's
  $\omega$-bounded Stone–Čech remainder theorem for weak $p$-point ultrafilter trees.
- `TopologicalSpace.dense_remainder_stoneCech_of_countable_crowded`,
  `TopologicalSpace.not_isOpen_singleton_remainder_of_dense`,
  `TopologicalSpace.isNowhereSeparable_subtype_of_dense_of_closure_subset`,
  `TopologicalSpace.isNowhereSeparable_remainder_stoneCech_of_closure_subset`,
  `TopologicalSpace.isOmegaResolvable_remainder_stoneCech_of_closure_subset`: density, crowdedness,
  nowhere separability, and $\omega$-resolvability of Stone–Čech remainders.
- `TopologicalSpace.exists_countable_crowded_extremallyDisconnected_omegaBounded_remainder`,
  `TopologicalSpace.exists_nowhereSeparable_sigma_condensesOnto_compact_separable`,
  `TopologicalSpace.not_forall_sigmaCompactSpace_of_nowhereSeparable_condensesOnto`: existence of a
  countable crowded extremally disconnected Tychonoff space with $\omega$-bounded Stone–Čech
  remainder and a countable topological sum of nowhere separable Tychonoff spaces condensing onto a
  compact Hausdorff separable space.

## References

- A. Dow, A. V. Gubbi, and A. Szymański, *Rigid Stone Spaces within ZFC*, Proc. Amer. Math. Soc.
  102 (1988), no. 3, 745–748, doi:10.2307/2047257, Zbl 0647.54033.
- W. W. Comfort and S. García-Ferreira, *Resolvability: A selective survey and some new results*,
  Topology Appl. 74 (1996), no. 1–3, 149–167, doi:10.1016/s0166-8641(96)00052-1, Zbl 0866.54004.
- J. Ginsburg and V. Saks, *Some applications of ultrafilters in topology*, Pacific J. Math. 57
  (1975), no. 2, 403–418, doi:10.2140/pjm.1975.57.403.
- R. Engelking, *General Topology* (1989), Heldermann Verlag, Berlin, ISBN 978-3-88538-006-1.
- J. R. Porter and R. G. Woods, *Extensions and Absolutes of Hausdorff Spaces* (1988),
  Springer-Verlag, New York, doi:10.1007/978-1-4612-3712-9.
* István Juhász, Jan van Mill, Lajos Soukup, *Condensations with extra properties*,
  arXiv:2511.13850 (2025) (source licensed under CC0 1.0).

## Tags

Stone–Čech remainder, omega-bounded, omega-resolvable, ultrafilter tree, weak p-point,
nowhere separable, condensation
-/

public section

namespace TopologicalSpace

open Cardinal Filter Function Set Topology

universe u v

/-! ### Part 1: Topological $\omega$-resolvability and Comfort–García-Ferreira's criterion -/

section OmegaResolvableDefs

/-- A topological space $X$ is *$\omega$-resolvable* if $X$ admits a countable family of pairwise
disjoint dense subsets whose union is $X$. -/
@[expose]
def IsOmegaResolvable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ S : ℕ → Set X, Pairwise (Disjoint on S) ∧ (⋃ n : ℕ, S n) = Set.univ ∧ ∀ n : ℕ, Dense (S n)

/-- Definitional expansion of `TopologicalSpace.IsOmegaResolvable`. -/
lemma isOmegaResolvable_def (X : Type*) [TopologicalSpace X] :
    IsOmegaResolvable X =
      (∃ S : ℕ → Set X,
        Pairwise (Disjoint on S) ∧ (⋃ n : ℕ, S n) = Set.univ ∧ ∀ n : ℕ, Dense (S n)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsOmegaResolvable`. -/
@[simp, grind =]
theorem isOmegaResolvable_iff (X : Type*) [TopologicalSpace X] :
    IsOmegaResolvable X ↔
      ∃ S : ℕ → Set X,
        Pairwise (Disjoint on S) ∧ (⋃ n : ℕ, S n) = Set.univ ∧ ∀ n : ℕ, Dense (S n) :=
  Iff.rfl

/-- Every empty topological space is vacuously $\omega$-resolvable. -/
theorem isOmegaResolvable_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsOmegaResolvable X :=
  ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_empty _, Set.eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim,
    fun _ x ↦ (IsEmpty.false x).elim⟩

/-- A topological space $X$ is $\omega$-resolvable if and only if $X$ contains a sequence of
pairwise disjoint dense subsets (not necessarily covering $X$ before absorbing the complement). -/
theorem isOmegaResolvable_iff_exists_pairwise_disjoint_dense (X : Type*) [TopologicalSpace X] :
    IsOmegaResolvable X ↔ ∃ D : ℕ → Set X, Pairwise (Disjoint on D) ∧ ∀ n : ℕ, Dense (D n) := by
  refine ⟨fun ⟨S, hdisj, _, hdense⟩ ↦ ⟨S, hdisj, hdense⟩, fun ⟨D, hdisj, hdense⟩ ↦ ?_⟩
  let S : ℕ → Set X := fun n ↦ if n = 0 then D 0 ∪ (⋃ k : ℕ, D k)ᶜ else D n
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦ by
    dsimp only [Function.onFun, S]
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · exact Disjoint.union_left (hdisj (hi ▸ hij))
        (Set.disjoint_left.mpr fun _ hxc hxj ↦ hxc (Set.mem_iUnion.mpr ⟨j, hxj⟩))
    · exact Disjoint.union_right (hdisj (hj ▸ hij))
        (Set.disjoint_right.mpr fun _ hxc hxi ↦ hxc (Set.mem_iUnion.mpr ⟨i, hxi⟩))
    · exact hdisj hij
  have hS_univ : (⋃ n : ℕ, S n) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ ⋃ k : ℕ, D k
    · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      dsimp only [S]
      split_ifs with hk
      · exact Or.inl (hk ▸ hxk)
      · exact hxk
    · exact Set.mem_iUnion.mpr ⟨0, by simp only [S, ↓reduceIte]; exact Or.inr hx⟩
  refine ⟨S, hS_disj, hS_univ, fun n ↦ ?_⟩
  dsimp only [S]
  split_ifs with hn
  · exact (hdense 0).mono Set.subset_union_left
  · exact hdense n

private lemma isOmegaResolvable_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : IsOmegaResolvable X) :
    IsOmegaResolvable Y := by
  obtain ⟨S, hdisj, huniv, hdense⟩ := hX
  refine ⟨fun n ↦ e '' S n, fun i j hij ↦ (hdisj hij).image e.injective.injOn
    (subset_univ _) (subset_univ _), ?_,
    fun n ↦ e.surjective.denseRange.dense_image e.continuous (hdense n)⟩
  rw [← Set.image_iUnion, huniv, Set.image_univ_of_surjective e.surjective]

/-- Homeomorphisms preserve topological $\omega$-resolvability. -/
theorem _root_.Homeomorph.isOmegaResolvable_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsOmegaResolvable X ↔ IsOmegaResolvable Y :=
  ⟨isOmegaResolvable_of_homeomorph e, isOmegaResolvable_of_homeomorph e.symm⟩

/-- No topological space possessing an isolated point (`IsOpen {z}`) is $\omega$-resolvable. -/
theorem not_isOmegaResolvable_of_isOpen_singleton {X : Type*} [TopologicalSpace X] {z : X}
    (hz : IsOpen ({z} : Set X)) : ¬ IsOmegaResolvable X := by
  rintro ⟨S, hdisj, _, hdense⟩
  obtain ⟨x₀, hx₀z, hx₀S⟩ := (hdense 0).inter_open_nonempty {z} hz (Set.singleton_nonempty z)
  obtain ⟨x₁, hx₁z, hx₁S⟩ := (hdense 1).inter_open_nonempty {z} hz (Set.singleton_nonempty z)
  rw [Set.mem_singleton_iff] at hx₀z hx₁z
  exact Set.disjoint_left.mp (hdisj (by decide : 0 ≠ 1)) (hx₀z ▸ hx₀S) (hx₁z ▸ hx₁S)

end OmegaResolvableDefs

section CantorTreeAndComfortGarciaFerreira

private lemma exists_disjoint_closure_open_subsets {Z : Type u} [TopologicalSpace Z]
    [RegularSpace Z] [T2Space Z] (hcrowd : ∀ z : Z, ¬ IsOpen ({z} : Set Z))
    {V : Set Z} (hVo : IsOpen V) (hVne : V.Nonempty) :
    ∃ V₀ V₁ : {W : Set Z // IsOpen W ∧ W.Nonempty},
      closure V₀.val ⊆ V ∧ closure V₁.val ⊆ V ∧ Disjoint (closure V₀.val) (closure V₁.val) := by
  obtain ⟨x, hxV⟩ := hVne
  have hnot_sing : ¬ ∀ y ∈ V, y = x := fun hall ↦
    hcrowd x ((Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
      (Set.singleton_subset_iff.mpr hxV)) ▸ hVo)
  push Not at hnot_sing
  obtain ⟨y, hyV, hyx⟩ := hnot_sing
  obtain ⟨A, B, hAo, hBo, hxA, hyB, hAB⟩ := t2_separation hyx.symm
  obtain ⟨F₀, hF₀x, hF₀c, hF₀sub⟩ :=
    exists_mem_nhds_isClosed_subset ((hAo.inter hVo).mem_nhds ⟨hxA, hxV⟩)
  obtain ⟨F₁, hF₁y, hF₁c, hF₁sub⟩ :=
    exists_mem_nhds_isClosed_subset ((hBo.inter hVo).mem_nhds ⟨hyB, hyV⟩)
  have hcl₀ : closure (interior F₀) ⊆ A ∩ V :=
    (closure_mono interior_subset).trans (hF₀c.closure_eq.le.trans hF₀sub)
  have hcl₁ : closure (interior F₁) ⊆ B ∩ V :=
    (closure_mono interior_subset).trans (hF₁c.closure_eq.le.trans hF₁sub)
  exact ⟨⟨interior F₀, isOpen_interior, ⟨x, mem_interior_iff_mem_nhds.mpr hF₀x⟩⟩,
    ⟨interior F₁, isOpen_interior, ⟨y, mem_interior_iff_mem_nhds.mpr hF₁y⟩⟩,
    hcl₀.trans inter_subset_right, hcl₁.trans inter_subset_right,
    hAB.mono (hcl₀.trans inter_subset_left) (hcl₁.trans inter_subset_left)⟩

/-- **Cantor-Tree Open Cardinality Bound**: in any crowded countably compact regular Hausdorff
space $Z$, every nonempty open subset $U \subseteq Z$ satisfies $\mathfrak{c} \le \#U$. -/
theorem continuum_le_cardinalMk_of_isOpen_of_countablyCompact {Z : Type u} [TopologicalSpace Z]
    [CountablyCompactSpace Z] [RegularSpace Z] [T2Space Z]
    (hcrowd : ∀ z : Z, ¬ IsOpen ({z} : Set Z)) {U : Set Z} (hUo : IsOpen U) (hUne : U.Nonempty) :
    (𝔠 : Cardinal.{u}) ≤ #U := by
  classical
  let OpenNe := {W : Set Z // IsOpen W ∧ W.Nonempty}
  let split0 : OpenNe → OpenNe := fun W ↦
    (exists_disjoint_closure_open_subsets hcrowd W.property.1 W.property.2).choose
  let split1 : OpenNe → OpenNe := fun W ↦
    (exists_disjoint_closure_open_subsets hcrowd W.property.1 W.property.2).choose_spec.choose
  have hsplit : ∀ W : OpenNe,
      closure (split0 W).val ⊆ W.val ∧ closure (split1 W).val ⊆ W.val ∧
        Disjoint (closure (split0 W).val) (closure (split1 W).val) := fun W ↦
    (exists_disjoint_closure_open_subsets hcrowd W.property.1 W.property.2).choose_spec.choose_spec
  let tree : ∀ n : ℕ, (Fin n → Bool) → OpenNe :=
    Nat.rec (fun _ ↦ ⟨U, hUo, hUne⟩) fun n prev q ↦
      if q (Fin.last n) then split1 (prev (Fin.init q)) else split0 (prev (Fin.init q))
  have htree_sub : ∀ (n : ℕ) (q : Fin (n + 1) → Bool),
      closure (tree (n + 1) q).val ⊆ (tree n (Fin.init q)).val := fun n q ↦ by
    dsimp only [tree]; split_ifs
    exacts [(hsplit (tree n (Fin.init q))).2.1, (hsplit (tree n (Fin.init q))).1]
  let res : ∀ n : ℕ, (ℕ → Bool) → (Fin n → Bool) := fun n g i ↦ g i.val
  let F : (ℕ → Bool) → ℕ → Set Z := fun g k ↦ closure (tree (k + 1) (res (k + 1) g)).val
  have hF_inter : ∀ g : ℕ → Bool, (⋂ k : ℕ, F g k).Nonempty := fun g ↦
    countablyCompactSpace_iff_nested_closed_iInter_nonempty.mp inferInstance (F g)
      (fun k ↦ (tree (k + 1) (res (k +
          1) g)).property.2.mono subset_closure) (fun _ ↦ isClosed_closure)
      (fun k ↦ (htree_sub (k + 1) (res (k + 2) g)).trans subset_closure)
  let φ : (ℕ → Bool) → U := fun g ↦
    ⟨(hF_inter g).some, htree_sub 0 (res 1 g) (Set.mem_iInter.mp (hF_inter g).some_mem 0)⟩
  have hφ_inj : Function.Injective φ := fun g₁ g₂ hφeq ↦ by
    by_contra hne
    have hex : ∃ n : ℕ, g₁ n ≠ g₂ n := Function.ne_iff.mp hne
    let k : ℕ := Nat.find hex
    have hk_ne : g₁ k ≠ g₂ k := Nat.find_spec hex
    have hp_eq : res k g₁ = res k g₂ := funext fun i ↦
      by_contra fun hne_i ↦ Nat.find_min hex i.isLt hne_i
    have hz₁ : (φ g₁ : Z) ∈ F g₁ k := Set.mem_iInter.mp (hF_inter g₁).some_mem k
    have hz₂ : (φ g₁ : Z) ∈ F g₂ k :=
      (congrArg Subtype.val hφeq).symm ▸ Set.mem_iInter.mp (hF_inter g₂).some_mem k
    have hdisj_k : Disjoint (F g₁ k) (F g₂ k) := by
      change Disjoint (closure (if g₁ k then split1 (tree k (res k g₁))
          else split0 (tree k (res k g₁))).val)
        (closure (if g₂ k then split1 (tree k (res k g₂))
          else split0 (tree k (res k g₂))).val)
      rw [hp_eq]
      cases hg₁ : g₁ k <;> cases hg₂ : g₂ k
      · exact absurd (hg₁.trans hg₂.symm) hk_ne
      · simpa [hg₁, hg₂] using (hsplit (tree k (res k g₂))).2.2
      · simpa [hg₁, hg₂] using (hsplit (tree k (res k g₂))).2.2.symm
      · exact absurd (hg₁.trans hg₂.symm) hk_ne
    exact Set.disjoint_left.mp hdisj_k hz₁ hz₂
  have hcard_cantor : #(ℕ → Bool) = (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_ofNat, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  have hlift : Cardinal.lift.{u, 0} #(ℕ → Bool) ≤ Cardinal.lift.{0, u} #U :=
    Cardinal.lift_mk_le'.mpr ⟨⟨φ, hφ_inj⟩⟩
  rwa [hcard_cantor, Cardinal.lift_continuum, Cardinal.lift_id'] at hlift

private lemma card_Iio_continuum_ord_lt (ξ : Cardinal.continuum.{u}.ord.ToType) :
    #{η : Cardinal.continuum.{u}.ord.ToType // η < ξ} < (𝔠 : Cardinal.{u}) :=
  (Cardinal.mk_Iio_lt ξ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
    (Cardinal.mk_ord_toType _)

/-- **Comfort–García-Ferreira $\omega$-Resolvability Criterion** (1996): every crowded countably
compact regular Hausdorff space $Z$ of topological weight $w(Z) \le \mathfrak{c}$ is
$\omega$-resolvable. -/
theorem isOmegaResolvable_of_countablyCompact_weight_le_continuum {Z : Type u}
    [TopologicalSpace Z] [CountablyCompactSpace Z] [RegularSpace Z] [T2Space Z]
    (hcrowd : ∀ z : Z, ¬ IsOpen ({z} : Set Z)) (hw : topologicalWeight Z ≤ (𝔠 : Cardinal.{u})) :
    IsOmegaResolvable Z := by
  classical
  by_cases hZne : Nonempty Z
  · have : Nonempty Z := hZne
    obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Z
    let ℬ' : Set (Set Z) := {B ∈ ℬ | B.Nonempty}
    obtain ⟨x₀⟩ := hZne
    obtain ⟨B₀, hB₀ℬ, hx₀B₀, -⟩ := hℬbasis.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
    let _ : Nonempty ↥ℬ' := ⟨⟨B₀, hB₀ℬ, ⟨x₀, hx₀B₀⟩⟩⟩
    let I : Type u := ↥ℬ' × ULift.{u} ℕ
    have hℬ'_le : #↥ℬ' ≤ (𝔠 : Cardinal.{u}) :=
      (Cardinal.mk_subtype_mono fun _ h ↦ h.1).trans (hℬcard.le.trans hw)
    have hI_le : #I ≤ #Cardinal.continuum.{u}.ord.ToType := by
      rw [Cardinal.mk_ord_toType]
      calc
        #I = #↥ℬ' * #(ULift.{u} ℕ) := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        _ ≤ (𝔠 : Cardinal.{u}) * (𝔠 : Cardinal.{u}) := by
          refine mul_le_mul' hℬ'_le ?_
          rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
          exact Cardinal.aleph0_le_continuum
        _ = (𝔠 : Cardinal.{u}) := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum
    obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp hI_le
    let enum : Cardinal.continuum.{u}.ord.ToType → I := Function.invFun ι
    have henum_surj : Function.Surjective enum := Function.invFun_surjective ι.injective
    let Ω := Cardinal.continuum.{u}.ord.ToType
    have hstep_ex : ∀ (ξ : Ω) (prev : ∀ η : Ω, η < ξ → Z),
        ((enum ξ).1.val \ Set.range
            (fun η : {η : Ω // η < ξ} ↦ prev η.val η.property)).Nonempty := by
      intro ξ prev
      let B : Set Z := (enum ξ).1.val
      let P : Set Z := Set.range (fun η : {η : Ω // η < ξ} ↦ prev η.val η.property)
      have hB_ge : (𝔠 : Cardinal.{u}) ≤ #B :=
        continuum_le_cardinalMk_of_isOpen_of_countablyCompact hcrowd
          (hℬbasis.isOpen (enum ξ).1.property.1) (enum ξ).1.property.2
      have hP_lt : #P < (𝔠 : Cardinal.{u}) :=
        Cardinal.mk_range_le.trans_lt (card_Iio_continuum_ord_lt ξ)
      rw [← Set.ne_empty_iff_nonempty]
      intro hemp
      have hBP : B ⊆ P := fun z hzB ↦
        by_contra fun hzP ↦ Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hzB, hzP⟩
      exact not_lt_of_ge (hB_ge.trans (Cardinal.mk_le_mk_of_subset hBP)) hP_lt
    let step : ∀ (ξ : Ω), (∀ η : Ω, η < ξ → Z) → Z := fun ξ prev ↦ (hstep_ex ξ prev).some
    let pts : Ω → Z := WellFoundedLT.fix step
    have hpts_mem : ∀ ξ : Ω,
        pts ξ ∈ (enum ξ).1.val \ Set.range (fun η : {η : Ω // η < ξ} ↦ pts η.val) := fun ξ ↦ by
      change WellFoundedLT.fix step ξ ∈ _
      rw [WellFoundedLT.fix_eq step ξ]
      exact (hstep_ex ξ (fun η _ ↦ pts η)).some_mem
    have hpts_inj : Function.Injective pts := fun ξ₁ ξ₂ hEq ↦ by
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
      · exact False.elim ((hpts_mem ξ₂).2 ⟨⟨ξ₁, hlt⟩, hEq⟩)
      · rfl
      · exact False.elim ((hpts_mem ξ₁).2 ⟨⟨ξ₂, hgt⟩, hEq.symm⟩)
    let D : ℕ → Set Z := fun n ↦ {z : Z | ∃ ξ : Ω, (enum ξ).2.down = n ∧ pts ξ = z}
    refine (isOmegaResolvable_iff_exists_pairwise_disjoint_dense Z).mpr ⟨D, ?_, ?_⟩
    · intro m n hmn
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨ξ₁, hm, rfl⟩ ⟨ξ₂, hn, hEq⟩
      exact hmn (hm.symm.trans ((hpts_inj hEq.symm) ▸ hn))
    · intro n
      rw [dense_iff_inter_open]
      intro W hWo ⟨w, hwW⟩
      obtain ⟨B, hBℬ, hwB, hBW⟩ := hℬbasis.exists_subset_of_mem_open hwW hWo
      obtain ⟨ξ, hξ⟩ := henum_surj (⟨B, hBℬ, ⟨w, hwB⟩⟩, ULift.up n)
      refine ⟨pts ξ, hBW ?_, ⟨ξ, by rw [hξ], rfl⟩⟩
      have hmemB : pts ξ ∈ (enum ξ).1.val := (hpts_mem ξ).1
      rwa [hξ] at hmemB
  · have : IsEmpty Z := not_nonempty_iff.mp hZne
    exact isOmegaResolvable_of_isEmpty Z

end CantorTreeAndComfortGarciaFerreira

/-! ### Part 2: Dow–Gubbi–Szymański $\omega$-bounded remainder theorem -/

section SubtypeOmegaBounded

/-- If $Y$ is a compact topological space and $R \subseteq Y$ contains the ambient closure
$\overline{A}$ of every countable subset $A \subseteq R$, then the subspace $R$ is
$\omega$-bounded (`OmegaBoundedSpace`). -/
theorem omegaBoundedSpace_subtype_of_closure_subset {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {R : Set Y}
    (hcl : ∀ {A : Set Y}, A ⊆ R → A.Countable → closure A ⊆ R) :
    OmegaBoundedSpace R := by
  refine ⟨fun B hBcnt ↦ ?_⟩
  let A : Set Y := Subtype.val '' B
  have hclA_sub : closure A ⊆ R := hcl (Subtype.coe_image_subset R B) (hBcnt.image Subtype.val)
  have himg : Subtype.val '' closure B = closure A := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr hclA_sub]
  exact IsEmbedding.subtypeVal.isCompact_iff.mpr (himg ▸ isClosed_closure.isCompact)

/-- Under the hypotheses of `omegaBoundedSpace_subtype_of_closure_subset`, the subspace $R$ is
countably compact (`CountablyCompactSpace`). -/
theorem countablyCompactSpace_subtype_of_closure_subset {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {R : Set Y}
    (hcl : ∀ {A : Set Y}, A ⊆ R → A.Countable → closure A ⊆ R) :
    CountablyCompactSpace R := by
  let _ : OmegaBoundedSpace R := omegaBoundedSpace_subtype_of_closure_subset hcl
  let _ : TotallyCountablyCompactSpace R := OmegaBoundedSpace.toTotallyCountablyCompactSpace
  exact TotallyCountablyCompactSpace.toCountablyCompactSpace

end SubtypeOmegaBounded

namespace UltrafilterTreeSpace

section DowGubbiSzymanski

variable {U : List ℕ → Ultrafilter ℕ}

/-- Node projection $\pi_s : \mathrm{UltrafilterTreeSpace}\;U \to \mathrm{Ultrafilter}\;\mathbb{N}$
sending $\langle s \rangle$ to $U(s)$, any proper descendant with prefix $s \mathbin{+\!\!+} [b]$
to `pure b`, and all nodes outside the subtree of $s$ to `pure 0`. -/
@[expose]
def nodeProj (U : List ℕ → Ultrafilter ℕ) (s : List ℕ) (x : UltrafilterTreeSpace U) :
    Ultrafilter ℕ :=
  if s <+: x.node then
    match x.node.drop s.length with
    | [] => U s
    | b :: _ => pure b
  else pure 0

/-- Definitional expansion of `UltrafilterTreeSpace.nodeProj`. -/
lemma nodeProj_def (U : List ℕ → Ultrafilter ℕ) (s : List ℕ) (x : UltrafilterTreeSpace U) :
    nodeProj U s x =
      if s <+: x.node then
        match x.node.drop s.length with
        | [] => U s
        | b :: _ => pure b
      else pure 0 :=
  rfl

/-- At the node `⟨s⟩`, `nodeProj U s` evaluates to `U s`. -/
@[simp, grind =]
lemma nodeProj_self (U : List ℕ → Ultrafilter ℕ) (s : List ℕ) :
    nodeProj U s ⟨s⟩ = U s := by simp [nodeProj]

/-- At `⟨s ++ b :: r⟩`, `nodeProj U s` evaluates to `pure b`. -/
@[simp, grind =]
lemma nodeProj_append_cons (U : List ℕ → Ultrafilter ℕ) (s : List ℕ) (b : ℕ) (r : List ℕ) :
    nodeProj U s ⟨s ++ b :: r⟩ = pure b := by
  have hpref : s <+: s ++ b :: r := List.prefix_append s (b :: r)
  simp [nodeProj, hpref]

/-- At a node $x$ with `x.node = s`, `nodeProj U s x` evaluates to `U s`. -/
lemma nodeProj_of_eq {s : List ℕ} {x : UltrafilterTreeSpace U} (hx : x.node = s) :
    nodeProj U s x = U s := by simp [nodeProj, hx]

/-- At any node $x$ extending `s ++ [b]`, `nodeProj U s x` evaluates to `pure b`. -/
lemma nodeProj_of_append_singleton_prefix {s : List ℕ} {b : ℕ} {x : UltrafilterTreeSpace U}
    (hb : (s ++ [b]) <+: x.node) :
    nodeProj U s x = pure b := by
  rcases hb with ⟨r, hr⟩
  have hpref : s <+: x.node := ⟨b :: r, by simpa [List.append_assoc] using hr⟩
  have hdrop : x.node.drop s.length = b :: r := by
    rw [← hr, List.append_assoc, List.singleton_append, List.drop_left]
  simp [nodeProj, hpref, hdrop]

/-- Outside the subtree of $s$ (`¬ s <+: x.node`), `nodeProj U s x` evaluates to `pure 0`. -/
lemma nodeProj_of_not_prefix {s : List ℕ} {x : UltrafilterTreeSpace U} (hnp : ¬ s <+: x.node) :
    nodeProj U s x = pure 0 := by simp [nodeProj, hnp]

private lemma eq_or_append_singleton_prefix_of_prefix {s l : List ℕ} (h : s <+: l) :
    l = s ∨ ∃ b : ℕ, (s ++ [b]) <+: l := by
  rcases h with ⟨r, rfl⟩
  cases r with
  | nil => exact Or.inl (List.append_nil s)
  | cons b rest => exact Or.inr ⟨b, rest, by simp [List.append_assoc]⟩

private lemma mem_coneWithout_univ_iff {s : List ℕ} {x : UltrafilterTreeSpace U} :
    x ∈ coneWithout (U := U) s Set.univ ↔ s <+: x.node := by
  rw [mem_coneWithout_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | ⟨b, -, hb⟩); exacts [List.prefix_rfl, (List.prefix_append s [b]).trans hb]
  · rcases eq_or_append_singleton_prefix_of_prefix h with heq | ⟨b, hb⟩
    exacts [Or.inl heq, Or.inr ⟨b, Set.mem_univ b, hb⟩]

/-- When every `U t` is a free ultrafilter, `nodeProj U s` is continuous from
`UltrafilterTreeSpace U` to `Ultrafilter ℕ`. -/
@[fun_prop]
theorem continuous_nodeProj (hfree : ∀ t, (U t).IsFree) (s : List ℕ) :
    Continuous (nodeProj U s) := by
  rw [continuous_def]
  intro W hWo
  rw [isOpen_iff]
  intro x hxW
  change nodeProj U s x ∈ W at hxW
  by_cases hsx : s <+: x.node
  · rcases eq_or_append_singleton_prefix_of_prefix hsx with heq | ⟨b, hb⟩
    · have hUsW : U s ∈ W := nodeProj_of_eq heq ▸ hxW
      have hmem : {c : ℕ | (pure c : Ultrafilter ℕ) ∈ W} ∈ U s :=
        Ultrafilter.tendsto_pure_self (U s) (hWo.mem_nhds hUsW)
      rw [heq]
      refine Filter.mem_of_superset hmem fun c hc ↦ ?_
      change nodeProj U s (x.child c) ∈ W
      have hpref : (s ++ [c]) <+: (x.child c).node := by rw [child_node, heq]
      rwa [nodeProj_of_append_singleton_prefix hpref]
    · have hpbW : (pure b : Ultrafilter ℕ) ∈ W := nodeProj_of_append_singleton_prefix hb ▸ hxW
      refine Filter.mem_of_superset Filter.univ_mem fun c _ ↦ ?_
      change nodeProj U s (x.child c) ∈ W
      have hpref : (s ++ [b]) <+: (x.child c).node :=
        hb.trans (by rw [child_node]; exact List.prefix_append x.node [c])
      rwa [nodeProj_of_append_singleton_prefix hpref]
  · have hp0W : (pure 0 : Ultrafilter ℕ) ∈ W := nodeProj_of_not_prefix hsx ▸ hxW
    let F : Set ℕ := {c : ℕ | x.node ++ [c] = s}
    have hF_fin : F.Finite := Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ by
      simpa using hc₁.trans hc₂.symm
    have hFc : Fᶜ ∈ U x.node :=
      (Ultrafilter.isFree_iff_compl_mem_of_finite (U x.node)).mp (hfree x.node) F hF_fin
    refine Filter.mem_of_superset hFc fun c hc ↦ ?_
    change nodeProj U s (x.child c) ∈ W
    have hnp : ¬ s <+: (x.child c).node := by
      rw [child_node, List.prefix_concat_iff]
      rintro (rfl | hsx'); exacts [hc rfl, hsx hsx']
    rwa [nodeProj_of_not_prefix hnp]

private lemma exists_clopen_mem_and_notMem_stoneCechClopen
    (hfree : ∀ s, (U s).IsFree) (s : UltrafilterTreeSpace U)
    {z : StoneCech (UltrafilterTreeSpace U)} (hz : z ≠ stoneCechUnit s) :
    ∃ K : Set (UltrafilterTreeSpace U),
      ∃ hK : IsClopen K, s ∈ K ∧ z ∉ stoneCechClopen hK := by
  obtain ⟨O, V, hOo, hVo, hsO, hzV, hOV⟩ := t2_separation hz.symm
  obtain ⟨K, hK, hsK, hKO⟩ := (isTopologicalBasis_clopens_of_isFree hfree).exists_subset_of_mem_open
    hsO (hOo.preimage continuous_stoneCechUnit)
  refine ⟨K, hK, hsK, fun hzK ↦ ?_⟩
  rw [stoneCechClopen_eq_closure_image hK] at hzK
  exact closure_minimal (by rintro _ ⟨x, hxK, rfl⟩; exact Set.disjoint_left.mp hOV (hKO hxK))
    hVo.isClosed_compl hzK hzV

private lemma extend_nodeProj_mem_closure_image
    (hfree : ∀ t, (U t).IsFree) (s : List ℕ) {C : Set (UltrafilterTreeSpace U)} (hC : IsClopen C)
    {z : StoneCech (UltrafilterTreeSpace U)} (hz : z ∈ stoneCechClopen hC) :
    stoneCechExtend (continuous_nodeProj hfree s) z ∈ closure (nodeProj U s '' C) := by
  let βπ := stoneCechExtend (continuous_nodeProj hfree s)
  rw [stoneCechClopen_eq_closure_image hC] at hz
  have himg : βπ z ∈ closure (βπ '' (stoneCechUnit '' C)) :=
    image_closure_subset_closure_image
      (continuous_stoneCechExtend (continuous_nodeProj hfree s)) ⟨z, hz, rfl⟩
  rwa [← Set.image_comp, stoneCechExtend_extends] at himg

private lemma stoneCechExtend_nodeProj_mem_basic
    (hfree : ∀ t, (U t).IsFree) {s : List ℕ} {B : Set ℕ} (hB : B ∈ U s)
    {z : StoneCech (UltrafilterTreeSpace U)}
    (hz : z ∈ stoneCechClopen (isClopen_coneWithout hfree s hB)) :
    B ∈ stoneCechExtend (continuous_nodeProj hfree s) z := by
  refine closure_minimal ?_ (ultrafilter_isClosed_basic B)
    (extend_nodeProj_mem_closure_image hfree s (isClopen_coneWithout hfree s hB) hz)
  rintro _ ⟨x, heq | ⟨b, hbB, hb⟩, rfl⟩
  · simpa [nodeProj_of_eq heq] using hB
  · simpa [nodeProj_of_append_singleton_prefix hb] using hbB

private lemma mem_stoneCechClopen_of_notMem_extend_nodeProj
    (hfree : ∀ t, (U t).IsFree) (s : List ℕ)
    {C D : Set (UltrafilterTreeSpace U)} (hC : IsClopen C) (hD : IsClopen D)
    (P : Set ℕ) {z : StoneCech (UltrafilterTreeSpace U)}
    (hz : z ∈ stoneCechClopen hC)
    (himg : ∀ x ∈ C \ D, P ∈ nodeProj U s x)
    (hnot : P ∉ stoneCechExtend (continuous_nodeProj hfree s) z) :
    z ∈ stoneCechClopen hD := by
  let hDiff : IsClopen (C \ D) := hC.inter hD.compl
  have hcov : C ⊆ D ∪ (C \ D) := fun x hx ↦ by
    by_cases hxD : x ∈ D; exacts [Or.inl hxD, Or.inr ⟨hx, hxD⟩]
  have hz_union := stoneCechClopen_mono hC (hD.union hDiff) hcov hz
  rw [stoneCechClopen_union hD hDiff] at hz_union
  refine hz_union.resolve_right fun hz_diff ↦ hnot ?_
  have hcl : closure (nodeProj U s '' (C \ D)) ⊆ {w : Ultrafilter ℕ | P ∈ w} :=
    closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact himg x hx) (ultrafilter_isClosed_basic P)
  exact hcl (extend_nodeProj_mem_closure_image hfree s hDiff hz_diff)

private lemma mem_stoneCechClopen_coneWithout_of_extend_eq
    (hfree : ∀ t, (U t).IsFree) {s : List ℕ} {B : Set ℕ} (hB : B ∈ U s)
    {z : StoneCech (UltrafilterTreeSpace U)}
    (hz_all : z ∈ stoneCechClopen (isClopen_coneWithout hfree s Filter.univ_mem))
    (hz_eq : stoneCechExtend (continuous_nodeProj hfree s) z = U s) :
    z ∈ stoneCechClopen (isClopen_coneWithout hfree s hB) := by
  refine mem_stoneCechClopen_of_notMem_extend_nodeProj hfree s
    (isClopen_coneWithout hfree s Filter.univ_mem) (isClopen_coneWithout hfree s hB) Bᶜ
    hz_all ?_ ?_
  · rintro x ⟨heq | ⟨b, -, hb⟩, hxNotB⟩
    · exact False.elim (hxNotB (Or.inl heq))
    · have hbNotB : b ∉ B := fun hbB ↦ hxNotB (Or.inr ⟨b, hbB, hb⟩)
      simpa [nodeProj_of_append_singleton_prefix hb] using hbNotB
  · intro hBc
    exact (U s).empty_notMem (Set.inter_compl_self B ▸ Filter.inter_mem hB (hz_eq ▸ hBc))

private lemma mem_stoneCechClopen_child_of_extend_eq_pure
    (hfree : ∀ t, (U t).IsFree) {s : List ℕ} {S : Set ℕ} (hS : S ∈ U s) {b : ℕ}
    {z : StoneCech (UltrafilterTreeSpace U)}
    (hz : z ∈ stoneCechClopen (isClopen_coneWithout hfree s hS))
    (hz_eq : stoneCechExtend (continuous_nodeProj hfree s) z = pure b) :
    z ∈ stoneCechClopen (isClopen_coneWithout hfree (s ++ [b]) Filter.univ_mem) := by
  refine mem_stoneCechClopen_of_notMem_extend_nodeProj hfree s
    (isClopen_coneWithout hfree s hS)
    (isClopen_coneWithout hfree (s ++ [b]) Filter.univ_mem) {b}ᶜ hz ?_ ?_
  · rintro x ⟨hxS, hxNotChild⟩
    rw [mem_coneWithout_univ_iff] at hxNotChild
    rcases hxS with heq | ⟨c, _, hc⟩
    · simpa [nodeProj_of_eq heq] using
        (Ultrafilter.isFree_iff_compl_mem_of_finite (U s)).mp (hfree s) {b} (Set.finite_singleton b)
    · have hcb : c ≠ b := fun hEq ↦ hxNotChild (hEq ▸ hc)
      simpa [nodeProj_of_append_singleton_prefix hc] using hcb
  · intro hbc
    exact (hz_eq ▸ hbc : ({b}ᶜ : Set ℕ) ∈ (pure b : Ultrafilter ℕ)) rfl

private lemma finite_prefixes (l : List ℕ) : {s : List ℕ | s <+: l}.Finite := by
  refine ((Finset.range (l.length + 1)).finite_toSet.image (fun n ↦ l.take n)).subset fun s hs ↦ ?_
  have hlen : s.length < l.length + 1 := Nat.lt_succ_of_le hs.length_le
  rcases hs with ⟨r, rfl⟩
  exact ⟨s.length, Finset.mem_coe.mpr (Finset.mem_range.mpr hlen), List.take_left⟩

private lemma finite_append_singleton_prefixes (l : List ℕ) :
    {p : List ℕ × ℕ | (p.1 ++ [p.2]) <+: l}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : List ℕ × ℕ ↦ p.1 ++ [p.2])
    ((finite_prefixes l).subset fun _ ⟨⟨s, b⟩, hp, hEq⟩ ↦ hEq ▸ hp) ?_
  rintro ⟨s₁, b₁⟩ _ ⟨s₂, b₂⟩ _ (hEq : s₁ ++ [b₁] = s₂ ++ [b₂])
  exact Prod.ext (by simpa using congrArg List.dropLast hEq)
    (by simpa using congrArg List.getLast? hEq)

private lemma exists_weakPPoint_avoiding_set
    {u : Ultrafilter ℕ} (hu : u.IsWeakPPoint) (w : ℕ → Ultrafilter ℕ) :
    ∃ S ∈ u, ∀ m : ℕ, (w m).IsFree → w m ≠ u → S ∉ w m := by
  classical
  by_cases hex : ∃ m₀ : ℕ, (w m₀).IsFree ∧ w m₀ ≠ u
  · obtain ⟨m₀, hm₀⟩ := hex
    let V : ℕ → Ultrafilter ℕ := fun m ↦ if (w m).IsFree ∧ w m ≠ u then w m else w m₀
    have hV : ∀ m : ℕ, (V m).IsFree ∧ V m ≠ u := fun m ↦ by
      dsimp only [V]; split_ifs with hm; exacts [hm, hm₀]
    obtain ⟨S, hSu, hnot⟩ := hu.2 V hV
    refine ⟨S, hSu, fun m hfree hne ↦ ?_⟩
    have hVm : V m = w m := by
      dsimp only [V]; split_ifs with hm; exacts [rfl, False.elim (hm ⟨hfree, hne⟩)]
    exact hVm ▸ hnot m
  · push Not at hex
    exact ⟨Set.univ, Filter.univ_mem, fun m hfree hne ↦ False.elim (hne (hex m hfree))⟩

private def prunedAvoidingSubtree (t₀ : UltrafilterTreeSpace U)
    (S : List ℕ → Set ℕ)
    (D : UltrafilterTreeSpace U → ℕ → Set (UltrafilterTreeSpace U)) :
    Set (UltrafilterTreeSpace U) :=
  {x : UltrafilterTreeSpace U | t₀.node <+: x.node ∧
    (∀ s : List ℕ, ∀ b : ℕ,
      t₀.node <+: s → (s ++ [b]) <+: x.node →
        b ∈ S s ∧ ∀ k ≤ b, (⟨s ++ [b]⟩ : UltrafilterTreeSpace U) ∈ D ⟨s⟩ k → x ∈ D ⟨s⟩ k) ∧
    (∀ s : List ℕ,
      t₀.node <+: s → s <+: x.node →
        ∀ k ≤ s.length - t₀.node.length, x ∈ D ⟨s⟩ k)}

private lemma self_mem_prunedAvoidingSubtree (t₀ : UltrafilterTreeSpace U)
    (S : List ℕ → Set ℕ)
    (D : UltrafilterTreeSpace U → ℕ → Set (UltrafilterTreeSpace U))
    (hD_mem : ∀ s m, s ∈ D s m) :
    t₀ ∈ prunedAvoidingSubtree t₀ S D := by
  refine ⟨List.prefix_rfl, fun s b ht₀s hsb ↦ ?_, fun s ht₀s hst₀ k hk ↦ ?_⟩
  · have hlen1 := ht₀s.length_le
    have hlen2 := hsb.length_le
    rw [List.length_append, List.length_singleton] at hlen2
    omega
  · have hseq : s = t₀.node := List.IsPrefix.eq_of_length hst₀
      (le_antisymm hst₀.length_le ht₀s.length_le)
    subst hseq; rw [Nat.sub_self, Nat.le_zero] at hk; subst hk
    exact hD_mem t₀ 0

private lemma isClopen_prunedAvoidingSubtree (hfree : ∀ s : List ℕ, (U s).IsFree)
    (t₀ : UltrafilterTreeSpace U) {S : List ℕ → Set ℕ} (hS_mem : ∀ s, S s ∈ U s)
    {D : UltrafilterTreeSpace U → ℕ → Set (UltrafilterTreeSpace U)}
    (hD_clopen : ∀ s m, IsClopen (D s m)) (hD_mem : ∀ s m, s ∈ D s m) :
    IsClopen (prunedAvoidingSubtree t₀ S D) := by
  refine ⟨isClosed_iff.mpr fun x hmem ↦ ?_, isOpen_iff.mpr fun x hxM ↦ ?_⟩
  · obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := ((hfree x.node).infinite_of_mem hmem).nontrivial
    have hne_t₀ : t₀.node ≠ x.node ++ [a₁] := fun heq ↦ by
      have hpref₂ : t₀.node <+: x.node ++ [a₂] := ha₂.1
      rw [heq] at hpref₂
      exact hne12 (by simpa using List.IsPrefix.eq_of_length hpref₂ (by simp))
    have ht₀x : t₀.node <+: x.node := (List.prefix_concat_iff.mp ha₁.1).resolve_left hne_t₀
    refine ⟨ht₀x, fun s b ht₀s hsb ↦ ?_, fun s ht₀s hsx k hk ↦ ?_⟩
    · have hsb₁ : (s ++ [b]) <+: (x.child a₁).node :=
        hsb.trans (by rw [child_node]; exact List.prefix_append x.node [a₁])
      refine ⟨(ha₁.2.1 s b ht₀s hsb₁).1, fun k hkb hsbD ↦
        (isClosed_iff.mp (hD_clopen ⟨s⟩ k).isClosed) x
          (Filter.mem_of_superset hmem fun a haM ↦ ?_)⟩
      have hsba : (s ++ [b]) <+: (x.child a).node :=
        hsb.trans (by rw [child_node]; exact List.prefix_append x.node [a])
      exact (haM.2.1 s b ht₀s hsba).2 k hkb hsbD
    · refine (isClosed_iff.mp (hD_clopen ⟨s⟩ k).isClosed) x
        (Filter.mem_of_superset hmem fun a haM ↦ ?_)
      have hsxa : s <+: (x.child a).node :=
        hsx.trans (by rw [child_node]; exact List.prefix_append x.node [a])
      exact haM.2.2 s ht₀s hsxa k hk
  · let P₁ : Set ((List ℕ × ℕ) × ℕ) :=
      {q | t₀.node <+: q.1.1 ∧ (q.1.1 ++ [q.1.2]) <+: x.node ∧ q.2 ≤ q.1.2 ∧
        (⟨q.1.1 ++ [q.1.2]⟩ : UltrafilterTreeSpace U) ∈ D ⟨q.1.1⟩ q.2}
    have hP₁_fin : P₁.Finite := by
      refine ((finite_append_singleton_prefixes x.node).biUnion
        (t := fun p : List ℕ × ℕ ↦ (Finset.range (p.2 + 1) : Set ℕ).image (fun k ↦ (p, k)))
        fun p _ ↦ ((Finset.range (p.2 + 1)).finite_toSet.image _)).subset ?_
      rintro ⟨⟨s, b⟩, k⟩ ⟨-, hsb, hkb, -⟩
      exact Set.mem_biUnion hsb
        ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hkb)), rfl⟩
    let P₂ : Set (List ℕ × ℕ) :=
      {q | t₀.node <+: q.1 ∧ q.1 <+: x.node ∧ q.2 ≤ q.1.length - t₀.node.length}
    have hP₂_fin : P₂.Finite := by
      refine ((finite_prefixes x.node).biUnion
        (t := fun s : List ℕ ↦ (Finset.range (s.length - t₀.node.length + 1) : Set ℕ).image
          (fun k ↦ (s, k)))
        fun s _ ↦ ((Finset.range _).finite_toSet.image _)).subset ?_
      rintro ⟨s, k⟩ ⟨-, hsx, hk⟩
      exact Set.mem_biUnion hsx
        ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), rfl⟩
    have hmem₁ : (⋂ q ∈ P₁, {a : ℕ | x.child a ∈ D ⟨q.1.1⟩ q.2}) ∈ U x.node :=
      (Filter.biInter_mem hP₁_fin).mpr fun q hq ↦
        (hD_clopen ⟨q.1.1⟩ q.2).isOpen x ((hxM.2.1 q.1.1 q.1.2 hq.1 hq.2.1).2 q.2 hq.2.2.1 hq.2.2.2)
    have hmem₂ : (⋂ q ∈ P₂, {a : ℕ | x.child a ∈ D ⟨q.1⟩ q.2}) ∈ U x.node :=
      (Filter.biInter_mem hP₂_fin).mpr fun q hq ↦
        (hD_clopen ⟨q.1⟩ q.2).isOpen x (hxM.2.2 q.1 hq.1 hq.2.1 q.2 hq.2.2)
    refine Filter.mem_of_superset (Filter.inter_mem (hS_mem x.node) (Filter.inter_mem hmem₁ hmem₂))
      fun a ⟨haS, ha₁, ha₂⟩ ↦ ?_
    refine ⟨hxM.1.trans (by rw [child_node]; exact List.prefix_append x.node [a]),
      fun s b ht₀s hsb ↦ ?_, fun s ht₀s hsxa k hk ↦ ?_⟩
    · rw [child_node, List.prefix_concat_iff] at hsb
      rcases hsb with heq | hsb_x
      · have hs : s = x.node := by simpa using congrArg List.dropLast heq
        have hba : b = a := by simpa using congrArg List.getLast? heq
        subst hs; subst hba; exact ⟨haS, fun _ _ h ↦ h⟩
      · exact ⟨(hxM.2.1 s b ht₀s hsb_x).1, fun k hkb hsbD ↦
          Set.mem_iInter₂.mp ha₁ ((s, b), k) ⟨ht₀s, hsb_x, hkb, hsbD⟩⟩
    · rw [child_node, List.prefix_concat_iff] at hsxa
      rcases hsxa with rfl | hsx
      · exact hD_mem (x.child a) k
      · exact Set.mem_iInter₂.mp ha₂ (s, k) ⟨ht₀s, hsx, hk⟩

/-- **Dow–Gubbi–Szymański $\omega$-Bounded Remainder Theorem** (1988): if every node ultrafilter
`U s` is a weak $p$-point on $\mathbb{N}$, then every countable subset $A$ of the Stone–Čech
remainder of `UltrafilterTreeSpace U` has closure in `StoneCech (UltrafilterTreeSpace U)` contained
in the remainder. -/
theorem closure_subset_remainder_of_countable (hWP : ∀ s : List ℕ, (U s).IsWeakPPoint)
    {A : Set (StoneCech (UltrafilterTreeSpace U))}
    (hA_sub : A ⊆ compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _))
    (hA_cnt : A.Countable) :
    closure A ⊆ compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  obtain ⟨y, rfl⟩ := hA_cnt.exists_eq_range hAne
  have hfree : ∀ s : List ℕ, (U s).IsFree := fun s ↦ (hWP s).isFree
  have hy_ne : ∀ (s : UltrafilterTreeSpace U) (m : ℕ), y m ≠ stoneCechUnit s :=
    fun s m hEq ↦ hA_sub (Set.mem_range_self m) ⟨s, hEq.symm⟩
  intro z hz_cl
  rw [mem_compactificationRemainder_iff]
  rintro ⟨t₀, rfl⟩
  -- Step 1: Choose clopen separators D s m, weak p-point avoiding sets S s, and pruned subtree M.
  choose D hD_clopen hD_mem hD_avoid using fun (s : UltrafilterTreeSpace U) (m : ℕ) ↦
    exists_clopen_mem_and_notMem_stoneCechClopen hfree s (hy_ne s m)
  let βπ : ∀ s : List ℕ, StoneCech (UltrafilterTreeSpace U) → Ultrafilter ℕ :=
    fun s ↦ stoneCechExtend (continuous_nodeProj hfree s)
  choose S hS_mem hS_avoid using
    fun s : List ℕ ↦ exists_weakPPoint_avoiding_set (hWP s) (fun m ↦ βπ s (y m))
  let M := prunedAvoidingSubtree t₀ S D
  have hM : IsClopen M := isClopen_prunedAvoidingSubtree hfree t₀ hS_mem hD_clopen hD_mem
  have ht₀M : t₀ ∈ M := self_mem_prunedAvoidingSubtree t₀ S D hD_mem
  obtain ⟨_, hyM, m, rfl⟩ := mem_closure_iff.mp hz_cl (stoneCechClopen hM)
    (isClopen_stoneCechClopen hM).isOpen ((stoneCechUnit_mem_stoneCechClopen_iff hM).mpr ht₀M)
  -- Step 2: Inductively descend depth d ≤ m in the subtree while keeping y m ∈ stoneCechClopen.
  let hSub : ∀ s : List ℕ, IsClopen (coneWithout (U := U) s Set.univ) :=
    fun s ↦ isClopen_coneWithout hfree s Filter.univ_mem
  have hind : ∀ d : ℕ, d ≤ m →
      ∃ s : List ℕ, t₀.node <+: s ∧ s.length = t₀.node.length + d ∧
        y m ∈ stoneCechClopen (hM.inter (hSub s)) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨t₀.node, List.prefix_rfl, (Nat.add_zero _).symm,
        stoneCechClopen_mono hM (hM.inter (hSub t₀.node))
          (fun x hxM ↦ ⟨hxM, mem_coneWithout_univ_iff.mpr hxM.1⟩) hyM⟩
    | succ d ih =>
      intro hdm
      obtain ⟨s, ht₀s, hlen, hys⟩ := ih (Nat.le_of_succ_le hdm)
      have hsub_cone : M ∩ coneWithout (U := U) s Set.univ ⊆ coneWithout (U := U) s (S s) := by
        intro x ⟨hxM, hxSub⟩
        rcases eq_or_append_singleton_prefix_of_prefix (mem_coneWithout_univ_iff.mp hxSub) with
          heq | ⟨b, hb⟩
        · exact Or.inl heq
        · exact Or.inr ⟨b, (hxM.2.1 s b ht₀s hb).1, hb⟩
      have hys_cone : y m ∈ stoneCechClopen (isClopen_coneWithout hfree s (hS_mem s)) :=
        stoneCechClopen_mono (hM.inter (hSub s)) (isClopen_coneWithout hfree s (hS_mem s))
          hsub_cone hys
      have hne_Us : βπ s (y m) ≠ U s := by
        intro hEqU
        let B : Set ℕ := S s ∩ {b : ℕ | m ≤ b} ∩
          {b : ℕ | (⟨s ++ [b]⟩ : UltrafilterTreeSpace U) ∈ D ⟨s⟩ m}
        have hge_mem : {b : ℕ | m ≤ b} ∈ U s := by
          have hfin : {b : ℕ | b < m}.Finite := (Finset.range m).finite_toSet.subset fun b hb ↦
            Finset.mem_coe.mpr (Finset.mem_range.mpr hb)
          exact Filter.mem_of_superset
            ((Ultrafilter.isFree_iff_compl_mem_of_finite (U s)).mp (hfree s) _ hfin)
            fun b (hb : ¬ b < m) ↦ not_lt.mp hb
        have hB_mem : B ∈ U s := Filter.inter_mem (Filter.inter_mem (hS_mem s) hge_mem)
          ((hD_clopen ⟨s⟩ m).isOpen ⟨s⟩ (hD_mem ⟨s⟩ m))
        have hys_all : y m ∈ stoneCechClopen (hSub s) :=
          stoneCechClopen_mono (hM.inter (hSub s)) (hSub s) Set.inter_subset_right hys
        have hys_B : y m ∈ stoneCechClopen (isClopen_coneWithout hfree s hB_mem) :=
          mem_stoneCechClopen_coneWithout_of_extend_eq hfree hB_mem hys_all hEqU
        have hys_MB : y m ∈ stoneCechClopen (hM.inter (isClopen_coneWithout hfree s hB_mem)) := by
          rw [stoneCechClopen_inter hM (isClopen_coneWithout hfree s hB_mem)]
          exact ⟨hyM, hys_B⟩
        have hMB_sub : M ∩ coneWithout (U := U) s B ⊆ D ⟨s⟩ m := by
          rintro x ⟨hxM, heq | ⟨b, ⟨⟨-, hmb⟩, hbD⟩, hbpref⟩⟩
          · exact UltrafilterTreeSpace.ext heq ▸ hD_mem ⟨s⟩ m
          · exact (hxM.2.1 s b ht₀s hbpref).2 m hmb hbD
        exact hD_avoid ⟨s⟩ m (stoneCechClopen_mono
          (hM.inter (isClopen_coneWithout hfree s hB_mem)) (hD_clopen ⟨s⟩ m) hMB_sub hys_MB)
      have hS_in_ym : S s ∈ βπ s (y m) :=
        stoneCechExtend_nodeProj_mem_basic hfree (hS_mem s) hys_cone
      have hnot_free : ¬ (βπ s (y m)).IsFree := fun hfr ↦ hS_avoid s m hfr hne_Us hS_in_ym
      obtain ⟨b, hb_eq⟩ :=
        not_not.mp ((Ultrafilter.isFree_iff_notMem_range_pure _).not.mp hnot_free)
      have hy_child : y m ∈ stoneCechClopen (hSub (s ++ [b])) :=
        mem_stoneCechClopen_child_of_extend_eq_pure hfree (hS_mem s) hys_cone hb_eq.symm
      refine ⟨s ++ [b], ht₀s.trans (List.prefix_append s [b]), ?_, ?_⟩
      · rw [List.length_append, List.length_singleton, hlen, Nat.add_assoc]
      · rw [stoneCechClopen_inter hM (hSub (s ++ [b]))]; exact ⟨hyM, hy_child⟩
  -- Step 3: At depth d = m, M ∩ T_{s_m} ⊆ D ⟨s_m⟩ m contradicts avoidance of y m.
  obtain ⟨s_m, ht₀sm, hlen_m, hysm⟩ := hind m le_rfl
  have hsub_Dm : M ∩ coneWithout (U := U) s_m Set.univ ⊆ D ⟨s_m⟩ m := fun x ⟨hxM, hxSub⟩ ↦
    hxM.2.2 s_m ht₀sm (mem_coneWithout_univ_iff.mp hxSub) m (by omega)
  exact hD_avoid ⟨s_m⟩ m (stoneCechClopen_mono (hM.inter (hSub s_m)) (hD_clopen ⟨s_m⟩ m)
    hsub_Dm hysm)

/-- When every `U s` is a weak $p$-point on $\mathbb{N}$, the Stone–Čech remainder of
`UltrafilterTreeSpace U` is $\omega$-bounded (`OmegaBoundedSpace`). -/
theorem omegaBoundedSpace_remainder (hWP : ∀ s : List ℕ, (U s).IsWeakPPoint) :
    OmegaBoundedSpace
      (compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _)) :=
  omegaBoundedSpace_subtype_of_closure_subset (closure_subset_remainder_of_countable hWP)

/-- When every `U s` is a weak $p$-point on $\mathbb{N}$, the Stone–Čech remainder of
`UltrafilterTreeSpace U` is countably compact (`CountablyCompactSpace`). -/
theorem countablyCompactSpace_remainder (hWP : ∀ s : List ℕ, (U s).IsWeakPPoint) :
    CountablyCompactSpace
      (compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _)) :=
  countablyCompactSpace_subtype_of_closure_subset (closure_subset_remainder_of_countable hWP)

end DowGubbiSzymanski

end UltrafilterTreeSpace

/-! ### Part 3: Crowdedness, nowhere separability, and condensation of nowhere separable sums -/

section RemainderProperties

/-- Every nowhere separable topological space is crowded (no singleton is open). -/
theorem IsNowhereSeparable.not_isOpen_singleton {Z : Type*} [TopologicalSpace Z]
    (hZ : IsNowhereSeparable Z) (z : Z) : ¬ IsOpen ({z} : Set Z) := fun hzo ↦
  hZ {z} hzo (Set.singleton_nonempty z) inferInstance

/-- No nonempty nowhere separable topological space is countable. -/
theorem IsNowhereSeparable.not_countable {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    (hZ : IsNowhereSeparable Z) : ¬ Countable Z := fun _ ↦
  hZ Set.univ isOpen_univ Set.univ_nonempty inferInstance

/-- Every nonempty nowhere separable topological space is infinite. -/
theorem IsNowhereSeparable.infinite {Z : Type*} [TopologicalSpace Z] [Nonempty Z]
    (hZ : IsNowhereSeparable Z) : Infinite Z := by
  by_contra hfin; rw [not_infinite_iff_finite] at hfin; exact hZ.not_countable inferInstance

/-- If $X$ is a countable crowded Tychonoff space, its Stone–Čech remainder
$\beta X \setminus \iota(X)$ is dense in `StoneCech X`. -/
theorem dense_remainder_stoneCech_of_countable_crowded {X : Type u} [TopologicalSpace X]
    [Countable X] [T35Space X] (hcrowd : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Dense (compactificationRemainder (stoneCechUnit : X → StoneCech X)) := by
  rw [dense_iff_inter_open]
  intro O hOo hOne
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hO_sub : O ⊆ Set.range (stoneCechUnit : X → StoneCech X) := fun z hzO ↦
    by_contra fun hz_rem ↦ Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hzO, hz_rem⟩
  let _ : Countable O := ((Set.countable_range stoneCechUnit).mono hO_sub).to_subtype
  let _ : Nonempty O := hOne.to_subtype
  let _ : BaireSpace O := hOo.baireSpace
  obtain ⟨e, he⟩ := exists_surjective_nat O
  have hcov : (⋃ n : ℕ, ({e n} : Set O)) = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ let ⟨n, hn⟩ := he p; Set.mem_iUnion.mpr ⟨n, hn.symm⟩
  obtain ⟨n, q, hq_int⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_singleton) hcov
  have hq_eq : q = e n := interior_subset hq_int
  rw [hq_eq] at hq_int
  have h_int_eq : interior ({e n} : Set O) = {e n} :=
    Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hq_int)
  have hopen_Y : IsOpen ({(e n : StoneCech X)} : Set (StoneCech X)) := by
    simpa using hOo.isOpenMap_subtypeVal {e n} (h_int_eq ▸ isOpen_interior)
  obtain ⟨x, hx⟩ := hO_sub (e n).property
  exact not_isOpen_singleton_stoneCechUnit (hcrowd x) (hx ▸ hopen_Y)

/-- For any $T_1$ space $Y$ and map $\iota : X \to Y$ with dense range, if the remainder
`compactificationRemainder ι` is dense in $Y$, then the remainder is crowded. -/
theorem not_isOpen_singleton_remainder_of_dense {X : Type u} {Y : Type v}
    [TopologicalSpace Y] [T1Space Y] {ι : X → Y} (hdense_ι : DenseRange ι)
    (hdense_rem : Dense (compactificationRemainder ι))
    (p : compactificationRemainder ι) :
    ¬ IsOpen ({p} : Set (compactificationRemainder ι)) := by
  intro hp_open
  obtain ⟨O, hOo, hOeq⟩ := isOpen_induced_iff.mp hp_open
  have hpO : (p : Y) ∈ O := by
    have hp_pre : p ∈ (Subtype.val ⁻¹' O : Set (compactificationRemainder ι)) := by
      rw [hOeq]; exact Set.mem_singleton p
    exact hp_pre
  have hOdiff_ne : (O \ {(p : Y)}).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    have hO_sing : O = {(p : Y)} := Set.Subset.antisymm
      (fun y hyO ↦ by_contra fun hyne ↦ Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hyO, hyne⟩)
      (Set.singleton_subset_iff.mpr hpO)
    obtain ⟨_, hy_sing, x, rfl⟩ :=
      hdense_ι.inter_open_nonempty {(p : Y)} (hO_sing ▸ hOo) (Set.singleton_nonempty _)
    exact p.property ⟨x, Set.mem_singleton_iff.mp hy_sing⟩
  obtain ⟨y, ⟨hyO, hyne⟩, hy_rem⟩ :=
    hdense_rem.inter_open_nonempty (O \ {(p : Y)}) (hOo.sdiff isClosed_singleton) hOdiff_ne
  have hy_pre : (⟨y, hy_rem⟩ : compactificationRemainder ι) ∈ Subtype.val ⁻¹' O := hyO
  rw [hOeq, Set.mem_singleton_iff] at hy_pre
  exact hyne (congrArg Subtype.val hy_pre)

/-- For any countable crowded Tychonoff space $X$, its Stone–Čech remainder is crowded. -/
theorem not_isOpen_singleton_remainder_stoneCech_of_countable_crowded {X : Type u}
    [TopologicalSpace X] [Countable X] [T35Space X] (hcrowd : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (p : compactificationRemainder (stoneCechUnit : X → StoneCech X)) :
    ¬ IsOpen ({p} : Set (compactificationRemainder (stoneCechUnit : X → StoneCech X))) :=
  not_isOpen_singleton_remainder_of_dense denseRange_stoneCechUnit
    (dense_remainder_stoneCech_of_countable_crowded hcrowd) p

/-- Let $X$ be a crowded Tychonoff space whose Stone–Čech remainder $X^*$ is closed under closures
of countable subsets in `StoneCech X`. Then every dense subset $Q \subseteq \mathrm{StoneCech}\;X$
such that $Q \setminus X^*$ is finite is nowhere separable in the subspace topology. -/
theorem isNowhereSeparable_subtype_of_dense_of_closure_subset {X : Type u} [TopologicalSpace X]
    [T35Space X] (hcrowd : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hcl : ∀ {A : Set (StoneCech X)},
      A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X) → A.Countable →
        closure A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X))
    {Q : Set (StoneCech X)} (hQ_dense : Dense Q)
    (hQ_fin : (Q \ compactificationRemainder (stoneCechUnit : X → StoneCech X)).Finite) :
    IsNowhereSeparable Q := by
  let rem := compactificationRemainder (stoneCechUnit : X → StoneCech X)
  let F : Set (StoneCech X) := Q \ rem
  intro U hUo hUne hsepU
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := @exists_countable_dense U _ hsepU
  let incl : U → StoneCech X := fun u ↦ (u.val : StoneCech X)
  have hincl_cont : Continuous incl := continuous_subtypeVal.comp continuous_subtypeVal
  let D : Set (StoneCech X) := incl '' D₀
  have hD_cnt : D.Countable := hD₀_cnt.image incl
  have hD_sub_Q : D ⊆ Q := by rintro _ ⟨u, -, rfl⟩; exact u.val.property
  obtain ⟨O, hOo, hUeq⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨⟨z₀, hz₀Q⟩, hz₀U⟩ := hUne
  have hz₀O : z₀ ∈ O := by rw [← hUeq] at hz₀U; exact hz₀U
  have hOQ_sub_clD : O ∩ Q ⊆ closure D := fun z ⟨hzO, hzQ⟩ ↦ mem_closure_iff.mpr fun W hWo hzW ↦ by
    have hzU : (⟨z, hzQ⟩ : Q) ∈ U := by rw [← hUeq]; exact hzO
    obtain ⟨u, huW, huD₀⟩ := hD₀_dense.inter_open_nonempty (incl ⁻¹' W) (hWo.preimage hincl_cont)
      ⟨⟨⟨z, hzQ⟩, hzU⟩, hzW⟩
    exact ⟨incl u, huW, ⟨u, huD₀, rfl⟩⟩
  have hO_sub_clOQ : O ⊆ closure (O ∩ Q) := fun z hzO ↦ mem_closure_iff.mpr fun W hWo hzW ↦
    let ⟨w, ⟨hwW, hwO⟩, hwQ⟩ := hQ_dense.inter_open_nonempty (W ∩ O) (hWo.inter hOo) ⟨z, hzW, hzO⟩
    ⟨w, hwW, hwO, hwQ⟩
  have hO_sub_clD : O ⊆ closure D :=
    (hO_sub_clOQ.trans (closure_mono hOQ_sub_clD)).trans closure_closure.le
  have hD_decomp : D ⊆ (D ∩ rem) ∪ F := fun z hzD ↦ by
    by_cases hz_rem : z ∈ rem; exacts [Or.inl ⟨hzD, hz_rem⟩, Or.inr ⟨hD_sub_Q hzD, hz_rem⟩]
  have hclD_sub : closure D ⊆ rem ∪ F := calc
    closure D ⊆ closure ((D ∩ rem) ∪ F) := closure_mono hD_decomp
    _ = closure (D ∩ rem) ∪ closure F := closure_union
    _ = closure (D ∩ rem) ∪ F := by rw [hQ_fin.isClosed.closure_eq]
    _ ⊆ rem ∪ F := Set.union_subset_union_left F
      (hcl Set.inter_subset_right (hD_cnt.mono Set.inter_subset_left))
  have hO_sub_remF : O ⊆ rem ∪ F := hO_sub_clD.trans hclD_sub
  have hOF_ne : (O \ F).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    have hO_fin : O.Finite := hQ_fin.subset fun w hwO ↦
      by_contra fun hwF ↦ Set.eq_empty_iff_forall_notMem.mp hemp w ⟨hwO, hwF⟩
    have hz₀_open : IsOpen ({z₀} : Set (StoneCech X)) := by
      have hEq : ({z₀} : Set (StoneCech X)) = O \ (O \ {z₀}) := by
        ext w; simp only [Set.mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
        exact ⟨fun h ↦ ⟨h ▸ hz₀O, fun _ ↦ h⟩, fun h ↦ h.2 h.1⟩
      rw [hEq]; exact hOo.sdiff ((hO_fin.subset Set.sdiff_subset).isClosed)
    obtain ⟨_, hz_eq, x, rfl⟩ :=
      denseRange_stoneCechUnit.inter_open_nonempty {z₀} hz₀_open (Set.singleton_nonempty z₀)
    rw [Set.mem_singleton_iff] at hz_eq
    exact not_isOpen_singleton_stoneCechUnit (hcrowd x) (hz_eq ▸ hz₀_open)
  obtain ⟨_, ⟨hxO, hxNotF⟩, x, rfl⟩ :=
    denseRange_stoneCechUnit.inter_open_nonempty (O \ F) (hOo.sdiff hQ_fin.isClosed) hOF_ne
  rcases hO_sub_remF hxO with hx_rem | hxF
  · exact apply_notMem_compactificationRemainder stoneCechUnit x hx_rem
  · exact hxNotF hxF

/-- If $X$ is a countable crowded Tychonoff space whose Stone–Čech remainder $X^*$ satisfies
$\overline{A} \subseteq X^*$ for all countable $A \subseteq X^*$, then $X^*$ is nowhere separable.
-/
theorem isNowhereSeparable_remainder_stoneCech_of_closure_subset {X : Type u}
    [TopologicalSpace X] [Countable X] [T35Space X] (hcrowd : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hcl : ∀ {A : Set (StoneCech X)},
      A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X) → A.Countable →
        closure A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X)) :
    IsNowhereSeparable (compactificationRemainder (stoneCechUnit : X → StoneCech X)) :=
  isNowhereSeparable_subtype_of_dense_of_closure_subset hcrowd hcl
    (dense_remainder_stoneCech_of_countable_crowded hcrowd) (by simp)

/-- If $X$ is a countable crowded Tychonoff space whose Stone–Čech remainder $X^*$ satisfies
$\overline{A} \subseteq X^*$ for all countable $A \subseteq X^*$, then $X^*$ is
$\omega$-resolvable. -/
theorem isOmegaResolvable_remainder_stoneCech_of_closure_subset {X : Type u}
    [TopologicalSpace X] [Countable X] [T35Space X] (hcrowd : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (hcl : ∀ {A : Set (StoneCech X)},
      A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X) → A.Countable →
        closure A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X)) :
    IsOmegaResolvable (compactificationRemainder (stoneCechUnit : X → StoneCech X)) := by
  let rem := compactificationRemainder (stoneCechUnit : X → StoneCech X)
  let _ : CountablyCompactSpace rem := countablyCompactSpace_subtype_of_closure_subset hcl
  let _ : SeparableSpace (StoneCech X) :=
    SeparableSpace.of_denseRange stoneCechUnit denseRange_stoneCechUnit
  have hw : topologicalWeight rem ≤ (𝔠 : Cardinal.{u}) :=
    (topologicalWeight_subtype_le rem).trans
      (topologicalWeight_le_continuum_of_separableSpace (StoneCech X))
  exact isOmegaResolvable_of_countablyCompact_weight_le_continuum
    (not_isOpen_singleton_remainder_stoneCech_of_countable_crowded hcrowd) hw

namespace UltrafilterTreeSpace

variable {U : List ℕ → Ultrafilter ℕ}

/-- When every `U s` is free, the Stone–Čech remainder of `UltrafilterTreeSpace U` is dense in
`StoneCech (UltrafilterTreeSpace U)`. -/
theorem dense_remainder (hfree : ∀ s : List ℕ, (U s).IsFree) :
    Dense (compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _)) := by
  let _ : T35Space (UltrafilterTreeSpace U) := t35Space_of_isFree hfree
  exact dense_remainder_stoneCech_of_countable_crowded not_isOpen_singleton

/-- When every `U s` is free, the Stone–Čech remainder of `UltrafilterTreeSpace U` is crowded. -/
theorem not_isOpen_singleton_remainder (hfree : ∀ s : List ℕ, (U s).IsFree)
    (p : compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _)) :
    ¬ IsOpen ({p} : Set (compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _))) :=
  not_isOpen_singleton_remainder_of_dense denseRange_stoneCechUnit (dense_remainder hfree) p

/-- When every `U s` is a weak $p$-point on $\mathbb{N}$, the Stone–Čech remainder of
`UltrafilterTreeSpace U` is nowhere separable (`IsNowhereSeparable`). -/
theorem isNowhereSeparable_remainder (hWP : ∀ s : List ℕ, (U s).IsWeakPPoint) :
    IsNowhereSeparable
      (compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _)) := by
  let _ : T35Space (UltrafilterTreeSpace U) := t35Space_of_isFree fun s ↦ (hWP s).isFree
  exact isNowhereSeparable_remainder_stoneCech_of_closure_subset not_isOpen_singleton
    (closure_subset_remainder_of_countable hWP)

/-- When every `U s` is a weak $p$-point on $\mathbb{N}$, the Stone–Čech remainder of
`UltrafilterTreeSpace U` is $\omega$-resolvable (`IsOmegaResolvable`). -/
theorem isOmegaResolvable_remainder (hWP : ∀ s : List ℕ, (U s).IsWeakPPoint) :
    IsOmegaResolvable
      (compactificationRemainder (stoneCechUnit : UltrafilterTreeSpace U → _)) := by
  let _ : T35Space (UltrafilterTreeSpace U) := t35Space_of_isFree fun s ↦ (hWP s).isFree
  exact isOmegaResolvable_remainder_stoneCech_of_closure_subset not_isOpen_singleton
    (closure_subset_remainder_of_countable hWP)

end UltrafilterTreeSpace

/-- **Dow–Gubbi–Szymański Existence Theorem**: there exists a countably infinite, crowded,
extremally disconnected, Tychonoff space $X$ whose Stone–Čech remainder $X^*$ is dense in
`StoneCech X`, closed under closures of countable subsets in `StoneCech X`, $\omega$-bounded,
crowded, nowhere separable, and $\omega$-resolvable. -/
theorem exists_countable_crowded_extremallyDisconnected_omegaBounded_remainder :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Countable X) (_ : Infinite X)
      (_ : T35Space X) (_ : ExtremallyDisconnected X),
      (∀ x : X, ¬ IsOpen ({x} : Set X)) ∧
      Dense (compactificationRemainder (stoneCechUnit : X → StoneCech X)) ∧
      (∀ A : Set (StoneCech X),
        A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X) → A.Countable →
          closure A ⊆ compactificationRemainder (stoneCechUnit : X → StoneCech X)) ∧
      OmegaBoundedSpace (compactificationRemainder (stoneCechUnit : X → StoneCech X)) ∧
      IsNowhereSeparable (compactificationRemainder (stoneCechUnit : X → StoneCech X)) ∧
      IsOmegaResolvable (compactificationRemainder (stoneCechUnit : X → StoneCech X)) := by
  obtain ⟨u₀, hu₀⟩ := Ultrafilter.exists_isWeakPPoint
  let U : List ℕ → Ultrafilter ℕ := fun _ ↦ u₀
  have hWP : ∀ s : List ℕ, (U s).IsWeakPPoint := fun _ ↦ hu₀
  let X := UltrafilterTreeSpace U
  let _ : T35Space X := UltrafilterTreeSpace.t35Space_of_isFree fun s ↦ (hWP s).isFree
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    UltrafilterTreeSpace.not_isOpen_singleton,
    UltrafilterTreeSpace.dense_remainder fun s ↦ (hWP s).isFree,
    fun _ ↦ UltrafilterTreeSpace.closure_subset_remainder_of_countable hWP,
    UltrafilterTreeSpace.omegaBoundedSpace_remainder hWP,
    UltrafilterTreeSpace.isNowhereSeparable_remainder hWP,
    UltrafilterTreeSpace.isOmegaResolvable_remainder hWP⟩

private lemma dense_subtype_image {Y : Type*} [TopologicalSpace Y] {R : Set Y}
    (hR : Dense R) {S : Set R} (hS : Dense S) : Dense (Subtype.val '' S) := by
  rw [dense_iff_inter_open]
  intro O hOo hOne
  obtain ⟨y, hyO, hyR⟩ := hR.inter_open_nonempty O hOo hOne
  obtain ⟨p, hpO, hpS⟩ := hS.inter_open_nonempty (Subtype.val ⁻¹' O)
    (hOo.preimage continuous_subtypeVal) ⟨⟨y, hyR⟩, hyO⟩
  exact ⟨(p : Y), hpO, ⟨p, hpS, rfl⟩⟩

/-- There exist a sequence $T : \mathbb{N} \to \mathrm{Type}$ of infinite, crowded, Tychonoff
spaces and an infinite, compact, Hausdorff, Tychonoff, separable, extremally disconnected space $Y$
such that every $T_n$ is nowhere separable and $\sum_{n : \mathbb{N}} T_n$ condenses onto $Y$. -/
theorem exists_nowhereSeparable_sigma_condensesOnto_compact_separable :
    ∃ (T : ℕ → Type) (_ : ∀ n : ℕ, TopologicalSpace (T n))
      (_ : ∀ n : ℕ, T35Space (T n)) (_ : ∀ n : ℕ, Infinite (T n))
      (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : T35Space Y) (_ : SeparableSpace Y) (_ : ExtremallyDisconnected Y) (_ : Infinite Y),
      (∀ (n : ℕ) (p : T n), ¬ IsOpen ({p} : Set (T n))) ∧
      (∀ n : ℕ, IsNowhereSeparable (T n)) ∧
      CondensesOnto (Σ n : ℕ, T n) Y := by
  classical
  obtain ⟨u₀, hu₀⟩ := Ultrafilter.exists_isWeakPPoint
  let U : List ℕ → Ultrafilter ℕ := fun _ ↦ u₀
  have hWP : ∀ s : List ℕ, (U s).IsWeakPPoint := fun _ ↦ hu₀
  let X := UltrafilterTreeSpace U
  let _ : T35Space X := UltrafilterTreeSpace.t35Space_of_isFree fun s ↦ (hWP s).isFree
  let Y := StoneCech X
  let rem := compactificationRemainder (stoneCechUnit : X → Y)
  have hrem_dense : Dense rem := UltrafilterTreeSpace.dense_remainder fun s ↦ (hWP s).isFree
  obtain ⟨S, hS_disj, hS_univ, hS_dense⟩ := UltrafilterTreeSpace.isOmegaResolvable_remainder hWP
  obtain ⟨fX, hfX⟩ := exists_injective_nat X
  let x : ℕ ≃ X := (Function.Embedding.antisymm (Infinite.natEmbedding X) ⟨fX, hfX⟩).some
  let Q : ℕ → Set Y := fun n ↦ Subtype.val '' S n ∪ {stoneCechUnit (x n)}
  let T : ℕ → Type := fun n ↦ Q n
  have hQ_dense : ∀ n : ℕ, Dense (Q n) := fun n ↦
    (dense_subtype_image hrem_dense (hS_dense n)).mono Set.subset_union_left
  have hQ_fin : ∀ n : ℕ, (Q n \ rem).Finite := fun n ↦ by
    refine (Set.finite_singleton (stoneCechUnit (x n))).subset ?_
    rintro z ⟨⟨p, -, rfl⟩ | hsing, hzNotRem⟩
    · exact False.elim (hzNotRem p.property)
    · exact hsing
  have hT_nowhere : ∀ n : ℕ, IsNowhereSeparable (T n) := fun n ↦
    isNowhereSeparable_subtype_of_dense_of_closure_subset UltrafilterTreeSpace.not_isOpen_singleton
      (UltrafilterTreeSpace.closure_subset_remainder_of_countable hWP) (hQ_dense n) (hQ_fin n)
  have hT_ne : ∀ n : ℕ, Nonempty (T n) := fun n ↦ ⟨⟨stoneCechUnit (x n), Or.inr rfl⟩⟩
  have hT_inf : ∀ n : ℕ, Infinite (T n) := fun n ↦
    @IsNowhereSeparable.infinite (T n) _ (hT_ne n) (hT_nowhere n)
  have hQ_disj : Pairwise (Disjoint on Q) := fun m n hmn ↦ Set.disjoint_left.mpr fun z hzm hzn ↦ by
    by_cases hz_rem : z ∈ rem
    · obtain ⟨pm, hpm, rfl⟩ := hzm.resolve_right fun hsing ↦
        apply_notMem_compactificationRemainder stoneCechUnit (x m)
          ((Set.mem_singleton_iff.mp hsing) ▸ hz_rem)
      obtain ⟨pn, hpn, hval⟩ := hzn.resolve_right fun hsing ↦
        apply_notMem_compactificationRemainder stoneCechUnit (x n)
          ((Set.mem_singleton_iff.mp hsing) ▸ hz_rem)
      exact Set.disjoint_left.mp (hS_disj hmn) hpm ((Subtype.ext hval.symm) ▸ hpn)
    · have hzm' : z = stoneCechUnit (x m) :=
        hzm.resolve_left fun ⟨p, _, hp⟩ ↦ hz_rem (hp ▸ p.property)
      have hzn' : z = stoneCechUnit (x n) :=
          hzn.resolve_left fun ⟨p, _, hp⟩ ↦ hz_rem (hp ▸ p.property)
      exact hmn (x.injective (isEmbedding_stoneCechUnit.injective (hzm'.symm.trans hzn')))
  have hQ_univ : (⋃ n : ℕ, Q n) = Set.univ := Set.eq_univ_of_forall fun z ↦ by
    by_cases hz_rem : z ∈ rem
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hS_univ ▸ Set.mem_univ (⟨z, hz_rem⟩ : rem))
      exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨⟨z, hz_rem⟩, hn, rfl⟩⟩
    · obtain ⟨w, rfl⟩ := not_not.mp (mem_compactificationRemainder_iff.not.mp hz_rem)
      exact Set.mem_iUnion.mpr ⟨x.symm w, Or.inr (by simp)⟩
  let φ : (Σ n : ℕ, T n) → Y := fun p ↦ p.2.val
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun z ↦ ?_⟩
    · rintro ⟨m, ym⟩ ⟨n, yn⟩ hEq
      have hval : (ym : Y) = (yn : Y) := hEq
      by_cases hmn : m = n
      · subst hmn; exact congrArg (Sigma.mk m) (Subtype.ext hval)
      · exact False.elim (Set.disjoint_left.mp (hQ_disj hmn) ym.property (hval.symm ▸ yn.property))
    · obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp (hQ_univ ▸ Set.mem_univ z)
      exact ⟨⟨n, ⟨z, hzn⟩⟩, rfl⟩
  let _ : SeparableSpace Y :=
    SeparableSpace.of_denseRange stoneCechUnit denseRange_stoneCechUnit
  let _ : ExtremallyDisconnected Y := extremallyDisconnected_stoneCech X
  let _ : Infinite Y := Infinite.of_injective _ isEmbedding_stoneCechUnit.injective
  exact ⟨T, fun _ ↦ inferInstance, fun _ ↦ inferInstance, hT_inf,
    Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun n p ↦ (hT_nowhere n).not_isOpen_singleton p, hT_nowhere,
    ⟨φ, continuous_sigma fun _ ↦ continuous_subtypeVal, hφ_bij⟩⟩

/-- If a countable topological sum $\sum_{n : \mathbb{N}} T_n$ of nowhere separable spaces
condenses onto a nonempty Hausdorff separable Baire space $Y$, then not every summand $T_n$ is
$\sigma$-compact. -/
theorem not_forall_sigmaCompactSpace_of_nowhereSeparable_condensesOnto
    {T : ℕ → Type*} [∀ n, TopologicalSpace (T n)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [BaireSpace Y] [SeparableSpace Y] [Nonempty Y]
    (hnowhere : ∀ n : ℕ, IsNowhereSeparable (T n))
    (hcond : CondensesOnto (Σ n : ℕ, T n) Y) :
    ¬ ∀ n : ℕ, SigmaCompactSpace (T n) := by
  intro hsigma
  obtain ⟨n, hn⟩ := exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto_baire hcond
  exact not_areSomewhereHomeomorphic_of_isNowhereSeparable_of_separableSpace (hnowhere n) hn

end RemainderProperties

end TopologicalSpace
