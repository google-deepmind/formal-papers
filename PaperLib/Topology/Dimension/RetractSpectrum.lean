/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.InductiveDimension.Classes

import PaperLib.Topology.ContinuousMap.MibuFactorization
import PaperLib.Topology.Dimension.CantorBundleTrivialization
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Retract-Admissible Spectral Steps for Zero-Dimensional Retracts of Cantor Cubes

This module develops the spectral building blocks underlying Shchepin's characterization of Cantor
cubes (E. V. Shchepin, *Functors and uncountable powers of compacta*, Uspekhi Mat. Nauk 36
(1981), 3–62; see also R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989):
1. Closed topological embedding of any compact Hausdorff zero-dimensional space $X$ of infinite
   weight $\aleph_0 \le w(X)$ into a Cantor cube $A \to \mathrm{Bool}$ with $\#A = w(X)$.
2. $r$-admissible coordinate subsets $B \subseteq A$ for a continuous retraction
   $r : C(A \to \mathrm{Bool}, P)$ onto a closed subset $P \subseteq (A \to \mathrm{Bool})$
   (`TopologicalSpace.IsRetractAdmissible`), closure under arbitrary unions, and countable
   $r$-admissible envelopes via Mibu's coordinate factorization theorem.
3. Openness of the bonding projections $P_C \to P_B$ between $r$-admissible faces, countable
   $r$-admissible enlargements $C \supseteq B$ whose fibers have no isolated points, and
   successor-stage bundle trivialization via `exists_fiberwise_cantorBundle_trivialization`.
4. Non-degenerate witness on an uncountable Cantor cube separating admissible from non-admissible
   coordinate sets and exercising the successor-stage trivialization.

All results are proved under standard Lean axioms.

## Main declarations

- `TopologicalSpace.exists_closedEmbedding_cantorCube_of_compact_zeroDimensional`: closed
  embedding into $A \to \mathrm{Bool}$ with $\#A = w(X)$.
- `TopologicalSpace.IsRetractAdmissible`, `TopologicalSpace.isRetractAdmissible_def`,
  `TopologicalSpace.isRetractAdmissible_iff`, `TopologicalSpace.isRetractAdmissible_empty`,
  `TopologicalSpace.isRetractAdmissible_iUnion`, `TopologicalSpace.isRetractAdmissible_union`,
  `TopologicalSpace.exists_countable_isRetractAdmissible`: $r$-admissible coordinate subsets and
  their closure and countable-envelope properties.
- `TopologicalSpace.exists_countable_no_isolated_retract_step`: countable $r$-admissible
  enlargements with non-isolated fibers.
- `TopologicalSpace.exists_succ_retract_homeomorph`: successor-stage fiberwise homeomorphism
  $(C.\mathrm{domRestrict}''\,P) \simeqₜ (B.\mathrm{domRestrict}''\,P) \times
  ((C \setminus B) \to \mathrm{Bool})$.
- `TopologicalSpace.exists_nontrivial_retractSpectrum_witness`: non-degenerate retract-spectrum
  witness on an uncountable Cantor cube.

## References

* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Cardinal Filter Function Set Topology

namespace TopologicalSpace

universe u

section ClopenCubeEmbedding

/-- Every compact Hausdorff zero-dimensional space $X$ of infinite weight $\aleph_0 \le w(X)$
admits a closed topological embedding into a Cantor cube $A \to \mathrm{Bool}$ of cardinality
$\#A = w(X)$. -/
theorem exists_closedEmbedding_cantorCube_of_compact_zeroDimensional
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    (hw : Cardinal.aleph0 ≤ topologicalWeight X) :
    ∃ (A : Type u) (e : X → (A → Bool)),
      #A = topologicalWeight X ∧ IsClosedEmbedding e := by
  classical
  obtain ⟨ℬ, hℬ_basis, hℬ_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  have hℬ_inf : Cardinal.aleph0 ≤ #↥ℬ := hℬ_card.symm ▸ hw
  let Pair := {p : ↥ℬ × ↥ℬ // closure p.1.val ⊆ p.2.val}
  have hclopen_sep (p : Pair) :
      ∃ W : Clopens X, closure p.val.1.val ⊆ (W : Set X) ∧ (W : Set X) ⊆ p.val.2.val := by
    have hdisj : Disjoint (closure p.val.1.val) (p.val.2.val)ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr p.property
    have hultra : UltranormalSpace X := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
    obtain ⟨U, hUc, hclU, hUdisj⟩ :=
      hultra.exists_isClopen_of_disjoint
        isClosed_closure (hℬ_basis.isOpen p.val.2.property).isClosed_compl hdisj
    exact ⟨⟨U, hUc⟩, hclU, Set.disjoint_compl_right_iff_subset.mp hUdisj⟩
  choose W hW_cl hW_sub using hclopen_sep
  let A := Pair ⊕ (topologicalWeight X).ord.ToType
  have hPair_le : #Pair ≤ topologicalWeight X := by
    calc #Pair ≤ #(↥ℬ × ↥ℬ) := Cardinal.mk_subtype_le _
      _ = #↥ℬ * #↥ℬ := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ = #↥ℬ := Cardinal.mul_eq_self hℬ_inf
      _ = topologicalWeight X := hℬ_card
  have hA_card : #A = topologicalWeight X := by
    dsimp only [A]
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    refine le_antisymm ?_ le_add_self
    calc #Pair + topologicalWeight X
        ≤ topologicalWeight X + topologicalWeight X := add_le_add hPair_le le_rfl
      _ = topologicalWeight X := Cardinal.add_eq_self hw
  let e : X → (A → Bool) := fun x a ↦
    match a with
    | Sum.inl p => decide (x ∈ (W p : Set X))
    | Sum.inr _ => false
  have he_cont : Continuous e := by
    refine continuous_pi fun a ↦ ?_
    cases a with
    | inl p =>
      rw [continuous_iff_isClosed]
      intro S _
      have hpre : (fun x : X ↦ decide (x ∈ (W p : Set X))) ⁻¹' S =
          (if true ∈ S then (W p : Set X) else ∅) ∪
          (if false ∈ S then (W p : Set X)ᶜ else ∅) := by
        ext x
        change decide (x ∈ (W p : Set X)) ∈ S ↔
          x ∈ (if true ∈ S then (W p : Set X) else ∅) ∪
            (if false ∈ S then (W p : Set X)ᶜ else ∅)
        by_cases hx : x ∈ (W p : Set X)
        · rw [decide_eq_true hx]
          simp [hx]
        · rw [decide_eq_false hx]
          simp [hx]
      rw [hpre]
      refine IsClosed.union ?_ ?_
      · split_ifs
        · exact (W p).isClopen'.isClosed
        · exact isClosed_empty
      · split_ifs
        · exact (W p).isClopen'.isOpen.isClosed_compl
        · exact isClosed_empty
    | inr _ => exact continuous_const
  have he_inj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨U₂, hU₂_mem, hxU₂, hy_not⟩ :=
      hℬ_basis.exists_subset_of_mem_open (Set.mem_compl_singleton_iff.mpr hne)
        isClosed_singleton.isOpen_compl
    obtain ⟨V, ⟨hxV, hVo⟩, hclV⟩ :=
      (hasBasis_opens_closure x).mem_iff.mp ((hℬ_basis.isOpen hU₂_mem).mem_nhds hxU₂)
    obtain ⟨U₁, hU₁_mem, hxU₁, hU₁V⟩ := hℬ_basis.exists_subset_of_mem_open hxV hVo
    let p : Pair := ⟨(⟨U₁, hU₁_mem⟩, ⟨U₂, hU₂_mem⟩), (closure_mono hU₁V).trans hclV⟩
    have hxW : x ∈ (W p : Set X) := hW_cl p (subset_closure hxU₁)
    have hyW : y ∉ (W p : Set X) := fun hyW ↦
      Set.mem_compl_singleton_iff.mp (hy_not (hW_sub p hyW)) rfl
    have heq : decide (x ∈ (W p : Set X)) = decide (y ∈ (W p : Set X)) :=
      congr_fun hxy (Sum.inl p)
    simp [hxW, hyW] at heq
  exact ⟨A, e, hA_card, he_cont.isClosedEmbedding he_inj⟩

end ClopenCubeEmbedding

section PrivateHelpers

private noncomputable def prodRestrictHomeomorph {A : Type*} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {B C : Set A} (hBC : B ⊆ C) :
    (∀ c : C, F c.val) ≃ₜ (∀ b : B, F b.val) × (∀ d : ↥(C \ B), F d.val) := by
  classical
  exact
    { toFun := fun x ↦ (Set.domRestrict₂ hBC x, Set.domRestrict₂ Set.sdiff_subset x)
      invFun := fun p c ↦
        if hcB : c.val ∈ B then p.1 ⟨c.val, hcB⟩ else p.2 ⟨c.val, ⟨c.property, hcB⟩⟩
      left_inv := fun x ↦ by
        funext ⟨c, hcC⟩
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun ⟨b, hb⟩ ↦ ?_) (funext fun ⟨d, hd⟩ ↦ ?_)
        · change (if hcB : b ∈ B then p.1 ⟨b, hcB⟩ else p.2 ⟨b, ⟨hBC hb, hcB⟩⟩) = p.1 ⟨b, hb⟩
          exact dite_eq_left hb
        · change (if hcB : d ∈ B then p.1 ⟨d, hcB⟩ else p.2 ⟨d, ⟨hd.1, hcB⟩⟩) = p.2 ⟨d, hd⟩
          exact dite_eq_right hd.2
      continuous_toFun :=
        (Pi.continuous_domRestrict₂ hBC).prodMk (Pi.continuous_domRestrict₂ Set.sdiff_subset)
      continuous_invFun := continuous_pi fun c ↦ by
        by_cases hcB : c.val ∈ B
        · exact ((continuous_apply (⟨c.val, hcB⟩ : B)).comp continuous_fst).congr fun p ↦ by
            symm; exact dite_eq_left hcB
        · exact ((continuous_apply
            (⟨c.val, ⟨c.property, hcB⟩⟩ : ↥(C \ B))).comp continuous_snd).congr
            fun p ↦ by symm; exact dite_eq_right hcB }

private lemma prodRestrictHomeomorph_symm_apply_mem {A : Type*} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {B C : Set A} (hBC : B ⊆ C)
    (p : (∀ b : B, F b.val) × (∀ d : ↥(C \ B), F d.val)) {c : C} (hcB : c.val ∈ B) :
    (prodRestrictHomeomorph F hBC).symm p c = p.1 ⟨c.val, hcB⟩ := by
  classical
  change (if hc : c.val ∈ B then p.1 ⟨c.val, hc⟩ else p.2 ⟨c.val, ⟨c.property, hc⟩⟩) =
      p.1 ⟨c.val, hcB⟩
  exact dite_eq_left hcB

private lemma prodRestrictHomeomorph_symm_apply_notMem {A : Type*} (F : A → Type*)
    [∀ a, TopologicalSpace (F a)] {B C : Set A} (hBC : B ⊆ C)
    (p : (∀ b : B, F b.val) × (∀ d : ↥(C \ B), F d.val)) {c : C} (hcB : c.val ∉ B) :
    (prodRestrictHomeomorph F hBC).symm p c = p.2 ⟨c.val, ⟨c.property, hcB⟩⟩ := by
  classical
  change (if hc : c.val ∈ B then p.1 ⟨c.val, hc⟩ else p.2 ⟨c.val, ⟨c.property, hc⟩⟩) =
      p.2 ⟨c.val, ⟨c.property, hcB⟩⟩
  exact dite_eq_right hcB

private lemma surjective_domRestrict_pi {A : Type*} {F : A → Type*} [∀ a, Nonempty (F a)]
    (B : Set A) : Function.Surjective (B.domRestrict : (∀ a, F a) → ∀ b : B, F b.val) := by
  classical
  intro y
  refine ⟨fun a ↦ if ha : a ∈ B then y ⟨a, ha⟩ else Classical.arbitrary (F a), ?_⟩
  funext ⟨b, hb⟩
  exact dite_eq_left hb

private lemma exists_factor_of_compact_t2 {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {π : X → Y} (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (φ : C(X, Z))
    (hfib : ∀ x₁ x₂ : X, π x₁ = π x₂ → φ x₁ = φ x₂) :
    ∃ ψ : C(Y, Z), ∀ x : X, ψ (π x) = φ x := by
  have hquot : Topology.IsQuotientMap π :=
    Topology.IsQuotientMap.of_surjective_continuous hπ_surj hπ_cont
  let ψfun : Y → Z := fun y ↦ φ (Function.surjInv hπ_surj y)
  have hcomp : ψfun ∘ π = φ := by
    ext x
    exact hfib _ _ (Function.surjInv_eq hπ_surj (π x))
  have hcont : Continuous ψfun := by
    rw [hquot.continuous_iff, hcomp]
    exact φ.continuous
  exact ⟨⟨ψfun, hcont⟩, fun x ↦ congrArg (fun g : X → Z ↦ g x) hcomp⟩

private lemma mk_finset_le_max_aleph0 (α : Type*) : #(Finset α) ≤ max Cardinal.aleph0 #α := by
  classical
  exact (Cardinal.mk_le_of_surjective fun s : Finset α ↦
    ⟨s.toList, Finset.toList_toFinset s⟩).trans (Cardinal.mk_list_le_max α)

private lemma biInter_openNhds_eq_singleton {X : Type*} [TopologicalSpace X] [T1Space X]
    (x : X) : (⋂ U ∈ openNhds x, U) = ({x} : Set X) := by
  ext y
  simp only [Set.mem_iInter, mem_openNhds_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy _ hU ↦ hy ▸ hU.2⟩
  by_contra hne
  exact hy {y}ᶜ ⟨isClosed_singleton.isOpen_compl, Ne.symm hne⟩ rfl

private lemma pointPseudocharacter_eq_pointCharacter {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nontrivial X] (x : X) :
    pointPseudocharacter x = pointCharacter x := by
  refine le_antisymm (pointPseudocharacter_le_pointCharacter x) ?_
  rw [pointPseudocharacter_def]
  refine le_csInf (nonempty_pointPseudocharacter_set x) ?_
  rintro _ ⟨𝒰, ⟨h𝒰sub, h𝒰inter⟩, rfl⟩
  have hinter : ⋂₀ 𝒰 = ({x} : Set X) := by
    rw [Set.sInter_eq_biInter, h𝒰inter, biInter_openNhds_eq_singleton]
  have h𝒰ne : 𝒰.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE, Set.sInter_empty] at hinter
    obtain ⟨y, hy⟩ := exists_ne x
    exact hy (Set.mem_singleton_iff.mp (hinter ▸ Set.mem_univ y))
  by_cases hfin : 𝒰.Finite
  · have hxopen : IsOpen ({x} : Set X) := hinter ▸ hfin.isOpen_sInter fun U hU ↦ (h𝒰sub hU).1
    have hle1 : pointCharacter x ≤ 1 := by
      simpa using pointCharacter_le_of_isBase (ℬ := {({x} : Set X)})
        (fun _ hU ↦ (Set.mem_singleton_iff.mp hU) ▸ ⟨hxopen, rfl⟩)
        fun W hW ↦ ⟨{x}, rfl, Set.singleton_subset_iff.mpr hW.2⟩
    exact hle1.trans (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr h𝒰ne.to_subtype))
  · classical
    have hinf : Cardinal.aleph0 ≤ #↥𝒰 :=
      Cardinal.aleph0_le_mk_iff.mpr (Set.infinite_coe_iff.mpr hfin)
    have hshrink : ∀ U : ↥𝒰, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U.val := fun U ↦ by
      obtain ⟨V, ⟨hxV, hVo⟩, hclV⟩ :=
        (hasBasis_opens_closure x).mem_iff.mp ((h𝒰sub U.property).1.mem_nhds (h𝒰sub U.property).2)
      exact ⟨V, hVo, hxV, hclV⟩
    choose V hVo hxV hVcl using hshrink
    let ℬ : Set (Set X) :=
      Set.range fun F : {F : Finset ↥𝒰 // F.Nonempty} ↦ ⋂ u ∈ F.val, V u
    have hsub : ℬ ⊆ openNhds x := by
      rintro _ ⟨F, rfl⟩
      exact ⟨isOpen_biInter_finset fun u _ ↦ hVo u, Set.mem_iInter₂.mpr fun u _ ↦ hxV u⟩
    have hbase : ∀ W ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ W := by
      rintro W ⟨hWo, hxW⟩
      have hdisj : Disjoint Wᶜ (⋂ u : ↥𝒰, closure (V u)) := by
        rw [Set.disjoint_left]
        intro y hyW hycl
        have hyU : y ∈ ⋂₀ 𝒰 := Set.mem_sInter.mpr fun u hu ↦
          hVcl ⟨u, hu⟩ (Set.mem_iInter.mp hycl ⟨u, hu⟩)
        rw [hinter] at hyU
        exact hyW (hyU ▸ hxW)
      obtain ⟨F, hF⟩ := hWo.isClosed_compl.isCompact.elim_finite_subfamily_closed
        (fun u : ↥𝒰 ↦ closure (V u)) (fun _ ↦ isClosed_closure) hdisj
      obtain ⟨u₀, hu₀⟩ := h𝒰ne
      refine ⟨_, ⟨⟨insert ⟨u₀, hu₀⟩ F, Finset.insert_nonempty _ _⟩, rfl⟩, fun y hy ↦ ?_⟩
      by_contra hyW
      exact Set.disjoint_left.mp hF hyW (Set.mem_iInter₂.mpr fun u hu ↦
        subset_closure (Set.mem_iInter₂.mp hy u (Finset.mem_insert_of_mem hu)))
    have hcard : #ℬ ≤ #↥𝒰 := (Cardinal.mk_range_le.trans (Cardinal.mk_subtype_le _)).trans
      ((mk_finset_le_max_aleph0 _).trans_eq (max_eq_right hinf))
    exact (pointCharacter_le_of_isBase hsub hbase).trans hcard

private lemma exists_finset_open_pi_subset {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {U : Set (∀ i, Y i)} (hU : IsOpen U) {x : ∀ i, Y i}
    (hx : x ∈ U) : ∃ (I : Finset ι) (V : ∀ i, Set (Y i)),
      (∀ i, IsOpen (V i) ∧ x i ∈ V i) ∧ Set.pi (↑I) V ⊆ U := by
  classical
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I, fun i ↦ if i ∈ I then u i else Set.univ, fun i ↦ ?_, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hu i hi
    · exact ⟨isOpen_univ, trivial⟩
  · have hyi := hy i hi
    simp only [Finset.mem_coe.mp hi, ↓reduceIte] at hyi
    exact hyi

end PrivateHelpers

section RetractAdmissible

/-- A subset $B \subseteq A$ is *$r$-admissible* for a continuous map $r : C(A \to \mathrm{Bool},
P)$ into a subset $P \subseteq (A \to \mathrm{Bool})$ if the restricted projection
$\pi_B \circ r$ depends only on the coordinates in $B$. -/
def IsRetractAdmissible {A : Type u} {P : Set (A → Bool)}
    (r : C(A → Bool, P)) (B : Set A) : Prop :=
  ∀ x y : A → Bool, B.domRestrict x = B.domRestrict y →
    B.domRestrict (r x).val = B.domRestrict (r y).val

/-- Definitional unfolding of `TopologicalSpace.IsRetractAdmissible`. -/
theorem isRetractAdmissible_def {A : Type u} {P : Set (A → Bool)}
    (r : C(A → Bool, P)) (B : Set A) :
    IsRetractAdmissible r B =
      (∀ x y : A → Bool, B.domRestrict x = B.domRestrict y →
        B.domRestrict (r x).val = B.domRestrict (r y).val) :=
  propext Iff.rfl

/-- Equivalence characterization of `TopologicalSpace.IsRetractAdmissible`. -/
@[simp, grind =]
theorem isRetractAdmissible_iff {A : Type u} {P : Set (A → Bool)}
    (r : C(A → Bool, P)) (B : Set A) :
    IsRetractAdmissible r B ↔
      ∀ x y : A → Bool, B.domRestrict x = B.domRestrict y →
        B.domRestrict (r x).val = B.domRestrict (r y).val :=
  iff_of_eq (isRetractAdmissible_def r B)

/-- The empty coordinate subset is $r$-admissible. -/
theorem isRetractAdmissible_empty {A : Type u} {P : Set (A → Bool)}
    (r : C(A → Bool, P)) : IsRetractAdmissible r ∅ :=
  fun _ _ _ ↦ funext fun ⟨_, hb⟩ ↦ hb.elim

/-- Arbitrary unions of $r$-admissible coordinate subsets are $r$-admissible. -/
theorem isRetractAdmissible_iUnion {A : Type u} {P : Set (A → Bool)}
    (r : C(A → Bool, P)) {ι : Type*} {B : ι → Set A}
    (hadm : ∀ i, IsRetractAdmissible r (B i)) :
    IsRetractAdmissible r (⋃ i, B i) := by
  intro x y hxy
  ext ⟨a, ha⟩
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
  have hBi : (B i).domRestrict x = (B i).domRestrict y := by
    ext ⟨b, hb⟩
    exact congr_fun hxy ⟨b, Set.mem_iUnion.mpr ⟨i, hb⟩⟩
  exact congr_fun (hadm i x y hBi) ⟨a, hai⟩

/-- Binary unions of $r$-admissible coordinate subsets are $r$-admissible. -/
theorem isRetractAdmissible_union {A : Type u} {P : Set (A → Bool)}
    (r : C(A → Bool, P)) {B₁ B₂ : Set A}
    (h₁ : IsRetractAdmissible r B₁) (h₂ : IsRetractAdmissible r B₂) :
    IsRetractAdmissible r (B₁ ∪ B₂) := by
  have heq : B₁ ∪ B₂ = ⋃ b : Bool, if b then B₁ else B₂ := by
    ext a
    simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨true, h1⟩) (fun h2 ↦ ⟨false, h2⟩),
      fun ⟨b, hb⟩ ↦ by cases b <;> [exact Or.inr hb; exact Or.inl hb]⟩
  rw [heq]
  exact isRetractAdmissible_iUnion r fun b ↦ by cases b <;> assumption

/-- Every countable subset $C \subseteq A$ is contained in a countable $r$-admissible subset. -/
theorem exists_countable_isRetractAdmissible {A : Type u} {P : Set (A → Bool)}
    (r : C(A → Bool, P)) {C : Set A} (hC : C.Countable) :
    ∃ B : Set A, B.Countable ∧ C ⊆ B ∧ IsRetractAdmissible r B := by
  classical
  have _ : MetrizableSpace Bool :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable Bool
  let _ : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
  have hstep : ∀ S : {S : Set A // S.Countable},
      ∃ T : {S : Set A // S.Countable}, S.val ⊆ T.val ∧
        ∀ x y : A → Bool, T.val.domRestrict x = T.val.domRestrict y →
          S.val.domRestrict (r x).val = S.val.domRestrict (r y).val := by
    intro S
    let φ : C((Set.univ : Set (A → Bool)), ↥S.val → Bool) :=
      ⟨fun x ↦ S.val.domRestrict (r x.val).val,
        (Pi.continuous_domRestrict S.val).comp (continuous_subtypeVal.comp
          (r.continuous.comp continuous_subtypeVal))⟩
    obtain ⟨B', hB'c, hSB', ψ, hψ⟩ :=
      exists_countable_factor_pi_countable isClosed_univ S.property φ
    refine ⟨⟨B', hB'c⟩, hSB', fun x y hxy ↦ ?_⟩
    have hx := hψ ⟨x, Set.mem_univ x⟩
    have hy := hψ ⟨y, Set.mem_univ y⟩
    change φ ⟨x, Set.mem_univ x⟩ = φ ⟨y, Set.mem_univ y⟩
    rw [hx, hy]
    exact congrArg ψ (Subtype.ext hxy)
  choose next hsub hfac using hstep
  let seq : ℕ → {S : Set A // S.Countable} := Nat.rec ⟨C, hC⟩ fun _ prev ↦ next prev
  let B : Set A := ⋃ n : ℕ, (seq n).val
  refine ⟨B, Set.countable_iUnion fun n ↦ (seq n).property, subset_iUnion (fun n ↦ (seq n).val) 0,
    fun x y hxy ↦ ?_⟩
  ext ⟨a, ha⟩
  obtain ⟨n, han⟩ := Set.mem_iUnion.mp ha
  have hseq_eq : (seq (n + 1)).val.domRestrict x = (seq (n + 1)).val.domRestrict y := by
    ext ⟨b, hb⟩
    exact congr_fun hxy ⟨b, Set.mem_iUnion.mpr ⟨n + 1, hb⟩⟩
  exact congr_fun (hfac (seq n) x y hseq_eq) ⟨a, han⟩

private lemma exists_induced_retraction_of_isRetractAdmissible {A : Type u}
    {P : Set (A → Bool)} (r : C(A → Bool, P))
    (hr : ∀ x : P, r x.val = x) {B : Set A} (hadm : IsRetractAdmissible r B) :
    ∃ rB : C(↥B → Bool, B.domRestrict '' P),
      (∀ z : B.domRestrict '' P, rB z.val = z) ∧
      (∀ x : A → Bool, (rB (B.domRestrict x)).val = B.domRestrict (r x).val) := by
  let φ : C(A → Bool, B.domRestrict '' P) :=
    ⟨fun x ↦ ⟨B.domRestrict (r x).val, ⟨(r x).val, (r x).property, rfl⟩⟩, by fun_prop⟩
  have hsurj : Function.Surjective (B.domRestrict : (A → Bool) → (↥B → Bool)) :=
    surjective_domRestrict_pi (F := fun _ : A ↦ Bool) B
  have hfib : ∀ x₁ x₂ : A → Bool, B.domRestrict x₁ = B.domRestrict x₂ → φ x₁ = φ x₂ :=
    fun x₁ x₂ h ↦ Subtype.ext (hadm x₁ x₂ h)
  obtain ⟨rB, hrB⟩ := exists_factor_of_compact_t2 (Pi.continuous_domRestrict B) hsurj φ hfib
  refine ⟨rB, fun z ↦ ?_, fun x ↦ congrArg Subtype.val (hrB x)⟩
  obtain ⟨x, hxP, hxz⟩ := z.property
  apply Subtype.ext
  rw [← hxz]
  have h1 := congrArg Subtype.val (hrB x)
  change (rB (B.domRestrict x)).val = B.domRestrict (r x).val at h1
  rw [h1, hr ⟨x, hxP⟩]

private lemma isOpenMap_restrict₂_of_isRetractAdmissible {A : Type u}
    {P : Set (A → Bool)} (r : C(A → Bool, P))
    (hr : ∀ x : P, r x.val = x) {B C : Set A} (hBC : B ⊆ C)
    (hadmB : IsRetractAdmissible r B) (hadmC : IsRetractAdmissible r C) :
    IsOpenMap (fun z : C.domRestrict '' P ↦
      (⟨Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC z.val, by
        obtain ⟨x, hxP, hzx⟩ := z.property
        exact ⟨x, hxP, funext fun ⟨b, hb⟩ ↦ congr_fun hzx ⟨b, hBC hb⟩⟩⟩ : B.domRestrict '' P)) := by
  classical
  obtain ⟨rB, hrB_id, hrB_comm⟩ := exists_induced_retraction_of_isRetractAdmissible r hr hadmB
  obtain ⟨rC, hrC_id, hrC_comm⟩ := exists_induced_retraction_of_isRetractAdmissible r hr hadmC
  let πBC : (↥C → Bool) → (↥B → Bool) := Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC
  let s := prodRestrictHomeomorph (fun _ : A ↦ Bool) hBC
  have hπBC_open : IsOpenMap πBC := by
    have hcomp : πBC = Prod.fst ∘ s := rfl
    rw [hcomp]
    exact isOpenMap_fst.comp s.isOpenMap
  have hrC_comm_B (w : ↥C → Bool) : πBC (rC w).val = (rB (πBC w)).val := by
    obtain ⟨x, rfl⟩ := surjective_domRestrict_pi (F := fun _ : A ↦ Bool) C w
    have hπ : πBC (C.domRestrict x) = B.domRestrict x := rfl
    rw [hrC_comm x, hπ, hrB_comm x]
    rfl
  intro U hUo
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  let W_C : Set (↥C → Bool) := (fun w ↦ (rC w).val) ⁻¹' V
  have hWC_open : IsOpen W_C := hVo.preimage (continuous_subtypeVal.comp rC.continuous)
  let W_B : Set (↥B → Bool) := πBC '' W_C
  have hWB_open : IsOpen W_B := hπBC_open W_C hWC_open
  refine isOpen_induced_iff.mpr ⟨(fun u ↦ (rB u).val) ⁻¹' W_B,
    hWB_open.preimage (continuous_subtypeVal.comp rB.continuous), ?_⟩
  ext u
  simp only [Set.mem_preimage, Set.mem_image, hrB_id u, W_B, W_C]
  constructor
  · rintro ⟨w, hwV, hwu⟩
    refine ⟨rC w, hwV, Subtype.ext ?_⟩
    change πBC (rC w).val = u.val
    rw [hrC_comm_B w, hwu, hrB_id u]
  · rintro ⟨z, hzV, hzu⟩
    refine ⟨z.val, ?_, congrArg Subtype.val hzu⟩
    rw [hrC_id z]
    exact hzV

private lemma exists_splitting_coord_of_card_lt {A : Type u}
    {P : Set (A → Bool)} (hP : IsClosed P)
    (hcharP : ∀ x : P, pointCharacter x = #A)
    {B : Set A} (hB_lt : #↥B < #A) (hinf : Cardinal.aleph0 ≤ #A)
    (z : B.domRestrict '' P) :
    ∃ a : A, a ∉ B ∧
      (∃ x ∈ P, B.domRestrict x = z.val ∧ x a = false) ∧
      (∃ y ∈ P, B.domRestrict y = z.val ∧ y a = true) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨x₀, hx₀P, hx₀z⟩ := z.property
  let x₀' : ↥P := ⟨x₀, hx₀P⟩
  have hfib_single : ∀ x ∈ P, B.domRestrict x = z.val → x = x₀ := by
    intro x hxP hxz
    funext a
    by_cases ha : a ∈ B
    · exact (congr_fun hxz ⟨a, ha⟩).trans (congr_fun hx₀z ⟨a, ha⟩).symm
    · cases hxa : x a <;> cases hx₀a : x₀ a
      · rfl
      · exact False.elim (hno a ha ⟨x, hxP, hxz, hxa⟩ x₀ hx₀P hx₀z hx₀a)
      · exact False.elim (hno a ha ⟨x₀, hx₀P, hx₀z, hx₀a⟩ x hxP hxz hxa)
      · rfl
  have _ : CompactSpace ↥P := isCompact_iff_compactSpace.mp hP.isCompact
  have hntP : Nontrivial ↥P := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hbasis : IsTopologicalBasis ({Set.univ} : Set (Set ↥P)) :=
      isTopologicalBasis_of_isOpen_of_nhds
        (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ isOpen_univ)
        fun y _ hyW _ ↦ ⟨Set.univ, Set.mem_singleton _, trivial,
          fun w _ ↦ (Subsingleton.elim w y).symm ▸ hyW⟩
    have hwP_le : topologicalWeight ↥P ≤ 1 := by
      simpa using topologicalWeight_le_card_of_isTopologicalBasis hbasis
    have hch_le : pointCharacter x₀' ≤ 1 :=
      ((pointCharacter_le_spaceCharacter x₀').trans
        (spaceCharacter_le_topologicalWeight ↥P)).trans hwP_le
    rw [hcharP x₀'] at hch_le
    exact not_lt_of_ge hch_le (Cardinal.one_lt_aleph0.trans_le hinf)
  let U_at (b : ↥B) : Set ↥P :=
    ((fun p : A → Bool ↦ p b.val) ∘ Subtype.val) ⁻¹' ({z.val b} : Set Bool)
  have hU_open (b : ↥B) : IsOpen (U_at b) :=
    (isOpen_discrete ({z.val b} : Set Bool)).preimage
      ((continuous_apply b.val).comp continuous_subtypeVal)
  have hx₀_U (b : ↥B) : x₀' ∈ U_at b := congr_fun hx₀z b
  let 𝒰 : Set (Set ↥P) := insert Set.univ (Set.range U_at)
  have h𝒰_nhds : 𝒰 ⊆ openNhds x₀' := by
    rintro _ (rfl | ⟨b, rfl⟩)
    · exact ⟨isOpen_univ, trivial⟩
    · exact ⟨hU_open b, hx₀_U b⟩
  have h𝒰_inter : ⋂₀ 𝒰 = ({x₀'} : Set ↥P) := by
    ext ⟨x, hxP⟩
    simp only [Set.mem_sInter, Set.mem_singleton_iff, Subtype.mk.injEq, x₀']
    refine ⟨fun hx ↦ hfib_single x hxP (funext fun b ↦ hx (U_at b) (Or.inr ⟨b, rfl⟩)), ?_⟩
    rintro rfl V (rfl | ⟨b, rfl⟩)
    · trivial
    · exact hx₀_U b
  have hps_le : pointPseudocharacter x₀' ≤ #𝒰 := by
    refine csInf_le (bddBelow_pointPseudocharacter_set x₀') ⟨𝒰, ⟨h𝒰_nhds, ?_⟩, rfl⟩
    rw [← Set.sInter_eq_biInter, h𝒰_inter]
    ext ⟨x, hxP⟩
    simp only [Set.mem_singleton_iff, Subtype.mk.injEq, Set.mem_iInter, mem_openNhds_iff, x₀']
    refine ⟨fun h _ hV ↦ h ▸ hV.2, fun hx ↦ ?_⟩
    by_contra hne
    have hne' : (⟨x, hxP⟩ : ↥P) ≠ x₀' := fun h ↦ hne (congrArg Subtype.val h)
    exact hx {⟨x, hxP⟩}ᶜ ⟨isClosed_singleton.isOpen_compl, Ne.symm hne'⟩ rfl
  have h𝒰_lt : #𝒰 < #A := by
    calc #𝒰 ≤ #(Set.range U_at) + 1 := Cardinal.mk_insert_le
      _ ≤ #↥B + 1 := add_le_add Cardinal.mk_range_le le_rfl
      _ < #A := Cardinal.add_lt_of_lt hinf hB_lt (Cardinal.one_lt_aleph0.trans_le hinf)
  have hps_eq : pointPseudocharacter x₀' = #A :=
    (pointPseudocharacter_eq_pointCharacter x₀').trans (hcharP x₀')
  exact not_lt_of_ge (hps_eq ▸ hps_le) h𝒰_lt

private lemma exists_finite_fiber_split_over_admissible {A : Type u}
    {P : Set (A → Bool)} (hP : IsClosed P) (r : C(A → Bool, P))
    (hr : ∀ x : P, r x.val = x)
    (hinf : Cardinal.aleph0 ≤ #A)
    (hcharP : ∀ x : P, pointCharacter x = #A)
    {B : Set A} (hB_lt : #↥B < #A) (hadmB : IsRetractAdmissible r B) :
    ∃ F : Finset A, Disjoint (F : Set A) B ∧
      ∀ z : B.domRestrict '' P,
        ∃ x ∈ P, ∃ y ∈ P, B.domRestrict x = z.val ∧ B.domRestrict y = z.val ∧
          ∃ a ∈ F, x a ≠ y a := by
  classical
  have hPB_closed : IsClosed (B.domRestrict '' P) :=
    (hP.isCompact.image (Pi.continuous_domRestrict B)).isClosed
  have _ : CompactSpace ↥(B.domRestrict '' P) :=
    isCompact_iff_compactSpace.mp hPB_closed.isCompact
  have _ : CompactSpace ↥P := isCompact_iff_compactSpace.mp hP.isCompact
  let πP : ↥P → ↥(B.domRestrict '' P) := fun x ↦ ⟨B.domRestrict x.val, ⟨x.val, x.property, rfl⟩⟩
  let O_split (a : ↥(Bᶜ : Set A)) : Set (B.domRestrict '' P) :=
    (πP '' {x : ↥P | x.val a.val = false}) ∩ (πP '' {x : ↥P | x.val a.val = true})
  have hO_open (a : ↥(Bᶜ : Set A)) : IsOpen (O_split a) := by
    obtain ⟨E, _, haE, hadmE⟩ := exists_countable_isRetractAdmissible r
      (Set.countable_singleton a.val)
    let C : Set A := B ∪ E
    have hBC : B ⊆ C := Set.subset_union_left
    have haC : a.val ∈ C := Or.inr (haE (Set.mem_singleton a.val))
    have hadmC : IsRetractAdmissible r C := isRetractAdmissible_union r hadmB hadmE
    let πCB : (C.domRestrict '' P) → (B.domRestrict '' P) := fun w ↦
      ⟨Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC w.val, by
        obtain ⟨x, hxP, hwx⟩ := w.property
        exact ⟨x, hxP, funext fun ⟨b, hb⟩ ↦ congr_fun hwx ⟨b, hBC hb⟩⟩⟩
    have hπCB_open : IsOpenMap πCB :=
      isOpenMap_restrict₂_of_isRetractAdmissible r hr hBC hadmB hadmC
    have himg (b : Bool) :
        πP '' {x : ↥P | x.val a.val = b} =
          πCB '' {w : C.domRestrict '' P | w.val ⟨a.val, haC⟩ = b} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨x, hxP, hxa, rfl⟩
        exact ⟨C.domRestrict x, ⟨x, hxP, rfl⟩, hxa, rfl⟩
      · rintro ⟨w, ⟨x, hxP, rfl⟩, hxa, rfl⟩
        exact ⟨x, hxP, hxa, rfl⟩
    dsimp only [O_split]
    rw [himg false, himg true]
    exact (hπCB_open _ ((isOpen_discrete ({false} : Set Bool)).preimage
        ((continuous_apply ⟨a.val, haC⟩).comp continuous_subtypeVal))).inter
      (hπCB_open _ ((isOpen_discrete ({true} : Set Bool)).preimage
        ((continuous_apply ⟨a.val, haC⟩).comp continuous_subtypeVal)))
  have hO_cov : (⋃ a : ↥(Bᶜ : Set A), O_split a) = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨a, haB, ⟨x, hxP, hxz, hxa⟩, ⟨y, hyP, hyz, hya⟩⟩ :=
      exists_splitting_coord_of_card_lt hP hcharP hB_lt hinf z
    exact Set.mem_iUnion.mpr ⟨⟨a, haB⟩, ⟨⟨⟨x, hxP⟩, hxa, Subtype.ext hxz⟩,
      ⟨⟨y, hyP⟩, hya, Subtype.ext hyz⟩⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O_split hO_open hO_cov.symm.subset
  let F : Finset A := t.image Subtype.val
  refine ⟨F, ?_, fun z ↦ ?_⟩
  · rw [Finset.coe_image]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, -, rfl⟩ haB
    exact a.property haB
  · obtain ⟨a, hat, ⟨⟨x, hx_f, hxz⟩, ⟨y, hy_t, hyz⟩⟩⟩ :=
      Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
    refine ⟨x.val, x.property, y.val, y.property, congrArg Subtype.val hxz, congrArg Subtype.val
        hyz,
      a.val, Finset.mem_image.mpr ⟨a, hat, rfl⟩, ?_⟩
    rw [hx_f, hy_t]
    exact Bool.false_ne_true

/-- Given an $r$-admissible subset $B \subseteq A$ with $\#B < \#A$ and a target coordinate
$a_{\mathrm{pick}} \in A$, there exists an $r$-admissible enlargement $C \supseteq B$ containing
$a_{\mathrm{pick}}$ with $C \setminus B$ countably infinite, $\#C < \#A$, and every fiber of
$P_C \to P_B$ free of isolated points. -/
theorem exists_countable_no_isolated_retract_step {A : Type u}
    {P : Set (A → Bool)} (hP : IsClosed P) (r : C(A → Bool, P))
    (hr : ∀ x : P, r x.val = x)
    (hunc : Cardinal.aleph0 < #A)
    (hcharP : ∀ x : P, pointCharacter x = #A)
    (a_pick : A) {B : Set A} (hB_lt : #↥B < #A) (hadmB : IsRetractAdmissible r B) :
    ∃ C : Set A, B ⊆ C ∧ a_pick ∈ C ∧ (C \ B).Countable ∧ (C \ B).Infinite ∧
      #↥C < #A ∧ IsRetractAdmissible r C ∧
      ∀ (x : A → Bool), x ∈ P → ∀ (I_fin : Finset ↥(C \ B)),
        ∃ y ∈ P, B.domRestrict y = B.domRestrict x ∧
          (∀ d ∈ I_fin, y d.val = x d.val) ∧
          ∃ d : ↥(C \ B), y d.val ≠ x d.val := by
  classical
  have hnext :
      ∀ S : {S : Set A // B ⊆ S ∧ #↥S < #A ∧ IsRetractAdmissible r S ∧ (S \ B).Countable},
      ∃ T : {S : Set A // B ⊆ S ∧ #↥S < #A ∧ IsRetractAdmissible r S ∧ (S \ B).Countable},
        S.val ⊆ T.val ∧ ∃ F : Finset A, (F : Set A) ⊆ T.val ∧ Disjoint (F : Set A) S.val ∧
          ∀ z : S.val.domRestrict '' P,
            ∃ x ∈ P, ∃ y ∈ P, S.val.domRestrict x = z.val ∧ S.val.domRestrict y = z.val ∧
              ∃ a ∈ F, x a ≠ y a := by
    rintro ⟨S, hBS, hS_lt, hadmS, hSB_cnt⟩
    obtain ⟨F, hF_disj, hF_split⟩ :=
      exists_finite_fiber_split_over_admissible hP r hr hunc.le hcharP hS_lt hadmS
    obtain ⟨E, hE_cnt, hFE, hadmE⟩ :=
      exists_countable_isRetractAdmissible r F.finite_toSet.countable
    let T : Set A := S ∪ E
    have hBT : B ⊆ T := hBS.trans Set.subset_union_left
    have hT_lt : #↥T < #A := (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hunc.le hS_lt
        ((Cardinal.le_aleph0_iff_set_countable.mpr hE_cnt).trans_lt hunc))
    have hadmT : IsRetractAdmissible r T := isRetractAdmissible_union r hadmS hadmE
    have hTB_cnt : (T \ B).Countable := by
      have hsub : T \ B ⊆ (S \ B) ∪ E := fun a ⟨haT, haB⟩ ↦
        haT.elim (fun haS ↦ Or.inl ⟨haS, haB⟩) Or.inr
      exact (hSB_cnt.union hE_cnt).mono hsub
    exact ⟨⟨T, hBT, hT_lt, hadmT, hTB_cnt⟩, Set.subset_union_left, F,
      hFE.trans Set.subset_union_right, hF_disj, hF_split⟩
  choose next hsub_next F_next hF_sub hF_disj hF_split using hnext
  obtain ⟨E₀, hE₀_cnt, haE₀, hadmE₀⟩ :=
    exists_countable_isRetractAdmissible r (Set.countable_singleton a_pick)
  let B₀ : Set A := B ∪ E₀
  have hBB₀ : B ⊆ B₀ := Set.subset_union_left
  have hB₀_lt : #↥B₀ < #A := (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hunc.le hB_lt
      ((Cardinal.le_aleph0_iff_set_countable.mpr hE₀_cnt).trans_lt hunc))
  have hadmB₀ : IsRetractAdmissible r B₀ := isRetractAdmissible_union r hadmB hadmE₀
  have hB₀B_cnt : (B₀ \ B).Countable :=
    hE₀_cnt.mono fun _ ⟨ha, haB⟩ ↦ ha.resolve_left haB
  let seq : ℕ →
      {S : Set A // B ⊆ S ∧ #↥S < #A ∧ IsRetractAdmissible r S ∧ (S \ B).Countable} :=
    Nat.rec ⟨B₀, hBB₀, hB₀_lt, hadmB₀, hB₀B_cnt⟩ fun _ prev ↦ next prev
  have hseq_mono : Monotone fun n ↦ (seq n).val :=
    monotone_nat_of_le_succ fun n ↦ hsub_next (seq n)
  let C : Set A := ⋃ n : ℕ, (seq n).val
  have hBC : B ⊆ C := hBB₀.trans (Set.subset_iUnion (fun n ↦ (seq n).val) 0)
  have haC : a_pick ∈ C := Set.mem_iUnion.mpr ⟨0, Or.inr (haE₀ (Set.mem_singleton a_pick))⟩
  have hCB_eq : C \ B = ⋃ n : ℕ, (seq n).val \ B := Set.iUnion_sdiff B fun n ↦ (seq n).val
  have hCB_cnt : (C \ B).Countable := by
    rw [hCB_eq]
    exact Set.countable_iUnion fun n ↦ (seq n).property.2.2.2
  have hadmC : IsRetractAdmissible r C :=
    isRetractAdmissible_iUnion r fun n ↦ (seq n).property.2.2.1
  have hC_lt : #↥C < #A := by
    have hsub_C : C ⊆ B ∪ (C \ B) := fun a ha ↦ by
      by_cases haB : a ∈ B
      · exact Or.inl haB
      · exact Or.inr ⟨ha, haB⟩
    calc #↥C ≤ #(B ∪ (C \ B) : Set A) := Cardinal.mk_le_mk_of_subset hsub_C
      _ ≤ #↥B + #(C \ B : Set A) := Cardinal.mk_union_le _ _
      _ < #A := Cardinal.add_lt_of_lt hunc.le hB_lt
          ((Cardinal.le_aleph0_iff_set_countable.mpr hCB_cnt).trans_lt hunc)
  have hsplit_all (x : A → Bool) (hxP : x ∈ P) (I_fin : Finset ↥(C \ B)) :
      ∃ y ∈ P, B.domRestrict y = B.domRestrict x ∧
        (∀ d ∈ I_fin, y d.val = x d.val) ∧
        ∃ d : ↥(C \ B), y d.val ≠ x d.val := by
    have hfin_idx : ∀ d : ↥I_fin, ∃ n : ℕ, d.val.val ∈ (seq n).val := fun d ↦
      Set.mem_iUnion.mp d.val.property.1
    choose n_of hn_of using hfin_idx
    let N : ℕ := I_fin.attach.sup n_of
    have hI_in_N : ∀ d ∈ I_fin, d.val ∈ (seq N).val := by
      intro d hd
      exact hseq_mono (Finset.le_sup (f := n_of) (Finset.mem_attach I_fin ⟨d, hd⟩))
        (hn_of ⟨d, hd⟩)
    obtain ⟨x₁, hx₁P, y₁, hy₁P, hx₁_eq, hy₁_eq, a, haF, hxy_ne⟩ :=
      hF_split (seq N) ⟨(seq N).val.domRestrict x, ⟨x, hxP, rfl⟩⟩
    have ha_in_succ : a ∈ (seq (N + 1)).val := hF_sub (seq N) (Finset.mem_coe.mpr haF)
    have ha_not_N : a ∉ (seq N).val := Set.disjoint_left.mp (hF_disj (seq N)) haF
    have ha_CB : a ∈ C \ B :=
      ⟨Set.mem_iUnion.mpr ⟨N + 1, ha_in_succ⟩, fun haB ↦ ha_not_N ((seq N).property.1 haB)⟩
    by_cases hxa : x₁ a = x a
    · refine ⟨y₁, hy₁P, ?_, ?_, ⟨a, ha_CB⟩, ?_⟩
      · ext ⟨b, hb⟩
        exact congr_fun hy₁_eq ⟨b, (seq N).property.1 hb⟩
      · intro d hd
        exact congr_fun hy₁_eq ⟨d.val, hI_in_N d hd⟩
      · intro hya
        exact hxy_ne (hxa.trans hya.symm)
    · refine ⟨x₁, hx₁P, ?_, ?_, ⟨a, ha_CB⟩, hxa⟩
      · ext ⟨b, hb⟩
        exact congr_fun hx₁_eq ⟨b, (seq N).property.1 hb⟩
      · intro d hd
        exact congr_fun hx₁_eq ⟨d.val, hI_in_N d hd⟩
  have hCB_inf : (C \ B).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have _ : Fintype ↥(C \ B) := hfin.fintype
    obtain ⟨x₀, hx₀P⟩ : P.Nonempty := ⟨(r (fun _ ↦ false)).val, (r (fun _ ↦ false)).property⟩
    obtain ⟨y, _, _, hy_all, d, hne⟩ := hsplit_all x₀ hx₀P Finset.univ
    exact hne (hy_all d (Finset.mem_univ d))
  exact ⟨C, hBC, haC, hCB_cnt, hCB_inf, hC_lt, hadmC, hsplit_all⟩

/-- Successor-stage bundle trivialization for an $r$-admissible enlargement $B \subseteq C$ with
countably infinite difference $C \setminus B$ and non-isolated fibers. -/
theorem exists_succ_retract_homeomorph {A : Type u}
    {P : Set (A → Bool)} (hP : IsClosed P) (r : C(A → Bool, P))
    (hr : ∀ x : P, r x.val = x)
    {B C : Set A} (hBC : B ⊆ C)
    (hCB_cnt : (C \ B).Countable) (hCB_inf : (C \ B).Infinite)
    (hadmB : IsRetractAdmissible r B) (hadmC : IsRetractAdmissible r C)
    (hsplit : ∀ (x : A → Bool), x ∈ P → ∀ (I_fin : Finset ↥(C \ B)),
      ∃ y ∈ P, B.domRestrict y = B.domRestrict x ∧
        (∀ d ∈ I_fin, y d.val = x d.val) ∧
        ∃ d : ↥(C \ B), y d.val ≠ x d.val) :
    ∃ eC : (C.domRestrict '' P) ≃ₜ ((B.domRestrict '' P) × (↥(C \ B) → Bool)),
      ∀ w : C.domRestrict '' P,
        ((eC w).1 : ↥B → Bool) = Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC w.val := by
  classical
  have _ : Countable ↥(C \ B) := hCB_cnt.to_subtype
  have _ : Infinite ↥(C \ B) := hCB_inf.to_subtype
  obtain ⟨e_nat⟩ := nonempty_homeomorph_nat_bool_of_no_isolated (↥(C \ B) → Bool)
    not_isOpen_singleton_pi
  let Z := ↥(B.domRestrict '' P)
  have hPB_closed : IsClosed (B.domRestrict '' P) :=
    (hP.isCompact.image (Pi.continuous_domRestrict B)).isClosed
  have hPC_closed : IsClosed (C.domRestrict '' P) :=
    (hP.isCompact.image (Pi.continuous_domRestrict C)).isClosed
  have _ : CompactSpace Z := isCompact_iff_compactSpace.mp hPB_closed.isCompact
  have _ : CompactSpace ↥(C.domRestrict '' P) :=
    isCompact_iff_compactSpace.mp hPC_closed.isCompact
  let s := prodRestrictHomeomorph (fun _ : A ↦ Bool) hBC
  let K : Set (Z × (ℕ → Bool)) :=
    {q | s.symm (q.1.val, e_nat.symm q.2) ∈ C.domRestrict '' P}
  have hKc : IsClosed K := hPC_closed.preimage
    (s.symm.continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (e_nat.symm.continuous.comp continuous_snd)))
  let e_CK : (C.domRestrict '' P) ≃ₜ K :=
    { toFun := fun w ↦ ⟨(⟨(s w.val).1, by
          obtain ⟨x, hxP, hwx⟩ := w.property
          exact ⟨x, hxP, funext fun ⟨b, hb⟩ ↦ congr_fun hwx ⟨b, hBC hb⟩⟩⟩,
        e_nat (s w.val).2), by
          change s.symm ((s w.val).1, e_nat.symm (e_nat (s w.val).2)) ∈ C.domRestrict '' P
          rw [e_nat.symm_apply_apply, s.symm_apply_apply]
          exact w.property⟩
      invFun := fun q ↦ ⟨s.symm (q.val.1.val, e_nat.symm q.val.2), q.property⟩
      left_inv := fun w ↦ by
        apply Subtype.ext
        change s.symm ((s w.val).1, e_nat.symm (e_nat (s w.val).2)) = w.val
        rw [e_nat.symm_apply_apply, s.symm_apply_apply]
      right_inv := fun q ↦ by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Prod.fst (s.apply_symm_apply (q.val.1.val, e_nat.symm q.val.2))
        · have h2 := congrArg Prod.snd (s.apply_symm_apply (q.val.1.val, e_nat.symm q.val.2))
          change e_nat (s (s.symm (q.val.1.val, e_nat.symm q.val.2))).2 = q.val.2
          rw [h2, e_nat.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := (s.symm.continuous.comp
        (((continuous_subtypeVal.comp continuous_fst).comp continuous_subtypeVal).prodMk
          (e_nat.symm.continuous.comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk
        fun q ↦ q.property }
  let πCB : (C.domRestrict '' P) → Z := fun w ↦
    ⟨Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC w.val, by
      obtain ⟨x, hxP, hwx⟩ := w.property
      exact ⟨x, hxP, funext fun ⟨b, hb⟩ ↦ congr_fun hwx ⟨b, hBC hb⟩⟩⟩
  have hπCB_open : IsOpenMap πCB :=
    isOpenMap_restrict₂_of_isRetractAdmissible r hr hBC hadmB hadmC
  have hK_open : IsOpenMap (fun q : K ↦ q.val.1) := by
    have hcomp : (fun q : K ↦ q.val.1) = πCB ∘ e_CK.symm := funext fun q ↦
      Subtype.ext (congrArg Prod.fst (s.apply_symm_apply (q.val.1.val, e_nat.symm q.val.2))).symm
    rw [hcomp]
    exact hπCB_open.comp e_CK.symm.isOpenMap
  have hK_surj : ∀ z : Z, ∃ c : ℕ → Bool, (z, c) ∈ K := by
    intro z
    obtain ⟨x, hxP, hxz⟩ := z.property
    refine ⟨e_nat ((s (C.domRestrict x)).2), ?_⟩
    change s.symm (z.val, e_nat.symm (e_nat ((s (C.domRestrict x)).2))) ∈ C.domRestrict '' P
    rw [e_nat.symm_apply_apply]
    have hs1 : (s (C.domRestrict x)).1 = z.val := by
      ext ⟨b, hb⟩
      exact congr_fun hxz ⟨b, hb⟩
    rw [← hs1, s.symm_apply_apply]
    exact ⟨x, hxP, rfl⟩
  have hK_no_iso : ∀ z : Z, ∀ c : {c : ℕ → Bool // (z, c) ∈ K},
      ¬ IsOpen ({c} : Set {c : ℕ → Bool // (z, c) ∈ K}) := by
    intro z c hiso
    obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp hiso
    have hUe : IsOpen (e_nat ⁻¹' U) := hUo.preimage e_nat.continuous
    have hc_in_U : c.val ∈ U := by
      have hc_pre : c ∈ (Subtype.val ⁻¹' U) := by
        rw [hU_eq]
        exact Set.mem_singleton c
      exact hc_pre
    have hc_mem : e_nat.symm c.val ∈ e_nat ⁻¹' U := by
      change e_nat (e_nat.symm c.val) ∈ U
      rw [e_nat.apply_symm_apply]
      exact hc_in_U
    obtain ⟨I_fin, V_fin, hV_fin, hV_sub⟩ := exists_finset_open_pi_subset hUe hc_mem
    obtain ⟨x, hxP, hwx⟩ := c.property
    have hxz : B.domRestrict x = z.val := by
      have h1 : Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC (C.domRestrict x) =
          Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC (s.symm (z.val, e_nat.symm c.val)) :=
        congrArg (Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC) hwx
      have h2 := congrArg Prod.fst (s.apply_symm_apply (z.val, e_nat.symm c.val))
      exact h1.trans h2
    have hxc : ∀ d : ↥(C \ B), x d.val = e_nat.symm c.val d := by
      intro d
      have h1 : x d.val = s.symm (z.val, e_nat.symm c.val) ⟨d.val, d.property.1⟩ :=
        congr_fun hwx ⟨d.val, d.property.1⟩
      rw [h1]
      exact prodRestrictHomeomorph_symm_apply_notMem (fun _ : A ↦ Bool) hBC
        (z.val, e_nat.symm c.val) d.property.2
    obtain ⟨y, hyP, hyx_B, hyx_I, d₀, hyx_ne⟩ := hsplit x hxP I_fin
    let cy : ℕ → Bool := e_nat (fun d : ↥(C \ B) ↦ y d.val)
    have hcy_K : (z, cy) ∈ K := by
      change s.symm (z.val, e_nat.symm cy) ∈ C.domRestrict '' P
      rw [e_nat.symm_apply_apply]
      refine ⟨y, hyP, funext fun ⟨a, haC⟩ ↦ ?_⟩
      by_cases haB : a ∈ B
      · rw [prodRestrictHomeomorph_symm_apply_mem (fun _ : A ↦ Bool) hBC _ haB]
        exact (congr_fun hyx_B ⟨a, haB⟩).trans (congr_fun hxz ⟨a, haB⟩)
      · rw [prodRestrictHomeomorph_symm_apply_notMem (fun _ : A ↦ Bool) hBC _ haB]
        rfl
    have hcy_U : cy ∈ U := by
      have hmem_pre : (fun d : ↥(C \ B) ↦ y d.val) ∈ e_nat ⁻¹' U :=
        hV_sub fun d hd ↦ by
          rw [hyx_I d (Finset.mem_coe.mp hd), hxc d]
          exact (hV_fin d).2
      simpa [cy] using hmem_pre
    have hcy_pre : (⟨cy, hcy_K⟩ : {c : ℕ → Bool // (z, c) ∈ K}) ∈ Subtype.val ⁻¹' U := hcy_U
    rw [hU_eq] at hcy_pre
    have hcy_eq : (⟨cy, hcy_K⟩ : {c : ℕ → Bool // (z, c) ∈ K}) = c :=
      Set.mem_singleton_iff.mp hcy_pre
    have hfun_eq : (fun d : ↥(C \ B) ↦ y d.val) = e_nat.symm c.val := by
      apply e_nat.injective
      rw [e_nat.apply_symm_apply]
      exact congrArg Subtype.val hcy_eq
    exact hyx_ne ((congr_fun hfun_eq d₀).trans (hxc d₀).symm)
  obtain ⟨F_triv, hF_triv⟩ :=
    exists_fiberwise_cantorBundle_trivialization hKc hK_open hK_surj hK_no_iso
  let e_prod : (Z × (ℕ → Bool)) ≃ₜ (Z × (↥(C \ B) → Bool)) :=
    (Homeomorph.refl Z).prodCongr e_nat.symm
  refine ⟨(e_CK.trans F_triv).trans e_prod, fun w ↦ ?_⟩
  have h1 := hF_triv (e_CK w)
  change ((F_triv (e_CK w)).1 : ↥B → Bool) = Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC w.val
  rw [h1]
  rfl

/-- Non-degenerate witness for retract-admissible spectra: on the uncountable Cantor cube
$A \to \mathrm{Bool}$ indexed by $A = \mathbb{N} \oplus \omega_1$, the proper closed hyperplane
$P = \{x \mid x(a_0) = x(a_1)\}$ admits a continuous retraction $r$, the singleton $\{a_0\}$ is
not $r$-admissible whereas $B = \{a_0, a_1\}$ is $r$-admissible, and there exist a countable
$r$-admissible enlargement $C \supseteq B$ with $C \setminus B$ countably infinite and a
successor-stage bundle homeomorphism
$(C.\mathrm{domRestrict}''\,P) \simeqₜ (B.\mathrm{domRestrict}''\,P) \times
((C \setminus B) \to \mathrm{Bool})$. -/
theorem exists_nontrivial_retractSpectrum_witness :
    ∃ (A : Type) (P : Set (A → Bool)) (r : C(A → Bool, P)) (B C : Set A) (hBC : B ⊆ C),
      IsClosed P ∧ P.Nonempty ∧ P ≠ Set.univ ∧ (∀ x : P, r x.val = x) ∧
      (∃ a₀ ∈ B, ¬ IsRetractAdmissible r {a₀}) ∧
      IsRetractAdmissible r B ∧ (C \ B).Countable ∧ (C \ B).Infinite ∧
      IsRetractAdmissible r C ∧
      ∃ eC : (C.domRestrict '' P) ≃ₜ ((B.domRestrict '' P) × (↥(C \ B) → Bool)),
        ∀ w : C.domRestrict '' P,
          ((eC w).1 : ↥B → Bool) = Set.domRestrict₂ (π := fun _ : A ↦ Bool) hBC w.val := by
  classical
  let A := ℕ ⊕ (Order.succ Cardinal.aleph0.{0}).ord.ToType
  let a₀ : A := Sum.inl 0
  let a₁ : A := Sum.inl 1
  have ha₀₁ : a₀ ≠ a₁ := by simp only [a₀, a₁]; decide
  let P : Set (A → Bool) := {x : A → Bool | x a₀ = x a₁}
  have hP : IsClosed P := isClosed_eq (continuous_apply a₀) (continuous_apply a₁)
  have hP_ne : P.Nonempty := ⟨fun _ ↦ false, rfl⟩
  have hP_ne_univ : P ≠ Set.univ := by
    intro h
    have hmem : (fun a : A ↦ decide (a = a₀)) ∈ P := h ▸ Set.mem_univ _
    have h1 : decide (a₀ = a₀) = decide (a₁ = a₀) := hmem
    rw [decide_eq_true rfl] at h1
    exact ha₀₁ (of_decide_eq_true h1.symm).symm
  let rfun : (A → Bool) → P := fun x ↦
    ⟨Function.update x a₀ (x a₁), by simp [P, Function.update]⟩
  have hr_cont : Continuous rfun :=
    (continuous_pi fun a ↦ by
      by_cases ha : a = a₀
      · subst ha
        simpa [rfun] using continuous_apply a₁
      · simpa [rfun, ha] using continuous_apply a).subtype_mk _
  let r : C(A → Bool, P) := ⟨rfun, hr_cont⟩
  have hr : ∀ x : P, r x.val = x := fun ⟨x, hx⟩ ↦ by
    apply Subtype.ext
    ext a
    by_cases ha : a = a₀
    · subst ha
      simpa [r, rfun] using hx.symm
    · simp [r, rfun, ha]
  have hnot_adm : ¬ IsRetractAdmissible r {a₀} := by
    intro hadm
    rw [isRetractAdmissible_iff] at hadm
    let x : A → Bool := fun _ ↦ false
    let y : A → Bool := Function.update (fun _ ↦ false) a₁ true
    have hres : ({a₀} : Set A).domRestrict x = ({a₀} : Set A).domRestrict y := by
      ext ⟨a, ha⟩
      obtain rfl := Set.mem_singleton_iff.mp ha
      simp [x, y, ha₀₁]
    have hreq := congr_fun (hadm x y hres) ⟨a₀, Set.mem_singleton a₀⟩
    simp [r, rfun, x, y] at hreq
  let B : Set A := {a₀, a₁}
  have hBadm : IsRetractAdmissible r B := by
    rw [isRetractAdmissible_iff]
    intro x y hxy
    ext ⟨a, ha⟩
    have ha1 : x a₁ = y a₁ := congr_fun hxy ⟨a₁, Set.mem_insert_of_mem a₀ (Set.mem_singleton a₁)⟩
    have haa : x a = y a := congr_fun hxy ⟨a, ha⟩
    by_cases h0 : a = a₀
    · subst h0; simp [r, rfun, ha1]
    · simp [r, rfun, h0, haa]
  have hA_card : #A = Order.succ Cardinal.aleph0.{0} := by
    dsimp only [A]
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
      Cardinal.mk_ord_toType]
    exact Cardinal.add_eq_right (Order.lt_succ _).le (Order.lt_succ _).le
  have hA_unc : Cardinal.aleph0.{0} < #A := hA_card ▸ Order.lt_succ Cardinal.aleph0.{0}
  have hB_lt : #↥B < #A :=
    (Cardinal.le_aleph0_iff_set_countable.mpr (Set.toFinite B).countable).trans_lt hA_unc
  have hcharP : ∀ x : P, pointCharacter x = #A := by
    intro x
    have hle : pointCharacter x ≤ #A := by
      let ballFam : Finset A → Set ↥P := fun F ↦
        {y : ↥P | ∀ a ∈ F, y.val a = x.val a}
      have hsub : Set.range ballFam ⊆ openNhds x := by
        rintro _ ⟨F, rfl⟩
        have hopen : IsOpen (ballFam F) := by
          have heq : ballFam F =
              ⋂ a ∈ F, (fun y : ↥P ↦ y.val a) ⁻¹' ({x.val a} : Set Bool) := by
            ext y; simp [ballFam]
          rw [heq]
          exact isOpen_biInter_finset fun a _ ↦
            (isOpen_discrete _).preimage ((continuous_apply a).comp continuous_subtypeVal)
        exact ⟨hopen, fun _ _ ↦ rfl⟩
      have hbase : ∀ W ∈ openNhds x, ∃ U ∈ Set.range ballFam, U ⊆ W := by
        rintro W ⟨hWo, hxW⟩
        obtain ⟨V, hVo, hVW⟩ := isOpen_induced_iff.mp hWo
        have hxV : x.val ∈ V := by
          change x ∈ Subtype.val ⁻¹' V
          rwa [hVW]
        obtain ⟨I, u, hu, hIu⟩ := exists_finset_open_pi_subset hVo hxV
        refine ⟨ballFam I, ⟨I, rfl⟩, fun y hy ↦ ?_⟩
        rw [← hVW]
        exact hIu fun a ha ↦ (hy a (Finset.mem_coe.mp ha)).symm ▸ (hu a).2
      have hcard : #(Set.range ballFam) ≤ #A :=
        Cardinal.mk_range_le.trans ((mk_finset_le_max_aleph0 A).trans
          (max_le hA_unc.le le_rfl))
      exact (pointCharacter_le_of_isBase hsub hbase).trans hcard
    refine le_antisymm hle ?_
    obtain ⟨ℬ, ⟨hℬsub, hℬbase⟩, hℬcard⟩ := exists_eq_pointCharacter x
    have hfin : ∀ U : ↥ℬ, ∃ I : Finset A,
        ∀ (y : A → Bool) (hyP : y ∈ P), (∀ a ∈ I, y a = x.val a) → (⟨y, hyP⟩ : ↥P) ∈ U.val := by
      intro U
      obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp (hℬsub U.property).1
      have hxV : x.val ∈ V := hVU.symm.subset (hℬsub U.property).2
      obtain ⟨I, u, hu, hIu⟩ := exists_finset_open_pi_subset hVo hxV
      refine ⟨I, fun y hyP hy ↦ ?_⟩
      rw [← hVU]
      change y ∈ V
      exact hIu fun a ha ↦ (hy a (Finset.mem_coe.mp ha)).symm ▸ (hu a).2
    choose I hI using hfin
    let A_free : Set A := {a : A | a ≠ a₀ ∧ a ≠ a₁}
    have hfree_sub : A_free ⊆ ⋃ U : ↥ℬ, (I U : Set A) := by
      rintro a ⟨ha0, ha1⟩
      have hopen_a : IsOpen ({y : ↥P | y.val a = x.val a}) := by
        change IsOpen (((fun p : A → Bool ↦ p a) ∘ Subtype.val) ⁻¹' ({x.val a} : Set Bool))
        exact (isOpen_discrete ({x.val a} : Set Bool)).preimage
          ((continuous_apply a).comp continuous_subtypeVal)
      obtain ⟨U, hU, hUsub⟩ := hℬbase {y : ↥P | y.val a = x.val a} ⟨hopen_a, rfl⟩
      refine Set.mem_iUnion.mpr ⟨⟨U, hU⟩, ?_⟩
      by_contra haI
      let y : A → Bool := Function.update x.val a (!x.val a)
      have hyP : y ∈ P := by
        change Function.update x.val a (!x.val a) a₀ = Function.update x.val a (!x.val a) a₁
        rw [Function.update_of_ne ha0.symm, Function.update_of_ne ha1.symm]
        exact x.property
      have hyU : (⟨y, hyP⟩ : ↥P) ∈ U := hI ⟨U, hU⟩ y hyP fun b hb ↦ by
        have hba : b ≠ a := fun h ↦ haI (h ▸ hb)
        simp [y, hba]
      have hyeq : y a = x.val a := hUsub hyU
      simp [y] at hyeq
    have hA_free_card : #↥A_free = #A := by
      have hcov : (Set.univ : Set A) ⊆ A_free ∪ ({a₀, a₁} : Set A) := fun a _ ↦ by
        by_cases h0 : a = a₀
        · exact Or.inr (Or.inl h0)
        · by_cases h1 : a = a₁
          · exact Or.inr (Or.inr h1)
          · exact Or.inl ⟨h0, h1⟩
      refine le_antisymm (Cardinal.mk_set_le A_free) ?_
      by_contra! hlt
      have hfin2 : #({a₀, a₁} : Set A) < #A :=
        (Cardinal.le_aleph0_iff_set_countable.mpr (Set.toFinite _).countable).trans_lt hA_unc
      have hlt_univ : #(Set.univ : Set A) < #A :=
        (Cardinal.mk_le_mk_of_subset hcov).trans_lt
          ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hA_unc.le hlt hfin2))
      rw [Cardinal.mk_univ] at hlt_univ
      exact lt_irrefl #A hlt_univ
    by_cases hℬfin : #↥ℬ < Cardinal.aleph0
    · have : Finite ↥ℬ := mk_lt_aleph0_iff.mp hℬfin
      have hAfin : A_free.Finite :=
        (Set.finite_iUnion fun U : ↥ℬ ↦ (I U).finite_toSet).subset hfree_sub
      have hle_al : #↥A_free ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hAfin.countable
      rw [hA_free_card] at hle_al
      exact False.elim (not_lt_of_ge hle_al hA_unc)
    · have hℬinf : Cardinal.aleph0 ≤ #↥ℬ := le_of_not_gt hℬfin
      have hle_sum : #↥(⋃ U : ↥ℬ, (I U : Set A)) ≤ #↥ℬ := by
        calc #↥(⋃ U : ↥ℬ, (I U : Set A))
            ≤ Cardinal.sum fun U : ↥ℬ ↦ #(I U : Set A) := Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum fun _ : ↥ℬ ↦ Cardinal.aleph0 :=
              Cardinal.sum_le_sum _ _ fun U ↦
                Cardinal.le_aleph0_iff_set_countable.mpr (I U).finite_toSet.countable
          _ = #↥ℬ * Cardinal.aleph0 := Cardinal.sum_const' _ _
          _ = #↥ℬ := Cardinal.mul_eq_left hℬinf hℬinf Cardinal.aleph0_pos.ne'
      calc #A = #↥A_free := hA_free_card.symm
        _ ≤ #↥(⋃ U : ↥ℬ, (I U : Set A)) := Cardinal.mk_le_mk_of_subset hfree_sub
        _ ≤ #↥ℬ := hle_sum
        _ = pointCharacter x := hℬcard
  let a_pick : A := Sum.inl 2
  obtain ⟨C, hBC, -, hCB_cnt, hCB_inf, -, hCadm, hsplit⟩ :=
    exists_countable_no_isolated_retract_step hP r hr hA_unc hcharP a_pick hB_lt hBadm
  obtain ⟨eC, heC⟩ :=
    exists_succ_retract_homeomorph hP r hr hBC hCB_cnt hCB_inf hBadm hCadm hsplit
  exact ⟨A, P, r, B, C, hBC, hP, hP_ne, hP_ne_univ, hr, ⟨a₀, Set.mem_insert a₀ _, hnot_adm⟩,
    hBadm, hCB_cnt, hCB_inf, hCadm, eC, heC⟩

end RetractAdmissible

end TopologicalSpace
