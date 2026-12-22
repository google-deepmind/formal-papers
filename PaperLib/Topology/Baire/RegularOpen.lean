module

public import PaperLib.Topology.Baire.BanachCategory

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Complete Boolean Algebra of Regular Open Sets and Sikorski–Loomis Baire Isomorphism

Regularizing joins via $U \vee V = \mathrm{int}(\overline{U \cup V})$, complements via
$U^c = (\overline{U})^c = \mathrm{int}(X \setminus U)$, arbitrary joins via
$\bigvee \mathcal{S} = \mathrm{int}(\overline{\bigcup \mathcal{S}})$, and arbitrary meets via
$\bigwedge \mathcal{S} = \mathrm{int}(\bigcap \mathcal{S})$ equips `TopologicalSpace.RegularOpen X`
with a canonical `CompleteBooleanAlgebra` structure. Every open set $U \subseteq X$ satisfies
$U =_b \mathrm{int}(\overline{U})$ modulo meagre sets, so every `BaireMeasurableSet` admits a
regular-open representative, and the Boolean and countable lattice operations on
`TopologicalSpace.RegularOpen X` agree modulo meagre sets with the set-theoretic operations. Passing
to `TopologicalSpace.BaireMeasurableQuotient X` yields a surjective Boolean homomorphism
`TopologicalSpace.RegularOpen.toBaireMeasurableQuotient` preserving countable suprema and infima,
which upgrades on any `BaireSpace` to the Sikorski–Loomis order isomorphism
`TopologicalSpace.regularOpenOrderIsoBaireMeasurableQuotient` with explicit inverse
$[s] \mapsto \mathrm{int}(\mathrm{meagreSupport}(s))$, equipping
`TopologicalSpace.BaireMeasurableQuotient X` with a `CompleteBooleanAlgebra` structure.

## Main declarations

- `TopologicalSpace.isRegularOpen_interior_sInter`,
  `TopologicalSpace.isRegularOpen_interior_iInter`,
  `TopologicalSpace.RegularOpen`, `TopologicalSpace.RegularOpen.ofSet`,
  `TopologicalSpace.RegularOpen.instCompleteBooleanAlgebra`.
- `IsOpen.isNowhereDense_interior_closure_diff`, `IsOpen.residualEq_interior_closure`,
  `BaireMeasurableSet.exists_isRegularOpen_residualEq`,
  `BaireMeasurableSet.iff_residualEq_isRegularOpen`,
  `BaireMeasurableSet.iff_exists_regularOpen_residualEq`, `BaireMeasurableSet.regularOpenRep`.
- `TopologicalSpace.IsRegularOpen.residualEq_iff_eq`,
  `TopologicalSpace.RegularOpen.coe_residualEq_iff_eq`,
  `BaireMeasurableSet.existsUnique_regularOpen_residualEq`,
  `IsOpen.meagreSupport_eq_closure`,
  `BaireMeasurableSet.coe_regularOpenRep_eq_interior_meagreSupport`,
  `TopologicalSpace.baireSpace_iff_forall_regularOpen_residualEq_imp_eq`.
- `TopologicalSpace.BaireMeasurableSubtype`, `TopologicalSpace.BaireMeasurableQuotient`,
  `TopologicalSpace.BaireMeasurableQuotient.instBooleanAlgebra`,
  `TopologicalSpace.RegularOpen.toBaireMeasurableQuotient`,
  `TopologicalSpace.RegularOpen.toBaireMeasurableQuotient_iSup_eq_mk`,
  `TopologicalSpace.RegularOpen.toBaireMeasurableQuotient_iInf_eq_mk`,
  `TopologicalSpace.RegularOpen.isLUB_range_toBaireMeasurableQuotient`,
  `TopologicalSpace.RegularOpen.isGLB_range_toBaireMeasurableQuotient`,
  `TopologicalSpace.regularOpenOrderIsoBaireMeasurableQuotient`,
  `TopologicalSpace.coe_regularOpenOrderIsoBaireMeasurableQuotient_symm_mk`,
  `TopologicalSpace.BaireMeasurableQuotient.instCompleteBooleanAlgebra`.
- `TopologicalSpace.RegularOpen.Ioo`,
  `TopologicalSpace.RegularOpen.ssubset_coe_sup_Ioo_zero_one_two`,
  `TopologicalSpace.RegularOpen.union_Ioo_residualEq_Ioo_zero_two`,
  `TopologicalSpace.RegularOpen.bot_ne_top_rat`,
  `TopologicalSpace.RegularOpen.coe_bot_residualEq_coe_top_rat`,
  `TopologicalSpace.RegularOpen.not_injective_toBaireMeasurableQuotient_rat`.

## References

* Marek Balcerzak, Paolo Leonetti, *Linear relations modulo meager sets*, arXiv:2607.23113
  (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function Order Set Topology

namespace TopologicalSpace

section RegularOpenInter
variable {X : Type*} [TopologicalSpace X]

/-- For any family $\mathcal{S}$ of regular open subsets of $X$, the interior of
$\bigcap_{U \in \mathcal{S}} U$ is regular open. -/
theorem isRegularOpen_interior_sInter {S : Set (Set X)} (hS : ∀ U ∈ S, IsRegularOpen U) :
    IsRegularOpen (interior (⋂₀ S)) := by
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨isOpen_interior, interior_maximal (fun x hx U hU ↦ ?_) isOpen_interior⟩
  rw [← (hS U hU).interior_closure]
  exact interior_mono (closure_mono (interior_subset.trans (Set.sInter_subset_of_mem hU))) hx

/-- For any indexed family $(U_i)_i$ of regular open subsets of $X$, the interior of
$\bigcap_i U_i$ is regular open. -/
theorem isRegularOpen_interior_iInter {ι : Sort*} {U : ι → Set X}
    (hU : ∀ i, IsRegularOpen (U i)) : IsRegularOpen (interior (⋂ i, U i)) :=
  Set.sInter_range U ▸ isRegularOpen_interior_sInter (Set.forall_mem_range.mpr hU)

end RegularOpenInter

/-- Bundled regular open subsets of a topological space $X$ ($\mathrm{int}(\overline{U}) = U$). -/
structure RegularOpen (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of a bundled regular open set. -/
  carrier : Set X
  /-- Proof that the underlying subset is regular open. -/
  isRegularOpen' : IsRegularOpen carrier

namespace RegularOpen

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- Coercion from `RegularOpen X` to `Set X`. -/
instance instSetLike : SetLike (RegularOpen X) X where
  coe := RegularOpen.carrier
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ _ ↦ by congr

/-- Subset inclusion partial order on bundled regular open sets. -/
instance instPartialOrder : PartialOrder (RegularOpen X) := PartialOrder.ofSetLike (RegularOpen X)

/-- Extensionality for bundled regular open sets via equality of underlying sets. -/
@[ext] theorem ext {U V : RegularOpen X} (h : (U : Set X) = V) : U = V := SetLike.coe_injective h

/-- Two bundled regular open sets have equal underlying sets if and only if they are equal. -/
theorem coe_inj {U V : RegularOpen X} : (U : Set X) = V ↔ U = V := SetLike.ext'_iff.symm

@[simp, grind =]
lemma coe_mk (s : Set X) (hs : IsRegularOpen s) : ((⟨s, hs⟩ : RegularOpen X) : Set X) = s := rfl

@[simp, grind =]
lemma mem_mk {s : Set X} {hs : IsRegularOpen s} {x : X} :
    x ∈ (⟨s, hs⟩ : RegularOpen X) ↔ x ∈ s := Iff.rfl

/-- The underlying subset of any `U : RegularOpen X` is regular open. -/
theorem isRegularOpen (U : RegularOpen X) : IsRegularOpen (U : Set X) := U.isRegularOpen'

/-- The underlying subset of any `U : RegularOpen X` is open. -/
theorem isOpen (U : RegularOpen X) : IsOpen (U : Set X) := U.isRegularOpen.isOpen

@[simp, grind =]
theorem interior_closure_coe (U : RegularOpen X) :
    interior (closure (U : Set X)) = (U : Set X) := U.isRegularOpen.interior_closure

/-- Regularization operator $\mathrm{ro}(s) = \mathrm{int}(\overline{s})$ into `RegularOpen X`. -/
def ofSet (s : Set X) : RegularOpen X := ⟨interior (closure s), isRegularOpen_interior_closure s⟩

/-- Explicit equational unfolding of `RegularOpen.ofSet`. -/
lemma ofSet_def (s : Set X) :
    ofSet s = ⟨interior (closure s), isRegularOpen_interior_closure s⟩ := rfl

@[simp, norm_cast, grind =]
lemma coe_ofSet (s : Set X) : ((ofSet s : RegularOpen X) : Set X) = interior (closure s) := rfl

@[simp, grind =]
lemma ofSet_coe (U : RegularOpen X) : ofSet (U : Set X) = U := ext U.interior_closure_coe

/-- Complete Boolean algebra structure on `RegularOpen X` under subset inclusion, with
$U \sqcap V = U \cap V$, $U \sqcup V = \mathrm{int}(\overline{U \cup V})$,
$U^c = (\overline{U})^c$, $U \setminus V = U \setminus \overline{V}$,
$\bigsqcup \mathcal{S} = \mathrm{int}(\overline{\bigcup_{U \in \mathcal{S}} U})$, and
$\bigsqcap \mathcal{S} = \mathrm{int}(\bigcap_{U \in \mathcal{S}} U)$. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (RegularOpen X) where
  __ := instPartialOrder
  bot := ⟨∅, isRegularOpen_empty⟩
  bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, isRegularOpen_univ⟩
  le_top _ := Set.subset_univ _
  inf U V := ⟨(U : Set X) ∩ V, U.isRegularOpen.inter V.isRegularOpen⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sup U V := ofSet ((U : Set X) ∪ V)
  le_sup_left U _ := interior_maximal (Set.subset_union_left.trans subset_closure) U.isOpen
  le_sup_right _ V := interior_maximal (Set.subset_union_right.trans subset_closure) V.isOpen
  sup_le _ _ W hUW hVW :=
    (interior_mono (closure_mono (Set.union_subset hUW hVW))).trans W.interior_closure_coe.subset
  sSup S := ofSet (⋃ U ∈ S, (U : Set X))
  isLUB_sSup S :=
    ⟨fun U hU ↦ interior_maximal ((Set.subset_biUnion_of_mem hU).trans subset_closure) U.isOpen,
      fun W hW ↦ (interior_mono (closure_mono (Set.iUnion₂_subset hW))).trans
        W.interior_closure_coe.subset⟩
  sInf S := ⟨interior (⋂ U ∈ S, (U : Set X)), by
    rw [Set.biInter_eq_iInter]
    exact isRegularOpen_interior_iInter fun U ↦ U.val.isRegularOpen⟩
  isGLB_sInf S :=
    ⟨fun _ hU ↦ interior_subset.trans (Set.biInter_subset_of_mem hU),
      fun W hW ↦ interior_maximal (Set.subset_iInter₂ hW) W.isOpen⟩
  compl U := ⟨(closure (U : Set X))ᶜ, isRegularOpen_compl_closure_of_isOpen U.isOpen⟩
  sdiff U V := ⟨(U : Set X) \ closure (V : Set X), by
    rw [Set.sdiff_eq]
    exact U.isRegularOpen.inter (isRegularOpen_compl_closure_of_isOpen V.isOpen)⟩
  himp U V := ofSet ((V : Set X) ∪ (closure (U : Set X))ᶜ)
  sdiff_eq U V := ext (Set.sdiff_eq (s := (U : Set X)) (t := closure (V : Set X)))
  himp_eq _ _ := rfl
  inf_compl_le_bot U _ hx := hx.2 (subset_closure hx.1)
  top_le_sup_compl U := by
    change Set.univ ⊆ interior (closure ((U : Set X) ∪ (closure (U : Set X))ᶜ))
    have hcl : closure ((U : Set X) ∪ (closure (U : Set X))ᶜ) = Set.univ :=
      Set.eq_univ_of_univ_subset <| by
        rw [closure_union, ← Set.union_compl_self (closure (U : Set X))]
        exact Set.union_subset_union_right _ subset_closure
    rw [hcl, interior_univ]
  le_sup_inf x y z := by
    have hd : ∀ U V : RegularOpen X,
        Disjoint (U : Set X) V ↔ (U : Set X) ⊆ (closure (V : Set X))ᶜ :=
      fun U V ↦ ⟨fun h ↦ (h.closure_right U.isOpen).subset_compl_right,
        fun h ↦ Set.disjoint_left.mpr fun _ hxU hxV ↦ h hxU (subset_closure hxV)⟩
    have hcc : ∀ U : RegularOpen X, (closure ((closure (U : Set X))ᶜ))ᶜ = (U : Set X) := fun U ↦ by
      rw [closure_compl, compl_compl, U.interior_closure_coe]
    have hdu : ∀ A B C : RegularOpen X,
        Disjoint ((ofSet ((A : Set X) ∪ B) : RegularOpen X) : Set X) C ↔
          Disjoint (A : Set X) C ∧ Disjoint (B : Set X) C := fun A B C ↦ by
      rw [hd (ofSet ((A : Set X) ∪ B)) C, hd A C, hd B C, coe_ofSet]
      let Cc : RegularOpen X :=
        ⟨(closure (C : Set X))ᶜ, isRegularOpen_compl_closure_of_isOpen C.isOpen⟩
      exact ⟨fun h ↦
          ⟨(interior_maximal (Set.subset_union_left.trans subset_closure) A.isOpen).trans h,
            (interior_maximal (Set.subset_union_right.trans subset_closure) B.isOpen).trans h⟩,
        fun ⟨hA, hB⟩ ↦ (interior_mono (closure_mono (Set.union_subset hA hB))).trans
          Cc.interior_closure_coe.subset⟩
    let rhs : RegularOpen X := ofSet ((x : Set X) ∪ ((y : Set X) ∩ z))
    let w : RegularOpen X := ⟨(closure (rhs : Set X))ᶜ,
      isRegularOpen_compl_closure_of_isOpen rhs.isOpen⟩
    let lhs : RegularOpen X :=
      ⟨((ofSet ((x : Set X) ∪ y) : RegularOpen X) : Set X) ∩ (ofSet ((x : Set X) ∪ z) : Set X),
        (ofSet ((x : Set X) ∪ y)).isRegularOpen.inter (ofSet ((x : Set X) ∪ z)).isRegularOpen⟩
    change (lhs : Set X) ⊆ (rhs : Set X)
    rw [← hcc rhs]
    change (lhs : Set X) ⊆ (closure (w : Set X))ᶜ
    rw [← hd lhs w]
    have hxw : Disjoint (x : Set X) w := (hd x w).mpr <| by
      change (x : Set X) ⊆ (closure ((closure (rhs : Set X))ᶜ))ᶜ
      rw [hcc]
      exact interior_maximal (Set.subset_union_left.trans subset_closure) x.isOpen
    have hyzw : Disjoint ((y : Set X) ∩ z) w := by
      let yz : RegularOpen X := ⟨(y : Set X) ∩ z, y.isRegularOpen.inter z.isRegularOpen⟩
      refine (hd yz w).mpr ?_
      change (yz : Set X) ⊆ (closure ((closure (rhs : Set X))ᶜ))ᶜ
      rw [hcc]
      exact interior_maximal (Set.subset_union_right.trans subset_closure) yz.isOpen
    let xzw : RegularOpen X := ⟨((ofSet ((x : Set X) ∪ z) : RegularOpen X) : Set X) ∩ w,
      (ofSet ((x : Set X) ∪ z)).isRegularOpen.inter w.isRegularOpen⟩
    let yw : RegularOpen X := ⟨(y : Set X) ∩ w, y.isRegularOpen.inter w.isRegularOpen⟩
    have hdz : Disjoint ((ofSet ((x : Set X) ∪ z) : RegularOpen X) : Set X) yw :=
      (hdu x z yw).mpr ⟨hxw.mono_right Set.inter_subset_right,
        Set.disjoint_left.mpr fun _ haz ⟨hay, haw⟩ ↦ Set.disjoint_left.mp hyzw ⟨hay, haz⟩ haw⟩
    have hxy : Disjoint ((ofSet ((x : Set X) ∪ y) : RegularOpen X) : Set X) xzw :=
      (hdu x y xzw).mpr ⟨hxw.mono_right Set.inter_subset_right,
        Set.disjoint_left.mpr fun _ hay ⟨haz, haw⟩ ↦ Set.disjoint_left.mp hdz haz ⟨hay, haw⟩⟩
    exact Set.disjoint_left.mpr fun _ ⟨hxy1, hxz1⟩ hw1 ↦ Set.disjoint_left.mp hxy hxy1 ⟨hxz1, hw1⟩

/-- Inhabited instance on `RegularOpen X` witnessed by `⊥ = ∅`. -/
instance instInhabited : Inhabited (RegularOpen X) := ⟨⊥⟩

/-- On a nonempty space, `RegularOpen X` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty X] : Nontrivial (RegularOpen X) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ Set.empty_ne_univ (congrArg SetLike.coe h)⟩

@[simp, norm_cast, grind =] theorem coe_bot : ((⊥ : RegularOpen X) : Set X) = ∅ := rfl

@[simp, norm_cast, grind =] theorem coe_top : ((⊤ : RegularOpen X) : Set X) = Set.univ := rfl

@[simp, norm_cast, grind =]
theorem coe_inf (U V : RegularOpen X) : ((U ⊓ V : RegularOpen X) : Set X) = (U : Set X) ∩ V := rfl

@[simp, norm_cast, grind =]
theorem coe_sup (U V : RegularOpen X) :
    ((U ⊔ V : RegularOpen X) : Set X) = interior (closure ((U : Set X) ∪ V)) := rfl

@[simp, norm_cast, grind =]
theorem coe_compl (U : RegularOpen X) :
    ((Uᶜ : RegularOpen X) : Set X) = (closure (U : Set X))ᶜ := rfl

/-- Characterization of the Boolean complement in `RegularOpen X` as $\mathrm{int}(U^c)$. -/
theorem coe_compl_eq_interior_compl (U : RegularOpen X) :
    ((Uᶜ : RegularOpen X) : Set X) = interior (U : Set X)ᶜ := by rw [coe_compl, interior_compl]

@[simp, norm_cast, grind =]
theorem coe_sdiff (U V : RegularOpen X) :
    ((U \ V : RegularOpen X) : Set X) = (U : Set X) \ closure (V : Set X) := rfl

@[simp, norm_cast, grind =]
theorem coe_sSup (S : Set (RegularOpen X)) :
    ((sSup S : RegularOpen X) : Set X) = interior (closure (⋃ U ∈ S, (U : Set X))) := rfl

@[simp, norm_cast, grind =]
theorem coe_sInf (S : Set (RegularOpen X)) :
    ((sInf S : RegularOpen X) : Set X) = interior (⋂ U ∈ S, (U : Set X)) := rfl

@[simp, norm_cast, grind =]
theorem coe_iSup {ι : Sort*} (U : ι → RegularOpen X) :
    ((⨆ i, U i : RegularOpen X) : Set X) = interior (closure (⋃ i, (U i : Set X))) := by
  change ((sSup (Set.range U) : RegularOpen X) : Set X) = _
  rw [coe_sSup, Set.biUnion_range]

@[simp, norm_cast, grind =]
theorem coe_iInf {ι : Sort*} (U : ι → RegularOpen X) :
    ((⨅ i, U i : RegularOpen X) : Set X) = interior (⋂ i, (U i : Set X)) := by
  change ((sInf (Set.range U) : RegularOpen X) : Set X) = _
  rw [coe_sInf, Set.biInter_range]

end Basic
end RegularOpen
end TopologicalSpace

section BaireRepresentatives
variable {X : Type*} [TopologicalSpace X]

/-- For every open subset $U \subseteq X$, the difference $\mathrm{int}(\overline{U}) \setminus U$
between its regular-open regularization and $U$ is nowhere dense in $X$. -/
theorem IsOpen.isNowhereDense_interior_closure_diff {U : Set X} (hU : IsOpen U) :
    IsNowhereDense (interior (closure U) \ U) := by
  have hnd : IsNowhereDense (frontier U) := by
    rw [isClosed_frontier.isNowhereDense_iff, ← frontier_compl]
    exact interior_frontier hU.isClosed_compl
  refine hnd.mono ?_
  rw [hU.frontier_eq]
  exact sdiff_subset_sdiff_left interior_subset

/-- Every open subset $U \subseteq X$ differs from its regular-open regularization
$\mathrm{int}(\overline{U})$ by a meagre set (`U =ᵇ interior (closure U)`). -/
theorem IsOpen.residualEq_interior_closure {U : Set X} (hU : IsOpen U) :
    U =ᵇ interior (closure U) := by
  have hcl : closure (interior (closure U)) = closure U :=
    Subset.antisymm isClosed_closure.closure_interior_subset
      (closure_mono hU.subset_interior_closure)
  calc U
      =ᵇ closure U := (closure_residualEq hU.isLocallyClosed).symm
    _ = closure (interior (closure U)) := hcl.symm
    _ =ᵇ interior (closure U) := closure_residualEq isOpen_interior.isLocallyClosed

/-- Every bundled regular open subset of $X$ has the property of Baire. -/
theorem TopologicalSpace.RegularOpen.baireMeasurableSet (U : TopologicalSpace.RegularOpen X) :
    BaireMeasurableSet (U : Set X) := U.isOpen.baireMeasurableSet

namespace BaireMeasurableSet

@[simp] theorem empty : BaireMeasurableSet (∅ : Set X) := isOpen_empty.baireMeasurableSet

@[simp] theorem univ : BaireMeasurableSet (Set.univ : Set X) := isOpen_univ.baireMeasurableSet

/-- Every set $s \subseteq X$ with the property of Baire differs from some regular open set
$U \subseteq X$ by a meagre set. -/
theorem exists_isRegularOpen_residualEq {s : Set X} (hs : BaireMeasurableSet s) :
    ∃ U : Set X, TopologicalSpace.IsRegularOpen U ∧ s =ᵇ U := by
  rcases hs.residualEq_isOpen with ⟨V, hVo, hsV⟩
  exact ⟨interior (closure V), TopologicalSpace.isRegularOpen_interior_closure V,
    hsV.trans hVo.residualEq_interior_closure⟩

/-- A subset $s \subseteq X$ has the property of Baire if and only if $s$ differs from some
regular open subset $U \subseteq X$ by a meagre set. -/
theorem iff_residualEq_isRegularOpen {s : Set X} :
    BaireMeasurableSet s ↔ ∃ U : Set X, TopologicalSpace.IsRegularOpen U ∧ s =ᵇ U :=
  ⟨fun hs ↦ hs.exists_isRegularOpen_residualEq,
    fun ⟨_, hU, hsU⟩ ↦ hU.isOpen.baireMeasurableSet.congr hsU.symm⟩

/-- A subset $s \subseteq X$ has the property of Baire if and only if $s$ is residually equal to
some bundled regular open set `U : RegularOpen X`. -/
theorem iff_exists_regularOpen_residualEq {s : Set X} :
    BaireMeasurableSet s ↔ ∃ U : TopologicalSpace.RegularOpen X, s =ᵇ (U : Set X) :=
  iff_residualEq_isRegularOpen.trans
    ⟨fun ⟨U, hU, hsU⟩ ↦ ⟨⟨U, hU⟩, hsU⟩, fun ⟨U, hsU⟩ ↦ ⟨U, U.isRegularOpen, hsU⟩⟩

/-- Chosen bundled regular-open representative of a Baire-measurable set `s`. -/
noncomputable def regularOpenRep {s : Set X} (hs : BaireMeasurableSet s) :
    TopologicalSpace.RegularOpen X := (iff_exists_regularOpen_residualEq.mp hs).choose

/-- Explicit equational unfolding of `BaireMeasurableSet.regularOpenRep`. -/
lemma regularOpenRep_def {s : Set X} (hs : BaireMeasurableSet s) :
    hs.regularOpenRep = (iff_exists_regularOpen_residualEq.mp hs).choose := rfl

/-- Every Baire-measurable set `s` is residually equal (`=ᵇ`) to `hs.regularOpenRep`. -/
theorem residualEq_regularOpenRep {s : Set X} (hs : BaireMeasurableSet s) :
    s =ᵇ (hs.regularOpenRep : Set X) := (iff_exists_regularOpen_residualEq.mp hs).choose_spec

end BaireMeasurableSet

namespace TopologicalSpace.RegularOpen

/-- The Boolean complement `(Uᶜ : RegularOpen X)` agrees modulo meagre sets with `(U : Set X)ᶜ`. -/
theorem coe_compl_residualEq (U : RegularOpen X) :
    ((Uᶜ : RegularOpen X) : Set X) =ᵇ (U : Set X)ᶜ :=
  coe_compl U ▸ (closure_residualEq U.isOpen.isLocallyClosed).compl

/-- The Boolean join `(U ⊔ V : RegularOpen X)` agrees modulo meagre sets with `(U : Set X) ∪ V`. -/
theorem coe_sup_residualEq (U V : RegularOpen X) :
    ((U ⊔ V : RegularOpen X) : Set X) =ᵇ (U : Set X) ∪ V :=
  coe_sup U V ▸ (U.isOpen.union V.isOpen).residualEq_interior_closure.symm

/-- The Boolean relative difference `(U \ V : RegularOpen X)` agrees modulo meagre sets with
`(U : Set X) \ V`. -/
theorem coe_sdiff_residualEq (U V : RegularOpen X) :
    ((U \ V : RegularOpen X) : Set X) =ᵇ (U : Set X) \ V := by
  rw [coe_sdiff, Set.sdiff_eq, Set.sdiff_eq, ← coe_compl]
  exact EventuallyEqSet.rfl.inter (coe_compl_residualEq V)

/-- For any indexed family `U : ι → RegularOpen X`, `⨆ i, U i` agrees modulo meagre sets with
`⋃ i, (U i : Set X)`. -/
theorem coe_iSup_residualEq {ι : Sort*} (U : ι → RegularOpen X) :
    ((⨆ i, U i : RegularOpen X) : Set X) =ᵇ ⋃ i, (U i : Set X) :=
  coe_iSup U ▸ (isOpen_iUnion fun i ↦ (U i).isOpen).residualEq_interior_closure.symm

/-- For any countable family `U : ι → RegularOpen X`, `⨅ i, U i` agrees modulo meagre sets with
`⋂ i, (U i : Set X)`. -/
theorem coe_iInf_residualEq {ι : Sort*} [Countable ι] (U : ι → RegularOpen X) :
    ((⨅ i, U i : RegularOpen X) : Set X) =ᵇ ⋂ i, (U i : Set X) := by
  have hc : ((⨅ i, U i : RegularOpen X) : Set X)ᶜ =ᵇ (⋂ i, (U i : Set X))ᶜ := calc
    ((⨅ i, U i : RegularOpen X) : Set X)ᶜ
      =ᵇ (((⨅ i, U i : RegularOpen X)ᶜ : RegularOpen X) : Set X) := (coe_compl_residualEq _).symm
    _ = ((⨆ i, (U i)ᶜ : RegularOpen X) : Set X) := by rw [compl_iInf]
    _ =ᵇ ⋃ i, (((U i)ᶜ : RegularOpen X) : Set X) := coe_iSup_residualEq _
    _ =ᵇ ⋃ i, (U i : Set X)ᶜ := EventuallyEqSet.countable_iUnion fun i ↦ coe_compl_residualEq (U i)
    _ = (⋂ i, (U i : Set X))ᶜ := by ext x; simp
  simpa only [compl_compl] using hc.compl

end TopologicalSpace.RegularOpen
end BaireRepresentatives

section BaireSpaceUniqueness
variable {X : Type*} [TopologicalSpace X] [BaireSpace X]

private lemma subset_closure_of_isOpen_of_eventuallySubset {U V : Set X} (hU : IsOpen U)
    (h : U ≤ᶠ[residual X] V) : U ⊆ closure V := fun x hxU ↦ by
  by_contra hxcl
  exact not_isMeagre_of_isOpen (hU.sdiff isClosed_closure) ⟨x, hxU, hxcl⟩
    (Filter.mem_of_superset h fun _ hy ⟨hyU, hycl⟩ ↦ hycl (subset_closure (hy hyU)))

/-- On a `BaireSpace`, two regular open subsets are residually equal (`=ᵇ`) if and only if they
are equal. -/
theorem TopologicalSpace.IsRegularOpen.residualEq_iff_eq {U V : Set X}
    (hU : TopologicalSpace.IsRegularOpen U) (hV : TopologicalSpace.IsRegularOpen V) :
    (U =ᵇ V) ↔ U = V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ EventuallyEqSet.rfl⟩
  have hcl : closure U = closure V := Subset.antisymm
    (closure_minimal (subset_closure_of_isOpen_of_eventuallySubset hU.isOpen h.subset)
      isClosed_closure)
    (closure_minimal (subset_closure_of_isOpen_of_eventuallySubset hV.isOpen h.symm.subset)
      isClosed_closure)
  rw [← hU.interior_closure, ← hV.interior_closure, hcl]

/-- On a `BaireSpace`, two bundled regular open sets have residually equal underlying sets if and
only if they are equal. -/
@[simp, grind =]
theorem TopologicalSpace.RegularOpen.coe_residualEq_iff_eq
    {U V : TopologicalSpace.RegularOpen X} : ((U : Set X) =ᵇ (V : Set X)) ↔ U = V :=
  (U.isRegularOpen.residualEq_iff_eq V.isRegularOpen).trans TopologicalSpace.RegularOpen.coe_inj

/-- On a `BaireSpace`, bundled regular-open inclusion is equivalent to eventual inclusion modulo
meagre sets (`≤ᶠ[residual X]`). -/
@[simp, grind =]
theorem TopologicalSpace.RegularOpen.coe_eventuallySubset_iff_le
    {U V : TopologicalSpace.RegularOpen X} :
    ((U : Set X) ≤ᶠ[residual X] (V : Set X)) ↔ U ≤ V := by
  refine ⟨fun h ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  rw [← SetLike.coe_subset_coe, ← U.interior_closure_coe, ← V.interior_closure_coe]
  exact interior_mono
    (closure_minimal (subset_closure_of_isOpen_of_eventuallySubset U.isOpen h) isClosed_closure)

namespace BaireMeasurableSet

/-- On a `BaireSpace`, every Baire-measurable set `s` admits a unique bundled regular-open
representative `U : RegularOpen X` satisfying `s =ᵇ (U : Set X)`. -/
theorem existsUnique_regularOpen_residualEq {s : Set X} (hs : BaireMeasurableSet s) :
    ∃! U : TopologicalSpace.RegularOpen X, s =ᵇ (U : Set X) := by
  rcases iff_exists_regularOpen_residualEq.mp hs with ⟨U, hsU⟩
  exact ⟨U, hsU, fun _ hsV ↦
    TopologicalSpace.RegularOpen.coe_residualEq_iff_eq.mp (hsV.symm.trans hsU)⟩

/-- Uniqueness characterization of `BaireMeasurableSet.regularOpenRep` on a `BaireSpace`. -/
theorem regularOpenRep_eq_iff {s : Set X} (hs : BaireMeasurableSet s)
    {U : TopologicalSpace.RegularOpen X} : hs.regularOpenRep = U ↔ s =ᵇ (U : Set X) :=
  ⟨fun h ↦ h ▸ hs.residualEq_regularOpenRep, fun h ↦
    TopologicalSpace.RegularOpen.coe_residualEq_iff_eq.mp
      (hs.residualEq_regularOpenRep.symm.trans h)⟩

/-- On a `BaireSpace`, residually equal Baire-measurable sets have the same regular-open
representative. -/
theorem regularOpenRep_congr {s t : Set X} (hs : BaireMeasurableSet s)
    (ht : BaireMeasurableSet t) (h : s =ᵇ t) : hs.regularOpenRep = ht.regularOpenRep :=
  (hs.regularOpenRep_eq_iff).mpr (h.trans ht.residualEq_regularOpenRep)

@[simp, grind =]
theorem regularOpenRep_coe (U : TopologicalSpace.RegularOpen X) :
    U.baireMeasurableSet.regularOpenRep = U :=
  (U.baireMeasurableSet.regularOpenRep_eq_iff).mpr EventuallyEqSet.rfl

end BaireMeasurableSet

/-- On a `BaireSpace`, the Scheeffer–Kuratowski category support of any open set $U \subseteq X$
equals its topological closure `closure U`. -/
theorem IsOpen.meagreSupport_eq_closure {U : Set X} (hU : IsOpen U) :
    meagreSupport U = closure U := by
  refine Subset.antisymm (meagreSupport_subset_closure U) fun x hxcl ↦ ?_
  rw [mem_meagreSupport_iff]
  intro V hV hm
  rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWo, hxW⟩
  exact not_isMeagre_of_isOpen (hWo.inter hU) ((mem_closure_iff.mp hxcl) W hWo hxW)
    (hm.mono (Set.inter_subset_inter_left U hWV))

/-- On a `BaireSpace`, the unique regular-open representative of a Baire-measurable subset
$s \subseteq X$ has underlying set $\mathrm{int}(\mathrm{meagreSupport}(s))$. -/
theorem BaireMeasurableSet.coe_regularOpenRep_eq_interior_meagreSupport {s : Set X}
    (hs : BaireMeasurableSet s) :
    (hs.regularOpenRep : Set X) = interior (meagreSupport s) := by
  rw [meagreSupport_congr hs.residualEq_regularOpenRep,
    hs.regularOpenRep.isOpen.meagreSupport_eq_closure, hs.regularOpenRep.interior_closure_coe]

end BaireSpaceUniqueness

/-- A topological space $X$ is a Baire space if and only if regular open subsets of $X$ with
residually equal underlying sets are equal. -/
theorem TopologicalSpace.baireSpace_iff_forall_regularOpen_residualEq_imp_eq
    {X : Type*} [TopologicalSpace X] :
    BaireSpace X ↔
      ∀ U V : TopologicalSpace.RegularOpen X, ((U : Set X) =ᵇ (V : Set X)) → U = V := by
  refine ⟨fun hB U V hUV ↦ @TopologicalSpace.RegularOpen.coe_residualEq_iff_eq X _ hB U V |>.mp hUV,
    fun h ↦ baireSpace_iff_meagreInterior_univ.mpr ?_⟩
  let W : TopologicalSpace.RegularOpen X :=
    ⟨meagreInterior (Set.univ : Set X), isRegularOpen_meagreInterior Set.univ⟩
  have hW_meagre : IsMeagre (W : Set X) := by
    simpa [W] using isMeagre_meagreInterior_inter (Set.univ : Set X)
  have hW_res : (W : Set X) =ᵇ ((⊥ : TopologicalSpace.RegularOpen X) : Set X) := by
    rw [TopologicalSpace.RegularOpen.coe_bot, Filter.eventuallyEqSet_iff]
    filter_upwards [hW_meagre] with x hx
    simpa using hx
  exact congrArg SetLike.coe (h W ⊥ hW_res)

namespace TopologicalSpace

/-- The subtype of subsets of $X$ having the property of Baire (`BaireMeasurableSet`). -/
def BaireMeasurableSubtype (X : Type*) [TopologicalSpace X] : Type _ :=
  {s : Set X // BaireMeasurableSet s}

namespace BaireMeasurableSubtype
variable {X : Type*} [TopologicalSpace X]

/-- Coercion from `BaireMeasurableSubtype X` to `Set X`. -/
instance instSetLike : SetLike (BaireMeasurableSubtype X) X where
  coe s := s.val
  coe_injective := Subtype.coe_injective

/-- Extensionality for `BaireMeasurableSubtype X` via equality of underlying sets. -/
@[ext] theorem ext {s t : BaireMeasurableSubtype X} (h : (s : Set X) = t) : s = t :=
  SetLike.coe_injective h

@[simp] lemma coe_mk (s : Set X) (hs : BaireMeasurableSet s) :
    ((⟨s, hs⟩ : BaireMeasurableSubtype X) : Set X) = s := rfl

/-- Equivalence relation on `BaireMeasurableSubtype X` identifying residually equal sets (`=ᵇ`). -/
instance instSetoid : Setoid (BaireMeasurableSubtype X) where
  r s t := (s : Set X) =ᵇ (t : Set X)
  iseqv := ⟨fun _ ↦ EventuallyEqSet.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp, grind =]
lemma equiv_iff {s t : BaireMeasurableSubtype X} : s ≈ t ↔ (s : Set X) =ᵇ (t : Set X) := Iff.rfl

end BaireMeasurableSubtype

/-- The quotient Boolean algebra $\mathcal{B}\mathrm{aire}(X) / \mathcal{M}(X)$ of subsets of $X$
with the Baire property modulo meagre symmetric difference (`=ᵇ`). -/
def BaireMeasurableQuotient (X : Type*) [TopologicalSpace X] : Type _ :=
  Quotient (BaireMeasurableSubtype.instSetoid (X := X))

namespace BaireMeasurableQuotient

section BooleanAlgebra
variable {X : Type*} [TopologicalSpace X]

/-- Canonical quotient projection sending `s : Set X` (`hs : BaireMeasurableSet s`) to its
meagre-equivalence class in `BaireMeasurableQuotient X`. -/
def mk (s : Set X) (hs : BaireMeasurableSet s) : BaireMeasurableQuotient X :=
  Quotient.mk (BaireMeasurableSubtype.instSetoid (X := X)) ⟨s, hs⟩

/-- Explicit equational unfolding of `BaireMeasurableQuotient.mk`. -/
lemma mk_def (s : Set X) (hs : BaireMeasurableSet s) :
    mk s hs = Quotient.mk (BaireMeasurableSubtype.instSetoid (X := X)) ⟨s, hs⟩ := rfl

/-- Induction principle for `BaireMeasurableQuotient X` on representatives `mk s hs`. -/
@[elab_as_elim]
protected theorem ind {motive : BaireMeasurableQuotient X → Prop}
    (h : ∀ (s : Set X) (hs : BaireMeasurableSet s), motive (mk s hs))
    (q : BaireMeasurableQuotient X) : motive q := Quotient.ind (fun s ↦ h s.val s.property) q

@[simp, grind =]
theorem mk_eq_mk_iff {s t : Set X} {hs : BaireMeasurableSet s} {ht : BaireMeasurableSet t} :
    mk s hs = mk t ht ↔ s =ᵇ t := Quotient.eq

/-- Quotient Boolean algebra structure on `BaireMeasurableQuotient X`, induced by the set-theoretic
Boolean operations modulo `residual X`. -/
instance instBooleanAlgebra : BooleanAlgebra (BaireMeasurableQuotient X) where
  le := Quotient.lift₂ (fun s t ↦ (s : Set X) ≤ᶠ[residual X] (t : Set X))
    fun _ _ _ _ hs ht ↦ propext
      ⟨fun h ↦ hs.symm.subset.trans (h.trans ht.subset),
        fun h ↦ hs.subset.trans (h.trans ht.symm.subset)⟩
  le_refl := Quotient.ind fun _ ↦ EventuallySubset.rfl
  le_trans := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm := Quotient.ind₂ fun _ _ h₁ h₂ ↦ Quotient.sound (h₁.antisymm h₂)
  bot := mk ∅ BaireMeasurableSet.empty
  bot_le := Quotient.ind fun _ ↦ Eventually.of_forall (Set.empty_subset _)
  top := mk Set.univ BaireMeasurableSet.univ
  le_top := Quotient.ind fun _ ↦ Eventually.of_forall (Set.subset_univ _)
  sup := Quotient.lift₂ (fun s t ↦ mk ((s : Set X) ∪ t) (s.property.union t.property))
    fun _ _ _ _ hs ht ↦ Quotient.sound (hs.union ht)
  le_sup_left := Quotient.ind₂ fun _ _ ↦ Eventually.of_forall Set.subset_union_left
  le_sup_right := Quotient.ind₂ fun _ _ ↦ Eventually.of_forall Set.subset_union_right
  sup_le := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    h₁.mp (h₂.mono fun _ h₂x h₁x ha ↦ ha.elim h₁x h₂x)
  inf := Quotient.lift₂ (fun s t ↦ mk ((s : Set X) ∩ t) (s.property.inter t.property))
    fun _ _ _ _ hs ht ↦ Quotient.sound (hs.inter ht)
  inf_le_left := Quotient.ind₂ fun _ _ ↦ Eventually.of_forall Set.inter_subset_left
  inf_le_right := Quotient.ind₂ fun _ _ ↦ Eventually.of_forall Set.inter_subset_right
  le_inf := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ h₁ h₂ ↦
    h₁.mp (h₂.mono fun _ h₂x h₁x ha ↦ ⟨h₁x ha, h₂x ha⟩)
  le_sup_inf := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    Eventually.of_forall (le_sup_inf (x := (a : Set X)) (y := b) (z := c))
  compl := Quotient.lift (fun s ↦ mk
      (s : Set X)ᶜ s.property.compl) fun _ _ hs ↦ Quotient.sound hs.compl
  sdiff := Quotient.lift₂ (fun s t ↦ mk ((s : Set X) \ t) (s.property.diff t.property))
    fun _ _ _ _ hs ht ↦ Quotient.sound (hs.diff ht)
  himp := Quotient.lift₂ (fun s t ↦ mk ((t : Set X) ∪ (s : Set X)ᶜ)
      (t.property.union s.property.compl))
    fun _ _ _ _ hs ht ↦ Quotient.sound (ht.union hs.compl)
  inf_compl_le_bot := Quotient.ind fun a ↦
    Eventually.of_forall (Set.inter_compl_self (a : Set X)).subset
  top_le_sup_compl := Quotient.ind fun a ↦
    Eventually.of_forall (Set.union_compl_self (a : Set X)).symm.subset
  sdiff_eq := Quotient.ind₂ fun a b ↦
    Quotient.sound (EventuallyEqSet.of_eq (Set.sdiff_eq (s := (a : Set X)) (t := b)))
  himp_eq := Quotient.ind₂ fun _ _ ↦ rfl

/-- Inhabited instance on `BaireMeasurableQuotient X` witnessed by `⊥`. -/
instance instInhabited : Inhabited (BaireMeasurableQuotient X) := ⟨⊥⟩

@[simp, grind =]
theorem mk_le_mk_iff {s t : Set X} {hs : BaireMeasurableSet s} {ht : BaireMeasurableSet t} :
    mk s hs ≤ mk t ht ↔ s ≤ᶠ[residual X] t := Iff.rfl

@[simp, grind =] theorem mk_empty (h : BaireMeasurableSet (∅ : Set X)) : mk ∅ h = ⊥ := rfl

@[simp, grind =]
theorem mk_univ (h : BaireMeasurableSet (Set.univ : Set X)) : mk Set.univ h = ⊤ := rfl

@[simp, grind =]
theorem mk_eq_bot_iff {s : Set X} {hs : BaireMeasurableSet s} : mk s hs = ⊥ ↔ IsMeagre s := by
  change mk s hs = mk ∅ BaireMeasurableSet.empty ↔ sᶜ ∈ residual X
  rw [mk_eq_mk_iff, Filter.eventuallyEqSet_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  rfl

@[simp, grind =]
theorem mk_sup_mk (s t : Set X) (hs : BaireMeasurableSet s) (ht : BaireMeasurableSet t) :
    mk s hs ⊔ mk t ht = mk (s ∪ t) (hs.union ht) := rfl

@[simp, grind =]
theorem mk_inf_mk (s t : Set X) (hs : BaireMeasurableSet s) (ht : BaireMeasurableSet t) :
    mk s hs ⊓ mk t ht = mk (s ∩ t) (hs.inter ht) := rfl

@[simp, grind =]
theorem compl_mk (s : Set X) (hs : BaireMeasurableSet s) : (mk s hs)ᶜ = mk sᶜ hs.compl := rfl

@[simp, grind =]
theorem mk_sdiff_mk (s t : Set X) (hs : BaireMeasurableSet s) (ht : BaireMeasurableSet t) :
    mk s hs \ mk t ht = mk (s \ t) (hs.diff ht) := rfl

end BooleanAlgebra
end BaireMeasurableQuotient

namespace RegularOpen

section Homomorphism
variable {X : Type*} [TopologicalSpace X]

/-- Canonical Boolean algebra homomorphism (`BoundedLatticeHom`) sending `U : RegularOpen X` to its
Baire-measurable residual class in `BaireMeasurableQuotient X`. -/
def toBaireMeasurableQuotient :
    BoundedLatticeHom (RegularOpen X) (BaireMeasurableQuotient X) where
  toFun U := BaireMeasurableQuotient.mk (U : Set X) U.baireMeasurableSet
  map_sup' U V := BaireMeasurableQuotient.mk_eq_mk_iff.mpr (coe_sup_residualEq U V)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Explicit equational unfolding of `RegularOpen.toBaireMeasurableQuotient`. -/
lemma toBaireMeasurableQuotient_def :
    (toBaireMeasurableQuotient : RegularOpen X → BaireMeasurableQuotient X) =
      fun U : RegularOpen X ↦ BaireMeasurableQuotient.mk (U : Set X) U.baireMeasurableSet := rfl

lemma toBaireMeasurableQuotient_apply (U : RegularOpen X) :
    toBaireMeasurableQuotient U = BaireMeasurableQuotient.mk (U : Set X) U.baireMeasurableSet :=
  rfl

@[simp, grind =]
lemma toBaireMeasurableQuotient_mk (s : Set X) (hs : IsRegularOpen s) :
    toBaireMeasurableQuotient ⟨s, hs⟩ = BaireMeasurableQuotient.mk s hs.isOpen.baireMeasurableSet :=
  rfl

/-- `RegularOpen.toBaireMeasurableQuotient` preserves Boolean complements. -/
@[grind =]
theorem toBaireMeasurableQuotient_compl (U : RegularOpen X) :
    toBaireMeasurableQuotient Uᶜ = (toBaireMeasurableQuotient U)ᶜ :=
  map_compl' toBaireMeasurableQuotient U

/-- `RegularOpen.toBaireMeasurableQuotient` preserves Boolean relative differences. -/
@[grind =]
theorem toBaireMeasurableQuotient_sdiff (U V : RegularOpen X) :
    toBaireMeasurableQuotient (U \ V) =
      toBaireMeasurableQuotient U \ toBaireMeasurableQuotient V :=
  map_sdiff' toBaireMeasurableQuotient U V

/-- For any countable family `U : ι → RegularOpen X` in an arbitrary topological space,
`toBaireMeasurableQuotient (⨆ i, U i)` equals the residual class of `⋃ i, (U i : Set X)`. -/
theorem toBaireMeasurableQuotient_iSup_eq_mk {ι : Sort*} [Countable ι] (U : ι → RegularOpen X) :
    toBaireMeasurableQuotient (⨆ i, U i) =
      BaireMeasurableQuotient.mk (⋃ i, (U i : Set X))
        (BaireMeasurableSet.iUnion fun i ↦ (U i).baireMeasurableSet) :=
  BaireMeasurableQuotient.mk_eq_mk_iff.mpr (coe_iSup_residualEq U)

/-- For any countable family `U : ι → RegularOpen X` in an arbitrary topological space,
`toBaireMeasurableQuotient (⨅ i, U i)` equals the residual class of `⋂ i, (U i : Set X)`. -/
theorem toBaireMeasurableQuotient_iInf_eq_mk {ι : Sort*} [Countable ι] (U : ι → RegularOpen X) :
    toBaireMeasurableQuotient (⨅ i, U i) =
      BaireMeasurableQuotient.mk (⋂ i, (U i : Set X))
        (BaireMeasurableSet.iInter fun i ↦ (U i).baireMeasurableSet) :=
  BaireMeasurableQuotient.mk_eq_mk_iff.mpr (coe_iInf_residualEq U)

/-- On an arbitrary topological space, `RegularOpen.toBaireMeasurableQuotient` preserves countable
least upper bounds. -/
theorem isLUB_range_toBaireMeasurableQuotient {ι : Sort*} [Countable ι] (U : ι → RegularOpen X) :
    IsLUB (Set.range fun i ↦ toBaireMeasurableQuotient (U i))
      (toBaireMeasurableQuotient (⨆ i, U i)) := by
  refine ⟨Set.forall_mem_range.mpr fun i ↦
      OrderHomClass.mono toBaireMeasurableQuotient (le_iSup U i),
    BaireMeasurableQuotient.ind fun t ht hub ↦ ?_⟩
  rw [toBaireMeasurableQuotient_iSup_eq_mk, BaireMeasurableQuotient.mk_le_mk_iff]
  have h_all : ∀ i, (U i : Set X) ≤ᶠ[residual X] t := fun i ↦
    BaireMeasurableQuotient.mk_le_mk_iff (ht := ht).mp (hub ⟨i, rfl⟩)
  filter_upwards [eventually_countable_forall.mpr h_all] with x hx hxu
  rcases Set.mem_iUnion.mp hxu with ⟨i, hxi⟩
  exact hx i hxi

/-- On an arbitrary topological space, `RegularOpen.toBaireMeasurableQuotient` preserves countable
greatest lower bounds. -/
theorem isGLB_range_toBaireMeasurableQuotient {ι : Sort*} [Countable ι] (U : ι → RegularOpen X) :
    IsGLB (Set.range fun i ↦ toBaireMeasurableQuotient (U i))
      (toBaireMeasurableQuotient (⨅ i, U i)) := by
  refine ⟨Set.forall_mem_range.mpr fun i ↦
      OrderHomClass.mono toBaireMeasurableQuotient (iInf_le U i),
    BaireMeasurableQuotient.ind fun t ht hlb ↦ ?_⟩
  rw [toBaireMeasurableQuotient_iInf_eq_mk, BaireMeasurableQuotient.mk_le_mk_iff]
  have h_all : ∀ i, t ≤ᶠ[residual X] (U i : Set X) := fun i ↦
    BaireMeasurableQuotient.mk_le_mk_iff (hs := ht).mp (hlb ⟨i, rfl⟩)
  filter_upwards [eventually_countable_forall.mpr h_all] with x hx hxt
  exact Set.mem_iInter.mpr fun i ↦ hx i hxt

/-- On every topological space $X$, `RegularOpen.toBaireMeasurableQuotient` is surjective. -/
theorem toBaireMeasurableQuotient_surjective :
    Function.Surjective
      (toBaireMeasurableQuotient : RegularOpen X → BaireMeasurableQuotient X) :=
  BaireMeasurableQuotient.ind fun _ hs ↦
    ⟨hs.regularOpenRep, BaireMeasurableQuotient.mk_eq_mk_iff.mpr hs.residualEq_regularOpenRep.symm⟩

/-- On a `BaireSpace`, `RegularOpen.toBaireMeasurableQuotient` is injective. -/
theorem toBaireMeasurableQuotient_injective [BaireSpace X] :
    Function.Injective
      (toBaireMeasurableQuotient : RegularOpen X → BaireMeasurableQuotient X) :=
  fun _ _ hUV ↦ coe_residualEq_iff_eq.mp (BaireMeasurableQuotient.mk_eq_mk_iff.mp hUV)

end Homomorphism
end RegularOpen

section SikorskiLoomisIso
variable (X : Type*) [TopologicalSpace X] [BaireSpace X]

/-- **Sikorski–Loomis Baire Boolean Algebra Isomorphism**: on any `BaireSpace X`, the complete
Boolean algebra `RegularOpen X` of regular open subsets is order-isomorphic to the quotient Boolean
algebra `BaireMeasurableQuotient X` of Baire-measurable subsets modulo meagre sets. -/
noncomputable def regularOpenOrderIsoBaireMeasurableQuotient :
    RegularOpen X ≃o BaireMeasurableQuotient X where
  toFun := RegularOpen.toBaireMeasurableQuotient
  invFun := Quotient.lift (fun s ↦ s.property.regularOpenRep)
    fun _ _ h ↦ BaireMeasurableSet.regularOpenRep_congr _ _ h
  left_inv U := BaireMeasurableSet.regularOpenRep_coe U
  right_inv := Quotient.ind fun s ↦
    BaireMeasurableQuotient.mk_eq_mk_iff.mpr s.property.residualEq_regularOpenRep.symm
  map_rel_iff' {U V} := by
    change BaireMeasurableQuotient.mk (U : Set X) U.baireMeasurableSet ≤
      BaireMeasurableQuotient.mk (V : Set X) V.baireMeasurableSet ↔ U ≤ V
    rw [BaireMeasurableQuotient.mk_le_mk_iff, RegularOpen.coe_eventuallySubset_iff_le]

/-- Explicit equational unfolding of `regularOpenOrderIsoBaireMeasurableQuotient`. -/
lemma regularOpenOrderIsoBaireMeasurableQuotient_def :
    (regularOpenOrderIsoBaireMeasurableQuotient X : RegularOpen X → BaireMeasurableQuotient X) =
      RegularOpen.toBaireMeasurableQuotient := rfl

variable {X}

@[simp, grind =]
lemma regularOpenOrderIsoBaireMeasurableQuotient_apply (U : RegularOpen X) :
    regularOpenOrderIsoBaireMeasurableQuotient X U = RegularOpen.toBaireMeasurableQuotient U := rfl

@[simp, grind =]
lemma RegularOpen.orderIso_symm_toBaireMeasurableQuotient (U : RegularOpen X) :
    (regularOpenOrderIsoBaireMeasurableQuotient X).symm (RegularOpen.toBaireMeasurableQuotient U) =
      U := (regularOpenOrderIsoBaireMeasurableQuotient X).symm_apply_apply U

@[simp, grind =]
lemma RegularOpen.toBaireMeasurableQuotient_orderIso_symm (q : BaireMeasurableQuotient X) :
    RegularOpen.toBaireMeasurableQuotient ((regularOpenOrderIsoBaireMeasurableQuotient X).symm q) =
      q := (regularOpenOrderIsoBaireMeasurableQuotient X).apply_symm_apply q

@[simp, grind =]
lemma regularOpenOrderIsoBaireMeasurableQuotient_symm_mk (s : Set X) (hs : BaireMeasurableSet s) :
    (regularOpenOrderIsoBaireMeasurableQuotient X).symm (BaireMeasurableQuotient.mk s hs) =
      hs.regularOpenRep := rfl

/-- Explicit formula for the inverse of the Sikorski–Loomis order isomorphism on a `BaireSpace`:
the class of a Baire-measurable subset $s \subseteq X$ maps to
$\mathrm{int}(\mathrm{meagreSupport}(s))$. -/
theorem coe_regularOpenOrderIsoBaireMeasurableQuotient_symm_mk (s : Set X)
    (hs : BaireMeasurableSet s) :
    (((regularOpenOrderIsoBaireMeasurableQuotient X).symm
      (BaireMeasurableQuotient.mk s hs) : RegularOpen X) : Set X) =
      interior (meagreSupport s) := by
  rw [regularOpenOrderIsoBaireMeasurableQuotient_symm_mk,
    hs.coe_regularOpenRep_eq_interior_meagreSupport]

/-- Preservation of Boolean complements by `regularOpenOrderIsoBaireMeasurableQuotient`. -/
theorem regularOpenOrderIsoBaireMeasurableQuotient_compl (U : RegularOpen X) :
    regularOpenOrderIsoBaireMeasurableQuotient X Uᶜ =
      (regularOpenOrderIsoBaireMeasurableQuotient X U)ᶜ :=
  RegularOpen.toBaireMeasurableQuotient_compl U

/-- Preservation of Boolean complements by the inverse of
`regularOpenOrderIsoBaireMeasurableQuotient`. -/
@[grind =]
theorem regularOpenOrderIsoBaireMeasurableQuotient_symm_compl (q : BaireMeasurableQuotient X) :
    (regularOpenOrderIsoBaireMeasurableQuotient X).symm qᶜ =
      ((regularOpenOrderIsoBaireMeasurableQuotient X).symm q)ᶜ :=
  map_compl' (regularOpenOrderIsoBaireMeasurableQuotient X).symm q

namespace BaireMeasurableQuotient

/-- On a `BaireSpace X`, the Sikorski–Loomis order isomorphism transports completeness from
`RegularOpen X`, making `BaireMeasurableQuotient X` a `CompleteBooleanAlgebra`. -/
noncomputable instance instCompleteBooleanAlgebra :
    CompleteBooleanAlgebra (BaireMeasurableQuotient X) where
  __ := instBooleanAlgebra
  sSup S := regularOpenOrderIsoBaireMeasurableQuotient X
    (sSup ((regularOpenOrderIsoBaireMeasurableQuotient X).symm '' S))
  isLUB_sSup S := by
    let e := regularOpenOrderIsoBaireMeasurableQuotient X
    exact ⟨fun a ha ↦ e.apply_symm_apply a ▸ e.monotone (le_sSup ⟨a, ha, rfl⟩),
      fun b hb ↦ e.apply_symm_apply b ▸
        e.monotone (sSup_le (Set.forall_mem_image.mpr fun _ ha ↦ e.symm.monotone (hb ha)))⟩
  sInf S := regularOpenOrderIsoBaireMeasurableQuotient X
    (sInf ((regularOpenOrderIsoBaireMeasurableQuotient X).symm '' S))
  isGLB_sInf S := by
    let e := regularOpenOrderIsoBaireMeasurableQuotient X
    exact ⟨fun a ha ↦ e.apply_symm_apply a ▸ e.monotone (sInf_le ⟨a, ha, rfl⟩),
      fun b hb ↦ e.apply_symm_apply b ▸
        e.monotone (le_sInf (Set.forall_mem_image.mpr fun _ ha ↦ e.symm.monotone (hb ha)))⟩

/-- On a nonempty `BaireSpace X`, `BaireMeasurableQuotient X` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nonempty X] : Nontrivial (BaireMeasurableQuotient X) :=
  (regularOpenOrderIsoBaireMeasurableQuotient X).injective.nontrivial

@[simp]
theorem iSup_mk {ι : Sort*} [Countable ι] (s : ι → Set X) (hs : ∀ i, BaireMeasurableSet (s i)) :
    (⨆ i, mk (s i) (hs i)) = mk (⋃ i, s i) (BaireMeasurableSet.iUnion hs) := by
  apply (regularOpenOrderIsoBaireMeasurableQuotient X).symm.injective
  rw [(regularOpenOrderIsoBaireMeasurableQuotient X).symm.map_iSup]
  simp only [regularOpenOrderIsoBaireMeasurableQuotient_symm_mk]
  exact ((BaireMeasurableSet.iUnion hs).regularOpenRep_eq_iff.mpr
    ((EventuallyEqSet.countable_iUnion fun i ↦ (hs i).residualEq_regularOpenRep).trans
      (RegularOpen.coe_iSup_residualEq _).symm)).symm

@[simp]
theorem iInf_mk {ι : Sort*} [Countable ι] (s : ι → Set X) (hs : ∀ i, BaireMeasurableSet (s i)) :
    (⨅ i, mk (s i) (hs i)) = mk (⋂ i, s i) (BaireMeasurableSet.iInter hs) := by
  apply (regularOpenOrderIsoBaireMeasurableQuotient X).symm.injective
  rw [(regularOpenOrderIsoBaireMeasurableQuotient X).symm.map_iInf]
  simp only [regularOpenOrderIsoBaireMeasurableQuotient_symm_mk]
  exact ((BaireMeasurableSet.iInter hs).regularOpenRep_eq_iff.mpr
    ((EventuallyEqSet.countable_iInter fun i ↦ (hs i).residualEq_regularOpenRep).trans
      (RegularOpen.coe_iInf_residualEq _).symm)).symm

end BaireMeasurableQuotient

/-- Preservation of arbitrary joins `⨆` by `regularOpenOrderIsoBaireMeasurableQuotient` on a
`BaireSpace`. -/
theorem regularOpenOrderIsoBaireMeasurableQuotient_iSup {ι : Sort*} (U : ι → RegularOpen X) :
    regularOpenOrderIsoBaireMeasurableQuotient X (⨆ i, U i) =
      ⨆ i, regularOpenOrderIsoBaireMeasurableQuotient X (U i) :=
  (regularOpenOrderIsoBaireMeasurableQuotient X).map_iSup U

/-- Preservation of arbitrary meets `⨅` by `regularOpenOrderIsoBaireMeasurableQuotient` on a
`BaireSpace`. -/
theorem regularOpenOrderIsoBaireMeasurableQuotient_iInf {ι : Sort*} (U : ι → RegularOpen X) :
    regularOpenOrderIsoBaireMeasurableQuotient X (⨅ i, U i) =
      ⨅ i, regularOpenOrderIsoBaireMeasurableQuotient X (U i) :=
  (regularOpenOrderIsoBaireMeasurableQuotient X).map_iInf U

end SikorskiLoomisIso

namespace RegularOpen

section RealAndRatWitnesses

/-- Bundled regular open bounded interval $(a, b) \subseteq \mathbb{R}$ for $a < b$. -/
def Ioo {a b : ℝ} (hab : a < b) : RegularOpen ℝ := ⟨Set.Ioo a b, isRegularOpen_Ioo hab⟩

/-- Explicit equational unfolding of `RegularOpen.Ioo`. -/
lemma Ioo_def {a b : ℝ} (hab : a < b) : Ioo hab = ⟨Set.Ioo a b, isRegularOpen_Ioo hab⟩ := rfl

@[simp, norm_cast, grind =]
lemma coe_Ioo {a b : ℝ} (hab : a < b) : ((Ioo hab : RegularOpen ℝ) : Set ℝ) = Set.Ioo a b := rfl

/-- In `RegularOpen ℝ`, the Boolean join of two adjacent open intervals $(a, b)$ and $(b, c)$ fills
in the shared boundary point $b$ to yield $(a, c)$. -/
theorem Ioo_sup_Ioo {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Ioo hab ⊔ Ioo hbc = Ioo (hab.trans hbc) := by
  ext x
  change x ∈ interior (closure (Set.Ioo a b ∪ Set.Ioo b c)) ↔ x ∈ Set.Ioo a c
  rw [closure_union, closure_Ioo hab.ne, closure_Ioo hbc.ne,
    Set.Icc_union_Icc_eq_Icc hab.le hbc.le, interior_Icc]

/-- Witness on $\mathbb{R}$: the join of $(0, 1)$ and $(1, 2)$ in `RegularOpen ℝ` has underlying
set $(0, 2)$. -/
theorem coe_sup_Ioo_zero_one_two :
    ((Ioo (zero_lt_one : (0 : ℝ) < 1) ⊔ Ioo (one_lt_two : (1 : ℝ) < 2) : RegularOpen ℝ) : Set ℝ) =
      Set.Ioo 0 2 := by rw [Ioo_sup_Ioo, coe_Ioo]

/-- Witness on $\mathbb{R}$: $(0, 1) \cup (1, 2)$ is a strict subset of
$((0, 1) \sqcup (1, 2) : \mathrm{RegularOpen}\,\mathbb{R}) = (0, 2)$. -/
theorem ssubset_coe_sup_Ioo_zero_one_two :
    Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 ⊂
      ((Ioo (zero_lt_one : (0 : ℝ) < 1) ⊔ Ioo (one_lt_two : (1 : ℝ) < 2) :
        RegularOpen ℝ) : Set ℝ) := by
  rw [coe_sup_Ioo_zero_one_two]
  refine ⟨Set.union_subset (Set.Ioo_subset_Ioo_right (by norm_num))
    (Set.Ioo_subset_Ioo_left (by norm_num)), fun hsub ↦ ?_⟩
  have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 := hsub ⟨by norm_num, by norm_num⟩
  rcases h1 with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith

/-- Witness on $\mathbb{R}$: $(0, 1) \cup (1, 2)$ and $(0, 2)$ agree modulo meagre sets (`=ᵇ`). -/
theorem union_Ioo_residualEq_Ioo_zero_two :
    (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) =ᵇ Set.Ioo (0 : ℝ) 2 := by
  simpa only [coe_sup_Ioo_zero_one_two, coe_Ioo] using
    (coe_sup_residualEq (Ioo (zero_lt_one : (0 : ℝ) < 1))
      (Ioo (one_lt_two : (1 : ℝ) < 2))).symm

/-- On $\mathbb{Q}$, the empty set is residual (`residual ℚ` is improper). -/
theorem empty_mem_residual_rat : (∅ : Set ℚ) ∈ residual ℚ := by
  have hiInter : (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) = ∅ := by ext x; simp
  rw [← hiInter]
  exact countable_iInter_mem.mpr fun q ↦
    residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton q)

/-- Sharpness witness on $\mathbb{Q}$: `RegularOpen ℚ` is nontrivial (`⊥ ≠ ⊤`). -/
theorem bot_ne_top_rat : (⊥ : RegularOpen ℚ) ≠ (⊤ : RegularOpen ℚ) := bot_ne_top

/-- Sharpness witness on $\mathbb{Q}$: without `[BaireSpace X]`, the distinct regular open sets
`⊥` and `⊤` in `RegularOpen ℚ` are residually equal (`=ᵇ`). -/
theorem coe_bot_residualEq_coe_top_rat :
    ((⊥ : RegularOpen ℚ) : Set ℚ) =ᵇ ((⊤ : RegularOpen ℚ) : Set ℚ) :=
  Filter.eventuallyEqSet_iff.mpr
    (Filter.mem_of_superset empty_mem_residual_rat (Set.empty_subset _))

/-- Sharpness witness on $\mathbb{Q}$: without `[BaireSpace X]`, the canonical Boolean homomorphism
`RegularOpen.toBaireMeasurableQuotient` fails to be injective. -/
theorem not_injective_toBaireMeasurableQuotient_rat :
    ¬ Function.Injective
      (toBaireMeasurableQuotient : RegularOpen ℚ → BaireMeasurableQuotient ℚ) :=
  fun hinj ↦ bot_ne_top_rat
    (hinj (BaireMeasurableQuotient.mk_eq_mk_iff.mpr coe_bot_residualEq_coe_top_rat))

end RealAndRatWitnesses
end RegularOpen
end TopologicalSpace
