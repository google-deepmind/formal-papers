module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Order.Atoms

/-!
# Geometric Flat Lattices, Hyperplanes, and Cyclic Flats

This module develops the order-theoretic and duality theory of flats, simple matroids, hyperplanes,
and cyclic flats on an arbitrary matroid `M : Matroid α` (including infinite B-matroids without
finiteness hypotheses unless explicitly stated).

## Main declarations

- `Matroid.Flat`: bundled flats of `M`, equipped with `SetLike`, `CompleteLattice`,
  `IsAtomistic`, and `IsUpperModularLattice` instances (`Matroid.Flat.orderIsoCloseds`,
  `Matroid.Flat.ofClosure`, `Matroid.Flat.covBy_iff`, `Matroid.Flat.covBy_iff_exists`,
  `Matroid.Flat.isAtom_iff`, `Matroid.Flat.isCoatom_iff`).
- `Matroid.Simple`: mixin `Prop` class for simple matroids (every subset of `M.E` of
  `ℕ∞`-cardinality at most `2` is independent), with `Matroid.Simple.toLoopless`,
  `Matroid.simple_iff_loopless_and_forall_pair_indep`,
  `Matroid.simple_iff_isFlat_empty_and_singleton`, and `Matroid.freeOn_simple`.
- `Matroid.IsHyperplane`: maximal proper flats of `M`, with unconditional cocircuit
  complementation (`Matroid.isHyperplane_iff_compl_isCocircuit`,
  `Matroid.isCocircuit_iff_compl_isHyperplane`) and finite-rank characterizations
  (`Matroid.isHyperplane_iff_eRk_add_one_eq_eRank`,
  `Matroid.isHyperplane_iff_rk_add_one_eq_rank`).
- `Matroid.cyclicCore`, `Matroid.IsCyclic`, `Matroid.IsCyclicFlat`, `Matroid.CyclicFlat`:
  the cyclic core operator, cyclic sets, cyclic flats, the complete lattice structure on
  `M.CyclicFlat`, the dual closure formula `Matroid.cyclicCore_eq_compl_dual_closure`, and the
  Sims–Welsh–Brylawski order isomorphism `Matroid.CyclicFlat.dualOrderIso :
  M.CyclicFlat ≃o (M✶.CyclicFlat)ᵒᵈ`.

## References

* Xiaowei Huang, Jingquan Luo, Lvzhou Li, *Quantum Speedup and Limitations on Matroid Property
  Problems*, arXiv:2111.12900 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Bundled Flats and Geometric Lattice Structure -/

section IsFlatAux
variable {α : Type*} {M : Matroid α}

/-- Binary intersection of two flats of `M` is a flat of `M`. -/
lemma IsFlat.inter {F₁ F₂ : Set α} (h₁ : M.IsFlat F₁) (h₂ : M.IsFlat F₂) :
    M.IsFlat (F₁ ∩ F₂) := by
  rw [inter_eq_iInter]; exact IsFlat.iInter fun b ↦ by cases b <;> [exact h₂; exact h₁]

/-- Arbitrary intersection of flats of `M` inside `M.E` is a flat of `M`. -/
lemma IsFlat.biInter {ι : Type*} {s : Set ι} {Fs : ι → Set α}
    (hs : ∀ i ∈ s, M.IsFlat (Fs i)) : M.IsFlat (M.E ∩ ⋂ i ∈ s, Fs i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hEq : M.E ∩ (⋂ i ∈ s, Fs i) = ⋂ i : s, Fs i.val := Set.ext fun e ↦ by
      simp only [mem_inter_iff, mem_iInter, Subtype.forall, and_iff_right_iff_imp]
      exact fun h ↦ (hs hne.some hne.some_mem).subset_ground (h hne.some hne.some_mem)
    have : Nonempty s := hne.coe_sort
    exact hEq ▸ IsFlat.iInter fun i : s ↦ hs i.val i.property

end IsFlatAux

/-- A bundled flat of a matroid `M`: a subset of `M.E` closed under `M.closure`. -/
structure Flat {α : Type*} (M : Matroid α) where
  /-- The underlying subset of the ground set `M.E`. -/
  carrier : Set α
  /-- Proof that `carrier` is a flat of `M`. -/
  isFlat : M.IsFlat carrier

namespace Flat
section Basic
variable {α : Type*} {M : Matroid α}

/-- `SetLike` structure on `M.Flat` by inclusion in `Set α`. -/
instance instSetLike : SetLike M.Flat α where
  coe := Flat.carrier
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

/-- Partial order on `M.Flat` ordered by set inclusion. -/
instance instPartialOrder : PartialOrder M.Flat := .ofSetLike M.Flat

/-- Membership in `F.carrier` agrees with `SetLike` membership in `(F : Set α)`. -/
@[simp, grind =] lemma mem_carrier {F : M.Flat} {e : α} :
    e ∈ F.carrier ↔ e ∈ (F : Set α) := Iff.rfl

/-- Coercing `⟨F, hF⟩ : M.Flat` to `Set α` yields `F`. -/
@[simp, norm_cast] lemma coe_mk (F : Set α) (hF : M.IsFlat F) :
    ((⟨F, hF⟩ : M.Flat) : Set α) = F := rfl

/-- Membership in a constructed bundled flat `⟨F, hF⟩` reduces to membership in `F`. -/
@[simp, grind =] lemma mem_mk {F : Set α} {hF : M.IsFlat F} {e : α} :
    e ∈ (⟨F, hF⟩ : M.Flat) ↔ e ∈ F := Iff.rfl

/-- Extensionality for bundled flats of `M`. -/
@[ext] theorem ext {F₁ F₂ : M.Flat} (h : ∀ e, e ∈ F₁ ↔ e ∈ F₂) : F₁ = F₂ := SetLike.ext h

/-- The underlying set `(F : Set α)` of a bundled flat `F : M.Flat` satisfies `M.IsFlat`. -/
lemma coe_isFlat (F : M.Flat) : M.IsFlat (F : Set α) := F.isFlat

/-- Every bundled flat `F : M.Flat` is contained in the ground set `M.E`. -/
lemma subset_ground (F : M.Flat) : (F : Set α) ⊆ M.E := F.isFlat.subset_ground

/-- Intersecting a bundled flat on the right with `M.E` leaves it unchanged. -/
@[simp] lemma inter_ground_coe (F : M.Flat) : (F : Set α) ∩ M.E = F :=
  inter_eq_self_of_subset_left F.subset_ground

/-- Intersecting `M.E` with a bundled flat leaves it unchanged. -/
@[simp] lemma ground_inter_coe (F : M.Flat) : M.E ∩ (F : Set α) = F :=
  inter_eq_self_of_subset_right F.subset_ground

/-- Every bundled flat is fixed by `M.closure`. -/
@[simp] lemma closure_coe (F : M.Flat) : M.closure (F : Set α) = F := F.isFlat.closure

/-- Every bundled flat `F : M.Flat` contains the loop set `M.loops`. -/
lemma loops_subset (F : M.Flat) : M.loops ⊆ (F : Set α) := F.isFlat.loops_subset

/-- The bundled flat `M.closure X` generated by a subset `X : Set α`. -/
def ofClosure (M : Matroid α) (X : Set α) : M.Flat := ⟨M.closure X, M.isFlat_closure X⟩

/-- Unfolding equation for `Matroid.Flat.ofClosure`. -/
theorem ofClosure_def (M : Matroid α) (X : Set α) :
    ofClosure M X = ⟨M.closure X, M.isFlat_closure X⟩ := rfl

/-- The underlying set of `ofClosure M X` is `M.closure X`. -/
@[simp, norm_cast, grind =] lemma coe_ofClosure (M : Matroid α) (X : Set α) :
    ((ofClosure M X : M.Flat) : Set α) = M.closure X := rfl

/-- Membership in `ofClosure M X` reduces to membership in `M.closure X`. -/
@[simp, grind =] lemma mem_ofClosure {X : Set α} {e : α} :
    e ∈ ofClosure M X ↔ e ∈ M.closure X := Iff.rfl

/-- Applying `ofClosure M` to the underlying set of a bundled flat `F` recovers `F`. -/
@[simp] lemma ofClosure_coe (F : M.Flat) : ofClosure M (F : Set α) = F :=
  SetLike.coe_injective F.closure_coe

/-- Intersecting `X` with `M.E` does not change `ofClosure M X`. -/
@[simp] lemma ofClosure_inter_ground (M : Matroid α) (X : Set α) :
    ofClosure M (X ∩ M.E) = ofClosure M X :=
  SetLike.coe_injective (M.closure_inter_ground X)

/-- Universal property of `ofClosure M X`: `ofClosure M X ≤ F` iff `X ∩ M.E ⊆ F`. -/
@[simp] lemma ofClosure_le_iff {X : Set α} {F : M.Flat} :
    ofClosure M X ≤ F ↔ X ∩ M.E ⊆ F :=
  ⟨(M.inter_ground_subset_closure X).trans, fun h ↦ by
    rw [← SetLike.coe_subset_coe, coe_ofClosure, ← closure_inter_ground, ← F.closure_coe]
    exact M.closure_subset_closure h⟩

/-- The bundled closure constructor `ofClosure M : Set α → M.Flat` is monotone. -/
lemma ofClosure_mono (M : Matroid α) : Monotone (ofClosure M) :=
  fun _ _ hXY ↦ M.closure_subset_closure hXY

/-- Canonical order isomorphism between `M.Flat` and the closed elements
`M.subtypeClosure.Closeds` of `M`'s closure operator on `Set.Iic M.E`. -/
def orderIsoCloseds (M : Matroid α) : M.Flat ≃o M.subtypeClosure.Closeds where
  toFun F := ⟨⟨F, F.subset_ground⟩, isClosed_iff_isFlat.mpr F.isFlat⟩
  invFun F := ⟨F.val.val, isClosed_iff_isFlat.mp F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Unfolding equation for `Matroid.Flat.orderIsoCloseds`. -/
theorem orderIsoCloseds_def (M : Matroid α) (F : M.Flat) :
    orderIsoCloseds M F = ⟨⟨F, F.subset_ground⟩, isClosed_iff_isFlat.mpr F.isFlat⟩ := rfl

/-- The underlying set of `orderIsoCloseds M F` equals `(F : Set α)`. -/
@[simp] lemma coe_orderIsoCloseds_apply (F : M.Flat) :
    (((orderIsoCloseds M F : M.subtypeClosure.Closeds) : Iic M.E) : Set α) = F := rfl

/-- The underlying set of `(orderIsoCloseds M).symm F` equals `(F : Iic M.E)`. -/
@[simp] lemma coe_orderIsoCloseds_symm_apply (F : M.subtypeClosure.Closeds) :
    (((orderIsoCloseds M).symm F : M.Flat) : Set α) = (F : Iic M.E) := rfl

/-- Complete lattice structure on `M.Flat`: `⊥` is `M.loops`, `⊤` is `M.E`, meets are set
intersections (intersected with `M.E` for the empty infimum), and joins are closures of unions. -/
instance instCompleteLattice : CompleteLattice M.Flat where
  sup F₁ F₂ := ofClosure M ((F₁ : Set α) ∪ F₂)
  le_sup_left F₁ F₂ := subset_union_left.trans
    (M.subset_closure _ (union_subset F₁.subset_ground F₂.subset_ground))
  le_sup_right F₁ F₂ := subset_union_right.trans
    (M.subset_closure _ (union_subset F₁.subset_ground F₂.subset_ground))
  sup_le _ _ _ h₁ h₂ := ofClosure_le_iff.mpr <| inter_subset_left.trans (union_subset h₁ h₂)
  inf F₁ F₂ := ⟨(F₁ : Set α) ∩ F₂, F₁.isFlat.inter F₂.isFlat⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h₁ h₂ := subset_inter h₁ h₂
  sSup S := ofClosure M (⋃ F ∈ S, (F : Set α))
  isLUB_sSup _ :=
    ⟨fun _ hF ↦ (subset_biUnion_of_mem (u := fun G : M.Flat ↦ (G : Set α)) hF).trans
        (M.subset_closure _ (iUnion₂_subset fun G _ ↦ G.subset_ground)),
      fun _ hG ↦ ofClosure_le_iff.mpr <|
        inter_subset_left.trans <| iUnion₂_subset fun _ hF ↦ hG hF⟩
  sInf S := ⟨M.E ∩ ⋂ F ∈ S, (F : Set α), IsFlat.biInter fun F _ ↦ F.isFlat⟩
  isGLB_sInf _ :=
    ⟨fun _ hF ↦ inter_subset_right.trans (biInter_subset_of_mem hF),
      fun G hG ↦ subset_inter G.subset_ground (subset_iInter₂ fun _ hF ↦ hG hF)⟩
  top := ⟨M.E, M.ground_isFlat⟩
  le_top F := F.subset_ground
  bot := ⟨M.loops, M.isFlat_closure ∅⟩
  bot_le F := F.loops_subset

/-- Inhabited instance on `M.Flat` with default element `⊥` (`M.loops`). -/
instance instInhabited : Inhabited M.Flat := ⟨⊥⟩

/-- The underlying set of `⊥ : M.Flat` is `M.loops`. -/
@[simp, norm_cast] lemma coe_bot : ((⊥ : M.Flat) : Set α) = M.loops := rfl

/-- The underlying set of `⊤ : M.Flat` is `M.E`. -/
@[simp, norm_cast] lemma coe_top : ((⊤ : M.Flat) : Set α) = M.E := rfl

/-- The underlying set of `F₁ ⊓ F₂` in `M.Flat` is `(F₁ : Set α) ∩ F₂`. -/
@[simp, norm_cast] lemma coe_inf (F₁ F₂ : M.Flat) :
    ((F₁ ⊓ F₂ : M.Flat) : Set α) = (F₁ : Set α) ∩ F₂ := rfl

/-- The underlying set of `F₁ ⊔ F₂` in `M.Flat` is `M.closure ((F₁ : Set α) ∪ F₂)`. -/
@[simp, norm_cast] lemma coe_sup (F₁ F₂ : M.Flat) :
    ((F₁ ⊔ F₂ : M.Flat) : Set α) = M.closure ((F₁ : Set α) ∪ F₂) := rfl

/-- The underlying set of `sInf S` in `M.Flat` is `M.E ∩ ⋂ F ∈ S, (F : Set α)`. -/
@[simp, norm_cast] lemma coe_sInf (S : Set M.Flat) :
    ((sInf S : M.Flat) : Set α) = M.E ∩ ⋂ F ∈ S, (F : Set α) := rfl

/-- The underlying set of `sSup S` in `M.Flat` is `M.closure (⋃ F ∈ S, (F : Set α))`. -/
@[simp, norm_cast] lemma coe_sSup (S : Set M.Flat) :
    ((sSup S : M.Flat) : Set α) = M.closure (⋃ F ∈ S, (F : Set α)) := rfl

/-- Membership in `⊥ : M.Flat` characterizes loops of `M`. -/
@[simp] lemma mem_bot_iff {e : α} : e ∈ (⊥ : M.Flat) ↔ M.IsLoop e := Iff.rfl

/-- Membership in `⊤ : M.Flat` characterizes elements of `M.E`. -/
@[simp] lemma mem_top_iff {e : α} : e ∈ (⊤ : M.Flat) ↔ e ∈ M.E := Iff.rfl

/-- Membership in `F₁ ⊓ F₂` reduces to membership in both `F₁` and `F₂`. -/
@[simp] lemma mem_inf_iff {F₁ F₂ : M.Flat} {e : α} : e ∈ F₁ ⊓ F₂ ↔ e ∈ F₁ ∧ e ∈ F₂ := Iff.rfl

/-- The bundled flat generated by `∅` is the bottom flat `⊥` (`M.loops`). -/
@[simp] lemma ofClosure_empty (M : Matroid α) : ofClosure M ∅ = ⊥ := rfl

/-- The bundled flat generated by the ground set `M.E` is the top flat `⊤`. -/
@[simp] lemma ofClosure_ground (M : Matroid α) : ofClosure M M.E = ⊤ :=
  SetLike.coe_injective M.closure_ground

/-- The bundled flat generated by `X ∪ Y` is the join `ofClosure M X ⊔ ofClosure M Y`. -/
@[simp] lemma ofClosure_union (M : Matroid α) (X Y : Set α) :
    ofClosure M (X ∪ Y) = ofClosure M X ⊔ ofClosure M Y :=
  SetLike.coe_injective (M.closure_closure_union_closure_eq_closure_union X Y).symm

/-- Covering characterization in `M.Flat`: `F₁ ⋖ F₂` holds iff `F₁ < F₂` and every element
`e ∈ F₂ \ F₁` spans `F₂` over `F₁`. -/
theorem covBy_iff {F₁ F₂ : M.Flat} :
    F₁ ⋖ F₂ ↔ F₁ < F₂ ∧ ∀ e ∈ (F₂ : Set α) \ F₁, M.closure (insert e F₁) = F₂ := by
  rw [SetLike.covBy_iff]
  refine and_congr_right fun hlt ↦ ⟨fun h e he ↦ ?_, fun h H e h₁H hH₂ he₁ heH ↦ ?_⟩
  · have h₁ : F₁ ≤ ofClosure M (insert e F₁) :=
      (subset_insert e (F₁ : Set α)).trans
        (M.subset_closure _ (insert_subset (F₂.subset_ground he.1) F₁.subset_ground))
    have h₂ : ofClosure M (insert e F₁) ≤ F₂ :=
      ofClosure_le_iff.mpr <| inter_subset_left.trans (insert_subset he.1 hlt.le)
    have he' : e ∈ ofClosure M (insert e F₁) :=
      M.mem_closure_of_mem' (mem_insert e _) (F₂.subset_ground he.1)
    exact congrArg SetLike.coe (h (ofClosure M (insert e F₁)) e h₁ h₂ he.2 he')
  · apply SetLike.coe_injective
    refine Subset.antisymm hH₂ ?_
    rw [← h e ⟨hH₂ heH, he₁⟩, ← H.closure_coe]
    exact M.closure_subset_closure (insert_subset heH h₁H)

/-- Existential covering characterization in `M.Flat` via Steinitz–Mac Lane closure exchange:
`F₁ ⋖ F₂` holds iff `F₂ = M.closure (insert e F₁)` for some `e ∈ F₂ \ F₁`. -/
theorem covBy_iff_exists {F₁ F₂ : M.Flat} :
    F₁ ⋖ F₂ ↔ ∃ e ∈ (F₂ : Set α) \ F₁, M.closure (insert e F₁) = F₂ := by
  rw [covBy_iff]
  refine ⟨fun ⟨hlt, h⟩ ↦ ?_, fun ⟨e, he, hcl⟩ ↦ ?_⟩
  · obtain ⟨e, he₂, he₁⟩ := exists_of_ssubset hlt
    exact ⟨e, ⟨he₂, he₁⟩, h e ⟨he₂, he₁⟩⟩
  · refine ⟨lt_of_le_of_ne ?_ fun hEq ↦ he.2 (hEq ▸ he.1), fun f hf ↦ ?_⟩
    · rw [← SetLike.coe_subset_coe, ← hcl]
      exact (subset_insert e _).trans
        (M.subset_closure _ (insert_subset (F₂.subset_ground he.1) F₁.subset_ground))
    · have hfcl : f ∈ M.closure (insert e F₁) \ M.closure F₁ := by rwa [hcl, F₁.closure_coe]
      rw [closure_insert_congr hfcl, hcl]

/-- Atoms of `M.Flat` are precisely the closures of singletons of nonloops of `M` (points). -/
theorem isAtom_iff {A : M.Flat} : IsAtom A ↔ ∃ e, M.IsNonloop e ∧ A = ofClosure M {e} := by
  rw [← bot_covBy_iff, covBy_iff_exists, coe_bot]
  refine ⟨fun ⟨e, he, hcl⟩ ↦ ⟨e, ?_, ?_⟩, fun ⟨e, he, hA⟩ ↦ ⟨e, ?_, ?_⟩⟩
  · exact isNonloop_iff_mem_compl_loops.mpr ⟨A.subset_ground he.1, he.2⟩
  · apply SetLike.coe_injective
    rw [coe_ofClosure, ← hcl, ← closure_empty, closure_insert_closure_eq_closure_insert,
      insert_empty_eq]
  · subst hA
    exact ⟨M.mem_closure_self e he.mem_ground, he.not_isLoop⟩
  · subst hA
    rw [coe_ofClosure, ← closure_empty, closure_insert_closure_eq_closure_insert, insert_empty_eq]

/-- The flat lattice `M.Flat` of any matroid `M` is atomistic: every flat is the supremum of the
point flats `ofClosure M {e}` for nonloops `e ∈ F`. -/
instance instIsAtomistic : IsAtomistic M.Flat :=
  CompleteLattice.isAtomistic_iff.mpr fun F ↦ by
    let S : Set M.Flat := {A | ∃ e ∈ (F : Set α), M.IsNonloop e ∧ A = ofClosure M {e}}
    refine ⟨S, ?_, fun A ⟨e, _, heN, hA⟩ ↦ isAtom_iff.mpr ⟨e, heN, hA⟩⟩
    apply SetLike.coe_injective
    rw [coe_sSup]
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · by_cases hxL : x ∈ M.loops
      · exact M.closure_subset_closure (empty_subset _) hxL
      · have hxN : M.IsNonloop x :=
          isNonloop_iff_mem_compl_loops.mpr ⟨F.subset_ground hx, hxL⟩
        have hmem : ofClosure M {x} ∈ S := ⟨x, hx, hxN, rfl⟩
        exact M.subset_closure_of_subset'
          (subset_biUnion_of_mem (u := fun G : M.Flat ↦ (G : Set α)) hmem)
          (M.closure_subset_ground {x}) (M.mem_closure_self x hxN.mem_ground)
    · refine (M.closure_subset_closure (iUnion₂_subset ?_)).trans_eq F.closure_coe
      rintro A ⟨e, heF, _, rfl⟩
      rw [coe_ofClosure, ← F.closure_coe]
      exact M.closure_subset_closure (singleton_subset_iff.mpr heF)

/-- The flat lattice `M.Flat` of any matroid `M` is upper semimodular (`IsUpperModularLattice`):
whenever `F₁ ⊓ F₂ ⋖ F₁`, we have `F₂ ⋖ F₁ ⊔ F₂`. -/
instance instIsUpperModularLattice : IsUpperModularLattice M.Flat where
  covBy_sup_of_inf_covBy {F₁ F₂} hcov := by
    obtain ⟨e, ⟨he₁, he₁₂⟩, hcl⟩ := covBy_iff_exists.mp hcov
    have he₂ : e ∉ (F₂ : Set α) := fun h ↦ he₁₂ ⟨he₁, h⟩
    rw [covBy_iff_exists]
    refine ⟨e, ⟨M.mem_closure_of_mem' (Or.inl he₁) (F₁.subset_ground he₁), he₂⟩, ?_⟩
    rw [coe_sup]
    have hset : insert e (F₂ : Set α) = insert e ((F₁ ⊓ F₂ : M.Flat) : Set α) ∪ F₂ := by
      rw [coe_inf]; ext x; simp only [mem_insert_iff, mem_union, mem_inter_iff]; tauto
    rw [hset, ← closure_union_closure_left_eq, hcl]

/-- The flat lattice `M.Flat` of any matroid `M` is strongly atomic. -/
instance instIsStronglyAtomic : IsStronglyAtomic M.Flat := Lattice.isStronglyAtomic

end Basic
end Flat

/-! ### 2. Simple Matroids -/
private lemma parallelPair_loopless {α : Type*} (a b : α) :
    (((freeOn {a}).comap fun _ : α ↦ a) ↾ {a, b}).Loopless := by
  rw [loopless_iff, restrict_loops_eq', comap_loops, loops, freeOn_closure_eq, empty_inter,
    preimage_empty, empty_inter, empty_union, sdiff_eq_empty]
  intro _ _; simp

section Simple
variable {α : Type*} {M : Matroid α}

/-- A matroid `M` is `Simple` if it has no loops and no parallel pairs, formulated uniformly by
requiring every subset of `M.E` of `ℕ∞`-cardinality at most `2` to be independent in `M`. -/
@[mk_iff]
protected class Simple (M : Matroid α) : Prop where
  /-- Every subset of `M.E` of `ℕ∞`-cardinality at most `2` is independent in `M`. -/
  indep_of_encard_le_two : ∀ ⦃I : Set α⦄, I ⊆ M.E → I.encard ≤ 2 → M.Indep I

/-- In a simple matroid `M`, every subset `I ⊆ M.E` with `I.encard ≤ 2` is independent. -/
lemma indep_of_encard_le_two [M.Simple] {I : Set α} (hIE : I ⊆ M.E := by aesop_mat)
    (hI : I.encard ≤ 2) : M.Indep I :=
  Matroid.Simple.indep_of_encard_le_two hIE hI

/-- Every simple matroid is loopless. -/
instance Simple.toLoopless [M.Simple] : M.Loopless := by
  rw [loopless_iff_forall_isNonloop]
  exact fun e he ↦ indep_singleton.mp
    (M.indep_of_encard_le_two (singleton_subset_iff.mpr he) (by simp))

/-- In a simple matroid `M`, every pair `{e, f}` of ground-set elements is independent. -/
lemma pair_indep [M.Simple] {e f : α} (he : e ∈ M.E := by aesop_mat)
    (hf : f ∈ M.E := by aesop_mat) : M.Indep {e, f} :=
  M.indep_of_encard_le_two (pair_subset he hf)
    ((encard_insert_le {f} e).trans (by rw [encard_singleton, one_add_one_eq_two]))

/-- A matroid `M` is simple if and only if it is loopless and every pair `{e, f} ⊆ M.E` is
independent. -/
theorem simple_iff_loopless_and_forall_pair_indep :
    M.Simple ↔ M.Loopless ∧ ∀ ⦃e f : α⦄, e ∈ M.E → f ∈ M.E → M.Indep {e, f} where
  mp _ := ⟨inferInstance, fun _ _ he hf ↦ pair_indep he hf⟩
  mpr := by
    rintro ⟨hL, hpair⟩
    refine ⟨fun I hIE hcard ↦ ?_⟩
    rcases le_or_gt I.encard 1 with h1 | h2
    · exact subsingleton_indep (encard_le_one_iff_subsingleton.mp h1) hIE
    · obtain ⟨e, f, _, rfl⟩ := encard_eq_two.mp (le_antisymm hcard (Order.add_one_le_of_lt h2))
      exact hpair (hIE (mem_insert e _)) (hIE (mem_insert_of_mem e (mem_singleton f)))

/-- Geometric flat characterization of simple matroids: `M` is simple if and only if `∅` is a flat
of `M` and every singleton `{e}` (`e ∈ M.E`) is a flat of `M`. -/
theorem simple_iff_isFlat_empty_and_singleton :
    M.Simple ↔ M.IsFlat ∅ ∧ ∀ e ∈ M.E, M.IsFlat {e} := by
  rw [simple_iff_loopless_and_forall_pair_indep, isFlat_iff_closure_eq, closure_empty,
    ← loopless_iff]
  refine and_congr_right fun hL ↦ ⟨fun hpair e he ↦ ?_, fun hsing e f he hf ↦ ?_⟩
  · rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_) (M.subset_closure {e} (singleton_subset_iff.mpr he))
    have hxE : x ∈ M.E := M.mem_ground_of_mem_closure hx
    by_contra hxne
    exact ((M.isNonloop_of_loopless he).indep.notMem_closure_iff_of_notMem
      (mem_singleton_iff.not.mpr hxne) hxE |>.mpr (hpair hxE he)) hx
  · obtain rfl | hne := eq_or_ne e f
    · rw [pair_eq_singleton]
      exact (M.isNonloop_of_loopless he).indep
    · rw [(M.isNonloop_of_loopless hf).indep.insert_indep_iff_of_notMem
        (mem_singleton_iff.not.mpr hne), (hsing f hf).closure]
      exact ⟨he, mem_singleton_iff.not.mpr hne⟩

/-- In a simple matroid `M`, every circuit has `ℕ∞`-cardinality at least `3`. -/
lemma IsCircuit.three_le_encard [M.Simple] {C : Set α} (hC : M.IsCircuit C) : 3 ≤ C.encard := by
  by_contra! hlt
  have hle : C.encard ≤ 2 := Order.le_of_lt_add_one (show C.encard < 2 + 1 from hlt)
  exact hC.not_indep (M.indep_of_encard_le_two hC.subset_ground hle)

/-- Every free matroid `freeOn E` is simple. -/
instance freeOn_simple (E : Set α) : (freeOn E).Simple where
  indep_of_encard_le_two _ hIE _ := freeOn_indep hIE

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exists a nonempty simple matroid. -/
theorem exists_nonempty_simple [Nontrivial α] : ∃ M : Matroid α, M.Nonempty ∧ M.Simple := by
  obtain ⟨a, b, _⟩ := exists_pair_ne α
  exact ⟨freeOn {a, b}, ⟨⟨a, mem_insert a _⟩⟩, inferInstance⟩

/-- Non-tautology witness: on any nontrivial carrier `α`, there exists a nonempty loopless matroid
that is not simple (realized by a parallel pair). -/
theorem exists_nonempty_loopless_not_simple [Nontrivial α] :
    ∃ M : Matroid α, M.Nonempty ∧ M.Loopless ∧ ¬ M.Simple := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨((freeOn {a}).comap fun _ ↦ a) ↾ {a, b}, ⟨⟨a, mem_insert a _⟩⟩,
    parallelPair_loopless a b, fun hS ↦ ?_⟩
  have hind := @pair_indep _ _ hS a b (mem_insert a _) (mem_insert_of_mem a (mem_singleton b))
  rw [restrict_indep_iff, comap_indep_iff] at hind
  exact hab (hind.1.2 (mem_insert a _) (mem_insert_of_mem a (mem_singleton b)) rfl)

end Simple

/-! ### 3. Hyperplanes and Cocircuit Complementation -/

section IsHyperplane
variable {α : Type*} {M : Matroid α}

/-- A hyperplane of `M` is a maximal proper flat of `M`. -/
def IsHyperplane (M : Matroid α) (H : Set α) : Prop :=
  Maximal (fun F ↦ M.IsFlat F ∧ F ⊂ M.E) H

/-- Unfolding equivalence for `Matroid.IsHyperplane`. -/
theorem isHyperplane_def {H : Set α} :
    M.IsHyperplane H ↔ Maximal (fun F ↦ M.IsFlat F ∧ F ⊂ M.E) H := Iff.rfl

/-- Every hyperplane of `M` is a flat of `M`. -/
lemma IsHyperplane.isFlat {H : Set α} (hH : M.IsHyperplane H) : M.IsFlat H := hH.prop.1

/-- Every hyperplane of `M` is a strict subset of the ground set `M.E`. -/
lemma IsHyperplane.ssubset_ground {H : Set α} (hH : M.IsHyperplane H) : H ⊂ M.E := hH.prop.2

/-- Every hyperplane of `M` is contained in the ground set `M.E`. -/
lemma IsHyperplane.subset_ground {H : Set α} (hH : M.IsHyperplane H) : H ⊆ M.E :=
  hH.ssubset_ground.subset

/-- A hyperplane of `M` is non-spanning in `M`. -/
lemma IsHyperplane.not_spanning {H : Set α} (hH : M.IsHyperplane H) : ¬ M.Spanning H := by
  rw [not_spanning_iff_closure_ssubset hH.subset_ground, hH.isFlat.closure]
  exact hH.ssubset_ground

/-- Adjoining any ground-set element `e ∈ M.E \ H` to a hyperplane `H` spans `M.E`. -/
lemma IsHyperplane.closure_insert_eq_ground {H : Set α} (hH : M.IsHyperplane H) {e : α}
    (he : e ∈ M.E \ H) : M.closure (insert e H) = M.E := by
  by_contra hne
  have hss : M.closure (insert e H) ⊂ M.E :=
    ssubset_of_subset_of_ne (M.closure_subset_ground _) hne
  have hle : M.closure (insert e H) ⊆ H :=
    hH.2 ⟨M.isFlat_closure _, hss⟩
      ((subset_insert e H).trans (M.subset_closure _ (insert_subset he.1 hH.subset_ground)))
  exact he.2 (hle (M.mem_closure_of_mem' (mem_insert e H) he.1))

/-- Coatoms of the flat lattice `M.Flat` are precisely the bundled hyperplanes of `M`. -/
theorem Flat.isCoatom_iff {H : M.Flat} : IsCoatom H ↔ M.IsHyperplane (H : Set α) := by
  rw [IsCoatom, isHyperplane_def, Maximal]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨⟨H.isFlat, ?_⟩, fun F ⟨hF, hFE⟩ hHF ↦ ?_⟩,
    fun ⟨⟨_, hHE⟩, hmax⟩ ↦
      ⟨fun htop ↦ hHE.ne (congrArg SetLike.coe htop), fun F hHF ↦ ?_⟩⟩
  · exact ssubset_of_subset_of_ne H.subset_ground fun hEq ↦ hne (SetLike.coe_injective hEq)
  · by_contra hnot
    have hlt : H < (⟨F, hF⟩ : M.Flat) :=
      lt_of_le_of_ne hHF fun hEq ↦ hnot (SetLike.coe_subset_coe.mpr hEq.symm.le)
    exact hFE.ne (congrArg SetLike.coe (hmax ⟨F, hF⟩ hlt))
  · by_contra hne
    have hFE : (F : Set α) ⊂ M.E :=
      ssubset_of_subset_of_ne F.subset_ground fun hEq ↦ hne (SetLike.coe_injective hEq)
    exact hHF.not_ge (hmax ⟨F.isFlat, hFE⟩ hHF.le)

/-- **Hyperplane–Cocircuit Complementation** (unconditional on `M : Matroid α`):
`H` is a hyperplane of `M` if and only if `H ⊆ M.E` and `M.E \ H` is a cocircuit of `M`. -/
theorem isHyperplane_iff_compl_isCocircuit {H : Set α} :
    M.IsHyperplane H ↔ M.IsCocircuit (M.E \ H) ∧ H ⊆ M.E := by
  rw [isCocircuit_iff_minimal_compl_nonspanning']
  refine ⟨fun hH ↦ ⟨⟨⟨?_, sdiff_subset⟩, ?_⟩, hH.subset_ground⟩,
    fun ⟨hK, hHE⟩ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [sdiff_sdiff_cancel_left hH.subset_ground]
    exact hH.not_spanning
  · rintro X ⟨hXsp, _⟩ hXH
    have hHX : H ⊆ M.E \ X := fun e he ↦ ⟨hH.subset_ground he, fun heX ↦ (hXH heX).2 he⟩
    have hHcl : H ⊆ M.closure (M.E \ X) := hHX.trans (M.subset_closure (M.E \ X) sdiff_subset)
    have hcl_ss : M.closure (M.E \ X) ⊂ M.E :=
      (not_spanning_iff_closure_ssubset sdiff_subset).mp hXsp
    have hsub : M.E \ X ⊆ H :=
      (M.subset_closure (M.E \ X) sdiff_subset).trans (hH.2 ⟨M.isFlat_closure _, hcl_ss⟩ hHcl)
    exact fun e he ↦ by_contra fun heX ↦ he.2 (hsub ⟨he.1, heX⟩)
  · rw [isFlat_iff_closure_eq]
    refine Subset.antisymm ?_ (M.subset_closure H hHE)
    by_contra hnot
    obtain ⟨e, hecl, heH⟩ := not_subset.mp hnot
    have hnsp : ¬ M.Spanning (M.E \ (M.E \ M.closure H)) := by
      rw [sdiff_sdiff_cancel_left (M.closure_subset_ground H), closure_spanning_iff hHE]
      have hsp' := hK.prop.1
      rwa [sdiff_sdiff_cancel_left hHE] at hsp'
    have hle : M.E \ H ⊆ M.E \ M.closure H :=
      hK.2 ⟨hnsp, sdiff_subset⟩ (sdiff_subset_sdiff_right (M.subset_closure H hHE))
    exact (hle ⟨M.mem_ground_of_mem_closure hecl, heH⟩).2 hecl
  · refine ssubset_of_subset_of_ne hHE fun hEq ↦ ?_
    rw [hEq, Set.sdiff_self] at hK
    exact hK.prop.1 (by rw [sdiff_empty]; exact M.ground_spanning)
  · rintro F ⟨hF, hFE⟩ hHF
    by_contra hnot
    obtain ⟨e, heF, heH⟩ := not_subset.mp hnot
    have hnsp : ¬ M.Spanning (M.E \ (M.E \ F)) := by
      rw [sdiff_sdiff_cancel_left hFE.subset, not_spanning_iff_closure_ssubset hFE.subset,
        hF.closure]
      exact hFE
    have hle : M.E \ H ⊆ M.E \ F := hK.2 ⟨hnsp, sdiff_subset⟩ (sdiff_subset_sdiff_right hHF)
    exact (hle ⟨hFE.subset heF, heH⟩).2 heF

/-- Dual form of **Hyperplane–Cocircuit Complementation**: `K` is a cocircuit of `M` iff
`K ⊆ M.E` and `M.E \ K` is a hyperplane of `M`. -/
theorem isCocircuit_iff_compl_isHyperplane {K : Set α} :
    M.IsCocircuit K ↔ M.IsHyperplane (M.E \ K) ∧ K ⊆ M.E := by
  refine ⟨fun hK ↦ ⟨?_, hK.subset_ground⟩, fun ⟨hH, hKE⟩ ↦ ?_⟩
  · rw [isHyperplane_iff_compl_isCocircuit, sdiff_sdiff_cancel_left hK.subset_ground]
    exact ⟨hK, sdiff_subset⟩
  · have h := (isHyperplane_iff_compl_isCocircuit.mp hH).1
    rwa [sdiff_sdiff_cancel_left hKE] at h

/-- Finite-rank characterization of hyperplanes: in a finite-rank matroid `M`, `H` is a hyperplane
if and only if `H` is a flat of corank `1` (`M.eRk H + 1 = M.eRank`). -/
theorem isHyperplane_iff_eRk_add_one_eq_eRank [RankFinite M] {H : Set α} :
    M.IsHyperplane H ↔ M.IsFlat H ∧ M.eRk H + 1 = M.eRank := by
  refine ⟨fun hH ↦ ⟨hH.isFlat, ?_⟩, fun ⟨hFlat, hrk⟩ ↦ ?_⟩
  · obtain ⟨e, heE, heH⟩ := exists_of_ssubset hH.ssubset_ground
    have hecl : e ∈ M.E \ M.closure H := by rw [hH.isFlat.closure]; exact ⟨heE, heH⟩
    rw [← eRk_insert_eq_add_one hecl, ← eRk_closure_eq,
      hH.closure_insert_eq_ground ⟨heE, heH⟩, eRk_ground]
  · have hne_top : M.eRk H ≠ ⊤ := (M.isRkFinite_set H).eRk_lt_top.ne
    have hlt : M.eRk H < M.eRank := by
      rw [← hrk]
      exact not_le.mp fun hle ↦ lt_irrefl _ ((ENat.add_one_le_iff hne_top).mp hle)
    have hss : H ⊂ M.E := ssubset_of_subset_of_ne hFlat.subset_ground
      (fun hEq ↦ hlt.ne (by rw [hEq, eRk_ground]))
    refine ⟨⟨hFlat, hss⟩, fun F ⟨hF, hFE⟩ hHF ↦ ?_⟩
    by_contra hnot
    obtain ⟨e, heF, heH⟩ := not_subset.mp hnot
    have hecl : e ∈ M.E \ M.closure H := by rw [hFlat.closure]; exact ⟨hF.subset_ground heF, heH⟩
    have hrkF : M.eRank ≤ M.eRk F := by
      rw [← hrk, ← eRk_insert_eq_add_one hecl]
      exact M.eRk_mono (insert_subset heF hHF)
    have hsp : M.Spanning F := (spanning_iff_eRk_le hF.subset_ground).mpr hrkF
    exact hFE.ne (by rw [← hF.closure, hsp.closure_eq])

/-- Natural-number rank characterization of hyperplanes: in a finite-rank matroid `M`, `H` is a
hyperplane if and only if `H` is a flat satisfying `M.rk H + 1 = M.rank`. -/
theorem isHyperplane_iff_rk_add_one_eq_rank [RankFinite M] {H : Set α} :
    M.IsHyperplane H ↔ M.IsFlat H ∧ M.rk H + 1 = M.rank := by
  rw [isHyperplane_iff_eRk_add_one_eq_eRank, ← M.cast_rank_eq,
    ← cast_rk_eq (RankFinite.isRkFinite H), ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]

/-- Non-vacuity witness for `Matroid.IsHyperplane` on any nontrivial carrier `α`. -/
theorem exists_isHyperplane [Nontrivial α] :
    ∃ (M : Matroid α) (H : Set α), M.Nonempty ∧ M.IsHyperplane H := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨freeOn {a, b}, {a}, ⟨⟨a, mem_insert a _⟩⟩, ?_⟩
  have : RankFinite (freeOn {a, b}) :=
    ⟨{a, b}, freeOn_isBase_iff.mpr rfl, (finite_singleton b).insert a⟩
  rw [isHyperplane_iff_eRk_add_one_eq_eRank]
  exact ⟨by rw [isFlat_iff_closure_eq, freeOn_closure_eq, inter_eq_self_of_subset_left (by simp)],
    by rw [eRk_freeOn (by simp), eRank_freeOn, encard_singleton, encard_pair hab,
      one_add_one_eq_two]⟩

/-- Non-tautology witness for `Matroid.IsHyperplane`: on any nontrivial carrier `α`, there exists a
nonempty matroid and a proper flat `F ⊂ M.E` that is not a hyperplane. -/
theorem exists_isFlat_ssubset_not_isHyperplane [Nontrivial α] :
    ∃ (M : Matroid α) (F : Set α), M.Nonempty ∧ M.IsFlat F ∧ F ⊂ M.E ∧ ¬ M.IsHyperplane F := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨freeOn {a, b}, ∅, ⟨⟨a, mem_insert a _⟩⟩, ?_, ?_, fun hH ↦ ?_⟩
  · rw [isFlat_iff_closure_eq, freeOn_closure_eq, empty_inter]
  · refine ssubset_iff_subset_ne.mpr ⟨empty_subset _, fun hEq ↦ ?_⟩
    have ha : a ∈ (freeOn {a, b}).E := mem_insert a _
    rw [← hEq] at ha
    exact notMem_empty a ha
  · have haFlat : (freeOn {a, b}).IsFlat {a} := by
      rw [isFlat_iff_closure_eq, freeOn_closure_eq, inter_eq_self_of_subset_left (by simp)]
    have haSS : ({a} : Set α) ⊂ (freeOn {a, b}).E := by
      refine ssubset_iff_subset_ne.mpr ⟨by simp, fun hEq ↦ hab ?_⟩
      have hb : b ∈ (freeOn {a, b}).E := mem_insert_of_mem a (mem_singleton b)
      rw [← hEq] at hb
      exact (mem_singleton_iff.mp hb).symm
    exact notMem_empty a (hH.2 ⟨haFlat, haSS⟩ (empty_subset _) rfl)

end IsHyperplane

/-! ### 4. Cyclic Core, Cyclic Sets, and the Cyclic-Flat Lattice -/

section CyclicCore
variable {α : Type*} {M : Matroid α}

/-- The cyclic core of a set `X` in `M` is the union of all `M`-circuits contained in `X`. -/
def cyclicCore (M : Matroid α) (X : Set α) : Set α := ⋃₀ {C | M.IsCircuit C ∧ C ⊆ X}

/-- Unfolding equation for `Matroid.cyclicCore`. -/
theorem cyclicCore_def (M : Matroid α) (X : Set α) :
    M.cyclicCore X = ⋃₀ {C | M.IsCircuit C ∧ C ⊆ X} := rfl

/-- Membership characterization of `M.cyclicCore X`: `e ∈ M.cyclicCore X` iff `e` lies in some
`M`-circuit contained in `X`. -/
@[simp, grind =] lemma mem_cyclicCore_iff {X : Set α} {e : α} :
    e ∈ M.cyclicCore X ↔ ∃ C, M.IsCircuit C ∧ C ⊆ X ∧ e ∈ C := by
  simp [cyclicCore, and_assoc]

/-- The cyclic core `M.cyclicCore X` is always contained in `X`. -/
lemma cyclicCore_subset (M : Matroid α) (X : Set α) : M.cyclicCore X ⊆ X :=
  sUnion_subset fun _ hC ↦ hC.2

/-- The cyclic core `M.cyclicCore X` is always contained in the ground set `M.E`. -/
lemma cyclicCore_subset_ground (M : Matroid α) (X : Set α) : M.cyclicCore X ⊆ M.E :=
  sUnion_subset fun _ hC ↦ hC.1.subset_ground

/-- Intersecting `X` with `M.E` does not change `M.cyclicCore X`. -/
@[simp] lemma cyclicCore_inter_ground (M : Matroid α) (X : Set α) :
    M.cyclicCore (X ∩ M.E) = M.cyclicCore X := Set.ext fun e ↦ by
  simp only [mem_cyclicCore_iff, subset_inter_iff]
  exact ⟨fun ⟨C, hC, ⟨hCX, _⟩, heC⟩ ↦ ⟨C, hC, hCX, heC⟩,
    fun ⟨C, hC, hCX, heC⟩ ↦ ⟨C, hC, ⟨hCX, hC.subset_ground⟩, heC⟩⟩

/-- The cyclic core operator `M.cyclicCore` is monotone with respect to inclusion. -/
@[gcongr] lemma cyclicCore_mono (M : Matroid α) : Monotone M.cyclicCore :=
  fun _ _ hXY _ ⟨C, ⟨hC, hCX⟩, heC⟩ ↦ ⟨C, ⟨hC, hCX.trans hXY⟩, heC⟩

/-- Idempotence of the cyclic core operator: `M.cyclicCore (M.cyclicCore X) = M.cyclicCore X`. -/
@[simp] lemma cyclicCore_idem (M : Matroid α) (X : Set α) :
    M.cyclicCore (M.cyclicCore X) = M.cyclicCore X :=
  Subset.antisymm (M.cyclicCore_subset _) fun _ ⟨C, ⟨hC, hCX⟩, heC⟩ ↦
    ⟨C, ⟨hC, fun _ hfC ↦ ⟨C, ⟨hC, hCX⟩, hfC⟩⟩, heC⟩

/-- **Dual Closure Identity for the Cyclic Core** (unconditional on `M : Matroid α`):
for every set `X : Set α`, `M.cyclicCore X = (X ∩ M.E) \ M✶.closure (M.E \ X)`. -/
theorem cyclicCore_eq_compl_dual_closure (M : Matroid α) (X : Set α) :
    M.cyclicCore X = (X ∩ M.E) \ M✶.closure (M.E \ X) := by
  ext e
  simp only [mem_cyclicCore_iff, mem_sdiff, mem_inter_iff]
  constructor
  · rintro ⟨C, hC, hCX, heC⟩
    refine ⟨⟨hCX heC, hC.subset_ground heC⟩, fun hecl ↦ ?_⟩
    obtain ⟨K, hKss, hK, heK⟩ :=
      exists_isCircuit_of_mem_closure hecl (fun h ↦ h.2 (hCX heC))
    have hsub : C ∩ K ⊆ {e} := fun x ⟨hxC, hxK⟩ ↦
      (hKss hxK).elim id fun hxEX ↦ False.elim (hxEX.2 (hCX hxC))
    exact hC.inter_isCocircuit_ne_singleton hK
      (Subset.antisymm hsub (singleton_subset_iff.mpr ⟨heC, heK⟩))
  · rintro ⟨⟨heX, heE⟩, hecl⟩
    have heG : e ∈ (M ＼ (M.E \ X)).E := ⟨heE, fun h ↦ h.2 heX⟩
    have hnCo : ¬ (M ＼ (M.E \ X)).IsColoop e := fun hCo ↦ by
      have hLoop : (M✶ ／ (M.E \ X)).IsLoop e := by rw [← dual_delete]; exact hCo.dual_isLoop
      exact hecl (contract_isLoop_iff_mem_closure.mp hLoop).1
    obtain ⟨C, hC, heC⟩ := exists_mem_isCircuit_of_not_isColoop heG hnCo
    rw [delete_isCircuit_iff] at hC
    exact ⟨C, hC.1, fun x hxC ↦
      by_contra fun hxX ↦ hC.2.ne_of_mem hxC ⟨hC.1.subset_ground hxC, hxX⟩ rfl, heC⟩

/-- A subset `X` of `M.E` is `IsCyclic` in `M` if every element of `X` belongs to an `M`-circuit
contained in `X`, i.e., `X ⊆ M.E` and `M.cyclicCore X = X`. -/
def IsCyclic (M : Matroid α) (X : Set α) : Prop :=
  X ⊆ M.E ∧ M.cyclicCore X = X

/-- Unfolding equivalence for `Matroid.IsCyclic`. -/
theorem isCyclic_def {X : Set α} : M.IsCyclic X ↔ X ⊆ M.E ∧ M.cyclicCore X = X := Iff.rfl

/-- Every cyclic set `X` of `M` is contained in the ground set `M.E`. -/
lemma IsCyclic.subset_ground {X : Set α} (hX : M.IsCyclic X) : X ⊆ M.E := hX.1

/-- A cyclic set `X` of `M` coincides with its cyclic core `M.cyclicCore X`. -/
lemma IsCyclic.cyclicCore_eq {X : Set α} (hX : M.IsCyclic X) : M.cyclicCore X = X := hX.2

/-- A set `X` is cyclic in `M` iff `X ⊆ M.E` and `X ⊆ M.cyclicCore X`. -/
lemma isCyclic_iff_subset_cyclicCore {X : Set α} :
    M.IsCyclic X ↔ X ⊆ M.E ∧ X ⊆ M.cyclicCore X :=
  and_congr_right fun _ ↦ ⟨fun h ↦ h.symm.subset, Subset.antisymm (M.cyclicCore_subset X)⟩

/-- **Cyclic Set–Dual Flat Complementation**: `X` is cyclic in `M` if and only if `X ⊆ M.E` and
`M.E \ X` is a flat of the dual matroid `M✶`. -/
theorem isCyclic_iff_compl_isFlat_dual {X : Set α} :
    M.IsCyclic X ↔ X ⊆ M.E ∧ M✶.IsFlat (M.E \ X) := by
  refine and_congr_right fun hXE ↦ ?_
  rw [cyclicCore_eq_compl_dual_closure, inter_eq_self_of_subset_left hXE, isFlat_iff_closure_eq]
  refine ⟨fun hEq ↦ Subset.antisymm (fun e hecl ↦ ?_)
      (M✶.subset_closure (M.E \ X) sdiff_subset),
    fun hcl ↦ by rw [hcl, sdiff_eq_left.mpr disjoint_sdiff_right]⟩
  refine ⟨M✶.closure_subset_ground _ hecl, fun heX ↦ ?_⟩
  have heMem : e ∈ X \ M✶.closure (M.E \ X) := hEq.symm ▸ heX
  exact heMem.2 hecl

/-- Dual version: `F` is a flat of `M` iff `F ⊆ M.E` and `M.E \ F` is cyclic in `M✶`. -/
theorem isFlat_iff_compl_isCyclic_dual {F : Set α} :
    M.IsFlat F ↔ F ⊆ M.E ∧ M✶.IsCyclic (M.E \ F) := by
  refine ⟨fun hF ↦ ⟨hF.subset_ground, ?_⟩, fun ⟨hFE, hCyc⟩ ↦ ?_⟩
  · rw [isCyclic_iff_compl_isFlat_dual, dual_dual, dual_ground,
      sdiff_sdiff_cancel_left hF.subset_ground]
    exact ⟨sdiff_subset, hF⟩
  · have h := (isCyclic_iff_compl_isFlat_dual.mp hCyc).2
    rwa [dual_dual, dual_ground, sdiff_sdiff_cancel_left hFE] at h

/-- The empty set is always cyclic in `M`. -/
@[simp] lemma isCyclic_empty (M : Matroid α) : M.IsCyclic ∅ := by
  rw [isCyclic_iff_compl_isFlat_dual, sdiff_empty, ← dual_ground]
  exact ⟨empty_subset _, M✶.ground_isFlat⟩

/-- The cyclic core of the empty set is empty. -/
@[simp] lemma cyclicCore_empty (M : Matroid α) : M.cyclicCore ∅ = ∅ :=
  M.isCyclic_empty.cyclicCore_eq

/-- The loop set `M.loops` is always cyclic in `M`. -/
@[simp] lemma isCyclic_loops (M : Matroid α) : M.IsCyclic M.loops :=
  ⟨M.loops_subset_ground, Subset.antisymm (M.cyclicCore_subset _) fun e he ↦
    mem_cyclicCore_iff.mpr ⟨{e}, IsLoop.isCircuit he, singleton_subset_iff.mpr he, rfl⟩⟩

/-- The cyclic core of `M.loops` equals `M.loops`. -/
@[simp] lemma cyclicCore_loops (M : Matroid α) : M.cyclicCore M.loops = M.loops :=
  M.isCyclic_loops.cyclicCore_eq

/-- The cyclic core `M.cyclicCore X` of any set `X` is cyclic in `M`. -/
@[simp] lemma isCyclic_cyclicCore (M : Matroid α) (X : Set α) : M.IsCyclic (M.cyclicCore X) :=
  ⟨M.cyclicCore_subset_ground X, M.cyclicCore_idem X⟩

/-- The cyclic core of the ground set `M.E` is `M.E \ M.coloops`. -/
@[simp] lemma cyclicCore_ground (M : Matroid α) : M.cyclicCore M.E = M.E \ M.coloops := by
  rw [cyclicCore_eq_compl_dual_closure, inter_self, Set.sdiff_self, closure_empty, dual_loops]

/-- Every circuit of `M` is a cyclic set of `M`. -/
lemma IsCircuit.isCyclic {C : Set α} (hC : M.IsCircuit C) : M.IsCyclic C :=
  ⟨hC.subset_ground, Subset.antisymm (M.cyclicCore_subset C) fun _ heC ↦
    mem_cyclicCore_iff.mpr ⟨C, hC, Subset.rfl, heC⟩⟩

/-- Arbitrary unions of cyclic sets of `M` are cyclic. -/
lemma IsCyclic.sUnion {S : Set (Set α)} (hS : ∀ X ∈ S, M.IsCyclic X) : M.IsCyclic (⋃₀ S) := by
  refine ⟨sUnion_subset fun X hX ↦ (hS X hX).subset_ground,
    Subset.antisymm (M.cyclicCore_subset _) fun e ⟨X, hXS, heX⟩ ↦ ?_⟩
  rw [← (hS X hXS).cyclicCore_eq] at heX
  exact M.cyclicCore_mono (subset_sUnion_of_mem hXS) heX

/-- Binary union of cyclic sets of `M` is cyclic. -/
lemma IsCyclic.union {X Y : Set α} (hX : M.IsCyclic X) (hY : M.IsCyclic Y) :
    M.IsCyclic (X ∪ Y) := by
  rw [← sUnion_pair X Y]
  exact IsCyclic.sUnion fun Z hZ ↦ by rcases hZ with rfl | rfl <;> assumption

/-- The matroid closure of any cyclic set of `M` is cyclic. -/
lemma IsCyclic.closure {X : Set α} (hX : M.IsCyclic X) : M.IsCyclic (M.closure X) := by
  refine ⟨M.closure_subset_ground X,
    Subset.antisymm (M.cyclicCore_subset _) fun e hecl ↦ ?_⟩
  by_cases heX : e ∈ X
  · rw [← hX.cyclicCore_eq] at heX
    exact M.cyclicCore_mono (M.subset_closure X hX.subset_ground) heX
  · obtain ⟨C, hCss, hC, heC⟩ := exists_isCircuit_of_mem_closure hecl heX
    exact mem_cyclicCore_iff.mpr
      ⟨C, hC, hCss.trans (insert_subset hecl (M.subset_closure X hX.subset_ground)), heC⟩

/-- Dual property: the cyclic core of any flat of `M` is again a flat of `M`. -/
lemma IsFlat.cyclicCore {F : Set α} (hF : M.IsFlat F) : M.IsFlat (M.cyclicCore F) := by
  have hCyc : M.IsCyclic (M.cyclicCore F) := M.isCyclic_cyclicCore F
  have hcl : M.closure (M.cyclicCore F) ⊆ F :=
    (M.closure_subset_closure (M.cyclicCore_subset F)).trans_eq hF.closure
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm ?_ (M.subset_closure _ (M.cyclicCore_subset_ground F))
  rw [← hCyc.closure.cyclicCore_eq]
  exact M.cyclicCore_mono hcl

/-- A cyclic flat of `M` is a subset `Z` that is simultaneously a flat and a cyclic set of `M`. -/
def IsCyclicFlat (M : Matroid α) (Z : Set α) : Prop := M.IsFlat Z ∧ M.IsCyclic Z

/-- Unfolding equivalence for `Matroid.IsCyclicFlat`. -/
theorem isCyclicFlat_def {Z : Set α} : M.IsCyclicFlat Z ↔ M.IsFlat Z ∧ M.IsCyclic Z := Iff.rfl

/-- Every cyclic flat of `M` is a flat of `M`. -/
lemma IsCyclicFlat.isFlat {Z : Set α} (hZ : M.IsCyclicFlat Z) : M.IsFlat Z := hZ.1

/-- Every cyclic flat of `M` is a cyclic set of `M`. -/
lemma IsCyclicFlat.isCyclic {Z : Set α} (hZ : M.IsCyclicFlat Z) : M.IsCyclic Z := hZ.2

/-- Every cyclic flat of `M` is contained in the ground set `M.E`. -/
lemma IsCyclicFlat.subset_ground {Z : Set α} (hZ : M.IsCyclicFlat Z) : Z ⊆ M.E :=
  hZ.1.subset_ground

/-- **Cyclic Flat Duality**: `Z` is a cyclic flat of `M` if and only if `Z ⊆ M.E` and `M.E \ Z` is
a cyclic flat of the dual matroid `M✶`. -/
theorem isCyclicFlat_iff_compl_isCyclicFlat_dual {Z : Set α} :
    M.IsCyclicFlat Z ↔ Z ⊆ M.E ∧ M✶.IsCyclicFlat (M.E \ Z) where
  mp := fun ⟨hFlat, hCyc⟩ ↦
    ⟨hFlat.subset_ground, (isCyclic_iff_compl_isFlat_dual.mp hCyc).2, by
      rw [isCyclic_iff_compl_isFlat_dual, dual_dual, dual_ground,
        sdiff_sdiff_cancel_left hFlat.subset_ground]
      exact ⟨sdiff_subset, hFlat⟩⟩
  mpr := fun ⟨hZE, hFlatD, hCycD⟩ ↦
    ⟨by
        have h := (isCyclic_iff_compl_isFlat_dual.mp hCycD).2
        rwa [dual_dual, dual_ground, sdiff_sdiff_cancel_left hZE] at h,
      isCyclic_iff_compl_isFlat_dual.mpr ⟨hZE, hFlatD⟩⟩

/-- The loop set `M.loops` is always the minimum cyclic flat of `M`. -/
@[simp] lemma isCyclicFlat_loops (M : Matroid α) : M.IsCyclicFlat M.loops :=
  ⟨M.isFlat_closure ∅, M.isCyclic_loops⟩

/-- The coloop-deleted ground set `M.E \ M.coloops` is always the maximum cyclic flat of `M`. -/
@[simp] lemma isCyclicFlat_sdiff_coloops (M : Matroid α) : M.IsCyclicFlat (M.E \ M.coloops) := by
  rw [isCyclicFlat_iff_compl_isCyclicFlat_dual, sdiff_sdiff_cancel_left M.coloops_subset_ground,
    ← dual_loops]
  exact ⟨sdiff_subset, M✶.isCyclicFlat_loops⟩

/-- Non-vacuity witness for nonempty `Matroid.IsCyclic` and `Matroid.IsCyclicFlat`: on any
nontrivial carrier `α`, there exists a nonempty loopless matroid with a nonempty cyclic flat. -/
theorem exists_nonempty_isCyclicFlat [Nontrivial α] :
    ∃ (M : Matroid α) (Z : Set α), M.Nonempty ∧ M.Loopless ∧ Z.Nonempty ∧ M.IsCyclicFlat Z := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let N : Matroid α := ((freeOn {a}).comap fun _ ↦ a) ↾ {a, b}
  have : N.Loopless := parallelPair_loopless a b
  have hCirc : N.IsCircuit {a, b} := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, Subset.rfl⟩, fun x hx ↦ ?_⟩
    · rw [restrict_indep_iff, comap_indep_iff] at hind
      exact hab (hind.1.2 (mem_insert a _) (mem_insert_of_mem a (mem_singleton b)) rfl)
    · rcases mem_insert_iff.mp hx with hxa | hxb
      · rw [hxa, pair_sdiff_left hab]
        exact (N.isNonloop_of_loopless (mem_insert_of_mem a (mem_singleton b))).indep
      · rw [mem_singleton_iff.mp hxb, pair_sdiff_right hab]
        exact (N.isNonloop_of_loopless (mem_insert a _)).indep
  exact ⟨N, {a, b}, ⟨⟨a, mem_insert a _⟩⟩, inferInstance, ⟨a, mem_insert a _⟩,
    N.ground_isFlat, hCirc.isCyclic⟩

/-- Non-tautology witness for `Matroid.IsCyclic` and `Matroid.IsCyclicFlat`: on any nontrivial
carrier `α`, there exists a nonempty flat `F` of a nonempty matroid that is not cyclic, as well as
a nonempty cyclic set that is not a cyclic flat. -/
theorem exists_not_isCyclic_and_not_isCyclicFlat [Nontrivial α] :
    (∃ (M : Matroid α) (F : Set α),
      M.Nonempty ∧ F.Nonempty ∧ M.IsFlat F ∧ ¬ M.IsCyclic F) ∧
    (∃ (M : Matroid α) (X : Set α),
      M.Nonempty ∧ X.Nonempty ∧ M.IsCyclic X ∧ ¬ M.IsCyclicFlat X) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨⟨freeOn {a, b}, {a}, ⟨⟨a, mem_insert a _⟩⟩,
      singleton_nonempty a, ?_, fun hCyc ↦ ?_⟩,
    ⟨loopyOn {a, b}, {a}, ⟨⟨a, mem_insert a _⟩⟩,
      singleton_nonempty a, ?_, fun hCF ↦ ?_⟩⟩
  · rw [isFlat_iff_closure_eq, freeOn_closure_eq, inter_eq_self_of_subset_left (by simp)]
  · obtain ⟨C, hC, hCa, _⟩ :=
      mem_cyclicCore_iff.mp (hCyc.cyclicCore_eq.symm ▸ mem_singleton a)
    exact hC.not_indep (freeOn_indep (hCa.trans (by simp)))
  · refine ⟨by simp, Subset.antisymm ((loopyOn {a, b}).cyclicCore_subset {a}) fun x hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx]
    exact mem_cyclicCore_iff.mpr
      ⟨{a}, (loopyOn_isLoop_iff.mpr (mem_insert a _)).isCircuit, Subset.rfl, rfl⟩
  · have hcl : (loopyOn {a, b}).closure {a} = {a} := hCF.isFlat.closure
    rw [loopyOn_closure_eq] at hcl
    have hb : b ∈ ({a, b} : Set α) := mem_insert_of_mem a (mem_singleton b)
    rw [hcl] at hb
    exact hab (mem_singleton_iff.mp hb).symm

end CyclicCore

/-! ### Bundled Cyclic Flats and Sims–Welsh–Brylawski Duality -/

/-- A bundled cyclic flat of a matroid `M`. -/
structure CyclicFlat {α : Type*} (M : Matroid α) where
  /-- The underlying subset of `M.E`. -/
  carrier : Set α
  /-- Proof that `carrier` is a cyclic flat of `M`. -/
  isCyclicFlat : M.IsCyclicFlat carrier

namespace CyclicFlat
section LatticeAndDuality
variable {α : Type*}

/-- `SetLike` structure on `M.CyclicFlat` by inclusion in `Set α`. -/
instance instSetLike {M : Matroid α} : SetLike M.CyclicFlat α where
  coe := CyclicFlat.carrier
  coe_injective Z₁ Z₂ h := by cases Z₁; cases Z₂; congr

/-- Partial order on `M.CyclicFlat` ordered by set inclusion. -/
instance instPartialOrder {M : Matroid α} : PartialOrder M.CyclicFlat := .ofSetLike M.CyclicFlat

/-- Membership in `Z.carrier` agrees with `SetLike` membership in `(Z : Set α)`. -/
@[simp, grind =] lemma mem_carrier {M : Matroid α} {Z : M.CyclicFlat} {e : α} :
    e ∈ Z.carrier ↔ e ∈ (Z : Set α) := Iff.rfl

/-- Coercing `⟨Z, hZ⟩ : M.CyclicFlat` to `Set α` yields `Z`. -/
@[simp, norm_cast] lemma coe_mk {M : Matroid α} (Z : Set α) (hZ : M.IsCyclicFlat Z) :
    ((⟨Z, hZ⟩ : M.CyclicFlat) : Set α) = Z := rfl

/-- Membership in a constructed bundled cyclic flat `⟨Z, hZ⟩` reduces to membership in `Z`. -/
@[simp, grind =] lemma mem_mk {M : Matroid α} {Z : Set α} {hZ : M.IsCyclicFlat Z} {e : α} :
    e ∈ (⟨Z, hZ⟩ : M.CyclicFlat) ↔ e ∈ Z := Iff.rfl

/-- Extensionality for bundled cyclic flats of `M`. -/
@[ext] theorem ext {M : Matroid α} {Z₁ Z₂ : M.CyclicFlat} (h : ∀ e, e ∈ Z₁ ↔ e ∈ Z₂) : Z₁ = Z₂ :=
  SetLike.ext h

/-- The underlying set of a bundled cyclic flat `Z : M.CyclicFlat` is a flat of `M`. -/
lemma isFlat {M : Matroid α} (Z : M.CyclicFlat) : M.IsFlat (Z : Set α) := Z.isCyclicFlat.isFlat

/-- The underlying set of a bundled cyclic flat `Z : M.CyclicFlat` is cyclic in `M`. -/
lemma isCyclic {M : Matroid α} (Z : M.CyclicFlat) : M.IsCyclic (Z : Set α) :=
  Z.isCyclicFlat.isCyclic

/-- Every bundled cyclic flat `Z : M.CyclicFlat` is contained in the ground set `M.E`. -/
lemma subset_ground {M : Matroid α} (Z : M.CyclicFlat) : (Z : Set α) ⊆ M.E :=
  Z.isCyclicFlat.subset_ground

/-- Every bundled cyclic flat is fixed by `M.closure`. -/
@[simp] lemma closure_coe {M : Matroid α} (Z : M.CyclicFlat) : M.closure (Z : Set α) = Z :=
  Z.isFlat.closure

/-- Every bundled cyclic flat is fixed by `M.cyclicCore`. -/
@[simp] lemma cyclicCore_coe {M : Matroid α} (Z : M.CyclicFlat) : M.cyclicCore (Z : Set α) = Z :=
  Z.isCyclic.cyclicCore_eq

/-- Every bundled cyclic flat `Z : M.CyclicFlat` is contained in `M.E \ M.coloops`. -/
lemma subset_sdiff_coloops {M : Matroid α} (Z : M.CyclicFlat) :
    (Z : Set α) ⊆ M.E \ M.coloops := by
  refine subset_sdiff.mpr ⟨Z.subset_ground, disjoint_left.mpr fun e heZ heCo ↦ ?_⟩
  rw [← Z.cyclicCore_coe, mem_cyclicCore_iff] at heZ
  obtain ⟨C, hC, _, heC⟩ := heZ
  exact IsColoop.notMem_isCircuit heCo hC heC

/-- Complete lattice structure on `M.CyclicFlat`: `⊥` is `M.loops`, `⊤` is `M.E \ M.coloops`,
`Z₁ ⊔ Z₂` has carrier `M.closure (Z₁ ∪ Z₂)`, and `Z₁ ⊓ Z₂` has carrier
`M.cyclicCore (Z₁ ∩ Z₂)`. -/
instance instCompleteLattice {M : Matroid α} : CompleteLattice M.CyclicFlat where
  sup Z₁ Z₂ := ⟨M.closure ((Z₁ : Set α) ∪ Z₂),
    ⟨M.isFlat_closure _, (Z₁.isCyclic.union Z₂.isCyclic).closure⟩⟩
  le_sup_left Z₁ Z₂ := subset_union_left.trans
    (M.subset_closure _ (union_subset Z₁.subset_ground Z₂.subset_ground))
  le_sup_right Z₁ Z₂ := subset_union_right.trans
    (M.subset_closure _ (union_subset Z₁.subset_ground Z₂.subset_ground))
  sup_le _ _ Z₃ h₁ h₂ := by
    change M.closure _ ⊆ (Z₃ : Set α)
    rw [← Z₃.closure_coe]
    exact M.closure_subset_closure (union_subset h₁ h₂)
  inf Z₁ Z₂ := ⟨M.cyclicCore ((Z₁ : Set α) ∩ Z₂),
    ⟨(Z₁.isFlat.inter Z₂.isFlat).cyclicCore, M.isCyclic_cyclicCore _⟩⟩
  inf_le_left _ _ := (M.cyclicCore_subset _).trans inter_subset_left
  inf_le_right _ _ := (M.cyclicCore_subset _).trans inter_subset_right
  le_inf Z₀ _ _ h₁ h₂ := by
    change (Z₀ : Set α) ⊆ M.cyclicCore _
    rw [← Z₀.cyclicCore_coe]
    exact M.cyclicCore_mono (subset_inter h₁ h₂)
  sSup S := ⟨M.closure (⋃₀ (SetLike.coe '' S)),
    ⟨M.isFlat_closure _,
      (IsCyclic.sUnion (by rintro _ ⟨Z, _, rfl⟩; exact Z.isCyclic)).closure⟩⟩
  isLUB_sSup _ :=
    ⟨fun _ hZ ↦ (subset_sUnion_of_mem (mem_image_of_mem SetLike.coe hZ)).trans
        (M.subset_closure _ (sUnion_subset (by rintro _ ⟨W, _, rfl⟩; exact W.subset_ground))),
      fun W hW ↦ by
        change M.closure _ ⊆ (W : Set α)
        rw [← W.closure_coe]
        exact M.closure_subset_closure
          (sUnion_subset (by rintro _ ⟨_, hZ, rfl⟩; exact hW hZ))⟩
  sInf S := ⟨M.cyclicCore (M.E ∩ ⋂ Z ∈ S, (Z : Set α)),
    ⟨(IsFlat.biInter fun Z _ ↦ Z.isFlat).cyclicCore, M.isCyclic_cyclicCore _⟩⟩
  isGLB_sInf _ :=
    ⟨fun _ hZ ↦ (M.cyclicCore_subset _).trans
        (inter_subset_right.trans (biInter_subset_of_mem hZ)),
      fun W hW ↦ by
        change (W : Set α) ⊆ M.cyclicCore _
        rw [← W.cyclicCore_coe]
        exact M.cyclicCore_mono
          (subset_inter W.subset_ground (subset_iInter₂ fun _ hZ ↦ hW hZ))⟩
  top := ⟨M.E \ M.coloops, M.isCyclicFlat_sdiff_coloops⟩
  le_top Z := Z.subset_sdiff_coloops
  bot := ⟨M.loops, M.isCyclicFlat_loops⟩
  bot_le Z := Z.isFlat.loops_subset

/-- Inhabited instance on `M.CyclicFlat` with default element `⊥` (`M.loops`). -/
instance instInhabited {M : Matroid α} : Inhabited M.CyclicFlat := ⟨⊥⟩

/-- The underlying set of `⊥ : M.CyclicFlat` is `M.loops`. -/
@[simp, norm_cast] lemma coe_bot {M : Matroid α} : ((⊥ : M.CyclicFlat) : Set α) = M.loops := rfl

/-- The underlying set of `⊤ : M.CyclicFlat` is `M.E \ M.coloops`. -/
@[simp, norm_cast] lemma coe_top {M : Matroid α} :
    ((⊤ : M.CyclicFlat) : Set α) = M.E \ M.coloops := rfl

/-- The underlying set of `Z₁ ⊔ Z₂` in `M.CyclicFlat` is `M.closure ((Z₁ : Set α) ∪ Z₂)`. -/
@[simp, norm_cast] lemma coe_sup {M : Matroid α} (Z₁ Z₂ : M.CyclicFlat) :
    ((Z₁ ⊔ Z₂ : M.CyclicFlat) : Set α) = M.closure ((Z₁ : Set α) ∪ Z₂) := rfl

/-- The underlying set of `Z₁ ⊓ Z₂` in `M.CyclicFlat` is `M.cyclicCore ((Z₁ : Set α) ∩ Z₂)`. -/
@[simp, norm_cast] lemma coe_inf {M : Matroid α} (Z₁ Z₂ : M.CyclicFlat) :
    ((Z₁ ⊓ Z₂ : M.CyclicFlat) : Set α) = M.cyclicCore ((Z₁ : Set α) ∩ Z₂) := rfl

/-- The underlying set of `sSup S` in `M.CyclicFlat` is `M.closure (⋃₀ (SetLike.coe '' S))`. -/
@[simp, norm_cast] lemma coe_sSup {M : Matroid α} (S : Set M.CyclicFlat) :
    ((sSup S : M.CyclicFlat) : Set α) = M.closure (⋃₀ (SetLike.coe '' S)) := rfl

/-- The underlying set of `sInf S` in `M.CyclicFlat` is
`M.cyclicCore (M.E ∩ ⋂ Z ∈ S, (Z : Set α))`. -/
@[simp, norm_cast] lemma coe_sInf {M : Matroid α} (S : Set M.CyclicFlat) :
    ((sInf S : M.CyclicFlat) : Set α) = M.cyclicCore (M.E ∩ ⋂ Z ∈ S, (Z : Set α)) := rfl

/-- **Sims–Welsh–Brylawski Duality**: complementation `Z ↦ M.E \ Z` induces an order
isomorphism between the cyclic-flat lattice `M.CyclicFlat` and the order dual
`(M✶.CyclicFlat)ᵒᵈ` of the cyclic-flat lattice of `M✶`. -/
def dualOrderIso (M : Matroid α) : M.CyclicFlat ≃o (M✶.CyclicFlat)ᵒᵈ where
  toFun Z := OrderDual.toDual
    ⟨M.E \ Z, (isCyclicFlat_iff_compl_isCyclicFlat_dual.mp Z.isCyclicFlat).2⟩
  invFun Z :=
    ⟨M.E \ (OrderDual.ofDual Z : M✶.CyclicFlat).carrier, by
      have hsub : (OrderDual.ofDual Z : M✶.CyclicFlat).carrier ⊆ M.E :=
        (OrderDual.ofDual Z : M✶.CyclicFlat).subset_ground
      rw [isCyclicFlat_iff_compl_isCyclicFlat_dual, sdiff_sdiff_cancel_left hsub]
      exact ⟨sdiff_subset, (OrderDual.ofDual Z : M✶.CyclicFlat).isCyclicFlat⟩⟩
  left_inv Z := SetLike.coe_injective (sdiff_sdiff_cancel_left Z.subset_ground)
  right_inv Z := OrderDual.ofDual.injective <| SetLike.coe_injective <|
    sdiff_sdiff_cancel_left (OrderDual.ofDual Z : M✶.CyclicFlat).subset_ground
  map_rel_iff' {Z₁ Z₂} := by
    change M.E \ (Z₂ : Set α) ⊆ M.E \ Z₁ ↔ (Z₁ : Set α) ⊆ Z₂
    refine ⟨fun h e he₁ ↦ ?_, sdiff_subset_sdiff_right⟩
    exact by_contra fun he₂ ↦ (h ⟨Z₁.subset_ground he₁, he₂⟩).2 he₁

/-- Unfolding equation for `Matroid.CyclicFlat.dualOrderIso`. -/
theorem dualOrderIso_def (M : Matroid α) (Z : M.CyclicFlat) :
    dualOrderIso M Z = OrderDual.toDual
      (⟨M.E \ Z, (isCyclicFlat_iff_compl_isCyclicFlat_dual.mp Z.isCyclicFlat).2⟩ :
        M✶.CyclicFlat) := rfl

/-- The underlying set of `OrderDual.ofDual (dualOrderIso M Z)` is `M.E \ Z`. -/
@[simp] lemma coe_ofDual_dualOrderIso_apply {M : Matroid α} (Z : M.CyclicFlat) :
    ((OrderDual.ofDual (dualOrderIso M Z) : M✶.CyclicFlat) : Set α) = M.E \ Z := rfl

/-- The underlying set of `(dualOrderIso M).symm Z` is the ground-set complement of `Z`. -/
@[simp] lemma coe_dualOrderIso_symm_apply {M : Matroid α} (Z : (M✶.CyclicFlat)ᵒᵈ) :
    (((dualOrderIso M).symm Z : M.CyclicFlat) : Set α) =
      M.E \ ((OrderDual.ofDual Z : M✶.CyclicFlat) : Set α) := rfl

/-- Intersecting a bundled cyclic flat on the right with `M.E` leaves it unchanged. -/
@[simp] lemma inter_ground_coe {M : Matroid α} (Z : M.CyclicFlat) : (Z : Set α) ∩ M.E = Z :=
  inter_eq_self_of_subset_left Z.subset_ground

/-- Intersecting `M.E` with a bundled cyclic flat leaves it unchanged. -/
@[simp] lemma ground_inter_coe {M : Matroid α} (Z : M.CyclicFlat) : M.E ∩ (Z : Set α) = Z :=
  inter_eq_self_of_subset_right Z.subset_ground

end LatticeAndDuality
end CyclicFlat
end Matroid
