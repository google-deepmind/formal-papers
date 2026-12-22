module

public import Mathlib.GroupTheory.Presentation

import TauCeti.GroupTheory.Presentation.Tietze
import TauCeti.GroupTheory.PresentedGroup

/-!
# Elementary Tietze Moves and Tietze's Theorem

Let $G = \langle \alpha \mid R \rangle$ be a presented group. Two presentations are related by
elementary Tietze moves when one passes between them by reindexing generators, adjoining or
removing redundant consequence relators ($w \in \langle\!\langle R \rangle\!\rangle$), or adjoining
or eliminating auxiliary generators equipped with explicit defining words $b = w_b$ in the
retained generators.

This module develops consequence and generator Tietze moves on `PresentedGroup` and Mathlib's
`Group.Presentation`, defines the universe-polymorphic finite Tietze equivalence relation
`PresentedGroup.IsFiniteTietzeEquiv`, and proves **Tietze's Theorem (1908)**: two finite
presentations define isomorphic groups if and only if they are related by a finite sequence of
elementary Tietze transformations.

## Main declarations

* `PresentedGroup.normalClosure_union_eq_left_iff`, `PresentedGroup.adjoinConsequences`,
  `PresentedGroup.adjoinConsequence`, `Group.Presentation.replaceRelators`,
  `Group.Presentation.adjoinConsequences`: consequence moves ($\mathrm{T}_1 / \mathrm{T}_1^{-1}$).
* `Group.Presentation.adjoinGenerators`, `Group.Presentation.ofGeneratorWords`: auxiliary generator
  introduction ($\mathrm{T}_2$) and word-dictionary change of generators on `Group.Presentation`.
* `PresentedGroup.IsFiniteTietzeEquiv`, `PresentedGroup.IsFiniteTietzeEquiv.finite_iff`,
  `PresentedGroup.IsFiniteTietzeEquiv.finite_relators_iff`,
  `PresentedGroup.IsFiniteTietzeEquiv.nonempty_mulEquiv`,
  `PresentedGroup.isFiniteTietzeEquiv_of_mulEquiv`,
  `PresentedGroup.isFiniteTietzeEquiv_iff_nonempty_mulEquiv`: finite Tietze equivalence, invariance
  of alphabet/relator finiteness, and Tietze's completeness theorem (1908).

## References

* Marc Lackenby, *Every finite group admits a just finite presentation*, arXiv:2605.10402 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe u

private lemma leftInverse_lift_sumElim_map_inl {α β : Type*} (w : β → FreeGroup α) :
    Function.LeftInverse (FreeGroup.lift (Sum.elim FreeGroup.of w)) (FreeGroup.map Sum.inl) :=
  fun x ↦ DFunLike.congr_fun
    (FreeGroup.ext_hom
      ((FreeGroup.lift (Sum.elim FreeGroup.of w)).comp (FreeGroup.map Sum.inl))
      (MonoidHom.id _) fun _ ↦ by simp) x

private lemma lift_sumElim_image_map_inl {α β : Type*} (w : β → FreeGroup α)
    (R : Set (FreeGroup α)) :
    FreeGroup.lift (Sum.elim FreeGroup.of w) '' (FreeGroup.map Sum.inl '' R) = R := by
  rw [← Set.image_comp, (leftInverse_lift_sumElim_map_inl w).comp_eq_id, Set.image_id]

namespace PresentedGroup

/-- Adjoining a set `S` of words to `R` leaves the normal closure unchanged if and only if every
word of `S` already maps to `1` in `PresentedGroup R`. -/
theorem normalClosure_union_eq_left_iff {α : Type*} {R S : Set (FreeGroup α)} :
    Subgroup.normalClosure (R ∪ S) = Subgroup.normalClosure R ↔ ∀ s ∈ S, mk R s = 1 := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ le_antisymm (Subgroup.normalClosure_le_normal ?_)
    (Subgroup.normalClosure_mono Set.subset_union_left)⟩
  · rw [mk_eq_one_iff, ← h]
    exact Subgroup.subset_normalClosure (Or.inr hs)
  · rintro x (hx | hs)
    · exact Subgroup.subset_normalClosure hx
    · exact mk_eq_one_iff.mp (h x hs)

/-- **Tietze Consequence Move ($\mathrm{T}_1 / \mathrm{T}_1^{-1}$)**: adjoining relators `S` that
already vanish in `PresentedGroup R` yields a canonically isomorphic presented group. -/
def adjoinConsequences {α : Type*} {R S : Set (FreeGroup α)} (hS : ∀ s ∈ S, mk R s = 1) :
    PresentedGroup R ≃* PresentedGroup (R ∪ S) :=
  equivOfNormalClosureEq (normalClosure_union_eq_left_iff.mpr hS).symm

/-- `PresentedGroup.adjoinConsequences` sends the class `mk R w` to `mk (R ∪ S) w`. -/
@[simp, grind =]
theorem adjoinConsequences_mk {α : Type*} {R S : Set (FreeGroup α)}
    (hS : ∀ s ∈ S, mk R s = 1) (w : FreeGroup α) :
    adjoinConsequences hS (mk R w) = mk (R ∪ S) w := by
  rw [adjoinConsequences, equivOfNormalClosureEq_mk]

/-- `PresentedGroup.adjoinConsequences` preserves each generator `of a`. -/
@[simp, grind =]
theorem adjoinConsequences_of {α : Type*} {R S : Set (FreeGroup α)}
    (hS : ∀ s ∈ S, mk R s = 1) (a : α) :
    adjoinConsequences hS (of a) = of a :=
  adjoinConsequences_mk hS (FreeGroup.of a)

/-- The inverse of `PresentedGroup.adjoinConsequences` sends `mk (R ∪ S) w` to `mk R w`. -/
@[simp, grind =]
theorem adjoinConsequences_symm_mk {α : Type*} {R S : Set (FreeGroup α)}
    (hS : ∀ s ∈ S, mk R s = 1) (w : FreeGroup α) :
    (adjoinConsequences hS).symm (mk (R ∪ S) w) = mk R w := by
  rw [adjoinConsequences, equivOfNormalClosureEq_symm_mk]

/-- The inverse of `PresentedGroup.adjoinConsequences` preserves each generator `of a`. -/
@[simp, grind =]
theorem adjoinConsequences_symm_of {α : Type*} {R S : Set (FreeGroup α)}
    (hS : ∀ s ∈ S, mk R s = 1) (a : α) :
    (adjoinConsequences hS).symm (of a) = of a :=
  adjoinConsequences_symm_mk hS (FreeGroup.of a)

/-- Adjoining a single consequence relator `w` with `mk R w = 1` yields a canonically isomorphic
presented group `PresentedGroup (insert w R)`. -/
def adjoinConsequence {α : Type*} {R : Set (FreeGroup α)} {w : FreeGroup α}
    (hw : mk R w = 1) : PresentedGroup R ≃* PresentedGroup (insert w R) :=
  equivOfNormalClosureEq <| by
    rw [← Set.union_singleton]
    exact (normalClosure_union_eq_left_iff.mpr fun s hs ↦ by rwa [Set.mem_singleton_iff.mp hs]).symm

/-- `PresentedGroup.adjoinConsequence` sends `mk R x` to `mk (insert w R) x`. -/
@[simp, grind =]
theorem adjoinConsequence_mk {α : Type*} {R : Set (FreeGroup α)} {w : FreeGroup α}
    (hw : mk R w = 1) (x : FreeGroup α) :
    adjoinConsequence hw (mk R x) = mk (insert w R) x := by
  rw [adjoinConsequence, equivOfNormalClosureEq_mk]

/-- `PresentedGroup.adjoinConsequence` preserves each generator `of a`. -/
@[simp, grind =]
theorem adjoinConsequence_of {α : Type*} {R : Set (FreeGroup α)} {w : FreeGroup α}
    (hw : mk R w = 1) (a : α) :
    adjoinConsequence hw (of a) = of a :=
  adjoinConsequence_mk hw (FreeGroup.of a)

/-- The inverse of `PresentedGroup.adjoinConsequence` sends `mk (insert w R) x` to `mk R x`. -/
@[simp, grind =]
theorem adjoinConsequence_symm_mk {α : Type*} {R : Set (FreeGroup α)} {w : FreeGroup α}
    (hw : mk R w = 1) (x : FreeGroup α) :
    (adjoinConsequence hw).symm (mk (insert w R) x) = mk R x := by
  rw [adjoinConsequence, equivOfNormalClosureEq_symm_mk]

/-- The inverse of `PresentedGroup.adjoinConsequence` preserves each generator `of a`. -/
@[simp, grind =]
theorem adjoinConsequence_symm_of {α : Type*} {R : Set (FreeGroup α)} {w : FreeGroup α}
    (hw : mk R w = 1) (a : α) :
    (adjoinConsequence hw).symm (of a) = of a :=
  adjoinConsequence_symm_mk hw (FreeGroup.of a)

end PresentedGroup

namespace Group.Presentation

section Moves

variable {G ι α β : Type*} [Group G]

/-- Replace the relator set of a presentation `P` by any set `S` having the same normal closure in
the ambient free group. -/
def replaceRelators (P : Presentation G ι) {S : Set (FreeGroup ι)}
    (hS : Subgroup.normalClosure S = Subgroup.normalClosure P.rel) : Presentation G ι where
  toGenerators := P.toGenerators
  rel := S
  lift_ker_eq_normalClosure := P.ker_lift.trans hS.symm

/-- `Group.Presentation.replaceRelators` preserves the generator map `P.val`. -/
@[simp, grind =]
theorem replaceRelators_val (P : Presentation G ι) {S : Set (FreeGroup ι)}
    (hS : Subgroup.normalClosure S = Subgroup.normalClosure P.rel) :
    (P.replaceRelators hS).val = P.val := by rw [replaceRelators]

/-- The relator set of `P.replaceRelators hS` is `S`. -/
@[simp, grind =]
theorem replaceRelators_rel (P : Presentation G ι) {S : Set (FreeGroup ι)}
    (hS : Subgroup.normalClosure S = Subgroup.normalClosure P.rel) :
    (P.replaceRelators hS).rel = S := by rw [replaceRelators]

/-- Adjoin a set `S` of consequence relators (`P.lift s = 1` for all `s ∈ S`) to a presentation `P`
of `G`. -/
def adjoinConsequences (P : Presentation G ι) (S : Set (FreeGroup ι))
    (hS : ∀ s ∈ S, P.lift s = 1) : Presentation G ι :=
  P.replaceRelators <| PresentedGroup.normalClosure_union_eq_left_iff.mpr fun s hs ↦ by
    rw [PresentedGroup.mk_eq_one_iff, ← P.ker_lift, MonoidHom.mem_ker]; exact hS s hs

/-- `Group.Presentation.adjoinConsequences` preserves the generator map `P.val`. -/
@[simp, grind =]
theorem adjoinConsequences_val (P : Presentation G ι) (S : Set (FreeGroup ι))
    (hS : ∀ s ∈ S, P.lift s = 1) :
    (P.adjoinConsequences S hS).val = P.val := by rw [adjoinConsequences, replaceRelators_val]

/-- The relator set of `P.adjoinConsequences S hS` is `P.rel ∪ S`. -/
@[simp, grind =]
theorem adjoinConsequences_rel (P : Presentation G ι) (S : Set (FreeGroup ι))
    (hS : ∀ s ∈ S, P.lift s = 1) :
    (P.adjoinConsequences S hS).rel = P.rel ∪ S := by rw [adjoinConsequences, replaceRelators_rel]

/-- **Tietze Generator Move ($\mathrm{T}_2$)** on `Group.Presentation`: adjoin auxiliary generators
`b : β` interpreted as `P.lift (w b)` together with their defining relators
`inr b * (map inl (w b))⁻¹`. -/
noncomputable def adjoinGenerators (P : Presentation G α) (w : β → FreeGroup α) :
    Presentation G (α ⊕ β) :=
  let R' := Set.range (fun b ↦ FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (w b))⁻¹) ∪
    FreeGroup.map Sum.inl '' P.rel
  let e : PresentedGroup R' ≃* G :=
    ((PresentedGroup.eliminateGenerators w (FreeGroup.map Sum.inl '' P.rel)).trans
      (PresentedGroup.equivOfNormalClosureEq
        (congrArg Subgroup.normalClosure (lift_sumElim_image_map_inl w P.rel)))).trans
      P.presentedGroupEquiv
  have hval : Sum.elim P.val (fun b ↦ P.lift (w b)) =
      ⇑(e : PresentedGroup R' →* G) ∘ PresentedGroup.of := by
    funext x
    cases x with
    | inl a =>
      change P.val a = e (PresentedGroup.of (Sum.inl a))
      simp only [e, R', MulEquiv.trans_apply, PresentedGroup.eliminateGenerators_of_inl]
      change P.val a = P.presentedGroupEquiv
        (PresentedGroup.equivOfNormalClosureEq _ (PresentedGroup.mk _ (FreeGroup.of a)))
      rw [PresentedGroup.equivOfNormalClosureEq_mk]
      exact FreeGroup.lift_apply_of.symm
    | inr b =>
      change P.lift (w b) = e (PresentedGroup.of (Sum.inr b))
      simp only [e, R', MulEquiv.trans_apply, PresentedGroup.eliminateGenerators_of_inr,
        PresentedGroup.equivOfNormalClosureEq_mk]; rfl
  { val := Sum.elim P.val (fun b ↦ P.lift (w b))
    closure_eq_top := by
      rw [hval, Set.range_comp, ← MonoidHom.map_closure (e : PresentedGroup R' →* G),
        PresentedGroup.closure_range_of, Subgroup.map_top_of_surjective _ e.surjective]
    rel := R'
    lift_ker_eq_normalClosure := by
      have hlift : FreeGroup.lift (Sum.elim P.val (fun b ↦ P.lift (w b))) =
          (e : PresentedGroup R' →* G).comp (PresentedGroup.mk R') :=
        FreeGroup.ext_hom _ _ fun x ↦ by
          rw [FreeGroup.lift_apply_of, hval, Function.comp_apply, MonoidHom.comp_apply]; rfl
      rw [Generators.lift, hlift, MonoidHom.ker_mulEquiv_comp]
      ext z; exact PresentedGroup.mk_eq_one_iff }

/-- `Group.Presentation.adjoinGenerators` evaluates original generators `Sum.inl a` via `P.val`. -/
@[simp, grind =]
theorem adjoinGenerators_val_inl (P : Presentation G α) (w : β → FreeGroup α) (a : α) :
    (P.adjoinGenerators w).val (Sum.inl a) = P.val a := by rw [adjoinGenerators]; rfl

/-- `Group.Presentation.adjoinGenerators` evaluates auxiliary generators `Sum.inr b` via
`P.lift (w b)`. -/
@[simp, grind =]
theorem adjoinGenerators_val_inr (P : Presentation G α) (w : β → FreeGroup α) (b : β) :
    (P.adjoinGenerators w).val (Sum.inr b) = P.lift (w b) := by rw [adjoinGenerators]; rfl

/-- The relator set of `P.adjoinGenerators w` consists of the defining relators for the auxiliary
generators together with the embedded relators of `P`. -/
@[simp, grind =]
theorem adjoinGenerators_rel (P : Presentation G α) (w : β → FreeGroup α) :
    (P.adjoinGenerators w).rel =
      Set.range (fun b ↦ FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (w b))⁻¹) ∪
        FreeGroup.map Sum.inl '' P.rel := by rw [adjoinGenerators]

/-- Transport a presentation `P : Group.Presentation G α` to a new generator type `β` and relator
set `S` via mutually inverse word dictionaries `u : α → FreeGroup β` and `v : β → FreeGroup α`,
bridging `TauCeti`'s `PresentedGroup.equivOfGeneratorWords`. -/
noncomputable def ofGeneratorWords (P : Presentation G α) {S : Set (FreeGroup β)}
    (u : α → FreeGroup β) (v : β → FreeGroup α)
    (hu : ∀ r ∈ P.rel, PresentedGroup.mk S (FreeGroup.lift u r) = 1)
    (hv : ∀ s ∈ S, P.lift (FreeGroup.lift v s) = 1)
    (hvu : ∀ a, P.lift (FreeGroup.lift v (u a)) = P.val a)
    (huv : ∀ b, PresentedGroup.mk S (FreeGroup.lift u (v b)) = PresentedGroup.of b) :
    Presentation G β :=
  have hv' : ∀ s ∈ S, PresentedGroup.mk P.rel (FreeGroup.lift v s) = 1 := fun s hs ↦ by
    rw [PresentedGroup.mk_eq_one_iff, ← P.ker_lift, MonoidHom.mem_ker]; exact hv s hs
  have hvu' : ∀ a, PresentedGroup.mk P.rel (FreeGroup.lift v (u a)) = PresentedGroup.of a :=
    fun a ↦ P.presentedGroupEquiv.injective <| by
      have h1 : P.presentedGroupEquiv (PresentedGroup.mk P.rel (FreeGroup.lift v (u a))) =
          P.lift (FreeGroup.lift v (u a)) := rfl
      have h2 : P.presentedGroupEquiv (PresentedGroup.of a) = P.val a := FreeGroup.lift_apply_of
      rw [h1, h2, hvu a]
  let e : PresentedGroup S ≃* G :=
    (PresentedGroup.equivOfGeneratorWords u v hu hv' hvu' huv).symm.trans P.presentedGroupEquiv
  have hval_b (b : β) : P.lift (v b) = e (PresentedGroup.of b) := by
    change P.lift (v b) = P.presentedGroupEquiv
      ((PresentedGroup.equivOfGeneratorWords u v hu hv' hvu' huv).symm (PresentedGroup.of b))
    rw [PresentedGroup.equivOfGeneratorWords_symm_of]; rfl
  { val := fun b ↦ P.lift (v b)
    closure_eq_top := by
      have hval : (fun b ↦ P.lift (v b)) = ⇑(e : PresentedGroup S →* G) ∘ PresentedGroup.of :=
        funext hval_b
      rw [hval, Set.range_comp, ← MonoidHom.map_closure (e : PresentedGroup S →* G),
        PresentedGroup.closure_range_of, Subgroup.map_top_of_surjective _ e.surjective]
    rel := S
    lift_ker_eq_normalClosure := by
      have hlift : FreeGroup.lift (fun b ↦ P.lift (v b)) =
          (e : PresentedGroup S →* G).comp (PresentedGroup.mk S) :=
        FreeGroup.ext_hom _ _ fun b ↦ by
          rw [FreeGroup.lift_apply_of, hval_b b, MonoidHom.comp_apply]; rfl
      rw [Generators.lift, hlift, MonoidHom.ker_mulEquiv_comp]
      ext z; exact PresentedGroup.mk_eq_one_iff }

/-- `Group.Presentation.ofGeneratorWords` evaluates each new generator `b` via `P.lift (v b)`. -/
@[simp, grind =]
theorem ofGeneratorWords_val (P : Presentation G α) {S : Set (FreeGroup β)}
    (u : α → FreeGroup β) (v : β → FreeGroup α)
    (hu : ∀ r ∈ P.rel, PresentedGroup.mk S (FreeGroup.lift u r) = 1)
    (hv : ∀ s ∈ S, P.lift (FreeGroup.lift v s) = 1)
    (hvu : ∀ a, P.lift (FreeGroup.lift v (u a)) = P.val a)
    (huv : ∀ b, PresentedGroup.mk S (FreeGroup.lift u (v b)) = PresentedGroup.of b) (b : β) :
    (P.ofGeneratorWords u v hu hv hvu huv).val b = P.lift (v b) := by rw [ofGeneratorWords]

/-- The relator set of `Group.Presentation.ofGeneratorWords` is `S`. -/
@[simp, grind =]
theorem ofGeneratorWords_rel (P : Presentation G α) {S : Set (FreeGroup β)}
    (u : α → FreeGroup β) (v : β → FreeGroup α)
    (hu : ∀ r ∈ P.rel, PresentedGroup.mk S (FreeGroup.lift u r) = 1)
    (hv : ∀ s ∈ S, P.lift (FreeGroup.lift v s) = 1)
    (hvu : ∀ a, P.lift (FreeGroup.lift v (u a)) = P.val a)
    (huv : ∀ b, PresentedGroup.mk S (FreeGroup.lift u (v b)) = PresentedGroup.of b) :
    (P.ofGeneratorWords u v hu hv hvu huv).rel = S := by rw [ofGeneratorWords]

end Moves

end Group.Presentation

namespace PresentedGroup

/-- **Finite Tietze Equivalence**: the equivalence relation on presentations `(α, R)` in universe
`u` generated by generator bijections, adjoining finitely many consequence relators, and adjoining
finitely many auxiliary generators with defining words in the retained generators. -/
inductive IsFiniteTietzeEquiv : {α β : Type u} → Set (FreeGroup α) → Set (FreeGroup β) → Prop
  /-- Reindexing generators along a bijection `e : α ≃ β`. -/
  | reindex {α β : Type u} (R : Set (FreeGroup α)) (e : α ≃ β) :
      IsFiniteTietzeEquiv R (FreeGroup.freeGroupCongr e '' R)
  /-- Adjoining a finite set `S` of consequence relators (`mk R s = 1` for all `s ∈ S`). -/
  | adjoinConsequences {α : Type u} {R S : Set (FreeGroup α)} (hSfin : S.Finite)
      (hS : ∀ s ∈ S, mk R s = 1) :
      IsFiniteTietzeEquiv R (R ∪ S)
  /-- Adjoining a finite family `β` of auxiliary generators with defining words `w b`. -/
  | adjoinGenerators {α β : Type u} [Finite β] (R : Set (FreeGroup α)) (w : β → FreeGroup α) :
      IsFiniteTietzeEquiv R
        (Set.range (fun b ↦ FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (w b))⁻¹) ∪
          FreeGroup.map Sum.inl '' R)
  /-- Reflexivity of finite Tietze equivalence. -/
  | refl {α : Type u} (R : Set (FreeGroup α)) : IsFiniteTietzeEquiv R R
  /-- Symmetry of finite Tietze equivalence. -/
  | symm {α β : Type u} {R : Set (FreeGroup α)} {S : Set (FreeGroup β)} :
      IsFiniteTietzeEquiv R S → IsFiniteTietzeEquiv S R
  /-- Transitivity of finite Tietze equivalence. -/
  | trans {α β γ : Type u} {R : Set (FreeGroup α)} {S : Set (FreeGroup β)}
      {T : Set (FreeGroup γ)} :
      IsFiniteTietzeEquiv R S → IsFiniteTietzeEquiv S T → IsFiniteTietzeEquiv R T

/-- Finite Tietze equivalence preserves finiteness of the generator alphabet. -/
theorem IsFiniteTietzeEquiv.finite_iff {α β : Type u}
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)} (h : IsFiniteTietzeEquiv R S) :
    Finite α ↔ Finite β := by
  induction h with
  | reindex _ e => exact e.finite_iff
  | adjoinConsequences _ _ => exact Iff.rfl
  | @adjoinGenerators α₀ β₀ hfinβ _ _ =>
    exact ⟨fun hfinα ↦ @Finite.instSum α₀ β₀ hfinα hfinβ,
      fun hsum ↦ @Finite.of_injective α₀ (α₀ ⊕ β₀) hsum Sum.inl Sum.inl_injective⟩
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Finite Tietze equivalence preserves finiteness of the relator set. -/
theorem IsFiniteTietzeEquiv.finite_relators_iff {α β : Type u}
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)} (h : IsFiniteTietzeEquiv R S) :
    R.Finite ↔ S.Finite := by
  induction h with
  | reindex _ e =>
    exact (Set.finite_image_iff (FreeGroup.freeGroupCongr e).injective.injOn).symm
  | adjoinConsequences hSfin _ =>
    exact ⟨fun hR ↦ hR.union hSfin, fun hRS ↦ hRS.subset Set.subset_union_left⟩
  | @adjoinGenerators α₀ β₀ _ R₀ _ =>
    have hinj : Function.Injective (FreeGroup.map (Sum.inl : α₀ → α₀ ⊕ β₀)) :=
      (leftInverse_lift_sumElim_map_inl fun _ : β₀ ↦ (1 : FreeGroup α₀)).injective
    refine ⟨fun hR ↦ (Set.finite_range _).union (hR.image _), fun hU ↦ ?_⟩
    exact (Set.finite_image_iff hinj.injOn).mp (hU.subset Set.subset_union_right)
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Soundness of Tietze Transformations**: any two presentations (finite or infinite) related by
`IsFiniteTietzeEquiv` present isomorphic groups. -/
theorem IsFiniteTietzeEquiv.nonempty_mulEquiv {α β : Type u}
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)} (h : IsFiniteTietzeEquiv R S) :
    Nonempty (PresentedGroup R ≃* PresentedGroup S) := by
  induction h with
  | reindex R e => exact ⟨equivPresentedGroup R e⟩
  | adjoinConsequences _ hS => exact ⟨PresentedGroup.adjoinConsequences hS⟩
  | adjoinGenerators R w =>
    exact ⟨(equivOfNormalClosureEq
        (congrArg Subgroup.normalClosure (lift_sumElim_image_map_inl w R).symm)).trans
      (eliminateGenerators w (FreeGroup.map Sum.inl '' R)).symm⟩
  | refl _ => exact ⟨MulEquiv.refl _⟩
  | symm _ ih => exact ih.map MulEquiv.symm
  | trans _ _ ih₁ ih₂ => obtain ⟨e₁⟩ := ih₁; obtain ⟨e₂⟩ := ih₂; exact ⟨e₁.trans e₂⟩

/-- **Completeness of Tietze Transformations**: any isomorphism `PresentedGroup R ≃*
PresentedGroup S` between finite presentations is realized by a finite chain of elementary Tietze
moves. -/
theorem isFiniteTietzeEquiv_of_mulEquiv {α β : Type u} [Finite α] [Finite β]
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)} (hR : R.Finite) (hS : S.Finite)
    (e : PresentedGroup R ≃* PresentedGroup S) :
    IsFiniteTietzeEquiv R S := by
  choose v hv using fun b : β ↦ mk_surjective R (e.symm (of b))
  choose u hu using fun a : α ↦ mk_surjective S (e (of a))
  have hv_lift (w : FreeGroup β) : mk R (FreeGroup.lift v w) = e.symm (mk S w) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((mk R).comp (FreeGroup.lift v))
      (e.symm.toMonoidHom.comp (mk S)) fun b ↦ by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hv b]; rfl) w
  have hu_lift (w : FreeGroup α) : mk S (FreeGroup.lift u w) = e (mk R w) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((mk S).comp (FreeGroup.lift u))
      (e.toMonoidHom.comp (mk R)) fun a ↦ by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hu a]; rfl) w
  let D_R : Set (FreeGroup (α ⊕ β)) :=
    Set.range (fun b ↦ FreeGroup.of (Sum.inr b) * (FreeGroup.map Sum.inl (v b))⁻¹)
  let R_inl : Set (FreeGroup (α ⊕ β)) := FreeGroup.map Sum.inl '' R
  let R₁ : Set (FreeGroup (α ⊕ β)) := D_R ∪ R_inl
  have h1 : IsFiniteTietzeEquiv R R₁ := IsFiniteTietzeEquiv.adjoinGenerators R v
  let D_S : Set (FreeGroup (β ⊕ α)) :=
    Set.range (fun a ↦ FreeGroup.of (Sum.inr a) * (FreeGroup.map Sum.inl (u a))⁻¹)
  let S_inl : Set (FreeGroup (β ⊕ α)) := FreeGroup.map Sum.inl '' S
  let S₁ : Set (FreeGroup (β ⊕ α)) := D_S ∪ S_inl
  let swap := Equiv.sumComm β α
  let S₁' : Set (FreeGroup (α ⊕ β)) := FreeGroup.freeGroupCongr swap '' S₁
  have h2 : IsFiniteTietzeEquiv S S₁' :=
    (IsFiniteTietzeEquiv.adjoinGenerators S u).trans (IsFiniteTietzeEquiv.reindex S₁ swap)
  have hR1_fin : R₁.Finite := (Set.finite_range _).union (hR.image _)
  have hS1_fin : S₁'.Finite := ((Set.finite_range _).union (hS.image _)).image _
  have hS1'_in_R1 : ∀ x ∈ S₁', mk R₁ x = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    apply (eliminateGenerators v R_inl).injective
    rw [map_one, eliminateGenerators_mk]
    have hswap : (FreeGroup.lift (Sum.elim FreeGroup.of v)).comp
        (FreeGroup.freeGroupCongr swap).toMonoidHom = FreeGroup.lift (Sum.elim v FreeGroup.of) := by
      refine FreeGroup.ext_hom _ _ (Sum.rec (fun b ↦ ?_) (fun a ↦ ?_)) <;> simp [swap]
    have hy_eval : FreeGroup.lift (Sum.elim FreeGroup.of v) (FreeGroup.freeGroupCongr swap y) =
        FreeGroup.lift (Sum.elim v FreeGroup.of) y := DFunLike.congr_fun hswap y
    rw [hy_eval, mk_eq_one_iff, lift_sumElim_image_map_inl v R, ← mk_eq_one_iff]
    have hcomp_inl : (FreeGroup.lift (Sum.elim v FreeGroup.of)).comp (FreeGroup.map Sum.inl) =
        FreeGroup.lift v := FreeGroup.ext_hom _ _ fun _ ↦ by simp
    rcases hy with ⟨a, rfl⟩ | ⟨s, hs, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inr]
      have hua : FreeGroup.lift (Sum.elim v FreeGroup.of) (FreeGroup.map Sum.inl (u a)) =
          FreeGroup.lift v (u a) := DFunLike.congr_fun hcomp_inl (u a)
      rw [hua, mul_inv_eq_one, hv_lift (u a), hu a, MulEquiv.symm_apply_apply]; rfl
    · have hs_eval : FreeGroup.lift (Sum.elim v FreeGroup.of) (FreeGroup.map Sum.inl s) =
          FreeGroup.lift v s := DFunLike.congr_fun hcomp_inl s
      rw [hs_eval, hv_lift s, one_of_mem hs, map_one]
  have hR1_in_S1' : ∀ x ∈ R₁, mk S₁' x = 1 := by
    intro x hx
    apply (equivPresentedGroup S₁ swap).symm.injective
    rw [map_one]
    have hsymm : (equivPresentedGroup S₁ swap).symm (mk S₁' x) =
        mk S₁ (FreeGroup.freeGroupCongr swap.symm x) := by
      apply (equivPresentedGroup S₁ swap).injective
      rw [MulEquiv.apply_symm_apply, equivPresentedGroup_mk]
      exact congrArg (mk S₁') ((FreeGroup.freeGroupCongr swap).apply_symm_apply x).symm
    rw [hsymm]
    apply (eliminateGenerators u S_inl).injective
    rw [map_one, eliminateGenerators_mk]
    have hswap : (FreeGroup.lift (Sum.elim FreeGroup.of u)).comp
        (FreeGroup.freeGroupCongr swap.symm).toMonoidHom =
        FreeGroup.lift (Sum.elim u FreeGroup.of) := by
      refine FreeGroup.ext_hom _ _ (Sum.rec (fun a ↦ ?_) (fun b ↦ ?_)) <;> simp [swap]
    have hx_eval : FreeGroup.lift (Sum.elim FreeGroup.of u)
        (FreeGroup.freeGroupCongr swap.symm x) =
        FreeGroup.lift (Sum.elim u FreeGroup.of) x := DFunLike.congr_fun hswap x
    rw [hx_eval, mk_eq_one_iff, lift_sumElim_image_map_inl u S, ← mk_eq_one_iff]
    have hcomp_inl : (FreeGroup.lift (Sum.elim u FreeGroup.of)).comp (FreeGroup.map Sum.inl) =
        FreeGroup.lift u := FreeGroup.ext_hom _ _ fun _ ↦ by simp
    rcases hx with ⟨b, rfl⟩ | ⟨r, hr, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inr]
      have hvb : FreeGroup.lift (Sum.elim u FreeGroup.of) (FreeGroup.map Sum.inl (v b)) =
          FreeGroup.lift u (v b) := DFunLike.congr_fun hcomp_inl (v b)
      rw [hvb, mul_inv_eq_one, hu_lift (v b), hv b, MulEquiv.apply_symm_apply]; rfl
    · have hr_eval : FreeGroup.lift (Sum.elim u FreeGroup.of) (FreeGroup.map Sum.inl r) =
          FreeGroup.lift u r := DFunLike.congr_fun hcomp_inl r
      rw [hr_eval, hu_lift r, one_of_mem hr, map_one]
  have h_union_R := IsFiniteTietzeEquiv.adjoinConsequences hS1_fin hS1'_in_R1
  have h_union_S := IsFiniteTietzeEquiv.adjoinConsequences hR1_fin hR1_in_S1'
  have h_comm : R₁ ∪ S₁' = S₁' ∪ R₁ := Set.union_comm R₁ S₁'
  exact h1.trans (h_union_R.trans ((h_comm ▸ h_union_S).symm.trans h2.symm))

/-- **Tietze's Theorem (1908)**: two finite presentations in the same universe are finite-Tietze
equivalent if and only if they present isomorphic groups. -/
theorem isFiniteTietzeEquiv_iff_nonempty_mulEquiv {α β : Type u} [Finite α] [Finite β]
    {R : Set (FreeGroup α)} {S : Set (FreeGroup β)} (hR : R.Finite) (hS : S.Finite) :
    IsFiniteTietzeEquiv R S ↔ Nonempty (PresentedGroup R ≃* PresentedGroup S) :=
  ⟨IsFiniteTietzeEquiv.nonempty_mulEquiv, fun ⟨e⟩ ↦ isFiniteTietzeEquiv_of_mulEquiv hR hS e⟩

end PresentedGroup

end
