module

public import Mathlib.GroupTheory.Presentation
public import TauCeti.GroupTheory.Presentation.GroupPresentation
public import TauCeti.GroupTheory.Presentation.NormalGeneration

import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.GroupTheory.PresentedGroup

/-!
# Canonical Group Presentations, Multiplication Tables, and Quotient/Product Constructions

For a group $G$ and generator index type $\iota$, Mathlib's `Group.Presentation G ι` bundles a
generating assignment `val : ι → G` whose range generates $G$ together with a relator set
`rel : Set (FreeGroup ι)` whose normal closure equals the kernel of `P.lift : FreeGroup ι →* G`.
This module supplies the missing evaluation API for `Group.Presentation`, constructs canonical
presentations of presented groups, free groups, arbitrary groups via their multiplication tables,
quotients (von Dyck's theorem), free products, and direct products, and bridges `TauCeti`'s
compressed relator expressions (`TauCeti.GroupPresentation`) and straight-line normal-closure
certificates (`TauCeti.NormalClosureProgram`) to `Group.Presentation` and `PresentedGroup`.

## Main declarations

* `Group.Presentation.lift_of`, `Group.Presentation.presentedGroupEquiv_mk`,
  `Group.Presentation.presentedGroupEquiv_of`,
  `Group.Presentation.presentedGroupEquiv_symm_lift`,
  `Group.Presentation.presentedGroupEquiv_symm_val`,
  `Group.Presentation.eq_presentedGroupEquiv_iff`: evaluation and uniqueness lemmas for
  `PresentedGroup P.rel ≃* G`.
* `PresentedGroup.emptyRelatorsEquiv`, `Group.Presentation.presentedGroup`,
  `Group.Presentation.presentedGroup_presentedGroupEquiv`,
  `Group.Presentation.freeGroup`, `Group.Presentation.freeGroup_presentedGroupEquiv`,
  `Group.Presentation.ofMulEquiv`, `Group.Presentation.ofMulEquiv_presentedGroupEquiv`,
  `Group.Presentation.reindexEquiv`, `Group.Presentation.reindexEquiv_presentedGroupEquiv`:
  canonical presentations and transport across isomorphisms and generator bijections.
* `Group.mulTableRelators`, `Group.normalClosure_mulTableRelators`,
  `Group.Presentation.mulTable`, `Group.presentedGroupMulTableEquiv`,
  `Group.Presentation.mulTable_presentedGroupEquiv`, `Group.finite_mulTableRelators`,
  `Group.ncard_mulTableRelators`, `Group.ncard_mulTableRelators_le`: multiplication-table
  presentation $\langle G \mid g \cdot h \cdot (gh)^{-1}\rangle$, its exact cardinality
  $1 + (|G| - 1)\,|G|$, and its $|R| \le |G|^2$ bound.
* `PresentedGroup.exists_comp_mk_eq_iff`, `PresentedGroup.comap_mk_normalClosure_image`,
  `PresentedGroup.quotientNormalClosureEquiv`, `Group.Presentation.quotient`,
  `Group.Presentation.quotientOfNormalClosureEq`: von Dyck's quotient presentation theorem.
* `TauCeti.NormalClosureProgram.subsingleton_quotient_of_eval_eq`,
  `TauCeti.NormalClosureProgram.subsingleton_presentedGroup_insert`: normal-closure certificate
  criteria for triviality of single-relator quotients.
* `Group.Presentation.coprod`, `PresentedGroup.prodRelators`,
  `PresentedGroup.prodPresentations`, `Group.Presentation.prod`: presentations of free products
  and direct products.
* `TauCeti.GroupPresentation.totalLength_eq_sum_map_length`,
  `TauCeti.GroupPresentation.finite_relatorSet`,
  `TauCeti.GroupPresentation.ncard_relatorSet_le`,
  `TauCeti.GroupPresentation.ncard_relatorSet_le_expected`,
  `TauCeti.GroupPresentation.toPresentation`,
  `TauCeti.GroupPresentation.instIsFinitelyPresented`,
  `TauCeti.GroupPresentation.presentationOfMulEquiv`: bridge from auditable finite presentations
  to `Group.Presentation` and `Group.IsFinitelyPresented`.
* `PresentedGroup.nontrivial_prodPresentations_zmod_two_three`,
  `Group.nontrivial_presentedGroup_mulTable_perm_fin_three`: concrete `[Nontrivial]` witnesses.

## References

* Marc Lackenby, *Every finite group admits a just finite presentation*, arXiv:2605.10402 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace PresentedGroup

/-- A presented group with empty relator set is canonically isomorphic to the ambient free group:
the forward map lifts `FreeGroup.of` and the inverse is `PresentedGroup.mk ∅`. -/
def emptyRelatorsEquiv (ι : Type*) : PresentedGroup (∅ : Set (FreeGroup ι)) ≃* FreeGroup ι :=
  MonoidHom.toMulEquiv (toGroup (rels := ∅) (f := FreeGroup.of) fun _ hr ↦ False.elim hr) (mk ∅)
    (ext fun _ ↦ by rw [MonoidHom.comp_apply, toGroup.of, MonoidHom.id_apply]; rfl)
    (FreeGroup.ext_hom _ _ fun _ ↦
      toGroup.of (rels := ∅) (f := FreeGroup.of) fun _ hr ↦ False.elim hr)

/-- `PresentedGroup.emptyRelatorsEquiv` sends the quotient class `mk ∅ w` back to `w`. -/
@[simp, grind =]
theorem emptyRelatorsEquiv_mk (ι : Type*) (w : FreeGroup ι) :
    emptyRelatorsEquiv ι (mk ∅ w) = w := by
  rw [emptyRelatorsEquiv, MonoidHom.toMulEquiv_apply, toGroup_mk]
  exact FreeGroup.lift_of_apply w

/-- `PresentedGroup.emptyRelatorsEquiv` sends a generator `of i` to `FreeGroup.of i`. -/
@[simp, grind =]
theorem emptyRelatorsEquiv_of (ι : Type*) (i : ι) :
    emptyRelatorsEquiv ι (of i) = FreeGroup.of i :=
  emptyRelatorsEquiv_mk ι (FreeGroup.of i)

/-- The inverse of `PresentedGroup.emptyRelatorsEquiv` is `PresentedGroup.mk ∅`. -/
@[simp, grind =]
theorem emptyRelatorsEquiv_symm_apply (ι : Type*) (w : FreeGroup ι) :
    (emptyRelatorsEquiv ι).symm w = mk ∅ w := by
  rw [emptyRelatorsEquiv, MonoidHom.toMulEquiv_symm_apply]

end PresentedGroup

namespace Group.Presentation

section EvalAPI

variable {G ι : Type*} [Group G] (P : Presentation G ι)

/-- The canonical surjection `P.lift` evaluates on a free generator `i` to `P.val i`. -/
@[grind =]
theorem lift_of (i : ι) : P.lift (FreeGroup.of i) = P.val i :=
  FreeGroup.lift_apply_of

/-- `P.presentedGroupEquiv` evaluates on `PresentedGroup.mk P.rel w` as `P.lift w`. -/
@[simp, grind =]
theorem presentedGroupEquiv_mk (w : FreeGroup ι) :
    P.presentedGroupEquiv (PresentedGroup.mk P.rel w) = P.lift w := rfl

/-- `P.presentedGroupEquiv` sends each presented generator `PresentedGroup.of i` to `P.val i`. -/
@[simp, grind =]
theorem presentedGroupEquiv_of (i : ι) :
    P.presentedGroupEquiv (PresentedGroup.of i) = P.val i := by
  rw [PresentedGroup.of, presentedGroupEquiv_mk, lift_of]

/-- The inverse presentation isomorphism sends `P.lift w` to `PresentedGroup.mk P.rel w`. -/
@[simp, grind =]
theorem presentedGroupEquiv_symm_lift (w : FreeGroup ι) :
    P.presentedGroupEquiv.symm (P.lift w) = PresentedGroup.mk P.rel w :=
  P.presentedGroupEquiv.injective (by simp)

/-- The inverse presentation isomorphism sends each generator `P.val i` to `PresentedGroup.of i`. -/
@[simp, grind =]
theorem presentedGroupEquiv_symm_val (i : ι) :
    P.presentedGroupEquiv.symm (P.val i) = PresentedGroup.of i := by
  rw [← lift_of, presentedGroupEquiv_symm_lift, PresentedGroup.of]

/-- `P.presentedGroupEquiv` is the unique isomorphism `PresentedGroup P.rel ≃* G` sending each
canonical generator `PresentedGroup.of i` to `P.val i`. -/
theorem eq_presentedGroupEquiv_iff {e : PresentedGroup P.rel ≃* G} :
    e = P.presentedGroupEquiv ↔ ∀ i, e (PresentedGroup.of i) = P.val i :=
  ⟨fun h i ↦ h ▸ P.presentedGroupEquiv_of i, fun h ↦
    MulEquiv.toMonoidHom_injective <| PresentedGroup.ext fun i ↦ by
      change e (PresentedGroup.of i) = P.presentedGroupEquiv (PresentedGroup.of i)
      rw [h i, P.presentedGroupEquiv_of]⟩

end EvalAPI

section CanonicalAndTransport

variable {G H ι ι' : Type*} [Group G] [Group H]

/-- The tautological `Group.Presentation` of `PresentedGroup R` on generator index type `ι` with
relator set `R`. -/
@[expose]
def presentedGroup {ι : Type*} (R : Set (FreeGroup ι)) : Presentation (PresentedGroup R) ι where
  val := PresentedGroup.of
  closure_eq_top := PresentedGroup.closure_range_of R
  rel := R
  lift_ker_eq_normalClosure := by
    ext w
    rw [MonoidHom.mem_ker, Generators.lift, PresentedGroup.lift_of_eq_mk,
      PresentedGroup.mk_eq_one_iff]

/-- The generator map of `Group.Presentation.presentedGroup R` is `PresentedGroup.of`. -/
@[simp, grind =]
theorem presentedGroup_val {ι : Type*} (R : Set (FreeGroup ι)) :
    (presentedGroup R).val = PresentedGroup.of := by rw [presentedGroup]

/-- The relator set of `Group.Presentation.presentedGroup R` is `R`. -/
@[simp, grind =]
theorem presentedGroup_rel {ι : Type*} (R : Set (FreeGroup ι)) :
    (presentedGroup R).rel = R := by rw [presentedGroup]

/-- The free-group surjection of `Group.Presentation.presentedGroup R` is `PresentedGroup.mk R`. -/
@[simp, grind =]
theorem presentedGroup_lift {ι : Type*} (R : Set (FreeGroup ι)) :
    (presentedGroup R).lift = PresentedGroup.mk R :=
  FreeGroup.ext_hom _ _ fun _ ↦ by rw [lift_of, presentedGroup_val, PresentedGroup.of]

/-- The canonical isomorphism associated to `Group.Presentation.presentedGroup R` is the identity
equivalence. -/
@[simp, grind =]
theorem presentedGroup_presentedGroupEquiv {ι : Type*} (R : Set (FreeGroup ι)) :
    (presentedGroup R).presentedGroupEquiv = MulEquiv.refl (PresentedGroup R) :=
  ((presentedGroup R).eq_presentedGroupEquiv_iff.mpr fun _ ↦ rfl).symm

/-- The canonical empty-relator presentation of `FreeGroup ι` on generator index type `ι`. -/
@[expose]
def freeGroup (ι : Type*) : Presentation (FreeGroup ι) ι where
  val := FreeGroup.of
  closure_eq_top := FreeGroup.closure_range_of ι
  rel := ∅
  lift_ker_eq_normalClosure := by
    rw [Subgroup.normalClosure_empty]
    ext w
    rw [MonoidHom.mem_ker, Subgroup.mem_bot, Generators.lift, FreeGroup.lift_of_apply]

/-- The generator map of `Group.Presentation.freeGroup ι` is `FreeGroup.of`. -/
@[simp, grind =]
theorem freeGroup_val (ι : Type*) : (freeGroup ι).val = FreeGroup.of := by rw [freeGroup]

/-- The relator set of `Group.Presentation.freeGroup ι` is empty. -/
@[simp, grind =]
theorem freeGroup_rel (ι : Type*) : (freeGroup ι).rel = ∅ := by rw [freeGroup]

/-- The free-group surjection of `Group.Presentation.freeGroup ι` is `MonoidHom.id`. -/
@[simp, grind =]
theorem freeGroup_lift (ι : Type*) : (freeGroup ι).lift = MonoidHom.id (FreeGroup ι) :=
  FreeGroup.ext_hom _ _ fun _ ↦ by rw [lift_of, freeGroup_val, MonoidHom.id_apply]

/-- The canonical isomorphism associated to `Group.Presentation.freeGroup ι` is
`PresentedGroup.emptyRelatorsEquiv ι`. -/
@[simp, grind =]
theorem freeGroup_presentedGroupEquiv (ι : Type*) :
    (freeGroup ι).presentedGroupEquiv = PresentedGroup.emptyRelatorsEquiv ι :=
  ((freeGroup ι).eq_presentedGroupEquiv_iff.mpr fun i ↦
    PresentedGroup.emptyRelatorsEquiv_of ι i).symm

/-- Transport a presentation `P` of `G` across a multiplicative isomorphism `e : G ≃* H`, keeping
the same generator index type and relator set. -/
@[expose]
def ofMulEquiv (P : Presentation G ι) (e : G ≃* H) : Presentation H ι where
  toGenerators := P.toGenerators.map (e : G →* H) e.surjective
  rel := P.rel
  lift_ker_eq_normalClosure := by
    have hcomp : (P.toGenerators.map (e : G →* H) e.surjective).lift = (e : G →* H).comp P.lift :=
      FreeGroup.ext_hom _ _ fun _ ↦ by simp
    rw [hcomp, P.lift.ker_mulEquiv_comp e, P.ker_lift]

/-- The generator map of `P.ofMulEquiv e` is `e ∘ P.val`. -/
@[simp, grind =]
theorem ofMulEquiv_val (P : Presentation G ι) (e : G ≃* H) :
    (P.ofMulEquiv e).val = e ∘ P.val := by rw [ofMulEquiv, Generators.map_val]; rfl

/-- `Group.Presentation.ofMulEquiv` preserves the relator set `P.rel`. -/
@[simp, grind =]
theorem ofMulEquiv_rel (P : Presentation G ι) (e : G ≃* H) :
    (P.ofMulEquiv e).rel = P.rel := by rw [ofMulEquiv]

/-- The free-group surjection of `P.ofMulEquiv e` is `e.toMonoidHom.comp P.lift`. -/
@[simp, grind =]
theorem ofMulEquiv_lift (P : Presentation G ι) (e : G ≃* H) :
    (P.ofMulEquiv e).lift = e.toMonoidHom.comp P.lift :=
  FreeGroup.ext_hom _ _ fun _ ↦ by simp

/-- The canonical isomorphism associated to `P.ofMulEquiv e` is `P.presentedGroupEquiv.trans e`. -/
@[simp, grind =]
theorem ofMulEquiv_presentedGroupEquiv (P : Presentation G ι) (e : G ≃* H) :
    (P.ofMulEquiv e).presentedGroupEquiv = P.presentedGroupEquiv.trans e := by
  refine MulEquiv.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective P.rel x
  change (P.ofMulEquiv e).presentedGroupEquiv (PresentedGroup.mk (P.ofMulEquiv e).rel w) =
    e (P.presentedGroupEquiv (PresentedGroup.mk P.rel w))
  rw [presentedGroupEquiv_mk, ofMulEquiv_lift, MonoidHom.comp_apply, presentedGroupEquiv_mk]
  rfl

/-- Reindex the generators of a presentation `P` along a bijection `e : ι ≃ ι'`, mapping the
relators by `FreeGroup.freeGroupCongr e`. -/
@[expose]
def reindexEquiv (P : Presentation G ι) (e : ι ≃ ι') : Presentation G ι' where
  toGenerators := P.toGenerators.reindex e.symm.surjective
  rel := FreeGroup.freeGroupCongr e '' P.rel
  lift_ker_eq_normalClosure := by
    have hlift : (P.toGenerators.reindex e.symm.surjective).lift =
        P.lift.comp (FreeGroup.freeGroupCongr e.symm : FreeGroup ι' →* FreeGroup ι) :=
      FreeGroup.ext_hom _ _ fun _ ↦ by simp
    have himg : (FreeGroup.freeGroupCongr e '' P.rel) =
        ((FreeGroup.freeGroupCongr e : FreeGroup ι →* FreeGroup ι') '' P.rel) := rfl
    rw [hlift, ← MonoidHom.comap_ker, P.ker_lift, himg,
      ← Subgroup.map_normalClosure P.rel
        (FreeGroup.freeGroupCongr e : FreeGroup ι →* FreeGroup ι')
        (FreeGroup.freeGroupCongr e).surjective]
    ext w
    simp only [Subgroup.mem_comap, Subgroup.mem_map]
    refine ⟨fun hw ↦ ⟨FreeGroup.freeGroupCongr e.symm w, hw,
      (FreeGroup.freeGroupCongr e).apply_symm_apply w⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    change FreeGroup.freeGroupCongr e.symm (FreeGroup.freeGroupCongr e x) ∈ _
    rwa [← FreeGroup.freeGroupCongr_symm, MulEquiv.symm_apply_apply]

/-- The generator map of `P.reindexEquiv e` is `P.val ∘ e.symm`. -/
@[simp, grind =]
theorem reindexEquiv_val (P : Presentation G ι) (e : ι ≃ ι') :
    (P.reindexEquiv e).val = P.val ∘ e.symm := by rw [reindexEquiv, Generators.reindex_val]

/-- The relator set of `P.reindexEquiv e` is `FreeGroup.freeGroupCongr e '' P.rel`. -/
@[simp, grind =]
theorem reindexEquiv_rel (P : Presentation G ι) (e : ι ≃ ι') :
    (P.reindexEquiv e).rel = FreeGroup.freeGroupCongr e '' P.rel := by rw [reindexEquiv]

/-- The free-group surjection of `P.reindexEquiv e` is
`P.lift.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom`. -/
@[simp, grind =]
theorem reindexEquiv_lift (P : Presentation G ι) (e : ι ≃ ι') :
    (P.reindexEquiv e).lift = P.lift.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom :=
  FreeGroup.ext_hom _ _ fun _ ↦ by simp

/-- The canonical isomorphism associated to `P.reindexEquiv e` is the composition of
`(PresentedGroup.equivPresentedGroup P.rel e).symm` with `P.presentedGroupEquiv`. -/
@[simp, grind =]
theorem reindexEquiv_presentedGroupEquiv (P : Presentation G ι) (e : ι ≃ ι') :
    (P.reindexEquiv e).presentedGroupEquiv =
      (PresentedGroup.equivPresentedGroup P.rel e).symm.trans P.presentedGroupEquiv := by
  refine MulEquiv.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (FreeGroup.freeGroupCongr e '' P.rel) x
  have hsymm : (PresentedGroup.equivPresentedGroup P.rel e).symm
      (PresentedGroup.mk (FreeGroup.freeGroupCongr e '' P.rel) w) =
      PresentedGroup.mk P.rel (FreeGroup.freeGroupCongr e.symm w) := by
    apply (PresentedGroup.equivPresentedGroup P.rel e).injective
    rw [MulEquiv.apply_symm_apply, PresentedGroup.equivPresentedGroup_mk]
    exact congrArg (PresentedGroup.mk _) ((FreeGroup.freeGroupCongr e).apply_symm_apply w).symm
  change (P.reindexEquiv e).presentedGroupEquiv (PresentedGroup.mk (P.reindexEquiv e).rel w) =
    P.presentedGroupEquiv ((PresentedGroup.equivPresentedGroup P.rel e).symm
      (PresentedGroup.mk (FreeGroup.freeGroupCongr e '' P.rel) w))
  rw [presentedGroupEquiv_mk, reindexEquiv_lift, MonoidHom.comp_apply, hsymm,
    presentedGroupEquiv_mk]
  rfl

end CanonicalAndTransport

end Group.Presentation

namespace Group

/-- The multiplication-table relators $g \cdot h \cdot (gh)^{-1} \in F(G)$ over all pairs
$(g, h) \in G \times G$. -/
def mulTableRelators (G : Type*) [Group G] : Set (FreeGroup G) :=
  {r | ∃ g h : G, FreeGroup.of g * FreeGroup.of h * (FreeGroup.of (g * h))⁻¹ = r}

/-- Unfolding lemma for `Group.mulTableRelators`. -/
theorem mulTableRelators_def (G : Type*) [Group G] :
    mulTableRelators G =
      {r | ∃ g h : G, FreeGroup.of g * FreeGroup.of h * (FreeGroup.of (g * h))⁻¹ = r} := by
  rw [mulTableRelators]

/-- Membership characterization for `Group.mulTableRelators`. -/
@[simp, grind =]
theorem mem_mulTableRelators_iff {G : Type*} [Group G] {r : FreeGroup G} :
    r ∈ mulTableRelators G ↔
      ∃ g h : G, FreeGroup.of g * FreeGroup.of h * (FreeGroup.of (g * h))⁻¹ = r := by
  rw [mulTableRelators]; exact Iff.rfl

/-- **Multiplication-Table Kernel Theorem**: for any group $G$, the normal closure in $F(G)$ of
the multiplication-table relators $\{g \cdot h \cdot (gh)^{-1} \mid g, h \in G\}$ equals the
kernel of `FreeGroup.prod : FreeGroup G →* G`. -/
theorem normalClosure_mulTableRelators (G : Type*) [Group G] :
    Subgroup.normalClosure (mulTableRelators G) = (FreeGroup.prod : FreeGroup G →* G).ker := by
  refine le_antisymm (Subgroup.normalClosure_le_normal fun r hr ↦ ?_) ?_
  · obtain ⟨g, h, rfl⟩ := mem_mulTableRelators_iff.mp hr
    simp [MonoidHom.mem_ker]
  · let q : FreeGroup G →* PresentedGroup (mulTableRelators G) :=
      PresentedGroup.mk (mulTableRelators G)
    have hmul (g h : G) : q (FreeGroup.of g) * q (FreeGroup.of h) = q (FreeGroup.of (g * h)) := by
      rw [← map_mul]
      exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (mem_mulTableRelators_iff.mpr ⟨g, h, rfl⟩)
    have hone : q (FreeGroup.of 1) = 1 := by
      have h11 := hmul 1 1; rw [mul_one] at h11; simpa using h11
    let s : G →* PresentedGroup (mulTableRelators G) :=
      { toFun := fun g ↦ q (FreeGroup.of g)
        map_one' := hone
        map_mul' := fun g h ↦ (hmul g h).symm }
    have hsq : s.comp FreeGroup.prod = q := FreeGroup.ext_hom _ _ fun g ↦ by simp [s]
    intro w hw
    rw [MonoidHom.mem_ker] at hw
    have hqw : q w = 1 := by rw [← hsq, MonoidHom.comp_apply, hw, map_one]
    exact PresentedGroup.mk_eq_one_iff.mp hqw

/-- The canonical multiplication-table presentation
$\langle G \mid g \cdot h \cdot (gh)^{-1}\rangle$ of an arbitrary group $G$. -/
@[expose]
def Presentation.mulTable (G : Type*) [Group G] : Presentation G G :=
  Presentation.ofFreeGroupHom FreeGroup.prod FreeGroup.prod_surjective
    (mulTableRelators G) (normalClosure_mulTableRelators G).symm

/-- The generator map of `Group.Presentation.mulTable G` is `id`. -/
@[simp, grind =]
theorem Presentation.mulTable_val (G : Type*) [Group G] :
    (Presentation.mulTable G).val = id := by
  rw [Presentation.mulTable]; ext g; exact FreeGroup.prod.of

/-- The relator set of `Group.Presentation.mulTable G` is `Group.mulTableRelators G`. -/
@[simp, grind =]
theorem Presentation.mulTable_rel (G : Type*) [Group G] :
    (Presentation.mulTable G).rel = mulTableRelators G := by
  rw [Presentation.mulTable, Presentation.ofFreeGroupHom_rel]

/-- The free-group surjection of `Group.Presentation.mulTable G` is `FreeGroup.prod`. -/
@[simp, grind =]
theorem Presentation.mulTable_lift (G : Type*) [Group G] :
    (Presentation.mulTable G).lift = FreeGroup.prod := by
  rw [Presentation.mulTable, Generators.lift, Presentation.ofFreeGroupHom_toGenerators]
  exact Generators.ofFreeGroupHom_lift FreeGroup.prod FreeGroup.prod_surjective

/-- Every group $G$ is canonically isomorphic to the group presented by its multiplication-table
relators, with explicit forward evaluation `FreeGroup.prod` and section `PresentedGroup.of`. -/
def presentedGroupMulTableEquiv (G : Type*) [Group G] :
    PresentedGroup (mulTableRelators G) ≃* G :=
  let hrel : ∀ r ∈ mulTableRelators G, FreeGroup.lift (id : G → G) r = 1 := fun r hr ↦ by
    obtain ⟨g, h, rfl⟩ := mem_mulTableRelators_iff.mp hr; simp
  MonoidHom.toMulEquiv (PresentedGroup.toGroup hrel)
    { toFun := PresentedGroup.of
      map_one' := by
        have h11 : PresentedGroup.mk (mulTableRelators G) (FreeGroup.of (1 : G)) *
            PresentedGroup.mk (mulTableRelators G) (FreeGroup.of 1) =
            PresentedGroup.mk (mulTableRelators G) (FreeGroup.of (1 * 1)) := by
          rw [← map_mul]
          exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (mem_mulTableRelators_iff.mpr ⟨1, 1, rfl⟩)
        rw [mul_one] at h11
        have h1 : PresentedGroup.mk (mulTableRelators G) (FreeGroup.of 1) = 1 := by simpa using h11
        exact h1
      map_mul' := fun g h ↦ by
        change PresentedGroup.mk (mulTableRelators G) (FreeGroup.of (g * h)) =
          PresentedGroup.mk (mulTableRelators G) (FreeGroup.of g) *
          PresentedGroup.mk (mulTableRelators G) (FreeGroup.of h)
        rw [← map_mul]
        exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem
          (mem_mulTableRelators_iff.mpr ⟨g, h, rfl⟩)).symm }
    (PresentedGroup.ext fun g ↦ by
      change PresentedGroup.of (PresentedGroup.toGroup hrel (PresentedGroup.of g)) =
        PresentedGroup.of g
      rw [PresentedGroup.toGroup.of, id_eq])
    (MonoidHom.ext fun g ↦ by
      change PresentedGroup.toGroup hrel (PresentedGroup.of g) = g
      rw [PresentedGroup.toGroup.of, id_eq])

/-- `Group.presentedGroupMulTableEquiv G` evaluates on `PresentedGroup.mk _ w` as
`FreeGroup.prod w`. -/
@[simp, grind =]
theorem presentedGroupMulTableEquiv_mk (G : Type*) [Group G] (w : FreeGroup G) :
    presentedGroupMulTableEquiv G (PresentedGroup.mk (mulTableRelators G) w) =
      FreeGroup.prod w := by
  rw [presentedGroupMulTableEquiv, MonoidHom.toMulEquiv_apply, PresentedGroup.toGroup_mk]; rfl

/-- `Group.presentedGroupMulTableEquiv G` maps each generator `PresentedGroup.of g` to `g`. -/
@[simp, grind =]
theorem presentedGroupMulTableEquiv_of (G : Type*) [Group G] (g : G) :
    presentedGroupMulTableEquiv G (PresentedGroup.of g) = g := by
  rw [PresentedGroup.of, presentedGroupMulTableEquiv_mk, FreeGroup.prod.of]

/-- The inverse of `Group.presentedGroupMulTableEquiv G` sends `g` to `PresentedGroup.of g`. -/
@[simp, grind =]
theorem presentedGroupMulTableEquiv_symm_apply (G : Type*) [Group G] (g : G) :
    (presentedGroupMulTableEquiv G).symm g = PresentedGroup.of g := by
  rw [presentedGroupMulTableEquiv, MonoidHom.toMulEquiv_symm_apply]; rfl

/-- The canonical isomorphism associated to `Group.Presentation.mulTable G` is
`Group.presentedGroupMulTableEquiv G`. -/
@[simp, grind =]
theorem Presentation.mulTable_presentedGroupEquiv (G : Type*) [Group G] :
    (Presentation.mulTable G).presentedGroupEquiv = presentedGroupMulTableEquiv G := by
  refine MulEquiv.ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (mulTableRelators G) x
  change (Presentation.mulTable G).presentedGroupEquiv
    (PresentedGroup.mk (Presentation.mulTable G).rel w) =
    presentedGroupMulTableEquiv G (PresentedGroup.mk (mulTableRelators G) w)
  rw [Presentation.presentedGroupEquiv_mk, Presentation.mulTable_lift,
    presentedGroupMulTableEquiv_mk]

/-- For a finite group $G$, the set of multiplication-table relators is finite. -/
theorem finite_mulTableRelators (G : Type*) [Group G] [Finite G] :
    (mulTableRelators G).Finite := by
  have heq : mulTableRelators G = Set.range (fun p : G × G ↦
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹) := by
    ext r; simp [Prod.exists]
  rw [heq]; exact Set.finite_range _

/-- For any finite group $G$, the multiplication-table relator set has exact cardinality
$1 + (|G| - 1)\,|G|$: the $|G|$ pairs $(1, h)$ all reduce in $F(G)$ to $\mathrm{of}(1)$, while
the $(|G| - 1)\,|G|$ pairs $(g, h)$ with $g \ne 1$ yield pairwise distinct reduced words of
length $3$. -/
theorem ncard_mulTableRelators (G : Type*) [Group G] [Finite G] :
    (mulTableRelators G).ncard = 1 + (Nat.card G - 1) * Nat.card G := by
  classical
  let φ : G × G → FreeGroup G := fun p ↦
    FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹
  let S : Set (G × G) := {p | p.1 ≠ 1}
  have hword : ∀ p ∈ S, (φ p).toWord = [(p.1, true), (p.2, true), (p.1 * p.2, false)] := by
    intro ⟨g, h⟩ hp
    have hg : g ≠ 1 := hp
    have hmk : φ (g, h) = FreeGroup.mk [(g, true), (h, true), (g * h, false)] := by
      change FreeGroup.mk [(g, true)] * FreeGroup.mk [(h, true)] *
        FreeGroup.mk [(g * h, false)] = _
      rw [FreeGroup.mul_mk, FreeGroup.mul_mk]; rfl
    have hred : FreeGroup.IsReduced [(g, true), (h, true), (g * h, false)] := by
      rw [FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons]
      refine ⟨fun _ ↦ rfl, fun heq ↦ ?_, FreeGroup.IsReduced.singleton⟩
      exact absurd (mul_eq_right.mp heq.symm) hg
    rw [hmk, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hred]
  have heq : mulTableRelators G = insert (FreeGroup.of (1 : G)) (φ '' S) := by
    ext r
    simp only [mem_mulTableRelators_iff, Set.mem_insert_iff, Set.mem_image, S,
      Set.mem_ofPred_eq, φ, Prod.exists]
    constructor
    · rintro ⟨g, h, rfl⟩
      by_cases hg : g = 1
      · left; subst hg; rw [one_mul, mul_inv_cancel_right]
      · right; exact ⟨g, h, hg, rfl⟩
    · rintro (rfl | ⟨g, h, _, rfl⟩)
      · exact ⟨1, 1, by rw [one_mul, mul_inv_cancel_right]⟩
      · exact ⟨g, h, rfl⟩
  have hnotMem : FreeGroup.of (1 : G) ∉ φ '' S := by
    rintro ⟨p, hp, hp1⟩
    have hw := congrArg (fun w ↦ w.toWord.length) hp1
    rw [hword p hp, FreeGroup.toWord_of] at hw
    simp at hw
  have hinj : Set.InjOn φ S := by
    intro p₁ hp₁ p₂ hp₂ hp12
    have hw := congrArg FreeGroup.toWord hp12
    rw [hword p₁ hp₁, hword p₂ hp₂] at hw
    injection hw with h1 h2
    injection h2 with h21 _
    exact Prod.ext (Prod.mk.inj h1).1 (Prod.mk.inj h21).1
  have hS_prod : S = ({(1 : G)}ᶜ : Set G) ×ˢ (Set.univ : Set G) := by
    ext ⟨g, h⟩; simp [S]
  rw [heq, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _), hinj.ncard_image, hS_prod,
    Set.ncard_prod, Set.ncard_compl ({(1 : G)} : Set G), Set.ncard_singleton, Set.ncard_univ,
    add_comm]

/-- For a finite group $G$, the number of distinct multiplication-table relators is at most
$|G|^2$. -/
theorem ncard_mulTableRelators_le (G : Type*) [Group G] [Finite G] :
    (mulTableRelators G).ncard ≤ Nat.card G ^ 2 := by
  have heq : mulTableRelators G = (fun p : G × G ↦
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹) '' Set.univ := by
    ext r; simp [Prod.exists]
  rw [heq]
  calc
    ((fun p : G × G ↦ FreeGroup.of p.1 * FreeGroup.of p.2 *
        (FreeGroup.of (p.1 * p.2))⁻¹) '' Set.univ).ncard
      ≤ (Set.univ : Set (G × G)).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card (G × G) := Set.ncard_univ (G × G)
    _ = Nat.card G ^ 2 := by rw [Nat.card_prod, sq]

end Group

namespace PresentedGroup

/-- **Von Dyck's Homomorphism Principle**: a homomorphism `ψ : FreeGroup α →* H` factors through
`PresentedGroup.mk R` if and only if `ψ` vanishes on every relator in `R`. -/
theorem exists_comp_mk_eq_iff {α H : Type*} [Group H] {R : Set (FreeGroup α)}
    {ψ : FreeGroup α →* H} :
    (∃ φ : PresentedGroup R →* H, φ.comp (mk R) = ψ) ↔ ∀ r ∈ R, ψ r = 1 := by
  refine ⟨fun ⟨φ, hφ⟩ r hr ↦ by rw [← hφ, MonoidHom.comp_apply, one_of_mem hr, map_one], fun h ↦ ?_⟩
  have hlift : FreeGroup.lift (fun a ↦ ψ (FreeGroup.of a)) = ψ :=
    FreeGroup.ext_hom _ _ fun _ ↦ FreeGroup.lift_apply_of
  exact ⟨toGroup fun r hr ↦ by rw [hlift]; exact h r hr,
    FreeGroup.ext_hom _ _ fun a ↦ by rw [MonoidHom.comp_apply, ← of, toGroup.of]⟩

/-- The preimage under `PresentedGroup.mk R` of the normal closure of `mk R '' S` is the normal
closure of `R ∪ S` in `FreeGroup α`. -/
theorem comap_mk_normalClosure_image {α : Type*} (R S : Set (FreeGroup α)) :
    (Subgroup.normalClosure (mk R '' S)).comap (mk R) = Subgroup.normalClosure (R ∪ S) := by
  have hker : (mk R).ker = Subgroup.normalClosure R := by
    ext w; exact mk_eq_one_iff
  rw [← Subgroup.map_normalClosure S (mk R) (mk_surjective R), Subgroup.comap_map_eq, hker,
    Subgroup.normalClosure_union, sup_comm]

/-- **Von Dyck's Quotient Presentation Theorem**: taking the quotient of `PresentedGroup R` by the
normal closure of the images of additional words `S` is canonically isomorphic to
`PresentedGroup (R ∪ S)`. -/
def quotientNormalClosureEquiv {α : Type*} (R S : Set (FreeGroup α)) :
    (PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S)) ≃* PresentedGroup (R ∪ S) := by
  let fwd : PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S) →* PresentedGroup (R ∪ S) :=
    QuotientGroup.lift _ (PresentedGroup.map (MonoidHom.id _) Set.subset_union_left)
      (Subgroup.normalClosure_le_normal <| by
        rintro _ ⟨s, hs, rfl⟩
        exact MonoidHom.mem_ker.mpr (one_of_mem (Or.inr hs)))
  have hrel : ∀ r ∈ R ∪ S, FreeGroup.lift (fun a ↦ (QuotientGroup.mk (of a) :
      PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S))) r = 1 := by
    intro r hr
    have hcomp : FreeGroup.lift (fun a ↦ (QuotientGroup.mk (of a) :
        PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S))) =
        (QuotientGroup.mk' _).comp (mk R) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
    rw [DFunLike.congr_fun hcomp r, MonoidHom.comp_apply]
    rcases hr with hr | hs
    · rw [one_of_mem hr, map_one]
    · exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨r, hs, rfl⟩)
  refine MonoidHom.toMulEquiv fwd (toGroup hrel)
    (MonoidHom.ext fun x ↦ ?_) (ext fun a ↦ ?_)
  · obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w, rfl⟩ := mk_surjective R q
    have hfwd : fwd (QuotientGroup.mk (mk R w)) = mk (R ∪ S) w := rfl
    rw [MonoidHom.comp_apply, hfwd, MonoidHom.id_apply, toGroup_mk]
    have hcomp : FreeGroup.lift (fun a ↦ (QuotientGroup.mk (of a) :
        PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S))) =
        (QuotientGroup.mk' _).comp (mk R) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
    exact DFunLike.congr_fun hcomp w
  · rw [MonoidHom.comp_apply, toGroup.of, MonoidHom.id_apply]; rfl

/-- `PresentedGroup.quotientNormalClosureEquiv R S` sends the quotient class of `mk R w` to
`mk (R ∪ S) w`. -/
@[simp, grind =]
theorem quotientNormalClosureEquiv_mk {α : Type*} (R S : Set (FreeGroup α)) (w : FreeGroup α) :
    quotientNormalClosureEquiv R S (QuotientGroup.mk (mk R w)) = mk (R ∪ S) w := by
  rw [quotientNormalClosureEquiv, MonoidHom.toMulEquiv_apply]; rfl

/-- The inverse of `PresentedGroup.quotientNormalClosureEquiv R S` sends `mk (R ∪ S) w` to the
quotient class of `mk R w`. -/
@[simp, grind =]
theorem quotientNormalClosureEquiv_symm_mk {α : Type*} (R S : Set (FreeGroup α))
    (w : FreeGroup α) :
    (quotientNormalClosureEquiv R S).symm (mk (R ∪ S) w) = QuotientGroup.mk (mk R w) :=
  (quotientNormalClosureEquiv R S).injective (by simp)

/-- The inverse of `PresentedGroup.quotientNormalClosureEquiv R S` sends each generator `of a` to
the quotient class of `of a`. -/
@[simp, grind =]
theorem quotientNormalClosureEquiv_symm_of {α : Type*} (R S : Set (FreeGroup α)) (a : α) :
    (quotientNormalClosureEquiv R S).symm (of a) = QuotientGroup.mk (of a) :=
  quotientNormalClosureEquiv_symm_mk R S (FreeGroup.of a)

end PresentedGroup

namespace Group.Presentation

section Quotient

variable {G ι : Type*} [Group G] (P : Presentation G ι)

/-- **Quotient Presentation**: adjoining additional free-group words `S` to a presentation `P` of
`G` presents the quotient of `G` by the normal closure of `P.lift '' S`. -/
def quotient (S : Set (FreeGroup ι)) :
    Presentation (G ⧸ Subgroup.normalClosure (P.lift '' S)) ι where
  toGenerators := P.toGenerators.map (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  rel := P.rel ∪ S
  lift_ker_eq_normalClosure := by
    have hlift : (P.toGenerators.map (QuotientGroup.mk' _)
        (QuotientGroup.mk'_surjective _)).lift =
        (QuotientGroup.mk' (Subgroup.normalClosure (P.lift '' S))).comp P.lift :=
      FreeGroup.ext_hom _ _ fun _ ↦ rfl
    rw [hlift, ← MonoidHom.comap_ker, QuotientGroup.ker_mk',
      ← Subgroup.map_normalClosure S P.lift P.lift_surjective,
      Subgroup.comap_map_eq, P.ker_lift, Subgroup.normalClosure_union, sup_comm]

/-- The generator map of `P.quotient S` is `QuotientGroup.mk ∘ P.val`. -/
@[simp, grind =]
theorem quotient_val (S : Set (FreeGroup ι)) :
    (P.quotient S).val = QuotientGroup.mk ∘ P.val := by
  rw [quotient, Generators.map_val, QuotientGroup.coe_mk']

/-- The relator set of `P.quotient S` is `P.rel ∪ S`. -/
@[simp, grind =]
theorem quotient_rel (S : Set (FreeGroup ι)) : (P.quotient S).rel = P.rel ∪ S := by
  rw [quotient]

/-- Given a normal subgroup $N \trianglelefteq G$ that is normally generated by `P.lift '' S`,
adjoining `S` to `P.rel` gives a presentation of $G / N$. -/
def quotientOfNormalClosureEq (N : Subgroup G) [N.Normal] (S : Set (FreeGroup ι))
    (hS : Subgroup.normalClosure (P.lift '' S) = N) : Presentation (G ⧸ N) ι :=
  (P.quotient S).ofMulEquiv (QuotientGroup.quotientMulEquivOfEq hS)

/-- The generator map of `P.quotientOfNormalClosureEq N S hS` is `QuotientGroup.mk ∘ P.val`. -/
@[simp, grind =]
theorem quotientOfNormalClosureEq_val (N : Subgroup G) [N.Normal] (S : Set (FreeGroup ι))
    (hS : Subgroup.normalClosure (P.lift '' S) = N) :
    (P.quotientOfNormalClosureEq N S hS).val = QuotientGroup.mk ∘ P.val := by
  rw [quotientOfNormalClosureEq, ofMulEquiv_val, quotient_val]; ext i; simp

/-- The relator set of `P.quotientOfNormalClosureEq N S hS` is `P.rel ∪ S`. -/
@[simp, grind =]
theorem quotientOfNormalClosureEq_rel (N : Subgroup G) [N.Normal] (S : Set (FreeGroup ι))
    (hS : Subgroup.normalClosure (P.lift '' S) = N) :
    (P.quotientOfNormalClosureEq N S hS).rel = P.rel ∪ S := by
  rw [quotientOfNormalClosureEq, ofMulEquiv_rel, quotient_rel]

end Quotient

end Group.Presentation

namespace TauCeti.NormalClosureProgram

/-- If a `NormalClosureProgram` recovers every element of a generating family `f` of `G` from a
seed `x`, then the quotient of `G` by the normal closure of `{x}` is trivial. -/
theorem subsingleton_quotient_of_eval_eq {α G : Type*} [_root_.Group G] {n : ℕ}
    (p : NormalClosureProgram α n) (f : α → G) (x : G) (output : α → Fin n)
    (hgen : Subgroup.closure (Set.range f) = ⊤)
    (h : ∀ a, p.eval f x (output a) = f a) :
    Subsingleton (G ⧸ Subgroup.normalClosure ({x} : Set G)) := by
  have htop := p.normalClosure_eq_top_of_eval_eq f x output hgen h
  have hsub : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  exact (QuotientGroup.quotientMulEquivOfEq htop).toEquiv.subsingleton

/-- If a `NormalClosureProgram` in `PresentedGroup R` recovers every canonical generator
`PresentedGroup.of a` from `PresentedGroup.mk R w`, then adjoining the single relator `w` collapses
`PresentedGroup (insert w R)` to a trivial group. -/
theorem subsingleton_presentedGroup_insert {α : Type*} {n : ℕ} {R : Set (FreeGroup α)}
    {w : FreeGroup α} (p : NormalClosureProgram α n) (output : α → Fin n)
    (h : ∀ a, p.eval PresentedGroup.of (PresentedGroup.mk R w) (output a) =
      PresentedGroup.of a) :
    Subsingleton (PresentedGroup (insert w R)) := by
  have hq : Subsingleton
      (PresentedGroup R ⧸ Subgroup.normalClosure ({PresentedGroup.mk R w} : Set _)) :=
    p.subsingleton_quotient_of_eval_eq PresentedGroup.of (PresentedGroup.mk R w) output
      (PresentedGroup.closure_range_of R) h
  have himg : (PresentedGroup.mk R '' ({w} : Set (FreeGroup α))) = {PresentedGroup.mk R w} :=
    Set.image_singleton
  have heq : R ∪ {w} = insert w R := Set.union_singleton
  let e : (PresentedGroup R ⧸ Subgroup.normalClosure ({PresentedGroup.mk R w} : Set _)) ≃*
      PresentedGroup (insert w R) :=
    (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure himg.symm)).trans
      ((PresentedGroup.quotientNormalClosureEquiv R {w}).trans
        (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure heq)))
  exact e.symm.toEquiv.subsingleton

end TauCeti.NormalClosureProgram

namespace PresentedGroup

/-- The defining relators of the direct product $\langle \alpha \mid R_1\rangle \times
\langle \beta \mid R_2\rangle$ on $\alpha \oplus \beta$: the embedded relators of each factor
together with all cross-factor commutators $[\mathrm{inl}(a), \mathrm{inr}(b)]$. -/
def prodRelators {α β : Type*} (R₁ : Set (FreeGroup α)) (R₂ : Set (FreeGroup β)) :
    Set (FreeGroup (α ⊕ β)) :=
  (FreeGroup.map Sum.inl '' R₁ ∪ FreeGroup.map Sum.inr '' R₂) ∪
    {r | ∃ (a : α) (b : β),
      ⁅FreeGroup.of (Sum.inl a : α ⊕ β), FreeGroup.of (Sum.inr b : α ⊕ β)⁆ = r}

/-- Unfolding lemma for `PresentedGroup.prodRelators`. -/
theorem prodRelators_def {α β : Type*} (R₁ : Set (FreeGroup α)) (R₂ : Set (FreeGroup β)) :
    prodRelators R₁ R₂ =
      (FreeGroup.map Sum.inl '' R₁ ∪ FreeGroup.map Sum.inr '' R₂) ∪
        {r | ∃ (a : α) (b : β),
          ⁅FreeGroup.of (Sum.inl a : α ⊕ β), FreeGroup.of (Sum.inr b : α ⊕ β)⁆ = r} := by
  rw [prodRelators]

/-- Membership characterization for `PresentedGroup.prodRelators`. -/
@[simp, grind =]
theorem mem_prodRelators_iff {α β : Type*} {R₁ : Set (FreeGroup α)} {R₂ : Set (FreeGroup β)}
    {r : FreeGroup (α ⊕ β)} :
    r ∈ prodRelators R₁ R₂ ↔
      (r ∈ FreeGroup.map Sum.inl '' R₁ ∨ r ∈ FreeGroup.map Sum.inr '' R₂) ∨
        ∃ (a : α) (b : β),
          ⁅FreeGroup.of (Sum.inl a : α ⊕ β), FreeGroup.of (Sum.inr b : α ⊕ β)⁆ = r := by
  rw [prodRelators]; exact Iff.rfl

private theorem commute_map_inl_inr_prodRelators {α β : Type*}
    (R₁ : Set (FreeGroup α)) (R₂ : Set (FreeGroup β))
    (g₁ : PresentedGroup R₁) (g₂ : PresentedGroup R₂) :
    Commute
      (PresentedGroup.map (FreeGroup.map Sum.inl) (t := prodRelators R₁ R₂)
        (fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inl ⟨r, hr, rfl⟩))) g₁)
      (PresentedGroup.map (FreeGroup.map Sum.inr) (t := prodRelators R₁ R₂)
        (fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inr ⟨r, hr, rfl⟩))) g₂) := by
  let f₁ : PresentedGroup R₁ →* PresentedGroup (prodRelators R₁ R₂) :=
    PresentedGroup.map (FreeGroup.map Sum.inl)
      fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inl ⟨r, hr, rfl⟩))
  let f₂ : PresentedGroup R₂ →* PresentedGroup (prodRelators R₁ R₂) :=
    PresentedGroup.map (FreeGroup.map Sum.inr)
      fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inr ⟨r, hr, rfl⟩))
  have hgen (a : α) (b : β) :
      Commute (f₁ (mk R₁ (FreeGroup.of a))) (f₂ (mk R₂ (FreeGroup.of b))) := by
    rw [← commutatorElement_eq_one_iff_commute]
    have h1 : f₁ (mk R₁ (FreeGroup.of a)) =
        mk (prodRelators R₁ R₂) (FreeGroup.of (Sum.inl a)) := rfl
    have h2 : f₂ (mk R₂ (FreeGroup.of b)) =
        mk (prodRelators R₁ R₂) (FreeGroup.of (Sum.inr b)) := rfl
    rw [h1, h2, ← map_commutatorElement]
    exact one_of_mem (mem_prodRelators_iff.mpr (Or.inr ⟨a, b, rfl⟩))
  change Commute (f₁ g₁) (f₂ g₂)
  obtain ⟨w₁, rfl⟩ := mk_surjective R₁ g₁
  obtain ⟨w₂, rfl⟩ := mk_surjective R₂ g₂
  induction w₁ with
  | one => simp
  | of a =>
    induction w₂ with
    | one => simp
    | of b => exact hgen a b
    | inv_of b _ => simpa only [map_inv] using (hgen a b).inv_right
    | mul u v ihu ihv => simpa only [map_mul] using ihu.mul_right ihv
  | inv_of a ih => simpa only [map_inv] using ih.inv_left
  | mul u v ihu ihv => simpa only [map_mul] using ihu.mul_left ihv

private theorem lift_toProd_prodRelators_eq_one {α β : Type*}
    (R₁ : Set (FreeGroup α)) (R₂ : Set (FreeGroup β)) :
    ∀ r ∈ prodRelators R₁ R₂, FreeGroup.lift
      (Sum.elim (MonoidHom.inl (PresentedGroup R₁) (PresentedGroup R₂) ∘ of)
        (MonoidHom.inr (PresentedGroup R₁) (PresentedGroup R₂) ∘ of)) r = 1 := by
  let f : α ⊕ β → PresentedGroup R₁ × PresentedGroup R₂ :=
    Sum.elim (MonoidHom.inl _ _ ∘ of) (MonoidHom.inr _ _ ∘ of)
  have hinl : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) =
      (MonoidHom.inl _ _).comp (mk R₁) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
  have hinr : (FreeGroup.lift f).comp (FreeGroup.map Sum.inr) =
      (MonoidHom.inr _ _).comp (mk R₂) := FreeGroup.ext_hom _ _ fun _ ↦ rfl
  intro r hr
  rcases mem_prodRelators_iff.mp hr with (⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨a, b, rfl⟩
  · rw [← MonoidHom.comp_apply, hinl, MonoidHom.comp_apply, one_of_mem hr₁, map_one]
  · rw [← MonoidHom.comp_apply, hinr, MonoidHom.comp_apply, one_of_mem hr₂, map_one]
  · rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    exact MonoidHom.commute_inl_inr (of a) (of b)

/-- **Direct Product of Presentations**: the group presented by `prodRelators R₁ R₂` on `α ⊕ β` is
canonically isomorphic to `PresentedGroup R₁ × PresentedGroup R₂`. -/
def prodPresentations {α β : Type*} (R₁ : Set (FreeGroup α)) (R₂ : Set (FreeGroup β)) :
    PresentedGroup (prodRelators R₁ R₂) ≃* PresentedGroup R₁ × PresentedGroup R₂ := by
  let f₁ : PresentedGroup R₁ →* PresentedGroup (prodRelators R₁ R₂) :=
    PresentedGroup.map (FreeGroup.map Sum.inl)
      fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inl ⟨r, hr, rfl⟩))
  let f₂ : PresentedGroup R₂ →* PresentedGroup (prodRelators R₁ R₂) :=
    PresentedGroup.map (FreeGroup.map Sum.inr)
      fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inr ⟨r, hr, rfl⟩))
  let fwd := toGroup (lift_toProd_prodRelators_eq_one R₁ R₂)
  let inv := f₁.noncommCoprod f₂ (commute_map_inl_inr_prodRelators R₁ R₂)
  have hleft : inv.comp fwd = MonoidHom.id _ := by
    refine ext (Sum.rec (fun a ↦ ?_) (fun b ↦ ?_))
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      change inv (toGroup (lift_toProd_prodRelators_eq_one R₁ R₂) (of (Sum.inl a))) =
        of (Sum.inl a)
      rw [toGroup.of]
      simp only [Sum.elim_inl, Function.comp_apply, MonoidHom.inl_apply, inv,
        MonoidHom.noncommCoprod_apply, map_one, mul_one]; rfl
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      change inv (toGroup (lift_toProd_prodRelators_eq_one R₁ R₂) (of (Sum.inr b))) =
        of (Sum.inr b)
      rw [toGroup.of]
      simp only [Sum.elim_inr, Function.comp_apply, MonoidHom.inr_apply, inv,
        MonoidHom.noncommCoprod_apply, map_one, one_mul]; rfl
  have hright : fwd.comp inv = MonoidHom.id _ := by
    refine MonoidHom.ext fun ⟨g₁, g₂⟩ ↦ ?_
    obtain ⟨w₁, rfl⟩ := mk_surjective R₁ g₁
    obtain ⟨w₂, rfl⟩ := mk_surjective R₂ g₂
    rw [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_mul, MonoidHom.id_apply]
    have h1 : fwd (f₁ (mk R₁ w₁)) = (mk R₁ w₁, 1) := by
      change toGroup (lift_toProd_prodRelators_eq_one R₁ R₂)
        (mk (prodRelators R₁ R₂) (FreeGroup.map Sum.inl w₁)) = _
      rw [toGroup_mk]
      have hinl : (FreeGroup.lift
          (Sum.elim (MonoidHom.inl (PresentedGroup R₁) (PresentedGroup R₂) ∘ of)
            (MonoidHom.inr (PresentedGroup R₁) (PresentedGroup R₂) ∘ of))).comp
            (FreeGroup.map Sum.inl) = (MonoidHom.inl _ _).comp (mk R₁) :=
        FreeGroup.ext_hom _ _ fun _ ↦ rfl
      exact DFunLike.congr_fun hinl w₁
    have h2 : fwd (f₂ (mk R₂ w₂)) = (1, mk R₂ w₂) := by
      change toGroup (lift_toProd_prodRelators_eq_one R₁ R₂)
        (mk (prodRelators R₁ R₂) (FreeGroup.map Sum.inr w₂)) = _
      rw [toGroup_mk]
      have hinr : (FreeGroup.lift
          (Sum.elim (MonoidHom.inl (PresentedGroup R₁) (PresentedGroup R₂) ∘ of)
            (MonoidHom.inr (PresentedGroup R₁) (PresentedGroup R₂) ∘ of))).comp
            (FreeGroup.map Sum.inr) = (MonoidHom.inr _ _).comp (mk R₂) :=
        FreeGroup.ext_hom _ _ fun _ ↦ rfl
      exact DFunLike.congr_fun hinr w₂
    rw [h1, h2, Prod.mk_mul_mk, mul_one, one_mul]
  exact MonoidHom.toMulEquiv fwd inv hleft hright

/-- `PresentedGroup.prodPresentations R₁ R₂` sends a left generator `of (Sum.inl a)` to
`(of a, 1)`. -/
@[simp, grind =]
theorem prodPresentations_of_inl {α β : Type*} (R₁ : Set (FreeGroup α))
    (R₂ : Set (FreeGroup β)) (a : α) :
    prodPresentations R₁ R₂ (of (Sum.inl a)) = (of a, 1) := by
  rw [prodPresentations, MonoidHom.toMulEquiv_apply, toGroup.of]; rfl

/-- `PresentedGroup.prodPresentations R₁ R₂` sends a right generator `of (Sum.inr b)` to
`(1, of b)`. -/
@[simp, grind =]
theorem prodPresentations_of_inr {α β : Type*} (R₁ : Set (FreeGroup α))
    (R₂ : Set (FreeGroup β)) (b : β) :
    prodPresentations R₁ R₂ (of (Sum.inr b)) = (1, of b) := by
  rw [prodPresentations, MonoidHom.toMulEquiv_apply, toGroup.of]; rfl

/-- The inverse of `PresentedGroup.prodPresentations R₁ R₂` maps a pair `p` to the product of the
embedded factor images of `p.1` and `p.2`. -/
@[simp, grind =]
theorem prodPresentations_symm_apply {α β : Type*} (R₁ : Set (FreeGroup α))
    (R₂ : Set (FreeGroup β)) (p : PresentedGroup R₁ × PresentedGroup R₂) :
    (prodPresentations R₁ R₂).symm p =
      PresentedGroup.map (FreeGroup.map Sum.inl) (t := prodRelators R₁ R₂)
          (fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inl ⟨r, hr, rfl⟩))) p.1 *
        PresentedGroup.map (FreeGroup.map Sum.inr) (t := prodRelators R₁ R₂)
          (fun r hr ↦ mem_prodRelators_iff.mpr (Or.inl (Or.inr ⟨r, hr, rfl⟩))) p.2 := by
  rw [prodPresentations, MonoidHom.toMulEquiv_symm_apply]; rfl

end PresentedGroup

namespace Group.Presentation

section CoprodAndProd

variable {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]

/-- **Free Product Presentation**: given presentations `P₁` of `G₁` and `P₂` of `G₂`, the disjoint
union `ι₁ ⊕ ι₂` and the union of embedded relators present `Monoid.Coprod G₁ G₂`. -/
noncomputable def coprod (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) :
    Presentation (Monoid.Coprod G₁ G₂) (ι₁ ⊕ ι₂) :=
  let R := FreeGroup.map Sum.inl '' P₁.rel ∪ FreeGroup.map Sum.inr '' P₂.rel
  let e : PresentedGroup R ≃* Monoid.Coprod G₁ G₂ :=
    (PresentedGroup.coprodPresentations P₁.rel P₂.rel).trans
      (MulEquiv.coprodCongr P₁.presentedGroupEquiv P₂.presentedGroupEquiv)
  have hval : Sum.elim (Monoid.Coprod.inl ∘ P₁.val) (Monoid.Coprod.inr ∘ P₂.val) =
      ⇑(e : PresentedGroup R →* Monoid.Coprod G₁ G₂) ∘ PresentedGroup.of := by
    funext x; cases x <;> simp [e, R, PresentedGroup.coprodPresentations, PresentedGroup.toCoprod]
  { val := Sum.elim (Monoid.Coprod.inl ∘ P₁.val) (Monoid.Coprod.inr ∘ P₂.val)
    closure_eq_top := by
      rw [hval, Set.range_comp,
        ← MonoidHom.map_closure (e : PresentedGroup R →* Monoid.Coprod G₁ G₂),
        PresentedGroup.closure_range_of, Subgroup.map_top_of_surjective _ e.surjective]
    rel := R
    lift_ker_eq_normalClosure := by
      have hlift : FreeGroup.lift
          (Sum.elim (Monoid.Coprod.inl ∘ P₁.val) (Monoid.Coprod.inr ∘ P₂.val)) =
          (e : PresentedGroup R →* Monoid.Coprod G₁ G₂).comp (PresentedGroup.mk R) := by
        refine FreeGroup.ext_hom _ _ fun x ↦ ?_
        rw [FreeGroup.lift_apply_of, hval, Function.comp_apply, MonoidHom.comp_apply]
        rfl
      rw [Generators.lift, hlift, MonoidHom.ker_mulEquiv_comp]
      ext w; exact PresentedGroup.mk_eq_one_iff }

/-- `Group.Presentation.coprod` evaluates left generators `Sum.inl i` via `Monoid.Coprod.inl`. -/
@[simp, grind =]
theorem coprod_val_inl (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) (i : ι₁) :
    (P₁.coprod P₂).val (Sum.inl i) = Monoid.Coprod.inl (P₁.val i) := by rw [coprod]; rfl

/-- `Group.Presentation.coprod` evaluates right generators `Sum.inr j` via `Monoid.Coprod.inr`. -/
@[simp, grind =]
theorem coprod_val_inr (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) (j : ι₂) :
    (P₁.coprod P₂).val (Sum.inr j) = Monoid.Coprod.inr (P₂.val j) := by rw [coprod]; rfl

/-- The relator set of `P₁.coprod P₂` is the union of the embedded relator sets of `P₁` and
`P₂`. -/
@[simp, grind =]
theorem coprod_rel (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) :
    (P₁.coprod P₂).rel = FreeGroup.map Sum.inl '' P₁.rel ∪ FreeGroup.map Sum.inr '' P₂.rel := by
  rw [coprod]

/-- **Direct Product Presentation**: given presentations `P₁` of `G₁` and `P₂` of `G₂`, the
disjoint union `ι₁ ⊕ ι₂` together with `PresentedGroup.prodRelators P₁.rel P₂.rel` presents
`G₁ × G₂`. -/
noncomputable def prod (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) :
    Presentation (G₁ × G₂) (ι₁ ⊕ ι₂) :=
  let R := PresentedGroup.prodRelators P₁.rel P₂.rel
  let e : PresentedGroup R ≃* G₁ × G₂ :=
    (PresentedGroup.prodPresentations P₁.rel P₂.rel).trans
      (MulEquiv.prodCongr P₁.presentedGroupEquiv P₂.presentedGroupEquiv)
  have hval : Sum.elim (MonoidHom.inl G₁ G₂ ∘ P₁.val) (MonoidHom.inr G₁ G₂ ∘ P₂.val) =
      ⇑(e : PresentedGroup R →* G₁ × G₂) ∘ PresentedGroup.of := by
    funext x
    cases x with
    | inl i =>
      change (P₁.val i, 1) = e (PresentedGroup.of (Sum.inl i))
      rw [MulEquiv.trans_apply, PresentedGroup.prodPresentations_of_inl]
      exact Prod.ext (P₁.presentedGroupEquiv_of i).symm P₂.presentedGroupEquiv.map_one.symm
    | inr j =>
      change (1, P₂.val j) = e (PresentedGroup.of (Sum.inr j))
      rw [MulEquiv.trans_apply, PresentedGroup.prodPresentations_of_inr]
      exact Prod.ext P₁.presentedGroupEquiv.map_one.symm (P₂.presentedGroupEquiv_of j).symm
  { val := Sum.elim (MonoidHom.inl G₁ G₂ ∘ P₁.val) (MonoidHom.inr G₁ G₂ ∘ P₂.val)
    closure_eq_top := by
      rw [hval, Set.range_comp, ← MonoidHom.map_closure (e : PresentedGroup R →* G₁ × G₂),
        PresentedGroup.closure_range_of, Subgroup.map_top_of_surjective _ e.surjective]
    rel := R
    lift_ker_eq_normalClosure := by
      have hlift : FreeGroup.lift
          (Sum.elim (MonoidHom.inl G₁ G₂ ∘ P₁.val) (MonoidHom.inr G₁ G₂ ∘ P₂.val)) =
          (e : PresentedGroup R →* G₁ × G₂).comp (PresentedGroup.mk R) := by
        refine FreeGroup.ext_hom _ _ fun x ↦ ?_
        rw [FreeGroup.lift_apply_of, hval, Function.comp_apply, MonoidHom.comp_apply]
        rfl
      rw [Generators.lift, hlift, MonoidHom.ker_mulEquiv_comp]
      ext w; exact PresentedGroup.mk_eq_one_iff }

/-- `Group.Presentation.prod` evaluates left generators `Sum.inl i` to `(P₁.val i, 1)`. -/
@[simp, grind =]
theorem prod_val_inl (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) (i : ι₁) :
    (P₁.prod P₂).val (Sum.inl i) = (P₁.val i, 1) := by rw [prod]; rfl

/-- `Group.Presentation.prod` evaluates right generators `Sum.inr j` to `(1, P₂.val j)`. -/
@[simp, grind =]
theorem prod_val_inr (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) (j : ι₂) :
    (P₁.prod P₂).val (Sum.inr j) = (1, P₂.val j) := by rw [prod]; rfl

/-- The relator set of `P₁.prod P₂` is `PresentedGroup.prodRelators P₁.rel P₂.rel`. -/
@[simp, grind =]
theorem prod_rel (P₁ : Presentation G₁ ι₁) (P₂ : Presentation G₂ ι₂) :
    (P₁.prod P₂).rel = PresentedGroup.prodRelators P₁.rel P₂.rel := by rw [prod]

end CoprodAndProd

end Group.Presentation

namespace TauCeti.GroupPresentation

/-- The total compiled length of an auditable presentation equals the sum of the structural lengths
`Relator.length` of its transcribed relator expressions. -/
theorem totalLength_eq_sum_map_length (P : GroupPresentation) :
    P.totalLength = (P.transcribed.map Relator.length).sum := by
  rw [P.totalLength_def, P.relators_def, List.map_map]
  have hcomp : List.length ∘ (@Relator.toWord (Fin P.generatorCount)) = Relator.length :=
    funext Relator.length_toWord
  rw [hcomp]

/-- The free-group relator set of an auditable `GroupPresentation` is finite. -/
theorem finite_relatorSet (P : GroupPresentation) : P.relatorSet.Finite := by
  have heq : P.relatorSet = Relator.toFreeGroup '' {t | t ∈ P.transcribed} := by ext r; simp
  rw [heq]; exact (List.finite_toSet P.transcribed).image Relator.toFreeGroup

/-- The number of distinct free-group relators in `P.relatorSet` is at most the number of
transcribed relator expressions. -/
theorem ncard_relatorSet_le (P : GroupPresentation) :
    P.relatorSet.ncard ≤ P.transcribed.length := by
  let S : Set (Relator (Fin P.generatorCount)) := (P.transcribed.toFinset : Set _)
  have heq : P.relatorSet = Relator.toFreeGroup '' S := by ext r; simp [S]
  rw [heq]
  calc
    (Relator.toFreeGroup '' S).ncard
      ≤ S.ncard := Set.ncard_image_le (Finset.finite_toSet P.transcribed.toFinset)
    _ = P.transcribed.toFinset.card := Set.ncard_coe_finset P.transcribed.toFinset
    _ ≤ P.transcribed.length := List.toFinset_card_le P.transcribed

/-- Under `P.matchesMetadata`, `P.relatorSet.ncard` is bounded by `P.expectedRelatorCount`. -/
theorem ncard_relatorSet_le_expected (P : GroupPresentation) (h : P.matchesMetadata) :
    P.relatorSet.ncard ≤ P.expectedRelatorCount := by
  rw [← P.matchesMetadata_iff.mp h]; exact P.ncard_relatorSet_le

/-- Every auditable `TauCeti.GroupPresentation` induces a canonical Mathlib
`Group.Presentation P.Group (Fin P.generatorCount)` with relator set `P.relatorSet`. -/
def toPresentation (P : GroupPresentation) :
    _root_.Group.Presentation P.Group (Fin P.generatorCount) :=
  _root_.Group.Presentation.presentedGroup P.relatorSet

/-- The generator map of `P.toPresentation` is `PresentedGroup.of`. -/
@[simp, grind =]
theorem toPresentation_val (P : GroupPresentation) :
    P.toPresentation.val = PresentedGroup.of := by
  rw [toPresentation, _root_.Group.Presentation.presentedGroup_val]

/-- The relator set of `P.toPresentation` is `P.relatorSet`. -/
@[simp, grind =]
theorem toPresentation_rel (P : GroupPresentation) :
    P.toPresentation.rel = P.relatorSet := by
  rw [toPresentation, _root_.Group.Presentation.presentedGroup_rel]

/-- The group defined by an auditable `TauCeti.GroupPresentation` is finitely presented. -/
instance instIsFinitelyPresented (P : GroupPresentation) :
    _root_.Group.IsFinitelyPresented P.Group :=
  P.toPresentation.isFinitelyPresented P.finite_relatorSet

/-- Transport an auditable `TauCeti.GroupPresentation` along an isomorphism `e : P.Group ≃* G` to a
concrete `Group.Presentation G (Fin P.generatorCount)`. -/
def presentationOfMulEquiv (P : GroupPresentation) {G : Type*} [_root_.Group G]
    (e : P.Group ≃* G) : _root_.Group.Presentation G (Fin P.generatorCount) :=
  P.toPresentation.ofMulEquiv e

/-- The generator map of `P.presentationOfMulEquiv e` is `e ∘ PresentedGroup.of`. -/
@[simp, grind =]
theorem presentationOfMulEquiv_val (P : GroupPresentation) {G : Type*} [_root_.Group G]
    (e : P.Group ≃* G) :
    (P.presentationOfMulEquiv e).val = e ∘ PresentedGroup.of := by
  rw [presentationOfMulEquiv, _root_.Group.Presentation.ofMulEquiv_val, toPresentation_val]

/-- The relator set of `P.presentationOfMulEquiv e` is `P.relatorSet`. -/
@[simp, grind =]
theorem presentationOfMulEquiv_rel (P : GroupPresentation) {G : Type*} [_root_.Group G]
    (e : P.Group ≃* G) :
    (P.presentationOfMulEquiv e).rel = P.relatorSet := by
  rw [presentationOfMulEquiv, _root_.Group.Presentation.ofMulEquiv_rel, toPresentation_rel]

end TauCeti.GroupPresentation

namespace PresentedGroup

private def cyclicZModEquiv (d : ℕ) [NeZero d] :
    PresentedGroup ({FreeGroup.of () ^ d} : Set (FreeGroup Unit)) ≃* Multiplicative (ZMod d) := by
  let R : Set (FreeGroup Unit) := {FreeGroup.of () ^ d}
  have hpow_mod (g : PresentedGroup R) (hg : g ^ d = 1) (n : ℕ) : g ^ (n % d) = g ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hg, one_pow, one_mul]
  have hgd : (of () : PresentedGroup R) ^ d = 1 := by
    rw [of, ← map_pow]; exact one_of_mem rfl
  have hf : ∀ r ∈ R, FreeGroup.lift (fun _ : Unit ↦ Multiplicative.ofAdd (1 : ZMod d)) r = 1 := by
    rintro _ ⟨rfl⟩
    rw [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
  let fwd : PresentedGroup R →* Multiplicative (ZMod d) := toGroup hf
  let inv : Multiplicative (ZMod d) →* PresentedGroup R :=
    { toFun := fun x ↦ of () ^ x.toAdd.val
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, ZMod.val_add, hpow_mod _ hgd, pow_add] }
  refine MonoidHom.toMulEquiv fwd inv (ext fun ⟨⟩ ↦ ?_) (MonoidHom.ext fun x ↦ ?_)
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    change of () ^ (Multiplicative.toAdd (fwd (of ()))).val = _
    rw [toGroup.of, toAdd_ofAdd, ← Nat.cast_one (R := ZMod d), ZMod.val_natCast,
      hpow_mod _ hgd, pow_one]
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    change fwd (of () ^ x.toAdd.val) = x
    rw [map_pow, toGroup.of, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Concrete `[Nontrivial]` witness for `PresentedGroup.prodPresentations` on the cyclic factors
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, establishing the canonical isomorphisms onto
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ and
$\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem nontrivial_prodPresentations_zmod_two_three :
    let R₂ : Set (FreeGroup Unit) := {FreeGroup.of () ^ 2}
    let R₃ : Set (FreeGroup Unit) := {FreeGroup.of () ^ 3}
    Nontrivial (PresentedGroup (prodRelators R₂ R₃)) ∧
      Nonempty (PresentedGroup (prodRelators R₂ R₃) ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) ∧
      Nonempty (PresentedGroup (prodRelators R₂ R₃) ≃* Multiplicative (ZMod 6)) := by
  intro R₂ R₃
  let e₂₃ : PresentedGroup (prodRelators R₂ R₃) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
    (prodPresentations R₂ R₃).trans (MulEquiv.prodCongr (cyclicZModEquiv 2) (cyclicZModEquiv 3))
  let e₆ : Multiplicative (ZMod 2) × Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 6) :=
    (MulEquiv.prodMultiplicative (G := ZMod 2) (H := ZMod 3)).symm.trans
      ((ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).symm.toAddEquiv.toMultiplicative)
  have : Nontrivial (Multiplicative (ZMod 6)) := ⟨⟨.ofAdd 0, .ofAdd 1, by decide⟩⟩
  exact ⟨(e₂₃.trans e₆).toEquiv.nontrivial, ⟨e₂₃⟩, ⟨e₂₃.trans e₆⟩⟩

end PresentedGroup

namespace Group

/-- Concrete `[Nontrivial]` non-abelian witness for the multiplication-table presentation on
$S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$, proving the exact relator cardinality
`(mulTableRelators (Equiv.Perm (Fin 3))).ncard = 31`. -/
theorem nontrivial_presentedGroup_mulTable_perm_fin_three :
    Nontrivial (PresentedGroup (mulTableRelators (Equiv.Perm (Fin 3)))) ∧
      (mulTableRelators (Equiv.Perm (Fin 3))).ncard = 31 := by
  refine ⟨(presentedGroupMulTableEquiv (Equiv.Perm (Fin 3))).toEquiv.nontrivial, ?_⟩
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  rw [ncard_mulTableRelators, hcard]

end Group

end
