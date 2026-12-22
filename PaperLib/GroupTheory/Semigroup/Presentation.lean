module

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.FreeMonoid.FreeSemigroup

/-!
# Semigroup and Monoid Presentations, Adian Cycle-Freeness, and Disjoint-Alphabet Factorization

Foundations for positive semigroup presentations $\langle X \mid R \rangle$, monoid presentations,
left/right presentation multigraphs, Adian's cycle-freeness condition, the canonical map into the
presented group, and disjoint-alphabet word factorization.

## Main declarations

- `FreeSemigroup.toList`, `firstLetter`, `lastLetter`, `reverse`, `toFreeGroup`, `inlHom`,
  `inrHom`, `exists_inl_mul_inr_of_comm_le_one_left`, `exists_inl_mul_inr_of_comm_le_one_right`,
  `not_exists_inl_mul_inr_yx_eq_xxyy`.
- `SemigroupPresentation.con`, `reverseRels`, `groupRels`, `leftPair`, `rightPair`, `IsLeftNoLoops`,
  `IsLeftNoMultiEdges`, `leftSimpleGraph`, `IsLeftCycleFree`, `IsRightNoLoops`,
  `IsRightNoMultiEdges`, `rightSimpleGraph`, `IsRightCycleFree`, `IsCycleFree`,
  `isRightCycleFree_iff_left_reverse`, `isCycleFree_iff_reverse`, `isCycleFree_singleton_iff`.
- `PresentedSemigroup`, `mk`, `of`, `lift`, `liftEquiv`, `mulEquivOfKer`, `opMulEquivReverse`,
  `toPresentedGroup`, `toGroup`, `toGroup_comp_toPresentedGroup`.
- `PresentedMonoid.lift_mk`, `PresentedMonoid.liftEquiv`, `PresentedMonoid.mulEquivOfKer`.
- `FreeMonoid.inlHom`, `FreeMonoid.inrHom`, `FreeMonoid.exists_inl_mul_inr_of_comm_le_one_left`,
  `FreeMonoid.exists_inl_mul_inr_of_comm_le_one_right`, `FreeMonoid.conGen_yx_eq_xxyy_yxx_iff`,
  `FreeMonoid.not_exists_inl_mul_inr_yx_eq_xxyy`.

## References

* Jorge Almeida, Ondřej Klíma, *Binary patterns in the Prouhet-Thue-Morse sequence*,
  arXiv:1904.07137 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v

/-! ### 1. Word Endpoints and Reversal on `FreeSemigroup` -/

namespace FreeSemigroup
section WordAPI
variable {X : Type u}

/-- The nonempty underlying list of letters of a word in `FreeSemigroup X`. -/
def toList (w : FreeSemigroup X) : List X := w.head :: w.tail

lemma toList_def (w : FreeSemigroup X) : w.toList = w.head :: w.tail := rfl

@[simp, grind =] lemma toList_of (x : X) : (of x).toList = [x] := rfl

@[simp, grind =] lemma toList_mul (u v : FreeSemigroup X) :
    (u * v).toList = u.toList ++ v.toList := rfl

@[simp, grind .] lemma toList_ne_nil (w : FreeSemigroup X) : w.toList ≠ [] :=
  List.cons_ne_nil w.head w.tail

@[simp, grind =] lemma length_toList (w : FreeSemigroup X) : w.toList.length = w.length := rfl

lemma toList_injective : Function.Injective (@toList X) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
  simp only [toList_def, List.cons.injEq] at h; exact FreeSemigroup.ext h.1 h.2

/-- The leftmost (first) letter of a word in `FreeSemigroup X`. -/
def firstLetter (w : FreeSemigroup X) : X := w.head

lemma firstLetter_def (w : FreeSemigroup X) : w.firstLetter = w.head := rfl

/-- The rightmost (last) letter of a word in `FreeSemigroup X`. -/
def lastLetter (w : FreeSemigroup X) : X := w.tail.getLastD w.head

lemma lastLetter_def (w : FreeSemigroup X) : w.lastLetter = w.tail.getLastD w.head := rfl

@[simp, grind =] lemma firstLetter_of (x : X) : (of x).firstLetter = x := rfl

@[simp, grind =] lemma lastLetter_of (x : X) : (of x).lastLetter = x := rfl

@[simp, grind =] lemma firstLetter_mul (u v : FreeSemigroup X) :
    (u * v).firstLetter = u.firstLetter := rfl

@[simp, grind =] lemma lastLetter_mul (u v : FreeSemigroup X) :
    (u * v).lastLetter = v.lastLetter := by
  rcases u with ⟨hd, tl⟩; simp only [lastLetter_def, tail_mul, head_mul]
  induction tl generalizing hd with
  | nil => simp only [List.nil_append, List.getLastD_cons]
  | cons a as ih => rw [List.cons_append, List.getLastD_cons]; exact ih a

lemma firstLetter_eq_toList_head (w : FreeSemigroup X) :
    w.firstLetter = w.toList.head w.toList_ne_nil := rfl

lemma lastLetter_eq_toList_getLast (w : FreeSemigroup X) :
    w.lastLetter = w.toList.getLast w.toList_ne_nil := by
  rcases w with ⟨hd, tl⟩; induction tl generalizing hd with
  | nil => rfl
  | cons a as ih =>
    change (a :: as).getLastD hd = (hd :: a :: as).getLast _
    rw [List.getLastD_cons, List.getLast_cons (List.cons_ne_nil a as)]; exact ih a

/-- Reversal of a word in `FreeSemigroup X`, reversing the order of its letters. -/
def reverse (w : FreeSemigroup X) : FreeSemigroup X :=
  MulOpposite.unop (FreeSemigroup.lift (fun x ↦ MulOpposite.op (of x)) w)

lemma reverse_def (w : FreeSemigroup X) :
    w.reverse = MulOpposite.unop (FreeSemigroup.lift (fun x ↦ MulOpposite.op (of x)) w) := rfl

@[simp, grind =] lemma reverse_of (x : X) : (of x).reverse = of x := rfl

@[simp, grind =] lemma reverse_mul (u v : FreeSemigroup X) :
    (u * v).reverse = v.reverse * u.reverse := by
  simp only [reverse_def, map_mul, MulOpposite.unop_mul]

@[simp, grind =] lemma reverse_reverse (w : FreeSemigroup X) : w.reverse.reverse = w := by
  induction w using FreeSemigroup.recOnMul <;> simp only [reverse_mul, reverse_of, *]

lemma reverse_injective : Function.Injective (@reverse X) :=
  Function.LeftInverse.injective reverse_reverse

@[simp, grind =] lemma firstLetter_reverse (w : FreeSemigroup X) :
    w.reverse.firstLetter = w.lastLetter := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy => simp only [reverse_mul, reverse_of, firstLetter_mul, lastLetter_mul, ihy]

@[simp, grind =] lemma lastLetter_reverse (w : FreeSemigroup X) :
    w.reverse.lastLetter = w.firstLetter := by
  simpa only [reverse_reverse] using (firstLetter_reverse w.reverse).symm

@[simp, grind =] lemma length_reverse (w : FreeSemigroup X) : w.reverse.length = w.length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy => simp only [reverse_mul, reverse_of, length_mul, length_of, ihy, Nat.add_comm]

@[simp, grind =] lemma toList_reverse (w : FreeSemigroup X) :
    w.reverse.toList = w.toList.reverse := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl | ih2 _ _ _ ihy => simp [ihy]
end WordAPI

section ToFreeGroup
variable {X : Type u}
/-- The canonical semigroup homomorphism from `FreeSemigroup X` into `FreeGroup X`. -/
def toFreeGroup : FreeSemigroup X →ₙ* FreeGroup X := FreeSemigroup.lift FreeGroup.of

lemma toFreeGroup_def : (@toFreeGroup X) = FreeSemigroup.lift FreeGroup.of := rfl

@[simp, grind =] lemma toFreeGroup_of (x : X) : toFreeGroup (of x) = FreeGroup.of x := rfl

lemma lift_comp_toFreeGroup {G : Type v} [Group G] (f : X → G) (w : FreeSemigroup X) :
    FreeGroup.lift f (toFreeGroup w) = FreeSemigroup.lift f w := by
  induction w using FreeSemigroup.recOnMul <;>
    simp only [map_mul, toFreeGroup_of, FreeGroup.lift_apply_of, FreeSemigroup.lift_of, *]
end ToFreeGroup
end FreeSemigroup

/-! ### 2. Positive Semigroup Presentations -/

namespace SemigroupPresentation
variable {X : Type u}

/-- The congruence relation on `FreeSemigroup X` generated by a set of positive relations `R`. -/
def con (R : Set (FreeSemigroup X × FreeSemigroup X)) : Con (FreeSemigroup X) :=
  conGen (fun u v ↦ (u, v) ∈ R)

lemma con_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    con R = conGen (fun u v ↦ (u, v) ∈ R) := rfl

lemma con_of_mem {R : Set (FreeSemigroup X × FreeSemigroup X)} {u v : FreeSemigroup X}
    (h : (u, v) ∈ R) : con R u v := ConGen.Rel.of u v h

/-- Reversal of a set of positive semigroup relations: `{p | ∃ u v, (u, v) ∈ R ∧ p = ...}`. -/
def reverseRels (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    Set (FreeSemigroup X × FreeSemigroup X) :=
  {p | ∃ u v, (u, v) ∈ R ∧ p = (u.reverse, v.reverse)}

lemma reverseRels_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    reverseRels R = {p | ∃ u v, (u, v) ∈ R ∧ p = (u.reverse, v.reverse)} := rfl

@[simp, grind =] lemma mem_reverseRels_iff {R : Set (FreeSemigroup X × FreeSemigroup X)}
    {u v : FreeSemigroup X} : (u, v) ∈ reverseRels R ↔ (u.reverse, v.reverse) ∈ R :=
  ⟨fun ⟨_, _, hmem, hEq⟩ ↦ by cases hEq; simpa only [FreeSemigroup.reverse_reverse] using hmem,
    fun hmem ↦ ⟨u.reverse, v.reverse, hmem, by simp only [FreeSemigroup.reverse_reverse]⟩⟩

@[simp, grind =] lemma reverseRels_reverseRels (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    reverseRels (reverseRels R) = R := by
  ext ⟨u, v⟩; simp only [mem_reverseRels_iff, FreeSemigroup.reverse_reverse]

/-- Group relators `toFreeGroup u * (toFreeGroup v)⁻¹` in `FreeGroup X` corresponding to `R`. -/
def groupRels (R : Set (FreeSemigroup X × FreeSemigroup X)) : Set (FreeGroup X) :=
  {g | ∃ u v, (u, v) ∈ R ∧ g = FreeSemigroup.toFreeGroup u * (FreeSemigroup.toFreeGroup v)⁻¹}

lemma groupRels_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    groupRels R = {g | ∃ u v, (u, v) ∈ R ∧
      g = FreeSemigroup.toFreeGroup u * (FreeSemigroup.toFreeGroup v)⁻¹} := rfl

@[simp, grind =] lemma mem_groupRels_iff {R : Set (FreeSemigroup X × FreeSemigroup X)}
    {g : FreeGroup X} : g ∈ groupRels R ↔ ∃ u v, (u, v) ∈ R ∧
      g = FreeSemigroup.toFreeGroup u * (FreeSemigroup.toFreeGroup v)⁻¹ := Iff.rfl
end SemigroupPresentation

/-- The semigroup presented by generators `X` and positive defining relations `R`. -/
def PresentedSemigroup {X : Type u} (R : Set (FreeSemigroup X × FreeSemigroup X)) : Type u :=
  (SemigroupPresentation.con R).Quotient

namespace PresentedSemigroup
section Basic
variable {X : Type u} (R : Set (FreeSemigroup X × FreeSemigroup X))
lemma def_eq : PresentedSemigroup R = (SemigroupPresentation.con R).Quotient := rfl

/-- Semigroup structure on `PresentedSemigroup R`. -/
instance instSemigroup : Semigroup (PresentedSemigroup R) :=
  inferInstanceAs <| Semigroup (SemigroupPresentation.con R).Quotient

/-- The canonical quotient semigroup homomorphism `FreeSemigroup X →ₙ* PresentedSemigroup R`. -/
def mk : FreeSemigroup X →ₙ* PresentedSemigroup R := (SemigroupPresentation.con R).mkMulHom

lemma mk_def : mk R = (SemigroupPresentation.con R).mkMulHom := rfl

/-- The canonical generator map `X → PresentedSemigroup R`. -/
def of (x : X) : PresentedSemigroup R := mk R (FreeSemigroup.of x)

lemma of_def (x : X) : of R x = mk R (FreeSemigroup.of x) := rfl

@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : PresentedSemigroup R → Prop} (q : PresentedSemigroup R)
    (h : ∀ w : FreeSemigroup X, C (mk R w)) : C q := Quotient.ind h q

/-- The canonical quotient map `PresentedSemigroup.mk R` is surjective. -/
theorem surjective_mk : Function.Surjective (mk R) := Quotient.mk''_surjective

variable {R}
@[simp, grind =] lemma mk_of (x : X) : mk R (FreeSemigroup.of x) = of R x := rfl

lemma mk_eq_mk_iff {u v : FreeSemigroup X} :
    mk R u = mk R v ↔ SemigroupPresentation.con R u v := Quotient.eq

lemma mk_eq_mk_of_mem {u v : FreeSemigroup X} (h : (u, v) ∈ R) : mk R u = mk R v :=
  mk_eq_mk_iff.mpr (SemigroupPresentation.con_of_mem h)

/-- Two semigroup homomorphisms out of `PresentedSemigroup R` agree iff they agree on `of R x`. -/
@[ext] theorem ext {S : Type v} [Semigroup S] {φ ψ : PresentedSemigroup R →ₙ* S}
    (h : ∀ x : X, φ (of R x) = ψ (of R x)) : φ = ψ := by
  have hcomp : φ.comp (mk R) = ψ.comp (mk R) := FreeSemigroup.hom_ext (funext h)
  ext q; induction q using PresentedSemigroup.inductionOn with
  | h w => exact DFunLike.congr_fun hcomp w
end Basic

section UniversalProperty
variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)} {S : Type v} [Semigroup S]

/-- Universal lift of `f : X → S` respecting `R` to `PresentedSemigroup R →ₙ* S`. -/
def lift (f : X → S)
    (hf : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v) :
    PresentedSemigroup R →ₙ* S where
  toFun q := Con.liftOn q (FreeSemigroup.lift f) fun _ _ hab ↦
    (Con.conGen_le (c := Con.ker (FreeSemigroup.lift f))).mpr (fun u v huv ↦ hf u v huv) hab
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun w₁ w₂ ↦ map_mul (FreeSemigroup.lift f) w₁ w₂

lemma lift_mk (f : X → S)
    (hf : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v)
    (w : FreeSemigroup X) : lift f hf (mk R w) = FreeSemigroup.lift f w := rfl

@[simp, grind =] lemma lift_of (f : X → S)
    (hf : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v) (x : X) :
    lift f hf (of R x) = f x := rfl

@[simp] lemma lift_comp_mk (f : X → S)
    (hf : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v) :
    (lift f hf).comp (mk R) = FreeSemigroup.lift f := by ext; rfl

lemma lift_unique (f : X → S)
    (hf : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v)
    (g : PresentedSemigroup R →ₙ* S) (hg : ∀ x : X, g (of R x) = f x) : g = lift f hf :=
  PresentedSemigroup.ext fun x ↦ by rw [hg, lift_of]

/-- Universal property equivalence for `PresentedSemigroup R →ₙ* S`. -/
def liftEquiv : (PresentedSemigroup R →ₙ* S) ≃
    {f : X → S // ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v} where
  toFun φ := ⟨fun x ↦ φ (of R x), fun _ _ huv ↦ by
    rw [show FreeSemigroup.lift (fun x ↦ φ (of R x)) = φ.comp (mk R) from
      FreeSemigroup.hom_ext rfl]; exact congrArg φ (mk_eq_mk_of_mem huv)⟩
  invFun f := lift f.val f.property
  left_inv _ := PresentedSemigroup.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] lemma liftEquiv_apply (φ : PresentedSemigroup R →ₙ* S) (x : X) :
    (liftEquiv φ).val x = φ (of R x) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply_of
    (f : {f : X → S // ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v})
    (x : X) : liftEquiv.symm f (of R x) = f.val x := rfl
end UniversalProperty

section OppositeDuality
variable {X : Type u} (R : Set (FreeSemigroup X × FreeSemigroup X))

private lemma lift_op_eq_op_mk_reverse {R' : Set (FreeSemigroup X × FreeSemigroup X)}
    (w : FreeSemigroup X) : FreeSemigroup.lift (fun x ↦ MulOpposite.op (of R' x)) w =
      MulOpposite.op (mk R' w.reverse) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy => simp only [map_mul, FreeSemigroup.lift_of, FreeSemigroup.reverse_mul,
      FreeSemigroup.reverse_of, MulOpposite.op_mul, ihy, mk_of]

/-- Word-reversal isomorphism `(PresentedSemigroup R)ᵐᵒᵖ ≃* PresentedSemigroup (reverseRels R)`. -/
def opMulEquivReverse :
    (PresentedSemigroup R)ᵐᵒᵖ ≃* PresentedSemigroup (SemigroupPresentation.reverseRels R) :=
  let R' := SemigroupPresentation.reverseRels R
  let fwd0 : PresentedSemigroup R →ₙ* (PresentedSemigroup R')ᵐᵒᵖ :=
    lift (fun x ↦ MulOpposite.op (of R' x)) fun u v huv ↦ by
      rw [lift_op_eq_op_mk_reverse, lift_op_eq_op_mk_reverse]
      exact congrArg MulOpposite.op (mk_eq_mk_of_mem ⟨u, v, huv, rfl⟩)
  let fwd : (PresentedSemigroup R)ᵐᵒᵖ →ₙ* PresentedSemigroup R' :=
    { toFun := fun q ↦ MulOpposite.unop (fwd0 (MulOpposite.unop q))
      map_mul' := fun _ _ ↦ by simp only [MulOpposite.unop_mul, map_mul] }
  let bwd0 : PresentedSemigroup R' →ₙ* (PresentedSemigroup R)ᵐᵒᵖ :=
    lift (fun x ↦ MulOpposite.op (of R x)) fun _ _ huv ↦ by
      rw [lift_op_eq_op_mk_reverse, lift_op_eq_op_mk_reverse]
      exact congrArg _ (mk_eq_mk_of_mem (SemigroupPresentation.mem_reverseRels_iff.mp huv))
  MulHom.toMulEquiv fwd bwd0 (by
      ext q; induction q using MulOpposite.rec' with | h q =>
      induction q using PresentedSemigroup.inductionOn with | h w =>
      change bwd0 (MulOpposite.unop (fwd0 (mk R w))) = MulOpposite.op (mk R w)
      rw [show fwd0 (mk R w) = MulOpposite.op (mk R' w.reverse) from lift_op_eq_op_mk_reverse w,
        MulOpposite.unop_op]
      change FreeSemigroup.lift (fun x ↦ MulOpposite.op (of R x)) w.reverse = _
      rw [lift_op_eq_op_mk_reverse, FreeSemigroup.reverse_reverse])
    (PresentedSemigroup.ext fun _ ↦ rfl)

@[simp, grind =] lemma opMulEquivReverse_apply_op_of (x : X) :
    opMulEquivReverse R (MulOpposite.op (of R x)) =
      of (SemigroupPresentation.reverseRels R) x := rfl

@[simp, grind =] lemma opMulEquivReverse_apply_op_mk (w : FreeSemigroup X) :
    opMulEquivReverse R (MulOpposite.op (mk R w)) =
      mk (SemigroupPresentation.reverseRels R) w.reverse := by
  change MulOpposite.unop (FreeSemigroup.lift
    (fun x ↦ MulOpposite.op (of (SemigroupPresentation.reverseRels R) x)) w) = _
  rw [lift_op_eq_op_mk_reverse, MulOpposite.unop_op]

@[simp, grind =] lemma opMulEquivReverse_symm_apply_of (x : X) :
    (opMulEquivReverse R).symm (of (SemigroupPresentation.reverseRels R) x) =
      MulOpposite.op (of R x) := rfl

@[simp, grind =] lemma opMulEquivReverse_symm_apply_mk (w : FreeSemigroup X) :
    (opMulEquivReverse R).symm (mk (SemigroupPresentation.reverseRels R) w) =
      MulOpposite.op (mk R w.reverse) := lift_op_eq_op_mk_reverse w
end OppositeDuality

/-! ### 3. Canonical Homomorphism into `PresentedGroup` -/

section ToPresentedGroup
variable {X : Type u} (R : Set (FreeSemigroup X × FreeSemigroup X))

private lemma lift_presentedGroup_of_eq_mk_toFreeGroup (w : FreeSemigroup X) :
    FreeSemigroup.lift (fun x ↦ PresentedGroup.of (rels := SemigroupPresentation.groupRels R) x) w =
      PresentedGroup.mk (SemigroupPresentation.groupRels R) (FreeSemigroup.toFreeGroup w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy =>
    simp only [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toFreeGroup_of, ihy]; rfl

/-- Canonical semigroup homomorphism into `PresentedGroup (SemigroupPresentation.groupRels R)`. -/
def toPresentedGroup :
    PresentedSemigroup R →ₙ* PresentedGroup (SemigroupPresentation.groupRels R) :=
  lift (fun x ↦ PresentedGroup.of x) fun u v huv ↦ by
    rw [lift_presentedGroup_of_eq_mk_toFreeGroup, lift_presentedGroup_of_eq_mk_toFreeGroup]
    exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨u, v, huv, rfl⟩

lemma toPresentedGroup_def :
    toPresentedGroup R = lift (fun x ↦ PresentedGroup.of x) (fun u v huv ↦ by
      rw [lift_presentedGroup_of_eq_mk_toFreeGroup, lift_presentedGroup_of_eq_mk_toFreeGroup]
      exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨u, v, huv, rfl⟩) := rfl

@[simp, grind =] lemma toPresentedGroup_of (x : X) :
    toPresentedGroup R (of R x) = PresentedGroup.of x := rfl

@[simp, grind =] lemma toPresentedGroup_mk (w : FreeSemigroup X) : toPresentedGroup R (mk R w) =
    PresentedGroup.mk (SemigroupPresentation.groupRels R) (FreeSemigroup.toFreeGroup w) :=
  lift_presentedGroup_of_eq_mk_toFreeGroup R w

variable {R}
/-- Universal factorization of `φ : PresentedSemigroup R →ₙ* G` into a group `G`. -/
def toGroup {G : Type v} [Group G] (φ : PresentedSemigroup R →ₙ* G) :
    PresentedGroup (SemigroupPresentation.groupRels R) →* G :=
  PresentedGroup.toGroup (f := fun x ↦ φ (of R x)) fun g hg ↦ by
    rcases hg with ⟨u, v, huv, rfl⟩
    rw [map_mul, map_inv, FreeSemigroup.lift_comp_toFreeGroup, FreeSemigroup.lift_comp_toFreeGroup,
      mul_inv_eq_one, show FreeSemigroup.lift (fun x ↦ φ (of R x)) = φ.comp (mk R) from
        FreeSemigroup.hom_ext rfl]
    exact congrArg φ (mk_eq_mk_of_mem huv)

@[simp, grind =] lemma toGroup_of {G : Type v} [Group G] (φ : PresentedSemigroup R →ₙ* G) (x : X) :
    toGroup φ (PresentedGroup.of x) = φ (of R x) := PresentedGroup.toGroup.of _

/-- Any `φ : PresentedSemigroup R →ₙ* G` into a group `G` factors through `toPresentedGroup R`. -/
@[simp] theorem toGroup_comp_toPresentedGroup {G : Type v} [Group G]
    (φ : PresentedSemigroup R →ₙ* G) : (toGroup φ).toMulHom.comp (toPresentedGroup R) = φ :=
  PresentedSemigroup.ext fun x ↦ by
    change toGroup φ (toPresentedGroup R (of R x)) = _; rw [toPresentedGroup_of, toGroup_of]

lemma toGroup_unique {G : Type v} [Group G] (φ : PresentedSemigroup R →ₙ* G)
    (ψ : PresentedGroup (SemigroupPresentation.groupRels R) →* G)
    (hψ : ψ.toMulHom.comp (toPresentedGroup R) = φ) : ψ = toGroup φ :=
  PresentedGroup.ext fun x ↦ by
    have hx : ψ (toPresentedGroup R (of R x)) = φ (of R x) := DFunLike.congr_fun hψ (of R x)
    rw [toPresentedGroup_of] at hx; rw [hx, toGroup_of]
end ToPresentedGroup
end PresentedSemigroup

/-! ### 4. Left and Right Presentation Graphs and Adian Cycle-Freeness -/

namespace SemigroupPresentation
section PresentationGraphs
variable {X : Type u}

/-- The left pair `(u.firstLetter, v.firstLetter)` of a defining relation `(u, v)`. -/
def leftPair (r : FreeSemigroup X × FreeSemigroup X) : X × X := (r.1.firstLetter, r.2.firstLetter)

lemma leftPair_def (r : FreeSemigroup X × FreeSemigroup X) :
    leftPair r = (r.1.firstLetter, r.2.firstLetter) := rfl

@[simp, grind =] lemma leftPair_mk (u v : FreeSemigroup X) :
    leftPair (u, v) = (u.firstLetter, v.firstLetter) := rfl

/-- The right pair `(u.lastLetter, v.lastLetter)` of a defining relation `(u, v)`. -/
def rightPair (r : FreeSemigroup X × FreeSemigroup X) : X × X := (r.1.lastLetter, r.2.lastLetter)

lemma rightPair_def (r : FreeSemigroup X × FreeSemigroup X) :
    rightPair r = (r.1.lastLetter, r.2.lastLetter) := rfl

@[simp, grind =] lemma rightPair_mk (u v : FreeSemigroup X) :
    rightPair (u, v) = (u.lastLetter, v.lastLetter) := rfl

/-- Absence of loops in the left presentation multigraph of `R`. -/
def IsLeftNoLoops (R : Set (FreeSemigroup X × FreeSemigroup X)) : Prop :=
  ∀ r ∈ R, r.1.firstLetter ≠ r.2.firstLetter

lemma isLeftNoLoops_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsLeftNoLoops R = ∀ r ∈ R, r.1.firstLetter ≠ r.2.firstLetter := rfl

@[simp, grind =] lemma isLeftNoLoops_iff {R : Set (FreeSemigroup X × FreeSemigroup X)} :
    IsLeftNoLoops R ↔ ∀ r ∈ R, r.1.firstLetter ≠ r.2.firstLetter := Iff.rfl

/-- Absence of parallel edges in the left presentation multigraph of `R`. -/
def IsLeftNoMultiEdges (R : Set (FreeSemigroup X × FreeSemigroup X)) : Prop :=
  ∀ r₁ ∈ R, ∀ r₂ ∈ R,
    s(r₁.1.firstLetter, r₁.2.firstLetter) = s(r₂.1.firstLetter, r₂.2.firstLetter) → r₁ = r₂

lemma isLeftNoMultiEdges_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsLeftNoMultiEdges R = ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      s(r₁.1.firstLetter, r₁.2.firstLetter) = s(r₂.1.firstLetter, r₂.2.firstLetter) → r₁ = r₂ := rfl

@[simp, grind =] lemma isLeftNoMultiEdges_iff {R : Set (FreeSemigroup X × FreeSemigroup X)} :
    IsLeftNoMultiEdges R ↔ ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      s(r₁.1.firstLetter, r₁.2.firstLetter) = s(r₂.1.firstLetter, r₂.2.firstLetter) → r₁ = r₂ :=
  Iff.rfl

/-- The underlying simple graph of the left presentation multigraph of `R` on vertex set `X`. -/
def leftSimpleGraph (R : Set (FreeSemigroup X × FreeSemigroup X)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ r ∈ R, s(r.1.firstLetter, r.2.firstLetter) = s(x, y)
  symm := ⟨fun _ _ ⟨hne, r, hr, hEq⟩ ↦ ⟨hne.symm, r, hr, hEq.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma leftSimpleGraph_adj {R : Set (FreeSemigroup X × FreeSemigroup X)} {x y : X} :
    (leftSimpleGraph R).Adj x y ↔
      x ≠ y ∧ ∃ r ∈ R, s(r.1.firstLetter, r.2.firstLetter) = s(x, y) := Iff.rfl

/-- Adian's left cycle-freeness condition: no loops, no parallel edges, and acyclic left graph. -/
def IsLeftCycleFree (R : Set (FreeSemigroup X × FreeSemigroup X)) : Prop :=
  IsLeftNoLoops R ∧ IsLeftNoMultiEdges R ∧ (leftSimpleGraph R).IsAcyclic

lemma isLeftCycleFree_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsLeftCycleFree R =
      (IsLeftNoLoops R ∧ IsLeftNoMultiEdges R ∧ (leftSimpleGraph R).IsAcyclic) := rfl

@[simp, grind =] lemma isLeftCycleFree_iff {R : Set (FreeSemigroup X × FreeSemigroup X)} :
    IsLeftCycleFree R ↔ IsLeftNoLoops R ∧ IsLeftNoMultiEdges R ∧ (leftSimpleGraph R).IsAcyclic :=
  Iff.rfl

/-- Absence of loops in the right presentation multigraph of `R`. -/
def IsRightNoLoops (R : Set (FreeSemigroup X × FreeSemigroup X)) : Prop :=
  ∀ r ∈ R, r.1.lastLetter ≠ r.2.lastLetter

lemma isRightNoLoops_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsRightNoLoops R = ∀ r ∈ R, r.1.lastLetter ≠ r.2.lastLetter := rfl

@[simp, grind =] lemma isRightNoLoops_iff {R : Set (FreeSemigroup X × FreeSemigroup X)} :
    IsRightNoLoops R ↔ ∀ r ∈ R, r.1.lastLetter ≠ r.2.lastLetter := Iff.rfl

/-- Absence of parallel edges in the right presentation multigraph of `R`. -/
def IsRightNoMultiEdges (R : Set (FreeSemigroup X × FreeSemigroup X)) : Prop :=
  ∀ r₁ ∈ R, ∀ r₂ ∈ R,
    s(r₁.1.lastLetter, r₁.2.lastLetter) = s(r₂.1.lastLetter, r₂.2.lastLetter) → r₁ = r₂

lemma isRightNoMultiEdges_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsRightNoMultiEdges R = ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      s(r₁.1.lastLetter, r₁.2.lastLetter) = s(r₂.1.lastLetter, r₂.2.lastLetter) → r₁ = r₂ := rfl

@[simp, grind =] lemma isRightNoMultiEdges_iff {R : Set (FreeSemigroup X × FreeSemigroup X)} :
    IsRightNoMultiEdges R ↔ ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      s(r₁.1.lastLetter, r₁.2.lastLetter) = s(r₂.1.lastLetter, r₂.2.lastLetter) → r₁ = r₂ :=
  Iff.rfl

/-- The underlying simple graph of the right presentation multigraph of `R` on vertex set `X`. -/
def rightSimpleGraph (R : Set (FreeSemigroup X × FreeSemigroup X)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ r ∈ R, s(r.1.lastLetter, r.2.lastLetter) = s(x, y)
  symm := ⟨fun _ _ ⟨hne, r, hr, hEq⟩ ↦ ⟨hne.symm, r, hr, hEq.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma rightSimpleGraph_adj {R : Set (FreeSemigroup X × FreeSemigroup X)}
    {x y : X} : (rightSimpleGraph R).Adj x y ↔
      x ≠ y ∧ ∃ r ∈ R, s(r.1.lastLetter, r.2.lastLetter) = s(x, y) := Iff.rfl

/-- Adian's right cycle-freeness condition: no loops, no parallel edges, and acyclic right graph. -/
def IsRightCycleFree (R : Set (FreeSemigroup X × FreeSemigroup X)) : Prop :=
  IsRightNoLoops R ∧ IsRightNoMultiEdges R ∧ (rightSimpleGraph R).IsAcyclic

lemma isRightCycleFree_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsRightCycleFree R =
      (IsRightNoLoops R ∧ IsRightNoMultiEdges R ∧ (rightSimpleGraph R).IsAcyclic) := rfl

@[simp, grind =] lemma isRightCycleFree_iff {R : Set (FreeSemigroup X × FreeSemigroup X)} :
    IsRightCycleFree R ↔
      IsRightNoLoops R ∧ IsRightNoMultiEdges R ∧ (rightSimpleGraph R).IsAcyclic := Iff.rfl

/-- Adian's cycle-freeness: both left and right presentation multigraphs have no cycles. -/
def IsCycleFree (R : Set (FreeSemigroup X × FreeSemigroup X)) : Prop :=
  IsLeftCycleFree R ∧ IsRightCycleFree R

lemma isCycleFree_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsCycleFree R = (IsLeftCycleFree R ∧ IsRightCycleFree R) := rfl

@[simp, grind =] lemma isCycleFree_iff {R : Set (FreeSemigroup X × FreeSemigroup X)} :
    IsCycleFree R ↔ IsLeftCycleFree R ∧ IsRightCycleFree R := Iff.rfl

lemma leftSimpleGraph_reverseRels (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    leftSimpleGraph (reverseRels R) = rightSimpleGraph R := by
  ext x y; refine and_congr_right fun _ ↦
    ⟨fun ⟨⟨u, v⟩, hm, hEq⟩ ↦ ⟨(u.reverse, v.reverse), mem_reverseRels_iff.mp hm,
      by simpa only [FreeSemigroup.lastLetter_reverse] using hEq⟩,
     fun ⟨⟨u, v⟩, hm, hEq⟩ ↦ ⟨(u.reverse, v.reverse), ⟨u, v, hm, rfl⟩,
      by simpa only [FreeSemigroup.firstLetter_reverse] using hEq⟩⟩

/-- Right cycle-freeness of `R` is equivalent to left cycle-freeness of `reverseRels R`. -/
theorem isRightCycleFree_iff_left_reverse (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsRightCycleFree R ↔ IsLeftCycleFree (reverseRels R) := by
  have h1 : IsRightNoLoops R ↔ IsLeftNoLoops (reverseRels R) :=
    ⟨fun h ⟨u, v⟩ hm ↦ by simpa using h _ (mem_reverseRels_iff.mp hm),
     fun h ⟨u, v⟩ hm ↦ by simpa using h (u.reverse, v.reverse) ⟨u, v, hm, rfl⟩⟩
  have h2' : IsRightNoMultiEdges R ↔ IsLeftNoMultiEdges (reverseRels R) :=
    ⟨fun h ⟨u₁, v₁⟩ m₁ ⟨u₂, v₂⟩ m₂ e ↦
      let ⟨hu, hv⟩ := Prod.mk.inj <| h _ (mem_reverseRels_iff.mp m₁) _ (mem_reverseRels_iff.mp m₂)
        (by simpa using e)
      Prod.ext (FreeSemigroup.reverse_injective hu) (FreeSemigroup.reverse_injective hv),
     fun h ⟨u₁, v₁⟩ m₁ ⟨u₂, v₂⟩ m₂ e ↦
      let ⟨hu, hv⟩ := Prod.mk.inj <| h (u₁.reverse, v₁.reverse) ⟨u₁, v₁, m₁, rfl⟩
        (u₂.reverse, v₂.reverse) ⟨u₂, v₂, m₂, rfl⟩ (by simpa using e)
      Prod.ext (FreeSemigroup.reverse_injective hu) (FreeSemigroup.reverse_injective hv)⟩
  simp only [isRightCycleFree_iff, isLeftCycleFree_iff, h1, h2', leftSimpleGraph_reverseRels]

/-- Cycle-freeness is invariant under reversing all defining relations. -/
theorem isCycleFree_iff_reverse (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    IsCycleFree R ↔ IsCycleFree (reverseRels R) := by
  rw [isCycleFree_iff, isCycleFree_iff, isRightCycleFree_iff_left_reverse,
    isRightCycleFree_iff_left_reverse, reverseRels_reverseRels, and_comm]

/-- A one-relator presentation `{(u, v)}` is left cycle-free iff `u.firstLetter ≠ v.firstLetter`. -/
theorem isLeftCycleFree_singleton_iff (u v : FreeSemigroup X) :
    IsLeftCycleFree ({(u, v)} : Set (FreeSemigroup X × FreeSemigroup X)) ↔
      u.firstLetter ≠ v.firstLetter := by
  refine ⟨fun h ↦ h.1 (u, v) rfl, fun hne ↦
    ⟨fun _ hr ↦ hr ▸ hne, fun _ h₁ _ h₂ _ ↦ h₁.trans h₂.symm, fun x c hc ↦ ?_⟩⟩
  have he (p q) (hadj : (leftSimpleGraph {(u, v)}).Adj p q) :
      s(p, q) = s(u.firstLetter, v.firstLetter) := by rcases hadj.2 with ⟨_, rfl, e⟩; exact e.symm
  rcases Sym2.eq_iff.mp ((he x c.snd (c.adj_snd hc.not_nil)).trans
      ((he c.penultimate x (c.adj_penultimate hc.not_nil)).symm.trans Sym2.eq_swap)) with
    ⟨_, hsc⟩ | ⟨hvp, _⟩
  · exact hc.snd_ne_penultimate hsc
  · exact (c.adj_penultimate hc.not_nil).ne hvp.symm

/-- A one-relator presentation `{(u, v)}` is right cycle-free iff `u.lastLetter ≠ v.lastLetter`. -/
theorem isRightCycleFree_singleton_iff (u v : FreeSemigroup X) :
    IsRightCycleFree ({(u, v)} : Set (FreeSemigroup X × FreeSemigroup X)) ↔
      u.lastLetter ≠ v.lastLetter := by
  have hrev : reverseRels ({(u, v)} : Set _) = {(u.reverse, v.reverse)} := by
    ext ⟨a, b⟩; simp only [mem_reverseRels_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hu, hv⟩ ↦ ⟨by rw [← hu, FreeSemigroup.reverse_reverse],
      by rw [← hv, FreeSemigroup.reverse_reverse]⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp⟩
  rw [isRightCycleFree_iff_left_reverse, hrev, isLeftCycleFree_singleton_iff,
    FreeSemigroup.firstLetter_reverse, FreeSemigroup.firstLetter_reverse]

/-- A one-relator presentation `{(u, v)}` is cycle-free iff `u` and `v` have distinct endpoints. -/
theorem isCycleFree_singleton_iff (u v : FreeSemigroup X) :
    IsCycleFree ({(u, v)} : Set (FreeSemigroup X × FreeSemigroup X)) ↔
      u.firstLetter ≠ v.firstLetter ∧ u.lastLetter ≠ v.lastLetter := by
  rw [isCycleFree_iff, isLeftCycleFree_singleton_iff, isRightCycleFree_singleton_iff]

/-- Positive `[Nontrivial]` witness: on `Fin 3`, `0 * 1 * 1 * 2 = 1` is cycle-free. -/
theorem isCycleFree_fin3_witness :
    IsCycleFree ({(FreeSemigroup.of (0 : Fin 3) * FreeSemigroup.of 1 * FreeSemigroup.of 1 *
      FreeSemigroup.of 2, FreeSemigroup.of 1)} : Set _) := by
  rw [isCycleFree_singleton_iff]; decide

/-- Negative `[Nontrivial]` witness (left loop): on `Fin 2`, `0 * 1 = 0` is not cycle-free. -/
theorem not_isCycleFree_leftLoop_witness :
    ¬ IsCycleFree ({(FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1,
      FreeSemigroup.of 0)} : Set _) := by rw [isCycleFree_singleton_iff]; simp

/-- Negative `[Nontrivial]` witness: on `Fin 2`, `{(0, 1), (0 * 0, 1 * 1)}` is not cycle-free. -/
theorem not_isCycleFree_parallelLeftEdges_witness :
    ¬ IsCycleFree ({(FreeSemigroup.of (0 : Fin 2), FreeSemigroup.of 1),
      (FreeSemigroup.of 0 * FreeSemigroup.of 0, FreeSemigroup.of 1 * FreeSemigroup.of 1)} :
        Set _) := fun h ↦ by
  have hlen := congrArg (fun p ↦ p.1.length) <| h.1.2.1 _ (Set.mem_insert _ _) _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (by simp)
  simp only [FreeSemigroup.length_of, FreeSemigroup.length_mul] at hlen; omega
end PresentationGraphs
end SemigroupPresentation

/-! ### 5. Monoid and Semigroup Presentation Surjection-with-Kernel Bridges -/

namespace PresentedMonoid
section SurjectionWithKernel
variable {X : Type u} {M : Type v} [Monoid M] {rels : FreeMonoid X → FreeMonoid X → Prop}

@[simp, grind =] lemma lift_mk (f : X → M)
    (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v) (w : FreeMonoid X) :
    lift f hf (mk rels w) = FreeMonoid.lift f w := rfl

/-- Universal property equivalence for `PresentedMonoid rels →* M`. -/
def liftEquiv : (PresentedMonoid rels →* M) ≃
    {f : X → M // ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v} where
  toFun φ := ⟨fun x ↦ φ (of rels x), fun _ _ huv ↦ by
    rw [show FreeMonoid.lift (fun x ↦ φ (of rels x)) = φ.comp (mk rels) from
      FreeMonoid.hom_eq fun _ ↦ rfl]; exact congrArg φ (mk_eq_mk_of_rel huv)⟩
  invFun f := lift f.val f.property
  left_inv _ := PresentedMonoid.ext rels fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

@[simp, grind =] lemma liftEquiv_apply (φ : PresentedMonoid rels →* M) (x : X) :
    (liftEquiv φ).val x = φ (of rels x) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply_of
    (f : {f : X → M // ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v}) (x : X) :
    liftEquiv.symm f (of rels x) = f.val x := rfl

section MulEquivOfKer
variable (f : X → M) (hf : ∀ u v, rels u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
  (hsurj : Function.Surjective (FreeMonoid.lift f))
  (hker : ∀ u v, FreeMonoid.lift f u = FreeMonoid.lift f v → conGen rels u v)
/-- Surjection-with-kernel presentation criterion inducing `PresentedMonoid rels ≃* M`. -/
noncomputable def mulEquivOfKer : PresentedMonoid rels ≃* M :=
  MulEquiv.ofBijective (lift f hf) ⟨fun q₁ q₂ h ↦ by
    induction q₁ using PresentedMonoid.inductionOn with | h u =>
    induction q₂ using PresentedMonoid.inductionOn with | h v =>
      exact mk_eq_mk_iff.mpr (hker u v h), fun m ↦ let ⟨w, hw⟩ := hsurj m; ⟨mk rels w, hw⟩⟩

@[simp, grind =] lemma mulEquivOfKer_apply_of (x : X) :
    mulEquivOfKer f hf hsurj hker (of rels x) = f x := rfl

@[simp, grind =] lemma mulEquivOfKer_apply_mk (w : FreeMonoid X) :
    mulEquivOfKer f hf hsurj hker (mk rels w) = FreeMonoid.lift f w := rfl

@[simp] lemma mulEquivOfKer_symm_apply_of (x : X) :
    (mulEquivOfKer f hf hsurj hker).symm (f x) = of rels x :=
  (mulEquivOfKer f hf hsurj hker).symm_apply_apply (of rels x)

@[simp, grind =] lemma mulEquivOfKer_symm_apply_lift (w : FreeMonoid X) :
    (mulEquivOfKer f hf hsurj hker).symm (FreeMonoid.lift f w) = mk rels w :=
  (mulEquivOfKer f hf hsurj hker).symm_apply_apply (mk rels w)
end MulEquivOfKer
end SurjectionWithKernel
end PresentedMonoid

namespace PresentedSemigroup
section MulEquivOfKer
variable {X : Type u} {S : Type v} [Semigroup S] {R : Set (FreeSemigroup X × FreeSemigroup X)}
  (f : X → S) (hf : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift f u = FreeSemigroup.lift f v)
  (hsurj : Function.Surjective (FreeSemigroup.lift f))
  (hker : ∀ u v, FreeSemigroup.lift f u = FreeSemigroup.lift f v → SemigroupPresentation.con R u v)
/-- Surjection-with-kernel presentation criterion inducing `PresentedSemigroup R ≃* S`. -/
noncomputable def mulEquivOfKer : PresentedSemigroup R ≃* S :=
  MulEquiv.ofBijective (lift f hf) ⟨fun q₁ q₂ h ↦ by
    induction q₁ using PresentedSemigroup.inductionOn with | h u =>
    induction q₂ using PresentedSemigroup.inductionOn with | h v =>
      exact mk_eq_mk_iff.mpr (hker u v h), fun s ↦ let ⟨w, hw⟩ := hsurj s; ⟨mk R w, hw⟩⟩

@[simp, grind =] lemma mulEquivOfKer_apply_of (x : X) :
    mulEquivOfKer f hf hsurj hker (of R x) = f x := rfl

@[simp, grind =] lemma mulEquivOfKer_apply_mk (w : FreeSemigroup X) :
    mulEquivOfKer f hf hsurj hker (mk R w) = FreeSemigroup.lift f w := rfl

@[simp] lemma mulEquivOfKer_symm_apply_of (x : X) :
    (mulEquivOfKer f hf hsurj hker).symm (f x) = of R x :=
  (mulEquivOfKer f hf hsurj hker).symm_apply_apply (of R x)

@[simp, grind =] lemma mulEquivOfKer_symm_apply_lift (w : FreeSemigroup X) :
    (mulEquivOfKer f hf hsurj hker).symm (FreeSemigroup.lift f w) = mk R w :=
  (mulEquivOfKer f hf hsurj hker).symm_apply_apply (mk R w)
end MulEquivOfKer
end PresentedSemigroup

/-! ### 6. Disjoint-Alphabet Word Embeddings, Factorization, and Sharpness -/

namespace FreeMonoid
section DisjointAlphabetFactorization
variable {X : Type u} {Y : Type v}

/-- The canonical monoid embedding `FreeMonoid X →* FreeMonoid (X ⊕ Y)`. -/
def inlHom : FreeMonoid X →* FreeMonoid (X ⊕ Y) := map Sum.inl

lemma inlHom_def : (@inlHom X Y) = map Sum.inl := rfl

/-- The canonical monoid embedding `FreeMonoid Y →* FreeMonoid (X ⊕ Y)`. -/
def inrHom : FreeMonoid Y →* FreeMonoid (X ⊕ Y) := map Sum.inr

lemma inrHom_def : (@inrHom X Y) = map Sum.inr := rfl

@[simp, grind =] lemma inlHom_of (x : X) : inlHom (Y := Y) (of x) = of (Sum.inl x) := rfl

@[simp, grind =] lemma inrHom_of (y : Y) : inrHom (X := X) (of y) = of (Sum.inr y) := rfl

lemma toList_inlHom (u : FreeMonoid X) : (inlHom (Y := Y) u).toList = u.toList.map Sum.inl := rfl

lemma toList_inrHom (v : FreeMonoid Y) : (inrHom (X := X) v).toList = v.toList.map Sum.inr := rfl

@[simp, grind =] lemma length_inlHom (u : FreeMonoid X) :
    (inlHom (Y := Y) u).toList.length = u.toList.length := List.length_map _

@[simp, grind =] lemma length_inrHom (v : FreeMonoid Y) :
    (inrHom (X := X) v).toList.length = v.toList.length := List.length_map _

lemma inlHom_injective : Function.Injective (@inlHom X Y) := fun _ _ h ↦
  FreeMonoid.ext (List.map_injective_iff.mpr Sum.inl_injective (congrArg toList h))

lemma inrHom_injective : Function.Injective (@inrHom X Y) := fun _ _ h ↦
  FreeMonoid.ext (List.map_injective_iff.mpr Sum.inr_injective (congrArg toList h))

private lemma push_left_of_comm_le_one_left (c : Con (FreeMonoid (X ⊕ Y)))
    (h : ∀ (x : X) (y : Y), ∃ (u : FreeMonoid X) (v : FreeMonoid Y),
      u.toList.length ≤ 1 ∧ c (of (Sum.inr y) * of (Sum.inl x)) (inlHom u * inrHom v))
    (v : FreeMonoid Y) : ∀ x : X, ∃ (u : FreeMonoid X) (v' : FreeMonoid Y),
      u.toList.length ≤ 1 ∧ c (inrHom v * of (Sum.inl x)) (inlHom u * inrHom v') := by
  rcases v with ⟨l⟩; induction l using List.reverseRecOn with
  | nil => exact fun x ↦ ⟨of x, 1, by simp, by simp [c.refl]⟩
  | append_singleton l y ih =>
    intro x; rcases h x y with ⟨⟨lu⟩, v₁, hu₁, hrel⟩
    have hs : inrHom (ofList (l ++ [y])) * of (Sum.inl x) =
        inrHom (ofList l) * (of (Sum.inr y) * of (Sum.inl x)) := by simp [mul_assoc]
    rcases lu with _ | ⟨x₁, _ | ⟨_, _⟩⟩
    · refine ⟨1, ofList l * v₁, by simp, ?_⟩; rw [hs]
      simpa [mul_assoc] using c.mul (c.refl (inrHom (ofList l))) hrel
    · rcases ih x₁ with ⟨u₂, v₂, hu₂, hih⟩; refine ⟨u₂, v₂ * v₁, hu₂, ?_⟩; rw [hs]
      have h1 : c (inrHom (ofList l) * (of (Sum.inr y) * of (Sum.inl x)))
          ((inrHom (ofList l) * of (Sum.inl x₁)) * inrHom v₁) := by
        simpa [mul_assoc] using c.mul (c.refl (inrHom (ofList l))) hrel
      simpa [mul_assoc] using c.trans h1 (c.mul hih (c.refl (inrHom v₁)))
    · simp only [List.length_cons] at hu₁; omega

/-- Disjoint-alphabet factorization in `FreeMonoid` under left length-`≤ 1` commutation. -/
theorem exists_inl_mul_inr_of_comm_le_one_left (c : Con (FreeMonoid (X ⊕ Y)))
    (h : ∀ (x : X) (y : Y), ∃ (u : FreeMonoid X) (v : FreeMonoid Y),
      u.toList.length ≤ 1 ∧ c (of (Sum.inr y) * of (Sum.inl x)) (inlHom u * inrHom v))
    (w : FreeMonoid (X ⊕ Y)) :
    ∃ (u : FreeMonoid X) (v : FreeMonoid Y), c w (inlHom u * inrHom v) := by
  rcases w with ⟨l⟩; induction l using List.reverseRecOn with
  | nil => exact ⟨1, 1, by simp [c.refl]⟩
  | append_singleton l z ih =>
    rcases ih with ⟨u₀, v₀, h₀⟩; rw [show ofList (l ++ [z]) = ofList l * of z by simp]
    rcases z with x | y
    · rcases push_left_of_comm_le_one_left c h v₀ x with ⟨u₁, v₁, _, hpush⟩
      have h1 : c (ofList l * of (Sum.inl x)) (inlHom u₀ * (inrHom v₀ * of (Sum.inl x))) := by
        simpa [mul_assoc] using c.mul h₀ (c.refl (of (Sum.inl x)))
      exact ⟨u₀ * u₁, v₁, by simpa [mul_assoc] using c.trans h1 (c.mul (c.refl _) hpush)⟩
    · exact ⟨u₀, v₀ * of y, by simpa [mul_assoc] using c.mul h₀ (c.refl (of (Sum.inr y)))⟩

private def swapRev {A : Type u} {B : Type v} (w : FreeMonoid (B ⊕ A)) : FreeMonoid (A ⊕ B) :=
  ofList (w.toList.map Sum.swap).reverse

private lemma swapRev_inl_mul_inr {A : Type u} {B : Type v} (v : FreeMonoid B) (u : FreeMonoid A) :
    swapRev (inlHom v * inrHom u) =
      inlHom (ofList u.toList.reverse) * inrHom (ofList v.toList.reverse) := by
  ext1; simp [swapRev, toList_inlHom, toList_inrHom, List.map_reverse, List.map_map,
    Function.comp_def]

/-- Disjoint-alphabet factorization in `FreeMonoid` under right length-`≤ 1` commutation. -/
theorem exists_inl_mul_inr_of_comm_le_one_right (c : Con (FreeMonoid (X ⊕ Y)))
    (h : ∀ (x : X) (y : Y), ∃ (u : FreeMonoid X) (v : FreeMonoid Y),
      v.toList.length ≤ 1 ∧ c (of (Sum.inr y) * of (Sum.inl x)) (inlHom u * inrHom v))
    (w : FreeMonoid (X ⊕ Y)) :
    ∃ (u : FreeMonoid X) (v : FreeMonoid Y), c w (inlHom u * inrHom v) := by
  let c' : Con (FreeMonoid (Y ⊕ X)) :=
    { r := fun a b ↦ c (swapRev a) (swapRev b)
      iseqv := ⟨fun _ ↦ c.refl _, fun hab ↦ c.symm hab, fun h1 h2 ↦ c.trans h1 h2⟩
      mul' := fun h1 h2 ↦ by
        have hm (x y : FreeMonoid (Y ⊕ X)) : swapRev (x * y) = swapRev y * swapRev x := by
          ext1; simp [swapRev]
        simpa only [hm] using c.mul h2 h1 }
  have h' (y : Y) (x : X) : ∃ (v : FreeMonoid Y) (u : FreeMonoid X), v.toList.length ≤ 1 ∧
      c' (of (Sum.inr x) * of (Sum.inl y)) (inlHom v * inrHom u) := by
    rcases h x y with ⟨u, v, hv, hrel⟩
    refine ⟨ofList v.toList.reverse, ofList u.toList.reverse, by simpa using hv, ?_⟩
    change c (swapRev _) (swapRev _); rw [swapRev_inl_mul_inr]; simpa [swapRev] using hrel
  rcases exists_inl_mul_inr_of_comm_le_one_left c' h' (swapRev w) with ⟨v, u, hvu⟩
  refine ⟨ofList u.toList.reverse, ofList v.toList.reverse, ?_⟩
  have hss : swapRev (swapRev w) = w := by ext1; simp [swapRev, List.map_reverse, List.map_map]
  change c (swapRev (swapRev w)) (swapRev (inlHom v * inrHom u)) at hvu
  rwa [hss, swapRev_inl_mul_inr] at hvu
end DisjointAlphabetFactorization

section SharpnessCounterexample
private abbrev lx : Unit ⊕ Unit := Sum.inl ()

private abbrev ly : Unit ⊕ Unit := Sum.inr ()

private def yxStep (w₁ w₂ : FreeMonoid (Unit ⊕ Unit)) : Prop :=
  (∃ p q, w₁ = p * (of ly * of lx) * q ∧ w₂ = p * (of lx * of lx * of ly * of ly) * q) ∨
  (∃ p q, w₂ = p * (of ly * of lx) * q ∧ w₁ = p * (of lx * of lx * of ly * of ly) * q)

private def yxStepCon : Con (FreeMonoid (Unit ⊕ Unit)) where
  r := Relation.ReflTransGen yxStep
  iseqv := ⟨fun _ ↦ .refl, fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact (Relation.ReflTransGen.single (r := yxStep) hab.symm).trans ih,
    fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' {a₁ b₁ a₂ b₂} h₁ h₂ :=
    let step (l r : FreeMonoid (Unit ⊕ Unit)) {a b} (h : yxStep a b) :
        yxStep (l * a * r) (l * b * r) :=
      h.imp (fun ⟨p, q, h1, h2⟩ ↦ ⟨l * p, q * r, by simp [h1, mul_assoc], by simp [h2, mul_assoc]⟩)
        (fun ⟨p, q, h1, h2⟩ ↦ ⟨l * p, q * r, by simp [h1, mul_assoc], by simp [h2, mul_assoc]⟩)
    (h₁.lift (· * a₂) fun _ _ h ↦ by simpa using step 1 a₂ h).trans
    (h₂.lift (b₁ * ·) fun _ _ h ↦ by simpa using step b₁ 1 h)

private lemma toList_pow_of {α : Type*} (a : α) (n : ℕ) :
    ((of a) ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl | succ n ih => rw [pow_succ, toList_mul, ih, toList_of, List.replicate_succ']

private lemma strip_lx : ∀ {a : ℕ} {p s r : List (Unit ⊕ Unit)},
    p ++ s = List.replicate a lx ++ ly :: r →
    (∃ m, m ≤ a ∧ p = List.replicate (a - m) lx ∧ List.replicate m lx ++ ly :: r = s) ∨
    (∃ t, p = List.replicate a lx ++ ly :: t ∧ r = t ++ s)
  | 0, [], _, _, h => Or.inl ⟨0, le_rfl, rfl, h.symm⟩
  | 0, _ :: t, _, _, h => by rcases List.cons.inj h with ⟨rfl, hr⟩; exact Or.inr ⟨t, rfl, hr.symm⟩
  | a + 1, [], _, _, h => Or.inl ⟨a + 1, le_rfl, by simp, h.symm⟩
  | a + 1, _ :: t, _, _, h => by
    rcases List.cons.inj h with ⟨rfl, ht⟩
    rcases strip_lx ht with ⟨m, _, hp, hs⟩ | ⟨u, hp, hr⟩
    · exact Or.inl ⟨m, by omega, by rw [hp, show a + 1 - m = (a - m) + 1 by omega]; rfl, hs⟩
    · exact Or.inr ⟨u, by rw [hp]; rfl, hr⟩

private lemma no_lx {k : ℕ} {l : List (Unit ⊕ Unit)} (h : List.replicate k ly = l)
    (hx : lx ∈ l) : False := by rw [← h] at hx; simp [lx, ly] at hx

private def InYXClass (l : List (Unit ⊕ Unit)) : Prop :=
  ∃ k, l = List.replicate (2 * k) lx ++ [ly, lx, lx] ++ List.replicate (2 * k) ly ∨
    l = List.replicate (2 * k + 2) lx ++ [ly, ly, lx] ++ List.replicate (2 * k) ly

private lemma yxFwd_inClass {p q : FreeMonoid (Unit ⊕ Unit)} :
    let w₁ := p * (of ly * of lx) * q; let w₂ := p * (of lx * of lx * of ly * of ly) * q
    (InYXClass w₁.toList → InYXClass w₂.toList) ∧
    (InYXClass w₂.toList → InYXClass w₁.toList) := by
  refine ⟨fun ⟨k, h⟩ ↦ ?_, fun ⟨k, h⟩ ↦ ?_⟩ <;> rcases h with hA | hB
  · rcases strip_lx (by simpa [List.append_assoc] using hA) with ⟨_ | _, _, hp, hs⟩ | ⟨t, _, hr⟩
    · simp only [Nat.sub_zero, List.replicate_zero, List.nil_append, List.cons.injEq] at hp hs
      exact ⟨k, Or.inr (by simp [hp, hs.2.2.symm, List.replicate_add, List.append_assoc])⟩
    · simp [List.replicate_succ, lx, ly] at hs
    · rcases t with _ | ⟨_, _ | _⟩ <;> simp only [List.nil_append, List.cons_append,
        List.cons.injEq, lx, ly, reduceCtorEq, false_and, and_false] at hr
      exact (no_lx hr.2.2 (by simp)).elim
  · rcases strip_lx (by simpa [List.append_assoc] using hB) with ⟨m, _, _, hs⟩ | ⟨t, hp, hr⟩
    · rcases m with _ | _ <;> simp [List.replicate_succ, lx, ly] at hs
    · rcases t with _ | ⟨_, _ | _⟩
      · simp only [List.nil_append, List.cons.injEq] at hr; refine ⟨k + 1, Or.inl ?_⟩
        simp only [toList_mul, toList_of, hp, hr.2.2.symm, show 2 * (k + 1) = 2 * k + 2 by omega]
        rw [show List.replicate (2 * k + 2) ly = [ly, ly] ++ List.replicate (2 * k) ly by
          rw [show 2 * k + 2 = 2 + 2 * k by omega, List.replicate_add]; rfl]
        simp [List.append_assoc]
      · simp [lx, ly] at hr
      · simp only [List.cons_append, List.cons.injEq] at hr; exact (no_lx hr.2.2 (by simp)).elim
  · rcases strip_lx (by simpa [List.append_assoc] using hA) with ⟨m, _, _, hs⟩ | ⟨t, hp, hr⟩
    · rcases m with _ | _ | _ | _ <;> simp [List.replicate_succ, lx, ly] at hs
    · rcases t with _ | ⟨_, _ | _⟩
      · simp only [List.nil_append, List.cons.injEq] at hr; rcases k with _ | k'
        · simp at hr
        · rw [show 2 * (k' + 1) = 2 + 2 * k' by omega, List.replicate_add] at hr
          exact ⟨k', Or.inr (by simp [hp, (show q.toList = List.replicate (2 * k') ly by
            simpa using hr.2.2.symm), show 2 * (k' + 1) = 2 * k' + 2 by omega, List.append_assoc])⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
        exact (no_lx hr.2.2 (by simp)).elim
      · simp only [List.cons_append, List.cons.injEq] at hr; exact (no_lx hr.2.2 (by simp)).elim
  · rcases strip_lx (by simpa [List.append_assoc] using hB) with ⟨m, _, hp, hs⟩ | ⟨t, _, hr⟩
    · rcases m with _ | _ | _ | _ <;> simp only [List.replicate_succ, List.replicate_zero,
        List.cons_append, List.nil_append, List.cons.injEq, lx, ly, reduceCtorEq, false_and,
        and_false] at hs
      exact ⟨k, Or.inl (by simp [hp, hs.2.2.2.symm, List.append_assoc])⟩
    · rcases t with _ | ⟨_, _ | _⟩ <;> simp only [List.nil_append, List.cons_append,
        List.cons.injEq, lx, ly, reduceCtorEq, false_and] at hr <;>
        exact (no_lx hr.2.2 (by simp)).elim

/-- Exact characterization of the congruence class of `y * x * x` under `y * x = x * x * y * y`
on `FreeMonoid (Unit ⊕ Unit)`. -/
theorem conGen_yx_eq_xxyy_yxx_iff (w : FreeMonoid (Unit ⊕ Unit)) :
    let x : FreeMonoid (Unit ⊕ Unit) := of (Sum.inl ())
    let y : FreeMonoid (Unit ⊕ Unit) := of (Sum.inr ())
    conGen (fun w₁ w₂ ↦ w₁ = y * x ∧ w₂ = x * x * y * y) (y * x * x) w ↔
      ∃ k : ℕ, w = x ^ (2 * k) * (y * x * x) * y ^ (2 * k) ∨
        w = x ^ (2 * k) * (x * x * y * y * x) * y ^ (2 * k) := by
  dsimp only; set x : FreeMonoid (Unit ⊕ Unit) := of lx; set y : FreeMonoid (Unit ⊕ Unit) := of ly
  set c := conGen (fun w₁ w₂ ↦ w₁ = y * x ∧ w₂ = x * x * y * y); constructor
  · intro hc
    have hle : c ≤ yxStepCon := Con.conGen_le.mpr fun _ _ ⟨ha, hb⟩ ↦
      Relation.ReflTransGen.single (Or.inl ⟨1, 1, by simp [ha, x, y], by simp [hb, x, y]⟩)
    have hpres {a b} (h : Relation.ReflTransGen yxStep a b) (h0 : InYXClass a.toList) :
        InYXClass b.toList := by
      induction h with
      | refl => exact h0
      | tail _ hs ih =>
        rcases hs with ⟨p, q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩
        · exact (yxFwd_inClass (p := p) (q := q)).1 ih
        · exact (yxFwd_inClass (p := p) (q := q)).2 ih
    rcases hpres (hle hc) ⟨0, Or.inl rfl⟩ with ⟨k, hA | hB⟩
    · exact ⟨k, Or.inl (FreeMonoid.ext (by rw [hA]; simp [toList_pow_of, x, y]))⟩
    · exact ⟨k, Or.inr
        (FreeMonoid.ext (by rw [hB]; simp [toList_pow_of, x, y, List.replicate_add]))⟩
  · have hstep : c (y * x) (x * x * y * y) := ConGen.Rel.of _ _ ⟨rfl, rfl⟩
    suffices ∀ k : ℕ, c (y * x * x) (x ^ (2 * k) * (y * x * x) * y ^ (2 * k)) ∧
        c (y * x * x) (x ^ (2 * k) * (x * x * y * y * x) * y ^ (2 * k)) by
      rintro ⟨k, rfl | rfl⟩; exacts [(this k).1, (this k).2]
    intro k; induction k with
    | zero => exact ⟨by simpa using c.refl _, by simpa [mul_assoc] using c.mul hstep (c.refl x)⟩
    | succ k ih =>
      have hx : x ^ (2 * (k + 1)) = x ^ (2 * k) * (x * x) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two]
      have hy : y ^ (2 * (k + 1)) = y * y * y ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_two]
      have h1 := c.mul (c.mul (c.refl (x ^ (2 * k) * (x * x * y))) hstep) (c.refl (y ^ (2 * k)))
      have hA : c (y * x * x) (x ^ (2 * (k + 1)) * (y * x * x) * y ^ (2 * (k + 1))) :=
        c.trans ih.2 (by simpa only [hx, hy, mul_assoc] using h1)
      have h2 := c.mul (c.mul (c.refl (x ^ (2 * (k + 1)))) hstep) (c.refl (x * y ^ (2 * (k + 1))))
      exact ⟨hA, c.trans hA (by simpa only [mul_assoc] using h2)⟩

/-- Sharpness counterexample in `FreeMonoid`: under `y * x = x * x * y * y` (length `2`),
`y * x * x` is not congruent to any factorized word `inlHom u * inrHom v`. -/
theorem not_exists_inl_mul_inr_yx_eq_xxyy :
    let x : FreeMonoid (Unit ⊕ Unit) := of (Sum.inl ())
    let y : FreeMonoid (Unit ⊕ Unit) := of (Sum.inr ())
    let c : Con (FreeMonoid (Unit ⊕ Unit)) :=
      conGen (fun w₁ w₂ ↦ w₁ = y * x ∧ w₂ = x * x * y * y)
    (∀ (a b : Unit), ∃ (u : FreeMonoid Unit) (v : FreeMonoid Unit),
      u.toList.length = 2 ∧ v.toList.length = 2 ∧
      c (of (Sum.inr b) * of (Sum.inl a)) (inlHom u * inrHom v)) ∧
    ¬ ∃ (u : FreeMonoid Unit) (v : FreeMonoid Unit), c (y * x * x) (inlHom u * inrHom v) := by
  dsimp only; refine ⟨fun () () ↦ ⟨of () * of (), of () * of (), rfl, rfl,
    ConGen.Rel.of _ _ ⟨rfl, by simp [mul_assoc]⟩⟩, fun ⟨u, v, hc⟩ ↦ ?_⟩
  have hrep : (inlHom u * inrHom v).toList =
      List.replicate u.toList.length lx ++ List.replicate v.toList.length ly := by
    rw [toList_mul, toList_inlHom, toList_inrHom]; congr 1 <;>
      exact List.eq_replicate_iff.mpr ⟨by simp, fun _ hm ↦ by
        rcases List.mem_map.mp hm with ⟨⟨⟩, _, rfl⟩; rfl⟩
  have hno (a r) (hlx : lx ∈ r) (hEq : (inlHom u * inrHom v).toList =
      List.replicate a lx ++ ly :: r) : False := by
    rcases strip_lx (hrep.symm.trans hEq) with ⟨_, _, _, hs⟩ | ⟨_, hp, _⟩
    · exact no_lx hs.symm (by simp [hlx])
    · exact absurd (by rw [hp]; simp : ly ∈ List.replicate u.toList.length lx) (by simp [lx, ly])
  rcases (conGen_yx_eq_xxyy_yxx_iff (inlHom u * inrHom v)).mp hc with ⟨k, hA | hB⟩
  · exact hno (2 * k) (lx :: lx :: List.replicate (2 * k) ly) (by simp)
      (by rw [hA]; simp [toList_pow_of, List.append_assoc, lx, ly])
  · exact hno (2 * k + 2) (ly :: lx :: List.replicate (2 * k) ly) (by simp)
      (by rw [hB]; simp [toList_pow_of, List.replicate_add, List.append_assoc, lx, ly])
end SharpnessCounterexample
end FreeMonoid

namespace FreeSemigroup
section DisjointAlphabetFactorization
variable {X : Type u} {Y : Type v}

/-- The canonical semigroup embedding `FreeSemigroup X →ₙ* FreeSemigroup (X ⊕ Y)`. -/
def inlHom : FreeSemigroup X →ₙ* FreeSemigroup (X ⊕ Y) := map Sum.inl

lemma inlHom_def : (@inlHom X Y) = map Sum.inl := rfl

/-- The canonical semigroup embedding `FreeSemigroup Y →ₙ* FreeSemigroup (X ⊕ Y)`. -/
def inrHom : FreeSemigroup Y →ₙ* FreeSemigroup (X ⊕ Y) := map Sum.inr

lemma inrHom_def : (@inrHom X Y) = map Sum.inr := rfl

@[simp, grind =] lemma inlHom_of (x : X) : inlHom (Y := Y) (of x) = of (Sum.inl x) := rfl

@[simp, grind =] lemma inrHom_of (y : Y) : inrHom (X := X) (of y) = of (Sum.inr y) := rfl

@[simp, grind =] lemma length_inlHom (u : FreeSemigroup X) :
    (inlHom (Y := Y) u).length = u.length := length_map _ _

@[simp, grind =] lemma length_inrHom (v : FreeSemigroup Y) :
    (inrHom (X := X) v).length = v.length := length_map _ _

private lemma toFreeMonoid_inlHom (u : FreeSemigroup X) :
    toFreeMonoid (inlHom (Y := Y) u) = FreeMonoid.inlHom (toFreeMonoid u) :=
  DFunLike.congr_fun (FreeSemigroup.hom_ext rfl :
    toFreeMonoid.comp inlHom = FreeMonoid.inlHom.toMulHom.comp toFreeMonoid) u

private lemma toFreeMonoid_inrHom (v : FreeSemigroup Y) :
    toFreeMonoid (inrHom (X := X) v) = FreeMonoid.inrHom (toFreeMonoid v) :=
  DFunLike.congr_fun (FreeSemigroup.hom_ext rfl :
    toFreeMonoid.comp inrHom = FreeMonoid.inrHom.toMulHom.comp toFreeMonoid) v

lemma inlHom_injective : Function.Injective (@inlHom X Y) := fun _ _ h ↦ toFreeMonoid_injective <|
  FreeMonoid.inlHom_injective <| by rw [← toFreeMonoid_inlHom, ← toFreeMonoid_inlHom, h]

lemma inrHom_injective : Function.Injective (@inrHom X Y) := fun _ _ h ↦ toFreeMonoid_injective <|
  FreeMonoid.inrHom_injective <| by rw [← toFreeMonoid_inrHom, ← toFreeMonoid_inrHom, h]

private def extendCon {α : Type*} (c : Con (FreeSemigroup α)) : Con (FreeMonoid α) where
  r a b := (a = 1 ∧ b = 1) ∨ ∃ s t, toFreeMonoid s = a ∧ toFreeMonoid t = b ∧ c s t
  iseqv := ⟨fun a ↦ (eq_one_or_toFreeMonoid a).elim (fun h ↦ Or.inl ⟨h, h⟩)
      (fun ⟨s, hs⟩ ↦ Or.inr ⟨s, s, hs, hs, c.refl s⟩),
    fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩)
      (fun ⟨s, t, hs, ht, hst⟩ ↦ Or.inr ⟨t, s, ht, hs, c.symm hst⟩),
    fun h₁ h₂ ↦ by
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨s, t, rfl, rfl, hst⟩; · exact h₂
      rcases h₂ with ⟨h, _⟩ | ⟨_, u, ht, rfl, htu⟩
      · exact (toFreeMonoid_ne_one t h).elim
      · cases toFreeMonoid_injective ht; exact Or.inr ⟨s, u, rfl, rfl, c.trans hst htu⟩⟩
  mul' h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨s₁, t₁, rfl, rfl, hst₁⟩; · simpa only [one_mul] using h₂
    rcases h₂ with ⟨rfl, rfl⟩ | ⟨s₂, t₂, rfl, rfl, hst₂⟩
    · simpa only [mul_one] using Or.inr ⟨s₁, t₁, rfl, rfl, hst₁⟩
    · exact Or.inr ⟨s₁ * s₂, t₁ * t₂, map_mul _ _ _, map_mul _ _ _, c.mul hst₁ hst₂⟩

private lemma extendCon_iff {α : Type*} (c : Con (FreeSemigroup α)) (s t : FreeSemigroup α) :
    extendCon c (toFreeMonoid s) (toFreeMonoid t) ↔ c s t :=
  ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ (toFreeMonoid_ne_one s h1).elim) fun ⟨_, _, hs, ht, hst⟩ ↦ by
    cases toFreeMonoid_injective hs; cases toFreeMonoid_injective ht; exact hst,
   fun h ↦ Or.inr ⟨s, t, rfl, rfl, h⟩⟩

private lemma factor_of_extendCon (c : Con (FreeSemigroup (X ⊕ Y)))
    {w : FreeSemigroup (X ⊕ Y)} {u : FreeMonoid X} {v : FreeMonoid Y}
    (hc : extendCon c (toFreeMonoid w) (FreeMonoid.inlHom u * FreeMonoid.inrHom v)) :
    (∃ u' : FreeSemigroup X, c w (inlHom u')) ∨ (∃ v' : FreeSemigroup Y, c w (inrHom v')) ∨
    (∃ (u' : FreeSemigroup X) (v' : FreeSemigroup Y), c w (inlHom u' * inrHom v')) := by
  rcases eq_one_or_toFreeMonoid u with rfl | ⟨u', rfl⟩ <;>
    rcases eq_one_or_toFreeMonoid v with rfl | ⟨v', rfl⟩
  · exact hc.elim (fun ⟨h1, _⟩ ↦ (toFreeMonoid_ne_one w h1).elim) fun ⟨_, t, _, ht, _⟩ ↦
      (toFreeMonoid_ne_one t (by simp only [map_one, mul_one] at ht; exact ht)).elim
  · exact Or.inr (Or.inl ⟨v', (extendCon_iff c _ _).mp (by simpa [toFreeMonoid_inrHom] using hc)⟩)
  · exact Or.inl ⟨u', (extendCon_iff c _ _).mp (by simpa [toFreeMonoid_inlHom] using hc)⟩
  · exact Or.inr (Or.inr ⟨u', v', (extendCon_iff c _ _).mp
      (by simpa [toFreeMonoid_inlHom, toFreeMonoid_inrHom] using hc)⟩)

/-- Disjoint-alphabet factorization in `FreeSemigroup` under left length-`≤ 1` commutation. -/
theorem exists_inl_mul_inr_of_comm_le_one_left (c : Con (FreeSemigroup (X ⊕ Y)))
    (h : ∀ (x : X) (y : Y),
      (∃ v : FreeSemigroup Y, c (of (Sum.inr y) * of (Sum.inl x)) (inrHom v)) ∨
      (∃ x' : X, c (of (Sum.inr y) * of (Sum.inl x)) (of (Sum.inl x'))) ∨
      (∃ (x' : X) (v : FreeSemigroup Y),
        c (of (Sum.inr y) * of (Sum.inl x)) (of (Sum.inl x') * inrHom v)))
    (w : FreeSemigroup (X ⊕ Y)) :
    (∃ u : FreeSemigroup X, c w (inlHom u)) ∨ (∃ v : FreeSemigroup Y, c w (inrHom v)) ∨
    (∃ (u : FreeSemigroup X) (v : FreeSemigroup Y), c w (inlHom u * inrHom v)) :=
  factor_of_extendCon c <| (FreeMonoid.exists_inl_mul_inr_of_comm_le_one_left (extendCon c)
    (fun x y ↦ (h x y).elim (fun ⟨v, hv⟩ ↦ ⟨1, toFreeMonoid v, by simp,
        by simpa [toFreeMonoid_inrHom] using (extendCon_iff c _ _).mpr hv⟩) fun h' ↦ h'.elim
      (fun ⟨x', hx'⟩ ↦ ⟨.of x', 1, by simp, by simpa using (extendCon_iff c _ _).mpr hx'⟩)
      fun ⟨x', v, hxv⟩ ↦ ⟨.of x', toFreeMonoid v, by simp,
        by simpa [toFreeMonoid_inrHom] using (extendCon_iff c _ _).mpr hxv⟩)
    (toFreeMonoid w)).choose_spec.choose_spec

/-- Disjoint-alphabet factorization in `FreeSemigroup` under right length-`≤ 1` commutation. -/
theorem exists_inl_mul_inr_of_comm_le_one_right (c : Con (FreeSemigroup (X ⊕ Y)))
    (h : ∀ (x : X) (y : Y),
      (∃ u : FreeSemigroup X, c (of (Sum.inr y) * of (Sum.inl x)) (inlHom u)) ∨
      (∃ y' : Y, c (of (Sum.inr y) * of (Sum.inl x)) (of (Sum.inr y'))) ∨
      (∃ (u : FreeSemigroup X) (y' : Y),
        c (of (Sum.inr y) * of (Sum.inl x)) (inlHom u * of (Sum.inr y'))))
    (w : FreeSemigroup (X ⊕ Y)) :
    (∃ u : FreeSemigroup X, c w (inlHom u)) ∨ (∃ v : FreeSemigroup Y, c w (inrHom v)) ∨
    (∃ (u : FreeSemigroup X) (v : FreeSemigroup Y), c w (inlHom u * inrHom v)) :=
  factor_of_extendCon c <| (FreeMonoid.exists_inl_mul_inr_of_comm_le_one_right (extendCon c)
    (fun x y ↦ (h x y).elim (fun ⟨u, hu⟩ ↦ ⟨toFreeMonoid u, 1, by simp,
        by simpa [toFreeMonoid_inlHom] using (extendCon_iff c _ _).mpr hu⟩) fun h' ↦ h'.elim
      (fun ⟨y', hy'⟩ ↦ ⟨1, .of y', by simp, by simpa using (extendCon_iff c _ _).mpr hy'⟩)
      fun ⟨u, y', huy⟩ ↦ ⟨toFreeMonoid u, .of y', by simp,
        by simpa [toFreeMonoid_inlHom] using (extendCon_iff c _ _).mpr huy⟩)
    (toFreeMonoid w)).choose_spec.choose_spec

/-- Sharpness counterexample in `FreeSemigroup`: under `y * x = x * x * y * y` (length `2`),
`y * x * x` is not congruent to `inlHom u`, `inrHom v`, or `inlHom u * inrHom v`. -/
theorem not_exists_inl_mul_inr_yx_eq_xxyy :
    let x : FreeSemigroup (Unit ⊕ Unit) := of (Sum.inl ())
    let y : FreeSemigroup (Unit ⊕ Unit) := of (Sum.inr ())
    let c : Con (FreeSemigroup (Unit ⊕ Unit)) :=
      conGen (fun w₁ w₂ ↦ w₁ = y * x ∧ w₂ = x * x * y * y)
    (∀ (a b : Unit), ∃ (u : FreeSemigroup Unit) (v : FreeSemigroup Unit),
      u.length = 2 ∧ v.length = 2 ∧
      c (of (Sum.inr b) * of (Sum.inl a)) (inlHom u * inrHom v)) ∧
    ¬ ((∃ u : FreeSemigroup Unit, c (y * x * x) (inlHom u)) ∨
      (∃ v : FreeSemigroup Unit, c (y * x * x) (inrHom v)) ∨
      (∃ (u : FreeSemigroup Unit) (v : FreeSemigroup Unit),
        c (y * x * x) (inlHom u * inrHom v))) := by
  dsimp only; refine ⟨fun () () ↦ ⟨of () * of (), of () * of (), rfl, rfl,
    ConGen.Rel.of _ _ ⟨rfl, by simp [mul_assoc]⟩⟩, ?_⟩
  let rM (w₁ w₂ : FreeMonoid (Unit ⊕ Unit)) : Prop :=
    w₁ = .of (Sum.inr ()) * .of (Sum.inl ()) ∧
      w₂ = .of (Sum.inl ()) * .of (Sum.inl ()) * .of (Sum.inr ()) * .of (Sum.inr ())
  have hle : conGen (fun w₁ w₂ : FreeSemigroup (Unit ⊕ Unit) ↦
      w₁ = of (Sum.inr ()) * of (Sum.inl ()) ∧
      w₂ = of (Sum.inl ()) * of (Sum.inl ()) * of (Sum.inr ()) * of (Sum.inr ())) ≤
      Con.comap toFreeMonoid (map_mul toFreeMonoid) (conGen rM) :=
    Con.conGen_le.mpr fun _ _ ⟨ha, hb⟩ ↦ ConGen.Rel.of _ _ ⟨by simp [ha], by simp [hb]⟩
  rintro (⟨u, hu⟩ | ⟨v, hv⟩ | ⟨u, v, huv⟩) <;> apply FreeMonoid.not_exists_inl_mul_inr_yx_eq_xxyy.2
  · exact ⟨toFreeMonoid u, 1, by simpa [toFreeMonoid_inlHom] using hle hu⟩
  · exact ⟨1, toFreeMonoid v, by simpa [toFreeMonoid_inrHom] using hle hv⟩
  · exact ⟨toFreeMonoid u, toFreeMonoid v,
      by simpa [toFreeMonoid_inlHom, toFreeMonoid_inrHom] using hle huv⟩
end DisjointAlphabetFactorization
end FreeSemigroup
