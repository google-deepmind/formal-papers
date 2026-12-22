module

public import PaperLib.Algebra.Semiheap.Basic
public import Mathlib.Algebra.Category.Grp.Basic

import Mathlib.Algebra.Group.Ext
import Mathlib.GroupTheory.Perm.Fin

/-!
# Weak Associativity, Cancellation, Pointed Heaps, and Equivalence with Groups

Extends the foundational semiheap and heap hierarchy from `PaperLib.Algebra.Semiheap.Defs` and
`PaperLib.Algebra.Semiheap.Basic` with:

- **Heap operation predicate and weak associativity (`Heap.IsHeapOp`)**: the three-axiom
  Prüfer–Baer characterization (`Heap.ofIsHeapOp`, `Heap.isHeapOp_iff_weakAssoc`), left and right
  cancellation laws (`Heap.br_cancel_left`, `Heap.br_cancel_right`), left and right translation
  bijections (`Heap.leftEquiv`, `Heap.rightEquiv`), the involutivity characterization of abelian
  heaps (`Heap.isAbelian_iff_involutive`), and the additive-group heap (`Heap.ofAddGroup`).
- **Pointed heaps and group bijection (`Heap.PointedHeap`)**: pointed heaps on groups and
  additive groups (`Heap.PointedHeap.ofGroup`, `Heap.PointedHeap.ofAddGroup`), the canonical
  bijection `Heap.groupEquivPointedHeap : Group H ≃ PointedHeap H` built via
  `Heap.pointedEquivGroup`, and its commutative restriction `Heap.commGroupEquivAbelianPointedHeap`.
- **Morphisms and concrete categories (`Heap.PointedHeapHom`, `Heap.HeapCat`,
  `Heap.PointedHeapCat`)**: basepoint-preserving ternar morphisms, identification with group
  homomorphisms (`Heap.isMonoidHom_iff_isPointedHeapHom`, `Heap.monoidHomEquivPointedHeapHom`),
  the concrete categories of heaps and pointed heaps, and the strict isomorphism of categories
  `Heap.PointedHeapCat.equivalenceGrpCat : PointedHeapCat.{u} ≌ GrpCat.{u}`.
- **Nontrivial separating witnesses**: `Heap.intSubAddHeap_involutive`,
  `Heap.permFin3_not_isAbelianHeap`, and `Heap.bool_not_isHeapOp`.

## Main declarations

All new declarations live in `namespace Heap`:

- `Heap.IsHeapOp`, `Heap.isHeapOp_def`, `Heap.isHeapOp_iff`, `Heap.isHeapOp`, `Heap.ofIsHeapOp`,
  `Heap.ofIsHeapOp_br`, `Heap.isHeapOp_iff_weakAssoc`.
- `Heap.br_cancel_left`, `Heap.br_cancel_right`, `Heap.leftEquiv`, `Heap.rightEquiv`,
  `Heap.isAbelian_iff_involutive`, `Heap.ofAddGroup`, `Heap.ofAddGroup_br`.
- `Heap.PointedHeap`, `Heap.PointedHeap.ext`, `Heap.PointedHeap.ofGroup`,
  `Heap.PointedHeap.ofAddGroup`, `Heap.groupEquivPointedHeap`,
  `Heap.isCommGroup_iff_isAbelianHeap`, `Heap.isCommGroup_iff_involutive_br`,
  `Heap.commGroupEquivAbelianPointedHeap`.
- `Heap.PointedHeapHom`, `Heap.isMonoidHom_iff_isPointedHeapHom`,
  `Heap.monoidHomEquivPointedHeapHom`, `Heap.HeapCat`, `Heap.PointedHeapCat`,
  `Heap.PointedHeapCat.forgetToHeapCat`, `Heap.PointedHeapCat.toGrpCat`,
  `Heap.PointedHeapCat.ofGrpCat`, `Heap.PointedHeapCat.toGrpCat_comp_ofGrpCat`,
  `Heap.PointedHeapCat.ofGrpCat_comp_toGrpCat`, `Heap.PointedHeapCat.equivalenceGrpCat`.
- `Heap.intSubAddHeap_involutive`, `Heap.permFin3_not_isAbelianHeap`, `Heap.bool_not_isHeapOp`.

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

public section

universe u v w

namespace Heap

open CategoryTheory

/-! ### Section 1: Heap Operations, Weak Associativity, Cancellation, and Involutivity -/

/-- Predicate expressing that a ternary operation `op : H → H → H → H` satisfies the
Prüfer–Baer heap axioms (right and left Mal'tsev identities and ternary associativity). -/
def IsHeapOp {H : Type*} (op : H → H → H → H) : Prop :=
  (∀ a b : H, op a b b = a) ∧
  (∀ a b : H, op a a b = b) ∧
  (∀ a b c d e : H, op a b (op c d e) = op (op a b c) d e)

/-- Definitional unfolding of `Heap.IsHeapOp`. -/
theorem isHeapOp_def {H : Type*} (op : H → H → H → H) :
    IsHeapOp op ↔
      (∀ a b : H, op a b b = a) ∧
      (∀ a b : H, op a a b = b) ∧
      (∀ a b c d e : H, op a b (op c d e) = op (op a b c) d e) :=
  Iff.rfl

/-- Characterization of `Heap.IsHeapOp` via the three Prüfer–Baer identities. -/
@[simp, grind =]
theorem isHeapOp_iff {H : Type*} (op : H → H → H → H) :
    IsHeapOp op ↔
      (∀ a b : H, op a b b = a) ∧
      (∀ a b : H, op a a b = b) ∧
      (∀ a b c d e : H, op a b (op c d e) = op (op a b c) d e) :=
  Iff.rfl

/-- Every `Heap` structure yields a ternary bracket satisfying `Heap.IsHeapOp`. -/
theorem isHeapOp (H : Type*) [_root_.Heap H] : IsHeapOp (Ternar.br : H → H → H → H) :=
  ⟨fun a b ↦ br_self_right b a, br_self_left,
    fun a b c d e ↦ (_root_.Semiheap.br_assoc_right a b c d e).symm⟩

/-- Construct a `Heap` instance from a ternary operation satisfying `Heap.IsHeapOp`, deriving
skew-associativity via middle associativity. -/
@[expose, instance_reducible]
def ofIsHeapOp {H : Type*} (op : H → H → H → H) (h : IsHeapOp op) : _root_.Heap H where
  br := op
  br_assoc_left a b c d e := by
    have h' := (isHeapOp_iff op).mp h
    have hmr := h'.1
    have hml := h'.2.1
    have hass := h'.2.2
    have hcancel : ∀ x y z : H, op y x (op x y z) = z := fun x y z ↦ by
      rw [hass, hmr, hml]
    calc op (op a b c) d e
        = op a b (op c d e) := (hass a b c d e).symm
      _ = op a b (op c d (op (op d c b) (op d c b) e)) := by rw [hml]
      _ = op a b (op (op c d (op d c b)) (op d c b) e) := by
            rw [hass c d (op d c b) (op d c b) e]
      _ = op a b (op b (op d c b) e) := by rw [hcancel d c b]
      _ = op (op a b b) (op d c b) e := hass a b b (op d c b) e
      _ = op a (op d c b) e := by rw [hmr]
  br_assoc_right a b c d e := (((isHeapOp_iff op).mp h).2.2 a b c d e).symm
  br_self_left := ((isHeapOp_iff op).mp h).2.1
  br_self_right a x := ((isHeapOp_iff op).mp h).1 x a

/-- Evaluation of the bracket on `Heap.ofIsHeapOp`. -/
@[simp]
theorem ofIsHeapOp_br {H : Type*} (op : H → H → H → H) (h : IsHeapOp op) (a b c : H) :
    @Ternar.br H (ofIsHeapOp op h).toTernar a b c = op a b c := by rfl

/-- Characterization of heap operations via the two weak associativity laws
`op a b d = op (op a b c) c d` and `op a c d = op a b (op b c d)`. -/
theorem isHeapOp_iff_weakAssoc {H : Type*} (op : H → H → H → H) :
    IsHeapOp op ↔
      (∀ a b : H, op a b b = a) ∧
      (∀ a b : H, op a a b = b) ∧
      (∀ a b c d : H, op a b d = op (op a b c) c d) ∧
      (∀ a b c d : H, op a c d = op a b (op b c d)) := by
  constructor
  · rintro ⟨hmr, hml, hass⟩
    refine ⟨hmr, hml, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
    · rw [← hass a b c c d, hml c d]
    · rw [hass a b b c d, hmr a b]
  · rintro ⟨hmr, hml, hwa₁, hwa₂⟩
    refine ⟨hmr, hml, fun a b c d e ↦ ?_⟩
    calc op a b (op c d e)
        = op (op a b c) c (op c d e) := hwa₁ a b c (op c d e)
      _ = op (op a b c) d e := (hwa₂ (op a b c) c d e).symm

section CancellationAndInvolutivity
variable {H : Type*} [_root_.Heap H]

/-- Left cancellation law in a heap: `⁅b, a, ⁅a, b, c⁆⁆ = c`. -/
@[simp, grind =]
theorem br_cancel_left (a b c : H) : Ternar.br b a (Ternar.br a b c) = c := by
  rw [← _root_.Semiheap.br_assoc_right, br_self_right, br_self_left]

/-- Right cancellation law in a heap: `⁅⁅a, b, c⁆, c, b⁆ = a`. -/
@[simp, grind =]
theorem br_cancel_right (a b c : H) : Ternar.br (Ternar.br a b c) c b = a := by
  rw [_root_.Semiheap.br_assoc_right, br_self_left, br_self_right]

/-- Left heap translation `c ↦ ⁅a, b, c⁆` as a bijection on `H`, with inverse
`c ↦ ⁅b, a, c⁆`. -/
def leftEquiv (a b : H) : H ≃ H where
  toFun c := Ternar.br a b c
  invFun c := Ternar.br b a c
  left_inv c := br_cancel_left a b c
  right_inv c := br_cancel_left b a c

/-- Definitional unfolding of `Heap.leftEquiv`. -/
theorem leftEquiv_def (a b : H) :
    (leftEquiv a b : H → H) = fun c ↦ Ternar.br a b c := by rfl

/-- Evaluation of `Heap.leftEquiv`. -/
@[simp, grind =]
theorem leftEquiv_apply (a b c : H) : leftEquiv a b c = Ternar.br a b c := by rfl

/-- Inverse evaluation of `Heap.leftEquiv`. -/
@[simp, grind =]
theorem leftEquiv_symm_apply (a b c : H) :
    (leftEquiv a b).symm c = Ternar.br b a c := by rfl

/-- Right heap translation `a ↦ ⁅a, b, c⁆` as a bijection on `H`, with inverse
`a ↦ ⁅a, c, b⁆`. -/
def rightEquiv (b c : H) : H ≃ H where
  toFun a := Ternar.br a b c
  invFun a := Ternar.br a c b
  left_inv a := br_cancel_right a b c
  right_inv a := br_cancel_right a c b

/-- Definitional unfolding of `Heap.rightEquiv`. -/
theorem rightEquiv_def (b c : H) :
    (rightEquiv b c : H → H) = fun a ↦ Ternar.br a b c := by rfl

/-- Evaluation of `Heap.rightEquiv`. -/
@[simp, grind =]
theorem rightEquiv_apply (a b c : H) : rightEquiv b c a = Ternar.br a b c := by rfl

/-- Inverse evaluation of `Heap.rightEquiv`. -/
@[simp, grind =]
theorem rightEquiv_symm_apply (a b c : H) :
    (rightEquiv b c).symm a = Ternar.br a c b := by rfl

end CancellationAndInvolutivity

/-- A heap `H` is abelian iff its ternary bracket satisfies the involutivity law
`⁅a, ⁅a, b, c⁆, c⁆ = b` for all `a, b, c : H`. -/
theorem isAbelian_iff_involutive (H : Type*) [_root_.Heap H] :
    _root_.Semiheap.IsAbelian H ↔ ∀ a b c : H, Ternar.br a (Ternar.br a b c) c = b := by
  constructor
  · intro h a b c
    calc Ternar.br a (Ternar.br a b c) c
        = Ternar.br a (Ternar.br c b a) c := by rw [h.br_comm a b c]
      _ = Ternar.br a a (Ternar.br b c c) := _root_.Semiheap.br_assoc_mid_right a a b c c
      _ = b := by rw [br_self_left, br_self_right]
  · intro hinv
    refine ⟨fun a b c ↦ ?_⟩
    have hmid : Ternar.br a (Ternar.br c b a) c = b := by
      calc Ternar.br a (Ternar.br c b a) c
          = Ternar.br a a (Ternar.br b c c) := _root_.Semiheap.br_assoc_mid_right a a b c c
        _ = b := by rw [br_self_left, br_self_right]
    have hstep := hinv a (Ternar.br c b a) c
    rwa [hmid] at hstep

/-- Canonical heap structure on an additive group `A` with `⁅a, b, c⁆ = a - b + c`. -/
@[instance_reducible]
def ofAddGroup (A : Type*) [AddGroup A] : _root_.Heap A where
  br a b c := a - b + c
  br_assoc_left a b c d e := by simp [sub_eq_add_neg, neg_add_rev, add_assoc]
  br_assoc_right a b c d e := by simp [sub_eq_add_neg, add_assoc]
  br_self_left a x := by simp
  br_self_right a x := by simp

/-- Evaluation of the bracket on `Heap.ofAddGroup`. -/
@[simp]
theorem ofAddGroup_br {A : Type*} [AddGroup A] (a b c : A) :
    @Ternar.br A (ofAddGroup A).toTernar a b c = a - b + c := by rfl

/-! ### Section 2: Pointed Heaps and Equivalence with Groups -/

/-- A *pointed heap* is a heap equipped with a distinguished basepoint `pt`. -/
class PointedHeap (H : Type*) extends _root_.Heap H where
  /-- The distinguished basepoint of the pointed heap. -/
  pt : H

/-- Two pointed heap structures on `H` are equal iff their brackets and basepoints agree. -/
@[ext]
theorem PointedHeap.ext {H : Type*} {h₁ h₂ : PointedHeap H}
    (hbr : ∀ a b c : H, @Ternar.br H h₁.toTernar a b c = @Ternar.br H h₂.toTernar a b c)
    (hpt : @PointedHeap.pt H h₁ = @PointedHeap.pt H h₂) : h₁ = h₂ := by
  cases h₁; cases h₂; congr; exact _root_.Heap.ext hbr

/-- Canonical pointed heap structure on a group `G`, with `⁅a, b, c⁆ = a * b⁻¹ * c` and
basepoint `1`. -/
@[expose, instance_reducible]
def PointedHeap.ofGroup (G : Type*) [Group G] : PointedHeap G where
  toHeap := _root_.Heap.ofGroup G
  pt := 1

/-- Evaluation of the bracket on `Heap.PointedHeap.ofGroup`. -/
@[simp]
theorem PointedHeap.ofGroup_br {G : Type*} [Group G] (a b c : G) :
    @Ternar.br G (PointedHeap.ofGroup G).toTernar a b c = a * b⁻¹ * c := by rfl

/-- The basepoint of `Heap.PointedHeap.ofGroup G` is `1`. -/
@[simp]
theorem PointedHeap.ofGroup_pt (G : Type*) [Group G] :
    @PointedHeap.pt G (PointedHeap.ofGroup G) = 1 := by rfl

/-- Canonical pointed heap structure on an additive group `A`, with `⁅a, b, c⁆ = a - b + c` and
basepoint `0`. -/
@[expose, instance_reducible]
def PointedHeap.ofAddGroup (A : Type*) [AddGroup A] : PointedHeap A where
  toHeap := _root_.Heap.ofAddGroup A
  pt := 0

/-- Evaluation of the bracket on `Heap.PointedHeap.ofAddGroup`. -/
theorem PointedHeap.ofAddGroup_br {A : Type*} [AddGroup A] (a b c : A) :
    @Ternar.br A (PointedHeap.ofAddGroup A).toTernar a b c = a - b + c := by rfl

/-- The basepoint of `Heap.PointedHeap.ofAddGroup A` is `0`. -/
@[simp]
theorem PointedHeap.ofAddGroup_pt (A : Type*) [AddGroup A] :
    @PointedHeap.pt A (PointedHeap.ofAddGroup A) = 0 := by rfl

/-- Canonical bijection between group structures and pointed heap structures on `H`, built from
`Heap.pointedEquivGroup` and `Heap.ofGroup`. -/
def groupEquivPointedHeap (H : Type*) : Group H ≃ PointedHeap H where
  toFun G := @PointedHeap.ofGroup H G
  invFun P := _root_.Heap.pointedEquivGroup H ⟨P.toHeap, P.pt⟩
  left_inv G := (_root_.Heap.pointedEquivGroup H).right_inv G
  right_inv P := by
    have h := congrArg Sigma.fst ((_root_.Heap.pointedEquivGroup H).left_inv ⟨P.toHeap, P.pt⟩)
    exact PointedHeap.ext
      (fun a b c ↦ congrArg (fun x : _root_.Heap H ↦ @Ternar.br H x.toTernar a b c) h) rfl

/-- Definitional characterization of `Heap.groupEquivPointedHeap`. -/
theorem groupEquivPointedHeap_def (H : Type*) (G : Group H) :
    groupEquivPointedHeap H G = @PointedHeap.ofGroup H G := by rfl

/-- Bracket evaluation under `Heap.groupEquivPointedHeap`. -/
theorem groupEquivPointedHeap_apply_br (H : Type*) (G : Group H) (a b c : H) :
    @Ternar.br H (groupEquivPointedHeap H G).toTernar a b c =
      @HMul.hMul H H H (@instHMul H G.toMul)
        (@HMul.hMul H H H (@instHMul H G.toMul) a (@Inv.inv H G.toInv b)) c := by rfl

/-- Basepoint evaluation under `Heap.groupEquivPointedHeap`. -/
theorem groupEquivPointedHeap_apply_pt (H : Type*) (G : Group H) :
    @PointedHeap.pt H (groupEquivPointedHeap H G) =
      @OfNat.ofNat H 1 (@One.toOfNat1 H G.toOne) := by rfl

/-- Multiplication under `(Heap.groupEquivPointedHeap H).symm`. -/
theorem groupEquivPointedHeap_symm_apply_mul (H : Type*) (P : PointedHeap H) (a b : H) :
    @HMul.hMul H H H (@instHMul H ((groupEquivPointedHeap H).symm P).toMul) a b =
      @Ternar.br H P.toTernar a P.pt b := by rfl

/-- Identity element under `(Heap.groupEquivPointedHeap H).symm`. -/
theorem groupEquivPointedHeap_symm_apply_one (H : Type*) (P : PointedHeap H) :
    @OfNat.ofNat H 1 (@One.toOfNat1 H ((groupEquivPointedHeap H).symm P).toOne) = P.pt := by rfl

/-- Inversion under `(Heap.groupEquivPointedHeap H).symm`. -/
theorem groupEquivPointedHeap_symm_apply_inv (H : Type*) (P : PointedHeap H) (a : H) :
    @Inv.inv H ((groupEquivPointedHeap H).symm P).toInv a =
      @Ternar.br H P.toTernar P.pt a P.pt := by rfl

/-- A group `G` is commutative iff its associated heap `Heap.ofGroup G` is abelian. -/
theorem isCommGroup_iff_isAbelianHeap (G : Type*) [Group G] :
    (∀ a b : G, a * b = b * a) ↔ @_root_.Semiheap.IsAbelian G (_root_.Heap.ofGroup G).toTernar :=
  (_root_.Heap.ofGroup_isAbelian_iff G).symm

/-- A group `G` is commutative iff its associated heap bracket is involutive:
`⁅a, ⁅a, b, c⁆, c⁆ = b` for all `a, b, c : G`. -/
theorem isCommGroup_iff_involutive_br (G : Type*) [Group G] :
    (∀ a b : G, a * b = b * a) ↔
      ∀ a b c : G,
        @Ternar.br G (_root_.Heap.ofGroup G).toTernar a
          (@Ternar.br G (_root_.Heap.ofGroup G).toTernar a b c) c = b := by
  rw [isCommGroup_iff_isAbelianHeap G, @isAbelian_iff_involutive G (_root_.Heap.ofGroup G)]

/-- Canonical bijection between commutative group structures and abelian pointed heap structures
on `H`. -/
def commGroupEquivAbelianPointedHeap (H : Type*) :
    CommGroup H ≃ { P : PointedHeap H // @_root_.Semiheap.IsAbelian H P.toTernar } where
  toFun CG :=
    ⟨@PointedHeap.ofGroup H CG.toGroup,
      (@isCommGroup_iff_isAbelianHeap H CG.toGroup).mp CG.mul_comm⟩
  invFun P :=
    { toGroup := @_root_.Heap.toGroup H P.val.toHeap P.val.pt
      mul_comm := fun a b ↦ by
        change @Ternar.br H P.val.toTernar a P.val.pt b = @Ternar.br H P.val.toTernar b P.val.pt a
        exact @_root_.Semiheap.IsAbelian.br_comm H P.val.toTernar P.property a P.val.pt b }
  left_inv CG := by
    apply CommGroup.ext; funext a b
    let _ : CommGroup H := CG
    change a * (1 : H)⁻¹ * b = a * b
    rw [inv_one, mul_one]
  right_inv P := Subtype.ext ((groupEquivPointedHeap H).right_inv P.val)

/-- Underlying pointed heap of `Heap.commGroupEquivAbelianPointedHeap`. -/
@[simp]
theorem commGroupEquivAbelianPointedHeap_apply_val (H : Type*) (CG : CommGroup H) :
    (commGroupEquivAbelianPointedHeap H CG).val = groupEquivPointedHeap H CG.toGroup := by
  exact (groupEquivPointedHeap_def H CG.toGroup).symm

/-- Underlying group of `(Heap.commGroupEquivAbelianPointedHeap H).symm`. -/
@[simp]
theorem commGroupEquivAbelianPointedHeap_symm_apply_toGroup (H : Type*)
    (P : { P : PointedHeap H // @_root_.Semiheap.IsAbelian H P.toTernar }) :
    ((commGroupEquivAbelianPointedHeap H).symm P).toGroup =
      (groupEquivPointedHeap H).symm P.val := by rfl

/-! ### Section 3: Pointed Heap Morphisms and Categories -/

/-- A morphism of pointed heaps `f : H₁ → H₂` is a `TernarHom` preserving the distinguished
basepoint `PointedHeap.pt`. -/
structure PointedHeapHom (H₁ : Type u) (H₂ : Type v) [PointedHeap H₁] [PointedHeap H₂]
    extends TernarHom H₁ H₂ where
  /-- Preservation of the distinguished basepoint. -/
  map_pt' : toFun PointedHeap.pt = PointedHeap.pt

/-- Underlying `TernarHom` of a `Heap.PointedHeapHom`. -/
add_decl_doc PointedHeapHom.toTernarHom

namespace PointedHeapHom

/-- The identity morphism of a pointed heap. -/
def id (H : Type u) [PointedHeap H] : PointedHeapHom H H where
  toTernarHom := TernarHom.id H
  map_pt' := rfl

/-- `Heap.PointedHeapHom H H` is inhabited by `Heap.PointedHeapHom.id H`. -/
instance instInhabited (H : Type u) [PointedHeap H] : Inhabited (PointedHeapHom H H) :=
  ⟨id H⟩

section Basic
variable {H₁ : Type u} {H₂ : Type v} {H₃ : Type w}
variable [PointedHeap H₁] [PointedHeap H₂] [PointedHeap H₃]

/-- `FunLike` instance for `Heap.PointedHeapHom`. -/
instance instFunLike : FunLike (PointedHeapHom H₁ H₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr 1
    exact DFunLike.coe_injective h

/-- Coercion to underlying function agrees with `toFun`. -/
theorem toFun_eq_coe (f : PointedHeapHom H₁ H₂) : f.toFun = f := rfl

/-- Coercion of the underlying `TernarHom` agrees with coercion of `PointedHeapHom`. -/
@[simp]
theorem coe_toTernarHom (f : PointedHeapHom H₁ H₂) : ⇑f.toTernarHom = f := rfl

/-- Evaluation of `PointedHeapHom.toTernarHom`. -/
@[grind =]
theorem toTernarHom_apply (f : PointedHeapHom H₁ H₂) (a : H₁) : f.toTernarHom a = f a := rfl

/-- Extensionality for pointed heap morphisms. -/
@[ext]
theorem ext {f g : PointedHeapHom H₁ H₂} (h : ∀ a : H₁, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `PointedHeapHom.mk`. -/
@[simp, grind =]
theorem coe_mk (f : TernarHom H₁ H₂) (hpt : f PointedHeap.pt = PointedHeap.pt) :
    (PointedHeapHom.mk f hpt : H₁ → H₂) = f := rfl

/-- Pointed heap morphisms preserve `Ternar.br`. -/
@[simp, grind =]
theorem map_br (f : PointedHeapHom H₁ H₂) (a b c : H₁) :
    f (Ternar.br a b c) = Ternar.br (f a) (f b) (f c) := f.map_br' a b c

/-- Pointed heap morphisms preserve the basepoint `PointedHeap.pt`. -/
@[simp, grind =]
theorem map_pt (f : PointedHeapHom H₁ H₂) : f PointedHeap.pt = PointedHeap.pt := f.map_pt'

/-- Composition of pointed heap morphisms. -/
def comp (g : PointedHeapHom H₂ H₃) (f : PointedHeapHom H₁ H₂) : PointedHeapHom H₁ H₃ where
  toTernarHom := g.toTernarHom.comp f.toTernarHom
  map_pt' := by
    change g (f PointedHeap.pt) = PointedHeap.pt
    rw [f.map_pt, g.map_pt]

/-- Evaluation of `Heap.PointedHeapHom.id`. -/
@[simp, grind =]
theorem id_apply (a : H₁) : PointedHeapHom.id H₁ a = a := by rfl

/-- Evaluation of `Heap.PointedHeapHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : PointedHeapHom H₂ H₃) (f : PointedHeapHom H₁ H₂) (a : H₁) :
    (g.comp f) a = g (f a) := by rfl

/-- Left identity law for `Heap.PointedHeapHom.comp`. -/
@[simp, grind =]
theorem id_comp (f : PointedHeapHom H₁ H₂) :
    (PointedHeapHom.id H₂).comp f = f := ext fun _ ↦ by rfl

/-- Right identity law for `Heap.PointedHeapHom.comp`. -/
@[simp, grind =]
theorem comp_id (f : PointedHeapHom H₁ H₂) :
    f.comp (PointedHeapHom.id H₁) = f := ext fun _ ↦ by rfl

/-- Associativity of `Heap.PointedHeapHom.comp`. -/
theorem comp_assoc {H₄ : Type*} [PointedHeap H₄]
    (h : PointedHeapHom H₃ H₄) (g : PointedHeapHom H₂ H₃) (f : PointedHeapHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ by rfl

end Basic
end PointedHeapHom

/-- A map `f : G → H` between groups preserves multiplication and `1` iff it preserves the
associated pointed heap bracket and basepoint. -/
theorem isMonoidHom_iff_isPointedHeapHom {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G → H) :
    ((∀ a b : G, f (a * b) = f a * f b) ∧ f 1 = 1) ↔
      ((∀ a b c : G,
        f (@Ternar.br G (PointedHeap.ofGroup G).toTernar a b c) =
          @Ternar.br H (PointedHeap.ofGroup H).toTernar (f a) (f b) (f c)) ∧
       f (@PointedHeap.pt G (PointedHeap.ofGroup G)) =
         @PointedHeap.pt H (PointedHeap.ofGroup H)) := by
  constructor
  · rintro ⟨hmul, hone⟩
    refine ⟨fun a b c ↦ ?_, by simpa only [PointedHeap.ofGroup_pt] using hone⟩
    simp only [PointedHeap.ofGroup_br]
    have hinv : f b⁻¹ = (f b)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← hmul, inv_mul_cancel, hone])
    rw [hmul, hmul, hinv]
  · rintro ⟨hheap, hpt⟩
    have hpt' : f 1 = 1 := by simpa only [PointedHeap.ofGroup_pt] using hpt
    refine ⟨fun a b ↦ ?_, hpt'⟩
    have h := hheap a 1 b
    simpa only [PointedHeap.ofGroup_br, hpt', inv_one, mul_one] using h

/-- Canonical bijection between group homomorphisms `G →* H` and pointed heap morphisms between the
associated pointed heaps. -/
def monoidHomEquivPointedHeapHom (G : Type u) (H : Type v) [Group G] [Group H] :
    (G →* H) ≃ @PointedHeapHom G H (PointedHeap.ofGroup G) (PointedHeap.ofGroup H) where
  toFun f :=
    let _ : PointedHeap G := PointedHeap.ofGroup G
    let _ : PointedHeap H := PointedHeap.ofGroup H
    { toTernarHom :=
        { toFun := f
          map_br' := fun a b c ↦ by
            simp only [PointedHeap.ofGroup_br, map_mul, map_inv] }
      map_pt' := by simpa only [PointedHeap.ofGroup_pt] using f.map_one }
  invFun f :=
    let _ : PointedHeap G := PointedHeap.ofGroup G
    let _ : PointedHeap H := PointedHeap.ofGroup H
    { toFun := f
      map_one' := by simpa only [PointedHeap.ofGroup_pt] using f.map_pt
      map_mul' := fun a b ↦ by
        have h := f.map_br a 1 b
        have hpt' : f 1 = 1 := by simpa only [PointedHeap.ofGroup_pt] using f.map_pt
        simpa only [PointedHeap.ofGroup_br, hpt', inv_one, mul_one] using h }
  left_inv _ := by ext; rfl
  right_inv f := by cases f with | mk t _ => cases t; rfl

/-- Evaluation of `Heap.monoidHomEquivPointedHeapHom`. -/
@[simp]
theorem monoidHomEquivPointedHeapHom_apply (G : Type u) (H : Type v) [Group G] [Group H]
    (f : G →* H) (a : G) :
    (monoidHomEquivPointedHeapHom G H f) a = f a := by rfl

/-- Inverse evaluation of `Heap.monoidHomEquivPointedHeapHom`. -/
@[simp]
theorem monoidHomEquivPointedHeapHom_symm_apply (G : Type u) (H : Type v) [Group G] [Group H]
    (f : @PointedHeapHom G H (PointedHeap.ofGroup G) (PointedHeap.ofGroup H)) (a : G) :
    (monoidHomEquivPointedHeapHom G H).symm f a = f a := by rfl

/-- The bundled category of Prüfer–Baer heaps and ternar morphisms. -/
structure HeapCat : Type (u + 1) where
  /-- The underlying type of a heap object. -/
  carrier : Type u
  /-- The heap structure on `carrier`. -/
  [str : _root_.Heap carrier]

attribute [instance] HeapCat.str

namespace HeapCat

/-- Coercion from a `HeapCat` object to its carrier type. -/
instance instCoeSort : CoeSort HeapCat.{u} (Type u) := ⟨HeapCat.carrier⟩

/-- Construct a bundled `HeapCat` object from a type with a `Heap` instance. -/
abbrev of (H : Type u) [_root_.Heap H] : HeapCat.{u} := ⟨H⟩

/-- Morphisms in `HeapCat`. -/
@[ext]
structure Hom (X Y : HeapCat.{u}) where
  /-- The underlying ternar morphism. -/
  hom' : TernarHom X Y

/-- Category instance on `HeapCat`. -/
instance instCategory : Category HeapCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨TernarHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `HeapCat` over `TernarHom`. -/
instance instConcreteCategory : ConcreteCategory HeapCat.{u} (fun X Y ↦ TernarHom X Y) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Turn a morphism in `HeapCat` back into a `TernarHom`. -/
abbrev Hom.hom {X Y : HeapCat.{u}} (f : Hom X Y) : TernarHom X Y :=
  ConcreteCategory.hom (C := HeapCat.{u}) f

/-- View a `TernarHom` as a morphism in `HeapCat`. -/
abbrev ofHom {X Y : Type u} [_root_.Heap X] [_root_.Heap Y] (f : TernarHom X Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := HeapCat.{u}) f

/-- Underlying `TernarHom` of an identity morphism in `HeapCat`. -/
@[simp]
theorem hom_id {X : HeapCat.{u}} : (𝟙 X : X ⟶ X).hom = TernarHom.id X := rfl

/-- Underlying `TernarHom` of a composite morphism in `HeapCat`. -/
@[simp]
theorem hom_comp {X Y Z : HeapCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extracting the `TernarHom` from `HeapCat.ofHom f` recovers `f`. -/
@[simp]
theorem hom_ofHom {X Y : Type u} [_root_.Heap X] [_root_.Heap Y] (f : TernarHom X Y) :
    (ofHom f).hom = f := rfl

/-- Wrapping `f.hom` via `HeapCat.ofHom` recovers `f`. -/
@[simp]
theorem ofHom_hom {X Y : HeapCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Extensionality for morphisms in `HeapCat`. -/
@[ext]
theorem ext {X Y : HeapCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

end HeapCat

/-- The bundled category of pointed Prüfer–Baer heaps and pointed heap morphisms. -/
structure PointedHeapCat : Type (u + 1) where
  /-- The underlying type of a pointed heap object. -/
  carrier : Type u
  /-- The pointed heap structure on `carrier`. -/
  [str : PointedHeap carrier]

attribute [instance] PointedHeapCat.str

namespace PointedHeapCat

/-- Coercion from a `PointedHeapCat` object to its carrier type. -/
instance instCoeSort : CoeSort PointedHeapCat.{u} (Type u) := ⟨PointedHeapCat.carrier⟩

/-- Construct a bundled `PointedHeapCat` object from a type with a `PointedHeap` instance. -/
abbrev of (H : Type u) [PointedHeap H] : PointedHeapCat.{u} := ⟨H⟩

/-- Morphisms in `PointedHeapCat`. -/
@[ext]
structure Hom (X Y : PointedHeapCat.{u}) where
  /-- The underlying pointed heap morphism. -/
  hom' : PointedHeapHom X Y

/-- Category instance on `PointedHeapCat`. -/
instance instCategory : Category PointedHeapCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨PointedHeapHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category instance on `PointedHeapCat` over `PointedHeapHom`. -/
instance instConcreteCategory :
    ConcreteCategory PointedHeapCat.{u} (fun X Y ↦ PointedHeapHom X Y) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Turn a morphism in `PointedHeapCat` back into a `PointedHeapHom`. -/
abbrev Hom.hom {X Y : PointedHeapCat.{u}} (f : Hom X Y) : PointedHeapHom X Y :=
  ConcreteCategory.hom (C := PointedHeapCat.{u}) f

/-- View a `PointedHeapHom` as a morphism in `PointedHeapCat`. -/
abbrev ofHom {X Y : Type u} [PointedHeap X] [PointedHeap Y] (f : PointedHeapHom X Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := PointedHeapCat.{u}) f

/-- Underlying `PointedHeapHom` of an identity morphism in `PointedHeapCat`. -/
@[simp]
theorem hom_id {X : PointedHeapCat.{u}} :
    (𝟙 X : X ⟶ X).hom = PointedHeapHom.id X := rfl

/-- Underlying `PointedHeapHom` of a composite morphism in `PointedHeapCat`. -/
@[simp]
theorem hom_comp {X Y Z : PointedHeapCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extracting the `PointedHeapHom` from `PointedHeapCat.ofHom f` recovers `f`. -/
@[simp]
theorem hom_ofHom {X Y : Type u} [PointedHeap X] [PointedHeap Y]
    (f : PointedHeapHom X Y) : (ofHom f).hom = f := rfl

/-- Wrapping `f.hom` via `PointedHeapCat.ofHom` recovers `f`. -/
@[simp]
theorem ofHom_hom {X Y : PointedHeapCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Extensionality for morphisms in `PointedHeapCat`. -/
@[ext]
theorem ext {X Y : PointedHeapCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- Forgetful functor from pointed heaps to heaps. -/
@[expose]
def forgetToHeapCat : PointedHeapCat.{u} ⥤ HeapCat.{u} where
  obj X := ⟨X.carrier⟩
  map f := HeapCat.ofHom f.hom.toTernarHom
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; simp

/-- Carrier of `Heap.PointedHeapCat.forgetToHeapCat.obj X`. -/
theorem forgetToHeapCat_obj_carrier (X : PointedHeapCat.{u}) :
    (forgetToHeapCat.obj X).carrier = X.carrier := rfl

/-- Action of `Heap.PointedHeapCat.forgetToHeapCat` on morphisms. -/
@[simp]
theorem forgetToHeapCat_map_apply {X Y : PointedHeapCat.{u}} (f : X ⟶ Y) (x : X) :
    (forgetToHeapCat.map f) x = f x := rfl

/-- Functor from pointed heaps to groups, sending a pointed heap `(H, pt)` to `Heap.toGroup pt`. -/
@[expose]
def toGrpCat : PointedHeapCat.{u} ⥤ GrpCat.{u} where
  obj X := @GrpCat.of X.carrier (@_root_.Heap.toGroup X.carrier X.str.toHeap X.str.pt)
  map {X Y} f :=
    let gX : Group X.carrier := @_root_.Heap.toGroup X.carrier X.str.toHeap X.str.pt
    let gY : Group Y.carrier := @_root_.Heap.toGroup Y.carrier Y.str.toHeap Y.str.pt
    @GrpCat.ofHom X.carrier Y.carrier gX gY
      (@MonoidHom.mk X.carrier Y.carrier gX.toMulOne gY.toMulOne
        (@OneHom.mk X.carrier Y.carrier gX.toOne gY.toOne f.hom.toFun f.hom.map_pt')
        (fun a b ↦ by
          change f.hom (Ternar.br a PointedHeap.pt b) =
            Ternar.br (f.hom a) PointedHeap.pt (f.hom b)
          rw [f.hom.map_br, f.hom.map_pt]))
  map_id _ := by apply GrpCat.ext; intro x; rfl
  map_comp _ _ := by apply GrpCat.ext; intro x; simp

/-- Functor from groups to pointed heaps, sending a group `G` to `Heap.PointedHeap.ofGroup G`. -/
@[expose]
def ofGrpCat : GrpCat.{u} ⥤ PointedHeapCat.{u} where
  obj G := @PointedHeapCat.of G.carrier (@PointedHeap.ofGroup G.carrier G.str)
  map {G H} f :=
    let _ : PointedHeap G.carrier := PointedHeap.ofGroup G.carrier
    let _ : PointedHeap H.carrier := PointedHeap.ofGroup H.carrier
    PointedHeapCat.ofHom
      { toTernarHom :=
          { toFun := f.hom
            map_br' := fun a b c ↦ by
              simp only [PointedHeap.ofGroup_br, map_mul, map_inv] }
        map_pt' := by simpa only [PointedHeap.ofGroup_pt] using f.hom.map_one }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; simp; rfl

/-- Carrier of `Heap.PointedHeapCat.toGrpCat.obj X`. -/
theorem toGrpCat_obj_carrier (X : PointedHeapCat.{u}) :
    (toGrpCat.obj X).carrier = X.carrier := rfl

/-- Carrier of `Heap.PointedHeapCat.ofGrpCat.obj G`. -/
theorem ofGrpCat_obj_carrier (G : GrpCat.{u}) :
    (ofGrpCat.obj G).carrier = G.carrier := rfl

/-- Evaluation of `Heap.PointedHeapCat.toGrpCat.map`. -/
@[simp]
theorem toGrpCat_map_apply {X Y : PointedHeapCat.{u}} (f : X ⟶ Y) (x : toGrpCat.obj X) :
    (toGrpCat.map f) x = f x := rfl

/-- Evaluation of `Heap.PointedHeapCat.ofGrpCat.map`. -/
@[simp]
theorem ofGrpCat_map_apply {G H : GrpCat.{u}} (f : G ⟶ H) (x : ofGrpCat.obj G) :
    (ofGrpCat.map f) x = f x := rfl

private theorem pointedHeapCat_eqToHom_comp_eq {α β : Type u}
    {hα₁ hα₂ : PointedHeap α} {hβ₁ hβ₂ : PointedHeap β}
    (heqα : hα₁ = hα₂) (heqβ : hβ₁ = hβ₂)
    (f : @PointedHeapCat.mk α hα₂ ⟶ @PointedHeapCat.mk β hβ₂)
    (g : @PointedHeapCat.mk α hα₁ ⟶ @PointedHeapCat.mk β hβ₁)
    (hfun : ∀ x : α, g x = f x) :
    g = CategoryTheory.eqToHom (congrArg (fun h ↦ @PointedHeapCat.mk α h) heqα) ≫ f ≫
      CategoryTheory.eqToHom (congrArg (fun h ↦ @PointedHeapCat.mk β h) heqβ.symm) := by
  subst heqα; subst heqβ; ext x; simpa using hfun x

private theorem grpCat_eqToHom_comp_eq {α β : Type u}
    {gα₁ gα₂ : Group α} {gβ₁ gβ₂ : Group β}
    (heqα : gα₁ = gα₂) (heqβ : gβ₁ = gβ₂)
    (f : @GrpCat.mk α gα₂ ⟶ @GrpCat.mk β gβ₂)
    (g : @GrpCat.mk α gα₁ ⟶ @GrpCat.mk β gβ₁)
    (hfun : ∀ x : α, g x = f x) :
    g = CategoryTheory.eqToHom (congrArg (fun k ↦ @GrpCat.mk α k) heqα) ≫ f ≫
      CategoryTheory.eqToHom (congrArg (fun k ↦ @GrpCat.mk β k) heqβ.symm) := by
  subst heqα; subst heqβ; ext x; simpa using hfun x

/-- Strict left inverse: `toGrpCat ⋙ ofGrpCat = 𝟭 PointedHeapCat`. -/
theorem toGrpCat_comp_ofGrpCat :
    toGrpCat.{u} ⋙ ofGrpCat.{u} = 𝟭 PointedHeapCat.{u} := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro X
    cases X with
    | @mk carrier hX =>
      change @PointedHeapCat.mk carrier
        (@PointedHeap.ofGroup carrier (@_root_.Heap.toGroup carrier hX.toHeap hX.pt)) =
        @PointedHeapCat.mk carrier hX
      exact congrArg (fun h ↦ @PointedHeapCat.mk carrier h)
        ((groupEquivPointedHeap carrier).right_inv hX)
  · intro X Y f
    cases X with
    | @mk α hα =>
      cases Y with
      | @mk β hβ =>
        exact pointedHeapCat_eqToHom_comp_eq
          ((groupEquivPointedHeap α).right_inv hα)
          ((groupEquivPointedHeap β).right_inv hβ)
          f (ofGrpCat.map (toGrpCat.map f)) (fun _ ↦ rfl)

/-- Strict right inverse: `ofGrpCat ⋙ toGrpCat = 𝟭 GrpCat`. -/
theorem ofGrpCat_comp_toGrpCat :
    ofGrpCat.{u} ⋙ toGrpCat.{u} = 𝟭 GrpCat.{u} := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro G
    cases G with
    | @mk carrier gG =>
      change @GrpCat.mk carrier
        (@_root_.Heap.toGroup carrier (@PointedHeap.ofGroup carrier gG).toHeap
          (@PointedHeap.ofGroup carrier gG).pt) = @GrpCat.mk carrier gG
      exact congrArg (fun g ↦ @GrpCat.mk carrier g)
        ((groupEquivPointedHeap carrier).left_inv gG)
  · intro G H f
    cases G with
    | @mk α gα =>
      cases H with
      | @mk β gβ =>
        exact grpCat_eqToHom_comp_eq
          ((groupEquivPointedHeap α).left_inv gα)
          ((groupEquivPointedHeap β).left_inv gβ)
          f (toGrpCat.map (ofGrpCat.map f)) (fun _ ↦ rfl)

/-- Bundled equivalence of categories `PointedHeapCat ≌ GrpCat` induced by the strict
isomorphism `(toGrpCat, ofGrpCat)`. -/
def equivalenceGrpCat : PointedHeapCat.{u} ≌ GrpCat.{u} where
  functor := toGrpCat.{u}
  inverse := ofGrpCat.{u}
  unitIso := CategoryTheory.NatIso.ofComponents (fun X ↦
    { hom := { hom' := {
        toTernarHom := {
          toFun := fun x ↦ x
          map_br' := fun a b c ↦
            (congrFun (congrFun (congrFun (congrArg (fun H ↦ @Ternar.br X.carrier H.toTernar)
              ((groupEquivPointedHeap X.carrier).right_inv X.str)) a) b) c).symm }
        map_pt' := rfl } }
      inv := { hom' := {
        toTernarHom := {
          toFun := fun x ↦ x
          map_br' := fun a b c ↦
            congrFun (congrFun (congrFun (congrArg (fun H ↦ @Ternar.br X.carrier H.toTernar)
              ((groupEquivPointedHeap X.carrier).right_inv X.str)) a) b) c }
        map_pt' := rfl } }
      hom_inv_id := by ext x; rfl
      inv_hom_id := by ext x; rfl }) (fun _ ↦ by ext x; rfl)
  counitIso := CategoryTheory.NatIso.ofComponents (fun G ↦
    let gG : Group G.carrier :=
      @_root_.Heap.toGroup G.carrier (@PointedHeap.ofGroup G.carrier G.str).toHeap
        (@PointedHeap.ofGroup G.carrier G.str).pt
    { hom := @GrpCat.ofHom G.carrier G.carrier gG G.str
        (@MonoidHom.mk G.carrier G.carrier gG.toMulOne G.str.toMulOne
          (@OneHom.mk G.carrier G.carrier gG.toOne G.str.toOne (fun x ↦ x) rfl)
          (fun a b ↦ by
            let _ : Group G.carrier := G.str
            change a * (1 : G.carrier)⁻¹ * b = a * b
            rw [inv_one, mul_one]))
      inv := @GrpCat.ofHom G.carrier G.carrier G.str gG
        (@MonoidHom.mk G.carrier G.carrier G.str.toMulOne gG.toMulOne
          (@OneHom.mk G.carrier G.carrier G.str.toOne gG.toOne (fun x ↦ x) rfl)
          (fun a b ↦ by
            let _ : Group G.carrier := G.str
            change a * b = a * (1 : G.carrier)⁻¹ * b
            rw [inv_one, mul_one]))
      hom_inv_id := by ext x; rfl
      inv_hom_id := by ext x; rfl }) (fun _ ↦ by ext x; rfl)
  functor_unitIso_comp _ := by ext x; rfl

end PointedHeapCat

/-! ### Section 4: Nontrivial Witnesses -/

/-- The canonical `[Nontrivial]` abelian heap `Int.subAddHeap` on `ℤ` satisfies the involutivity
identity `⁅a, ⁅a, b, c⁆, c⁆ = b`. -/
theorem intSubAddHeap_involutive (a b c : ℤ) :
    @Ternar.br ℤ Int.subAddHeap.toTernar a
      (@Ternar.br ℤ Int.subAddHeap.toTernar a b c) c = b :=
  (@isAbelian_iff_involutive ℤ Int.subAddHeap).mp Int.isAbelian_subAddHeap a b c

/-- The symmetric group `Equiv.Perm (Fin 3)` with its canonical group heap structure is a
`[Nontrivial]` non-abelian heap. -/
theorem permFin3_not_isAbelianHeap :
    ¬ @_root_.Semiheap.IsAbelian (Equiv.Perm (Fin 3))
        (_root_.Heap.ofGroup (Equiv.Perm (Fin 3))).toTernar := by
  intro hab
  have hcomm := (isCommGroup_iff_isAbelianHeap (Equiv.Perm (Fin 3))).mpr hab
  have h := hcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  revert h0; decide

/-- The ternary projection `(a, b, c) ↦ a` on `Bool` fails the left Mal'tsev identity and is
therefore not a heap operation on the `[Nontrivial]` type `Bool`. -/
theorem bool_not_isHeapOp : ¬ IsHeapOp (fun (a _ _ : Bool) ↦ a) := by
  intro h
  have hml := h.2.1 false true
  cases hml

end Heap
