module

public import PaperLib.Algebra.LeftBrace.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Basic

import Mathlib.Tactic.Abel

/-!
# Abelian Heaps, Trusses, and Braceable Subtrusses

This module develops Brzeziński's algebraic theory of abelian heaps, associative two-sided trusses,
ring-induced trusses, subtrusses, braceable trusses, and unipotent affine coset subtrusses, together
with the Prüfer--Baer retract correspondence between abelian heaps and abelian groups and
Brzeziński's equivalence between braceable trusses and two-sided braces.

## Main declarations

- `PaperLib.AbelianHeap`, `PaperLib.AbelianHeap.heapOp`, `PaperLib.AbelianHeap.heapOp_assoc`,
  `PaperLib.AbelianHeap.heapOp_self_left`, `PaperLib.AbelianHeap.heapOp_self_right`,
  `PaperLib.AbelianHeap.heapOp_comm`, `PaperLib.AbelianHeap.heapOp_cancel_mid_left`,
  `PaperLib.AbelianHeap.heapOp_cancel_mid_right`, `PaperLib.AbelianHeap.heapOp_cancel_outer_left`,
  `PaperLib.AbelianHeap.heapOp_cancel_outer_right`, `PaperLib.AbelianHeap.heapOp_cancel_mid`,
  `PaperLib.AbelianHeap.heapOp_mid_assoc`, `PaperLib.AbelianHeap.translateEquiv`,
  `PaperLib.AbelianHeap.reflectEquiv`: abelian heap typeclass, cancellation and
  middle-associativity identities, and ternary translation/reflection equivalences.
- `PaperLib.AbelianHeap.Retract`, `PaperLib.AbelianHeap.toRetract`,
  `PaperLib.AbelianHeap.ofRetract`, `PaperLib.AbelianHeap.Retract.instAddCommGroup`,
  `PaperLib.AbelianHeap.retractAddEquiv`, `PaperLib.AddCommGroup.toAbelianHeap`,
  `PaperLib.AbelianHeap.exists_addCommGroup_iff_nonempty`,
  `PaperLib.AbelianHeap.exists_addCommGroup_ternary_iff`: Prüfer--Baer $e$-retract abelian group,
  basepoint change isomorphism, abelian-group-induced heap, and nonemptiness characterization.
- `PaperLib.Truss`, `PaperLib.Truss.mul_heapOp`, `PaperLib.Truss.heapOp_mul`,
  `PaperLib.Ring.instTruss`, `PaperLib.Ring.heapOp_apply`, `PaperLib.Truss.ternarySet`,
  `PaperLib.Truss.mem_ternarySet_iff`: associative two-sided trusses, ring-induced trusses $T(R)$,
  and pointwise ternary subset products $[X, Y, Z]$.
- `PaperLib.TrussHom`, `PaperLib.TrussEquiv`, `PaperLib.RingHom.toTrussHom`,
  `PaperLib.RingEquiv.toTrussEquiv`, `PaperLib.TrussHom.image_ternarySet`,
  `PaperLib.TrussEquiv.image_ternarySet`, `PaperLib.TrussEquiv.ternarySet_eq_univ_iff`: bundled
  truss homomorphisms and isomorphisms, functoriality from rings, and invariance of ternary subset
  decompositions.
- `PaperLib.Subtruss`, `PaperLib.Subtruss.instCompleteLattice`, `PaperLib.Subtruss.closure`,
  `PaperLib.Subtruss.gi`, `PaperLib.Subtruss.instTruss`, `PaperLib.Subtruss.subtype`,
  `PaperLib.Subtruss.map`, `PaperLib.Subtruss.comap`, `PaperLib.Subtruss.gc_map_comap`,
  `PaperLib.Subtruss.equivMap`: bundled subtrusses, complete lattice structure, induced truss, and
  covariant/contravariant functoriality.
- `PaperLib.Truss.IsBraceable`, `PaperLib.Truss.isBraceable_iff_exists_group`,
  `PaperLib.Subtruss.IsBraceable`, `PaperLib.Subtruss.isBraceable_iff`,
  `PaperLib.Subtruss.isBraceable_map_equiv_iff`, `PaperLib.BraceableTruss`,
  `PaperLib.LeftBrace.IsTwoSided`, `PaperLib.BraceableTruss.instLeftBraceRetractOne`,
  `PaperLib.BraceableTruss.instIsTwoSidedRetractOne`,
  `PaperLib.BraceableTruss.retractOne_add_mul_add_self`, `PaperLib.LeftBrace.toBraceableTruss`:
  braceable trusses and subtrusses, invariance under truss isomorphisms, and Brzeziński's
  equivalence with two-sided braces.
- `PaperLib.NonUnitalSubring.oneAddSubtruss`, `PaperLib.NonUnitalSubring.mem_oneAddSubtruss_iff`,
  `PaperLib.NonUnitalSubring.isBraceable_oneAddSubtruss_of_isNilpotent`,
  `PaperLib.NonUnitalSubring.ternarySet_oneAddSubtruss_eq_univ`,
  `PaperLib.NonUnitalSubring.ternarySet_oneAddSubtruss_eq_univ_iff`,
  `PaperLib.NonUnitalSubring.toAddSubgroup_sup_eq_top_iff_ternarySet_eq_univ`: unipotent affine
  coset subtrusses $1 + S$ of non-unital subrings, braceability for nil subrings, and ternary ring
  decompositions $R = [1 + S_1, 1 + S_2, 1 + S_3]$.
- `PaperLib.Subtruss.oddIntSubtruss`, `PaperLib.Subtruss.zero_notMem_oddIntSubtruss`,
  `PaperLib.Subtruss.not_isBraceable_oddIntSubtruss`,
  `PaperLib.Subtruss.twoZMod4NonUnitalSubring`, `PaperLib.Subtruss.oneAddTwoZMod4Subtruss`,
  `PaperLib.Subtruss.zero_notMem_oneAddTwoZMod4Subtruss`,
  `PaperLib.Subtruss.isBraceable_oneAddTwoZMod4Subtruss`: concrete separation witnesses in
  $\mathbb{Z}$ and $\mathbb{Z}/4\mathbb{Z}$.

## References

* Simion Breaz, Cristian Rafiliu, *Decompositions of matrices by using commutators*,
  arXiv:2209.03195 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section AbelianHeaps

/-- An **abelian heap** is a (possibly empty) type $T$ equipped with a ternary operation
$[-, -, -] : T \to T \to T \to T$ (`AbelianHeap.heapOp`) satisfying ternary associativity, left and
right Mal'cev cancellation, and heap commutativity. -/
class AbelianHeap (T : Type*) where
  /-- The ternary heap operation $[x, y, z]$. -/
  heapOp : T → T → T → T
  /-- Ternary associativity: $[[x, y, z], u, v] = [x, y, [z, u, v]]$. -/
  heapOp_assoc : ∀ x y z u v : T, heapOp (heapOp x y z) u v = heapOp x y (heapOp z u v)
  /-- Left Mal'cev cancellation: $[x, x, y] = y$. -/
  heapOp_self_left : ∀ x y : T, heapOp x x y = y
  /-- Right Mal'cev cancellation: $[x, y, y] = x$. -/
  heapOp_self_right : ∀ x y : T, heapOp x y y = x
  /-- Heap commutativity: $[x, y, z] = [z, y, x]$. -/
  heapOp_comm : ∀ x y z : T, heapOp x y z = heapOp z y x

namespace AbelianHeap

attribute [simp, grind =] heapOp_self_left heapOp_self_right

/-- Every empty type carries a unique abelian heap structure. -/
instance instOfIsEmpty {T : Type*} [IsEmpty T] : AbelianHeap T where
  heapOp x := isEmptyElim x
  heapOp_assoc x := isEmptyElim x
  heapOp_self_left x := isEmptyElim x
  heapOp_self_right x := isEmptyElim x
  heapOp_comm x := isEmptyElim x

/-- The Prüfer--Baer **$e$-retract** of a type $T$ at a basepoint $e \in T$, equipping an abelian
heap $(T, [-, -, -])$ with the abelian group operation $x +_e y = [x, e, y]$ and neutral element
$e$. -/
@[expose]
def Retract {T : Type*} (_e : T) : Type _ := T

/-- Reinterpret an element $x \in T$ inside the $e$-retract `AbelianHeap.Retract` $e$. -/
@[expose, implicit_reducible]
def toRetract {T : Type*} (e : T) : T ≃ Retract e :=
  ⟨fun x ↦ x, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality for `AbelianHeap.toRetract`. -/
theorem toRetract_def {T : Type*} (e : T) :
    toRetract e = ⟨fun x ↦ x, fun x ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Extract the underlying element of $T$ from `AbelianHeap.Retract` $e$. -/
@[expose, implicit_reducible]
def ofRetract {T : Type*} (e : T) : Retract e ≃ T := (toRetract e).symm

/-- Definitional equality for `AbelianHeap.ofRetract`. -/
theorem ofRetract_def {T : Type*} (e : T) : ofRetract e = (toRetract e).symm := rfl

@[simp, grind =] theorem toRetract_symm_eq {T : Type*} (e : T) :
    (toRetract e).symm = ofRetract e := rfl

@[simp, grind =] theorem ofRetract_symm_eq {T : Type*} (e : T) :
    (ofRetract e).symm = toRetract e := rfl

@[simp, grind =] theorem ofRetract_toRetract {T : Type*} (e x : T) :
    ofRetract e (toRetract e x) = x := rfl

@[simp, grind =] theorem toRetract_ofRetract {T : Type*} (e : T) (x : Retract e) :
    toRetract e (ofRetract e x) = x := rfl

/-- Extensionality for `AbelianHeap.Retract` $e$. -/
@[ext] theorem Retract.ext {T : Type*} {e : T} {x y : Retract e}
    (h : ofRetract e x = ofRetract e y) : x = y := h

/-- If $T$ is nontrivial, then `AbelianHeap.Retract` $e$ is nontrivial. -/
@[expose]
instance Retract.instNontrivial {T : Type*} [Nontrivial T] (e : T) : Nontrivial (Retract e) :=
  (toRetract e).injective.nontrivial

/-- If $T$ is finite, then `AbelianHeap.Retract` $e$ is finite. -/
@[expose]
instance Retract.instFinite {T : Type*} [Finite T] (e : T) : Finite (Retract e) :=
  Finite.of_equiv T (toRetract e)

/-- If $T$ carries a `Fintype` structure, then so does `AbelianHeap.Retract` $e$. -/
instance Retract.instFintype {T : Type*} [Fintype T] (e : T) : Fintype (Retract e) :=
  Fintype.ofEquiv T (toRetract e)

/-- Zero element $0_e = e$ on `AbelianHeap.Retract` $e$. -/
instance Retract.instZero {T : Type*} (e : T) : Zero (Retract e) := ⟨toRetract e e⟩

@[simp, grind =] theorem ofRetract_zero {T : Type*} (e : T) : ofRetract e 0 = e := rfl

@[grind =] theorem toRetract_self {T : Type*} (e : T) : toRetract e e = 0 := rfl

section HeapLaws

variable {T : Type*} [AbelianHeap T]

/-- Addition $x +_e y = [x, e, y]$ on `AbelianHeap.Retract` $e$. -/
instance Retract.instAdd (e : T) : Add (Retract e) :=
  ⟨fun x y ↦ toRetract e (heapOp (ofRetract e x) e (ofRetract e y))⟩

/-- Additive inverse $-_e x = [e, x, e]$ on `AbelianHeap.Retract` $e$. -/
instance Retract.instNeg (e : T) : Neg (Retract e) :=
  ⟨fun x ↦ toRetract e (heapOp e (ofRetract e x) e)⟩

/-- Subtraction $x -_e y = [x, y, e]$ on `AbelianHeap.Retract` $e$. -/
instance Retract.instSub (e : T) : Sub (Retract e) :=
  ⟨fun x y ↦ toRetract e (heapOp (ofRetract e x) (ofRetract e y) e)⟩

/-- Prüfer--Baer abelian group structure on `AbelianHeap.Retract` $e$, with $0 = e$,
$x +_e y = [x, e, y]$, $-_e x = [e, x, e]$, and $x -_e y = [x, y, e]$. -/
instance Retract.instAddCommGroup (e : T) : AddCommGroup (Retract e) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := Retract.ext (heapOp_assoc (ofRetract e x) e (ofRetract e y) e (ofRetract e z))
  zero_add x := Retract.ext (heapOp_self_left e (ofRetract e x))
  add_zero x := Retract.ext (heapOp_self_right (ofRetract e x) e)
  neg_add_cancel x := Retract.ext (by
    change heapOp (heapOp e (ofRetract e x) e) e (ofRetract e x) = e
    rw [heapOp_assoc, heapOp_self_left, heapOp_self_right])
  sub_eq_add_neg x y := Retract.ext (by
    change heapOp (ofRetract e x) (ofRetract e y) e =
      heapOp (ofRetract e x) e (heapOp e (ofRetract e y) e)
    rw [← heapOp_assoc, heapOp_self_right])
  add_comm x y := Retract.ext (heapOp_comm (ofRetract e x) e (ofRetract e y))

@[simp, grind =] theorem ofRetract_add (e : T) (x y : Retract e) :
    ofRetract e (x + y) = heapOp (ofRetract e x) e (ofRetract e y) := rfl

@[simp, grind =] theorem ofRetract_neg (e : T) (x : Retract e) :
    ofRetract e (-x) = heapOp e (ofRetract e x) e := rfl

@[simp, grind =] theorem ofRetract_sub (e : T) (x y : Retract e) :
    ofRetract e (x - y) = heapOp (ofRetract e x) (ofRetract e y) e := rfl

/-- Ternary alternating sum in `AbelianHeap.Retract` $e$ evaluates to `AbelianHeap.heapOp`. -/
theorem ofRetract_sub_add (e : T) (x y z : Retract e) :
    ofRetract e (x - y + z) = heapOp (ofRetract e x) (ofRetract e y) (ofRetract e z) := by
  rw [ofRetract_add, ofRetract_sub, heapOp_assoc, heapOp_self_left]

/-- Reconstruction of the ternary heap operation inside `AbelianHeap.Retract` $e$. -/
theorem toRetract_heapOp (e x y z : T) :
    toRetract e (heapOp x y z) = toRetract e x - toRetract e y + toRetract e z := by
  apply Retract.ext
  rw [ofRetract_toRetract, ofRetract_sub_add, ofRetract_toRetract, ofRetract_toRetract,
    ofRetract_toRetract]

/-- Prüfer--Baer reconstruction formula $[x, y, z] = (x -_e y) +_e z$ at any basepoint $e \in T$. -/
theorem heapOp_eq_ofRetract_sub_add (e x y z : T) :
    heapOp x y z = ofRetract e (toRetract e x - toRetract e y + toRetract e z) := by
  rw [← toRetract_heapOp, ofRetract_toRetract]

/-- Idempotence of the ternary heap operation: $[x, x, x] = x$. -/
theorem heapOp_idem (x : T) : heapOp x x x = x := heapOp_self_left x x

/-- Adjacent inner-right cancellation: $[[x, y, z], z, u] = [x, y, u]$. -/
@[simp, grind =]
theorem heapOp_cancel_mid_left (x y z u : T) : heapOp (heapOp x y z) z u = heapOp x y u := by
  rw [heapOp_assoc, heapOp_self_left]

/-- Adjacent inner-left cancellation: $[x, y, [y, z, u]] = [x, z, u]$. -/
@[simp, grind =]
theorem heapOp_cancel_mid_right (x y z u : T) : heapOp x y (heapOp y z u) = heapOp x z u := by
  rw [← heapOp_assoc, heapOp_self_right]

/-- Outer-left cancellation: $[[x, y, z], x, u] = [z, y, u]$. -/
@[simp, grind =]
theorem heapOp_cancel_outer_left (x y z u : T) : heapOp (heapOp x y z) x u = heapOp z y u := by
  rw [heapOp_comm x y z, heapOp_cancel_mid_left]

/-- Outer-right cancellation: $[x, u, [y, z, u]] = [x, z, y]$. -/
@[simp, grind =]
theorem heapOp_cancel_outer_right (x y z u : T) : heapOp x u (heapOp y z u) = heapOp x z y := by
  rw [heapOp_comm y z u, heapOp_cancel_mid_right]

/-- Symmetric middle cancellation: $[x, [x, y, z], z] = y$. -/
@[simp, grind =]
theorem heapOp_cancel_mid (x y z : T) : heapOp x (heapOp x y z) z = y := by
  apply (toRetract x).injective
  rw [toRetract_heapOp, toRetract_heapOp]
  abel

/-- Middle para-associativity in an abelian heap: $[x, [y, z, u], v] = [x, u, [z, y, v]]$. -/
theorem heapOp_mid_assoc (x y z u v : T) :
    heapOp x (heapOp y z u) v = heapOp x u (heapOp z y v) := by
  apply (toRetract x).injective
  rw [toRetract_heapOp, toRetract_heapOp, toRetract_heapOp, toRetract_heapOp]
  abel

/-- Ternary translation equivalence $z \mapsto [a, b, z]$ on an abelian heap, with inverse
$z \mapsto [b, a, z]$. -/
@[expose]
def translateEquiv (a b : T) : T ≃ T where
  toFun := heapOp a b
  invFun := heapOp b a
  left_inv z := by rw [heapOp_cancel_mid_right, heapOp_self_left]
  right_inv z := by rw [heapOp_cancel_mid_right, heapOp_self_left]

@[simp, grind =] theorem translateEquiv_apply (a b z : T) :
    translateEquiv a b z = heapOp a b z := rfl

@[simp, grind =] theorem translateEquiv_symm_apply (a b z : T) :
    (translateEquiv a b).symm z = heapOp b a z := rfl

/-- Involutive ternary reflection equivalence $y \mapsto [a, y, b]$ on an abelian heap. -/
@[expose]
def reflectEquiv (a b : T) : T ≃ T where
  toFun y := heapOp a y b
  invFun y := heapOp a y b
  left_inv y := heapOp_cancel_mid a y b
  right_inv y := heapOp_cancel_mid a y b

@[simp, grind =] theorem reflectEquiv_apply (a b y : T) : reflectEquiv a b y = heapOp a y b := rfl

@[simp, grind =] theorem reflectEquiv_symm_apply (a b y : T) :
    (reflectEquiv a b).symm y = heapOp a y b := rfl

/-- Basepoint-change isomorphism $\tau_{e_1, e_2}(x) = [x, e_1, e_2]$ between Prüfer--Baer retracts
`AbelianHeap.Retract` $e_1$ and `AbelianHeap.Retract` $e_2$. -/
@[expose]
def retractAddEquiv (e₁ e₂ : T) : Retract e₁ ≃+ Retract e₂ where
  toFun x := toRetract e₂ (heapOp (ofRetract e₁ x) e₁ e₂)
  invFun y := toRetract e₁ (heapOp (ofRetract e₂ y) e₂ e₁)
  left_inv x := Retract.ext (by
    rw [ofRetract_toRetract, ofRetract_toRetract, heapOp_cancel_mid_left, heapOp_self_right])
  right_inv y := Retract.ext (by
    rw [ofRetract_toRetract, ofRetract_toRetract, heapOp_cancel_mid_left, heapOp_self_right])
  map_add' x y := by
    apply Retract.ext
    apply (toRetract e₁).injective
    rw [ofRetract_toRetract, ofRetract_add e₁, ofRetract_add e₂, ofRetract_toRetract,
      ofRetract_toRetract, toRetract_heapOp e₁, toRetract_heapOp e₁, toRetract_heapOp e₁,
      toRetract_heapOp e₁, toRetract_heapOp e₁]
    abel

@[simp, grind =] theorem ofRetract_retractAddEquiv_apply (e₁ e₂ : T) (x : Retract e₁) :
    ofRetract e₂ (retractAddEquiv e₁ e₂ x) = heapOp (ofRetract e₁ x) e₁ e₂ := rfl

@[simp, grind =] theorem retractAddEquiv_symm (e₁ e₂ : T) :
    (retractAddEquiv e₁ e₂).symm = retractAddEquiv e₂ e₁ := rfl

end HeapLaws

end AbelianHeap

/-- Every additive commutative group $G$ forms an abelian heap under $[x, y, z] = x - y + z$. -/
@[expose, instance_reducible]
def AddCommGroup.toAbelianHeap (G : Type*) [AddCommGroup G] : AbelianHeap G where
  heapOp x y z := x - y + z
  heapOp_assoc _ _ _ _ _ := by abel
  heapOp_self_left _ _ := by abel
  heapOp_self_right _ _ := by abel
  heapOp_comm _ _ _ := by abel

/-- Evaluation of `AbelianHeap.heapOp` for `AddCommGroup.toAbelianHeap`. -/
theorem AddCommGroup.toAbelianHeap_heapOp {G : Type*} [AddCommGroup G] (x y z : G) :
    @AbelianHeap.heapOp G (AddCommGroup.toAbelianHeap G) x y z = x - y + z := rfl

namespace AbelianHeap

/-- An abelian heap $T$ admits an additive commutative group structure realizing
$[x, y, z] = x - y + z$ if and only if $T$ is nonempty. -/
theorem exists_addCommGroup_iff_nonempty {T : Type*} [AbelianHeap T] :
    (∃ inst : AddCommGroup T,
      ∀ x y z : T,
        @HAdd.hAdd T T T (@instHAdd T inst.toAdd)
          (@HSub.hSub T T T (@instHSub T inst.toSub) x y) z = heapOp x y z) ↔
      Nonempty T := by
  constructor
  · rintro ⟨inst, _⟩
    exact ⟨inst.zero⟩
  · rintro ⟨e⟩
    exact ⟨(inferInstance : AddCommGroup (Retract e)),
      fun x y z ↦ (heapOp_eq_ofRetract_sub_add e x y z).symm⟩

/-- Full Prüfer--Baer characterization: a ternary operation `op` on $T$ is given by $x - y + z$ for
some `AddCommGroup` structure on $T$ if and only if $T$ is nonempty and `op` satisfies the abelian
heap axioms. -/
theorem exists_addCommGroup_ternary_iff {T : Type*} (op : T → T → T → T) :
    (∃ inst : AddCommGroup T,
      ∀ x y z : T,
        @HAdd.hAdd T T T (@instHAdd T inst.toAdd)
          (@HSub.hSub T T T (@instHSub T inst.toSub) x y) z = op x y z) ↔
      Nonempty T ∧ ∃ h : AbelianHeap T, @heapOp T h = op := by
  constructor
  · rintro ⟨inst, hop⟩
    let _ : AddCommGroup T := inst
    refine ⟨⟨inst.zero⟩, ⟨AddCommGroup.toAbelianHeap T, ?_⟩⟩
    funext x y z
    exact hop x y z
  · rintro ⟨hne, ⟨h, rfl⟩⟩
    let _ : AbelianHeap T := h
    exact exists_addCommGroup_iff_nonempty.mpr hne

end AbelianHeap

end AbelianHeaps

section TrussesAndMorphisms

/-- An **associative two-sided truss** is an abelian heap $(T, [-, -, -])$ equipped with an
associative multiplication $(T, \cdot)$ distributing over $[-, -, -]$ on both the left and the
right. -/
class Truss (T : Type*) extends AbelianHeap T, Semigroup T where
  /-- Left distributivity: $a \cdot [x, y, z] = [a \cdot x, a \cdot y, a \cdot z]$. -/
  mul_heapOp : ∀ a x y z : T,
    a * AbelianHeap.heapOp x y z = AbelianHeap.heapOp (a * x) (a * y) (a * z)
  /-- Right distributivity: $[x, y, z] \cdot a = [x \cdot a, y \cdot a, z \cdot a]$. -/
  heapOp_mul : ∀ x y z a : T,
    AbelianHeap.heapOp x y z * a = AbelianHeap.heapOp (x * a) (y * a) (z * a)

/-- Every associative ring $R$ carries a canonical truss structure $T(R)$ with
$[x, y, z] = x - y + z$ and ring multiplication. -/
instance Ring.instTruss {R : Type*} [Ring R] : Truss R where
  heapOp x y z := x - y + z
  heapOp_assoc _ _ _ _ _ := by abel
  heapOp_self_left _ _ := by abel
  heapOp_self_right _ _ := by abel
  heapOp_comm _ _ _ := by abel
  mul_heapOp _ _ _ _ := by simp only [mul_add, mul_sub]
  heapOp_mul _ _ _ _ := by simp only [add_mul, sub_mul]

/-- In the ring-induced truss $T(R)$, the heap operation evaluates to $x - y + z$. -/
@[simp, grind =]
theorem Ring.heapOp_apply {R : Type*} [Ring R] (x y z : R) :
    AbelianHeap.heapOp x y z = x - y + z := rfl

namespace Truss

/-- Pointwise ternary subset product $[X, Y, Z] = \{[x, y, z] \mid x \in X,\, y \in Y,\, z \in Z\}$
in an abelian heap $T$. -/
@[expose]
def ternarySet {T : Type*} [AbelianHeap T] (X Y Z : Set T) : Set T :=
  {w | ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, AbelianHeap.heapOp x y z = w}

/-- Definitional equality for `Truss.ternarySet`. -/
theorem ternarySet_def {T : Type*} [AbelianHeap T] (X Y Z : Set T) :
    ternarySet X Y Z = {w | ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, AbelianHeap.heapOp x y z = w} := rfl

@[grind =]
theorem mem_ternarySet_iff {T : Type*} [AbelianHeap T] {X Y Z : Set T} {w : T} :
    w ∈ ternarySet X Y Z ↔ ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, AbelianHeap.heapOp x y z = w := Iff.rfl

/-- If $x \in X$, $y \in Y$, and $z \in Z$, then $[x, y, z] \in [X, Y, Z]$. -/
theorem heapOp_mem_ternarySet {T : Type*} [AbelianHeap T] {X Y Z : Set T} {x y z : T}
    (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) :
    AbelianHeap.heapOp x y z ∈ ternarySet X Y Z := ⟨x, hx, y, hy, z, hz, rfl⟩

/-- Monotonicity of `Truss.ternarySet` in all three subset arguments. -/
theorem ternarySet_mono {T : Type*} [AbelianHeap T] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Set T}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (hZ : Z₁ ⊆ Z₂) :
    ternarySet X₁ Y₁ Z₁ ⊆ ternarySet X₂ Y₂ Z₂ := by
  rintro _ ⟨x, hx, y, hy, z, hz, rfl⟩
  exact ⟨x, hX hx, y, hY hy, z, hZ hz, rfl⟩

end Truss

/-- A bundled **truss homomorphism** between trusses $T$ and $U$ is a function preserving both the
ternary heap operation and multiplication. -/
@[ext]
structure TrussHom (T U : Type*) [Truss T] [Truss U] where
  /-- Underlying function of a truss homomorphism. -/
  toFun : T → U
  /-- Preservation of the ternary heap operation. -/
  map_heapOp' : ∀ x y z : T,
    toFun (AbelianHeap.heapOp x y z) = AbelianHeap.heapOp (toFun x) (toFun y) (toFun z)
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : T, toFun (x * y) = toFun x * toFun y

namespace TrussHom

variable {T U V W : Type*} [Truss T] [Truss U] [Truss V] [Truss W]

/-- `FunLike` instance for bundled truss homomorphisms. -/
instance instFunLike : FunLike (TrussHom T U) T U where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `TrussHom` is a `MulHomClass` morphism of multiplicative semigroups. -/
@[expose]
instance instMulHomClass : MulHomClass (TrussHom T U) T U where
  map_mul f := f.map_mul'

@[simp, grind =] theorem toFun_eq_coe (f : TrussHom T U) : f.toFun = f := rfl

@[simp, grind =] theorem coe_mk (f : T → U) (h₁ h₂) :
    ((⟨f, h₁, h₂⟩ : TrussHom T U) : T → U) = f := rfl

/-- Every truss homomorphism preserves the ternary heap operation. -/
@[simp, grind =]
theorem map_heapOp (f : TrussHom T U) (x y z : T) :
    f (AbelianHeap.heapOp x y z) = AbelianHeap.heapOp (f x) (f y) (f z) := f.map_heapOp' x y z

variable (T) in
/-- Identity homomorphism of a truss $T$. -/
@[expose]
def id : TrussHom T T := ⟨fun x ↦ x, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (T) in
/-- Definitional equality for `TrussHom.id`. -/
theorem id_def : TrussHom.id T = ⟨fun x ↦ x, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem id_apply (x : T) : TrussHom.id T x = x := rfl

/-- Composition of truss homomorphisms $g : U \to V$ and $f : T \to U$. -/
@[expose]
def comp (g : TrussHom U V) (f : TrussHom T U) : TrussHom T V where
  toFun x := g (f x)
  map_heapOp' x y z := by rw [map_heapOp, map_heapOp]
  map_mul' x y := by rw [map_mul, map_mul]

@[simp, grind =] theorem comp_apply (g : TrussHom U V) (f : TrussHom T U) (x : T) :
    (g.comp f) x = g (f x) := rfl

@[simp, grind =] theorem comp_id (f : TrussHom T U) : f.comp (TrussHom.id T) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : TrussHom T U) : (TrussHom.id U).comp f = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity of composition of truss homomorphisms. -/
theorem comp_assoc (h : TrussHom V W) (g : TrussHom U V) (f : TrussHom T U) :
    h.comp (g.comp f) = (h.comp g).comp f := DFunLike.ext _ _ fun _ ↦ rfl

/-- Direct image of a pointwise ternary subset product under a truss homomorphism:
$f([X, Y, Z]) = [f(X), f(Y), f(Z)]$. -/
theorem image_ternarySet (f : TrussHom T U) (X Y Z : Set T) :
    f '' Truss.ternarySet X Y Z = Truss.ternarySet (f '' X) (f '' Y) (f '' Z) := by
  ext u
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, f z, ⟨z, hz, rfl⟩, (f.map_heapOp x y z).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨AbelianHeap.heapOp x y z, ⟨x, hx, y, hy, z, hz, rfl⟩, f.map_heapOp x y z⟩

/-- Constant truss endomorphism $x \mapsto 1$ on $T(\mathbb{Z})$, witnessing that truss
homomorphisms between ring-induced trusses need not preserve $0$. -/
@[expose]
def constIntOne : TrussHom ℤ ℤ where
  toFun _ := 1
  map_heapOp' _ _ _ := by simp only [Ring.heapOp_apply, sub_self, zero_add]
  map_mul' _ _ := (mul_one 1).symm

@[simp, grind =] theorem constIntOne_apply (n : ℤ) : constIntOne n = 1 := rfl

/-- `TrussHom.constIntOne` sends $0 \in \mathbb{Z}$ to $1 \ne 0$. -/
theorem constIntOne_zero_ne_zero : constIntOne 0 ≠ 0 := one_ne_zero

end TrussHom

/-- A bundled **truss isomorphism** between trusses $T$ and $U$ is an equivalence preserving both
the ternary heap operation and multiplication. -/
structure TrussEquiv (T U : Type*) [Truss T] [Truss U] extends T ≃ U where
  /-- Preservation of the ternary heap operation. -/
  map_heapOp' : ∀ x y z : T,
    toFun (AbelianHeap.heapOp x y z) = AbelianHeap.heapOp (toFun x) (toFun y) (toFun z)
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : T, toFun (x * y) = toFun x * toFun y

/-- Reinterpret a `TrussEquiv` as an `Equiv`. -/
add_decl_doc TrussEquiv.toEquiv

namespace TrussEquiv

variable {T U V : Type*} [Truss T] [Truss U] [Truss V]

/-- `EquivLike` instance for bundled truss isomorphisms. -/
instance instEquivLike : EquivLike (TrussEquiv T U) T U where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact Equiv.ext (congr_fun h₁)

/-- Every `TrussEquiv` is a multiplicative equivalence of semigroups. -/
@[expose]
instance instMulEquivClass : MulEquivClass (TrussEquiv T U) T U where
  map_mul e := e.map_mul'

/-- Extensionality for bundled truss isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : TrussEquiv T U} (h : ∀ x : T, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toEquiv_apply (e : TrussEquiv T U) (x : T) : e.toEquiv x = e x := rfl

/-- Every truss isomorphism preserves the ternary heap operation. -/
@[simp, grind =]
theorem map_heapOp (e : TrussEquiv T U) (x y z : T) :
    e (AbelianHeap.heapOp x y z) = AbelianHeap.heapOp (e x) (e y) (e z) := e.map_heapOp' x y z

/-- Underlying `TrussHom` of a `TrussEquiv`. -/
@[expose]
def toTrussHom (e : TrussEquiv T U) : TrussHom T U := ⟨e, e.map_heapOp, map_mul e⟩

/-- Definitional equality for `TrussEquiv.toTrussHom`. -/
theorem toTrussHom_def (e : TrussEquiv T U) :
    e.toTrussHom = ⟨e, e.map_heapOp, map_mul e⟩ := rfl

@[simp, grind =] theorem coe_toTrussHom (e : TrussEquiv T U) : (e.toTrussHom : T → U) = e := rfl

@[simp, grind =] theorem toTrussHom_apply (e : TrussEquiv T U) (x : T) :
    e.toTrussHom x = e x := rfl

variable (T) in
/-- Identity truss isomorphism on $T$. -/
@[expose]
def refl : TrussEquiv T T := ⟨Equiv.refl T, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable (T) in
/-- Definitional equality for `TrussEquiv.refl`. -/
theorem refl_def : TrussEquiv.refl T = ⟨Equiv.refl T, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem refl_apply (x : T) : TrussEquiv.refl T x = x := rfl

/-- Inverse of a truss isomorphism. -/
@[expose]
def symm (e : TrussEquiv T U) : TrussEquiv U T where
  toEquiv := e.toEquiv.symm
  map_heapOp' x y z := e.toEquiv.injective (by
    change e (e.toEquiv.symm (AbelianHeap.heapOp x y z)) =
      e (AbelianHeap.heapOp (e.toEquiv.symm x) (e.toEquiv.symm y) (e.toEquiv.symm z))
    rw [e.map_heapOp]
    simp only [← toEquiv_apply, Equiv.apply_symm_apply])
  map_mul' x y := e.toEquiv.injective (by
    change e (e.toEquiv.symm (x * y)) = e (e.toEquiv.symm x * e.toEquiv.symm y)
    rw [map_mul e]
    simp only [← toEquiv_apply, Equiv.apply_symm_apply])

@[simp, grind =] theorem symm_apply_apply (e : TrussEquiv T U) (x : T) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : TrussEquiv T U) (y : U) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp, grind =] theorem symm_symm (e : TrussEquiv T U) : e.symm.symm = e := rfl

@[simp, grind =] theorem toEquiv_symm (e : TrussEquiv T U) : e.symm.toEquiv = e.toEquiv.symm := rfl

/-- Composition of truss isomorphisms $e_1 : T \simeq U$ and $e_2 : U \simeq V$. -/
@[expose]
def trans (e₁ : TrussEquiv T U) (e₂ : TrussEquiv U V) : TrussEquiv T V where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_heapOp' x y z := by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, toEquiv_apply, map_heapOp]
  map_mul' x y := by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, toEquiv_apply, map_mul]

@[simp, grind =] theorem trans_apply (e₁ : TrussEquiv T U) (e₂ : TrussEquiv U V) (x : T) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct a `TrussEquiv` from a bijective `TrussHom`. -/
@[expose]
noncomputable def ofBijective (f : TrussHom T U) (hf : Function.Bijective f) : TrussEquiv T U :=
  ⟨Equiv.ofBijective f hf, f.map_heapOp, map_mul f⟩

@[simp, grind =] theorem ofBijective_apply (f : TrussHom T U) (hf : Function.Bijective f) (x : T) :
    ofBijective f hf x = f x := rfl

/-- Direct image of a pointwise ternary subset product under a truss isomorphism:
$e([X, Y, Z]) = [e(X), e(Y), e(Z)]$. -/
theorem image_ternarySet (e : TrussEquiv T U) (X Y Z : Set T) :
    e '' Truss.ternarySet X Y Z = Truss.ternarySet (e '' X) (e '' Y) (e '' Z) :=
  e.toTrussHom.image_ternarySet X Y Z

/-- A truss isomorphism $e : T \simeq U$ transports full ternary decompositions:
$[e(X), e(Y), e(Z)] = U$ if and only if $[X, Y, Z] = T$. -/
theorem ternarySet_eq_univ_iff (e : TrussEquiv T U) (X Y Z : Set T) :
    Truss.ternarySet (e '' X) (e '' Y) (e '' Z) = Set.univ ↔
      Truss.ternarySet X Y Z = Set.univ := by
  rw [← e.image_ternarySet]
  constructor
  · intro h
    ext x
    simp only [Set.mem_univ, iff_true]
    have hx : e x ∈ e '' Truss.ternarySet X Y Z := h ▸ Set.mem_univ (e x)
    rcases hx with ⟨w, hw, hwe⟩
    rwa [← EquivLike.injective e hwe]
  · intro h
    rw [h, Set.image_univ]
    exact (EquivLike.surjective e).range_eq

end TrussEquiv

namespace RingHom

variable {R S V : Type*} [Ring R] [Ring S] [Ring V]

/-- Functorial passage from a ring homomorphism $f : R \to S$ to a truss homomorphism
$T(R) \to T(S)$. -/
@[expose]
def toTrussHom (f : R →+* S) : TrussHom R S where
  toFun := f
  map_heapOp' _ _ _ := by simp only [Ring.heapOp_apply, map_add, map_sub]
  map_mul' := map_mul f

@[simp, grind =] theorem coe_toTrussHom (f : R →+* S) : (toTrussHom f : R → S) = f := rfl

@[simp, grind =] theorem toTrussHom_apply (f : R →+* S) (x : R) : toTrussHom f x = f x := rfl

@[simp, grind =] theorem toTrussHom_id : toTrussHom (_root_.RingHom.id R) = TrussHom.id R := rfl

@[simp, grind =] theorem toTrussHom_comp (g : S →+* V) (f : R →+* S) :
    toTrussHom (g.comp f) = (toTrussHom g).comp (toTrussHom f) := rfl

end RingHom

namespace RingEquiv

variable {R S V : Type*} [Ring R] [Ring S] [Ring V]

/-- Functorial passage from a ring isomorphism $e : R \simeq+* S$ to a truss isomorphism
$T(R) \simeq T(S)$. -/
@[expose]
def toTrussEquiv (e : R ≃+* S) : TrussEquiv R S where
  toEquiv := e.toEquiv
  map_heapOp' x y z := by
    change e (AbelianHeap.heapOp x y z) = AbelianHeap.heapOp (e x) (e y) (e z)
    simp only [Ring.heapOp_apply, map_add, map_sub]
  map_mul' := map_mul e

@[simp, grind =] theorem coe_toTrussEquiv (e : R ≃+* S) : (toTrussEquiv e : R → S) = e := rfl

@[simp, grind =] theorem toTrussEquiv_apply (e : R ≃+* S) (x : R) : toTrussEquiv e x = e x := rfl

@[simp, grind =] theorem toTrussEquiv_symm (e : R ≃+* S) :
    toTrussEquiv e.symm = (toTrussEquiv e).symm := rfl

@[simp, grind =] theorem toTrussEquiv_symm_apply (e : R ≃+* S) (y : S) :
    (toTrussEquiv e).symm y = e.symm y := rfl

@[simp, grind =] theorem toTrussEquiv_refl :
    toTrussEquiv (_root_.RingEquiv.refl R) = TrussEquiv.refl R := rfl

@[simp, grind =] theorem toTrussEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* V) :
    toTrussEquiv (e₁.trans e₂) = (toTrussEquiv e₁).trans (toTrussEquiv e₂) := rfl

end RingEquiv

end TrussesAndMorphisms

section SubtrussesAndBraceability

/-- A bundled **subtruss** of a truss $T$ is a (possibly empty) subset closed under the ternary heap
operation and binary multiplication. -/
structure Subtruss (T : Type*) [Truss T] where
  /-- Underlying carrier subset of $T$. -/
  carrier : Set T
  /-- Closure under the ternary heap operation $[-, -, -]$. -/
  heapOp_mem' : ∀ {x y z : T},
    x ∈ carrier → y ∈ carrier → z ∈ carrier → AbelianHeap.heapOp x y z ∈ carrier
  /-- Closure under multiplication. -/
  mul_mem' : ∀ {x y : T}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier

namespace Subtruss

variable {T U V : Type*} [Truss T] [Truss U] [Truss V]

/-- `SetLike` instance for bundled subtrusses. -/
instance instSetLike : SetLike (Subtruss T) T where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- Inclusion partial order on `Subtruss` $T$. -/
instance instPartialOrder : PartialOrder (Subtruss T) := PartialOrder.ofSetLike (Subtruss T)

/-- Extensionality for subtrusses. -/
@[ext] theorem ext {S₁ S₂ : Subtruss T} (h : ∀ x : T, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

@[simp, grind =] theorem mem_carrier {S : Subtruss T} {x : T} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

@[simp, grind =] theorem mem_mk {s : Set T} {h₁ h₂} {x : T} :
    x ∈ (⟨s, h₁, h₂⟩ : Subtruss T) ↔ x ∈ s := Iff.rfl

/-- Closure of a subtruss under `AbelianHeap.heapOp`. -/
theorem heapOp_mem (S : Subtruss T) {x y z : T} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    AbelianHeap.heapOp x y z ∈ S := S.heapOp_mem' hx hy hz

/-- Closure of a subtruss under multiplication. -/
theorem mul_mem (S : Subtruss T) {x y : T} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
  S.mul_mem' hx hy

/-- Arbitrary infimum of subtrusses given by set-theoretic intersection. -/
instance instInfSet : InfSet (Subtruss T) :=
  ⟨fun s ↦
    { carrier := ⋂ S ∈ s, (S : Set T)
      heapOp_mem' := fun hx hy hz ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.heapOp_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
          (Set.mem_iInter₂.mp hz S hS)
      mul_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.mul_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS) }⟩

@[simp, grind =] theorem mem_sInf {s : Set (Subtruss T)} {x : T} :
    x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S := Set.mem_iInter₂

@[simp, norm_cast] theorem coe_sInf (s : Set (Subtruss T)) :
    ((sInf s : Subtruss T) : Set T) = ⋂ S ∈ s, (S : Set T) := rfl

/-- Arbitrary supremum of subtrusses as the intersection of all upper bounds. -/
instance instSupSet : SupSet (Subtruss T) := ⟨fun s ↦ sInf {W | ∀ S ∈ s, S ≤ W}⟩

/-- Complete lattice structure on `Subtruss` $T$ ordered by inclusion, with $\bot = \emptyset$ and
$\top = T$. -/
instance instCompleteLattice : CompleteLattice (Subtruss T) where
  sup S₁ S₂ := sInf {W | S₁ ≤ W ∧ S₂ ≤ W}
  inf S₁ S₂ :=
    { carrier := (S₁ : Set T) ∩ (S₂ : Set T)
      heapOp_mem' := fun hx hy hz ↦
        ⟨S₁.heapOp_mem hx.1 hy.1 hz.1, S₂.heapOp_mem hx.2 hy.2 hz.2⟩
      mul_mem' := fun hx hy ↦ ⟨S₁.mul_mem hx.1 hy.1, S₂.mul_mem hx.2 hy.2⟩ }
  sSup := sSup
  sInf := sInf
  top := ⟨Set.univ, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  bot := ⟨∅, fun hx _ _ ↦ hx.elim, fun hx _ ↦ hx.elim⟩
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hW ↦ hW.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hW ↦ hW.2 hx
  sup_le _ _ W h₁ h₂ _ hx := mem_sInf.mp hx W ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := trivial
  bot_le _ _ hx := hx.elim
  isLUB_sSup _ := ⟨fun S hS _ hx ↦ mem_sInf.mpr fun _ hW ↦ hW S hS hx,
    fun W hW _ hx ↦ mem_sInf.mp hx W hW⟩
  isGLB_sInf _ := ⟨fun S hS _ hx ↦ mem_sInf.mp hx S hS,
    fun _ hW _ hx ↦ mem_sInf.mpr fun _ hS ↦ hW hS hx⟩

/-- Inhabited instance on `Subtruss` $T$ given by $\bot = \emptyset$. -/
instance instInhabited : Inhabited (Subtruss T) := ⟨⊥⟩

@[simp] theorem mem_top (x : T) : x ∈ (⊤ : Subtruss T) := trivial

@[simp, norm_cast] theorem coe_top : ((⊤ : Subtruss T) : Set T) = Set.univ := rfl

@[simp] theorem notMem_bot (x : T) : x ∉ (⊥ : Subtruss T) := id

@[simp, norm_cast] theorem coe_bot : ((⊥ : Subtruss T) : Set T) = ∅ := rfl

@[simp, grind =] theorem mem_inf {S₁ S₂ : Subtruss T} {x : T} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

@[simp, norm_cast] theorem coe_inf (S₁ S₂ : Subtruss T) :
    ((S₁ ⊓ S₂ : Subtruss T) : Set T) = (S₁ : Set T) ∩ (S₂ : Set T) := rfl

@[simp, grind =] theorem mem_iInf {ι : Sort*} {f : ι → Subtruss T} {x : T} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by
  simp only [iInf, mem_sInf, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

@[simp, norm_cast] theorem coe_iInf {ι : Sort*} (f : ι → Subtruss T) :
    ((⨅ i, f i : Subtruss T) : Set T) = ⋂ i, (f i : Set T) := by
  ext x; simp only [SetLike.mem_coe, mem_iInf, Set.mem_iInter]

/-- The smallest subtruss of $T$ containing a subset $s \subseteq T$. -/
@[expose]
def closure (s : Set T) : Subtruss T := sInf {S : Subtruss T | s ⊆ S}

/-- Definitional equality for `Subtruss.closure`. -/
theorem closure_def (s : Set T) : closure s = sInf {S : Subtruss T | s ⊆ S} := rfl

@[grind =] theorem mem_closure_iff {s : Set T} {x : T} :
    x ∈ closure s ↔ ∀ S : Subtruss T, s ⊆ S → x ∈ S := mem_sInf

/-- Subset inclusion into `Subtruss.closure`. -/
theorem subset_closure (s : Set T) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure_iff.mpr fun _ hS ↦ hS hx

@[simp, grind =] theorem closure_le {s : Set T} {S : Subtruss T} : closure s ≤ S ↔ s ⊆ S :=
  ⟨fun h _ hx ↦ h (subset_closure s hx), fun h _ hx ↦ mem_closure_iff.mp hx S h⟩

/-- Galois insertion between `Subtruss.closure` and coercion to `Set` $T$. -/
@[expose]
def gi : GaloisInsertion (closure : Set T → Subtruss T) SetLike.coe :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h)
    (fun _ _ h ↦ closure_le.mpr (h.trans (subset_closure _))) subset_closure
    fun S ↦ le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (S : Set T))

/-- Induced truss structure on a bundled subtruss $S \subseteq T$. -/
instance instTruss (S : Subtruss T) : Truss S where
  heapOp x y z :=
    ⟨AbelianHeap.heapOp x.val y.val z.val, S.heapOp_mem x.property y.property z.property⟩
  mul x y := ⟨x.val * y.val, S.mul_mem x.property y.property⟩
  heapOp_assoc x y z u v := Subtype.ext (AbelianHeap.heapOp_assoc x.val y.val z.val u.val v.val)
  heapOp_self_left x y := Subtype.ext (AbelianHeap.heapOp_self_left x.val y.val)
  heapOp_self_right x y := Subtype.ext (AbelianHeap.heapOp_self_right x.val y.val)
  heapOp_comm x y z := Subtype.ext (AbelianHeap.heapOp_comm x.val y.val z.val)
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  mul_heapOp a x y z := Subtype.ext (Truss.mul_heapOp a.val x.val y.val z.val)
  heapOp_mul x y z a := Subtype.ext (Truss.heapOp_mul x.val y.val z.val a.val)

@[simp, norm_cast, grind =] theorem coe_heapOp (S : Subtruss T) (x y z : S) :
    ((AbelianHeap.heapOp x y z : S) : T) = AbelianHeap.heapOp (x : T) (y : T) (z : T) := rfl

@[simp, norm_cast, grind =] theorem coe_mul (S : Subtruss T) (x y : S) :
    ((x * y : S) : T) = (x : T) * (y : T) := rfl

/-- Canonical inclusion truss homomorphism $S \hookrightarrow T$ of a subtruss $S$. -/
@[expose]
def subtype (S : Subtruss T) : TrussHom S T := ⟨Subtype.val, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Definitional equality for `Subtruss.subtype`. -/
theorem subtype_def (S : Subtruss T) :
    S.subtype = ⟨Subtype.val, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem subtype_apply (S : Subtruss T) (x : S) : S.subtype x = (x : T) := rfl

/-- Preimage of a subtruss $S \subseteq U$ along a truss homomorphism $f : T \to U$. -/
@[expose]
def comap (f : TrussHom T U) (S : Subtruss U) : Subtruss T where
  carrier := f ⁻¹' S
  heapOp_mem' hx hy hz := by
    change f (AbelianHeap.heapOp _ _ _) ∈ S; rw [f.map_heapOp]; exact S.heapOp_mem hx hy hz
  mul_mem' hx hy := by change f (_ * _) ∈ S; rw [map_mul]; exact S.mul_mem hx hy

@[simp, grind =] theorem mem_comap {f : TrussHom T U} {S : Subtruss U} {x : T} :
    x ∈ S.comap f ↔ f x ∈ S := Iff.rfl

@[simp, norm_cast] theorem coe_comap (f : TrussHom T U) (S : Subtruss U) :
    ((S.comap f : Subtruss T) : Set T) = f ⁻¹' S := rfl

@[simp, grind =] theorem comap_id (S : Subtruss T) : S.comap (TrussHom.id T) = S := rfl

/-- Contravariant functoriality of `Subtruss.comap`. -/
theorem comap_comp (g : TrussHom U V) (f : TrussHom T U) (S : Subtruss V) :
    S.comap (g.comp f) = (S.comap g).comap f := rfl

/-- Direct image of a subtruss $S \subseteq T$ along a truss homomorphism $f : T \to U$. -/
@[expose]
def map (f : TrussHom T U) (S : Subtruss T) : Subtruss U where
  carrier := f '' S
  heapOp_mem' := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨AbelianHeap.heapOp x y z, S.heapOp_mem hx hy hz, f.map_heapOp x y z⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, S.mul_mem hx hy, map_mul f x y⟩

@[simp, grind =] theorem mem_map {f : TrussHom T U} {S : Subtruss T} {y : U} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

@[simp, norm_cast] theorem coe_map (f : TrussHom T U) (S : Subtruss T) :
    ((S.map f : Subtruss U) : Set U) = f '' S := rfl

@[simp, grind =] theorem map_id (S : Subtruss T) : S.map (TrussHom.id T) = S := by
  ext x; simp only [mem_map, TrussHom.id_apply, exists_eq_right]

/-- Covariant functoriality of `Subtruss.map`. -/
theorem map_comp (g : TrussHom U V) (f : TrussHom T U) (S : Subtruss T) :
    S.map (g.comp f) = (S.map f).map g := by
  ext z; simp only [mem_map, TrussHom.comp_apply]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩

/-- Galois connection between `Subtruss.map` and `Subtruss.comap`. -/
theorem gc_map_comap (f : TrussHom T U) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Restricting a truss isomorphism $e : T \simeq U$ to a subtruss $S \subseteq T$ induces a truss
isomorphism $S \simeq e(S)$. -/
@[expose]
def equivMap (e : TrussEquiv T U) (S : Subtruss T) : TrussEquiv S (S.map e.toTrussHom) where
  toFun x := ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨e.symm y.val, by
    rcases y.property with ⟨x, hx, hxe⟩
    rw [← hxe, TrussEquiv.toTrussHom_apply, e.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_heapOp' x y z := Subtype.ext (e.map_heapOp x.val y.val z.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)

@[simp, grind =] theorem coe_equivMap_apply (e : TrussEquiv T U) (S : Subtruss T) (x : S) :
    ((S.equivMap e x : S.map e.toTrussHom) : U) = e x := rfl

@[simp, grind =] theorem coe_equivMap_symm_apply (e : TrussEquiv T U) (S : Subtruss T)
    (y : S.map e.toTrussHom) :
    (((S.equivMap e).symm y : S) : T) = e.symm y := rfl

end Subtruss

namespace Truss

variable (T : Type*) [Truss T] in
/-- A truss $T$ is **braceable** (`Truss.IsBraceable T`) if its multiplicative semigroup admits a
two-sided neutral element and two-sided inverses, i.e., forms a group. -/
@[expose]
def IsBraceable : Prop :=
  ∃ e : T, (∀ x : T, e * x = x ∧ x * e = x) ∧ ∀ x : T, ∃ y : T, x * y = e ∧ y * x = e

variable (T : Type*) [Truss T] in
/-- Definitional equality for `Truss.IsBraceable`. -/
theorem isBraceable_def :
    IsBraceable T =
      (∃ e : T, (∀ x : T, e * x = x ∧ x * e = x) ∧
        ∀ x : T, ∃ y : T, x * y = e ∧ y * x = e) := rfl

@[grind =]
theorem isBraceable_iff {T : Type*} [Truss T] :
    IsBraceable T ↔
      ∃ e : T, (∀ x : T, e * x = x ∧ x * e = x) ∧
        ∀ x : T, ∃ y : T, x * y = e ∧ y * x = e := Iff.rfl

private lemma exists_unit_inv_of_group {T : Type*} (G : Group T) :
    ∃ e : T,
      (∀ x : T, @HMul.hMul T T T (@instHMul T G.toSemigroup.toMul) e x = x ∧
        @HMul.hMul T T T (@instHMul T G.toSemigroup.toMul) x e = x) ∧
      ∀ x : T, ∃ y : T,
        @HMul.hMul T T T (@instHMul T G.toSemigroup.toMul) x y = e ∧
          @HMul.hMul T T T (@instHMul T G.toSemigroup.toMul) y x = e := by
  let _ : Group T := G
  exact ⟨1, fun x ↦ ⟨one_mul x, mul_one x⟩, fun x ↦ ⟨x⁻¹, mul_inv_cancel x, inv_mul_cancel x⟩⟩

/-- A truss $T$ is braceable if and only if there exists a `Group` structure on $T$ extending its
multiplicative `Semigroup` structure. -/
theorem isBraceable_iff_exists_group {T : Type*} [Truss T] :
    IsBraceable T ↔ ∃ inst : Group T, inst.toSemigroup = Truss.toSemigroup := by
  constructor
  · rintro ⟨e, he, hinv⟩
    classical
    exact ⟨{ toSemigroup := Truss.toSemigroup
             one := e
             inv := fun x ↦ Classical.choose (hinv x)
             one_mul := fun x ↦ (he x).1
             mul_one := fun x ↦ (he x).2
             inv_mul_cancel := fun x ↦ (Classical.choose_spec (hinv x)).2 }, rfl⟩
  · rintro ⟨inst, hsemi⟩
    have h := exists_unit_inv_of_group inst
    rwa [hsemi] at h

/-- Every braceable truss is nonempty. -/
theorem IsBraceable.nonempty {T : Type*} [Truss T] (h : IsBraceable T) : Nonempty T := by
  rcases h with ⟨e, _, _⟩; exact ⟨e⟩

end Truss

namespace TrussEquiv

private lemma isBraceable_of_trussEquiv {T U : Type*} [Truss T] [Truss U] (f : TrussEquiv T U)
    (h : Truss.IsBraceable T) : Truss.IsBraceable U := by
  rcases h with ⟨e, he, hinv⟩
  refine ⟨f e, fun u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨hL, hR⟩ := he (f.symm u)
    exact ⟨by rw [← f.apply_symm_apply u, ← map_mul, hL],
      by rw [← f.apply_symm_apply u, ← map_mul, hR]⟩
  · obtain ⟨y, hyR, hyL⟩ := hinv (f.symm u)
    refine ⟨f y, ?_, ?_⟩
    · calc
        u * f y = f (f.symm u) * f y := by rw [f.apply_symm_apply]
        _ = f (f.symm u * y) := (map_mul f _ _).symm
        _ = f e := by rw [hyR]
    · calc
        f y * u = f y * f (f.symm u) := by rw [f.apply_symm_apply]
        _ = f (y * f.symm u) := (map_mul f _ _).symm
        _ = f e := by rw [hyL]

/-- Truss isomorphisms preserve braceability. -/
theorem isBraceable_iff {T U : Type*} [Truss T] [Truss U] (f : TrussEquiv T U) :
    Truss.IsBraceable T ↔ Truss.IsBraceable U :=
  ⟨isBraceable_of_trussEquiv f, isBraceable_of_trussEquiv f.symm⟩

end TrussEquiv

namespace Subtruss

variable {T U : Type*} [Truss T] [Truss U]

/-- A subtruss $S \subseteq T$ is **braceable** (`Subtruss.IsBraceable S`) if the induced truss on
$S$ is braceable. -/
@[expose]
def IsBraceable (S : Subtruss T) : Prop := Truss.IsBraceable S

/-- Definitional equality for `Subtruss.IsBraceable`. -/
theorem isBraceable_def (S : Subtruss T) : S.IsBraceable = Truss.IsBraceable S := rfl

/-- Elementwise characterization of braceable subtrusses inside the ambient truss $T$. -/
@[grind =]
theorem isBraceable_iff {S : Subtruss T} :
    S.IsBraceable ↔
      ∃ e ∈ S, (∀ x ∈ S, e * x = x ∧ x * e = x) ∧
        ∀ x ∈ S, ∃ y ∈ S, x * y = e ∧ y * x = e := by
  rw [isBraceable_def, Truss.isBraceable_iff]
  constructor
  · rintro ⟨⟨e, heS⟩, he, hinv⟩
    refine ⟨e, heS, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hL, hR⟩ := he ⟨x, hx⟩
      exact ⟨congrArg Subtype.val hL, congrArg Subtype.val hR⟩
    · obtain ⟨⟨y, hyS⟩, hyR, hyL⟩ := hinv ⟨x, hx⟩
      exact ⟨y, hyS, congrArg Subtype.val hyR, congrArg Subtype.val hyL⟩
  · rintro ⟨e, heS, he, hinv⟩
    refine ⟨⟨e, heS⟩, fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨hL, hR⟩ := he x hx
      exact ⟨Subtype.ext hL, Subtype.ext hR⟩
    · obtain ⟨y, hyS, hyR, hyL⟩ := hinv x hx
      exact ⟨⟨y, hyS⟩, Subtype.ext hyR, Subtype.ext hyL⟩

/-- Every braceable subtruss has a nonempty underlying subset. -/
theorem IsBraceable.nonempty {S : Subtruss T} (h : S.IsBraceable) : (S : Set T).Nonempty := by
  rcases isBraceable_iff.mp h with ⟨e, heS, _, _⟩; exact ⟨e, heS⟩

/-- Braceability of subtrusses is invariant under truss isomorphisms:
$f(S)$ is braceable if and only if $S$ is braceable. -/
theorem isBraceable_map_equiv_iff (f : TrussEquiv T U) (S : Subtruss T) :
    (S.map f.toTrussHom).IsBraceable ↔ S.IsBraceable :=
  (S.equivMap f).isBraceable_iff.symm

end Subtruss

/-- A **braceable truss** (`BraceableTruss T`) is a truss $T$ equipped with a multiplicative group
structure sharing its underlying semigroup multiplication. -/
class BraceableTruss (T : Type*) extends Truss T, Group T

namespace Truss

/-- Equip a truss satisfying `Truss.IsBraceable` with a multiplicative `Group` structure. -/
@[expose, instance_reducible]
noncomputable def IsBraceable.toGroup {T : Type*} [Truss T] (h : Truss.IsBraceable T) : Group T :=
  Classical.choose (Truss.isBraceable_iff_exists_group.mp h)

/-- Equip a truss satisfying `Truss.IsBraceable` with a `BraceableTruss` structure. -/
@[expose, instance_reducible]
noncomputable def IsBraceable.toBraceableTruss {T : Type*} [Truss T] (h : Truss.IsBraceable T) :
    BraceableTruss T := by
  classical
  exact
    { toTruss := inferInstance
      one := Classical.choose h
      inv := fun x ↦ Classical.choose ((Classical.choose_spec h).2 x)
      one_mul := fun x ↦ ((Classical.choose_spec h).1 x).1
      mul_one := fun x ↦ ((Classical.choose_spec h).1 x).2
      inv_mul_cancel := fun x ↦ (Classical.choose_spec ((Classical.choose_spec h).2 x)).2 }

/-- Every `BraceableTruss` satisfies `Truss.IsBraceable`. -/
theorem isBraceable_of_braceableTruss (T : Type*) [BraceableTruss T] : Truss.IsBraceable T :=
  isBraceable_iff_exists_group.mpr ⟨inferInstance, rfl⟩

end Truss

namespace AbelianHeap.Retract

/-- Multiplicative group structure on `AbelianHeap.Retract` $e$ inherited from a group $T$. -/
instance instGroup {T : Type*} [Group T] (e : T) : Group (AbelianHeap.Retract e) where
  one := toRetract e 1
  mul x y := toRetract e (ofRetract e x * ofRetract e y)
  inv x := toRetract e (ofRetract e x)⁻¹
  div x y := toRetract e (ofRetract e x / ofRetract e y)
  mul_assoc x y z := Retract.ext (mul_assoc (ofRetract e x) (ofRetract e y) (ofRetract e z))
  one_mul x := Retract.ext (one_mul (ofRetract e x))
  mul_one x := Retract.ext (mul_one (ofRetract e x))
  inv_mul_cancel x := Retract.ext (inv_mul_cancel (ofRetract e x))
  div_eq_mul_inv x y := Retract.ext (div_eq_mul_inv (ofRetract e x) (ofRetract e y))

@[grind =] theorem ofRetract_one {T : Type*} [Group T] (e : T) : ofRetract e 1 = 1 := rfl

@[grind =] theorem toRetract_one {T : Type*} [Group T] (e : T) : toRetract e 1 = 1 := rfl

@[simp, grind =] theorem ofRetract_mul {T : Type*} [Group T] (e : T)
    (x y : AbelianHeap.Retract e) : ofRetract e (x * y) = ofRetract e x * ofRetract e y := rfl

@[simp, grind =] theorem toRetract_mul {T : Type*} [Group T] (e x y : T) :
    toRetract e (x * y) = toRetract e x * toRetract e y := rfl

@[simp, grind =] theorem ofRetract_inv {T : Type*} [Group T] (e : T) (x : AbelianHeap.Retract e) :
    ofRetract e x⁻¹ = (ofRetract e x)⁻¹ := rfl

@[simp, grind =] theorem toRetract_inv {T : Type*} [Group T] (e x : T) :
    toRetract e x⁻¹ = (toRetract e x)⁻¹ := rfl

@[simp, grind =] theorem ofRetract_div {T : Type*} [Group T] (e : T)
    (x y : AbelianHeap.Retract e) : ofRetract e (x / y) = ofRetract e x / ofRetract e y := rfl

end AbelianHeap.Retract

/-- A left brace $A$ is a **two-sided brace** (`LeftBrace.IsTwoSided A`) if multiplication also
satisfies the right brace compatibility identity $(a + b) \cdot c + c = a \cdot c + b \cdot c$ for
all $a, b, c \in A$. -/
class LeftBrace.IsTwoSided (A : Type*) [_root_.LeftBrace A] : Prop where
  /-- Right brace compatibility law $(a + b) \cdot c + c = a \cdot c + b \cdot c$. -/
  add_mul_add_self : ∀ a b c : A, (a + b) * c + c = a * c + b * c

namespace BraceableTruss

open AbelianHeap

/-- Brzeziński's braceability theorem (left brace half): for any braceable truss $T$, the
$1$-retract `AbelianHeap.Retract (1 : T)` with $x +_1 y = [x, 1, y]$ and the multiplication of $T$
is a `LeftBrace`. -/
instance instLeftBraceRetractOne {T : Type*} [BraceableTruss T] :
    _root_.LeftBrace (Retract (1 : T)) where
  mul_add_add_self a b c := by
    have h : a * (b + c) = a * b - a + a * c := by
      apply Retract.ext
      rw [Retract.ofRetract_mul, ofRetract_add, Truss.mul_heapOp, mul_one,
        ofRetract_sub_add, Retract.ofRetract_mul, Retract.ofRetract_mul]
    rw [h]; abel

/-- Right brace compatibility on the $1$-retract of a braceable truss:
$(a + b) \cdot c + c = a \cdot c + b \cdot c$. -/
theorem retractOne_add_mul_add_self {T : Type*} [BraceableTruss T]
    (a b c : Retract (1 : T)) : (a + b) * c + c = a * c + b * c := by
  have h : (a + b) * c = a * c - c + b * c := by
    apply Retract.ext
    rw [Retract.ofRetract_mul, ofRetract_add, Truss.heapOp_mul, one_mul,
      ofRetract_sub_add, Retract.ofRetract_mul, Retract.ofRetract_mul]
  rw [h]; abel

/-- Brzeziński's braceability theorem (two-sided brace half): for any braceable truss $T$, the
$1$-retract `AbelianHeap.Retract (1 : T)` satisfies `LeftBrace.IsTwoSided`. -/
@[expose]
instance instIsTwoSidedRetractOne {T : Type*} [BraceableTruss T] :
    LeftBrace.IsTwoSided (Retract (1 : T)) where
  add_mul_add_self := retractOne_add_mul_add_self

end BraceableTruss

namespace LeftBrace

/-- In any left brace $A$, left multiplication distributes over the ternary alternating sum:
$a \cdot (x - y + z) = a \cdot x - a \cdot y + a \cdot z$. -/
theorem mul_sub_add {A : Type*} [_root_.LeftBrace A] (a x y z : A) :
    a * (x - y + z) = a * x - a * y + a * z := by
  have hneg : a * y + a * (-y) - a = a := by
    have h0 := _root_.LeftBrace.mul_add a y (-y)
    rwa [add_neg_cancel, _root_.LeftBrace.mul_zero, eq_comm] at h0
  rw [sub_eq_add_neg x y, _root_.LeftBrace.mul_add a (x + -y) z, _root_.LeftBrace.mul_add a x (-y)]
  calc
    a * x + a * (-y) - a + a * z - a
      = a * x + (a * y + a * (-y) - a) - a * y + a * z - a := by abel
    _ = a * x + a - a * y + a * z - a := by rw [hneg]
    _ = a * x - a * y + a * z := by abel

/-- In any two-sided brace $A$, $(a + b) \cdot c = a \cdot c + b \cdot c - c$. -/
theorem add_mul {A : Type*} [_root_.LeftBrace A] [IsTwoSided A] (a b c : A) :
    (a + b) * c = a * c + b * c - c :=
  eq_sub_of_add_eq (IsTwoSided.add_mul_add_self a b c)

/-- In any two-sided brace $A$, right multiplication distributes over the ternary alternating sum:
$(x - y + z) \cdot a = x \cdot a - y \cdot a + z \cdot a$. -/
theorem sub_add_mul {A : Type*} [_root_.LeftBrace A] [IsTwoSided A] (x y z a : A) :
    (x - y + z) * a = x * a - y * a + z * a := by
  have hneg : y * a + (-y) * a - a = a := by
    have h0 := LeftBrace.add_mul y (-y) a
    rwa [add_neg_cancel, _root_.LeftBrace.zero_mul, eq_comm] at h0
  rw [sub_eq_add_neg x y, LeftBrace.add_mul (x + -y) z a, LeftBrace.add_mul x (-y) a]
  calc
    x * a + (-y) * a - a + z * a - a
      = x * a + (y * a + (-y) * a - a) - y * a + z * a - a := by abel
    _ = x * a + a - y * a + z * a - a := by rw [hneg]
    _ = x * a - y * a + z * a := by abel

/-- Converse of Brzeziński's braceability theorem: every two-sided brace $A$ forms a
`BraceableTruss` under $[x, y, z] = x - y + z$ and its multiplicative group law. -/
@[expose, instance_reducible]
def toBraceableTruss (A : Type*) [_root_.LeftBrace A] [IsTwoSided A] : BraceableTruss A where
  heapOp x y z := x - y + z
  heapOp_assoc _ _ _ _ _ := by abel
  heapOp_self_left _ _ := by abel
  heapOp_self_right _ _ := by abel
  heapOp_comm _ _ _ := by abel
  mul_heapOp := mul_sub_add
  heapOp_mul := sub_add_mul

/-- Evaluation of `AbelianHeap.heapOp` on `LeftBrace.toBraceableTruss`. -/
theorem toBraceableTruss_heapOp {A : Type*} [_root_.LeftBrace A] [IsTwoSided A] (x y z : A) :
    @AbelianHeap.heapOp A (toBraceableTruss A).toAbelianHeap x y z = x - y + z := rfl

/-- Retracting the braceable truss of a two-sided brace $A$ at $1 \in A$ recovers its original
addition $x + y$. -/
theorem retractOne_add_eq_add {A : Type*} [_root_.LeftBrace A] [IsTwoSided A] (x y : A) :
    @AbelianHeap.heapOp A (toBraceableTruss A).toAbelianHeap x 1 y = x + y := by
  rw [toBraceableTruss_heapOp, _root_.LeftBrace.one_eq_zero, sub_zero]

end LeftBrace

end SubtrussesAndBraceability

section UnipotentCosetsAndWitnesses

namespace NonUnitalSubring

variable {R : Type*} [Ring R]

/-- The **unipotent affine coset subtruss** $1 + S = \{1 + s \mid s \in S\} \subseteq R$ attached
to a non-unital subring $S$ of a unital associative ring $R$. -/
@[expose]
def oneAddSubtruss (S : _root_.NonUnitalSubring R) : Subtruss R where
  carrier := {x : R | ∃ s ∈ S, 1 + s = x}
  heapOp_mem' := by
    rintro _ _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ ⟨s₃, hs₃, rfl⟩
    refine ⟨s₁ - s₂ + s₃, S.add_mem (S.sub_mem hs₁ hs₂) hs₃, ?_⟩
    rw [Ring.heapOp_apply]; abel
  mul_mem' := by
    rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
    refine ⟨s₁ + (s₂ + s₁ * s₂), S.add_mem hs₁ (S.add_mem hs₂ (S.mul_mem hs₁ hs₂)), ?_⟩
    simp only [mul_add, add_mul, mul_one, one_mul]; abel

@[grind =] theorem mem_oneAddSubtruss_iff {S : _root_.NonUnitalSubring R} {x : R} :
    x ∈ oneAddSubtruss S ↔ ∃ s ∈ S, 1 + s = x := Iff.rfl

/-- For every non-unital subring $S \subseteq R$, $1 \in 1 + S$. -/
theorem one_mem_oneAddSubtruss (S : _root_.NonUnitalSubring R) : (1 : R) ∈ oneAddSubtruss S :=
  ⟨0, S.zero_mem, add_zero 1⟩

/-- If $s \in S$, then $1 + s \in 1 + S$. -/
theorem one_add_mem_oneAddSubtruss {S : _root_.NonUnitalSubring R} {s : R} (hs : s ∈ S) :
    1 + s ∈ oneAddSubtruss S := ⟨s, hs, rfl⟩

/-- Characterization of when $0 \in 1 + S$: $0 \in 1 + S$ if and only if $-1 \in S$. -/
@[grind =]
theorem zero_mem_oneAddSubtruss_iff {S : _root_.NonUnitalSubring R} :
    (0 : R) ∈ oneAddSubtruss S ↔ (-1 : R) ∈ S := by
  rw [mem_oneAddSubtruss_iff]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ⟨-1, h, add_neg_cancel 1⟩⟩
  have hs_eq : s = -1 := eq_neg_of_add_eq_zero_right h
  rwa [← hs_eq]

private lemma pow_succ_mem {S : _root_.NonUnitalSubring R} {u : R} (hu : u ∈ S) :
    ∀ k : ℕ, u ^ (k + 1) ∈ S
  | 0 => by simpa only [zero_add, pow_one] using hu
  | k + 1 => by rw [pow_succ]; exact S.mul_mem (pow_succ_mem hu k) hu

private lemma one_sub_mul_geom_sum (u : R) :
    ∀ m : ℕ, (1 - u) * (∑ k ∈ Finset.range (m + 1), u ^ k) = 1 - u ^ (m + 1)
  | 0 => by simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum u m, sub_mul, one_mul, ← pow_succ']
      abel

private lemma geom_sum_mul_one_sub (u : R) :
    ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), u ^ k) * (1 - u) = 1 - u ^ (m + 1)
  | 0 => by simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
  | m + 1 => by
      rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub u m, mul_sub, mul_one, ← pow_succ]
      abel

/-- For any nil non-unital subring $S \subseteq R$ (every $s \in S$ nilpotent), the unipotent
affine coset $1 + S$ is a braceable subtruss of $T(R)$. -/
theorem isBraceable_oneAddSubtruss_of_isNilpotent {S : _root_.NonUnitalSubring R}
    (hnil : ∀ s ∈ S, IsNilpotent s) : (oneAddSubtruss S).IsBraceable := by
  rw [Subtruss.isBraceable_iff]
  refine ⟨1, one_mem_oneAddSubtruss S, fun x _ ↦ ⟨one_mul x, mul_one x⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hu_mem : -s ∈ S := S.neg_mem hs
  rcases hnil (-s) hu_mem with ⟨n, hn⟩
  have hu_pow : (-s) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  let t : R := ∑ k ∈ Finset.range n, (-s) ^ (k + 1)
  have ht : t ∈ S := S.sum_mem fun k _ ↦ pow_succ_mem hu_mem k
  have hgeom : 1 + t = ∑ k ∈ Finset.range (n + 1), (-s) ^ k := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  have h1s : 1 + s = 1 - (-s) := by rw [sub_neg_eq_add]
  refine ⟨1 + t, ⟨t, ht, rfl⟩, ?_, ?_⟩
  · rw [h1s, hgeom, one_sub_mul_geom_sum (-s) n, hu_pow, sub_zero]
  · rw [h1s, hgeom, geom_sum_mul_one_sub (-s) n, hu_pow, sub_zero]

/-- If every element of $R$ decomposes as $s_1 + s_2 + s_3$ with $s_i \in S_i$ for non-unital
subrings $S_1, S_2, S_3 \subseteq R$, then $R = [1 + S_1, 1 + S_2, 1 + S_3]$. -/
theorem ternarySet_oneAddSubtruss_eq_univ {S₁ S₂ S₃ : _root_.NonUnitalSubring R}
    (hR : ∀ r : R, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, r = s₁ + s₂ + s₃) :
    Truss.ternarySet (oneAddSubtruss S₁ : Set R) (oneAddSubtruss S₂ : Set R)
      (oneAddSubtruss S₃ : Set R) = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true, Truss.mem_ternarySet_iff, SetLike.mem_coe,
    mem_oneAddSubtruss_iff]
  rcases hR (w - 1) with ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, hw⟩
  refine ⟨1 + s₁, ⟨s₁, hs₁, rfl⟩, 1 + (-s₂), ⟨-s₂, S₂.neg_mem hs₂, rfl⟩, 1 + s₃, ⟨s₃, hs₃, rfl⟩, ?_⟩
  rw [Ring.heapOp_apply]
  calc
    1 + s₁ - (1 + -s₂) + (1 + s₃) = 1 + (s₁ + s₂ + s₃) := by abel
    _ = 1 + (w - 1) := by rw [← hw]
    _ = w := by abel

/-- Equivalence between three-term additive decomposition $R = S_1 + S_2 + S_3$ and pointwise
ternary affine coset decomposition $R = [1 + S_1, 1 + S_2, 1 + S_3]$. -/
theorem ternarySet_oneAddSubtruss_eq_univ_iff {S₁ S₂ S₃ : _root_.NonUnitalSubring R} :
    Truss.ternarySet (oneAddSubtruss S₁ : Set R) (oneAddSubtruss S₂ : Set R)
      (oneAddSubtruss S₃ : Set R) = Set.univ ↔
      ∀ r : R, ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, ∃ s₃ ∈ S₃, r = s₁ + s₂ + s₃ := by
  refine ⟨fun h r ↦ ?_, ternarySet_oneAddSubtruss_eq_univ⟩
  have hr : 1 + r ∈ Truss.ternarySet (oneAddSubtruss S₁ : Set R) (oneAddSubtruss S₂ : Set R)
      (oneAddSubtruss S₃ : Set R) := h ▸ Set.mem_univ (1 + r)
  rcases hr with ⟨_, ⟨s₁, hs₁, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, _, ⟨s₃, hs₃, rfl⟩, heq⟩
  rw [Ring.heapOp_apply] at heq
  refine ⟨s₁, hs₁, -s₂, S₂.neg_mem hs₂, s₃, hs₃, ?_⟩
  have h1 : 1 + (s₁ + -s₂ + s₃) = 1 + r := by
    calc
      1 + (s₁ + -s₂ + s₃) = 1 + s₁ - (1 + s₂) + (1 + s₃) := by abel
      _ = 1 + r := heq
  exact (add_left_cancel h1).symm

/-- Lattice-theoretic equivalence between
`S₁.toAddSubgroup ⊔ S₂.toAddSubgroup ⊔ S₃.toAddSubgroup = ⊤` and
`Truss.ternarySet (1 + S₁) (1 + S₂) (1 + S₃) = Set.univ`. -/
theorem toAddSubgroup_sup_eq_top_iff_ternarySet_eq_univ {S₁ S₂ S₃ : _root_.NonUnitalSubring R} :
    S₁.toAddSubgroup ⊔ S₂.toAddSubgroup ⊔ S₃.toAddSubgroup = ⊤ ↔
      Truss.ternarySet (oneAddSubtruss S₁ : Set R) (oneAddSubtruss S₂ : Set R)
        (oneAddSubtruss S₃ : Set R) = Set.univ := by
  rw [ternarySet_oneAddSubtruss_eq_univ_iff, AddSubgroup.eq_top_iff']
  constructor
  · intro h r
    rcases AddSubgroup.mem_sup.mp (h r) with ⟨u, hu, s₃, hs₃, rfl⟩
    rcases AddSubgroup.mem_sup.mp hu with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, rfl⟩
  · intro h r
    rcases h r with ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, rfl⟩
    exact AddSubgroup.mem_sup.mpr ⟨s₁ + s₂, AddSubgroup.mem_sup.mpr ⟨s₁, hs₁, s₂, hs₂, rfl⟩,
      s₃, hs₃, rfl⟩

end NonUnitalSubring

namespace Subtruss

/-- The subtruss $2\mathbb{Z} + 1$ of odd integers inside $T(\mathbb{Z})$. -/
def oddIntSubtruss : Subtruss ℤ where
  carrier := {n : ℤ | Odd n}
  heapOp_mem' := by
    rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨a - b + c, by rw [Ring.heapOp_apply]; omega⟩
  mul_mem' hx hy := hx.mul hy

@[simp, grind =] theorem mem_oddIntSubtruss_iff {n : ℤ} : n ∈ oddIntSubtruss ↔ Odd n := Iff.rfl

/-- The odd integers form a nonempty subtruss of $T(\mathbb{Z})$. -/
theorem nonempty_oddIntSubtruss : (oddIntSubtruss : Set ℤ).Nonempty := ⟨1, odd_one⟩

/-- Zero does not belong to `Subtruss.oddIntSubtruss`, so $2\mathbb{Z} + 1$ is not a subring of
$\mathbb{Z}$. -/
theorem zero_notMem_oddIntSubtruss : (0 : ℤ) ∉ oddIntSubtruss := by
  rw [mem_oddIntSubtruss_iff]; rintro ⟨k, hk⟩; omega

/-- `Subtruss.oddIntSubtruss` is not braceable because $3 \in 2\mathbb{Z} + 1$ has no multiplicative
inverse in $\mathbb{Z}$. -/
theorem not_isBraceable_oddIntSubtruss : ¬ oddIntSubtruss.IsBraceable := by
  rw [Subtruss.isBraceable_iff]
  rintro ⟨e, _, he, hinv⟩
  have he1 : e = 1 := by have h1 := (he 1 odd_one).2; rwa [one_mul] at h1
  rcases hinv 3 ⟨1, rfl⟩ with ⟨y, _, hy, _⟩
  rw [he1] at hy
  omega

/-- The nil non-unital subring $2(\mathbb{Z}/4\mathbb{Z}) = \{0, 2\}$ inside `ZMod 4`. -/
def twoZMod4NonUnitalSubring : _root_.NonUnitalSubring (ZMod 4) where
  carrier := {x : ZMod 4 | x = 0 ∨ x = 2}
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_zero 0)
    · exact Or.inl (zero_mul 2)
    · exact Or.inl (mul_zero 2)
    · exact Or.inl (by decide)
  add_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (add_zero 0)
    · exact Or.inr (zero_add 2)
    · exact Or.inr (add_zero 2)
    · exact Or.inl (by decide)
  zero_mem' := Or.inl rfl
  neg_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl neg_zero
    · exact Or.inr (by decide)

@[simp, grind =] theorem mem_twoZMod4NonUnitalSubring_iff {x : ZMod 4} :
    x ∈ twoZMod4NonUnitalSubring ↔ x = 0 ∨ x = 2 := Iff.rfl

/-- Every element of `Subtruss.twoZMod4NonUnitalSubring` is nilpotent in `ZMod 4`. -/
theorem isNilpotent_of_mem_twoZMod4NonUnitalSubring {s : ZMod 4}
    (hs : s ∈ twoZMod4NonUnitalSubring) : IsNilpotent s := by
  rcases hs with rfl | rfl
  · exact ⟨1, pow_one 0⟩
  · exact ⟨2, by decide⟩

/-- The unipotent affine coset subtruss $1 + 2(\mathbb{Z}/4\mathbb{Z}) = \{1, 3\}$ of
$T(\mathbb{Z}/4\mathbb{Z})$. -/
@[expose]
def oneAddTwoZMod4Subtruss : Subtruss (ZMod 4) :=
  NonUnitalSubring.oneAddSubtruss twoZMod4NonUnitalSubring

/-- Definitional equality for `Subtruss.oneAddTwoZMod4Subtruss`. -/
theorem oneAddTwoZMod4Subtruss_def :
    oneAddTwoZMod4Subtruss = NonUnitalSubring.oneAddSubtruss twoZMod4NonUnitalSubring := rfl

/-- Explicit carrier characterization of `Subtruss.oneAddTwoZMod4Subtruss`: its elements are $1$
and $3$ in `ZMod 4`. -/
@[simp, grind =]
theorem mem_oneAddTwoZMod4Subtruss_iff {x : ZMod 4} :
    x ∈ oneAddTwoZMod4Subtruss ↔ x = 1 ∨ x = 3 := by
  rw [oneAddTwoZMod4Subtruss_def, NonUnitalSubring.mem_oneAddSubtruss_iff]
  constructor
  · rintro ⟨s, rfl | rfl, rfl⟩
    · exact Or.inl (add_zero 1)
    · exact Or.inr (by decide)
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, add_zero 1⟩
    · exact ⟨2, Or.inr rfl, by decide⟩

/-- Zero does not belong to `Subtruss.oneAddTwoZMod4Subtruss`. -/
theorem zero_notMem_oneAddTwoZMod4Subtruss : (0 : ZMod 4) ∉ oneAddTwoZMod4Subtruss := by
  rw [mem_oneAddTwoZMod4Subtruss_iff]
  decide

/-- `Subtruss.oneAddTwoZMod4Subtruss` is a braceable subtruss of $T(\mathbb{Z}/4\mathbb{Z})$. -/
theorem isBraceable_oneAddTwoZMod4Subtruss : oneAddTwoZMod4Subtruss.IsBraceable :=
  NonUnitalSubring.isBraceable_oneAddSubtruss_of_isNilpotent
    fun _ hs ↦ isNilpotent_of_mem_twoZMod4NonUnitalSubring hs

end Subtruss

end UnipotentCosetsAndWitnesses

end PaperLib
