module

public import PaperLib.Algebra.Meadow.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Order.Bounds.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Directed Ring Systems, Unit-Locus Common Meadows, and Ring-Ideal Meadows

Mutual reconstruction between pre-meadows with absorbent element `abf` and contravariant directed
systems of unital commutative rings over bounded meet-semilattices, the Dias–Dinis unit-locus
characterization of common meadows together with its field-fiber and finite total-order
corollaries, and the opposite-ideal-lattice meadow `RingIdealMeadow R` of a commutative ring `R`.

Given a directed ring system `Γ : DirectedRingLattice L` over a bounded meet-semilattice `L`, the
disjoint union `Γ.Meadow` carries a canonical `PreMeadowWithA` structure whose zero-multiple poset
is order-isomorphic to `L` and whose fibers recover `Γ.ring i`. Conversely, every `PreMeadowWithA P`
is isomorphic via `PreMeadow.meadowEquiv P` to `(PreMeadow.fiberLattice P).Meadow`. Under this
decomposition, `P` admits a (necessarily unique) `CommonMeadow` structure if and only if for every
`x : P` the unit locus `PreMeadow.unitZeros x` possesses a greatest element. Specializing to the
opposite ideal lattice `(Ideal R)ᵒᵈ` yields `RingIdealMeadow R`, which is a common meadow whenever
`R` is Artinian or Boolean, whereas `RingIdealMeadow ℤ` is not a common meadow.

## Main declarations
- `DirectedRingLattice`, `DirectedRingLattice.Meadow`, `DirectedRingLattice.sigmaEquiv`
- `DirectedRingLattice.zeroMulOrderIso`, `DirectedRingLattice.fiberRingEquiv`
- `PreMeadow.fiberLattice`, `PreMeadow.meadowEquiv`
- `PreMeadow.unitZeros`, `PreMeadow.isGreatest_unitZeros_zeroMulOf_inv`
- `CommonMeadow.ofGreatestUnitZeros`,
  `PreMeadowWithA.isCommonMeadow_iff_forall_exists_isGreatest_unitZeros`
- `DirectedRingLattice.unitIndices`, `DirectedRingLattice.isCommonMeadow_iff`,
  `DirectedRingLattice.commonMeadowOfGreatest`, `DirectedRingLattice.inv_mk_eq`
- `CommonMeadow.ofIsFieldFiber`, `PreMeadowWithA.isCommonMeadow_of_isField_fiber`,
  `DirectedRingLattice.commonMeadowOfFields`
- `CommonMeadow.ofFiniteIsTotal`, `PreMeadowWithA.isCommonMeadow_of_finite_isTotal`
- `DirectedRingLattice.ofRingIdeals`, `RingIdealMeadow`, `RingIdealMeadow.isUnit_mk_inf_iff`,
  `RingIdealMeadow.isCommonMeadow_of_isArtinianRing`,
  `RingIdealMeadow.isCommonMeadow_of_booleanRing`, `RingIdealMeadow.not_isCommonMeadow_int`

## References

* João Dias, Bruno Dinis, *Flasque Meadows*, arXiv:2407.08375 (2024) (source licensed under CC0
  1.0).
-/

@[expose] public section

universe u v

/-! ### Directed systems and lattices of unital commutative rings -/

/-- A directed system of unital commutative rings over a bounded meet-semilattice `L`: a family of
commutative rings `ring i` (`i : L`) with singleton bottom ring `ring ⊥`, nontrivial rings `ring i`
for all `i ≠ ⊥`, and contravariant unital ring homomorphisms `hom h : ring i →+* ring j` (`j ≤ i`)
satisfying identity and composition laws. When `L` is a bounded lattice, this is a directed lattice
of unital commutative rings over `L`. -/
structure DirectedRingLattice (L : Type u) [SemilatticeInf L] [BoundedOrder L] where
  /-- Commutative ring carrier at vertex `i : L`. -/
  ring : L → Type v
  /-- Unital commutative ring structure on each `ring i`. -/
  commRing : ∀ i : L, CommRing (ring i)
  /-- The bottom vertex `⊥ : L` carries a trivial one-element ring. -/
  subsingleton_bot : Subsingleton (ring ⊥)
  /-- Every non-bottom vertex `i ≠ ⊥` carries a nontrivial ring (`1 ≠ 0`). -/
  nontrivial_of_ne_bot : ∀ {i : L}, i ≠ ⊥ → Nontrivial (ring i)
  /-- Contravariant transition ring homomorphism `ring i →+* ring j` for `j ≤ i`. -/
  hom : ∀ {j i : L}, j ≤ i → (ring i →+* ring j)
  /-- Functorial identity law `hom (le_refl i) x = x`. -/
  hom_refl : ∀ (i : L) (x : ring i), hom (le_refl i) x = x
  /-- Functorial composition law `hom hkj (hom hji x) = hom (hkj.trans hji) x`. -/
  hom_comp : ∀ {k j i : L} (hkj : k ≤ j) (hji : j ≤ i) (x : ring i),
    hom hkj (hom hji x) = hom (hkj.trans hji) x

attribute [instance] DirectedRingLattice.commRing DirectedRingLattice.subsingleton_bot
attribute [grind =] DirectedRingLattice.hom_refl
attribute [simp, grind =] DirectedRingLattice.hom_comp

namespace DirectedRingLattice

section System
variable {L : Type u} [SemilatticeInf L] [BoundedOrder L] (Γ : DirectedRingLattice.{u, v} L)

/-- Every self-transition map `Γ.hom h : Γ.ring i →+* Γ.ring i` acts as the identity. -/
@[simp, grind =]
theorem hom_self {i : L} (h : i ≤ i) (x : Γ.ring i) : Γ.hom h x = x := Γ.hom_refl i x

/-- Bundled identity law `Γ.hom (le_refl i) = RingHom.id (Γ.ring i)`. -/
@[grind =]
theorem hom_refl_eq (i : L) : Γ.hom (le_refl i) = RingHom.id (Γ.ring i) :=
  RingHom.ext (Γ.hom_refl i)

/-- Bundled composition law `(Γ.hom hkj).comp (Γ.hom hji) = Γ.hom (hkj.trans hji)`. -/
@[simp, grind =]
theorem hom_comp_eq {k j i : L} (hkj : k ≤ j) (hji : j ≤ i) :
    (Γ.hom hkj).comp (Γ.hom hji) = Γ.hom (hkj.trans hji) :=
  RingHom.ext (Γ.hom_comp hkj hji)

/-! ### Disjoint-union pre-meadow `Γ.Meadow` of a directed ring system -/

/-- The disjoint-union pre-meadow carrier `M(Γ) = ⨆ i : L, Γ.ring i` associated to a directed
system of unital commutative rings `Γ`. -/
@[ext]
structure Meadow where
  /-- Index in the underlying bounded meet-semilattice `L`. -/
  idx : L
  /-- Element in the ring fiber `Γ.ring idx`. -/
  elem : Γ.ring idx

/-- Canonical equivalence between `Γ.Meadow` and the dependent sum `Σ i : L, Γ.ring i`. -/
def sigmaEquiv : Γ.Meadow ≃ Σ i : L, Γ.ring i where
  toFun x := ⟨x.idx, x.elem⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp, grind =] theorem sigmaEquiv_apply (x : Γ.Meadow) : Γ.sigmaEquiv x = ⟨x.idx, x.elem⟩ := rfl

@[simp, grind =] theorem sigmaEquiv_symm_apply (p : Σ i : L, Γ.ring i) :
    Γ.sigmaEquiv.symm p = ⟨p.1, p.2⟩ := rfl

namespace Meadow
variable {Γ}

/-- Extensionality for `Γ.Meadow` avoiding heterogeneous equality via `Γ.hom h.le`. -/
theorem ext_hom {x y : Γ.Meadow} (h : x.idx = y.idx) (helem : x.elem = Γ.hom h.le y.elem) :
    x = y := by
  cases x with | mk i xe =>
  cases y with | mk j ye =>
  dsimp only at h helem; subst h; rw [Γ.hom_self] at helem; subst helem; rfl

/-- Additive neutral element `⟨⊤, 0⟩` of `Γ.Meadow`. -/
instance instZero : Zero Γ.Meadow := ⟨⟨⊤, 0⟩⟩

/-- Multiplicative neutral element `⟨⊤, 1⟩` of `Γ.Meadow`. -/
instance instOne : One Γ.Meadow := ⟨⟨⊤, 1⟩⟩

/-- Addition on `Γ.Meadow` via transition to the meet index `x.idx ⊓ y.idx`. -/
instance instAdd : Add Γ.Meadow :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, Γ.hom inf_le_left x.elem + Γ.hom inf_le_right y.elem⟩⟩

/-- Fiberwise unary negation on `Γ.Meadow`. -/
instance instNeg : Neg Γ.Meadow := ⟨fun x ↦ ⟨x.idx, -x.elem⟩⟩

/-- Subtraction on `Γ.Meadow` via transition to the meet index `x.idx ⊓ y.idx`. -/
instance instSub : Sub Γ.Meadow :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, Γ.hom inf_le_left x.elem - Γ.hom inf_le_right y.elem⟩⟩

/-- Multiplication on `Γ.Meadow` via transition to the meet index `x.idx ⊓ y.idx`. -/
instance instMul : Mul Γ.Meadow :=
  ⟨fun x y ↦ ⟨x.idx ⊓ y.idx, Γ.hom inf_le_left x.elem * Γ.hom inf_le_right y.elem⟩⟩

@[simp, grind =] theorem zero_idx : (0 : Γ.Meadow).idx = ⊤ := rfl

@[simp, grind =] theorem zero_elem : (0 : Γ.Meadow).elem = 0 := rfl

@[simp, grind =] theorem one_idx : (1 : Γ.Meadow).idx = ⊤ := rfl

@[simp, grind =] theorem one_elem : (1 : Γ.Meadow).elem = 1 := rfl

@[simp, grind =] theorem add_idx (x y : Γ.Meadow) : (x + y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] theorem add_elem (x y : Γ.Meadow) :
    (x + y).elem = Γ.hom inf_le_left x.elem + Γ.hom inf_le_right y.elem := rfl

@[simp, grind =] theorem neg_idx (x : Γ.Meadow) : (-x).idx = x.idx := rfl

@[simp, grind =] theorem neg_elem (x : Γ.Meadow) : (-x).elem = -x.elem := rfl

@[simp, grind =] theorem sub_idx (x y : Γ.Meadow) : (x - y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] theorem sub_elem (x y : Γ.Meadow) :
    (x - y).elem = Γ.hom inf_le_left x.elem - Γ.hom inf_le_right y.elem := rfl

@[simp, grind =] theorem mul_idx (x y : Γ.Meadow) : (x * y).idx = x.idx ⊓ y.idx := rfl

@[simp, grind =] theorem mul_elem (x y : Γ.Meadow) :
    (x * y).elem = Γ.hom inf_le_left x.elem * Γ.hom inf_le_right y.elem := rfl

@[simp, grind =] theorem add_mk_same (i : L) (x y : Γ.ring i) :
    (⟨i, x⟩ : Γ.Meadow) + ⟨i, y⟩ = ⟨i, x + y⟩ :=
  ext_hom (inf_idem i) (by simp only [add_elem, map_add])

@[simp, grind =] theorem sub_mk_same (i : L) (x y : Γ.ring i) :
    (⟨i, x⟩ : Γ.Meadow) - ⟨i, y⟩ = ⟨i, x - y⟩ :=
  ext_hom (inf_idem i) (by simp only [sub_elem, map_sub])

@[simp, grind =] theorem mul_mk_same (i : L) (x y : Γ.ring i) :
    (⟨i, x⟩ : Γ.Meadow) * ⟨i, y⟩ = ⟨i, x * y⟩ :=
  ext_hom (inf_idem i) (by simp only [mul_elem, map_mul])

@[simp, grind =] theorem neg_mk (i : L) (x : Γ.ring i) : -(⟨i, x⟩ : Γ.Meadow) = ⟨i, -x⟩ := rfl

/-- Multiplying `⟨i, x⟩ : Γ.Meadow` by `0` projects to the fiber zero `⟨i, 0⟩`. -/
@[simp, grind =] theorem zero_mul_mk (i : L) (x : Γ.ring i) : (0 : Γ.Meadow) * ⟨i, x⟩ = ⟨i, 0⟩ :=
  ext_hom (top_inf_eq i) (by simp only [mul_elem, zero_elem, map_zero, zero_mul])

/-- Explicit formula for `0 * x` in `Γ.Meadow`. -/
theorem zero_mul_eq (x : Γ.Meadow) : (0 : Γ.Meadow) * x = ⟨x.idx, 0⟩ := zero_mul_mk x.idx x.elem

/-- Pre-meadow structure on the disjoint union `Γ.Meadow` of a directed ring system `Γ`. -/
instance instPreMeadow : PreMeadow Γ.Meadow where
  sub := Sub.sub
  add_assoc x y z := ext_hom (inf_assoc x.idx y.idx z.idx)
    (by simp only [add_elem, map_add, hom_comp, add_assoc])
  zero_add x := ext_hom (top_inf_eq x.idx) (by simp only [add_elem, zero_elem, map_zero, zero_add])
  add_zero x := ext_hom (inf_top_eq x.idx) (by simp only [add_elem, zero_elem, map_zero, add_zero])
  nsmul := nsmulRec
  add_comm x y := ext_hom (inf_comm x.idx y.idx)
    (by simp only [add_elem, map_add, hom_comp, add_comm])
  mul_assoc x y z := ext_hom (inf_assoc x.idx y.idx z.idx)
    (by simp only [mul_elem, map_mul, hom_comp, mul_assoc])
  one_mul x := ext_hom (top_inf_eq x.idx) (by simp only [mul_elem, one_elem, map_one, one_mul])
  mul_one x := ext_hom (inf_top_eq x.idx) (by simp only [mul_elem, one_elem, map_one, mul_one])
  npow := npowRec
  mul_comm x y := ext_hom (inf_comm x.idx y.idx)
    (by simp only [mul_elem, map_mul, hom_comp, mul_comm])
  neg_neg x := ext_hom rfl (by simp only [neg_elem, neg_neg, hom_self])
  left_distrib x y z := ext_hom
    (le_antisymm
      (le_inf (inf_le_inf_left x.idx inf_le_left) (inf_le_inf_left x.idx inf_le_right))
      (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))))
    (by simp only [mul_elem, add_elem, map_add, map_mul, hom_comp, left_distrib])
  right_distrib x y z := ext_hom
    (le_antisymm
      (le_inf (inf_le_inf_right z.idx inf_le_left) (inf_le_inf_right z.idx inf_le_right))
      (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right)))
    (by simp only [mul_elem, add_elem, map_add, map_mul, hom_comp, right_distrib])
  sub_eq_add_neg x y := ext_hom rfl
    (by simp only [sub_elem, add_elem, neg_elem, map_neg, _root_.sub_eq_add_neg, hom_self])
  add_neg_eq_zero_mul x := by
    cases x with | mk i xe => rw [neg_mk, add_mk_same, add_neg_cancel, zero_mul_mk]
  zero_mul_add x y := ext_hom
    (by rw [mul_idx, add_idx, mul_idx, mul_idx, zero_idx, top_inf_eq, top_inf_eq])
    (by simp only [mul_elem, zero_elem, map_zero, zero_mul])

/-- `Γ.Meadow` is a pre-meadow with absorbent element `abf = ⟨⊥, 0⟩`. -/
instance instPreMeadowWithA : PreMeadowWithA Γ.Meadow where
  toPreMeadow := instPreMeadow
  abf := ⟨⊥, 0⟩
  zero_mul_abf := zero_mul_mk ⊥ 0
  eq_abf_of_zero_mul_eq_abf {x} hx := by
    have hidx : x.idx = ⊥ := by have h := congrArg Meadow.idx hx; rwa [zero_mul_eq] at h
    symm; exact ext_hom hidx.symm (Subsingleton.elim _ _)
  eq_abf_of_fiber_subsingleton {z} hz hxy := by
    have hidx : z.idx = ⊥ := by
      by_contra hne
      have _ : Nontrivial (Γ.ring z.idx) := Γ.nontrivial_of_ne_bot hne
      have hz0 : (0 : Γ.Meadow) * ⟨z.idx, 0⟩ = z :=
        (zero_mul_mk z.idx 0).trans ((zero_mul_eq z).symm.trans hz)
      have hz1 : (0 : Γ.Meadow) * ⟨z.idx, 1⟩ = z :=
        (zero_mul_mk z.idx 1).trans ((zero_mul_eq z).symm.trans hz)
      have h01 := hxy ⟨z.idx, 0⟩ ⟨z.idx, 1⟩ hz0 hz1
      injection h01 with _ heq
      exact zero_ne_one heq
    symm; exact ext_hom hidx.symm (Subsingleton.elim _ _)
  add_abf x := by symm; exact ext_hom (inf_bot_eq x.idx).symm (Subsingleton.elim _ _)

/-- Definitional formula for `abf` in `Γ.Meadow`. -/
theorem abf_def : (PreMeadowWithA.abf : Γ.Meadow) = ⟨⊥, 0⟩ := rfl

@[simp, grind =] theorem abf_idx : (PreMeadowWithA.abf : Γ.Meadow).idx = ⊥ := rfl

@[simp, grind =] theorem abf_elem : (PreMeadowWithA.abf : Γ.Meadow).elem = 0 := rfl

end Meadow

/-! ### Order isomorphism of zero-multiples and ring equivalence of fibers -/

/-- Every zero-multiple `e : PreMeadow.ZeroMul Γ.Meadow` has underlying value `⟨e.val.idx, 0⟩`. -/
theorem val_zeroMul_eq (e : PreMeadow.ZeroMul Γ.Meadow) : e.val = ⟨e.val.idx, 0⟩ :=
  e.zero_mul_val.symm.trans (Meadow.zero_mul_eq e.val)

@[simp, grind =] theorem elem_val_zeroMul (e : PreMeadow.ZeroMul Γ.Meadow) : e.val.elem = 0 := by
  have h := val_zeroMul_eq Γ e
  cases e with | mk v _ => cases v with | mk _ _ => dsimp only at h ⊢; injection h

/-- Order isomorphism `PreMeadow.ZeroMul Γ.Meadow ≃o L` sending `e ↦ e.val.idx` and
`i ↦ ⟨⟨i, 0⟩, _⟩`. -/
def zeroMulOrderIso : PreMeadow.ZeroMul Γ.Meadow ≃o L where
  toFun e := e.val.idx
  invFun i := ⟨⟨i, 0⟩, Meadow.zero_mul_mk i 0⟩
  left_inv e := PreMeadow.ZeroMul.ext (val_zeroMul_eq Γ e).symm
  right_inv _ := rfl
  map_rel_iff' {e₁ e₂} := by
    change e₁.val.idx ≤ e₂.val.idx ↔ e₁ ≤ e₂
    rw [PreMeadow.ZeroMul.le_iff_mul_eq]
    refine ⟨fun h ↦ Meadow.ext_hom (inf_eq_left.mpr h) ?_, fun h ↦ inf_eq_left.mp ?_⟩
    · simp only [Meadow.mul_elem, elem_val_zeroMul, map_zero, mul_zero]
    · have hidx := congrArg Meadow.idx h; rwa [Meadow.mul_idx] at hidx

@[simp, grind =] theorem zeroMulOrderIso_apply (e : PreMeadow.ZeroMul Γ.Meadow) :
    Γ.zeroMulOrderIso e = e.val.idx := rfl

@[simp, grind =] theorem val_zeroMulOrderIso_symm (i : L) :
    (Γ.zeroMulOrderIso.symm i).val = ⟨i, 0⟩ := rfl

@[simp, grind =] theorem zeroMulOf_mk (i : L) (x : Γ.ring i) :
    PreMeadow.zeroMulOf (⟨i, x⟩ : Γ.Meadow) = Γ.zeroMulOrderIso.symm i :=
  PreMeadow.ZeroMul.ext
    (by rw [PreMeadow.val_zeroMulOf, Meadow.zero_mul_mk, val_zeroMulOrderIso_symm])

/-- Applying `Γ.zeroMulOrderIso` to `PreMeadow.zeroMulOf x` recovers the index `x.idx`. -/
@[grind =] theorem zeroMulOrderIso_zeroMulOf (x : Γ.Meadow) :
    Γ.zeroMulOrderIso (PreMeadow.zeroMulOf x) = x.idx := by
  rw [zeroMulOrderIso_apply, PreMeadow.val_zeroMulOf, Meadow.mul_idx, Meadow.zero_idx, top_inf_eq]

/-- Any element `x` of the fiber over `Γ.zeroMulOrderIso.symm i` has index `x.val.idx = i`. -/
theorem idx_eq_of_mem_fiber {i : L}
    (x : PreMeadow.Fiber Γ.Meadow (Γ.zeroMulOrderIso.symm i)) : x.val.idx = i := by
  have h := congrArg Meadow.idx x.zero_mul_val
  rwa [Meadow.mul_idx, Meadow.zero_idx, top_inf_eq, val_zeroMulOrderIso_symm] at h

/-- Canonical unital ring isomorphism `PreMeadow.Fiber Γ.Meadow (Γ.zeroMulOrderIso.symm i) ≃+*
Γ.ring i` identifying the `i`-th pre-meadow fiber of `Γ.Meadow` with `Γ.ring i`. -/
def fiberRingEquiv (i : L) :
    PreMeadow.Fiber Γ.Meadow (Γ.zeroMulOrderIso.symm i) ≃+* Γ.ring i :=
  let toF : PreMeadow.Fiber Γ.Meadow (Γ.zeroMulOrderIso.symm i) → Γ.ring i :=
    fun x ↦ Γ.hom (idx_eq_of_mem_fiber Γ x).ge x.val.elem
  let invF : Γ.ring i → PreMeadow.Fiber Γ.Meadow (Γ.zeroMulOrderIso.symm i) :=
    fun r ↦ ⟨⟨i, r⟩, Meadow.zero_mul_mk i r⟩
  have hleft : Function.LeftInverse invF toF := fun x ↦
    PreMeadow.Fiber.ext (Meadow.ext_hom (idx_eq_of_mem_fiber Γ x).symm rfl)
  have hright : Function.RightInverse invF toF := fun r ↦ Γ.hom_self _ r
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := hright
    map_mul' := fun x y ↦ by
      have hmul : invF (toF x * toF y) = x * y := by
        calc invF (toF x * toF y) = invF (toF x) * invF (toF y) :=
              PreMeadow.Fiber.ext (Meadow.mul_mk_same i (toF x) (toF y)).symm
          _ = x * y := by rw [hleft x, hleft y]
      rw [← hmul, hright]
    map_add' := fun x y ↦ by
      have hadd : invF (toF x + toF y) = x + y := by
        calc invF (toF x + toF y) = invF (toF x) + invF (toF y) :=
              PreMeadow.Fiber.ext (Meadow.add_mk_same i (toF x) (toF y)).symm
          _ = x + y := by rw [hleft x, hleft y]
      rw [← hadd, hright] }

@[simp, grind =] theorem val_fiberRingEquiv_symm (i : L) (r : Γ.ring i) :
    ((Γ.fiberRingEquiv i).symm r).val = ⟨i, r⟩ := rfl

@[simp, grind =] theorem fiberRingEquiv_mk (i : L) (r : Γ.ring i) :
    Γ.fiberRingEquiv i ⟨⟨i, r⟩, Meadow.zero_mul_mk i r⟩ = r := Γ.hom_self _ r

/-- `fiberRingEquiv` intertwines `PreMeadow.transitionMap` on `Γ.Meadow` with `Γ.hom` (inverse
direction: `transitionMap ∘ ι_i = ι_j ∘ Γ.hom`). -/
theorem transitionMap_fiberRingEquiv_symm {j i : L} (h : j ≤ i) (r : Γ.ring i) :
    PreMeadow.transitionMap (Γ.zeroMulOrderIso.symm.monotone h)
        ((Γ.fiberRingEquiv i).symm r) =
      (Γ.fiberRingEquiv j).symm (Γ.hom h r) := by
  apply PreMeadow.Fiber.ext
  rw [PreMeadow.val_transitionMap, val_fiberRingEquiv_symm, val_zeroMulOrderIso_symm,
    val_fiberRingEquiv_symm]
  exact Meadow.ext_hom (inf_eq_right.mpr h)
    (by simp only [Meadow.add_elem, map_zero, add_zero, hom_comp])

/-- `fiberRingEquiv` intertwines `PreMeadow.transitionMap` on `Γ.Meadow` with `Γ.hom`. -/
@[simp] theorem fiberRingEquiv_transitionMap {j i : L} (h : j ≤ i)
    (x : PreMeadow.Fiber Γ.Meadow (Γ.zeroMulOrderIso.symm i)) :
    Γ.fiberRingEquiv j (PreMeadow.transitionMap (Γ.zeroMulOrderIso.symm.monotone h) x) =
      Γ.hom h (Γ.fiberRingEquiv i x) := by
  conv_lhs => rw [← (Γ.fiberRingEquiv i).symm_apply_apply x]
  rw [transitionMap_fiberRingEquiv_symm, RingEquiv.apply_symm_apply]

/-- If all morphisms `Γ.hom h` in a directed ring system are surjective, then all pre-meadow
transition maps of `Γ.Meadow` are surjective. -/
theorem transitionMap_surjective_of_hom_surjective
    (hsurj : ∀ ⦃j i : L⦄ (h : j ≤ i), Function.Surjective (Γ.hom h))
    {e₁ e₂ : PreMeadow.ZeroMul Γ.Meadow} (hle : e₁ ≤ e₂) :
    Function.Surjective (PreMeadow.transitionMap hle) := by
  have he₁ := Γ.zeroMulOrderIso.symm_apply_apply e₁
  have he₂ := Γ.zeroMulOrderIso.symm_apply_apply e₂
  revert hle; rw [← he₁, ← he₂]; intro hle y
  have hij : Γ.zeroMulOrderIso e₁ ≤ Γ.zeroMulOrderIso e₂ :=
    (Γ.zeroMulOrderIso.symm.map_rel_iff).mp hle
  obtain ⟨r, hr⟩ := hsurj hij (Γ.fiberRingEquiv (Γ.zeroMulOrderIso e₁) y)
  refine ⟨(Γ.fiberRingEquiv (Γ.zeroMulOrderIso e₂)).symm r, ?_⟩
  have htr := Γ.transitionMap_fiberRingEquiv_symm hij r
  rwa [hr, RingEquiv.symm_apply_apply] at htr

end System
end DirectedRingLattice

/-! ### Reconstruction of any `PreMeadowWithA` from its directed system of ring fibers -/

namespace PreMeadow

/-- The canonical directed system of unital commutative rings `Γ(P)` over `ZeroMul P` attached to
any pre-meadow with absorbent element `P`. -/
@[reducible]
def fiberLattice (P : Type u) [PreMeadowWithA P] : DirectedRingLattice (ZeroMul P) where
  ring := Fiber P
  commRing _ := inferInstance
  subsingleton_bot := inferInstance
  nontrivial_of_ne_bot hne := nontrivial_fiber_of_ne_bot hne
  hom h := transitionMap h
  hom_refl _ _ := by rw [transitionMap_refl]; rfl
  hom_comp hkj hji x := transitionMap_apply_apply hkj hji x

@[simp] theorem fiberLattice_ring (P : Type u) [PreMeadowWithA P] (e : ZeroMul P) :
    (fiberLattice P).ring e = Fiber P e := rfl

@[simp] theorem fiberLattice_hom (P : Type u) [PreMeadowWithA P] {d e : ZeroMul P} (h : d ≤ e) :
    (fiberLattice P).hom h = transitionMap h := rfl

/-- Canonical pre-meadow isomorphism `(fiberLattice P).Meadow ≃ P` reconstructing any
`PreMeadowWithA P` from its directed system of ring fibers (`(e, x) ↦ x.val`). -/
def meadowEquiv (P : Type u) [PreMeadowWithA P] : PreMeadowEquiv (fiberLattice P).Meadow P where
  toFun m := m.elem.val
  invFun x := ⟨zeroMulOf x, fiberOf x⟩
  left_inv m := by
    have hidx : zeroMulOf m.elem.val = m.idx :=
      ZeroMul.ext (by rw [val_zeroMulOf, m.elem.zero_mul_val])
    refine DirectedRingLattice.Meadow.ext_hom hidx (Fiber.ext ?_)
    rw [val_fiberOf, fiberLattice_hom, val_transitionMap, val_zeroMulOf, add_zero_mul]
  right_inv x := val_fiberOf x
  map_zero' := ZeroMul.val_top
  map_one' := by change (1 : Fiber P ⊤).val = 1; rw [Fiber.val_one, ZeroMul.val_top, add_zero]
  map_add' m₁ m₂ := (add_eq_val_transitionMap m₁.elem m₂.elem).symm
  map_mul' m₁ m₂ := (mul_eq_val_transitionMap m₁.elem m₂.elem).symm

@[simp, grind =] theorem meadowEquiv_apply {P : Type u} [PreMeadowWithA P]
    (m : (fiberLattice P).Meadow) : meadowEquiv P m = m.elem.val := rfl

@[simp, grind =] theorem meadowEquiv_symm_apply {P : Type u} [PreMeadowWithA P] (x : P) :
    (meadowEquiv P).symm x = ⟨zeroMulOf x, fiberOf x⟩ := rfl

/-! ### Unit-zero locus `unitZeros` (`J_x`) and common meadow characterization -/

/-- The unit locus `J_x ⊆ ZeroMul P` of `x : P`: the set of zero-multiples `e ≤ zeroMulOf x` such
that the projection `transitionMap h (fiberOf x)` (`x + e.val`) is a unit in `Fiber P e`. -/
def unitZeros {P : Type u} [PreMeadow P] (x : P) : Set (ZeroMul P) :=
  {e : ZeroMul P | ∃ h : e ≤ zeroMulOf x, IsUnit (transitionMap h (fiberOf x))}

/-- Unfolding lemma for `PreMeadow.unitZeros`. -/
theorem unitZeros_def {P : Type u} [PreMeadow P] (x : P) :
    unitZeros x = {e : ZeroMul P | ∃ h : e ≤ zeroMulOf x, IsUnit (transitionMap h (fiberOf x))} :=
  rfl

@[simp, grind =] theorem mem_unitZeros_iff {P : Type u} [PreMeadow P] {x : P} {e : ZeroMul P} :
    e ∈ unitZeros x ↔ ∃ h : e ≤ zeroMulOf x, IsUnit (transitionMap h (fiberOf x)) := Iff.rfl

section UnitZerosBasic
variable {P : Type u} [PreMeadow P]

/-- Every element of `unitZeros x` lies below `zeroMulOf x`. -/
theorem le_zeroMulOf_of_mem_unitZeros {x : P} {e : ZeroMul P} (he : e ∈ unitZeros x) :
    e ≤ zeroMulOf x := he.1

/-- `unitZeros x` is downward closed in `ZeroMul P`. -/
theorem mem_unitZeros_of_le {x : P} {e₁ e₂ : ZeroMul P} (hle : e₁ ≤ e₂)
    (he₂ : e₂ ∈ unitZeros x) : e₁ ∈ unitZeros x := by
  obtain ⟨h₂, hu₂⟩ := he₂
  refine ⟨hle.trans h₂, ?_⟩
  rw [← transitionMap_apply_apply hle h₂]
  exact hu₂.map (transitionMap hle)

/-- Whenever `unitZeros x` has a greatest element `m`, downward closure identifies
`unitZeros x = Set.Iic m`. -/
theorem unitZeros_eq_Iic_of_isGreatest {x : P} {m : ZeroMul P}
    (hm : IsGreatest (unitZeros x) m) : unitZeros x = Set.Iic m :=
  Set.ext fun _ ↦ ⟨fun hd ↦ hm.2 hd, fun hd ↦ mem_unitZeros_of_le hd hm.1⟩

/-- Explicit witness characterization of `e ∈ unitZeros x` inside `Fiber P e`. -/
theorem mem_unitZeros_iff_exists_mul_eq {x : P} {e : ZeroMul P} :
    e ∈ unitZeros x ↔ e ≤ zeroMulOf x ∧ ∃ u : Fiber P e, (x + e.val) * u.val = 1 + e.val := by
  refine ⟨fun ⟨h, hu⟩ ↦ ?_, fun ⟨h, u, hu_eq⟩ ↦ ⟨h, IsUnit.of_mul_eq_one u (Fiber.ext ?_)⟩⟩
  · obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
    refine ⟨h, u, ?_⟩
    simpa only [Fiber.val_mul, val_transitionMap, val_fiberOf, Fiber.val_one] using
      congrArg Fiber.val hu_eq
  · simpa only [Fiber.val_mul, val_transitionMap, val_fiberOf, Fiber.val_one] using hu_eq

/-- For every `e : ZeroMul P`, the unit locus of `1 + e.val` is `Set.Iic e`. -/
@[simp] theorem unitZeros_one_add_zeroMul (e : ZeroMul P) : unitZeros (1 + e.val) = Set.Iic e := by
  have hz : zeroMulOf (1 + e.val) = e := by
    rw [ZeroMul.zeroMulOf_add, ZeroMul.zeroMulOf_one, ZeroMul.zeroMulOf_val, top_inf_eq]
  ext d; simp only [mem_unitZeros_iff, Set.mem_Iic]
  refine ⟨fun ⟨h, _⟩ ↦ hz ▸ h, fun hde ↦ ⟨hz.symm ▸ hde, ?_⟩⟩
  have h1 : transitionMap (hz.symm ▸ hde) (fiberOf (1 + e.val)) = 1 := Fiber.ext (by
    rw [val_transitionMap, val_fiberOf, Fiber.val_one, add_assoc, add_comm e.val d.val,
      ZeroMul.le_iff_add_eq.mp hde])
  rw [h1]; exact isUnit_one

/-- The unit locus of `1 : P` is all of `ZeroMul P`. -/
@[simp] theorem unitZeros_one : unitZeros (1 : P) = Set.univ := by
  have h := unitZeros_one_add_zeroMul (⊤ : ZeroMul P)
  rwa [ZeroMul.val_top, add_zero, Set.Iic_top] at h

/-- Multiplicativity of unit loci: `unitZeros (x * y) = unitZeros x ∩ unitZeros y`. -/
@[simp, grind =] theorem unitZeros_mul (x y : P) :
    unitZeros (x * y) = unitZeros x ∩ unitZeros y := by
  ext e; simp only [mem_unitZeros_iff, Set.mem_inter_iff]
  have h_le_iff : e ≤ zeroMulOf (x * y) ↔ e ≤ zeroMulOf x ∧ e ≤ zeroMulOf y := by
    rw [ZeroMul.zeroMulOf_mul, le_inf_iff]
  have hprod : ∀ (hx : e ≤ zeroMulOf x) (hy : e ≤ zeroMulOf y) (hxy : e ≤ zeroMulOf (x * y)),
      transitionMap hxy (fiberOf (x * y)) =
        transitionMap hx (fiberOf x) * transitionMap hy (fiberOf y) := fun hx hy hxy ↦ by
    apply Fiber.ext
    have hidem : (1 + e.val) * (1 + e.val) = 1 + e.val :=
      congrArg Fiber.val (mul_one (1 : Fiber P e))
    rw [Fiber.val_mul, val_transitionMap_eq_mul, val_transitionMap_eq_mul,
      val_transitionMap_eq_mul, val_fiberOf, val_fiberOf, val_fiberOf, mul_mul_mul_comm, hidem]
  refine ⟨fun ⟨hxy, hu⟩ ↦ ?_, fun ⟨⟨hx, hux⟩, ⟨hy, huy⟩⟩ ↦ ?_⟩
  · obtain ⟨hx, hy⟩ := h_le_iff.mp hxy
    rw [hprod hx hy hxy, IsUnit.mul_iff] at hu
    exact ⟨⟨hx, hu.1⟩, ⟨hy, hu.2⟩⟩
  · refine ⟨h_le_iff.mpr ⟨hx, hy⟩, ?_⟩
    rw [hprod hx hy (h_le_iff.mpr ⟨hx, hy⟩)]
    exact hux.mul huy

end UnitZerosBasic

section UnitZerosWithA
variable {P : Type u} [PreMeadowWithA P]

/-- In a pre-meadow with `abf`, `⊥ : ZeroMul P` (`abf`) belongs to every `unitZeros x`. -/
theorem bot_mem_unitZeros (x : P) : (⊥ : ZeroMul P) ∈ unitZeros x :=
  ⟨bot_le, isUnit_of_subsingleton _⟩

/-- Every unit locus `unitZeros x` in a pre-meadow with `abf` is nonempty. -/
theorem unitZeros_nonempty (x : P) : (unitZeros x).Nonempty := ⟨⊥, bot_mem_unitZeros x⟩

/-- For any zero-multiple `x` (`0 * x = x`), `unitZeros x = {⊥}`. -/
theorem unitZeros_of_zero_mul_eq {x : P} (hx : 0 * x = x) : unitZeros x = {⊥} := by
  ext e; simp only [Set.mem_singleton_iff]
  refine ⟨fun ⟨hle, hu⟩ ↦ ?_, fun h ↦ h ▸ bot_mem_unitZeros x⟩
  have hle' : e ≤ ⟨x, hx⟩ := by
    change e.val * x = e.val; have h : e.val * (0 * x) = e.val := hle; rwa [hx] at h
  have hzero : transitionMap hle (fiberOf x) = 0 := Fiber.ext (by
    rw [val_transitionMap, val_fiberOf, Fiber.val_zero, add_comm]
    exact ZeroMul.le_iff_add_eq.mp hle')
  rw [hzero, isUnit_zero_iff] at hu
  exact subsingleton_fiber_iff.mp (subsingleton_of_zero_eq_one hu)

/-- The unit locus of `0 : P` in a pre-meadow with `abf` is `{⊥}`. -/
@[simp] theorem unitZeros_zero : unitZeros (0 : P) = {⊥} := unitZeros_of_zero_mul_eq zero_mul_zero

/-- The unit locus of `abf : P` is `{⊥}`. -/
@[simp] theorem unitZeros_abf : unitZeros (abf : P) = {⊥} := unitZeros_of_zero_mul_eq zero_mul_abf

/-- If every non-`⊥` fiber is a field, any `x : P` with `0 * x ≠ x` belongs to its own unit locus
at `zeroMulOf x`. -/
theorem zeroMulOf_mem_unitZeros_of_isField_fiber
    (h : ∀ e : ZeroMul P, e ≠ ⊥ → IsField (Fiber P e)) {x : P} (hx : 0 * x ≠ x) :
    zeroMulOf x ∈ unitZeros x := by
  refine ⟨le_rfl, ?_⟩
  rw [transitionMap_refl, RingHom.id_apply]
  have he_ne_bot : zeroMulOf x ≠ ⊥ := fun hbot ↦ hx (by
    rw [eq_abf_of_zero_mul_eq_abf (congrArg ZeroMul.val hbot), zero_mul_abf])
  have hfx_ne_zero : fiberOf x ≠ 0 := fun h0 ↦ by
    have hv := congrArg Fiber.val h0
    rw [val_fiberOf, Fiber.val_zero, val_zeroMulOf] at hv
    exact hx hv.symm
  obtain ⟨y, hy⟩ := (h (zeroMulOf x) he_ne_bot).mul_inv_cancel hfx_ne_zero
  exact IsUnit.of_mul_eq_one y hy

end UnitZerosWithA

/-- In any common meadow `P`, `zeroMulOf x⁻¹` is the greatest element of `unitZeros x`. -/
theorem isGreatest_unitZeros_zeroMulOf_inv {P : Type u} [CommonMeadow P] (x : P) :
    IsGreatest (unitZeros x) (zeroMulOf x⁻¹) :=
  ⟨⟨CommonMeadow.zero_mul_inv_le_zero_mul x, CommonMeadow.isUnit_transitionMap_fiberOf_inv x⟩,
    fun _ ⟨hle, hu⟩ ↦ CommonMeadow.le_zeroMulOf_inv_of_isUnit hle hu⟩

/-- In any common meadow `P`, `unitZeros x = Set.Iic (zeroMulOf x⁻¹)`. -/
theorem unitZeros_eq_Iic_zeroMulOf_inv {P : Type u} [CommonMeadow P] (x : P) :
    unitZeros x = Set.Iic (zeroMulOf x⁻¹) :=
  unitZeros_eq_Iic_of_isGreatest (isGreatest_unitZeros_zeroMulOf_inv x)

end PreMeadow

namespace CommonMeadow

/-- In any common meadow, every zero-multiple `x` (`0 * x = x`) satisfies `x⁻¹ = abf`. -/
theorem inv_eq_abf_of_zero_mul_eq {P : Type u} [CommonMeadow P] {x : P} (hx : 0 * x = x) :
    x⁻¹ = abf := by
  rw [← hx, mul_inv, inv_zero_eq_abf, PreMeadowWithA.abf_mul]

/-- Constructs a `CommonMeadow P` structure on any `PreMeadowWithA P` in which every unit locus
`PreMeadow.unitZeros x` has a greatest element, taking `x⁻¹` to be the multiplicative inverse of
`x + m_x` in the fiber ring `PreMeadow.Fiber P m_x`. -/
@[instance_reducible]
noncomputable def ofGreatestUnitZeros {P : Type u} [PreMeadowWithA P]
    (h : ∀ x : P, ∃ m : PreMeadow.ZeroMul P, IsGreatest (PreMeadow.unitZeros x) m) :
    CommonMeadow P :=
  let m : P → PreMeadow.ZeroMul P := fun x ↦ (h x).choose
  have hm : ∀ x : P, IsGreatest (PreMeadow.unitZeros x) (m x) := fun x ↦ (h x).choose_spec
  let invF : P → P := fun x ↦
    (((hm x).1.2.unit⁻¹ : (PreMeadow.Fiber P (m x))ˣ) : PreMeadow.Fiber P (m x)).val
  have hzero_inv : ∀ x : P, 0 * invF x = (m x).val := fun x ↦
    (((hm x).1.2.unit⁻¹ : (PreMeadow.Fiber P (m x))ˣ) : PreMeadow.Fiber P (m x)).zero_mul_val
  have hmul_inv : ∀ x : P, x * invF x = 1 + 0 * invF x := fun x ↦ by
    let u : PreMeadow.Fiber P (m x) := ↑((hm x).1.2.unit⁻¹)
    have hu_one : (1 + (m x).val) * invF x = invF x := congrArg PreMeadow.Fiber.val (one_mul u)
    have hu_mul : (x * (1 + (m x).val)) * invF x = 1 + (m x).val := by
      have h1 := congrArg PreMeadow.Fiber.val ((hm x).1.2.mul_val_inv)
      rwa [PreMeadow.Fiber.val_mul, PreMeadow.val_transitionMap_eq_mul, PreMeadow.val_fiberOf,
        PreMeadow.Fiber.val_one] at h1
    rw [hzero_inv, ← hu_one, ← mul_assoc, hu_mul]
  { inv := invF
    mul_inv_eq := hmul_inv
    mul_inv := fun x y ↦ by
      have hm_xy : m (x * y) = m x ⊓ m y := by
        apply (hm (x * y)).unique
        have h_iic : PreMeadow.unitZeros (x * y) = Set.Iic (m x ⊓ m y) := by
          ext d
          rw [PreMeadow.unitZeros_mul, Set.mem_inter_iff,
            PreMeadow.unitZeros_eq_Iic_of_isGreatest (hm x),
            PreMeadow.unitZeros_eq_Iic_of_isGreatest (hm y),
            Set.mem_Iic, Set.mem_Iic, Set.mem_Iic, le_inf_iff]
        rw [h_iic]; exact isGreatest_Iic
      let a : PreMeadow.Fiber P (m (x * y)) :=
        PreMeadow.transitionMap (hm (x * y)).1.1 (PreMeadow.fiberOf (x * y))
      let z₁ : PreMeadow.Fiber P (m (x * y)) := ⟨invF (x * y), hzero_inv (x * y)⟩
      have hz₂_mem : 0 * (invF x * invF y) = (m (x * y)).val := by
        rw [PreMeadow.zero_mul_mul, ← PreMeadow.zero_mul_mul_zero_mul, hzero_inv x, hzero_inv y,
          ← PreMeadow.ZeroMul.val_inf, hm_xy]
      let z₂ : PreMeadow.Fiber P (m (x * y)) := ⟨invF x * invF y, hz₂_mem⟩
      have hz₁ : z₁ * a = 1 := by rw [mul_comm z₁ a]; exact (hm (x * y)).1.2.mul_val_inv
      have hz₂ : a * z₂ = 1 := PreMeadow.Fiber.ext (by
        rw [PreMeadow.Fiber.val_mul, PreMeadow.val_transitionMap, PreMeadow.val_fiberOf,
          PreMeadow.Fiber.val_one]
        have hez₂ : (m (x * y)).val * (invF x * invF y) = (m (x * y)).val := by
          rw [← hz₂_mem, PreMeadow.zero_mul_mul_self]
        have hsum : (m x).val + (m y).val = (m (x * y)).val := by
          rw [PreMeadow.ZeroMul.add_val_eq_mul_val, ← PreMeadow.ZeroMul.val_inf, hm_xy]
        have hprod : (m x).val * (m y).val = (m (x * y)).val := by
          rw [← PreMeadow.ZeroMul.val_inf, hm_xy]
        calc (x * y + (m (x * y)).val) * (invF x * invF y)
            = (1 + (m x).val) * (1 + (m y).val) + (m (x * y)).val := by
                rw [right_distrib, mul_mul_mul_comm x y, hez₂, hmul_inv x, hmul_inv y,
                  hzero_inv x, hzero_inv y]
          _ = 1 + ((m x).val + ((m y).val + ((m x).val * (m y).val + (m (x * y)).val))) := by
                simp only [mul_add, add_mul, mul_one, one_mul, add_assoc]
          _ = 1 + (m (x * y)).val := by
                rw [← add_assoc (m x).val (m y).val, hsum, hprod,
                  PreMeadow.ZeroMul.add_self_val, PreMeadow.ZeroMul.add_self_val])
      exact congrArg PreMeadow.Fiber.val (left_inv_eq_right_inv hz₁ hz₂)
    inv_one_add_zero_mul := fun x ↦ by
      have hm1 : m (1 + 0 * x) = PreMeadow.zeroMulOf x := by
        apply (hm (1 + 0 * x)).unique
        have h1 := PreMeadow.unitZeros_one_add_zeroMul (PreMeadow.zeroMulOf x)
        rw [PreMeadow.val_zeroMulOf] at h1; rw [h1]; exact isGreatest_Iic
      have hz : 0 * invF (1 + 0 * x) = 0 * x := by rw [hzero_inv, hm1, PreMeadow.val_zeroMulOf]
      calc invF (1 + 0 * x)
          = invF (1 + 0 * x) + 0 * invF (1 + 0 * x) := (PreMeadow.add_zero_mul _).symm
        _ = invF (1 + 0 * x) * (1 + 0 * invF (1 + 0 * x)) :=
            (PreMeadow.mul_one_add_zero_mul_of_eq (PreMeadow.zero_mul_zero_mul _)
              (PreMeadow.zero_mul_idem_mul _)).symm
        _ = (1 + 0 * x) * invF (1 + 0 * x) := by rw [hz, mul_comm]
        _ = 1 + 0 * x := by rw [hmul_inv, hz]
    inv_zero_eq_abf := by
      have hm0 : m 0 = ⊥ := by
        apply (hm 0).unique; rw [PreMeadow.unitZeros_zero]; exact isGreatest_singleton
      apply PreMeadowWithA.eq_abf_of_zero_mul_eq_abf
      rw [hzero_inv, hm0, PreMeadow.ZeroMul.val_bot] }

end CommonMeadow

namespace PreMeadowWithA

/-- Dias–Dinis unit-locus characterization of common meadows: a pre-meadow with `abf` admits a
common meadow inverse if and only if every unit locus `PreMeadow.unitZeros x` has a greatest
element in `PreMeadow.ZeroMul P`. -/
theorem isCommonMeadow_iff_forall_exists_isGreatest_unitZeros {P : Type u} [PreMeadowWithA P] :
    IsCommonMeadow P ↔ ∀ x : P, ∃ m : PreMeadow.ZeroMul P, IsGreatest (PreMeadow.unitZeros x) m :=
  ⟨fun h ↦ by
      let _ : CommonMeadow P := h.toCommonMeadow
      exact fun x ↦ ⟨PreMeadow.zeroMulOf x⁻¹, PreMeadow.isGreatest_unitZeros_zeroMulOf_inv x⟩,
    fun h ↦ by
      let _ : CommonMeadow P := CommonMeadow.ofGreatestUnitZeros h
      exact CommonMeadow.isCommonMeadow⟩

end PreMeadowWithA

/-! ### Directed-lattice, field-fiber, and finite total-order common meadow corollaries -/

namespace DirectedRingLattice

section CommonMeadow
variable {L : Type u} [SemilatticeInf L] [BoundedOrder L] (Γ : DirectedRingLattice.{u, v} L)

/-- Index unit locus `J^Γ_{(i, x)} = {j : L | ∃ h : j ≤ i, IsUnit (Γ.hom h x)}` in `L` for an
element `x : Γ.ring i`. -/
def unitIndices (i : L) (x : Γ.ring i) : Set L := {j : L | ∃ h : j ≤ i, IsUnit (Γ.hom h x)}

/-- Unfolding lemma for `DirectedRingLattice.unitIndices`. -/
theorem unitIndices_def (i : L) (x : Γ.ring i) :
    Γ.unitIndices i x = {j : L | ∃ h : j ≤ i, IsUnit (Γ.hom h x)} := rfl

@[simp, grind =] theorem mem_unitIndices_iff {j i : L} {x : Γ.ring i} :
    j ∈ Γ.unitIndices i x ↔ ∃ h : j ≤ i, IsUnit (Γ.hom h x) := Iff.rfl

/-- `Γ.zeroMulOrderIso.symm j` belongs to `PreMeadow.unitZeros ⟨i, x⟩` iff
`j ∈ Γ.unitIndices i x`. -/
theorem zeroMulOrderIso_symm_mem_unitZeros_iff {j i : L} {x : Γ.ring i} :
    Γ.zeroMulOrderIso.symm j ∈ PreMeadow.unitZeros (⟨i, x⟩ : Γ.Meadow) ↔
      j ∈ Γ.unitIndices i x := by
  rw [PreMeadow.mem_unitZeros_iff, mem_unitIndices_iff]
  have hle_iff : Γ.zeroMulOrderIso.symm j ≤ PreMeadow.zeroMulOf (⟨i, x⟩ : Γ.Meadow) ↔ j ≤ i := by
    rw [zeroMulOf_mk]; exact Γ.zeroMulOrderIso.symm.map_rel_iff
  have htr : ∀ (hj : j ≤ i)
      (hle : Γ.zeroMulOrderIso.symm j ≤ PreMeadow.zeroMulOf (⟨i, x⟩ : Γ.Meadow)),
      PreMeadow.transitionMap hle (PreMeadow.fiberOf (⟨i, x⟩ : Γ.Meadow)) =
        (Γ.fiberRingEquiv j).symm (Γ.hom hj x) := fun hj hle ↦ by
    apply PreMeadow.Fiber.ext
    rw [PreMeadow.val_transitionMap, PreMeadow.val_fiberOf, val_zeroMulOrderIso_symm,
      val_fiberRingEquiv_symm]
    exact Meadow.ext_hom (inf_eq_right.mpr hj)
      (by simp only [Meadow.add_elem, map_zero, add_zero, hom_comp])
  refine ⟨fun ⟨hle, hu⟩ ↦ ⟨hle_iff.mp hle, ?_⟩, fun ⟨hj, hu⟩ ↦ ⟨hle_iff.mpr hj, ?_⟩⟩
  · rw [htr (hle_iff.mp hle) hle] at hu
    simpa only [RingEquiv.apply_symm_apply] using hu.map (Γ.fiberRingEquiv j)
  · rw [htr hj (hle_iff.mpr hj)]
    exact hu.map (Γ.fiberRingEquiv j).symm

/-- Membership of `e` in `PreMeadow.unitZeros ⟨i, x⟩` corresponds to
`Γ.zeroMulOrderIso e ∈ Γ.unitIndices i x`. -/
theorem mem_unitZeros_mk_iff (i : L) (x : Γ.ring i) (e : PreMeadow.ZeroMul Γ.Meadow) :
    e ∈ PreMeadow.unitZeros (⟨i, x⟩ : Γ.Meadow) ↔ Γ.zeroMulOrderIso e ∈ Γ.unitIndices i x := by
  conv_lhs => rw [← Γ.zeroMulOrderIso.symm_apply_apply e]
  exact Γ.zeroMulOrderIso_symm_mem_unitZeros_iff

/-- `Γ.zeroMulOrderIso` maps `PreMeadow.unitZeros ⟨i, x⟩` onto `Γ.unitIndices i x`. -/
theorem image_zeroMulOrderIso_unitZeros (i : L) (x : Γ.ring i) :
    Γ.zeroMulOrderIso '' PreMeadow.unitZeros (⟨i, x⟩ : Γ.Meadow) = Γ.unitIndices i x := by
  ext j; simp only [Set.mem_image]
  refine ⟨fun ⟨e, he, hje⟩ ↦ hje ▸ (Γ.mem_unitZeros_mk_iff i x e).mp he,
    fun hj ↦ ⟨Γ.zeroMulOrderIso.symm j, (Γ.zeroMulOrderIso_symm_mem_unitZeros_iff).mpr hj,
      Γ.zeroMulOrderIso.apply_symm_apply j⟩⟩

/-- `Γ.Meadow` admits a common meadow structure if and only if for every `i : L` and `x : Γ.ring i`
the index unit locus `Γ.unitIndices i x` has a greatest element in `L`. -/
theorem isCommonMeadow_iff :
    PreMeadowWithA.IsCommonMeadow Γ.Meadow ↔
      ∀ (i : L) (x : Γ.ring i), ∃ m : L, IsGreatest (Γ.unitIndices i x) m := by
  rw [PreMeadowWithA.isCommonMeadow_iff_forall_exists_isGreatest_unitZeros]
  refine ⟨fun h i x ↦ ?_, fun h m₀ ↦ ?_⟩
  · obtain ⟨e, he⟩ := h ⟨i, x⟩
    refine ⟨Γ.zeroMulOrderIso e, (Γ.mem_unitZeros_mk_iff i x e).mp he.1, fun j hj ↦ ?_⟩
    rw [← Γ.zeroMulOrderIso.symm.map_rel_iff, OrderIso.symm_apply_apply]
    exact he.2 ((Γ.zeroMulOrderIso_symm_mem_unitZeros_iff).mpr hj)
  · cases m₀ with | mk i x =>
    obtain ⟨m, hm⟩ := h i x
    refine ⟨Γ.zeroMulOrderIso.symm m, (Γ.zeroMulOrderIso_symm_mem_unitZeros_iff).mpr hm.1,
      fun e he ↦ ?_⟩
    rw [← Γ.zeroMulOrderIso.map_rel_iff, OrderIso.apply_symm_apply]
    exact hm.2 ((Γ.mem_unitZeros_mk_iff i x e).mp he)

/-- Constructs the unique `CommonMeadow Γ.Meadow` structure when every `Γ.unitIndices i x` has a
greatest element in `L`. -/
@[instance_reducible]
noncomputable def commonMeadowOfGreatest
    (h : ∀ (i : L) (x : Γ.ring i), ∃ m : L, IsGreatest (Γ.unitIndices i x) m) :
    CommonMeadow Γ.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow ((Γ.isCommonMeadow_iff).mpr h)

end CommonMeadow

/-- Explicit formula for the common meadow inverse `(⟨i, x⟩ : Γ.Meadow)⁻¹ = ⟨m, (Γ.hom _ x)⁻¹⟩`
in terms of the greatest element `m` of `Γ.unitIndices i x`, for `Γ.commonMeadowOfGreatest h`. -/
theorem inv_mk_eq {L : Type u} [SemilatticeInf L] [BoundedOrder L]
    (Γ : DirectedRingLattice.{u, v} L)
    (h : ∀ (j : L) (y : Γ.ring j), ∃ m : L, IsGreatest (Γ.unitIndices j y) m)
    {i m : L} {x : Γ.ring i} (hm : IsGreatest (Γ.unitIndices i x) m) :
    @Inv.inv Γ.Meadow (Γ.commonMeadowOfGreatest h).toInv ⟨i, x⟩ = ⟨m, ↑(hm.1.2.unit⁻¹)⟩ := by
  let _ : CommonMeadow Γ.Meadow := Γ.commonMeadowOfGreatest h
  have he_max : IsGreatest (PreMeadow.unitZeros (⟨i, x⟩ : Γ.Meadow))
      (Γ.zeroMulOrderIso.symm m) :=
    ⟨(Γ.zeroMulOrderIso_symm_mem_unitZeros_iff).mpr hm.1, fun e he ↦ by
      rw [← Γ.zeroMulOrderIso.map_rel_iff, OrderIso.apply_symm_apply]
      exact hm.2 ((Γ.mem_unitZeros_mk_iff i x e).mp he)⟩
  have h_zm : PreMeadow.zeroMulOf ((⟨i, x⟩ : Γ.Meadow)⁻¹) = Γ.zeroMulOrderIso.symm m :=
    (PreMeadow.isGreatest_unitZeros_zeroMulOf_inv (⟨i, x⟩ : Γ.Meadow)).unique he_max
  have hidx : ((⟨i, x⟩ : Γ.Meadow)⁻¹).idx = m := by
    have h1 := congrArg Γ.zeroMulOrderIso h_zm
    rwa [zeroMulOrderIso_zeroMulOf, OrderIso.apply_symm_apply] at h1
  refine Meadow.ext_hom hidx ?_
  have hmul : (⟨i, x⟩ : Γ.Meadow) * (⟨i, x⟩ : Γ.Meadow)⁻¹ = ⟨m, 1⟩ := by
    rw [CommonMeadow.mul_inv_eq, Meadow.zero_mul_eq]
    exact Meadow.ext_hom (by rw [Meadow.add_idx, Meadow.one_idx, top_inf_eq, hidx])
      (by simp only [Meadow.add_elem, Meadow.one_elem, map_one, map_zero, add_zero])
  have h_lhs_idx : i ⊓ ((⟨i, x⟩ : Γ.Meadow)⁻¹).idx = m := by
    rw [hidx, inf_comm]; exact inf_eq_left.mpr hm.1.1
  have h_prod : Γ.hom hm.1.1 x * Γ.hom hidx.symm.le ((⟨i, x⟩ : Γ.Meadow)⁻¹).elem = 1 := by
    have hmul' : (⟨m, Γ.hom hm.1.1 x *
        Γ.hom hidx.symm.le ((⟨i, x⟩ : Γ.Meadow)⁻¹).elem⟩ : Γ.Meadow) = ⟨m, 1⟩ :=
      (Meadow.ext_hom h_lhs_idx.symm (by simp only [Meadow.mul_elem, map_mul, hom_comp])).trans hmul
    injection hmul'
  have h_unit_inv : (hm.1.2.unit : Γ.ring m) * ↑(hm.1.2.unit⁻¹) = 1 := hm.1.2.mul_val_inv
  have h_eq := left_inv_eq_right_inv (mul_comm (Γ.hom hm.1.1 x) _ ▸ h_prod) h_unit_inv
  calc ((⟨i, x⟩ : Γ.Meadow)⁻¹).elem
      = Γ.hom hidx.le (Γ.hom hidx.symm.le ((⟨i, x⟩ : Γ.Meadow)⁻¹).elem) := by
          rw [hom_comp, hom_self]
    _ = Γ.hom hidx.le ↑(hm.1.2.unit⁻¹) := by rw [h_eq]

end DirectedRingLattice

section Corollaries

/-- Constructs a `CommonMeadow P` structure on any pre-meadow with `abf` whose non-`⊥` fibers
`PreMeadow.Fiber P e` (`e ≠ ⊥`) are fields. -/
@[instance_reducible]
noncomputable def CommonMeadow.ofIsFieldFiber {P : Type u} [PreMeadowWithA P]
    (h : ∀ e : PreMeadow.ZeroMul P, e ≠ ⊥ → IsField (PreMeadow.Fiber P e)) :
    CommonMeadow P :=
  CommonMeadow.ofGreatestUnitZeros fun x ↦ by
    by_cases hx : 0 * x = x
    · exact ⟨⊥, PreMeadow.unitZeros_of_zero_mul_eq hx ▸ isGreatest_singleton⟩
    · exact ⟨PreMeadow.zeroMulOf x, PreMeadow.zeroMulOf_mem_unitZeros_of_isField_fiber h hx,
        fun _ hd ↦ hd.1⟩

/-- Every pre-meadow with `abf` whose non-`⊥` fibers are fields admits a common meadow structure. -/
theorem PreMeadowWithA.isCommonMeadow_of_isField_fiber {P : Type u} [PreMeadowWithA P]
    (h : ∀ e : PreMeadow.ZeroMul P, e ≠ ⊥ → IsField (PreMeadow.Fiber P e)) :
    PreMeadowWithA.IsCommonMeadow P := by
  let _ : CommonMeadow P := CommonMeadow.ofIsFieldFiber h
  exact CommonMeadow.isCommonMeadow

/-- In a field-fibered common meadow, every `x ∉ 0 · P` (`0 * x ≠ x`) has `zeroMulOf x⁻¹ =
zeroMulOf x`. -/
theorem CommonMeadow.zeroMulOf_inv_of_isField_fiber {P : Type u} [CommonMeadow P]
    (h : ∀ e : PreMeadow.ZeroMul P, e ≠ ⊥ → IsField (PreMeadow.Fiber P e))
    {x : P} (hx : 0 * x ≠ x) :
    PreMeadow.zeroMulOf x⁻¹ = PreMeadow.zeroMulOf x :=
  le_antisymm (CommonMeadow.zero_mul_inv_le_zero_mul x)
    ((PreMeadow.isGreatest_unitZeros_zeroMulOf_inv x).2
      (PreMeadow.zeroMulOf_mem_unitZeros_of_isField_fiber h hx))

/-- If every non-bottom ring `Γ.ring i` (`i ≠ ⊥`) of a directed ring system `Γ` is a field, then
`Γ.Meadow` carries a canonical `CommonMeadow` structure. -/
@[instance_reducible]
noncomputable def DirectedRingLattice.commonMeadowOfFields {L : Type u} [SemilatticeInf L]
    [BoundedOrder L] (Γ : DirectedRingLattice.{u, v} L)
    (h : ∀ i : L, i ≠ ⊥ → IsField (Γ.ring i)) : CommonMeadow Γ.Meadow :=
  CommonMeadow.ofIsFieldFiber fun e he ↦ by
    have hi : Γ.zeroMulOrderIso e ≠ ⊥ := fun hbot ↦
      he (Γ.zeroMulOrderIso.injective (hbot.trans Γ.zeroMulOrderIso.map_bot.symm))
    rw [← Γ.zeroMulOrderIso.symm_apply_apply e]
    let eqv := Γ.fiberRingEquiv (Γ.zeroMulOrderIso e)
    have hF := h (Γ.zeroMulOrderIso e) hi
    exact
      { exists_pair_ne := by
          obtain ⟨x, y, hxy⟩ := hF.exists_pair_ne
          exact ⟨eqv.symm x, eqv.symm y, fun h_eq ↦ hxy
            (by simpa only [RingEquiv.apply_symm_apply] using congrArg eqv h_eq)⟩
        mul_comm := CommRing.mul_comm
        mul_inv_cancel := fun {a} ha ↦ by
          obtain ⟨b, hb⟩ := hF.mul_inv_cancel (fun h0 ↦ ha (eqv.injective (h0.trans
            (map_zero eqv).symm)))
          exact ⟨eqv.symm b, eqv.injective (by rw [map_mul, eqv.apply_symm_apply, hb, map_one])⟩ }

/-- Predicate version of `DirectedRingLattice.commonMeadowOfFields`. -/
theorem DirectedRingLattice.isCommonMeadow_of_isField {L : Type u} [SemilatticeInf L]
    [BoundedOrder L] (Γ : DirectedRingLattice.{u, v} L)
    (h : ∀ i : L, i ≠ ⊥ → IsField (Γ.ring i)) :
    PreMeadowWithA.IsCommonMeadow Γ.Meadow := by
  let _ : CommonMeadow Γ.Meadow := Γ.commonMeadowOfFields h
  exact CommonMeadow.isCommonMeadow

/-- Constructs a `CommonMeadow P` structure on any pre-meadow with `abf` whose zero-multiple poset
`PreMeadow.ZeroMul P` is finite and totally ordered. -/
@[instance_reducible]
noncomputable def CommonMeadow.ofFiniteIsTotal (P : Type u) [PreMeadowWithA P]
    [Finite (PreMeadow.ZeroMul P)] [Std.Total (α := PreMeadow.ZeroMul P) (· ≤ ·)] :
    CommonMeadow P :=
  CommonMeadow.ofGreatestUnitZeros fun x ↦ by
    obtain ⟨m, hm_mem, hmax⟩ :=
      (Set.toFinite (PreMeadow.unitZeros x)).exists_maximal (PreMeadow.unitZeros_nonempty x)
    exact ⟨m, hm_mem, fun d hd ↦
      (Std.Total.total (r := (· ≤ ·)) d m).elim id (hmax hd)⟩

/-- Every pre-meadow with `abf` whose zero-multiple poset `PreMeadow.ZeroMul P` is finite and
totally ordered admits a common meadow structure. -/
theorem PreMeadowWithA.isCommonMeadow_of_finite_isTotal (P : Type u) [PreMeadowWithA P]
    [Finite (PreMeadow.ZeroMul P)] [Std.Total (α := PreMeadow.ZeroMul P) (· ≤ ·)] :
    PreMeadowWithA.IsCommonMeadow P := by
  let _ : CommonMeadow P := CommonMeadow.ofFiniteIsTotal P
  exact CommonMeadow.isCommonMeadow

end Corollaries

/-! ### Opposite-ideal-lattice meadow `RingIdealMeadow R` of a commutative ring -/

/-- The directed lattice of quotient rings `R ⧸ I` over the opposite ideal lattice `(Ideal R)ᵒᵈ`
(ordered by reverse inclusion `J ≤ I ↔ OrderDual.ofDual I ≤ OrderDual.ofDual J`) attached to any
commutative ring `R`. -/
@[reducible]
def DirectedRingLattice.ofRingIdeals (R : Type u) [CommRing R] :
    DirectedRingLattice (Ideal R)ᵒᵈ where
  ring I := R ⧸ OrderDual.ofDual I
  commRing _ := inferInstance
  subsingleton_bot := Ideal.Quotient.subsingleton_iff.mpr rfl
  nontrivial_of_ne_bot {I} hI :=
    (Ideal.Quotient.nontrivial_iff (I := OrderDual.ofDual I)).mpr fun htop ↦
      hI (OrderDual.ofDual.injective htop)
  hom h := Ideal.Quotient.factor (OrderDual.ofDual_le_ofDual.mpr h)
  hom_refl I x := by
    change Ideal.Quotient.factor (le_refl (OrderDual.ofDual I)) x = x
    rw [Ideal.Quotient.factor_eq, RingHom.id_apply]
  hom_comp hkj hji x :=
    Ideal.Quotient.factor_comp_apply (OrderDual.ofDual_le_ofDual.mpr hji)
      (OrderDual.ofDual_le_ofDual.mpr hkj) x

@[simp] theorem DirectedRingLattice.ofRingIdeals_hom_mk {R : Type u} [CommRing R]
    {J I : (Ideal R)ᵒᵈ} (h : J ≤ I) (r : R) :
    (DirectedRingLattice.ofRingIdeals R).hom h (Ideal.Quotient.mk (OrderDual.ofDual I) r) =
      Ideal.Quotient.mk (OrderDual.ofDual J) r := rfl

/-- The ring-ideal pre-meadow with `abf`, `M(R) = ⨆ I : Ideal R, R ⧸ I`, associated to a
commutative ring `R`. -/
abbrev RingIdealMeadow (R : Type u) [CommRing R] : Type u :=
  (DirectedRingLattice.ofRingIdeals R).Meadow

namespace RingIdealMeadow

private lemma isUnit_mk_iff_exists_mul_sub_mem {R : Type u} [CommRing R] {J : Ideal R} {r : R} :
    IsUnit (Ideal.Quotient.mk J r) ↔ ∃ u : R, r * u - 1 ∈ J := by
  constructor
  · intro hu
    obtain ⟨u_bar, hu_eq⟩ := hu.exists_right_inv
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u_bar
    exact ⟨u, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, map_one, hu_eq,
      sub_self])⟩
  · rintro ⟨u, hmem⟩
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk J u) ?_
    have h0 : Ideal.Quotient.mk J (r * u - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at h0

section Basic
variable {R : Type u} [CommRing R]

/-- Places a quotient element `x : R ⧸ I` into the `I`-fiber of `RingIdealMeadow R`. -/
def mk (I : Ideal R) (x : R ⧸ I) : RingIdealMeadow R := ⟨OrderDual.toDual I, x⟩

/-- Places the coset `r + I` (`Ideal.Quotient.mk I r`) into `RingIdealMeadow R`. -/
def mkOf (I : Ideal R) (r : R) : RingIdealMeadow R := mk I (Ideal.Quotient.mk I r)

@[simp, grind =] theorem idx_mk (I : Ideal R) (x : R ⧸ I) : (mk I x).idx = OrderDual.toDual I := rfl

@[simp, grind =] theorem elem_mk (I : Ideal R) (x : R ⧸ I) : (mk I x).elem = x := rfl

@[simp, grind =] theorem mk_eq_mkOf (I : Ideal R) (r : R) :
    mk I (Ideal.Quotient.mk I r) = mkOf I r := rfl

@[simp, grind =] theorem idx_mkOf (I : Ideal R) (r : R) :
    (mkOf I r).idx = OrderDual.toDual I := rfl

@[simp, grind =] theorem elem_mkOf (I : Ideal R) (r : R) :
    (mkOf I r).elem = Ideal.Quotient.mk I r := rfl

@[simp, grind =] theorem mkOf_bot_zero : mkOf (⊥ : Ideal R) 0 = (0 : RingIdealMeadow R) := rfl

@[simp, grind =] theorem mkOf_bot_one : mkOf (⊥ : Ideal R) 1 = (1 : RingIdealMeadow R) := rfl

/-- In `RingIdealMeadow R`, the absorbent element `abf` is the coset `0 + ⊤ ∈ R ⧸ ⊤`. -/
theorem abf_eq : (PreMeadowWithA.abf : RingIdealMeadow R) = mkOf ⊤ 0 := rfl

@[simp, grind =] theorem add_mkOf (I J : Ideal R) (r s : R) :
    mkOf I r + mkOf J s = mkOf (I ⊔ J) (r + s) :=
  DirectedRingLattice.Meadow.ext_hom rfl (by
    change Ideal.Quotient.factor (@le_sup_left (Ideal R) _ I J) (Ideal.Quotient.mk I r) +
      Ideal.Quotient.factor (@le_sup_right (Ideal R) _ I J) (Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk (I ⊔ J) (r + s)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_add])

@[simp, grind =] theorem mul_mkOf (I J : Ideal R) (r s : R) :
    mkOf I r * mkOf J s = mkOf (I ⊔ J) (r * s) :=
  DirectedRingLattice.Meadow.ext_hom rfl (by
    change Ideal.Quotient.factor (@le_sup_left (Ideal R) _ I J) (Ideal.Quotient.mk I r) *
      Ideal.Quotient.factor (@le_sup_right (Ideal R) _ I J) (Ideal.Quotient.mk J s) =
      Ideal.Quotient.mk (I ⊔ J) (r * s)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, map_mul])

@[simp, grind =] theorem neg_mkOf (I : Ideal R) (r : R) : -mkOf I r = mkOf I (-r) :=
  DirectedRingLattice.Meadow.ext_hom rfl (by
    change -Ideal.Quotient.mk I r = Ideal.Quotient.mk I (-r); rw [map_neg])

@[simp, grind =] theorem sub_mkOf (I J : Ideal R) (r s : R) :
    mkOf I r - mkOf J s = mkOf (I ⊔ J) (r - s) := by
  have hsub : mkOf I r - mkOf J s = mkOf I r + -mkOf J s := PreMeadow.sub_eq_add_neg _ _
  rw [hsub, neg_mkOf, add_mkOf]; congr 1; exact (_root_.sub_eq_add_neg r s).symm

/-- All transition homomorphisms in `RingIdealMeadow R` are surjective. -/
theorem transitionMap_surjective {e₁ e₂ : PreMeadow.ZeroMul (RingIdealMeadow R)}
    (hle : e₁ ≤ e₂) : Function.Surjective (PreMeadow.transitionMap hle) :=
  (DirectedRingLattice.ofRingIdeals R).transitionMap_surjective_of_hom_surjective
    (fun _ _ h ↦ Ideal.Quotient.factor_surjective (OrderDual.ofDual_le_ofDual.mpr h)) hle

/-- For ideals `I, J : Ideal R` and `r : R`, `r + (I ⊓ J)` is a unit in `R ⧸ (I ⊓ J)` if and only
if `r + I` is a unit in `R ⧸ I` and `r + J` is a unit in `R ⧸ J`. -/
theorem isUnit_mk_inf_iff (I J : Ideal R) (r : R) :
    IsUnit (Ideal.Quotient.mk (I ⊓ J) r) ↔
      IsUnit (Ideal.Quotient.mk I r) ∧ IsUnit (Ideal.Quotient.mk J r) := by
  refine ⟨fun h ↦ ⟨h.map (Ideal.Quotient.factor inf_le_left),
      h.map (Ideal.Quotient.factor inf_le_right)⟩, fun ⟨hu₁, hu₂⟩ ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := isUnit_mk_iff_exists_mul_sub_mem.mp hu₁
  obtain ⟨y₂, hy₂⟩ := isUnit_mk_iff_exists_mul_sub_mem.mp hu₂
  refine isUnit_mk_iff_exists_mul_sub_mem.mpr ⟨y₁ + y₂ - r * y₁ * y₂, ?_⟩
  have hneg := (I ⊓ J).neg_mem ⟨I.mul_mem_right _ hy₁, J.mul_mem_left _ hy₂⟩
  have hring : -((r * y₁ - 1) * (r * y₂ - 1)) = r * (y₁ + y₂ - r * y₁ * y₂) - 1 := by ring
  rwa [hring] at hneg

end Basic

/-- Order isomorphism `PreMeadow.ZeroMul (RingIdealMeadow R) ≃o (Ideal R)ᵒᵈ`. -/
def zeroMulOrderIso (R : Type u) [CommRing R] :
    PreMeadow.ZeroMul (RingIdealMeadow R) ≃o (Ideal R)ᵒᵈ :=
  (DirectedRingLattice.ofRingIdeals R).zeroMulOrderIso

/-- Ring isomorphism identifying the `I`-fiber of `RingIdealMeadow R` with `R ⧸ I`. -/
def fiberRingEquiv (R : Type u) [CommRing R] (I : Ideal R) :
    PreMeadow.Fiber (RingIdealMeadow R) ((zeroMulOrderIso R).symm (OrderDual.toDual I)) ≃+*
      R ⧸ I :=
  (DirectedRingLattice.ofRingIdeals R).fiberRingEquiv (OrderDual.toDual I)

/-- For any Artinian commutative ring `R`, `RingIdealMeadow R` admits a unique common meadow
structure. -/
theorem isCommonMeadow_of_isArtinianRing (R : Type u) [CommRing R] [IsArtinianRing R] :
    PreMeadowWithA.IsCommonMeadow (RingIdealMeadow R) := by
  rw [(DirectedRingLattice.ofRingIdeals R).isCommonMeadow_iff]
  intro I_op q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  let s : Set (Ideal R) :=
    {J : Ideal R | OrderDual.ofDual I_op ≤ J ∧ IsUnit (Ideal.Quotient.mk J r)}
  have hs : s.Nonempty := ⟨⊤, le_top, isUnit_of_subsingleton _⟩
  let J₀ : Ideal R := wellFounded_lt.min s hs
  have hJ₀ : J₀ ∈ s := wellFounded_lt.min_mem s hs
  refine ⟨OrderDual.toDual J₀, ⟨OrderDual.ofDual_le_ofDual.mp hJ₀.1, hJ₀.2⟩,
    fun J_op ⟨hIJ, huJ⟩ ↦ ?_⟩
  have h_inf_mem : J₀ ⊓ OrderDual.ofDual J_op ∈ s :=
    ⟨le_inf hJ₀.1 (OrderDual.ofDual_le_ofDual.mpr hIJ),
      (isUnit_mk_inf_iff J₀ (OrderDual.ofDual J_op) r).mpr ⟨hJ₀.2, huJ⟩⟩
  exact OrderDual.ofDual_le_ofDual.mp
    (inf_eq_left.mp (eq_of_le_of_not_lt inf_le_left (wellFounded_lt.not_lt_min s h_inf_mem)))

/-- Canonical `CommonMeadow` structure on `RingIdealMeadow R` for an Artinian commutative ring
`R`. -/
@[instance_reducible]
noncomputable def commonMeadowOfIsArtinianRing (R : Type u) [CommRing R] [IsArtinianRing R] :
    CommonMeadow (RingIdealMeadow R) :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow (isCommonMeadow_of_isArtinianRing R)

/-- For any Boolean ring `R`, `RingIdealMeadow R` admits a unique common meadow structure (with
greatest unit-locus ideal `I ⊔ Ideal.span {1 - r}` for `r + I`). -/
theorem isCommonMeadow_of_booleanRing (R : Type u) [BooleanRing R] :
    PreMeadowWithA.IsCommonMeadow (RingIdealMeadow R) := by
  rw [(DirectedRingLattice.ofRingIdeals R).isCommonMeadow_iff]
  intro I_op q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h_unit_iff : ∀ J : Ideal R, IsUnit (Ideal.Quotient.mk J r) ↔ 1 - r ∈ J := fun J ↦ by
    refine ⟨fun hu ↦ ?_, fun hmem ↦ isUnit_mk_iff_exists_mul_sub_mem.mpr ⟨1, ?_⟩⟩
    · obtain ⟨u, hru⟩ := isUnit_mk_iff_exists_mul_sub_mem.mp hu
      have hmem := J.neg_mem (J.mul_mem_left (1 - r) hru)
      have hcalc : -((1 - r) * (r * u - 1)) = 1 - r := by
        calc -((1 - r) * (r * u - 1)) = 1 - r - (r - r * r) * u := by ring
          _ = 1 - r := by rw [BooleanRing.mul_self r, sub_self, zero_mul, sub_zero]
      rwa [hcalc] at hmem
    · have hring : r * 1 - 1 = -(1 - r) := by ring
      rw [hring]
      exact J.neg_mem hmem
  let J₀ : Ideal R := OrderDual.ofDual I_op ⊔ Ideal.span {1 - r}
  refine ⟨OrderDual.toDual J₀,
    ⟨OrderDual.ofDual_le_ofDual.mp le_sup_left,
      (h_unit_iff J₀).mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (1 - r)))⟩,
    fun J_op ⟨hIJ, huJ⟩ ↦ OrderDual.ofDual_le_ofDual.mp
      (sup_le (OrderDual.ofDual_le_ofDual.mpr hIJ)
        ((Submodule.span_singleton_le_iff_mem (1 - r) _).mpr ((h_unit_iff _).mp huJ)))⟩

/-- Canonical `CommonMeadow` structure on `RingIdealMeadow R` for a Boolean ring `R`. -/
@[instance_reducible]
noncomputable def commonMeadowOfBooleanRing (R : Type u) [BooleanRing R] :
    CommonMeadow (RingIdealMeadow R) :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow (isCommonMeadow_of_booleanRing R)

/-- Sharpness witness: the opposite-ideal-lattice pre-meadow `RingIdealMeadow ℤ` of `ℤ` does not
admit a common meadow structure, because `2 : ℤ` becomes invertible modulo `3 ^ k` for every `k : ℕ`
while `2` is not a unit in `ℤ`. -/
theorem not_isCommonMeadow_int : ¬ PreMeadowWithA.IsCommonMeadow (RingIdealMeadow ℤ) := by
  intro h
  rw [(DirectedRingLattice.ofRingIdeals ℤ).isCommonMeadow_iff] at h
  obtain ⟨M_op, ⟨_, huM⟩, hM_le⟩ := h (OrderDual.toDual (⊥ : Ideal ℤ))
    (Ideal.Quotient.mk (⊥ : Ideal ℤ) (2 : ℤ))
  let M : Ideal ℤ := OrderDual.ofDual M_op
  have h3_odd : ∀ k : ℕ, ∃ q : ℤ, 2 * q - 1 = (3 : ℤ) ^ k := fun k ↦ by
    induction k with
    | zero => exact ⟨1, by omega⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨3 * q - 1, by calc 2 * (3 * q - 1) - 1 = 3 * (2 * q - 1) := by ring
        _ = (3 : ℤ) ^ (k + 1) := by rw [hq, pow_succ']⟩
  have hM_sub : ∀ k : ℕ, M ≤ Ideal.span {((3 : ℤ) ^ k)} := fun k ↦ by
    obtain ⟨q, hq⟩ := h3_odd k
    have hu_k : IsUnit (Ideal.Quotient.mk (Ideal.span {((3 : ℤ) ^ k)}) (2 : ℤ)) :=
      isUnit_mk_iff_exists_mul_sub_mem.mpr ⟨q, hq ▸ Ideal.mem_span_singleton_self _⟩
    exact OrderDual.ofDual_le_ofDual.mpr (hM_le ⟨OrderDual.toDual_le_toDual.mpr bot_le, hu_k⟩)
  have hM_bot : M = ⊥ := by
    ext x; simp only [Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ M.zero_mem⟩
    by_contra hx0
    have hdvd := Int.natAbs_dvd_natAbs.mpr (Ideal.mem_span_singleton.mp (hM_sub x.natAbs hx))
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) (by simpa using hdvd)
    exact Nat.not_lt.mpr hle (Nat.lt_pow_self (by omega))
  have hu_bot : IsUnit (Ideal.Quotient.mk (⊥ : Ideal ℤ) (2 : ℤ)) := hM_bot ▸ huM
  obtain ⟨u, hmem⟩ := isUnit_mk_iff_exists_mul_sub_mem.mp hu_bot
  rw [Submodule.mem_bot] at hmem
  omega

end RingIdealMeadow
