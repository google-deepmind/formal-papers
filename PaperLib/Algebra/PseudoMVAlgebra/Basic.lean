module

public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Logic.NonClassical.MVAlgebra

import Mathlib.Tactic.Ring

/-!
# Unit-Interval Pseudo MV-Algebras $\Gamma(G, u)$, Bridges, and Boolean Skeleton

This module develops Dvurečenskij's unit-interval pseudo MV-algebra $\Gamma(G, u) = [0, u]$ of an
arbitrary (not necessarily commutative) additive lattice-ordered group ($\ell$-group) $G$, bridges
with commutative `MVAlgebra`s and `BooleanAlgebra`s, opposite pseudo MV-algebras (`AddOpposite`),
and the Boolean skeleton $\mathcal{B}(M)$ (`PseudoMVAlgebra.IsBooleanElement`,
`PseudoMVAlgebra.BooleanSkeleton`, `PseudoMVSubalgebra.booleanSkeleton`) with central
commutativity.

## Main declarations

- `AddGroup.toDistribLattice`, `UnitIntervalPseudoMV`,
  `UnitIntervalPseudoMV.instPseudoMVAlgebra`, `UnitIntervalPseudoMV.instPseudoMVAlgebraFact`,
  `UnitIntervalPseudoMV.iccOrderIso`: Birkhoff's distributivity theorem for arbitrary additive
  $\ell$-groups and Dvurečenskij's unit-interval pseudo MV-algebra $\Gamma(G, u) = [0, u]$ with
  explicit operation formulas and symmetry criterion
  (`UnitIntervalPseudoMV.isSymmetricPseudoMV_iff_comm_unit`).
- `HeisenbergLex4`: linearly ordered non-commutative $\ell$-group whose central positive element
  `HeisenbergLex4.unit` yields a symmetric yet non-commutative pseudo MV-algebra.
- `MVAlgebra.toPseudoMVAlgebra`, `PseudoMVAlgebra.toMVAlgebraOfAddComm`,
  `BooleanAlgebra.toPseudoMVAlgebra`,
  `AddOpposite.instPseudoMVAlgebra`: canonical bridges with commutative MV-algebras, Boolean
  algebras, and dual addition `Mᵃᵒᵖ` (swapping `PseudoMVAlgebra.pNegL` and
  `PseudoMVAlgebra.pNegR`).
- `PseudoMVAlgebra.IsBooleanElement`, `PseudoMVAlgebra.isBooleanElement_tfae`,
  `PseudoMVAlgebra.BooleanSkeleton`, `PseudoMVSubalgebra.booleanSkeleton`,
  `PseudoMVAlgebra.IsBooleanElement.add_comm`, `PseudoMVAlgebra.IsBooleanElement.pMul_comm`:
  six-way equivalence of Boolean elements ($e \oplus e = e$), central commutativity, and
  `PseudoMVAlgebra.BooleanSkeleton.instBooleanAlgebra`.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section UnitIntervalCarrier

/- Explicit universe level `u` matches `PseudoMVAlgebra` and `MVAlgebra`. -/
universe u

/-- Carrier structure for the order interval $[0, u] = \{x \in G \mid 0 \le x \le u\}$ of an
additive group $G$ equipped with a lattice structure (`[AddGroup G] [Lattice G]`) at an arbitrary
upper bound `u : G`. When $G$ is bi-translation-invariant (`[AddLeftMono G] [AddRightMono G]`) and
`0 ≤ u` (`[Fact (0 ≤ u)]`), `UnitIntervalPseudoMV.instPseudoMVAlgebra` equips this carrier with
Dvurečenskij's unit-interval `PseudoMVAlgebra` structure $\Gamma(G, u)$. -/
structure UnitIntervalPseudoMV (G : Type u) [AddGroup G] [Lattice G] (u : G) : Type u where
  /-- Underlying element of $G$ in the interval $[0, u]$. -/
  val : G
  /-- Nonnegativity $0 \le \mathrm{val}$. -/
  val_nonneg : 0 ≤ val
  /-- Upper bound $\mathrm{val} \le u$. -/
  val_le_unit : val ≤ u

namespace UnitIntervalPseudoMV

variable {G : Type u} [AddGroup G] [Lattice G] {u : G}

attribute [simp] val_nonneg val_le_unit

/-- Extensionality for `UnitIntervalPseudoMV G u`. -/
@[ext]
lemma ext {x y : UnitIntervalPseudoMV G u} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

/-- Canonical bijection between `UnitIntervalPseudoMV G u` and `Set.Icc (0 : G) u`. -/
def iccEquiv : UnitIntervalPseudoMV G u ≃ Set.Icc (0 : G) u where
  toFun x := ⟨x.val, x.val_nonneg, x.val_le_unit⟩
  invFun x := ⟨x.val, x.property.1, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercion of `iccEquiv x` to `G` equals `x.val`. -/
@[simp, grind =] lemma coe_iccEquiv (x : UnitIntervalPseudoMV G u) : (iccEquiv x : G) = x.val := rfl

/-- Underlying value of `iccEquiv.symm x` equals `(x : G)`. -/
@[simp, grind =] lemma val_iccEquiv_symm (x : Set.Icc (0 : G) u) :
    (iccEquiv.symm x).val = (x : G) := rfl

/-- Definitional formula for `iccEquiv`. -/
lemma iccEquiv_def (x : UnitIntervalPseudoMV G u) :
    iccEquiv x = ⟨x.val, x.val_nonneg, x.val_le_unit⟩ := rfl

/-- Sublattice structure on `UnitIntervalPseudoMV G u` inherited from `[0, u] ⊆ G`. -/
instance : Lattice (UnitIntervalPseudoMV G u) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hxy hyx := ext (le_antisymm hxy hyx)
  sup x y := ⟨x.val ⊔ y.val, le_sup_of_le_left x.val_nonneg, sup_le x.val_le_unit y.val_le_unit⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, le_inf x.val_nonneg y.val_nonneg, inf_le_of_left_le x.val_le_unit⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

/-- Order comparison on `UnitIntervalPseudoMV G u` is inherited from `G`. -/
@[simp, grind =] lemma le_def {x y : UnitIntervalPseudoMV G u} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Order isomorphism between `UnitIntervalPseudoMV G u` and `Set.Icc (0 : G) u`. -/
def iccOrderIso : UnitIntervalPseudoMV G u ≃o Set.Icc (0 : G) u where
  toEquiv := iccEquiv
  map_rel_iff' := Iff.rfl

/-- Coercion of `iccOrderIso x` to `G` equals `x.val`. -/
@[simp, grind =] lemma coe_iccOrderIso (x : UnitIntervalPseudoMV G u) :
    (iccOrderIso x : G) = x.val := rfl

/-- Underlying value of `iccOrderIso.symm x` equals `(x : G)`. -/
@[simp, grind =] lemma val_iccOrderIso_symm (x : Set.Icc (0 : G) u) :
    (iccOrderIso.symm x).val = (x : G) := rfl

/-- The underlying equivalence of `iccOrderIso` is `iccEquiv`. -/
lemma iccOrderIso_def : (iccOrderIso : UnitIntervalPseudoMV G u ≃o Set.Icc (0 : G) u).toEquiv =
    iccEquiv := rfl

/-- Underlying value of a join in `UnitIntervalPseudoMV G u`. -/
@[simp, grind =] lemma val_sup (x y : UnitIntervalPseudoMV G u) : (x ⊔ y).val = x.val ⊔ y.val := rfl

/-- Underlying value of a meet in `UnitIntervalPseudoMV G u`. -/
@[simp, grind =] lemma val_inf (x y : UnitIntervalPseudoMV G u) : (x ⊓ y).val = x.val ⊓ y.val := rfl

end UnitIntervalPseudoMV

end UnitIntervalCarrier

section UnitIntervalOrderedGroup

universe u

namespace UnitIntervalPseudoMV

variable {G : Type u} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] {u : G}

/-- Distributive lattice structure on `UnitIntervalPseudoMV G u` induced by Birkhoff's theorem. -/
instance : DistribLattice (UnitIntervalPseudoMV G u) where
  le_sup_inf x y z :=
    let _ : DistribLattice G := AddGroup.toDistribLattice G
    le_sup_inf (α := G) (x := x.val) (y := y.val) (z := z.val)

/-- Construct the `PseudoMVAlgebra` structure on `UnitIntervalPseudoMV G u` from `hu : 0 ≤ u`. -/
@[instance_reducible]
def instPseudoMVAlgebra (hu : 0 ≤ u) : PseudoMVAlgebra (UnitIntervalPseudoMV G u) :=
  let zeroElt : UnitIntervalPseudoMV G u := ⟨0, le_rfl, hu⟩
  let oneElt : UnitIntervalPseudoMV G u := ⟨u, hu, le_rfl⟩
  let addFn (x y : UnitIntervalPseudoMV G u) : UnitIntervalPseudoMV G u :=
    ⟨(x.val + y.val) ⊓ u, le_inf (add_nonneg x.val_nonneg y.val_nonneg) hu, inf_le_right⟩
  let negLFn (x : UnitIntervalPseudoMV G u) : UnitIntervalPseudoMV G u :=
    ⟨u - x.val, sub_nonneg.mpr x.val_le_unit, sub_le_self u x.val_nonneg⟩
  let negRFn (x : UnitIntervalPseudoMV G u) : UnitIntervalPseudoMV G u :=
    ⟨-x.val + u, by rw [← neg_add_cancel x.val]; exact add_le_add le_rfl x.val_le_unit,
      add_le_of_nonpos_left (neg_nonpos.mpr x.val_nonneg)⟩
  have hmul (a b : G) : -(((u - b) + (u - a)) ⊓ u) + u = (a - u + b) ⊔ 0 := by
    rw [neg_inf, sup_add, neg_add_cancel]; simp [sub_eq_add_neg, add_assoc]
  let addMon : AddMonoid (UnitIntervalPseudoMV G u) :=
    { add := addFn
      zero := zeroElt
      add_assoc x y z := ext <| by
        change (((x.val + y.val) ⊓ u) + z.val) ⊓ u = (x.val + ((y.val + z.val) ⊓ u)) ⊓ u
        rw [inf_add, add_inf, inf_assoc, inf_assoc, add_assoc]
        congr 1
        rw [inf_eq_right.mpr (le_add_of_nonneg_right z.val_nonneg),
          inf_eq_right.mpr (le_add_of_nonneg_left x.val_nonneg)]
      zero_add x := ext <| by
        change (0 + x.val) ⊓ u = x.val; rw [zero_add, inf_eq_left.mpr x.val_le_unit]
      add_zero x := ext <| by
        change (x.val + 0) ⊓ u = x.val; rw [add_zero, inf_eq_left.mpr x.val_le_unit]
      nsmul := @nsmulRec _ ⟨zeroElt⟩ ⟨addFn⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  { toAddMonoid := addMon
    toDistribLattice := inferInstance
    one := oneElt
    bot := zeroElt
    top := oneElt
    le_top x := x.val_le_unit
    bot_le x := x.val_nonneg
    pNegL := negLFn
    pNegR := negRFn
    add_one x := ext <| inf_eq_right.mpr (le_add_of_nonneg_left x.val_nonneg)
    one_add x := ext <| inf_eq_right.mpr (le_add_of_nonneg_right x.val_nonneg)
    pNegL_one := ext (sub_self u)
    pNegR_one := ext (neg_add_cancel u)
    pNegR_pNegL_add x y := ext <| by
      change -(((u - x.val) + (u - y.val)) ⊓ u) + u = u - (((-x.val + u) + (-y.val + u)) ⊓ u)
      rw [neg_inf, sup_add, neg_add_cancel, sub_inf, sub_self]
      simp [sub_eq_add_neg, add_assoc]
    lukasiewicz_sup_comm x y := ext <| by
      change (x.val + (-(((u - y.val) + (u - (-x.val + u))) ⊓ u) + u)) ⊓ u =
        (y.val + (-(((u - x.val) + (u - (-y.val + u))) ⊓ u) + u)) ⊓ u
      rw [hmul, hmul,
        show -x.val + u - u + y.val = -x.val + y.val by simp [sub_eq_add_neg, add_assoc],
        show -y.val + u - u + x.val = -y.val + x.val by simp [sub_eq_add_neg, add_assoc],
        add_sup, add_sup, add_zero, add_zero, add_neg_cancel_left, add_neg_cancel_left, sup_comm]
    lukasiewicz_sup_bridge x y := ext <| by
      change (x.val + (-(((u - y.val) + (u - (-x.val + u))) ⊓ u) + u)) ⊓ u =
        ((-(((u - (u - y.val)) + (u - x.val)) ⊓ u) + u) + y.val) ⊓ u
      rw [hmul (-x.val + u) y.val, hmul x.val (u - y.val),
        show -x.val + u - u + y.val = -x.val + y.val by simp [sub_eq_add_neg, add_assoc],
        show x.val - u + (u - y.val) = x.val - y.val by simp [sub_eq_add_neg, add_assoc],
        add_sup, add_zero, add_neg_cancel_left, sup_add, zero_add, sub_add_cancel, sup_comm]
    lukasiewicz_inf x y := ext <| by
      change -(((u - (((u - x.val) + y.val) ⊓ u)) + (u - x.val)) ⊓ u) + u =
        -(((u - y.val) + (u - ((x.val + (-y.val + u)) ⊓ u))) ⊓ u) + u
      rw [hmul, hmul]
      have h1 : x.val - u + (((u - x.val) + y.val) ⊓ u) = y.val ⊓ x.val := by
        rw [add_inf]; simp [sub_eq_add_neg, add_assoc]
      have h2 : ((x.val + (-y.val + u)) ⊓ u) - u + y.val = x.val ⊓ y.val := by
        rw [inf_sub, inf_add]; simp [sub_eq_add_neg, add_assoc]
      rw [h1, h2, inf_comm]
    pNegR_pNegL x := ext <| by
      change -(u - x.val) + u = x.val; simp [sub_eq_add_neg, add_assoc]
    le_iff_pNegL_add_eq_one x y := by
      rw [le_def, UnitIntervalPseudoMV.ext_iff]
      change x.val ≤ y.val ↔ (u - x.val + y.val) ⊓ u = u
      rw [inf_eq_right]
      constructor <;> intro h
      · calc
          u = u - x.val + x.val := (sub_add_cancel u x.val).symm
          _ ≤ u - x.val + y.val := add_le_add le_rfl h
      · have h' := add_le_add (le_rfl : x.val - u ≤ x.val - u) h
        simpa [sub_eq_add_neg, add_assoc] using h' }

/-- Typeclass-search `PseudoMVAlgebra` instance on `UnitIntervalPseudoMV G u` given
`[Fact (0 ≤ u)]`. -/
instance instPseudoMVAlgebraFact [Fact (0 ≤ u)] : PseudoMVAlgebra (UnitIntervalPseudoMV G u) :=
  instPseudoMVAlgebra Fact.out

end UnitIntervalPseudoMV

end UnitIntervalOrderedGroup

section UnitIntervalAlgebraAPI

universe u

namespace UnitIntervalPseudoMV

variable {G : Type u} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] {u : G}
  [Fact (0 ≤ u)]

/-- Underlying value of `0` in `UnitIntervalPseudoMV G u` is `0`. -/
@[simp, grind =] lemma val_zero : (0 : UnitIntervalPseudoMV G u).val = 0 := rfl

/-- Underlying value of `1` in `UnitIntervalPseudoMV G u` is `u`. -/
@[simp, grind =] lemma val_one : (1 : UnitIntervalPseudoMV G u).val = u := rfl

/-- Underlying value of `⊥` in `UnitIntervalPseudoMV G u` is `0`. -/
@[grind =] lemma val_bot : (⊥ : UnitIntervalPseudoMV G u).val = 0 := rfl

/-- Underlying value of `⊤` in `UnitIntervalPseudoMV G u` is `u`. -/
@[grind =] lemma val_top : (⊤ : UnitIntervalPseudoMV G u).val = u := rfl

/-- Underlying value of truncated addition in `UnitIntervalPseudoMV G u` is
`(x.val + y.val) ⊓ u`. -/
@[simp, grind =]
lemma val_add (x y : UnitIntervalPseudoMV G u) : (x + y).val = (x.val + y.val) ⊓ u := rfl

/-- Underlying value of left negation in `UnitIntervalPseudoMV G u` is `u - x.val`. -/
@[simp, grind =]
lemma val_pNegL (x : UnitIntervalPseudoMV G u) : (pNegL x).val = u - x.val := rfl

/-- Underlying value of right negation in `UnitIntervalPseudoMV G u` is `-x.val + u`. -/
@[simp, grind =]
lemma val_pNegR (x : UnitIntervalPseudoMV G u) : (pNegR x).val = -x.val + u := rfl

/-- Underlying value of strong conjunction in `UnitIntervalPseudoMV G u` is
`(x.val - u + y.val) ⊔ 0`. -/
@[simp, grind =]
lemma val_pMul (x y : UnitIntervalPseudoMV G u) : (pMul x y).val = (x.val - u + y.val) ⊔ 0 := by
  change -(((u - y.val) + (u - x.val)) ⊓ u) + u = (x.val - u + y.val) ⊔ 0
  rw [neg_inf, sup_add, neg_add_cancel]
  simp [sub_eq_add_neg, add_assoc]

/-- Underlying value of left implication in `UnitIntervalPseudoMV G u` is
`(u - x.val + y.val) ⊓ u`. -/
@[simp, grind =]
lemma val_pImpL (x y : UnitIntervalPseudoMV G u) : (pImpL x y).val = (u - x.val + y.val) ⊓ u := rfl

/-- Underlying value of right implication in `UnitIntervalPseudoMV G u` is
`(y.val - x.val + u) ⊓ u`. -/
@[simp, grind =]
lemma val_pImpR (x y : UnitIntervalPseudoMV G u) : (pImpR x y).val = (y.val - x.val + u) ⊓ u := by
  change (y.val + (-x.val + u)) ⊓ u = (y.val - x.val + u) ⊓ u
  simp [sub_eq_add_neg, add_assoc]

/-- Underlying value of truncated natural scalar multiplication in `UnitIntervalPseudoMV G u` is
`(n • x.val) ⊓ u`. -/
@[simp, grind =]
lemma val_nsmul (n : ℕ) (x : UnitIntervalPseudoMV G u) : (n • x).val = (n • x.val) ⊓ u := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul, val_zero, eq_comm]
    exact inf_eq_left.mpr Fact.out
  | succ n ih =>
    rw [succ_nsmul, val_add, ih, inf_add, succ_nsmul, inf_assoc]
    congr 1
    exact inf_eq_right.mpr (le_add_of_nonneg_right x.val_nonneg)

/-- In $\Gamma(G, u)$, partial addition of `x` and `y` is defined if and only if their group sum in
$G$ satisfies $x + y \le u$. -/
theorem isPartialAddDefined_iff_add_le (x y : UnitIntervalPseudoMV G u) :
    IsPartialAddDefined x y ↔ x.val + y.val ≤ u := by
  rw [PseudoMVAlgebra.isPartialAddDefined_iff_le_pNegL, le_def, val_pNegL, le_sub_iff_add_le]

/-- When partial addition of `x` and `y` is defined in $\Gamma(G, u)$, the pseudo MV-sum agrees
with the ambient group sum in $G$. -/
theorem val_add_of_isPartialAddDefined {x y : UnitIntervalPseudoMV G u}
    (h : IsPartialAddDefined x y) : (x + y).val = x.val + y.val :=
  inf_eq_left.mpr ((isPartialAddDefined_iff_add_le x y).mp h)

/-- In $\Gamma(G, u)$, the partial `(n + 1)`-fold multiple is defined if and only if the ambient
group multiple satisfies `(n + 1) • x.val ≤ u`. -/
theorem isPartialNSMulDefined_succ_iff_nsmul_le (n : ℕ) (x : UnitIntervalPseudoMV G u) :
    IsPartialNSMulDefined (n + 1) x ↔ (n + 1) • x.val ≤ u := by
  induction n with
  | zero =>
    rw [one_nsmul]
    exact ⟨fun _ ↦ x.val_le_unit, fun _ ↦ PseudoMVAlgebra.isPartialNSMulDefined_one x⟩
  | succ n ih =>
    rw [PseudoMVAlgebra.isPartialNSMulDefined_succ, ih, isPartialAddDefined_iff_add_le, val_nsmul]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [inf_eq_left.mpr h1, ← succ_nsmul] at h2
      exact h2
    · have h1 : (n + 1) • x.val ≤ u :=
        (le_add_of_nonneg_right x.val_nonneg).trans (by rwa [← succ_nsmul])
      refine ⟨h1, ?_⟩
      rwa [inf_eq_left.mpr h1, ← succ_nsmul]

/-- When `(n + 1)x` is defined in $\Gamma(G, u)$, the pseudo MV-multiple agrees with the ambient
group multiple in $G$. -/
theorem val_nsmul_of_isPartialNSMulDefined {n : ℕ} {x : UnitIntervalPseudoMV G u}
    (h : IsPartialNSMulDefined (n + 1) x) : ((n + 1) • x).val = (n + 1) • x.val := by
  rw [val_nsmul]
  exact inf_eq_left.mpr ((isPartialNSMulDefined_succ_iff_nsmul_le n x).mp h)

/-- Symmetry criterion for $\Gamma(G, u)$: $\Gamma(G, u)$ is symmetric if and only if every
$x \in [0, u]$ commutes with $u$ in $G$ ($x + u = u + x$). -/
theorem isSymmetricPseudoMV_iff_comm_unit :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) ↔
      ∀ x : G, 0 ≤ x → x ≤ u → x + u = u + x := by
  rw [PseudoMVAlgebra.isSymmetricPseudoMV_iff]
  refine ⟨fun h x hx0 hxu ↦ ?_, fun h x ↦ ?_⟩
  · have hx := congr_arg UnitIntervalPseudoMV.val (h ⟨x, hx0, hxu⟩)
    rw [val_pNegL, val_pNegR] at hx
    have hx' : x + (u - x) + x = x + (-x + u) + x := by rw [hx]
    simpa [sub_eq_add_neg, add_assoc] using hx'
  · ext
    rw [val_pNegL, val_pNegR]
    have hc := h x.val x.val_nonneg x.val_le_unit
    calc
      u - x.val = -x.val + (x.val + u) - x.val := by simp [sub_eq_add_neg]
      _ = -x.val + (u + x.val) - x.val := by rw [hc]
      _ = -x.val + u := by simp [sub_eq_add_neg, add_assoc]

end UnitIntervalPseudoMV

end UnitIntervalAlgebraAPI

section NonCommutativeSymmetricWitness

/-- Lexicographic 4-tuple group $\mathbb{Z} \times_{\mathrm{lex}} \mathrm{Heis}(\mathbb{Z})$ with
operation $(a_1, b_1, c_1, d_1) + (a_2, b_2, c_2, d_2) = (a_1 + a_2, b_1 + b_2, c_1 + c_2,
d_1 + d_2 + b_1 c_2)$, providing a linearly ordered non-commutative $\ell$-group whose central
positive element $u = (1, 0, 0, 0)$ yields a *symmetric* yet *non-commutative* pseudo MV-algebra
$\Gamma(\mathrm{HeisenbergLex4}, u)$. -/
structure HeisenbergLex4 : Type where
  /-- Leading central coordinate. -/
  a : ℤ
  /-- First Heisenberg coordinate. -/
  b : ℤ
  /-- Second Heisenberg coordinate. -/
  c : ℤ
  /-- Central commutator coordinate. -/
  d : ℤ

namespace HeisenbergLex4

/-- Extensionality for `HeisenbergLex4`. -/
@[ext]
lemma ext {p q : HeisenbergLex4} (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c)
    (hd : p.d = q.d) : p = q := by
  cases p; cases q; subst ha hb hc hd; rfl

/-- Decidable equality on `HeisenbergLex4`. -/
@[instance_reducible]
def instDecidableEq : DecidableEq HeisenbergLex4 :=
  fun p q ↦ decidable_of_iff (p.a = q.a ∧ p.b = q.b ∧ p.c = q.c ∧ p.d = q.d)
    ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ext ha hb hc hd, fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

attribute [instance] instDecidableEq

/-- Zero element `(0, 0, 0, 0)` of `HeisenbergLex4`. -/
instance : Zero HeisenbergLex4 := ⟨⟨0, 0, 0, 0⟩⟩

/-- Group operation on `HeisenbergLex4`. -/
instance : Add HeisenbergLex4 :=
  ⟨fun p q ↦ ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d + p.b * q.c⟩⟩

/-- Group inverse on `HeisenbergLex4`. -/
instance : Neg HeisenbergLex4 := ⟨fun p ↦ ⟨-p.a, -p.b, -p.c, -p.d + p.b * p.c⟩⟩

/-- Group subtraction on `HeisenbergLex4`. -/
instance : Sub HeisenbergLex4 :=
  ⟨fun p q ↦ ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d + q.b * q.c - p.b * q.c⟩⟩

/-- First coordinate of `0 : HeisenbergLex4` is `0`. -/
@[simp, grind =] lemma zero_a : (0 : HeisenbergLex4).a = 0 := rfl

/-- Second coordinate of `0 : HeisenbergLex4` is `0`. -/
@[simp, grind =] lemma zero_b : (0 : HeisenbergLex4).b = 0 := rfl

/-- Third coordinate of `0 : HeisenbergLex4` is `0`. -/
@[simp, grind =] lemma zero_c : (0 : HeisenbergLex4).c = 0 := rfl

/-- Fourth coordinate of `0 : HeisenbergLex4` is `0`. -/
@[simp, grind =] lemma zero_d : (0 : HeisenbergLex4).d = 0 := rfl

/-- First coordinate of `p + q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma add_a (p q : HeisenbergLex4) : (p + q).a = p.a + q.a := rfl

/-- Second coordinate of `p + q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma add_b (p q : HeisenbergLex4) : (p + q).b = p.b + q.b := rfl

/-- Third coordinate of `p + q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma add_c (p q : HeisenbergLex4) : (p + q).c = p.c + q.c := rfl

/-- Fourth coordinate of `p + q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma add_d (p q : HeisenbergLex4) : (p + q).d = p.d + q.d + p.b * q.c := rfl

/-- First coordinate of `-p` in `HeisenbergLex4`. -/
@[simp, grind =] lemma neg_a (p : HeisenbergLex4) : (-p).a = -p.a := rfl

/-- Second coordinate of `-p` in `HeisenbergLex4`. -/
@[simp, grind =] lemma neg_b (p : HeisenbergLex4) : (-p).b = -p.b := rfl

/-- Third coordinate of `-p` in `HeisenbergLex4`. -/
@[simp, grind =] lemma neg_c (p : HeisenbergLex4) : (-p).c = -p.c := rfl

/-- Fourth coordinate of `-p` in `HeisenbergLex4`. -/
@[simp, grind =] lemma neg_d (p : HeisenbergLex4) : (-p).d = -p.d + p.b * p.c := rfl

/-- First coordinate of `p - q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma sub_a (p q : HeisenbergLex4) : (p - q).a = p.a - q.a := rfl

/-- Second coordinate of `p - q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma sub_b (p q : HeisenbergLex4) : (p - q).b = p.b - q.b := rfl

/-- Third coordinate of `p - q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma sub_c (p q : HeisenbergLex4) : (p - q).c = p.c - q.c := rfl

/-- Fourth coordinate of `p - q` in `HeisenbergLex4`. -/
@[simp, grind =] lemma sub_d (p q : HeisenbergLex4) :
    (p - q).d = p.d - q.d + q.b * q.c - p.b * q.c := rfl

/-- Non-abelian additive group structure on `HeisenbergLex4`. -/
instance : AddGroup HeisenbergLex4 where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg p q := by ext <;> simp <;> ring
  add_assoc p q r := by ext <;> simp <;> ring
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  neg_add_cancel p := by ext <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

/-- Strict lexicographic order on `HeisenbergLex4`. -/
instance : LE HeisenbergLex4 where
  le p q :=
    p.a < q.a ∨ (p.a = q.a ∧ (p.b < q.b ∨ (p.b = q.b ∧ (p.c < q.c ∨ (p.c = q.c ∧ p.d ≤ q.d)))))

/-- Definitional characterization of the lexicographic order on `HeisenbergLex4`. -/
@[grind =]
lemma le_def (p q : HeisenbergLex4) :
    p ≤ q ↔ p.a < q.a ∨
      (p.a = q.a ∧ (p.b < q.b ∨ (p.b = q.b ∧ (p.c < q.c ∨ (p.c = q.c ∧ p.d ≤ q.d))))) := Iff.rfl

/-- Strict lexicographic linear order on `HeisenbergLex4`. -/
instance : LinearOrder HeisenbergLex4 where
  le_refl p := Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
  le_trans p q r hpq hqr := by rw [le_def] at hpq hqr ⊢; omega
  le_antisymm p q hpq hqp := by rw [le_def] at hpq hqp; ext <;> omega
  le_total p q := by rw [le_def, le_def]; omega
  toDecidableLE p q := decidable_of_iff _ (le_def p q).symm
  toDecidableEq := inferInstance

private lemma add_le_add_aux {p₁ p₂ q₁ q₂ : HeisenbergLex4} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    p₁ + q₁ ≤ p₂ + q₂ := by
  rw [le_def] at hp hq ⊢
  dsimp only [add_a, add_b, add_c, add_d]
  have hbc (hb : p₁.b = p₂.b) (hc : q₁.c = q₂.c) : p₁.b * q₁.c = p₂.b * q₂.c := by rw [hb, hc]
  omega

/-- Left translation invariance of the lexicographic order on `HeisenbergLex4`. -/
instance : AddLeftMono HeisenbergLex4 where
  elim p _ _ hqr := add_le_add_aux (le_refl p) hqr

/-- Right translation invariance of the lexicographic order on `HeisenbergLex4`. -/
instance : AddRightMono HeisenbergLex4 where
  elim p _ _ hqr := add_le_add_aux hqr (le_refl p)

/-- Canonical central positive unit $u = (1, 0, 0, 0)$ in `HeisenbergLex4`. -/
def unit : HeisenbergLex4 := ⟨1, 0, 0, 0⟩

/-- First coordinate of `HeisenbergLex4.unit` is `1`. -/
@[simp, grind =] lemma unit_a : unit.a = 1 := rfl

/-- Second coordinate of `HeisenbergLex4.unit` is `0`. -/
@[simp, grind =] lemma unit_b : unit.b = 0 := rfl

/-- Third coordinate of `HeisenbergLex4.unit` is `0`. -/
@[simp, grind =] lemma unit_c : unit.c = 0 := rfl

/-- Fourth coordinate of `HeisenbergLex4.unit` is `0`. -/
@[simp, grind =] lemma unit_d : unit.d = 0 := rfl

/-- Definitional formula for `HeisenbergLex4.unit`. -/
lemma unit_def : HeisenbergLex4.unit = ⟨1, 0, 0, 0⟩ := rfl

/-- Nonnegativity fact `0 ≤ unit` in `HeisenbergLex4`. -/
instance fact_unit_nonneg : Fact ((0 : HeisenbergLex4) ≤ unit) :=
  ⟨Or.inl (by decide)⟩

/-- $\Gamma(\mathrm{HeisenbergLex4}, u)$ is a symmetric pseudo MV-algebra. -/
theorem isSymmetricPseudoMV_unitInterval :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV HeisenbergLex4 unit) := by
  rw [UnitIntervalPseudoMV.isSymmetricPseudoMV_iff_comm_unit]
  intro x _ _
  ext <;> simp; omega

/-- Addition `⊕` on $\Gamma(\mathrm{HeisenbergLex4}, u)$ is NOT commutative, showing that symmetry
($x^- = x^\sim$) strictly generalizes commutativity. -/
theorem not_add_comm_unitInterval :
    ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4 unit, x + y = y + x := by
  intro hcomm
  let x : UnitIntervalPseudoMV HeisenbergLex4 unit :=
    ⟨⟨0, 1, 0, 0⟩, Or.inr ⟨rfl, Or.inl (by decide)⟩, Or.inl (by decide)⟩
  let y : UnitIntervalPseudoMV HeisenbergLex4 unit :=
    ⟨⟨0, 0, 1, 0⟩, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩, Or.inl (by decide)⟩
  have hxy := congr_arg (fun z ↦ z.val.d) (hcomm x y)
  have hsum1 : ((⟨0, 1, 0, 0⟩ : HeisenbergLex4) + ⟨0, 0, 1, 0⟩) ≤ unit := Or.inl (by decide)
  have hsum2 : ((⟨0, 0, 1, 0⟩ : HeisenbergLex4) + ⟨0, 1, 0, 0⟩) ≤ unit := Or.inl (by decide)
  rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_add,
    inf_eq_left.mpr hsum1, inf_eq_left.mpr hsum2] at hxy
  exact absurd hxy (by decide)

end HeisenbergLex4

end NonCommutativeSymmetricWitness

section BridgesAndOpposite

/-- Every commutative `MVAlgebra A` carries a canonical symmetric `PseudoMVAlgebra A` structure
with `pNegL = mvNeg`, `pNegR = mvNeg`, `0 = mvZero`, `1 = mvOne`, and `+ = mvAdd`. -/
@[instance_reducible]
def MVAlgebra.toPseudoMVAlgebra (A : Type*) [MVAlgebra A] : PseudoMVAlgebra A :=
  let addMon : AddMonoid A :=
    { add := MVAlgebra.mvAdd
      zero := MVAlgebra.mvZero
      add_assoc := MVAlgebra.mvAdd_assoc
      zero_add := MVAlgebra.zero_mvAdd
      add_zero := MVAlgebra.mvAdd_zero
      nsmul := @nsmulRec A ⟨MVAlgebra.mvZero⟩ ⟨MVAlgebra.mvAdd⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  let oneInst : One A := ⟨MVAlgebra.mvOne⟩
  @PseudoMVAlgebra.ofMinimalAxioms A addMon oneInst MVAlgebra.mvNeg MVAlgebra.mvNeg
    MVAlgebra.mvAdd_one MVAlgebra.mvOne_mvAdd MVAlgebra.mvNeg_one MVAlgebra.mvNeg_one
    (fun _ _ ↦ rfl)
    (fun x y ↦ by
      change MVAlgebra.mvAdd x (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y)
          (MVAlgebra.mvNeg (MVAlgebra.mvNeg x)))) =
        MVAlgebra.mvAdd y (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x)
          (MVAlgebra.mvNeg (MVAlgebra.mvNeg y))))
      rw [MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg, MVAlgebra.mvAdd_comm x _,
        MVAlgebra.mvAdd_comm y _, MVAlgebra.lukasiewicz y x])
    (fun x y ↦ by
      change MVAlgebra.mvAdd x (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y)
          (MVAlgebra.mvNeg (MVAlgebra.mvNeg x)))) =
        MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd
          (MVAlgebra.mvNeg (MVAlgebra.mvNeg y)) (MVAlgebra.mvNeg x))) y
      rw [MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg, MVAlgebra.mvAdd_comm x _,
        MVAlgebra.mvAdd_comm y (MVAlgebra.mvNeg x)]
      exact (MVAlgebra.lukasiewicz x y).symm)
    (fun x y ↦ by
      change MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd
          (MVAlgebra.mvNeg x) y)) (MVAlgebra.mvNeg x)) =
        MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y)
          (MVAlgebra.mvNeg (MVAlgebra.mvAdd x (MVAlgebra.mvNeg y))))
      congr 1
      have hl := MVAlgebra.lukasiewicz (MVAlgebra.mvNeg x) (MVAlgebra.mvNeg y)
      rw [MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg] at hl
      rw [MVAlgebra.mvAdd_comm (MVAlgebra.mvNeg y) _, MVAlgebra.mvAdd_comm x (MVAlgebra.mvNeg y),
        MVAlgebra.mvAdd_comm (MVAlgebra.mvNeg x) y, MVAlgebra.mvAdd_comm (MVAlgebra.mvNeg y) x]
      exact hl.symm)
    MVAlgebra.mvNeg_neg

/-- Conversely, any `PseudoMVAlgebra M` whose addition `⊕` is commutative forms a Chang
`MVAlgebra M` with `mvAdd := (· + ·)`, `mvNeg := pNegL`, and `mvZero := 0`. -/
@[instance_reducible]
def PseudoMVAlgebra.toMVAlgebraOfAddComm (M : Type*) [PseudoMVAlgebra M]
    (hcomm : ∀ x y : M, x + y = y + x) : MVAlgebra M :=
  have hsym : ∀ x : M, pNegL x = pNegR x := PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm hcomm
  { mvAdd := (· + ·)
    mvNeg := pNegL
    mvZero := 0
    mvAdd_assoc := add_assoc
    mvAdd_comm := hcomm
    mvAdd_zero := add_zero
    mvNeg_neg x := by rw [hsym x, PseudoMVAlgebra.pNegL_pNegR_eq]
    mvAdd_neg_zero x := by rw [PseudoMVAlgebra.pNegL_zero, PseudoMVAlgebra.add_one_eq_one]
    lukasiewicz x y := by
      have h1 := PseudoMVAlgebra.pMul_pNegL_add_comm x y
      rw [PseudoMVAlgebra.pMul_def, PseudoMVAlgebra.pMul_def, hsym (pNegL y), hsym (pNegL x),
        PseudoMVAlgebra.pNegR_pNegL_eq, PseudoMVAlgebra.pNegR_pNegL_eq, ← hsym (y + pNegL x),
        ← hsym (x + pNegL y), hcomm y (pNegL x), hcomm x (pNegL y)] at h1
      exact h1 }

/-- Canonical `MVAlgebra` structure on any `BooleanAlgebra B` (`mvAdd := (· ⊔ ·)`,
`mvNeg := (·ᶜ)`, `mvZero := ⊥`). -/
@[instance_reducible]
def BooleanAlgebra.toMVAlgebra (B : Type*) [BooleanAlgebra B] : MVAlgebra B where
  mvAdd := (· ⊔ ·)
  mvNeg := (·ᶜ)
  mvZero := ⊥
  mvAdd_assoc := sup_assoc
  mvAdd_comm := sup_comm
  mvAdd_zero := sup_bot_eq
  mvNeg_neg := compl_compl
  mvAdd_neg_zero x := by rw [compl_bot, sup_top_eq]
  lukasiewicz x y := by
    have h (a b : B) : (aᶜ ⊔ b)ᶜ ⊔ b = a ⊔ b := by
      rw [compl_sup, compl_compl, sup_inf_right, compl_sup_eq_top, inf_top_eq]
    rw [h x y, h y x, sup_comm]

/-- Canonical `PseudoMVAlgebra` structure on any `BooleanAlgebra B` (`x ⊕ y := x ⊔ y`,
`pNegL x = pNegR x := xᶜ`, `0 := ⊥`, `1 := ⊤`), sharing `DistribLattice B` and `BoundedOrder B`
definitionally (`rfl`). -/
@[instance_reducible]
def BooleanAlgebra.toPseudoMVAlgebra (B : Type*) [BooleanAlgebra B] : PseudoMVAlgebra B :=
  let addMon : AddMonoid B :=
    { add := (· ⊔ ·)
      zero := ⊥
      add_assoc := sup_assoc
      zero_add := bot_sup_eq
      add_zero := sup_bot_eq
      nsmul := @nsmulRec B ⟨⊥⟩ ⟨(· ⊔ ·)⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  { toAddMonoid := addMon
    toDistribLattice := inferInstance
    toBoundedOrder := inferInstance
    one := ⊤
    pNegL := (·ᶜ)
    pNegR := (·ᶜ)
    add_one := sup_top_eq
    one_add := top_sup_eq
    pNegL_one := compl_top
    pNegR_one := compl_top
    pNegR_pNegL_add _ _ := rfl
    lukasiewicz_sup_comm x y := by
      change x ⊔ (yᶜ ⊔ xᶜᶜ)ᶜ = y ⊔ (xᶜ ⊔ yᶜᶜ)ᶜ
      have h (a b : B) : a ⊔ (bᶜ ⊔ aᶜᶜ)ᶜ = a ⊔ b := by
        rw [compl_sup, compl_compl, compl_compl, sup_inf_left, sup_compl_eq_top, inf_top_eq]
      rw [h x y, h y x, sup_comm]
    lukasiewicz_sup_bridge x y := by
      change x ⊔ (yᶜ ⊔ xᶜᶜ)ᶜ = (yᶜᶜ ⊔ xᶜ)ᶜ ⊔ y
      have h1 : x ⊔ (yᶜ ⊔ xᶜᶜ)ᶜ = x ⊔ y := by
        rw [compl_sup, compl_compl, compl_compl, sup_inf_left, sup_compl_eq_top, inf_top_eq]
      have h2 : (yᶜᶜ ⊔ xᶜ)ᶜ ⊔ y = x ⊔ y := by
        rw [compl_sup, compl_compl, compl_compl, sup_inf_right, compl_sup_eq_top, top_inf_eq,
          sup_comm]
      rw [h1, h2]
    lukasiewicz_inf x y := by
      change ((xᶜ ⊔ y)ᶜ ⊔ xᶜ)ᶜ = (yᶜ ⊔ (x ⊔ yᶜ)ᶜ)ᶜ
      congr 1
      rw [compl_sup, compl_compl, sup_inf_right, sup_compl_eq_top, top_inf_eq,
        compl_sup, compl_compl, sup_inf_left, compl_sup_eq_top, inf_top_eq, sup_comm]
    pNegR_pNegL := compl_compl
    bot_eq_zero' := rfl
    top_eq_one' := rfl
    le_iff_pNegL_add_eq_one x y := by
      change x ≤ y ↔ xᶜ ⊔ y = ⊤
      rw [sup_comm, ← himp_eq, himp_eq_top_iff] }

namespace AddOpposite

/-- Dual (additive-opposite) pseudo MV-algebra on `Mᵃᵒᵖ`: reversing the order of addition
($x \oplus^{\mathrm{op}} y = y \oplus x$) and swapping the two negations
($x^{-,\mathrm{op}} = x^\sim$, $x^{\sim,\mathrm{op}} = x^-$) yields a `PseudoMVAlgebra Mᵃᵒᵖ`
with the same underlying bounded distributive lattice. -/
instance instPseudoMVAlgebra {M : Type*} [PseudoMVAlgebra M] :
    PseudoMVAlgebra Mᵃᵒᵖ where
  le x y := x.unop ≤ y.unop
  le_refl x := le_refl x.unop
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := AddOpposite.unop_injective (le_antisymm h1 h2)
  sup x y := AddOpposite.op (x.unop ⊔ y.unop)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := AddOpposite.op (x.unop ⊓ y.unop)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf x y z := le_sup_inf (x := x.unop) (y := y.unop) (z := z.unop)
  one := AddOpposite.op 1
  bot := AddOpposite.op 0
  top := AddOpposite.op 1
  le_top x := PseudoMVAlgebra.le_one x.unop
  bot_le x := PseudoMVAlgebra.zero_le x.unop
  pNegL x := AddOpposite.op (pNegR x.unop)
  pNegR x := AddOpposite.op (pNegL x.unop)
  add_one x := AddOpposite.unop_injective (PseudoMVAlgebra.one_add_eq_one x.unop)
  one_add x := AddOpposite.unop_injective (PseudoMVAlgebra.add_one_eq_one x.unop)
  pNegL_one := AddOpposite.unop_injective PseudoMVAlgebra.pNegR_one_eq_zero
  pNegR_one := AddOpposite.unop_injective PseudoMVAlgebra.pNegL_one_eq_zero
  pNegR_pNegL_add x y := AddOpposite.unop_injective
    (PseudoMVAlgebra.pNegR_pNegL_add y.unop x.unop).symm
  lukasiewicz_sup_comm x y := AddOpposite.unop_injective <| by
    simp only [AddOpposite.unop_add, AddOpposite.unop_op]
    rw [← PseudoMVAlgebra.pMul_eq_pNegL_add_pNegR, ← PseudoMVAlgebra.pMul_eq_pNegL_add_pNegR]
    exact PseudoMVAlgebra.pMul_pNegL_add_comm y.unop x.unop
  lukasiewicz_sup_bridge x y := AddOpposite.unop_injective <| by
    simp only [AddOpposite.unop_add, AddOpposite.unop_op]
    rw [← PseudoMVAlgebra.pMul_eq_pNegL_add_pNegR, ← PseudoMVAlgebra.pMul_eq_pNegL_add_pNegR]
    exact (PseudoMVAlgebra.add_pMul_pNegR_eq_pMul_pNegL_add y.unop x.unop).symm
  lukasiewicz_inf x y := AddOpposite.unop_injective <| by
    simp only [AddOpposite.unop_add, AddOpposite.unop_op]
    rw [← PseudoMVAlgebra.pMul_eq_pNegL_add_pNegR, ← PseudoMVAlgebra.pMul_eq_pNegL_add_pNegR]
    exact (PseudoMVAlgebra.pMul_pNegL_add_eq_add_pNegR_pMul y.unop x.unop).symm
  pNegR_pNegL x := AddOpposite.unop_injective (PseudoMVAlgebra.pNegL_pNegR_eq x.unop)
  le_iff_pNegL_add_eq_one x y := by
    change x.unop ≤ y.unop ↔ AddOpposite.op (y.unop + pNegR x.unop) = AddOpposite.op 1
    rw [AddOpposite.op_inj]
    exact PseudoMVAlgebra.le_iff_add_pNegR_eq_one x.unop y.unop

end AddOpposite

/-- Under `MVAlgebra.toPseudoMVAlgebra A`, left negation coincides with `MVAlgebra.mvNeg`. -/
theorem MVAlgebra.pNegL_toPseudoMVAlgebra {A : Type*} [MVAlgebra A] (x : A) :
    @PseudoMVAlgebra.pNegL A (MVAlgebra.toPseudoMVAlgebra A) x = MVAlgebra.mvNeg x := rfl

/-- Under `MVAlgebra.toPseudoMVAlgebra A`, right negation coincides with `MVAlgebra.mvNeg`. -/
theorem MVAlgebra.pNegR_toPseudoMVAlgebra {A : Type*} [MVAlgebra A] (x : A) :
    @PseudoMVAlgebra.pNegR A (MVAlgebra.toPseudoMVAlgebra A) x = MVAlgebra.mvNeg x := rfl

/-- Every Chang `MVAlgebra A` is symmetric when viewed as a `PseudoMVAlgebra`. -/
theorem MVAlgebra.isSymmetricPseudoMV (A : Type*) [MVAlgebra A] :
    @IsSymmetricPseudoMV A (MVAlgebra.toPseudoMVAlgebra A) := fun _ ↦ rfl

/-- Under `MVAlgebra.toPseudoMVAlgebra A`, strong conjunction `pMul` coincides with Łukasiewicz
conjunction `mvMul`. -/
theorem MVAlgebra.pMul_toPseudoMVAlgebra {A : Type*} [MVAlgebra A] (x y : A) :
    @pMul A (MVAlgebra.toPseudoMVAlgebra A) x y = MVAlgebra.mvMul x y := by
  change MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) (MVAlgebra.mvNeg x)) =
    MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) (MVAlgebra.mvNeg y))
  rw [MVAlgebra.mvAdd_comm]

/-- Under `BooleanAlgebra.toPseudoMVAlgebra B`, strong conjunction `pMul` coincides with Boolean
meet `⊓`. -/
theorem BooleanAlgebra.pMul_toPseudoMVAlgebra {B : Type*} [BooleanAlgebra B] (x y : B) :
    @pMul B (BooleanAlgebra.toPseudoMVAlgebra B) x y = x ⊓ y := by
  change (yᶜ ⊔ xᶜ)ᶜ = x ⊓ y
  rw [compl_sup, compl_compl, compl_compl, inf_comm]

/-- Every `BooleanAlgebra B` is a symmetric pseudo MV-algebra under
`BooleanAlgebra.toPseudoMVAlgebra B`. -/
theorem BooleanAlgebra.isSymmetricPseudoMV (B : Type*) [BooleanAlgebra B] :
    @IsSymmetricPseudoMV B (BooleanAlgebra.toPseudoMVAlgebra B) := fun _ ↦ rfl

/-- Unwrapping left negation in `Mᵃᵒᵖ` yields right negation in `M`. -/
@[simp, grind =] lemma AddOpposite.unop_pNegL {M : Type*} [PseudoMVAlgebra M] (x : Mᵃᵒᵖ) :
    (pNegL x).unop = pNegR x.unop := rfl

/-- Unwrapping right negation in `Mᵃᵒᵖ` yields left negation in `M`. -/
@[simp, grind =] lemma AddOpposite.unop_pNegR {M : Type*} [PseudoMVAlgebra M] (x : Mᵃᵒᵖ) :
    (pNegR x).unop = pNegL x.unop := rfl

/-- Embedding left negation into `Mᵃᵒᵖ` yields right negation of the embedded element. -/
@[simp, grind =] lemma AddOpposite.op_pNegL {M : Type*} [PseudoMVAlgebra M] (x : M) :
    AddOpposite.op (pNegL x) = pNegR (AddOpposite.op x) := rfl

/-- Embedding right negation into `Mᵃᵒᵖ` yields left negation of the embedded element. -/
@[simp, grind =] lemma AddOpposite.op_pNegR {M : Type*} [PseudoMVAlgebra M] (x : M) :
    AddOpposite.op (pNegR x) = pNegL (AddOpposite.op x) := rfl

/-- In the additive-opposite pseudo MV-algebra `Mᵃᵒᵖ`, strong conjunction reverses operands:
`(pMul x y).unop = pMul y.unop x.unop`. -/
@[simp, grind =]
theorem AddOpposite.unop_pMul {M : Type*} [PseudoMVAlgebra M] (x y : Mᵃᵒᵖ) :
    (pMul x y).unop = pMul y.unop x.unop :=
  (PseudoMVAlgebra.pMul_eq_pNegL_add_pNegR y.unop x.unop).symm

/-- Embedding strong conjunction into `Mᵃᵒᵖ` reverses the operands. -/
@[simp, grind =] lemma AddOpposite.op_pMul {M : Type*} [PseudoMVAlgebra M] (x y : M) :
    AddOpposite.op (pMul x y) = pMul (AddOpposite.op y) (AddOpposite.op x) :=
  AddOpposite.unop_injective (AddOpposite.unop_pMul _ _).symm

/-- Unwrapping a join in `Mᵃᵒᵖ` yields the join in `M`. -/
@[simp, grind =]
lemma PseudoMVAlgebra.unop_sup {M : Type*} [PseudoMVAlgebra M] (x y : Mᵃᵒᵖ) :
    (x ⊔ y).unop = x.unop ⊔ y.unop := rfl

/-- Unwrapping a meet in `Mᵃᵒᵖ` yields the meet in `M`. -/
@[simp, grind =]
lemma PseudoMVAlgebra.unop_inf {M : Type*} [PseudoMVAlgebra M] (x y : Mᵃᵒᵖ) :
    (x ⊓ y).unop = x.unop ⊓ y.unop := rfl

/-- Order comparison on `Mᵃᵒᵖ` agrees with order comparison on `M`. -/
@[grind =]
lemma PseudoMVAlgebra.unop_le_unop {M : Type*} [PseudoMVAlgebra M] {x y : Mᵃᵒᵖ} :
    x.unop ≤ y.unop ↔ x ≤ y := Iff.rfl

end BridgesAndOpposite

section BooleanSkeleton

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- An element `e : M` of a pseudo MV-algebra is *Boolean* (or an *idempotent*) if `e + e = e`.
The set of Boolean elements forms the *Boolean skeleton* (or Boolean center) $\mathcal{B}(M)$. -/
def IsBooleanElement (e : M) : Prop :=
  e + e = e

/-- Definitional `@[simp, grind =]` characterization of `IsBooleanElement`. -/
@[simp, grind =]
theorem isBooleanElement_iff (e : M) : IsBooleanElement e ↔ e + e = e := Iff.rfl

/-- `0` is a Boolean element in every pseudo MV-algebra. -/
theorem isBooleanElement_zero : IsBooleanElement (0 : M) := add_zero 0

/-- `1` is a Boolean element in every pseudo MV-algebra. -/
theorem isBooleanElement_one : IsBooleanElement (1 : M) := add_one_eq_one 1

/-- Negative witness: `PseudoMVAlgebra.ThreeChain.half` is NOT a Boolean element. -/
theorem not_isBooleanElement_threeChain_half : ¬ IsBooleanElement ThreeChain.half := by
  rw [isBooleanElement_iff, ThreeChain.half_add_half]; exact nofun

/-- Left and right negations coincide on every Boolean element (`e^- = e^~`). -/
theorem IsBooleanElement.pNegL_eq_pNegR {e : M} (he : IsBooleanElement e) : pNegL e = pNegR e := by
  have h1 : e ⊓ pNegL e = 0 := by rw [inf_eq_add_pNegR_pMul, pNegR_pNegL_eq, he, pMul_pNegL_self]
  have h2 : pNegR e ⊓ e = 0 := by rw [inf_eq_pMul_pNegL_add, pNegL_pNegR_eq, he, pNegR_pMul_self]
  refine le_antisymm ?_ ?_
  · rw [le_iff_add_pNegR_eq_one, pNegR_pNegL_eq, add_comm_of_inf_eq_zero h2, add_pNegR_self]
  · rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, pNegL_pNegR_eq, add_comm_of_inf_eq_zero h1,
      pNegL_add_self]

/-- Left complementation `e ⊓ e^- = 0` characterizes Boolean elements
(`e + e = e ↔ e ⊓ e^- = 0`). -/
theorem isBooleanElement_iff_inf_pNegL_eq_zero (e : M) :
    IsBooleanElement e ↔ e ⊓ pNegL e = 0 := by
  refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
  · rw [inf_eq_add_pNegR_pMul, pNegR_pNegL_eq, he, pMul_pNegL_self]
  · rw [isBooleanElement_iff]
    refine le_antisymm ?_ (le_add_right e e)
    rw [inf_eq_add_pNegR_pMul, pNegR_pNegL_eq, pMul_eq_zero_iff_le_pNegR, pNegR_pNegL_eq] at h
    exact h

/-- Right complementation `e ⊓ e^~ = 0` characterizes Boolean elements
(`e + e = e ↔ e ⊓ e^~ = 0`). -/
theorem isBooleanElement_iff_inf_pNegR_eq_zero (e : M) :
    IsBooleanElement e ↔ e ⊓ pNegR e = 0 := by
  refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
  · have h' : pNegR e ⊓ e = 0 := by
      rw [inf_eq_pMul_pNegL_add, pNegL_pNegR_eq, he, pNegR_pMul_self]
    rwa [inf_comm] at h'
  · rw [isBooleanElement_iff]
    refine le_antisymm ?_ (le_add_right e e)
    rw [inf_comm, inf_eq_pMul_pNegL_add, pNegL_pNegR_eq, pMul_eq_zero_iff_le_pNegL,
      pNegL_pNegR_eq] at h
    exact h

/-- Left negation preserves `IsBooleanElement`. -/
theorem IsBooleanElement.pNegL {e : M} (he : IsBooleanElement e) :
    IsBooleanElement (PseudoMVAlgebra.pNegL e) := by
  rw [isBooleanElement_iff_inf_pNegR_eq_zero, pNegR_pNegL_eq, inf_comm]
  exact (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he

/-- Right negation preserves `IsBooleanElement`. -/
theorem IsBooleanElement.pNegR {e : M} (he : IsBooleanElement e) :
    IsBooleanElement (PseudoMVAlgebra.pNegR e) :=
  he.pNegL_eq_pNegR ▸ he.pNegL

/-- Multiplicative idempotence `pMul e e = e` characterizes Boolean elements
(`IsBooleanElement e ↔ pMul e e = e`). -/
theorem isBooleanElement_iff_pMul_self (e : M) :
    IsBooleanElement e ↔ pMul e e = e := by
  refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
  · have hn : pNegL e + pNegL e = pNegL e := he.pNegL
    rw [pMul_def, hn, pNegR_pNegL_eq]
  · have hn : IsBooleanElement (pNegR e) := by
      rw [isBooleanElement_iff, ← pNegR_pMul, h]
    have hnn := hn.pNegL
    rwa [pNegL_pNegR_eq] at hnn

/-- Left join complementation `e ⊔ e^- = 1` characterizes Boolean elements. -/
theorem isBooleanElement_iff_sup_pNegL_eq_one (e : M) :
    IsBooleanElement e ↔ e ⊔ pNegL e = 1 := by
  rw [← pNegR_eq_zero_iff, pNegR_sup, pNegR_pNegL_eq, inf_comm,
    ← isBooleanElement_iff_inf_pNegR_eq_zero]

/-- Right join complementation `e ⊔ e^~ = 1` characterizes Boolean elements. -/
theorem isBooleanElement_iff_sup_pNegR_eq_one (e : M) :
    IsBooleanElement e ↔ e ⊔ pNegR e = 1 := by
  rw [← pNegL_eq_zero_iff, pNegL_sup, pNegL_pNegR_eq, inf_comm,
    ← isBooleanElement_iff_inf_pNegL_eq_zero]

/-- Six-way equivalence characterizing Boolean elements $e \in \mathcal{B}(M)$: additive
idempotence $e \oplus e = e$, multiplicative idempotence $e \odot e = e$, left and right meet
disjointness $e \sqcap e^- = 0$ and $e \sqcap e^\sim = 0$, and left and right join complementation
$e \sqcup e^- = 1$ and $e \sqcup e^\sim = 1$. -/
theorem isBooleanElement_tfae (e : M) :
    [e + e = e, pMul e e = e, e ⊓ pNegL e = 0, e ⊓ pNegR e = 0,
      e ⊔ pNegL e = 1, e ⊔ pNegR e = 1].TFAE := by
  tfae_have 1 ↔ 2 := isBooleanElement_iff_pMul_self e
  tfae_have 1 ↔ 3 := isBooleanElement_iff_inf_pNegL_eq_zero e
  tfae_have 1 ↔ 4 := isBooleanElement_iff_inf_pNegR_eq_zero e
  tfae_have 1 ↔ 5 := isBooleanElement_iff_sup_pNegL_eq_one e
  tfae_have 1 ↔ 6 := isBooleanElement_iff_sup_pNegR_eq_one e
  tfae_finish

/-- Left join absorption for Boolean elements: if `e` is Boolean, then `e + x = e ⊔ x` for all
`x : M`. -/
theorem IsBooleanElement.add_eq_sup_left {e : M} (he : IsBooleanElement e) (x : M) :
    e + x = e ⊔ x := by
  have he' : e + (e ⊓ x) = e :=
    le_antisymm ((add_mono le_rfl inf_le_left).trans_eq he) (le_add_right e _)
  rw [← inf_add_pMul_pNegR e x, ← add_assoc, he', ← sup_eq_add_pMul_pNegR, inf_add_pMul_pNegR]

/-- Right join absorption for Boolean elements: if `e` is Boolean, then `x + e = x ⊔ e` for all
`x : M`. -/
theorem IsBooleanElement.add_eq_sup_right {e : M} (he : IsBooleanElement e) (x : M) :
    x + e = x ⊔ e := by
  have he' : (e ⊓ x) + e = e :=
    le_antisymm ((add_mono inf_le_left le_rfl).trans_eq he) (le_add_left _ e)
  rw [← pMul_pNegL_add_inf e x, add_assoc, he', ← sup_eq_pMul_pNegL_add, pMul_pNegL_add_inf]

/-- Every Boolean element is central under `⊕`: `e + x = x + e` for all `x : M`. -/
theorem IsBooleanElement.add_comm {e : M} (he : IsBooleanElement e) (x : M) :
    e + x = x + e := by
  rw [he.add_eq_sup_left, he.add_eq_sup_right, sup_comm]

/-- Left meet absorption for Boolean elements: if `e` is Boolean, then `pMul e x = e ⊓ x` for all
`x : M`. -/
theorem IsBooleanElement.pMul_eq_inf_left {e : M} (he : IsBooleanElement e) (x : M) :
    pMul e x = e ⊓ x := by
  rw [← pNegL_inj, pNegL_pMul, pNegL_inf, he.pNegL.add_eq_sup_right, sup_comm]

/-- Right meet absorption for Boolean elements: if `e` is Boolean, then `pMul x e = x ⊓ e` for all
`x : M`. -/
theorem IsBooleanElement.pMul_eq_inf_right {e : M} (he : IsBooleanElement e) (x : M) :
    pMul x e = x ⊓ e := by
  rw [← pNegL_inj, pNegL_pMul, pNegL_inf, he.pNegL.add_eq_sup_left, sup_comm]

/-- Every Boolean element is central under `pMul`: `pMul e x = pMul x e` for all `x : M`. -/
theorem IsBooleanElement.pMul_comm {e : M} (he : IsBooleanElement e) (x : M) :
    pMul e x = pMul x e := by
  rw [he.pMul_eq_inf_left, he.pMul_eq_inf_right, inf_comm]

/-- Closure of `IsBooleanElement` under `⊔` (`(e₁ ⊔ e₂) + (e₁ ⊔ e₂) = e₁ ⊔ e₂`). -/
theorem IsBooleanElement.sup {e₁ e₂ : M} (h₁ : IsBooleanElement e₁) (h₂ : IsBooleanElement e₂) :
    IsBooleanElement (e₁ ⊔ e₂) := by
  rw [isBooleanElement_iff, ← h₁.add_eq_sup_left, add_assoc, ← add_assoc e₂, h₂.add_comm e₁,
    add_assoc, h₂, ← add_assoc, h₁]

/-- Closure of `IsBooleanElement` under `⊓`. -/
theorem IsBooleanElement.inf {e₁ e₂ : M} (h₁ : IsBooleanElement e₁) (h₂ : IsBooleanElement e₂) :
    IsBooleanElement (e₁ ⊓ e₂) := by
  rw [← pNegR_pNegL_eq (e₁ ⊓ e₂), pNegL_inf]
  exact (h₁.pNegL.sup h₂.pNegL).pNegR

/-- Closure of `IsBooleanElement` under `⊕`. -/
theorem IsBooleanElement.add {e₁ e₂ : M} (h₁ : IsBooleanElement e₁) (h₂ : IsBooleanElement e₂) :
    IsBooleanElement (e₁ + e₂) := h₁.add_eq_sup_left e₂ ▸ h₁.sup h₂

/-- Closure of `IsBooleanElement` under `pMul`. -/
theorem IsBooleanElement.pMul {e₁ e₂ : M} (h₁ : IsBooleanElement e₁) (h₂ : IsBooleanElement e₂) :
    IsBooleanElement (PseudoMVAlgebra.pMul e₁ e₂) := h₁.pMul_eq_inf_left e₂ ▸ h₁.inf h₂

variable (M) in
/-- The *Boolean skeleton* (or Boolean center) $\mathcal{B}(M) = \{e \in M \mid e \oplus e = e\}$
of a pseudo MV-algebra `M`. -/
structure BooleanSkeleton where
  /-- Underlying element of `M`. -/
  val : M
  /-- Proof that `val` is Boolean (`val + val = val`). -/
  isBoolean : IsBooleanElement val

namespace BooleanSkeleton

/-- Extensionality for `BooleanSkeleton M`. -/
@[ext]
lemma ext {x y : BooleanSkeleton M} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl

/-- The Boolean skeleton $\mathcal{B}(M)$ of any pseudo MV-algebra is a `BooleanAlgebra` under the
restricted lattice operations and negation $e^- = e^\sim$. -/
instance instBooleanAlgebra : BooleanAlgebra (BooleanSkeleton M) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)
  sup x y := ⟨x.val ⊔ y.val, x.isBoolean.sup y.isBoolean⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, x.isBoolean.inf y.isBoolean⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf x y z := le_sup_inf (x := x.val) (y := y.val) (z := z.val)
  top := ⟨1, isBooleanElement_one⟩
  bot := ⟨0, isBooleanElement_zero⟩
  le_top x := le_one x.val
  bot_le x := zero_le x.val
  compl x := ⟨pNegL x.val, x.isBoolean.pNegL⟩
  sdiff x y := ⟨x.val ⊓ pNegL y.val, x.isBoolean.inf y.isBoolean.pNegL⟩
  himp x y := ⟨pNegL x.val ⊔ y.val, x.isBoolean.pNegL.sup y.isBoolean⟩
  inf_compl_le_bot x := by
    change x.val ⊓ pNegL x.val ≤ 0
    rw [(isBooleanElement_iff_inf_pNegL_eq_zero x.val).mp x.isBoolean]
  top_le_sup_compl x := by
    change 1 ≤ x.val ⊔ pNegL x.val
    rw [(isBooleanElement_iff_sup_pNegL_eq_one x.val).mp x.isBoolean]
  sdiff_eq _ _ := rfl
  himp_eq x y := ext (sup_comm _ _)

/-- Underlying value of `⊥` in `BooleanSkeleton M` is `0`. -/
@[simp, grind =] lemma val_bot : (⊥ : BooleanSkeleton M).val = 0 := rfl

/-- Underlying value of `⊤` in `BooleanSkeleton M` is `1`. -/
@[simp, grind =] lemma val_top : (⊤ : BooleanSkeleton M).val = 1 := rfl

/-- Underlying value of a join in `BooleanSkeleton M`. -/
@[simp, grind =] lemma val_sup (x y : BooleanSkeleton M) : (x ⊔ y).val = x.val ⊔ y.val := rfl

/-- Underlying value of a meet in `BooleanSkeleton M`. -/
@[simp, grind =] lemma val_inf (x y : BooleanSkeleton M) : (x ⊓ y).val = x.val ⊓ y.val := rfl

/-- Underlying value of the Boolean complement in `BooleanSkeleton M` is `pNegL x.val`. -/
@[simp, grind =] lemma val_compl (x : BooleanSkeleton M) : xᶜ.val = pNegL x.val := rfl

end BooleanSkeleton

end PseudoMVAlgebra

export PseudoMVAlgebra (IsBooleanElement BooleanSkeleton)

/-- Every `PseudoMVHomClass` morphism maps Boolean elements to Boolean elements. -/
theorem PseudoMVAlgebra.IsBooleanElement.map {F N : Type*}
    [PseudoMVAlgebra N] [FunLike F M N] [PseudoMVHomClass F M N] {e : M}
    (he : IsBooleanElement e) (f : F) : IsBooleanElement (f e) := by
  rw [PseudoMVAlgebra.isBooleanElement_iff, ← map_add, he]

variable (M) in
/-- The Boolean skeleton $\mathcal{B}(M)$ viewed as a `PseudoMVSubalgebra M`. -/
def PseudoMVSubalgebra.booleanSkeleton : PseudoMVSubalgebra M where
  carrier := {e : M | IsBooleanElement e}
  zero_mem' := PseudoMVAlgebra.isBooleanElement_zero
  add_mem' hx hy := hx.add hy
  pNegL_mem' hx := hx.pNegL
  pNegR_mem' hx := hx.pNegR

/-- An element belongs to `PseudoMVSubalgebra.booleanSkeleton M` if and only if it is Boolean. -/
@[simp, grind =]
theorem PseudoMVSubalgebra.mem_booleanSkeleton {e : M} :
    e ∈ PseudoMVSubalgebra.booleanSkeleton M ↔ IsBooleanElement e := Iff.rfl

variable (M) in
/-- Carrier set of `PseudoMVSubalgebra.booleanSkeleton M` is `{e : M | IsBooleanElement e}`. -/
lemma PseudoMVSubalgebra.booleanSkeleton_def :
    (PseudoMVSubalgebra.booleanSkeleton M : Set M) = {e : M | IsBooleanElement e} := rfl

end BooleanSkeleton
