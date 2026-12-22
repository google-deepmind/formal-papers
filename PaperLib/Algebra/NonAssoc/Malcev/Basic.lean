module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Lie.Basic

/-!
# Malcev Rings, Malcev Algebras, Morphisms, and Lie Bridges

Foundational definitions and basic structural theory of Malcev rings and Malcev algebras over
arbitrary commutative rings without characteristic assumptions:

1. **Jacobian, Sagle defect, Malcev rings, and Malcev algebras**: `malcevJacobian`, `sagleDefect`,
   `SatisfiesSagle`, `MalcevRing`, and `MalcevAlgebra`, generalizing Lie rings and Lie algebras by
   relaxing `J(x, y, z) = 0` to Malcev's degree-four identity
   `J(x, y, ⁅x, z⁆) = ⁅J(x, y, z), x⁆`.
2. **Alternating Jacobian and Lie bridges**: characteristic-free skew-symmetry and cyclic and
   alternating laws for `malcevJacobian`, canonical embeddings `LieRing.toMalcevRing` and
   `LieAlgebra.toMalcevAlgebra`, and the exact criterion
   `MalcevRing.leibniz_lie_iff_malcevJacobian_eq_zero` yielding
   `MalcevRing.toLieRingOfJacobianEqZero`.
3. **Morphisms, equivalences, and bracket ring wrapper**: bundled `R`-linear homomorphisms
   `MalcevHom`, equivalences `MalcevEquiv` (preserving `SatisfiesSagle`), and the non-associative
   bracket ring wrapper `MalcevBracketRing` bridging to `NonUnitalAlgHom` and
   `TauCeti.derivationLieAlgebra`.

## Main declarations

- `malcevJacobian`, `sagleDefect`, `SatisfiesSagle`, `MalcevRing`, `MalcevAlgebra`
- `MalcevRing.lie_skew`, `malcevJacobian_cycle`, `MalcevRing.malcevJacobian_swap_left`,
  `MalcevRing.malcevJacobian_self_left`
- `LieRing.toMalcevRing`, `LieAlgebra.toMalcevAlgebra`,
  `MalcevRing.leibniz_lie_iff_malcevJacobian_eq_zero`, `MalcevRing.toLieRingOfJacobianEqZero`,
  `MalcevAlgebra.toLieAlgebraOfJacobianEqZero`
- `MalcevHom`, `MalcevEquiv`, `MalcevBracketRing`, `MalcevHom.toNonUnitalAlgHom`

## References

* Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, *Kupershmidt operators on
  Hom-Malcev algebras and their deformation*, arXiv:2205.03762 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

universe u v w w₁

/-! ### 1. Jacobian, Sagle defect, Malcev rings and algebras -/

/-- The Jacobian `J(x, y, z) = ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆` on an additive magma
equipped with a binary bracket. -/
def malcevJacobian {M : Type*} [Add M] [Bracket M M] (x y z : M) : M :=
  ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆

/-- Definitional unfolding of `malcevJacobian`. -/
theorem malcevJacobian_def {M : Type*} [Add M] [Bracket M M] :
    malcevJacobian (M := M) = fun x y z ↦ ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ := rfl

/-- Evaluation formula for `malcevJacobian`. -/
theorem malcevJacobian_apply {M : Type*} [Add M] [Bracket M M] (x y z : M) :
    malcevJacobian x y z = ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ := rfl

/-- Cyclic invariance of `malcevJacobian`: `J(y, z, x) = J(x, y, z)`. -/
theorem malcevJacobian_cycle {M : Type*} [AddCommMonoid M] [Bracket M M] (x y z : M) :
    malcevJacobian y z x = malcevJacobian x y z := by simp only [malcevJacobian_apply]; abel

/-- Two-step cyclic invariance of `malcevJacobian`: `J(z, x, y) = J(x, y, z)`. -/
theorem malcevJacobian_cycle_right {M : Type*} [AddCommMonoid M] [Bracket M M] (x y z : M) :
    malcevJacobian z x y = malcevJacobian x y z := (malcevJacobian_cycle z x y).symm

/-- Sagle's four-variable defect
`S(x, y, z, t) = ⁅⁅x, z⁆, ⁅y, t⁆⁆ - (⁅⁅⁅x, y⁆, z⁆, t⁆ + ⁅⁅⁅y, z⁆, t⁆, x⁆ + ⁅⁅⁅z, t⁆, x⁆, y⁆ +
⁅⁅⁅t, x⁆, y⁆, z⁆)` on an additive group equipped with a binary bracket. -/
def sagleDefect {M : Type*} [Add M] [Sub M] [Bracket M M] (x y z t : M) : M :=
  ⁅⁅x, z⁆, ⁅y, t⁆⁆ -
    (⁅⁅⁅x, y⁆, z⁆, t⁆ + ⁅⁅⁅y, z⁆, t⁆, x⁆ + ⁅⁅⁅z, t⁆, x⁆, y⁆ + ⁅⁅⁅t, x⁆, y⁆, z⁆)

/-- Definitional unfolding of `sagleDefect`. -/
theorem sagleDefect_def {M : Type*} [Add M] [Sub M] [Bracket M M] :
    sagleDefect (M := M) = fun x y z t ↦ ⁅⁅x, z⁆, ⁅y, t⁆⁆ -
      (⁅⁅⁅x, y⁆, z⁆, t⁆ + ⁅⁅⁅y, z⁆, t⁆, x⁆ + ⁅⁅⁅z, t⁆, x⁆, y⁆ + ⁅⁅⁅t, x⁆, y⁆, z⁆) := rfl

/-- Evaluation formula for `sagleDefect`. -/
theorem sagleDefect_apply {M : Type*} [Add M] [Sub M] [Bracket M M] (x y z t : M) :
    sagleDefect x y z t = ⁅⁅x, z⁆, ⁅y, t⁆⁆ -
      (⁅⁅⁅x, y⁆, z⁆, t⁆ + ⁅⁅⁅y, z⁆, t⁆, x⁆ + ⁅⁅⁅z, t⁆, x⁆, y⁆ + ⁅⁅⁅t, x⁆, y⁆, z⁆) := rfl

/-- Predicate asserting that `M` satisfies Sagle's four-variable identity `sagleDefect = 0` for all
quadruples of elements. -/
def SatisfiesSagle (M : Type*) [Add M] [Sub M] [Zero M] [Bracket M M] : Prop :=
  ∀ x y z t : M, sagleDefect x y z t = 0

/-- Definitional unfolding of `SatisfiesSagle`. -/
theorem satisfiesSagle_def (M : Type*) [Add M] [Sub M] [Zero M] [Bracket M M] :
    SatisfiesSagle M = ∀ x y z t : M, sagleDefect x y z t = 0 := rfl

/-- Characterization of `SatisfiesSagle M` as pointwise vanishing of `sagleDefect`. -/
@[simp, grind =] theorem satisfiesSagle_iff {M : Type*} [Add M] [Sub M] [Zero M] [Bracket M M] :
    SatisfiesSagle M ↔ ∀ x y z t : M, sagleDefect x y z t = 0 := Iff.rfl

/-- A *Malcev ring* is an additive commutative group equipped with a bi-additive bracket `⁅·, ·⁆`
satisfying `⁅x, x⁆ = 0` and Malcev's identity
`malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆` for all `x, y, z`. -/
class MalcevRing (M : Type*) extends AddCommGroup M, Bracket M M where
  /-- A Malcev ring bracket is additive in its first argument. -/
  protected add_lie : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  /-- A Malcev ring bracket is additive in its second argument. -/
  protected lie_add : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  /-- A Malcev ring bracket vanishes on the diagonal. -/
  protected lie_self : ∀ x : M, ⁅x, x⁆ = 0
  /-- Malcev's degree-four identity `J(x, y, ⁅x, z⁆) = ⁅J(x, y, z), x⁆`. -/
  protected malcev_jacobi : ∀ x y z : M, malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆

/-- A *Malcev algebra* over a commutative ring `R` is a Malcev ring carrying an `R`-module
structure for which the bracket is `R`-bilinear. -/
@[ext] class MalcevAlgebra (R : Type u) (M : Type v) [CommRing R] [MalcevRing M]
    extends Module R M where
  /-- Scalar compatibility of the Malcev bracket in its first argument. -/
  protected smul_lie : ∀ (r : R) (x y : M), ⁅r • x, y⁆ = r • ⁅x, y⁆
  /-- Scalar compatibility of the Malcev bracket in its second argument. -/
  protected lie_smul : ∀ (r : R) (x y : M), ⁅x, r • y⁆ = r • ⁅x, y⁆

attribute [simp] MalcevRing.add_lie MalcevRing.lie_add MalcevRing.lie_self
attribute [simp] MalcevAlgebra.smul_lie MalcevAlgebra.lie_smul

/-! ### 2. Alternating Jacobian and Lie bridges -/

section AnticommutativeBracket

variable {M : Type*} [AddCommGroup M] [Bracket M M]

private lemma zero_lie_of_biadd (h : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆) (x : M) :
    ⁅(0 : M), x⁆ = 0 := add_left_cancel (by rw [← h 0 0 x, zero_add, add_zero])

private lemma lie_zero_of_biadd (h : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) (x : M) :
    ⁅x, (0 : M)⁆ = 0 := add_left_cancel (by rw [← h x 0 0, zero_add, add_zero])

private lemma neg_lie_of_biadd (h : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆) (x y : M) :
    ⁅-x, y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← h (-x) x y, neg_add_cancel, zero_lie_of_biadd h]

private lemma lie_neg_of_biadd (h : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) (x y : M) :
    ⁅x, -y⁆ = -⁅x, y⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← h x (-y) y, neg_add_cancel, lie_zero_of_biadd h]

private lemma sub_lie_of_biadd (h : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆) (x y z : M) :
    ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by rw [sub_eq_add_neg, h, neg_lie_of_biadd h, ← sub_eq_add_neg]

private lemma lie_sub_of_biadd (h : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) (x y z : M) :
    ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by rw [sub_eq_add_neg, h, lie_neg_of_biadd h, ← sub_eq_add_neg]

private lemma lie_skew_of_lie_self (hL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (hR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) (hs : ∀ x : M, ⁅x, x⁆ = 0) (x y : M) :
    ⁅x, y⁆ = -⁅y, x⁆ := by
  refine eq_neg_of_add_eq_zero_left ?_
  have h := hs (x + y); rw [hL, hR, hR, hs, hs, zero_add, add_zero] at h; exact h

end AnticommutativeBracket

namespace MalcevRing

section Basic

variable {M : Type*} [MalcevRing M]

/-- Malcev's identity `J(x, y, ⁅x, z⁆) = ⁅J(x, y, z), x⁆` in any Malcev ring. -/
theorem malcev_jacobi_eq (x y z : M) : malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆ :=
  MalcevRing.malcev_jacobi x y z

/-- Vanishing of the Malcev bracket with `0` on the left. -/
@[simp, grind =] theorem zero_lie (x : M) : ⁅(0 : M), x⁆ = 0 :=
  zero_lie_of_biadd MalcevRing.add_lie x

/-- Vanishing of the Malcev bracket with `0` on the right. -/
@[simp, grind =] theorem lie_zero (x : M) : ⁅x, (0 : M)⁆ = 0 :=
  lie_zero_of_biadd MalcevRing.lie_add x

/-- Compatibility of the Malcev bracket with negation in its first argument. -/
@[simp, grind =] theorem neg_lie (x y : M) : ⁅-x, y⁆ = -⁅x, y⁆ :=
  neg_lie_of_biadd MalcevRing.add_lie x y

/-- Compatibility of the Malcev bracket with negation in its second argument. -/
@[simp, grind =] theorem lie_neg (x y : M) : ⁅x, -y⁆ = -⁅x, y⁆ :=
  lie_neg_of_biadd MalcevRing.lie_add x y

/-- Compatibility of the Malcev bracket with subtraction in its first argument. -/
@[simp, grind =] theorem sub_lie (x y z : M) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ :=
  sub_lie_of_biadd MalcevRing.add_lie x y z

/-- Compatibility of the Malcev bracket with subtraction in its second argument. -/
@[simp, grind =] theorem lie_sub (x y z : M) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ :=
  lie_sub_of_biadd MalcevRing.lie_add x y z

/-- Skew-symmetry `⁅x, y⁆ = -⁅y, x⁆` of the bracket in any Malcev ring. -/
theorem lie_skew (x y : M) : ⁅x, y⁆ = -⁅y, x⁆ :=
  lie_skew_of_lie_self MalcevRing.add_lie MalcevRing.lie_add MalcevRing.lie_self x y

/-- Polarized diagonal identity `⁅x, y⁆ + ⁅y, x⁆ = 0` in any Malcev ring (characteristic-free). -/
theorem lie_add_swap (x y : M) : ⁅x, y⁆ + ⁅y, x⁆ = 0 := by rw [lie_skew x y, neg_add_cancel]

/-- Natural-number scalar compatibility `⁅n • x, y⁆ = n • ⁅x, y⁆` in any Malcev ring. -/
@[simp, grind =] theorem nsmul_lie (n : ℕ) (x y : M) : ⁅n • x, y⁆ = n • ⁅x, y⁆ :=
  AddMonoidHom.map_nsmul ⟨⟨fun a ↦ ⁅a, y⁆, zero_lie y⟩, fun a b ↦ MalcevRing.add_lie a b y⟩ n x

/-- Natural-number scalar compatibility `⁅x, n • y⁆ = n • ⁅x, y⁆` in any Malcev ring. -/
@[simp, grind =] theorem lie_nsmul (n : ℕ) (x y : M) : ⁅x, n • y⁆ = n • ⁅x, y⁆ :=
  AddMonoidHom.map_nsmul ⟨⟨fun b ↦ ⁅x, b⁆, lie_zero x⟩, fun a b ↦ MalcevRing.lie_add x a b⟩ n y

/-- Integer scalar compatibility `⁅a • x, y⁆ = a • ⁅x, y⁆` in any Malcev ring. -/
theorem zsmul_lie (a : ℤ) (x y : M) : ⁅a • x, y⁆ = a • ⁅x, y⁆ :=
  AddMonoidHom.map_zsmul ⟨⟨fun b ↦ ⁅b, y⁆, zero_lie y⟩, fun b c ↦ MalcevRing.add_lie b c y⟩ a x

/-- Integer scalar compatibility `⁅x, a • y⁆ = a • ⁅x, y⁆` in any Malcev ring. -/
theorem lie_zsmul (a : ℤ) (x y : M) : ⁅x, a • y⁆ = a • ⁅x, y⁆ :=
  AddMonoidHom.map_zsmul ⟨⟨fun b ↦ ⁅x, b⁆, lie_zero x⟩, fun b c ↦ MalcevRing.lie_add x b c⟩ a y

/-- Every Malcev ring is canonically a Malcev algebra over `ℤ`. -/
instance instMalcevAlgebraInt : MalcevAlgebra ℤ M where
  smul_lie := zsmul_lie
  lie_smul := lie_zsmul

/-- Additive linearity of `malcevJacobian` in its first argument. -/
theorem malcevJacobian_add_left (x₁ x₂ y z : M) :
    malcevJacobian (x₁ + x₂) y z = malcevJacobian x₁ y z + malcevJacobian x₂ y z := by
  simp only [malcevJacobian_apply, MalcevRing.add_lie, MalcevRing.lie_add]; abel

/-- Additive linearity of `malcevJacobian` in its second argument. -/
theorem malcevJacobian_add_middle (x y₁ y₂ z : M) :
    malcevJacobian x (y₁ + y₂) z = malcevJacobian x y₁ z + malcevJacobian x y₂ z := by
  simp only [malcevJacobian_apply, MalcevRing.add_lie, MalcevRing.lie_add]; abel

/-- Additive linearity of `malcevJacobian` in its third argument. -/
theorem malcevJacobian_add_right (x y z₁ z₂ : M) :
    malcevJacobian x y (z₁ + z₂) = malcevJacobian x y z₁ + malcevJacobian x y z₂ := by
  simp only [malcevJacobian_apply, MalcevRing.add_lie, MalcevRing.lie_add]; abel

/-- Vanishing of `malcevJacobian` when its first argument is `0`. -/
@[simp, grind =] theorem malcevJacobian_zero_left (y z : M) : malcevJacobian (0 : M) y z = 0 := by
  simp [malcevJacobian_apply]

/-- Vanishing of `malcevJacobian` when its second argument is `0`. -/
@[simp, grind =] theorem malcevJacobian_zero_middle (x z : M) :
    malcevJacobian x (0 : M) z = 0 := by simp [malcevJacobian_apply]

/-- Vanishing of `malcevJacobian` when its third argument is `0`. -/
@[simp, grind =] theorem malcevJacobian_zero_right (x y : M) : malcevJacobian x y (0 : M) = 0 := by
  simp [malcevJacobian_apply]

/-- Compatibility of `malcevJacobian` with negation in its first argument. -/
@[simp, grind =] theorem malcevJacobian_neg_left (x y z : M) :
    malcevJacobian (-x) y z = -malcevJacobian x y z := by
  simp only [malcevJacobian_apply, neg_lie, lie_neg]; abel

/-- Compatibility of `malcevJacobian` with negation in its second argument. -/
@[simp, grind =] theorem malcevJacobian_neg_middle (x y z : M) :
    malcevJacobian x (-y) z = -malcevJacobian x y z := by
  simp only [malcevJacobian_apply, neg_lie, lie_neg]; abel

/-- Compatibility of `malcevJacobian` with negation in its third argument. -/
@[simp, grind =] theorem malcevJacobian_neg_right (x y z : M) :
    malcevJacobian x y (-z) = -malcevJacobian x y z := by
  simp only [malcevJacobian_apply, neg_lie, lie_neg]; abel

/-- Swapping the first two arguments of `malcevJacobian` negates it: `J(y, x, z) = -J(x, y, z)`. -/
theorem malcevJacobian_swap_left (x y z : M) : malcevJacobian y x z = -malcevJacobian x y z := by
  simp only [malcevJacobian_apply]
  rw [lie_skew y x, neg_lie, lie_skew x z, neg_lie, lie_skew z y, neg_lie]; abel

/-- Swapping the last two arguments of `malcevJacobian` negates it: `J(x, z, y) = -J(x, y, z)`. -/
theorem malcevJacobian_swap_right (x y z : M) : malcevJacobian x z y = -malcevJacobian x y z :=
  (malcevJacobian_cycle x z y).symm.trans <|
    (malcevJacobian_swap_left y z x).trans (congrArg Neg.neg (malcevJacobian_cycle x y z))

/-- Swapping the outer arguments of `malcevJacobian` negates it: `J(z, y, x) = -J(x, y, z)`. -/
theorem malcevJacobian_swap_outer (x y z : M) : malcevJacobian z y x = -malcevJacobian x y z :=
  (malcevJacobian_cycle_right y x z).trans (malcevJacobian_swap_left x y z)

/-- In any Malcev ring (characteristic-free), `J(x, x, y) = 0`. -/
@[simp, grind =] theorem malcevJacobian_self_left (x y : M) : malcevJacobian x x y = 0 := by
  rw [malcevJacobian_apply, MalcevRing.lie_self, zero_lie, zero_add, lie_skew y x, neg_lie,
    add_neg_cancel]

/-- In any Malcev ring (characteristic-free), `J(x, y, x) = 0`. -/
@[simp, grind =] theorem malcevJacobian_self_outer (x y : M) : malcevJacobian x y x = 0 := by
  rw [malcevJacobian_cycle x x y, malcevJacobian_self_left]

/-- In any Malcev ring (characteristic-free), `J(y, x, x) = 0`. -/
@[simp, grind =] theorem malcevJacobian_self_right (y x : M) : malcevJacobian y x x = 0 := by
  rw [← malcevJacobian_cycle y x x, malcevJacobian_self_left]

end Basic

end MalcevRing

section ScalarJacobian

variable {R : Type u} {M : Type v} [CommRing R] [MalcevRing M] [MalcevAlgebra R M]

/-- `R`-linearity of `malcevJacobian` in its first argument. -/
@[simp, grind =] theorem malcevJacobian_smul_left (r : R) (x y z : M) :
    malcevJacobian (r • x) y z = r • malcevJacobian x y z := by
  simp only [malcevJacobian_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, smul_add]

/-- `R`-linearity of `malcevJacobian` in its second argument. -/
@[simp, grind =] theorem malcevJacobian_smul_middle (r : R) (x y z : M) :
    malcevJacobian x (r • y) z = r • malcevJacobian x y z := by
  simp only [malcevJacobian_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, smul_add]

/-- `R`-linearity of `malcevJacobian` in its third argument. -/
@[simp, grind =] theorem malcevJacobian_smul_right (r : R) (x y z : M) :
    malcevJacobian x y (r • z) = r • malcevJacobian x y z := by
  simp only [malcevJacobian_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, smul_add]

end ScalarJacobian

section LieBridges

/-- In any Lie ring, `malcevJacobian` vanishes identically. -/
@[simp, grind =] theorem LieRing.malcevJacobian_eq_zero {L : Type*} [LieRing L] (x y z : L) :
    malcevJacobian x y z = 0 := by
  rw [malcevJacobian_apply, ← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
  rw [← neg_eq_zero]
  simpa only [neg_add, neg_neg, add_assoc, add_comm, add_left_comm] using lie_jacobi z x y

/-- Every Lie ring is a Malcev ring with definitionally identical additive group and bracket
operations. -/
abbrev LieRing.toMalcevRing (L : Type*) [LieRing L] : MalcevRing L where
  toAddCommGroup := LieRing.toAddCommGroup
  toBracket := LieRing.toBracket
  add_lie := LieRing.add_lie
  lie_add := LieRing.lie_add
  lie_self := LieRing.lie_self
  malcev_jacobi _ _ _ := by
    rw [LieRing.malcevJacobian_eq_zero, LieRing.malcevJacobian_eq_zero, zero_lie]

/-- Every Lie algebra over `R` is a Malcev algebra over `R` with definitionally identical
`R`-module structure (when `L` is equipped with `LieRing.toMalcevRing L`). -/
abbrev LieAlgebra.toMalcevAlgebra (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] : @MalcevAlgebra R L _ (LieRing.toMalcevRing L) :=
  let _ : MalcevRing L := LieRing.toMalcevRing L
  { toModule := LieAlgebra.toModule, smul_lie := smul_lie, lie_smul := LieAlgebra.lie_smul }

/-- In any Malcev ring, the left Leibniz derivation identity holds for all triples if and only if
`malcevJacobian` vanishes identically. -/
theorem MalcevRing.leibniz_lie_iff_malcevJacobian_eq_zero {M : Type*} [MalcevRing M] :
    (∀ x y z : M, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) ↔
      ∀ x y z : M, malcevJacobian x y z = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hzx := h z x y
    rw [MalcevRing.lie_skew z ⁅x, y⁆, MalcevRing.lie_skew x ⁅z, y⁆,
      MalcevRing.lie_skew z y, MalcevRing.neg_lie, neg_neg] at hzx
    have hsum : malcevJacobian x y z = (⁅⁅z, x⁆, y⁆ + ⁅⁅y, z⁆, x⁆) - (-⁅⁅x, y⁆, z⁆) := by
      rw [malcevJacobian_apply]; abel
    rw [hsum, ← hzx, sub_self]
  · have hxyz := h x y z
    rw [malcevJacobian_apply, MalcevRing.lie_skew ⁅y, z⁆ x,
      MalcevRing.lie_skew z x, MalcevRing.neg_lie, MalcevRing.lie_skew ⁅x, z⁆ y, neg_neg] at hxyz
    refine eq_of_sub_eq_zero ?_
    have hsub : ⁅x, ⁅y, z⁆⁆ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) =
        -(⁅⁅x, y⁆, z⁆ + -⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅x, z⁆⁆) := by abel
    rw [hsub, hxyz, neg_zero]

/-- A Malcev ring whose Jacobian vanishes identically is a Lie ring. -/
@[instance_reducible] def MalcevRing.toLieRingOfJacobianEqZero {M : Type*} [MalcevRing M]
    (h : ∀ x y z : M, malcevJacobian x y z = 0) : LieRing M where
  add_lie := MalcevRing.add_lie
  lie_add := MalcevRing.lie_add
  lie_self := MalcevRing.lie_self
  leibniz_lie := MalcevRing.leibniz_lie_iff_malcevJacobian_eq_zero.mpr h

/-- A Malcev `R`-algebra whose Jacobian vanishes identically is a Lie `R`-algebra. -/
@[instance_reducible] def MalcevAlgebra.toLieAlgebraOfJacobianEqZero {R : Type u} {M : Type v}
    [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
    (h : ∀ x y z : M, malcevJacobian x y z = 0) :
    @LieAlgebra R M _ (MalcevRing.toLieRingOfJacobianEqZero h) :=
  let _ : LieRing M := MalcevRing.toLieRingOfJacobianEqZero h
  { toModule := MalcevAlgebra.toModule, lie_smul := MalcevAlgebra.lie_smul }

end LieBridges

/-! ### 3. Bundled homomorphisms, equivalences, and non-associative bracket ring wrapper -/

/-- An `R`-linear homomorphism of Malcev algebras preserving the bracket operation. -/
structure MalcevHom (R : Type u) (M : Type v) (N : Type w) [CommRing R]
    [MalcevRing M] [MalcevAlgebra R M] [MalcevRing N] [MalcevAlgebra R N] extends M →ₗ[R] N where
  /-- Compatibility of the underlying `R`-linear map with Malcev brackets. -/
  map_lie' : ∀ x y : M, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆

namespace MalcevHom

variable {R : Type u} {M : Type v} {N : Type w} {P : Type w₁} [CommRing R]
variable [MalcevRing M] [MalcevAlgebra R M] [MalcevRing N] [MalcevAlgebra R N]
variable [MalcevRing P] [MalcevAlgebra R P]

attribute [coe] MalcevHom.toLinearMap

/-- Coercion from a Malcev algebra homomorphism to its underlying `R`-linear map. -/
instance instCoeToLinearMap : CoeOut (MalcevHom R M N) (M →ₗ[R] N) := ⟨MalcevHom.toLinearMap⟩

/-- `FunLike` instance on `MalcevHom`. -/
instance instFunLike : FunLike (MalcevHom R M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `MalcevHom`. -/
instance instLinearMapClass : LinearMapClass (MalcevHom R M N) R M N where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- Coercion of a `MalcevHom` agrees with its underlying function `toFun`. -/
@[simp] theorem toFun_eq_coe (f : MalcevHom R M N) : f.toFun = ⇑f := rfl

/-- Coercing a `MalcevHom` to a linear map preserves its underlying function. -/
@[simp, norm_cast] theorem coe_toLinearMap (f : MalcevHom R M N) : ⇑(f : M →ₗ[R] N) = f := rfl

/-- Evaluation of a constructed `MalcevHom` agrees with its underlying linear map. -/
@[simp] theorem mk_apply (f : M →ₗ[R] N) (h) (x : M) : (⟨f, h⟩ : MalcevHom R M N) x = f x := rfl

/-- Coercing a constructed `MalcevHom` to a linear map recovers the underlying linear map. -/
@[simp] theorem toLinearMap_mk (f : M →ₗ[R] N) (h) :
    ((⟨f, h⟩ : MalcevHom R M N) : M →ₗ[R] N) = f := rfl

/-- A Malcev algebra homomorphism preserves the binary bracket. -/
@[simp, grind =] theorem map_lie (f : MalcevHom R M N) (x y : M) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.map_lie' x y

/-- A Malcev algebra homomorphism preserves `malcevJacobian`. -/
@[simp] theorem map_malcevJacobian (f : MalcevHom R M N) (x y z : M) :
    f (malcevJacobian x y z) = malcevJacobian (f x) (f y) (f z) := by simp [malcevJacobian_apply]

/-- A Malcev algebra homomorphism preserves `sagleDefect`. -/
@[simp] theorem map_sagleDefect (f : MalcevHom R M N) (x y z t : M) :
    f (sagleDefect x y z t) = sagleDefect (f x) (f y) (f z) (f t) := by simp [sagleDefect_apply]

/-- Extensionality for `MalcevHom`: two homomorphisms agreeing pointwise are equal. -/
@[ext] theorem ext {f g : MalcevHom R M N} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The identity Malcev algebra homomorphism on `M`. -/
def id : MalcevHom R M M := ⟨LinearMap.id, fun _ _ ↦ rfl⟩

/-- Coercing `MalcevHom.id` to a function yields the identity function. -/
@[simp, norm_cast] theorem coe_id : ⇑(id : MalcevHom R M M) = _root_.id := rfl

/-- Application of `MalcevHom.id` to an element. -/
theorem id_apply (x : M) : (id : MalcevHom R M M) x = x := rfl

/-- The underlying linear map of `MalcevHom.id` is `LinearMap.id`. -/
@[simp] theorem toLinearMap_id : ((id : MalcevHom R M M) : M →ₗ[R] M) = LinearMap.id := rfl

/-- The zero homomorphism between Malcev algebras. -/
instance instZero : Zero (MalcevHom R M N) := ⟨{ toLinearMap := 0, map_lie' := fun _ _ ↦ by simp }⟩

/-- Application of the zero `MalcevHom` to an element. -/
@[simp] theorem zero_apply (x : M) : (0 : MalcevHom R M N) x = 0 := rfl

/-- `MalcevHom R M N` is inhabited by `0`. -/
instance instInhabited : Inhabited (MalcevHom R M N) := ⟨0⟩

/-- Composition of Malcev algebra homomorphisms. -/
def comp (f : MalcevHom R N P) (g : MalcevHom R M N) : MalcevHom R M P :=
  ⟨f.toLinearMap.comp g.toLinearMap, fun _ _ ↦ by simp⟩

/-- Coercing a composition of `MalcevHom`s yields function composition. -/
@[simp, norm_cast] theorem coe_comp (f : MalcevHom R N P) (g : MalcevHom R M N) :
    ⇑(f.comp g) = f ∘ g := rfl

/-- Pointwise evaluation of a composition of `MalcevHom`s. -/
theorem comp_apply (f : MalcevHom R N P) (g : MalcevHom R M N) (x : M) :
    f.comp g x = f (g x) := rfl

/-- The underlying linear map of a composition of `MalcevHom`s is the linear composition. -/
@[simp] theorem toLinearMap_comp (f : MalcevHom R N P) (g : MalcevHom R M N) :
    (f.comp g : M →ₗ[R] P) = (f : N →ₗ[R] P).comp (g : M →ₗ[R] N) := rfl

/-- Right identity law for composition of `MalcevHom`s. -/
@[simp] theorem comp_id (f : MalcevHom R M N) : f.comp id = f := rfl

/-- Left identity law for composition of `MalcevHom`s. -/
@[simp] theorem id_comp (f : MalcevHom R M N) : id.comp f = f := rfl

/-- Associativity of composition of Malcev algebra homomorphisms. -/
theorem comp_assoc {Q : Type*} [MalcevRing Q] [MalcevAlgebra R Q]
    (f : MalcevHom R P Q) (g : MalcevHom R N P) (h : MalcevHom R M N) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

end MalcevHom

/-- An `R`-linear equivalence of Malcev algebras preserving the bracket operation. -/
structure MalcevEquiv (R : Type u) (M : Type v) (N : Type w) [CommRing R]
    [MalcevRing M] [MalcevAlgebra R M] [MalcevRing N] [MalcevAlgebra R N] extends M ≃ₗ[R] N where
  /-- Compatibility of the underlying `R`-linear equivalence with Malcev brackets. -/
  map_lie' : ∀ x y : M, toFun ⁅x, y⁆ = ⁅toFun x, toFun y⁆

namespace MalcevEquiv

variable {R : Type u} {M : Type v} {N : Type w} {P : Type w₁} [CommRing R]
variable [MalcevRing M] [MalcevAlgebra R M] [MalcevRing N] [MalcevAlgebra R N]
variable [MalcevRing P] [MalcevAlgebra R P]

/-- Reinterprets a `MalcevEquiv` as a `MalcevHom`. -/
def toMalcevHom (e : MalcevEquiv R M N) : MalcevHom R M N :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_lie'⟩

attribute [coe] MalcevEquiv.toLinearEquiv

/-- Coercion from a Malcev algebra equivalence to its underlying `LinearEquiv`. -/
instance instCoeToLinearEquiv : CoeOut (MalcevEquiv R M N) (M ≃ₗ[R] N) :=
  ⟨MalcevEquiv.toLinearEquiv⟩

/-- `EquivLike` instance on `MalcevEquiv`. -/
instance instEquivLike : EquivLike (MalcevEquiv R M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `MalcevEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (MalcevEquiv R M N) R M N where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- Coercion of a `MalcevEquiv` agrees with its underlying function `toFun`. -/
@[simp] theorem toFun_eq_coe (e : MalcevEquiv R M N) : e.toFun = ⇑e := rfl

/-- Coercing a `MalcevEquiv` to a linear equivalence preserves its underlying function. -/
@[simp, norm_cast] theorem coe_toLinearEquiv (e : MalcevEquiv R M N) : ⇑(e : M ≃ₗ[R] N) = e := rfl

/-- Coercing the underlying `MalcevHom` of a `MalcevEquiv` agrees with coercing the equivalence. -/
@[simp] theorem coe_toMalcevHom (e : MalcevEquiv R M N) : ⇑e.toMalcevHom = e := rfl

/-- Evaluating the underlying `MalcevHom` of a `MalcevEquiv` agrees with evaluating the
equivalence. -/
theorem toMalcevHom_apply (e : MalcevEquiv R M N) (x : M) : e.toMalcevHom x = e x := rfl

/-- Evaluation of a constructed `MalcevEquiv` agrees with its underlying linear equivalence. -/
@[simp] theorem mk_apply (e : M ≃ₗ[R] N) (h) (x : M) : (⟨e, h⟩ : MalcevEquiv R M N) x = e x := rfl

/-- A Malcev algebra equivalence preserves the binary bracket. -/
@[simp, grind =] theorem map_lie (e : MalcevEquiv R M N) (x y : M) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.map_lie' x y

/-- A Malcev algebra equivalence preserves `malcevJacobian`. -/
@[simp] theorem map_malcevJacobian (e : MalcevEquiv R M N) (x y z : M) :
    e (malcevJacobian x y z) = malcevJacobian (e x) (e y) (e z) :=
  e.toMalcevHom.map_malcevJacobian x y z

/-- A Malcev algebra equivalence preserves `sagleDefect`. -/
@[simp] theorem map_sagleDefect (e : MalcevEquiv R M N) (x y z t : M) :
    e (sagleDefect x y z t) = sagleDefect (e x) (e y) (e z) (e t) :=
  e.toMalcevHom.map_sagleDefect x y z t

/-- Extensionality for `MalcevEquiv`: two equivalences agreeing pointwise are equal. -/
@[ext] theorem ext {e₁ e₂ : MalcevEquiv R M N} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The identity Malcev algebra equivalence on `M`. -/
def refl : MalcevEquiv R M M := ⟨LinearEquiv.refl R M, fun _ _ ↦ rfl⟩

/-- Application of `MalcevEquiv.refl` to an element. -/
@[simp] theorem refl_apply (x : M) : (refl : MalcevEquiv R M M) x = x := rfl

/-- The underlying `MalcevHom` of `MalcevEquiv.refl` is `MalcevHom.id`. -/
@[simp] theorem toMalcevHom_refl : (refl : MalcevEquiv R M M).toMalcevHom = MalcevHom.id := rfl

/-- `MalcevEquiv R M M` is inhabited by `refl`. -/
instance instInhabited : Inhabited (MalcevEquiv R M M) := ⟨refl⟩

/-- Inverse of a Malcev algebra equivalence. -/
@[symm] def symm (e : MalcevEquiv R M N) : MalcevEquiv R N M where
  toLinearEquiv := e.toLinearEquiv.symm
  map_lie' x y := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hxy : e (e.toLinearEquiv.symm ⁅x, y⁆) = ⁅x, y⁆ := e.toLinearEquiv.apply_symm_apply ⁅x, y⁆
    change e (e.toLinearEquiv.symm ⁅x, y⁆) = e ⁅e.toLinearEquiv.symm x, e.toLinearEquiv.symm y⁆
    rw [hxy, map_lie, hx, hy]

/-- Left inverse cancellation for `MalcevEquiv.symm`. -/
@[simp] theorem symm_apply_apply (e : MalcevEquiv R M N) (x : M) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation for `MalcevEquiv.symm`. -/
@[simp] theorem apply_symm_apply (e : MalcevEquiv R M N) (x : N) : e (e.symm x) = x :=
  e.toLinearEquiv.apply_symm_apply x

/-- The underlying linear equivalence of `e.symm` is the inverse linear equivalence. -/
@[simp] theorem toLinearEquiv_symm (e : MalcevEquiv R M N) :
    (e.symm : N ≃ₗ[R] M) = (e : M ≃ₗ[R] N).symm := rfl

/-- Double inversion of a `MalcevEquiv` recovers the original equivalence. -/
@[simp] theorem symm_symm (e : MalcevEquiv R M N) : e.symm.symm = e := rfl

/-- The inverse of `MalcevEquiv.refl` is `MalcevEquiv.refl`. -/
@[simp] theorem symm_refl : (refl : MalcevEquiv R M M).symm = refl := rfl

/-- Composition of Malcev algebra equivalences. -/
@[trans] def trans (e₁ : MalcevEquiv R M N) (e₂ : MalcevEquiv R N P) : MalcevEquiv R M P :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ ↦ by simp⟩

/-- Pointwise evaluation of a composition of `MalcevEquiv`s. -/
@[simp] theorem trans_apply (e₁ : MalcevEquiv R M N) (e₂ : MalcevEquiv R N P) (x : M) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- The underlying `MalcevHom` of a composition of `MalcevEquiv`s is the hom composition. -/
@[simp] theorem toMalcevHom_trans (e₁ : MalcevEquiv R M N) (e₂ : MalcevEquiv R N P) :
    (e₁.trans e₂).toMalcevHom = e₂.toMalcevHom.comp e₁.toMalcevHom := rfl

/-- Left identity law for composition of `MalcevEquiv`s. -/
@[simp] theorem refl_trans (e : MalcevEquiv R M N) : refl.trans e = e := rfl

/-- Right identity law for composition of `MalcevEquiv`s. -/
@[simp] theorem trans_refl (e : MalcevEquiv R M N) : e.trans refl = e := rfl

/-- Composing a `MalcevEquiv` with its inverse yields `MalcevEquiv.refl`. -/
@[simp] theorem self_trans_symm (e : MalcevEquiv R M N) : e.trans e.symm = refl :=
  ext e.symm_apply_apply

/-- Composing the inverse of a `MalcevEquiv` with itself yields `MalcevEquiv.refl`. -/
@[simp] theorem symm_trans_self (e : MalcevEquiv R M N) : e.symm.trans e = refl :=
  ext e.apply_symm_apply

/-- Sagle's four-variable identity transfers across Malcev algebra equivalences. -/
theorem satisfiesSagle_iff (e : MalcevEquiv R M N) : SatisfiesSagle M ↔ SatisfiesSagle N := by
  simp only [_root_.satisfiesSagle_iff]
  refine ⟨fun h x y z t ↦ ?_, fun h x y z t ↦ e.injective ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x; obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z; obtain ⟨t, rfl⟩ := e.surjective t
    have hm := e.map_sagleDefect x y z t; rw [h, map_zero] at hm; exact hm.symm
  · exact (e.map_sagleDefect x y z t).trans ((h (e x) (e y) (e z) (e t)).trans (map_zero e).symm)

end MalcevEquiv

/-- Type synonym turning a `MalcevRing M` (or `MalcevAlgebra R M`) into a `NonUnitalNonAssocRing`
with multiplication `x * y = ⁅x, y⁆` (analogous to `CommutatorRing` for `LieRing`), so
`TauCeti.derivationLieAlgebra R (MalcevBracketRing M)` applies directly. -/
def MalcevBracketRing (M : Type v) : Type v := M

namespace MalcevBracketRing

/-- Converts an element of `M` to `MalcevBracketRing M`. -/
def of {M : Type v} (x : M) : MalcevBracketRing M := x

/-- Extracts the underlying element of `M` from `MalcevBracketRing M`. -/
def toMalcev {M : Type v} (x : MalcevBracketRing M) : M := x

/-- Unwrapping after wrapping in `MalcevBracketRing M` is the identity. -/
@[simp] theorem toMalcev_of {M : Type v} (x : M) : toMalcev (of x) = x := rfl

/-- Wrapping after unwrapping in `MalcevBracketRing M` is the identity. -/
@[simp] theorem of_toMalcev {M : Type v} (x : MalcevBracketRing M) : of (toMalcev x) = x := rfl

/-- `Nonempty` instance on `MalcevBracketRing M`. -/
instance instNonempty {M : Type v} [Nonempty M] : Nonempty (MalcevBracketRing M) := ‹Nonempty M›

/-- `Nontrivial` instance on `MalcevBracketRing M`. -/
instance instNontrivial {M : Type v} [Nontrivial M] : Nontrivial (MalcevBracketRing M) :=
  ‹Nontrivial M›

/-- `Inhabited` instance on `MalcevBracketRing M`. -/
instance instInhabited {M : Type v} [Inhabited M] : Inhabited (MalcevBracketRing M) :=
  ‹Inhabited M›

/-- Every `MalcevRing M` induces a `NonUnitalNonAssocRing` structure on `MalcevBracketRing M` with
multiplication `x * y = ⁅x, y⁆`. -/
instance instNonUnitalNonAssocRing {M : Type v} [MalcevRing M] :
    NonUnitalNonAssocRing (MalcevBracketRing M) :=
  let inst : NonUnitalNonAssocRing M :=
    { (inferInstance : AddCommGroup M) with
      mul := fun x y ↦ ⁅x, y⁆, left_distrib := MalcevRing.lie_add,
      right_distrib := MalcevRing.add_lie, zero_mul := MalcevRing.zero_lie,
      mul_zero := MalcevRing.lie_zero }
  inst

/-- Explicit formula for multiplication in `MalcevBracketRing M` via the Malcev bracket. -/
@[simp, grind =] theorem mul_def {M : Type v} [MalcevRing M] (x y : MalcevBracketRing M) :
    x * y = of ⁅toMalcev x, toMalcev y⁆ := rfl

/-- Wrapping `0` into `MalcevBracketRing M`. -/
@[simp] theorem of_zero {M : Type v} [MalcevRing M] : of (0 : M) = 0 := rfl

/-- Unwrapping `0` from `MalcevBracketRing M`. -/
@[simp] theorem toMalcev_zero {M : Type v} [MalcevRing M] :
    toMalcev (0 : MalcevBracketRing M) = 0 := rfl

/-- Wrapping addition into `MalcevBracketRing M`. -/
@[simp] theorem of_add {M : Type v} [MalcevRing M] (x y : M) : of (x + y) = of x + of y := rfl

/-- Unwrapping addition from `MalcevBracketRing M`. -/
@[simp] theorem toMalcev_add {M : Type v} [MalcevRing M] (x y : MalcevBracketRing M) :
    toMalcev (x + y) = toMalcev x + toMalcev y := rfl

/-- Wrapping negation into `MalcevBracketRing M`. -/
@[simp] theorem of_neg {M : Type v} [MalcevRing M] (x : M) : of (-x) = -of x := rfl

/-- Unwrapping negation from `MalcevBracketRing M`. -/
@[simp] theorem toMalcev_neg {M : Type v} [MalcevRing M] (x : MalcevBracketRing M) :
    toMalcev (-x) = -toMalcev x := rfl

/-- Wrapping subtraction into `MalcevBracketRing M`. -/
@[simp] theorem of_sub {M : Type v} [MalcevRing M] (x y : M) : of (x - y) = of x - of y := rfl

/-- Unwrapping subtraction from `MalcevBracketRing M`. -/
@[simp] theorem toMalcev_sub {M : Type v} [MalcevRing M] (x y : MalcevBracketRing M) :
    toMalcev (x - y) = toMalcev x - toMalcev y := rfl

/-- `MalcevBracketRing.of` sends the Malcev bracket `⁅x, y⁆` to the ring product `of x * of y`. -/
theorem of_lie {M : Type v} [MalcevRing M] (x y : M) : of ⁅x, y⁆ = of x * of y := rfl

/-- Underlying `Module R` structure on `MalcevBracketRing M` for a `MalcevAlgebra R M`. -/
instance instModule {R : Type u} {M : Type v} [CommRing R] [MalcevRing M] [MalcevAlgebra R M] :
    Module R (MalcevBracketRing M) := inferInstanceAs (Module R M)

/-- Wrapping scalar multiplication into `MalcevBracketRing M`. -/
@[simp] theorem of_smul {R : Type u} {M : Type v} [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
    (r : R) (x : M) : of (r • x) = r • of x := rfl

/-- Unwrapping scalar multiplication from `MalcevBracketRing M`. -/
@[simp] theorem toMalcev_smul {R : Type u} {M : Type v} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] (r : R) (x : MalcevBracketRing M) :
    toMalcev (r • x) = r • toMalcev x := rfl

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` on `MalcevBracketRing M`. -/
instance instIsScalarTower {R : Type u} {M : Type v} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] : IsScalarTower R (MalcevBracketRing M) (MalcevBracketRing M) :=
  ⟨fun r x y ↦ MalcevAlgebra.smul_lie r (toMalcev x) (toMalcev y)⟩

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on `MalcevBracketRing M`. -/
instance instSMulCommClass {R : Type u} {M : Type v} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] : SMulCommClass R (MalcevBracketRing M) (MalcevBracketRing M) :=
  ⟨fun r x y ↦ (MalcevAlgebra.lie_smul r (toMalcev x) (toMalcev y)).symm⟩

/-- Every `MalcevHom` induces a `NonUnitalAlgHom` between the associated `MalcevBracketRing`s. -/
def _root_.MalcevHom.toNonUnitalAlgHom {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [MalcevRing M] [MalcevAlgebra R M] [MalcevRing N] [MalcevAlgebra R N]
    (f : MalcevHom R M N) : MalcevBracketRing M →ₙₐ[R] MalcevBracketRing N where
  toFun x := of (f (toMalcev x))
  map_add' x y := f.toLinearMap.map_add x y
  map_smul' r x := f.toLinearMap.map_smul r x
  map_zero' := f.toLinearMap.map_zero
  map_mul' x y := f.map_lie x y

/-- Pointwise evaluation of `MalcevHom.toNonUnitalAlgHom`. -/
@[simp] theorem _root_.MalcevHom.toNonUnitalAlgHom_apply {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [MalcevRing M] [MalcevAlgebra R M] [MalcevRing N] [MalcevAlgebra R N]
    (f : MalcevHom R M N) (x : MalcevBracketRing M) :
    f.toNonUnitalAlgHom x = of (f (toMalcev x)) := rfl

end MalcevBracketRing

end
