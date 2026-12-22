module

public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Lie Nucleus and Sagle's Four-Variable Identity for Malcev Algebras

Lie nucleus subalgebras and Sagle's four-variable identity and inner derivations for Malcev rings
and Malcev algebras over arbitrary commutative rings:

1. **Lie nucleus (`MalcevRing.lieNucleus`, `MalcevAlgebra.lieNucleus`)**: elements `n` whose
   Jacobian `malcevJacobian n x y` vanishes for all `x, y`. Such elements act as left derivations
   of `⁅·, ·⁆` and of `malcevJacobian`, so `lieNucleus` is closed under the Malcev bracket and
   forms a `LieRing` and `LieAlgebra R`.
2. **Sagle's four-variable identity and inner derivations**: Sagle's inner operator
   `sagleInnerDer R a b` (`z ↦ ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆`), characteristic-free
   derivation of `MalcevRing.ofSagle` and inner-derivation Leibniz compatibility from
   `SatisfiesSagle`, and conversely `(2 : ℕ) • sagleDefect x y z t = 0` in every `MalcevRing`
   (yielding `SatisfiesSagle` and derivation membership in
   `TauCeti.derivationLieAlgebra R (MalcevBracketRing M)` whenever `[Invertible (2 : R)]` or
   `[IsAddTorsionFree M]`).

## Main declarations

- `MalcevRing.lieNucleus`, `MalcevRing.leibniz_lie_of_mem_lieNucleus`,
  `MalcevRing.lie_mem_lieNucleus`, `MalcevRing.instLieRingLieNucleus`
- `MalcevAlgebra.lieNucleus`, `MalcevAlgebra.instLieRingLieNucleus`,
  `MalcevAlgebra.instLieAlgebraLieNucleus`
- `sagleInnerAddEnd`, `malcevJacobian_sub_eq_sagleDefect`, `MalcevRing.ofSagle`,
  `sagleInnerAddEnd_lie_sub_eq`, `sagleInnerAddEnd_map_lie_of_sagle`
- `MalcevRing.sagleInnerEnd`, `sagleInnerDer`,
  `sagleInnerDer_mem_derivationLieAlgebra_of_sagle`
- `MalcevRing.two_nsmul_sagleDefect_eq_zero`, `MalcevRing.satisfiesSagle_of_isAddTorsionFree`,
  `MalcevAlgebra.satisfiesSagle_of_invertible_two`,
  `MalcevAlgebra.sagleInnerDer_mem_derivationLieAlgebra_of_invertible_two`,
  `MalcevAlgebra.sagleInnerDer_mem_derivationLieAlgebra_of_isAddTorsionFree`
-/

@[expose] public section

universe u v

/-! ### 1. The Lie nucleus (Jacobian center) as a Lie subring and Lie subalgebra -/

namespace MalcevRing

variable (M : Type v) [MalcevRing M]

/-- The *Lie nucleus* (or *Jacobian center*) `{n : M | ∀ x y : M, malcevJacobian n x y = 0}` of a
Malcev ring `M`, bundled as an additive subgroup. -/
def lieNucleus : AddSubgroup M where
  carrier := {n : M | ∀ x y : M, malcevJacobian n x y = 0}
  zero_mem' x y := malcevJacobian_zero_left x y
  add_mem' {a b} ha hb x y := by rw [malcevJacobian_add_left, ha x y, hb x y, add_zero]
  neg_mem' {a} ha x y := by rw [malcevJacobian_neg_left, ha x y, neg_zero]

/-- Definitional carrier of `MalcevRing.lieNucleus`. -/
theorem lieNucleus_def :
    (lieNucleus M : Set M) = {n : M | ∀ x y : M, malcevJacobian n x y = 0} := rfl

variable {M}

/-- Membership characterization for `MalcevRing.lieNucleus M`. -/
@[simp, grind =] theorem mem_lieNucleus_iff {n : M} :
    n ∈ lieNucleus M ↔ ∀ x y : M, malcevJacobian n x y = 0 := Iff.rfl

/-- An element `a` of `lieNucleus M` acts as a left derivation of the Malcev bracket:
`⁅a, ⁅p, q⁆⁆ = ⁅⁅a, p⁆, q⁆ + ⁅p, ⁅a, q⁆⁆`. -/
theorem leibniz_lie_of_mem_lieNucleus {a : M} (ha : a ∈ lieNucleus M) (p q : M) :
    ⁅a, ⁅p, q⁆⁆ = ⁅⁅a, p⁆, q⁆ + ⁅p, ⁅a, q⁆⁆ := by
  have h := ha p q
  rw [malcevJacobian_apply, lie_skew ⁅p, q⁆ a, lie_skew q a, neg_lie, lie_skew ⁅a, q⁆ p,
    neg_neg] at h
  refine eq_of_sub_eq_zero ?_
  have hsub : ⁅a, ⁅p, q⁆⁆ - (⁅⁅a, p⁆, q⁆ + ⁅p, ⁅a, q⁆⁆) =
      -(⁅⁅a, p⁆, q⁆ + -⁅a, ⁅p, q⁆⁆ + ⁅p, ⁅a, q⁆⁆) := by abel
  rw [hsub, h, neg_zero]

/-- An element `a` of `lieNucleus M` acts as a derivation on `malcevJacobian`:
`⁅a, J(u, v, w)⁆ = J(⁅a, u⁆, v, w) + J(u, ⁅a, v⁆, w) + J(u, v, ⁅a, w⁆)`. -/
theorem lie_malcevJacobian_of_mem_lieNucleus {a : M} (ha : a ∈ lieNucleus M) (u v w : M) :
    ⁅a, malcevJacobian u v w⁆ =
      malcevJacobian ⁅a, u⁆ v w + malcevJacobian u ⁅a, v⁆ w + malcevJacobian u v ⁅a, w⁆ := by
  simp only [malcevJacobian_apply, MalcevRing.lie_add, MalcevRing.add_lie,
    leibniz_lie_of_mem_lieNucleus ha]; abel

/-- The Lie nucleus `lieNucleus M` is closed under the Malcev bracket `⁅·, ·⁆`. -/
theorem lie_mem_lieNucleus {m n : M} (hm : m ∈ lieNucleus M) (hn : n ∈ lieNucleus M) :
    ⁅m, n⁆ ∈ lieNucleus M := fun x y ↦ by
  have h := lie_malcevJacobian_of_mem_lieNucleus hm n x y
  rw [hn x y, lie_zero, hn ⁅m, x⁆ y, hn x ⁅m, y⁆, add_zero, add_zero] at h
  exact h.symm

/-- Bracket operation restricted to `lieNucleus M`. -/
instance instBracketLieNucleus : Bracket (lieNucleus M) (lieNucleus M) where
  bracket m n := ⟨⁅m.val, n.val⁆, lie_mem_lieNucleus m.property n.property⟩

/-- Coercion of the restricted bracket on `MalcevRing.lieNucleus M` to `M`. -/
@[simp, grind =] theorem coe_lie_lieNucleus (m n : lieNucleus M) :
    ((⁅m, n⁆ : lieNucleus M) : M) = ⁅(m : M), (n : M)⁆ := rfl

/-- The Lie nucleus `lieNucleus M` of any Malcev ring `M` forms a `LieRing` under the restricted
bracket. -/
instance instLieRingLieNucleus : LieRing (lieNucleus M) where
  add_lie m n p := Subtype.ext (MalcevRing.add_lie m.val n.val p.val)
  lie_add m n p := Subtype.ext (MalcevRing.lie_add m.val n.val p.val)
  lie_self m := Subtype.ext (MalcevRing.lie_self m.val)
  leibniz_lie m n p := Subtype.ext (leibniz_lie_of_mem_lieNucleus m.property n.val p.val)

end MalcevRing

namespace MalcevAlgebra

variable (R : Type u) (M : Type v) [CommRing R] [MalcevRing M] [MalcevAlgebra R M]

/-- The *Lie nucleus* `{n : M | ∀ x y : M, malcevJacobian n x y = 0}` of a Malcev `R`-algebra `M`,
bundled as an `R`-submodule. -/
def lieNucleus : Submodule R M where
  __ := MalcevRing.lieNucleus M
  smul_mem' r _ hn x y := by rw [malcevJacobian_smul_left, hn x y, smul_zero]

/-- Definitional carrier of `MalcevAlgebra.lieNucleus`. -/
theorem lieNucleus_def :
    (lieNucleus R M : Set M) = {n : M | ∀ x y : M, malcevJacobian n x y = 0} := rfl

/-- The underlying additive subgroup of `MalcevAlgebra.lieNucleus R M` is
`MalcevRing.lieNucleus M`. -/
@[simp] theorem toAddSubgroup_lieNucleus :
    (lieNucleus R M).toAddSubgroup = MalcevRing.lieNucleus M := rfl

variable {R M}

/-- Membership characterization for `MalcevAlgebra.lieNucleus R M`. -/
@[simp, grind =] theorem mem_lieNucleus_iff {n : M} :
    n ∈ lieNucleus R M ↔ ∀ x y : M, malcevJacobian n x y = 0 := Iff.rfl

/-- The Lie nucleus `lieNucleus R M` is closed under the Malcev bracket `⁅·, ·⁆`. -/
theorem lie_mem_lieNucleus {m n : M} (hm : m ∈ lieNucleus R M) (hn : n ∈ lieNucleus R M) :
    ⁅m, n⁆ ∈ lieNucleus R M := MalcevRing.lie_mem_lieNucleus hm hn

/-- Bracket operation restricted to `MalcevAlgebra.lieNucleus R M`. -/
instance instBracketLieNucleus : Bracket (lieNucleus R M) (lieNucleus R M) where
  bracket m n := ⟨⁅m.val, n.val⁆, lie_mem_lieNucleus m.property n.property⟩

/-- Coercion of the restricted bracket on `MalcevAlgebra.lieNucleus R M` to `M`. -/
@[simp, grind =] theorem coe_lie_lieNucleus (m n : lieNucleus R M) :
    ((⁅m, n⁆ : lieNucleus R M) : M) = ⁅(m : M), (n : M)⁆ := rfl

/-- The Lie nucleus `MalcevAlgebra.lieNucleus R M` forms a `LieRing` under the restricted
bracket. -/
instance instLieRingLieNucleus : LieRing (lieNucleus R M) where
  add_lie m n p := Subtype.ext (MalcevRing.add_lie m.val n.val p.val)
  lie_add m n p := Subtype.ext (MalcevRing.lie_add m.val n.val p.val)
  lie_self m := Subtype.ext (MalcevRing.lie_self m.val)
  leibniz_lie m n p := Subtype.ext (MalcevRing.leibniz_lie_of_mem_lieNucleus m.property n.val p.val)

/-- The Lie nucleus `MalcevAlgebra.lieNucleus R M` forms a `LieAlgebra R` under the restricted
bracket. -/
instance instLieAlgebraLieNucleus : LieAlgebra R (lieNucleus R M) where
  __ := (inferInstance : Module R (lieNucleus R M))
  lie_smul r m n := Subtype.ext (MalcevAlgebra.lie_smul r m.val n.val)

end MalcevAlgebra

/-! ### 2. Sagle's four-variable identity and inner derivations -/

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

section SagleIdentity

/-- Sagle's inner endomorphism `z ↦ ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆` on any additive
group `M` with a bracket that is additive in its second argument. -/
def sagleInnerAddEnd {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) (a b : M) : AddMonoid.End M where
  toFun z := ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆
  map_zero' := by simp [lie_zero_of_biadd haddR]
  map_add' x y := by simp only [haddR]; abel

/-- Pointwise evaluation of `sagleInnerAddEnd`. -/
@[simp, grind =] theorem sagleInnerAddEnd_apply {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆) (a b z : M) :
    sagleInnerAddEnd haddR a b z = ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆ := rfl

/-- On any anticommutative bi-additive bracket group `(M, +, ⁅·, ·⁆)` (`⁅x, x⁆ = 0`), setting
`t = x` in `sagleDefect x y z x` gives the exact Malcev identity defect
`malcevJacobian x y ⁅x, z⁆ - ⁅malcevJacobian x y z, x⁆`. -/
theorem malcevJacobian_sub_eq_sagleDefect {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) (x y z : M) :
    malcevJacobian x y ⁅x, z⁆ - ⁅malcevJacobian x y z, x⁆ = sagleDefect x y z x := by
  have sk := lie_skew_of_lie_self haddL haddR hself
  have zL := zero_lie_of_biadd haddL
  have nL := neg_lie_of_biadd haddL
  rw [malcevJacobian_apply, malcevJacobian_apply, sagleDefect_apply, haddL, haddL, hself x,
    zL, zL, add_zero]
  have h1 : ⁅⁅y, ⁅x, z⁆⁆, x⁆ = ⁅⁅⁅z, x⁆, y⁆, x⁆ := by rw [sk y ⁅x, z⁆, sk x z, nL, nL, nL, neg_neg]
  have h2 : ⁅⁅⁅x, z⁆, x⁆, y⁆ = -⁅⁅⁅z, x⁆, x⁆, y⁆ := by rw [sk x z, nL, nL]
  have h3 : ⁅⁅x, z⁆, ⁅y, x⁆⁆ = ⁅⁅x, y⁆, ⁅x, z⁆⁆ := by rw [sk ⁅x, z⁆ ⁅y, x⁆, sk y x, nL, neg_neg]
  rw [h1, h2, h3]; abel

/-- **Sagle's theorem, part (i) (Malcev law)**: any anticommutative bi-additive bracket group
satisfying Sagle's four-variable identity `SatisfiesSagle M` is a `MalcevRing` (of arbitrary
characteristic). -/
@[instance_reducible] def MalcevRing.ofSagle {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) (hsagle : SatisfiesSagle M) : MalcevRing M where
  add_lie := haddL
  lie_add := haddR
  lie_self := hself
  malcev_jacobi x y z := sub_eq_zero.mp <| by
    rw [malcevJacobian_sub_eq_sagleDefect haddL haddR hself x y z, hsagle x y z x]

/-- Exact characteristic-free algebraic identity expressing the derivation defect of
`sagleInnerAddEnd` on any anticommutative bi-additive bracket group as a signed sum of three
Sagle defects:
`D_{a,b}(⁅u, v⁆) - ⁅D_{a,b}(u), v⁆ - ⁅u, D_{a,b}(v)⁆ = -S(a,b,v,u) - S(a,u,v,b) - S(a,v,b,u)`. -/
theorem sagleInnerAddEnd_lie_sub_eq {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) (a b u v : M) :
    sagleInnerAddEnd haddR a b ⁅u, v⁆ - ⁅sagleInnerAddEnd haddR a b u, v⁆ -
        ⁅u, sagleInnerAddEnd haddR a b v⁆ =
      -sagleDefect a b v u - sagleDefect a u v b - sagleDefect a v b u := by
  have sk := lie_skew_of_lie_self haddL haddR hself
  have nL := neg_lie_of_biadd haddL; have nR := lie_neg_of_biadd haddR
  simp only [sagleInnerAddEnd_apply, sagleDefect_apply, haddL, haddR,
    sub_lie_of_biadd haddL, lie_sub_of_biadd haddR]
  have l1 : ⁅a, ⁅b, ⁅u, v⁆⁆⁆ = ⁅⁅⁅u, v⁆, b⁆, a⁆ := by
    rw [sk a ⁅b, ⁅u, v⁆⁆, sk b ⁅u, v⁆, nL, neg_neg]
  have l2 : ⁅b, ⁅a, ⁅u, v⁆⁆⁆ = -⁅⁅⁅v, u⁆, a⁆, b⁆ := by
    rw [sk b ⁅a, ⁅u, v⁆⁆, sk a ⁅u, v⁆, sk u v, nL, nL, nL, neg_neg]
  have l4 : ⁅⁅a, ⁅b, u⁆⁆, v⁆ = -⁅⁅⁅b, u⁆, a⁆, v⁆ := by rw [sk a ⁅b, u⁆, nL]
  have l5 : ⁅⁅b, ⁅a, u⁆⁆, v⁆ = ⁅⁅⁅u, a⁆, b⁆, v⁆ := by rw [sk b ⁅a, u⁆, sk a u, nL, nL, nL, neg_neg]
  have l7 : ⁅u, ⁅a, ⁅b, v⁆⁆⁆ = -⁅⁅⁅v, b⁆, a⁆, u⁆ := by
    rw [sk u ⁅a, ⁅b, v⁆⁆, sk a ⁅b, v⁆, sk b v, nL, nL, nL, neg_neg]
  have l8 : ⁅u, ⁅b, ⁅a, v⁆⁆⁆ = ⁅⁅⁅a, v⁆, b⁆, u⁆ := by
    rw [sk u ⁅b, ⁅a, v⁆⁆, sk b ⁅a, v⁆, nL, neg_neg]
  have l9 : ⁅u, ⁅⁅a, b⁆, v⁆⁆ = -⁅⁅⁅a, b⁆, v⁆, u⁆ := sk u ⁅⁅a, b⁆, v⁆
  have r1 : ⁅⁅a, v⁆, ⁅u, b⁆⁆ = -⁅⁅a, v⁆, ⁅b, u⁆⁆ := by rw [sk u b, nR]
  have r2 : ⁅⁅a, b⁆, ⁅v, u⁆⁆ = -⁅⁅a, b⁆, ⁅u, v⁆⁆ := by rw [sk v u, nR]
  have r3 : ⁅⁅⁅b, a⁆, u⁆, v⁆ = -⁅⁅⁅a, b⁆, u⁆, v⁆ := by rw [sk b a, nL, nL]
  have r4 : ⁅⁅⁅v, b⁆, u⁆, a⁆ = -⁅⁅⁅b, v⁆, u⁆, a⁆ := by rw [sk v b, nL, nL]
  have r5 : ⁅⁅⁅u, a⁆, v⁆, b⁆ = -⁅⁅⁅a, u⁆, v⁆, b⁆ := by rw [sk u a, nL, nL]
  rw [l1, l2, l4, l5, l7, l8, l9, r1, r2, r3, r4, r5]; abel

/-- **Sagle's theorem, part (i) (derivation law)**: on any anticommutative bi-additive bracket
group satisfying `SatisfiesSagle M`, every `sagleInnerAddEnd haddR a b` is a derivation of
`⁅·, ·⁆`. -/
theorem sagleInnerAddEnd_map_lie_of_sagle {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) (hsagle : SatisfiesSagle M) (a b u v : M) :
    sagleInnerAddEnd haddR a b ⁅u, v⁆ =
      ⁅sagleInnerAddEnd haddR a b u, v⁆ + ⁅u, sagleInnerAddEnd haddR a b v⁆ := by
  have h := sagleInnerAddEnd_lie_sub_eq haddL haddR hself a b u v
  rw [hsagle a b v u, hsagle a u v b, hsagle a v b u, neg_zero, sub_zero, sub_zero] at h
  refine eq_of_sub_eq_zero ?_
  have hsub : sagleInnerAddEnd haddR a b ⁅u, v⁆ -
      (⁅sagleInnerAddEnd haddR a b u, v⁆ + ⁅u, sagleInnerAddEnd haddR a b v⁆) =
      sagleInnerAddEnd haddR a b ⁅u, v⁆ - ⁅sagleInnerAddEnd haddR a b u, v⁆ -
      ⁅u, sagleInnerAddEnd haddR a b v⁆ := by abel
  rw [hsub, h]

/-- Sagle's inner endomorphism `z ↦ ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆` on a Malcev ring `M`,
bundled as an additive endomorphism `AddMonoid.End M`. -/
def MalcevRing.sagleInnerEnd {M : Type*} [MalcevRing M] (a b : M) : AddMonoid.End M :=
  sagleInnerAddEnd MalcevRing.lie_add a b

/-- Definitional unfolding of `MalcevRing.sagleInnerEnd`. -/
theorem MalcevRing.sagleInnerEnd_def {M : Type*} [MalcevRing M] (a b : M) :
    MalcevRing.sagleInnerEnd a b = sagleInnerAddEnd MalcevRing.lie_add a b := rfl

/-- Pointwise evaluation of `MalcevRing.sagleInnerEnd`. -/
@[simp, grind =] theorem MalcevRing.sagleInnerEnd_apply {M : Type*} [MalcevRing M] (a b z : M) :
    MalcevRing.sagleInnerEnd a b z = ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆ := rfl

/-- Sagle's inner endomorphism `D_{a, b} : z ↦ ⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆` on a
Malcev `R`-algebra `M`, bundled as an `R`-linear endomorphism of `MalcevBracketRing M` so
membership in `TauCeti.derivationLieAlgebra R (MalcevBracketRing M)` can be stated directly. -/
def sagleInnerDer (R : Type u) {M : Type v} [CommRing R] [MalcevRing M] [MalcevAlgebra R M]
    (a b : M) : Module.End R (MalcevBracketRing M) where
  toFun z := MalcevBracketRing.of (⁅a, ⁅b, MalcevBracketRing.toMalcev z⁆⁆ -
    ⁅b, ⁅a, MalcevBracketRing.toMalcev z⁆⁆ + ⁅⁅a, b⁆, MalcevBracketRing.toMalcev z⁆)
  map_add' x y := (sagleInnerAddEnd MalcevRing.lie_add a b).map_add
    (MalcevBracketRing.toMalcev x) (MalcevBracketRing.toMalcev y)
  map_smul' r x := by
    change ⁅a, ⁅b, r • MalcevBracketRing.toMalcev x⁆⁆ -
        ⁅b, ⁅a, r • MalcevBracketRing.toMalcev x⁆⁆ +
        ⁅⁅a, b⁆, r • MalcevBracketRing.toMalcev x⁆ =
      r • (⁅a, ⁅b, MalcevBracketRing.toMalcev x⁆⁆ -
        ⁅b, ⁅a, MalcevBracketRing.toMalcev x⁆⁆ + ⁅⁅a, b⁆, MalcevBracketRing.toMalcev x⁆)
    simp only [MalcevAlgebra.lie_smul, smul_add, smul_sub]

/-- Evaluation of `sagleInnerDer R a b` on a wrapped element `MalcevBracketRing.of z`. -/
@[simp] theorem sagleInnerDer_apply (R : Type u) {M : Type v} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] (a b z : M) :
    sagleInnerDer R a b (MalcevBracketRing.of z) =
      MalcevBracketRing.of (⁅a, ⁅b, z⁆⁆ - ⁅b, ⁅a, z⁆⁆ + ⁅⁅a, b⁆, z⁆) := rfl

/-- Unwrapping `sagleInnerDer R a b z` via `MalcevBracketRing.toMalcev` yields
`MalcevRing.sagleInnerEnd a b (toMalcev z)`. -/
@[simp] theorem toMalcev_sagleInnerDer_apply (R : Type u) {M : Type v} [CommRing R] [MalcevRing M]
    [MalcevAlgebra R M] (a b : M) (z : MalcevBracketRing M) :
    MalcevBracketRing.toMalcev (sagleInnerDer R a b z) =
      MalcevRing.sagleInnerEnd a b (MalcevBracketRing.toMalcev z) := rfl

/-- If a Malcev `R`-algebra `M` satisfies Sagle's four-variable identity `SatisfiesSagle M`, then
`sagleInnerDer R a b` belongs to `TauCeti.derivationLieAlgebra R (MalcevBracketRing M)` for all
`a, b : M`. -/
theorem sagleInnerDer_mem_derivationLieAlgebra_of_sagle (R : Type u) {M : Type v} [CommRing R]
    [MalcevRing M] [MalcevAlgebra R M] (hsagle : SatisfiesSagle M) (a b : M) :
    sagleInnerDer R a b ∈ TauCeti.derivationLieAlgebra R (MalcevBracketRing M) := by
  rw [TauCeti.mem_derivationLieAlgebra]; intro u v
  exact sagleInnerAddEnd_map_lie_of_sagle MalcevRing.add_lie MalcevRing.lie_add
    MalcevRing.lie_self hsagle a b (MalcevBracketRing.toMalcev u) (MalcevBracketRing.toMalcev v)

private def malcevLinearized {M : Type*} [AddCommGroup M] [Bracket M M] (x w y z : M) : M :=
  malcevJacobian x y ⁅w, z⁆ + malcevJacobian w y ⁅x, z⁆ -
    ⁅malcevJacobian x y z, w⁆ - ⁅malcevJacobian w y z, x⁆

private lemma malcevLinearized_eq_zero {M : Type*} [MalcevRing M] (x w y z : M) :
    malcevLinearized x w y z = 0 := by
  have hxw := sub_eq_zero.mpr (MalcevRing.malcev_jacobi (x + w) y z)
  have hx := sub_eq_zero.mpr (MalcevRing.malcev_jacobi x y z)
  have hw := sub_eq_zero.mpr (MalcevRing.malcev_jacobi w y z)
  rw [MalcevRing.add_lie, MalcevRing.malcevJacobian_add_left, MalcevRing.malcevJacobian_add_right,
    MalcevRing.malcevJacobian_add_right, MalcevRing.malcevJacobian_add_left,
    MalcevRing.add_lie, MalcevRing.lie_add, MalcevRing.lie_add] at hxw
  have hlin : malcevLinearized x w y z =
      (malcevJacobian x y ⁅x, z⁆ + malcevJacobian x y ⁅w, z⁆ +
        (malcevJacobian w y ⁅x, z⁆ + malcevJacobian w y ⁅w, z⁆) -
        (⁅malcevJacobian x y z, x⁆ + ⁅malcevJacobian x y z, w⁆ +
          (⁅malcevJacobian w y z, x⁆ + ⁅malcevJacobian w y z, w⁆))) -
      (malcevJacobian x y ⁅x, z⁆ - ⁅malcevJacobian x y z, x⁆) -
      (malcevJacobian w y ⁅w, z⁆ - ⁅malcevJacobian w y z, w⁆) := by rw [malcevLinearized]; abel
  rw [hlin, hxw, hx, hw, sub_zero, sub_zero]

private lemma two_nsmul_sagleDefect_eq_malcevLinearized {M : Type*} [MalcevRing M]
    (x y z t : M) :
    (2 : ℕ) • sagleDefect x y z t =
      malcevLinearized x y z t - malcevLinearized x z t y + malcevLinearized x t y z := by
  simp only [malcevLinearized, malcevJacobian_apply, sagleDefect_apply, two_nsmul,
    MalcevRing.add_lie]
  have sk2 : ∀ a b c d : M, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = ⁅⁅c, d⁆, ⁅b, a⁆⁆ := fun a b c d ↦ by
    rw [MalcevRing.lie_skew ⁅a, b⁆ ⁅c, d⁆, MalcevRing.lie_skew a b, MalcevRing.lie_neg, neg_neg]
  have sk3a : ∀ a b c d : M, ⁅⁅a, ⁅b, c⁆⁆, d⁆ = ⁅⁅⁅c, b⁆, a⁆, d⁆ := fun a b c d ↦ by
    rw [MalcevRing.lie_skew a ⁅b, c⁆, MalcevRing.lie_skew b c, MalcevRing.neg_lie,
      MalcevRing.neg_lie, MalcevRing.neg_lie, neg_neg]
  have sk3b : ∀ a b c d : M, ⁅⁅⁅a, b⁆, c⁆, d⁆ = -⁅⁅⁅b, a⁆, c⁆, d⁆ := fun a b c d ↦ by
    rw [MalcevRing.lie_skew a b, MalcevRing.neg_lie, MalcevRing.neg_lie]
  rw [sk2 y z x t, sk2 t y x z, sk2 z t x y, sk3a z y t x, sk3b y t x z, sk3a z x t y,
    sk3b x t y z, sk3a t z y x, sk3b z y x t, sk3a t x y z, sk3b y x t z, sk3b x y t z,
    sk3a y t z x, sk3b t z x y, sk3a y x z t]
  abel

/-- **Sagle's theorem, part (ii) (2-torsion bound)**: in every Malcev ring `M` of arbitrary
characteristic, `(2 : ℕ) • sagleDefect x y z t = 0` for all `x, y, z, t : M`. -/
theorem MalcevRing.two_nsmul_sagleDefect_eq_zero {M : Type*} [MalcevRing M] (x y z t : M) :
    (2 : ℕ) • sagleDefect x y z t = 0 := by
  rw [two_nsmul_sagleDefect_eq_malcevLinearized, malcevLinearized_eq_zero,
    malcevLinearized_eq_zero, malcevLinearized_eq_zero, sub_zero, add_zero]

/-- In any Malcev ring `M` without additive torsion (`IsAddTorsionFree M`), Sagle's four-variable
identity `SatisfiesSagle M` holds unconditionally. -/
theorem MalcevRing.satisfiesSagle_of_isAddTorsionFree {M : Type*} [MalcevRing M]
    [IsAddTorsionFree M] : SatisfiesSagle M := fun x y z t ↦
  eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.zero_right _)
    (by rw [MalcevRing.two_nsmul_sagleDefect_eq_zero, smul_zero])

/-- In any Malcev `R`-algebra `M` with `2` invertible in `R` (`[Invertible (2 : R)]`), Sagle's
four-variable identity `SatisfiesSagle M` holds. -/
theorem MalcevAlgebra.satisfiesSagle_of_invertible_two (R : Type u) {M : Type v} [CommRing R]
    [Invertible (2 : R)] [MalcevRing M] [MalcevAlgebra R M] : SatisfiesSagle M := by
  intro x y z t
  have h2 : (2 : R) • sagleDefect x y z t = 0 := by
    have hcast : ((2 : ℕ) : R) • sagleDefect x y z t = 0 := by
      rw [Nat.cast_smul_eq_nsmul]; exact MalcevRing.two_nsmul_sagleDefect_eq_zero x y z t
    simpa only [Nat.cast_ofNat] using hcast
  calc
    sagleDefect x y z t = (⅟(2 : R) * (2 : R)) • sagleDefect x y z t := by
      rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • sagleDefect x y z t) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-- In any Malcev `R`-algebra `M` with `2` invertible in `R`, every `sagleInnerDer R a b` belongs
to `TauCeti.derivationLieAlgebra R (MalcevBracketRing M)`. -/
theorem MalcevAlgebra.sagleInnerDer_mem_derivationLieAlgebra_of_invertible_two (R : Type u)
    {M : Type v} [CommRing R] [Invertible (2 : R)] [MalcevRing M] [MalcevAlgebra R M]
    (a b : M) : sagleInnerDer R a b ∈ TauCeti.derivationLieAlgebra R (MalcevBracketRing M) :=
  sagleInnerDer_mem_derivationLieAlgebra_of_sagle R
    (MalcevAlgebra.satisfiesSagle_of_invertible_two R) a b

/-- In any additive-torsion-free Malcev `R`-algebra `M`, every `sagleInnerDer R a b` belongs to
`TauCeti.derivationLieAlgebra R (MalcevBracketRing M)`. -/
theorem MalcevAlgebra.sagleInnerDer_mem_derivationLieAlgebra_of_isAddTorsionFree (R : Type u)
    {M : Type v} [CommRing R] [MalcevRing M] [MalcevAlgebra R M] [IsAddTorsionFree M]
    (a b : M) : sagleInnerDer R a b ∈ TauCeti.derivationLieAlgebra R (MalcevBracketRing M) :=
  sagleInnerDer_mem_derivationLieAlgebra_of_sagle R
    MalcevRing.satisfiesSagle_of_isAddTorsionFree a b

end SagleIdentity

end
