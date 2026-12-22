module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Filippov $3$-Lie Rings and Algebras

This module develops the domain-agnostic algebraic theory of Filippov $3$-Lie rings and $3$-Lie
algebras over commutative semirings and commutative rings: core typeclasses and characteristic-free
$S_3$ skew-symmetry, bundled subalgebras, ideals, homomorphisms, equivalences, nominal quotients,
direct products, the center, subspace ternary brackets, derived ideals, and central-quotient basis
spanning.

## Main definitions

* `PaperLib.TernaryBracket`, `PaperLib.IsLie3Ring`, `PaperLib.IsLie3Algebra`,
  `PaperLib.IsLie3Abelian`: core ternary bracket and Filippov $3$-Lie typeclasses.
* `PaperLib.instIsLie3AlgebraInt`, `PaperLib.Lie3Algebra.alternatingMap`: canonical $\mathbb{Z}$-
  algebra structure and bundled alternating $3$-form.
* `PaperLib.Lie3Subalgebra`, `PaperLib.Lie3Ideal`, `PaperLib.Lie3Hom`, `PaperLib.Lie3Equiv`,
  `PaperLib.Lie3Ideal.Quotient`: subalgebras, ideals, homomorphisms, isomorphisms, and nominal
  quotients with universal descent `PaperLib.Lie3Ideal.Quotient.lift`.
* `PaperLib.Lie3Algebra.center`, `PaperLib.Lie3Algebra.bracketSubmodule`,
  `PaperLib.Lie3Algebra.derivedIdeal`: center ideal, subspace ternary bracket span, and derived
  ideal.

## Main results

* `PaperLib.IsLie3Algebra.of_smul_left`: smart constructor deriving full $R$-trilinearity from
  first-slot scalar compatibility and $S_3$ skew-symmetry.
* `PaperLib.lie3_perm`: characteristic-free $S_3$ signed equivariance of the ternary bracket.
* `PaperLib.Lie3Algebra.isLie3Abelian_quotient_iff`,
  `PaperLib.Lie3Algebra.isLie3Abelian_iff_derivedIdeal_eq_bot`: abelianization characterizations
  via the derived ideal.
* `PaperLib.Lie3Algebra.derivedIdeal_toSubmodule_eq_span_of_basis`,
  `PaperLib.Lie3Algebra.derivedIdeal_toSubmodule_eq_span_strictMono_of_basis`,
  `PaperLib.Lie3Algebra.isLie3Abelian_of_basis_le_two`: spanning of the derived ideal by lifted
  basis triples of `L ⧸ center R L` and automatic abelianness for central-quotient rank at most
  $2$.

## References

* V. T. Filippov, *$n$-Lie algebras*, Siberian Math. J. **26** (1985), no. 6, 879–891.
  DOI: `10.1007/bf00969110`.
* L. Takhtajan, *On foundation of the generalized Nambu mechanics*, Comm. Math. Phys. **160**
  (1994), no. 2, 295–315. DOI: `10.1007/bf02103278`.
* J. A. de Azcárraga and J. M. Izquierdo, *$n$-ary algebras: a review with applications*, J. Phys.
  A: Math. Theor. **43** (2010), no. 29, 293001. DOI: `10.1088/1751-8113/43/29/293001`.
* C. Laurent-Gengoux, A. Pichereau, and P. Vanhaecke, *Poisson Structures*, Springer Berlin
  Heidelberg, 2013. ISBN `978-3-642-31089-8`, DOI: `10.1007/978-3-642-31090-4`.
* P. Ye. Minaiev, O. O. Pypka, I. V. Shyshenko, *On some relationships between the center and
  the derived subalgebra in Poisson (2-3)-algebras*, arXiv:2404.17741 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Core Typeclasses and Notation -/

/-- Typeclass equipping a carrier `L` with a ternary bracket operation `⁅a, b, c⁆`. -/
class TernaryBracket (L : Type*) where
  /-- The ternary bracket of three elements of `L`. -/
  lie3 : L → L → L → L

/-- Ternary bracket notation `⁅a, b, c⁆` expanding to `TernaryBracket.lie3 a b c`. -/
scoped[PaperLib.TernaryBracket] notation "⁅" a ", " b ", " c "⁆" => TernaryBracket.lie3 a b c

open scoped TernaryBracket

/-- A Filippov $3$-Lie ring is an additive commutative group `L` equipped with a triadditive,
alternating ternary bracket satisfying the Filippov (fundamental) derivation identity. -/
class IsLie3Ring (L : Type*) [AddCommGroup L] [TernaryBracket L] : Prop where
  /-- Additivity of the ternary bracket in the first argument. -/
  protected add_lie3 : ∀ a₁ a₂ b c : L, ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆
  /-- Additivity of the ternary bracket in the middle argument. -/
  protected lie3_add_mid : ∀ a b₁ b₂ c : L, ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆
  /-- Additivity of the ternary bracket in the third argument. -/
  protected lie3_add : ∀ a b c₁ c₂ : L, ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆
  /-- Vanishing of the ternary bracket when the first and middle arguments coincide. -/
  protected lie3_self_left_mid : ∀ a c : L, ⁅a, a, c⁆ = 0
  /-- Vanishing of the ternary bracket when the first and third arguments coincide. -/
  protected lie3_self_left_right : ∀ a b : L, ⁅a, b, a⁆ = 0
  /-- Vanishing of the ternary bracket when the middle and third arguments coincide. -/
  protected lie3_self_mid_right : ∀ a b : L, ⁅a, b, b⁆ = 0
  /-- The Filippov (fundamental) identity asserting that right bracketing `⁅·, b, c⁆` acts as a
  derivation of the ternary bracket. -/
  protected filippov_lie3 : ∀ a₁ a₂ a₃ b c : L,
    ⁅⁅a₁, a₂, a₃⁆, b, c⁆ = ⁅⁅a₁, b, c⁆, a₂, a₃⁆ + ⁅a₁, ⁅a₂, b, c⁆, a₃⁆ + ⁅a₁, a₂, ⁅a₃, b, c⁆⁆

/-- A Filippov $3$-Lie algebra over a commutative semiring `R` is an `R`-module `L` carrying a
Filippov $3$-Lie ring structure whose ternary bracket is `R`-trilinear. -/
class IsLie3Algebra (R : Type*) (L : Type*) [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] : Prop extends IsLie3Ring L where
  /-- Compatibility of the ternary bracket with scalar multiplication in the first argument. -/
  protected smul_lie3 : ∀ (r : R) (a b c : L), ⁅r • a, b, c⁆ = r • ⁅a, b, c⁆
  /-- Compatibility of the ternary bracket with scalar multiplication in the middle argument. -/
  protected lie3_smul_mid : ∀ (r : R) (a b c : L), ⁅a, r • b, c⁆ = r • ⁅a, b, c⁆
  /-- Compatibility of the ternary bracket with scalar multiplication in the third argument. -/
  protected lie3_smul : ∀ (r : R) (a b c : L), ⁅a, b, r • c⁆ = r • ⁅a, b, c⁆

/-- A carrier `L` with zero and a ternary bracket is $3$-Lie abelian if all ternary brackets
vanish identically. -/
class IsLie3Abelian (L : Type*) [Zero L] [TernaryBracket L] : Prop where
  /-- Identical vanishing of the ternary bracket. -/
  protected lie3_eq_zero : ∀ a b c : L, ⁅a, b, c⁆ = 0

/-- Propositional unfolding equality for `IsLie3Abelian`. -/
theorem isLie3Abelian_def (L : Type*) [Zero L] [TernaryBracket L] :
    IsLie3Abelian L = ∀ a b c : L, ⁅a, b, c⁆ = 0 :=
  propext ⟨fun h ↦ h.lie3_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsLie3Abelian` by identical vanishing of the ternary bracket. -/
@[grind =] theorem isLie3Abelian_iff {L : Type*} [Zero L] [TernaryBracket L] :
    IsLie3Abelian L ↔ ∀ a b c : L, ⁅a, b, c⁆ = 0 :=
  ⟨fun h ↦ h.lie3_eq_zero, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem lie3_eq_zero_of_abelian {L : Type*} [Zero L] [TernaryBracket L]
    [IsLie3Abelian L] (a b c : L) : ⁅a, b, c⁆ = 0 :=
  IsLie3Abelian.lie3_eq_zero a b c

/-- Every subsingleton equipped with zero and a ternary bracket is $3$-Lie abelian. -/
instance instIsLie3AbelianOfSubsingleton {L : Type*} [Zero L] [TernaryBracket L] [Subsingleton L] :
    IsLie3Abelian L :=
  ⟨fun a b c ↦ Subsingleton.elim ⁅a, b, c⁆ 0⟩

/-- Trivial ternary bracket on `PUnit`. -/
instance PUnit.instTernaryBracket : TernaryBracket PUnit := ⟨fun _ _ _ ↦ 0⟩

/-- `PUnit` is a Filippov $3$-Lie ring. -/
instance PUnit.instIsLie3Ring : IsLie3Ring PUnit where
  add_lie3 _ _ _ _ := rfl; lie3_add_mid _ _ _ _ := rfl; lie3_add _ _ _ _ := rfl
  lie3_self_left_mid _ _ := rfl; lie3_self_left_right _ _ := rfl; lie3_self_mid_right _ _ := rfl
  filippov_lie3 _ _ _ _ _ := rfl

/-- `PUnit` is a Filippov $3$-Lie algebra over any commutative semiring `R`. -/
instance PUnit.instIsLie3Algebra (R : Type*) [CommSemiring R] : IsLie3Algebra R PUnit where
  smul_lie3 _ _ _ _ := rfl; lie3_smul_mid _ _ _ _ := rfl; lie3_smul _ _ _ _ := rfl

/-! ### 2. Additive, Scalar, and $S_3$ Skew-Symmetry Calculus -/

section Lie3RingCalculus

variable {L : Type*} [AddCommGroup L] [TernaryBracket L] [IsLie3Ring L]

@[simp, grind =] theorem add_lie3 (a₁ a₂ b c : L) : ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆ :=
  IsLie3Ring.add_lie3 a₁ a₂ b c

@[simp, grind =] theorem lie3_add_mid (a b₁ b₂ c : L) : ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆ :=
  IsLie3Ring.lie3_add_mid a b₁ b₂ c

@[simp, grind =] theorem lie3_add (a b c₁ c₂ : L) : ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆ :=
  IsLie3Ring.lie3_add a b c₁ c₂

@[simp, grind =] theorem lie3_self_left_mid (a c : L) : ⁅a, a, c⁆ = 0 :=
  IsLie3Ring.lie3_self_left_mid a c

@[simp, grind =] theorem lie3_self_left_right (a b : L) : ⁅a, b, a⁆ = 0 :=
  IsLie3Ring.lie3_self_left_right a b

@[simp, grind =] theorem lie3_self_mid_right (a b : L) : ⁅a, b, b⁆ = 0 :=
  IsLie3Ring.lie3_self_mid_right a b

/-- The Filippov (fundamental) derivation identity for a $3$-Lie ring. -/
theorem filippov_lie3 (a₁ a₂ a₃ b c : L) :
    ⁅⁅a₁, a₂, a₃⁆, b, c⁆ = ⁅⁅a₁, b, c⁆, a₂, a₃⁆ + ⁅a₁, ⁅a₂, b, c⁆, a₃⁆ + ⁅a₁, a₂, ⁅a₃, b, c⁆⁆ :=
  IsLie3Ring.filippov_lie3 a₁ a₂ a₃ b c

@[simp, grind =] theorem zero_lie3 (b c : L) : ⁅(0 : L), b, c⁆ = 0 :=
  add_left_cancel (by rw [← add_lie3, zero_add, add_zero])

@[simp, grind =] theorem lie3_zero_mid (a c : L) : ⁅a, (0 : L), c⁆ = 0 :=
  add_left_cancel (by rw [← lie3_add_mid, zero_add, add_zero])

@[simp, grind =] theorem lie3_zero (a b : L) : ⁅a, b, (0 : L)⁆ = 0 :=
  add_left_cancel (by rw [← lie3_add, zero_add, add_zero])

@[simp, grind =] theorem neg_lie3 (a b c : L) : ⁅-a, b, c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left (by rw [← add_lie3, neg_add_cancel, zero_lie3])

@[simp, grind =] theorem lie3_neg_mid (a b c : L) : ⁅a, -b, c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left (by rw [← lie3_add_mid, neg_add_cancel, lie3_zero_mid])

@[simp, grind =] theorem lie3_neg (a b c : L) : ⁅a, b, -c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left (by rw [← lie3_add, neg_add_cancel, lie3_zero])

@[simp, grind =] theorem sub_lie3 (a₁ a₂ b c : L) : ⁅a₁ - a₂, b, c⁆ = ⁅a₁, b, c⁆ - ⁅a₂, b, c⁆ := by
  rw [sub_eq_add_neg, add_lie3, neg_lie3, ← sub_eq_add_neg]

@[simp, grind =] theorem lie3_sub_mid (a b₁ b₂ c : L) :
    ⁅a, b₁ - b₂, c⁆ = ⁅a, b₁, c⁆ - ⁅a, b₂, c⁆ := by
  rw [sub_eq_add_neg, lie3_add_mid, lie3_neg_mid, ← sub_eq_add_neg]

@[simp, grind =] theorem lie3_sub (a b c₁ c₂ : L) : ⁅a, b, c₁ - c₂⁆ = ⁅a, b, c₁⁆ - ⁅a, b, c₂⁆ := by
  rw [sub_eq_add_neg, lie3_add, lie3_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem nsmul_lie3 (n : ℕ) (a b c : L) : ⁅n • a, b, c⁆ = n • ⁅a, b, c⁆ :=
  map_nsmul (AddMonoidHom.mk' (fun x ↦ ⁅x, b, c⁆) fun x y ↦ add_lie3 x y b c) n a

@[simp, grind =] theorem lie3_nsmul_mid (n : ℕ) (a b c : L) : ⁅a, n • b, c⁆ = n • ⁅a, b, c⁆ :=
  map_nsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, x, c⁆) fun x y ↦ lie3_add_mid a x y c) n b

@[simp, grind =] theorem lie3_nsmul (n : ℕ) (a b c : L) : ⁅a, b, n • c⁆ = n • ⁅a, b, c⁆ :=
  map_nsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, b, x⁆) fun x y ↦ lie3_add a b x y) n c

/-- Integer scalar multiplication pulls out of the first argument of the ternary bracket. -/
@[grind =] theorem zsmul_lie3 (n : ℤ) (a b c : L) : ⁅n • a, b, c⁆ = n • ⁅a, b, c⁆ :=
  map_zsmul (AddMonoidHom.mk' (fun x ↦ ⁅x, b, c⁆) fun x y ↦ add_lie3 x y b c) n a

/-- Integer scalar multiplication pulls out of the middle argument of the ternary bracket. -/
@[grind =] theorem lie3_zsmul_mid (n : ℤ) (a b c : L) : ⁅a, n • b, c⁆ = n • ⁅a, b, c⁆ :=
  map_zsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, x, c⁆) fun x y ↦ lie3_add_mid a x y c) n b

/-- Integer scalar multiplication pulls out of the third argument of the ternary bracket. -/
@[grind =] theorem lie3_zsmul (n : ℤ) (a b c : L) : ⁅a, b, n • c⁆ = n • ⁅a, b, c⁆ :=
  map_zsmul (AddMonoidHom.mk' (fun x ↦ ⁅a, b, x⁆) fun x y ↦ lie3_add a b x y) n c

/-- Finite sums distribute through the first argument of the ternary bracket. -/
theorem sum_lie3 {ι : Type*} (s : Finset ι) (f : ι → L) (b c : L) :
    ⁅∑ i ∈ s, f i, b, c⁆ = ∑ i ∈ s, ⁅f i, b, c⁆ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⁅x, b, c⁆) fun x y ↦ add_lie3 x y b c) f s

/-- Finite sums distribute through the middle argument of the ternary bracket. -/
theorem lie3_sum_mid {ι : Type*} (s : Finset ι) (f : ι → L) (a c : L) :
    ⁅a, ∑ i ∈ s, f i, c⁆ = ∑ i ∈ s, ⁅a, f i, c⁆ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⁅a, x, c⁆) fun x y ↦ lie3_add_mid a x y c) f s

/-- Finite sums distribute through the third argument of the ternary bracket. -/
theorem lie3_sum {ι : Type*} (s : Finset ι) (f : ι → L) (a b : L) :
    ⁅a, b, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, b, f i⁆ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⁅a, b, x⁆) fun x y ↦ lie3_add a b x y) f s

/-- Every Filippov $3$-Lie ring is canonically a Filippov $3$-Lie algebra over `ℤ`. -/
instance instIsLie3AlgebraInt : IsLie3Algebra ℤ L where
  smul_lie3 := zsmul_lie3
  lie3_smul_mid := lie3_zsmul_mid
  lie3_smul := lie3_zsmul

/-- Swapping the first and middle arguments negates the ternary bracket (characteristic-free). -/
theorem lie3_swap_left_mid (a b c : L) : ⁅b, a, c⁆ = -⁅a, b, c⁆ := by
  have h := lie3_self_left_mid (a + b) c
  rw [add_lie3, lie3_add_mid, lie3_add_mid, lie3_self_left_mid, lie3_self_left_mid,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Swapping the first and third arguments negates the ternary bracket (characteristic-free). -/
theorem lie3_swap_left_right (a b c : L) : ⁅c, b, a⁆ = -⁅a, b, c⁆ := by
  have h := lie3_self_left_right (a + c) b
  rw [add_lie3, lie3_add, lie3_add, lie3_self_left_right, lie3_self_left_right,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Swapping the middle and third arguments negates the ternary bracket (characteristic-free). -/
theorem lie3_swap_mid_right (a b c : L) : ⁅a, c, b⁆ = -⁅a, b, c⁆ := by
  have h := lie3_self_mid_right a (b + c)
  rw [lie3_add_mid, lie3_add, lie3_add, lie3_self_mid_right, lie3_self_mid_right,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Even cyclic permutation `(a, b, c) ↦ (b, c, a)` preserves the ternary bracket. -/
theorem lie3_cyclic (a b c : L) : ⁅b, c, a⁆ = ⁅a, b, c⁆ := by
  rw [lie3_swap_mid_right b a c, lie3_swap_left_mid a b c, neg_neg]

/-- Double cyclic permutation `(a, b, c) ↦ (c, a, b)` preserves the ternary bracket. -/
theorem lie3_cyclic_twice (a b c : L) : ⁅c, a, b⁆ = ⁅a, b, c⁆ := by
  rw [lie3_cyclic c a b, lie3_cyclic b c a]

/-- If `v : Fin 3 → L` is not injective, then `⁅v 0, v 1, v 2⁆ = 0`. -/
theorem lie3_eq_zero_of_not_injective {v : Fin 3 → L} (hv : ¬ Function.Injective v) :
    ⁅v 0, v 1, v 2⁆ = 0 := by
  rw [Function.Injective] at hv
  push Not at hv
  rcases hv with ⟨i, j, hij_eq, hij_ne⟩
  fin_cases i <;> fin_cases j
  · exact False.elim (hij_ne rfl)
  · exact hij_eq ▸ lie3_self_left_mid (v 0) (v 2)
  · exact hij_eq ▸ lie3_self_left_right (v 0) (v 1)
  · exact hij_eq.symm ▸ lie3_self_left_mid (v 0) (v 2)
  · exact False.elim (hij_ne rfl)
  · exact hij_eq ▸ lie3_self_mid_right (v 0) (v 1)
  · exact hij_eq.symm ▸ lie3_self_left_right (v 0) (v 1)
  · exact hij_eq.symm ▸ lie3_self_mid_right (v 0) (v 1)
  · exact False.elim (hij_ne rfl)

end Lie3RingCalculus

section Lie3AlgebraCalculus

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Algebra R L]

@[simp, grind =] theorem smul_lie3 (r : R) (a b c : L) : ⁅r • a, b, c⁆ = r • ⁅a, b, c⁆ :=
  IsLie3Algebra.smul_lie3 r a b c

@[simp, grind =] theorem lie3_smul_mid (r : R) (a b c : L) : ⁅a, r • b, c⁆ = r • ⁅a, b, c⁆ :=
  IsLie3Algebra.lie3_smul_mid r a b c

@[simp, grind =] theorem lie3_smul (r : R) (a b c : L) : ⁅a, b, r • c⁆ = r • ⁅a, b, c⁆ :=
  IsLie3Algebra.lie3_smul r a b c

end Lie3AlgebraCalculus

/-- Smart constructor building `IsLie3Algebra R L` from `IsLie3Ring L` and scalar compatibility in
the first slot alone, deriving the middle and third slots by $S_3$ skew-symmetry. -/
theorem IsLie3Algebra.of_smul_left {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Ring L]
    (hsmul : ∀ (r : R) (a b c : L), ⁅r • a, b, c⁆ = r • ⁅a, b, c⁆) :
    IsLie3Algebra R L where
  smul_lie3 := hsmul
  lie3_smul_mid r a b c := by
    rw [lie3_swap_left_mid (r • b) a c, hsmul, ← smul_neg, ← lie3_swap_left_mid b a c]
  lie3_smul r a b c := by
    rw [← lie3_cyclic_twice a b (r • c), hsmul, lie3_cyclic_twice]

namespace Lie3Algebra

/-- The ternary bracket of a $3$-Lie algebra `L` over `R` bundled as an `R`-multilinear alternating
map `L [⋀^Fin 3]→ₗ[R] L`. -/
@[expose] def alternatingMap (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Algebra R L] : L [⋀^Fin 3]→ₗ[R] L where
  toFun v := ⁅v 0, v 1, v 2⁆
  map_update_add' m i x y := by
    cases Subsingleton.elim ‹DecidableEq (Fin 3)› (instDecidableEqFin 3)
    fin_cases i
    · exact add_lie3 x y (m 1) (m 2)
    · exact lie3_add_mid (m 0) x y (m 2)
    · exact lie3_add (m 0) (m 1) x y
  map_update_smul' m i r x := by
    cases Subsingleton.elim ‹DecidableEq (Fin 3)› (instDecidableEqFin 3)
    fin_cases i
    · exact smul_lie3 r x (m 1) (m 2)
    · exact lie3_smul_mid r (m 0) x (m 2)
    · exact lie3_smul r (m 0) (m 1) x
  map_eq_zero_of_eq' v _ _ hv hij :=
    lie3_eq_zero_of_not_injective fun hinj ↦ hij (hinj hv)

/-- Definitional unfolding of `Lie3Algebra.alternatingMap`. -/
theorem alternatingMap_def (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Algebra R L] (v : Fin 3 → L) :
    alternatingMap R L v = ⁅v 0, v 1, v 2⁆ := rfl

@[simp, grind =] theorem alternatingMap_apply {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] [IsLie3Algebra R L] (v : Fin 3 → L) :
    alternatingMap R L v = ⁅v 0, v 1, v 2⁆ := rfl

end Lie3Algebra

/-- Permuting the three inputs of the ternary bracket by `σ ∈ S₃` multiplies the result by the sign
of `σ`. -/
theorem lie3_perm {L : Type*} [AddCommGroup L] [TernaryBracket L] [IsLie3Ring L]
    (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → L) :
    ⁅v (σ 0), v (σ 1), v (σ 2)⁆ = Equiv.Perm.sign σ • ⁅v 0, v 1, v 2⁆ :=
  (Lie3Algebra.alternatingMap ℤ L).map_perm v σ

/-! ### 3. Subalgebras, Ideals, Morphisms, Equivalences, Nominal Quotients, and Direct Products -/

/-- A $3$-Lie subalgebra of an `R`-module `L` equipped with a ternary bracket is an `R`-submodule
closed under the ternary bracket. -/
structure Lie3Subalgebra (R L : Type*) [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] extends Submodule R L where
  /-- Closure of the carrier under the ternary bracket. -/
  lie3_mem' : ∀ {a b c : L}, a ∈ carrier → b ∈ carrier → c ∈ carrier → ⁅a, b, c⁆ ∈ carrier

/-- The underlying `R`-submodule of a `Lie3Subalgebra`. -/
add_decl_doc Lie3Subalgebra.toSubmodule

namespace Lie3Subalgebra

section Semiring

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- `SetLike` structure viewing a `Lie3Subalgebra` as a subset of `L`. -/
instance instSetLike : SetLike (Lie3Subalgebra R L) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨⟨⟩, _⟩; rcases S₂ with ⟨⟨⟩, _⟩
    congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `Lie3Subalgebra R L`. -/
instance instPartialOrder : PartialOrder (Lie3Subalgebra R L) :=
  .ofSetLike (Lie3Subalgebra R L)

/-- `AddSubmonoidClass` instance for `Lie3Subalgebra R L`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (Lie3Subalgebra R L) L where
  zero_mem S := S.zero_mem'
  add_mem {S} := S.add_mem'

/-- `SMulMemClass` instance for `Lie3Subalgebra R L`. -/
instance instSMulMemClass : SMulMemClass (Lie3Subalgebra R L) R L where
  smul_mem {S} := S.smul_mem'

/-- Coercion from a `Lie3Subalgebra` to its underlying `Submodule`. -/
scoped instance instCoeToSubmodule :
    Coe (Lie3Subalgebra R L) (Submodule R L) := ⟨Lie3Subalgebra.toSubmodule⟩

@[simp, grind =] theorem mem_toSubmodule (S : Lie3Subalgebra R L) {x : L} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

@[simp] theorem coe_toSubmodule (S : Lie3Subalgebra R L) : (S.toSubmodule : Set L) = S := rfl

/-- `Lie3Subalgebra.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : Lie3Subalgebra R L → Submodule R L) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : Submodule R L → Set L) h)

@[simp] theorem toSubmodule_inj {S₁ S₂ : Lie3Subalgebra R L} :
    S₁.toSubmodule = S₂.toSubmodule ↔ S₁ = S₂ := toSubmodule_injective.eq_iff

@[ext] theorem ext {S₁ S₂ : Lie3Subalgebra R L} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Closure of a `Lie3Subalgebra` under the ternary bracket. -/
theorem lie3_mem (S : Lie3Subalgebra R L) {a b c : L} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ⁅a, b, c⁆ ∈ S :=
  S.lie3_mem' ha hb hc

/-- Induced ternary bracket on a `Lie3Subalgebra`. -/
instance instTernaryBracket (S : Lie3Subalgebra R L) : TernaryBracket S where
  lie3 a b c := ⟨⁅a.val, b.val, c.val⁆, S.lie3_mem a.property b.property c.property⟩

@[simp, norm_cast, grind =] theorem coe_lie3 (S : Lie3Subalgebra R L) (a b c : S) :
    (↑⁅a, b, c⁆ : L) = ⁅(a : L), (b : L), (c : L)⁆ := rfl

/-- Top `Lie3Subalgebra` consisting of the whole ambient module `L`. -/
instance instTop : Top (Lie3Subalgebra R L) where
  top := { (⊤ : Submodule R L) with lie3_mem' := fun _ _ _ ↦ trivial }

/-- `Lie3Subalgebra R L` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (Lie3Subalgebra R L) := ⟨⊤⟩

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : Lie3Subalgebra R L) := trivial

@[simp] theorem top_toSubmodule : (⊤ : Lie3Subalgebra R L).toSubmodule = ⊤ := rfl

/-- Binary intersection (`⊓`) of `Lie3Subalgebra`s. -/
instance instMin : Min (Lie3Subalgebra R L) where
  min S₁ S₂ :=
    { S₁.toSubmodule ⊓ S₂.toSubmodule with
      lie3_mem' := fun ha hb hc ↦ ⟨S₁.lie3_mem ha.1 hb.1 hc.1, S₂.lie3_mem ha.2 hb.2 hc.2⟩ }

@[simp, grind =] theorem mem_inf {S₁ S₂ : Lie3Subalgebra R L} {x : L} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

@[simp] theorem inf_toSubmodule (S₁ S₂ : Lie3Subalgebra R L) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl

/-- Arbitrary intersection (`sInf`) of a set of `Lie3Subalgebra`s. -/
instance instInfSet : InfSet (Lie3Subalgebra R L) where
  sInf s :=
    { ⨅ S ∈ s, S.toSubmodule with
      lie3_mem' := fun {a b c} ha hb hc ↦ by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, Submodule.mem_iInf] at ha hb hc ⊢
        exact fun S hS ↦ S.lie3_mem (ha S hS) (hb S hS) (hc S hS) }

@[simp, grind =] theorem mem_sInf {s : Set (Lie3Subalgebra R L)} {x : L} :
    x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S := by
  change x ∈ (⨅ S ∈ s, S.toSubmodule : Submodule R L) ↔ ∀ S ∈ s, x ∈ S
  simp

@[simp] theorem sInf_toSubmodule (s : Set (Lie3Subalgebra R L)) :
    (sInf s).toSubmodule = ⨅ S ∈ s, S.toSubmodule := rfl

/-- Zero (`⊥`) `Lie3Subalgebra` when `L` is a $3$-Lie ring. -/
instance instBot [IsLie3Ring L] : Bot (Lie3Subalgebra R L) where
  bot :=
    { (⊥ : Submodule R L) with
      lie3_mem' := fun {a _ _} ha _ _ ↦ by
        change ⁅a, _, _⁆ ∈ (⊥ : Submodule R L)
        have ha0 : a = 0 := (Submodule.mem_bot R).mp ha
        rw [ha0, zero_lie3]; exact zero_mem _ }

@[simp, grind =] theorem mem_bot [IsLie3Ring L] {x : L} :
    x ∈ (⊥ : Lie3Subalgebra R L) ↔ x = 0 := Submodule.mem_bot R

@[simp] theorem bot_toSubmodule [IsLie3Ring L] :
    (⊥ : Lie3Subalgebra R L).toSubmodule = ⊥ := rfl

/-- Complete lattice structure on `Lie3Subalgebra R L`. -/
instance instCompleteLattice [IsLie3Ring L] : CompleteLattice (Lie3Subalgebra R L) :=
  { completeLatticeOfInf (Lie3Subalgebra R L) fun _ ↦
      ⟨fun S hS _ hx ↦ (mem_sInf.mp hx) S hS,
       fun _ hT _ hx ↦ mem_sInf.mpr fun _ hS ↦ hT hS hx⟩ with
    bot := ⊥
    bot_le := fun S _ hx ↦ (mem_bot.mp hx) ▸ zero_mem S
    top := ⊤
    le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·)
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right }

end Semiring

section Ring

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- Over a commutative ring `R`, every `Lie3Subalgebra R L` is an additive subgroup of `L`. -/
instance instAddSubgroupClass : AddSubgroupClass (Lie3Subalgebra R L) L where
  neg_mem {S} x hx := show -x ∈ S.toSubmodule from neg_mem hx

/-- A `Lie3Subalgebra` of a Filippov $3$-Lie ring over a commutative ring is itself a Filippov
$3$-Lie ring. -/
instance instIsLie3Ring [IsLie3Ring L] (S : Lie3Subalgebra R L) : IsLie3Ring S where
  add_lie3 a₁ a₂ b c := Subtype.ext (add_lie3 a₁.val a₂.val b.val c.val)
  lie3_add_mid a b₁ b₂ c := Subtype.ext (lie3_add_mid a.val b₁.val b₂.val c.val)
  lie3_add a b c₁ c₂ := Subtype.ext (lie3_add a.val b.val c₁.val c₂.val)
  lie3_self_left_mid a c := Subtype.ext (lie3_self_left_mid a.val c.val)
  lie3_self_left_right a b := Subtype.ext (lie3_self_left_right a.val b.val)
  lie3_self_mid_right a b := Subtype.ext (lie3_self_mid_right a.val b.val)
  filippov_lie3 a₁ a₂ a₃ b c := Subtype.ext (filippov_lie3 a₁.val a₂.val a₃.val b.val c.val)

/-- A `Lie3Subalgebra` of a Filippov $3$-Lie algebra over a commutative ring `R` is itself a
Filippov $3$-Lie algebra over `R`. -/
instance instIsLie3Algebra [IsLie3Algebra R L] (S : Lie3Subalgebra R L) : IsLie3Algebra R S where
  smul_lie3 r a b c := Subtype.ext (smul_lie3 r a.val b.val c.val)
  lie3_smul_mid r a b c := Subtype.ext (lie3_smul_mid r a.val b.val c.val)
  lie3_smul r a b c := Subtype.ext (lie3_smul r a.val b.val c.val)

end Ring

end Lie3Subalgebra

/-- A $3$-Lie ideal of an `R`-module `L` equipped with a ternary bracket is an `R`-submodule
absorbing ternary brackets whenever the first input lies in the ideal. -/
structure Lie3Ideal (R L : Type*) [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] extends Submodule R L where
  /-- Absorption of ternary brackets when the first argument belongs to the ideal. -/
  lie3_mem' : ∀ {a : L} (b c : L), a ∈ carrier → ⁅a, b, c⁆ ∈ carrier

/-- The underlying `R`-submodule of a `Lie3Ideal`. -/
add_decl_doc Lie3Ideal.toSubmodule

namespace Lie3Ideal

section Semiring

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- `SetLike` structure viewing a `Lie3Ideal` as a subset of `L`. -/
instance instSetLike : SetLike (Lie3Ideal R L) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩, _⟩; rcases I₂ with ⟨⟨⟩, _⟩
    congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `Lie3Ideal R L`. -/
instance instPartialOrder : PartialOrder (Lie3Ideal R L) := .ofSetLike (Lie3Ideal R L)

/-- `AddSubmonoidClass` instance for `Lie3Ideal R L`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (Lie3Ideal R L) L where
  zero_mem I := I.zero_mem'
  add_mem {I} := I.add_mem'

/-- `SMulMemClass` instance for `Lie3Ideal R L`. -/
instance instSMulMemClass : SMulMemClass (Lie3Ideal R L) R L where
  smul_mem {I} := I.smul_mem'

/-- Coercion from a `Lie3Ideal` to its underlying `Submodule`. -/
scoped instance instCoeToSubmodule :
    Coe (Lie3Ideal R L) (Submodule R L) := ⟨Lie3Ideal.toSubmodule⟩

@[simp, grind =] theorem mem_toSubmodule (I : Lie3Ideal R L) {x : L} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp] theorem coe_toSubmodule (I : Lie3Ideal R L) : (I.toSubmodule : Set L) = I := rfl

/-- `Lie3Ideal.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : Lie3Ideal R L → Submodule R L) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : Submodule R L → Set L) h)

@[simp] theorem toSubmodule_inj {I₁ I₂ : Lie3Ideal R L} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ := toSubmodule_injective.eq_iff

@[ext] theorem ext {I₁ I₂ : Lie3Ideal R L} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Ideal absorption in the first slot of the ternary bracket. -/
theorem lie3_mem_left (I : Lie3Ideal R L) {a : L} (ha : a ∈ I) (b c : L) : ⁅a, b, c⁆ ∈ I :=
  I.lie3_mem' b c ha

/-- Ideal absorption in the middle slot of the ternary bracket (via even cyclic permutation). -/
theorem lie3_mem_mid [IsLie3Ring L] (I : Lie3Ideal R L) {b : L} (hb : b ∈ I) (a c : L) :
    ⁅a, b, c⁆ ∈ I := by
  rw [← lie3_cyclic a b c]; exact I.lie3_mem' c a hb

/-- Ideal absorption in the third slot of the ternary bracket (via even cyclic permutation). -/
theorem lie3_mem_right [IsLie3Ring L] (I : Lie3Ideal R L) {c : L} (hc : c ∈ I) (a b : L) :
    ⁅a, b, c⁆ ∈ I := by
  rw [← lie3_cyclic_twice a b c]; exact I.lie3_mem' a b hc

/-- Every `Lie3Ideal` is a `Lie3Subalgebra`. -/
@[expose, coe] def toLie3Subalgebra (I : Lie3Ideal R L) : Lie3Subalgebra R L where
  toSubmodule := I.toSubmodule
  lie3_mem' ha _ _ := I.lie3_mem' _ _ ha

/-- Coercion from `Lie3Ideal R L` to `Lie3Subalgebra R L`. -/
instance instCoeToLie3Subalgebra : Coe (Lie3Ideal R L) (Lie3Subalgebra R L) :=
  ⟨toLie3Subalgebra⟩

@[simp, grind =] theorem mem_toLie3Subalgebra (I : Lie3Ideal R L) {x : L} :
    x ∈ I.toLie3Subalgebra ↔ x ∈ I := Iff.rfl

@[simp] theorem toLie3Subalgebra_toSubmodule (I : Lie3Ideal R L) :
    I.toLie3Subalgebra.toSubmodule = I.toSubmodule := rfl

/-- Induced ternary bracket on a `Lie3Ideal`. -/
instance instTernaryBracket (I : Lie3Ideal R L) : TernaryBracket I where
  lie3 a b c := ⟨⁅a.val, b.val, c.val⁆, I.lie3_mem_left a.property b.val c.val⟩

@[simp, norm_cast, grind =] theorem coe_lie3 (I : Lie3Ideal R L) (a b c : I) :
    (↑⁅a, b, c⁆ : L) = ⁅(a : L), (b : L), (c : L)⁆ := rfl

/-- Top `Lie3Ideal` consisting of the whole ambient module `L`. -/
instance instTop : Top (Lie3Ideal R L) where
  top := { (⊤ : Submodule R L) with lie3_mem' := fun _ _ _ ↦ trivial }

/-- `Lie3Ideal R L` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (Lie3Ideal R L) := ⟨⊤⟩

@[simp] theorem mem_top (x : L) : x ∈ (⊤ : Lie3Ideal R L) := trivial

@[simp] theorem top_toSubmodule : (⊤ : Lie3Ideal R L).toSubmodule = ⊤ := rfl

/-- Binary intersection (`⊓`) of `Lie3Ideal`s. -/
instance instMin : Min (Lie3Ideal R L) where
  min I₁ I₂ :=
    { I₁.toSubmodule ⊓ I₂.toSubmodule with
      lie3_mem' := fun b c ha ↦ ⟨I₁.lie3_mem_left ha.1 b c, I₂.lie3_mem_left ha.2 b c⟩ }

@[simp, grind =] theorem mem_inf {I₁ I₂ : Lie3Ideal R L} {x : L} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

@[simp] theorem inf_toSubmodule (I₁ I₂ : Lie3Ideal R L) :
    (I₁ ⊓ I₂).toSubmodule = I₁.toSubmodule ⊓ I₂.toSubmodule := rfl

/-- Zero (`⊥`) `Lie3Ideal` when `L` is a $3$-Lie ring. -/
instance instBot [IsLie3Ring L] : Bot (Lie3Ideal R L) where
  bot :=
    { (⊥ : Submodule R L) with
      lie3_mem' := fun {a} b c ha ↦ by
        change ⁅a, b, c⁆ ∈ (⊥ : Submodule R L)
        have ha0 : a = 0 := (Submodule.mem_bot R).mp ha
        rw [ha0, zero_lie3]; exact zero_mem _ }

@[simp, grind =] theorem mem_bot [IsLie3Ring L] {x : L} :
    x ∈ (⊥ : Lie3Ideal R L) ↔ x = 0 := Submodule.mem_bot R

@[simp] theorem bot_toSubmodule [IsLie3Ring L] :
    (⊥ : Lie3Ideal R L).toSubmodule = ⊥ := rfl

/-- Supremum (`⊔`) of two `Lie3Ideal`s, with underlying submodule `I.toSubmodule ⊔ J.toSubmodule`.
-/
instance instMax [IsLie3Ring L] : Max (Lie3Ideal R L) where
  max I J :=
    { I.toSubmodule ⊔ J.toSubmodule with
      lie3_mem' := fun {a} b c ha ↦ by
        change ⁅a, b, c⁆ ∈ I.toSubmodule ⊔ J.toSubmodule
        rcases Submodule.mem_sup.mp ha with ⟨y, hy, z, hz, rfl⟩
        exact Submodule.mem_sup.mpr
          ⟨⁅y, b, c⁆, I.lie3_mem_left hy b c, ⁅z, b, c⁆, J.lie3_mem_left hz b c,
           (add_lie3 y z b c).symm⟩ }

/-- Sum `I + J` of two `Lie3Ideal`s, coinciding with `I ⊔ J`. -/
instance instAdd [IsLie3Ring L] : Add (Lie3Ideal R L) where
  add I J := I ⊔ J

/-- Addition of `Lie3Ideal`s equals their supremum. -/
theorem add_eq_sup [IsLie3Ring L] (I J : Lie3Ideal R L) : I + J = I ⊔ J := rfl

@[simp] theorem sup_toSubmodule [IsLie3Ring L] (I J : Lie3Ideal R L) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl

@[simp] theorem add_toSubmodule [IsLie3Ring L] (I J : Lie3Ideal R L) :
    (I + J).toSubmodule = I.toSubmodule + J.toSubmodule := rfl

end Semiring

section Ring

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- Over a commutative ring `R`, every `Lie3Ideal R L` is an additive subgroup of `L`. -/
instance instAddSubgroupClass : AddSubgroupClass (Lie3Ideal R L) L where
  neg_mem {I} x hx := show -x ∈ I.toSubmodule from neg_mem hx

/-- A `Lie3Ideal` of a Filippov $3$-Lie ring over a commutative ring is itself a Filippov $3$-Lie
ring. -/
instance instIsLie3Ring [IsLie3Ring L] (I : Lie3Ideal R L) : IsLie3Ring I :=
  inferInstanceAs (IsLie3Ring I.toLie3Subalgebra)

/-- A `Lie3Ideal` of a Filippov $3$-Lie algebra over a commutative ring `R` is itself a Filippov
$3$-Lie algebra over `R`. -/
instance instIsLie3Algebra [IsLie3Algebra R L] (I : Lie3Ideal R L) : IsLie3Algebra R I :=
  inferInstanceAs (IsLie3Algebra R I.toLie3Subalgebra)

end Ring

end Lie3Ideal

/-- An `R`-linear homomorphism of modules carrying ternary brackets that preserves the ternary
bracket. -/
structure Lie3Hom (R L₁ L₂ : Type*) [CommSemiring R]
    [AddCommGroup L₁] [Module R L₁] [TernaryBracket L₁]
    [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂] extends L₁ →ₗ[R] L₂ where
  /-- Preservation of the ternary bracket. -/
  map_lie3' : ∀ a b c : L₁, toFun ⁅a, b, c⁆ = ⁅toFun a, toFun b, toFun c⁆

/-- The underlying `R`-linear map of a `Lie3Hom`. -/
add_decl_doc Lie3Hom.toLinearMap

namespace Lie3Hom

variable {R L₁ L₂ L₃ : Type*} [CommSemiring R]
  [AddCommGroup L₁] [Module R L₁] [TernaryBracket L₁]
  [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂]
  [AddCommGroup L₃] [Module R L₃] [TernaryBracket L₃]

attribute [coe] Lie3Hom.toLinearMap

/-- Coercion from `Lie3Hom R L₁ L₂` to `L₁ →ₗ[R] L₂`. -/
instance instCoeToLinearMap : CoeOut (Lie3Hom R L₁ L₂) (L₁ →ₗ[R] L₂) :=
  ⟨Lie3Hom.toLinearMap⟩

/-- `FunLike` instance on `Lie3Hom R L₁ L₂`. -/
instance instFunLike : FunLike (Lie3Hom R L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `Lie3Hom R L₁ L₂`. -/
instance instLinearMapClass : LinearMapClass (Lie3Hom R L₁ L₂) R L₁ L₂ where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

@[simp] theorem toFun_eq_coe (f : Lie3Hom R L₁ L₂) : f.toFun = ⇑f := rfl

@[simp, norm_cast] theorem coe_toLinearMap (f : Lie3Hom R L₁ L₂) : ⇑(f : L₁ →ₗ[R] L₂) = f := rfl

@[simp] theorem mk_apply (f : L₁ →ₗ[R] L₂) (h) (x : L₁) : (⟨f, h⟩ : Lie3Hom R L₁ L₂) x = f x := rfl

@[simp, grind =] theorem map_lie3 (f : Lie3Hom R L₁ L₂) (a b c : L₁) :
    f ⁅a, b, c⁆ = ⁅f a, f b, f c⁆ := f.map_lie3' a b c

@[ext] theorem ext {f g : Lie3Hom R L₁ L₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Identity homomorphism on `L₁`. -/
@[expose] def id : Lie3Hom R L₁ L₁ := ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩

@[simp, norm_cast] theorem coe_id : ⇑(id : Lie3Hom R L₁ L₁) = _root_.id := rfl

/-- Pointwise evaluation of `Lie3Hom.id`. -/
theorem id_apply (x : L₁) : (id : Lie3Hom R L₁ L₁) x = x := rfl

@[simp] theorem id_toLinearMap : (id : Lie3Hom R L₁ L₁).toLinearMap = LinearMap.id := rfl

/-- Composition of `Lie3Hom`s. -/
@[expose] def comp (g : Lie3Hom R L₂ L₃) (f : Lie3Hom R L₁ L₂) : Lie3Hom R L₁ L₃ :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun _ _ _ ↦ by simp⟩

@[simp, norm_cast] theorem coe_comp (g : Lie3Hom R L₂ L₃) (f : Lie3Hom R L₁ L₂) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of `Lie3Hom.comp`. -/
theorem comp_apply (g : Lie3Hom R L₂ L₃) (f : Lie3Hom R L₁ L₂) (x : L₁) :
    g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : Lie3Hom R L₁ L₂) : f.comp id = f := rfl

@[simp] theorem id_comp (f : Lie3Hom R L₁ L₂) : id.comp f = f := rfl

/-- Associativity of composition of `Lie3Hom`s. -/
theorem comp_assoc {L₄ : Type*} [AddCommGroup L₄] [Module R L₄] [TernaryBracket L₄]
    (h : Lie3Hom R L₃ L₄) (g : Lie3Hom R L₂ L₃) (f : Lie3Hom R L₁ L₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Zero homomorphism into a $3$-Lie ring. -/
instance instZero [IsLie3Ring L₂] : Zero (Lie3Hom R L₁ L₂) :=
  ⟨{ (0 : L₁ →ₗ[R] L₂) with map_lie3' := fun _ _ _ ↦ (zero_lie3 0 0).symm }⟩

/-- `Lie3Hom R L₁ L₂` is inhabited by `0` when `L₂` is a $3$-Lie ring. -/
instance instInhabited [IsLie3Ring L₂] : Inhabited (Lie3Hom R L₁ L₂) := ⟨0⟩

@[simp] theorem zero_apply [IsLie3Ring L₂] (x : L₁) : (0 : Lie3Hom R L₁ L₂) x = 0 := rfl

/-- The kernel of a `Lie3Hom` into a $3$-Lie ring, bundled as a `Lie3Ideal`. -/
@[expose] def ker [IsLie3Ring L₂] (f : Lie3Hom R L₁ L₂) : Lie3Ideal R L₁ where
  toSubmodule := LinearMap.ker f.toLinearMap
  lie3_mem' {a} b c ha := by
    change f ⁅a, b, c⁆ = 0
    have ha0 : f a = 0 := ha
    rw [f.map_lie3, ha0, zero_lie3]

@[simp, grind =] theorem mem_ker [IsLie3Ring L₂] (f : Lie3Hom R L₁ L₂) {x : L₁} :
    x ∈ f.ker ↔ f x = 0 := Iff.rfl

@[simp] theorem ker_toSubmodule [IsLie3Ring L₂] (f : Lie3Hom R L₁ L₂) :
    f.ker.toSubmodule = LinearMap.ker f.toLinearMap := rfl

/-- The range of a `Lie3Hom`, bundled as a `Lie3Subalgebra` of the codomain. -/
@[expose] def range (f : Lie3Hom R L₁ L₂) : Lie3Subalgebra R L₂ where
  toSubmodule := LinearMap.range f.toLinearMap
  lie3_mem' := by
    rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨⁅x, y, z⁆, f.map_lie3 x y z⟩

@[simp, grind =] theorem mem_range (f : Lie3Hom R L₁ L₂) {y : L₂} :
    y ∈ f.range ↔ ∃ x : L₁, f x = y := Iff.rfl

@[simp] theorem range_toSubmodule (f : Lie3Hom R L₁ L₂) :
    f.range.toSubmodule = LinearMap.range f.toLinearMap := rfl

/-- An injective `Lie3Hom` pulls back `IsLie3Abelian` from its codomain to its domain. -/
theorem isLie3Abelian_of_injective (f : Lie3Hom R L₁ L₂) (hf : Function.Injective f)
    [IsLie3Abelian L₂] : IsLie3Abelian L₁ :=
  ⟨fun a b c ↦ hf (by rw [f.map_lie3, lie3_eq_zero_of_abelian, map_zero])⟩

/-- A surjective `Lie3Hom` pushes forward `IsLie3Abelian` from its domain to its codomain. -/
theorem isLie3Abelian_of_surjective (f : Lie3Hom R L₁ L₂) (hf : Function.Surjective f)
    [IsLie3Abelian L₁] : IsLie3Abelian L₂ :=
  ⟨fun a b c ↦ by
    rcases hf a with ⟨x, rfl⟩; rcases hf b with ⟨y, rfl⟩; rcases hf c with ⟨z, rfl⟩
    rw [← f.map_lie3, lie3_eq_zero_of_abelian, map_zero]⟩

end Lie3Hom

/-- Canonical inclusion of a `Lie3Subalgebra` into the ambient module as a `Lie3Hom`. -/
@[expose] def Lie3Subalgebra.incl {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] (S : Lie3Subalgebra R L) : Lie3Hom R S L :=
  ⟨S.toSubmodule.subtype, fun _ _ _ ↦ rfl⟩

@[simp] theorem Lie3Subalgebra.incl_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] (S : Lie3Subalgebra R L) (x : S) : S.incl x = (x : L) := rfl

/-- An `R`-linear equivalence of modules carrying ternary brackets that preserves the ternary
bracket. -/
structure Lie3Equiv (R L₁ L₂ : Type*) [CommSemiring R]
    [AddCommGroup L₁] [Module R L₁] [TernaryBracket L₁]
    [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂] extends L₁ ≃ₗ[R] L₂ where
  /-- Preservation of the ternary bracket. -/
  map_lie3' : ∀ a b c : L₁, toFun ⁅a, b, c⁆ = ⁅toFun a, toFun b, toFun c⁆

/-- The underlying `R`-linear equivalence of a `Lie3Equiv`. -/
add_decl_doc Lie3Equiv.toLinearEquiv

namespace Lie3Equiv

variable {R L₁ L₂ L₃ : Type*} [CommSemiring R]
  [AddCommGroup L₁] [Module R L₁] [TernaryBracket L₁]
  [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂]
  [AddCommGroup L₃] [Module R L₃] [TernaryBracket L₃]

attribute [coe] Lie3Equiv.toLinearEquiv

/-- Reinterprets a `Lie3Equiv` as a `Lie3Hom`. -/
@[expose, coe] def toLie3Hom (e : Lie3Equiv R L₁ L₂) : Lie3Hom R L₁ L₂ :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_lie3'⟩

/-- Coercion from `Lie3Equiv R L₁ L₂` to `L₁ ≃ₗ[R] L₂`. -/
instance instCoeToLinearEquiv : CoeOut (Lie3Equiv R L₁ L₂) (L₁ ≃ₗ[R] L₂) :=
  ⟨Lie3Equiv.toLinearEquiv⟩

/-- Coercion from `Lie3Equiv R L₁ L₂` to `Lie3Hom R L₁ L₂`. -/
instance instCoeToLie3Hom : Coe (Lie3Equiv R L₁ L₂) (Lie3Hom R L₁ L₂) :=
  ⟨Lie3Equiv.toLie3Hom⟩

/-- `EquivLike` instance on `Lie3Equiv R L₁ L₂`. -/
instance instEquivLike : EquivLike (Lie3Equiv R L₁ L₂) L₁ L₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `Lie3Equiv R L₁ L₂`. -/
instance instLinearEquivClass : LinearEquivClass (Lie3Equiv R L₁ L₂) R L₁ L₂ where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp] theorem toFun_eq_coe (e : Lie3Equiv R L₁ L₂) : e.toFun = ⇑e := rfl

@[simp, norm_cast] theorem coe_toLinearEquiv (e : Lie3Equiv R L₁ L₂) :
    ⇑(e : L₁ ≃ₗ[R] L₂) = e := rfl

@[simp, norm_cast] theorem coe_toLie3Hom (e : Lie3Equiv R L₁ L₂) :
    ⇑(e : Lie3Hom R L₁ L₂) = e := rfl

@[simp] theorem mk_apply (e : L₁ ≃ₗ[R] L₂) (h) (x : L₁) :
    (⟨e, h⟩ : Lie3Equiv R L₁ L₂) x = e x := rfl

@[simp, grind =] theorem map_lie3 (e : Lie3Equiv R L₁ L₂) (a b c : L₁) :
    e ⁅a, b, c⁆ = ⁅e a, e b, e c⁆ := e.map_lie3' a b c

@[ext] theorem ext {e₁ e₂ : Lie3Equiv R L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity `Lie3Equiv` on `L₁`. -/
@[expose] def refl : Lie3Equiv R L₁ L₁ := ⟨LinearEquiv.refl R L₁, fun _ _ _ ↦ rfl⟩

/-- `Lie3Equiv R L₁ L₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (Lie3Equiv R L₁ L₁) := ⟨refl⟩

@[simp] theorem refl_apply (x : L₁) : (refl : Lie3Equiv R L₁ L₁) x = x := rfl

/-- Inverse of a `Lie3Equiv`. -/
@[expose, symm] def symm (e : Lie3Equiv R L₁ L₂) : Lie3Equiv R L₂ L₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_lie3' a b c := e.toLinearEquiv.injective <| by
    have ha : e (e.toLinearEquiv.symm a) = a := e.toLinearEquiv.apply_symm_apply a
    have hb : e (e.toLinearEquiv.symm b) = b := e.toLinearEquiv.apply_symm_apply b
    have hc : e (e.toLinearEquiv.symm c) = c := e.toLinearEquiv.apply_symm_apply c
    have habc : e (e.toLinearEquiv.symm ⁅a, b, c⁆) = ⁅a, b, c⁆ :=
      e.toLinearEquiv.apply_symm_apply ⁅a, b, c⁆
    change e (e.toLinearEquiv.symm ⁅a, b, c⁆) =
      e ⁅e.toLinearEquiv.symm a, e.toLinearEquiv.symm b, e.toLinearEquiv.symm c⁆
    rw [habc, e.map_lie3, ha, hb, hc]

@[simp] theorem symm_apply_apply (e : Lie3Equiv R L₁ L₂) (x : L₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : Lie3Equiv R L₁ L₂) (y : L₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : Lie3Equiv R L₁ L₂) : e.symm.symm = e := rfl

/-- Composition of `Lie3Equiv`s. -/
@[expose, trans] def trans (e₁ : Lie3Equiv R L₁ L₂) (e₂ : Lie3Equiv R L₂ L₃) : Lie3Equiv R L₁ L₃ :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁ : Lie3Equiv R L₁ L₂) (e₂ : Lie3Equiv R L₂ L₃) (x : L₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem self_trans_symm (e : Lie3Equiv R L₁ L₂) : e.trans e.symm = refl :=
  ext e.symm_apply_apply

@[simp] theorem symm_trans_self (e : Lie3Equiv R L₁ L₂) : e.symm.trans e = refl :=
  ext e.apply_symm_apply

/-- Promotes a bijective `Lie3Hom` to a `Lie3Equiv`. -/
@[expose] noncomputable def ofBijective (f : Lie3Hom R L₁ L₂) (hf : Function.Bijective f) :
    Lie3Equiv R L₁ L₂ :=
  ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_lie3'⟩

@[simp] theorem ofBijective_apply (f : Lie3Hom R L₁ L₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := rfl

/-- `IsLie3Abelian` is preserved across any `Lie3Equiv`. -/
theorem isLie3Abelian_iff (e : Lie3Equiv R L₁ L₂) : IsLie3Abelian L₁ ↔ IsLie3Abelian L₂ :=
  ⟨fun _ ↦ e.toLie3Hom.isLie3Abelian_of_surjective e.toLinearEquiv.surjective,
   fun _ ↦ e.toLie3Hom.isLie3Abelian_of_injective e.toLinearEquiv.injective⟩

end Lie3Equiv

/-! ### Nominal Quotients by `Lie3Ideal`s -/

/-- Nominal quotient type `L ⧸ I` of a module `L` by a `Lie3Ideal` `I` over a commutative ring `R`
(defined via `def`, not `abbrev`, to prevent typeclass diamonds with `L ⧸ I.toSubmodule`). -/
@[expose] def Lie3Ideal.Quotient {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] (I : Lie3Ideal R L) : Type _ :=
  L ⧸ I.toSubmodule

/-- `HasQuotient` notation `L ⧸ I` for `Lie3Ideal.Quotient I`. -/
instance Lie3Ideal.instHasQuotient {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] : HasQuotient L (Lie3Ideal R L) :=
  ⟨Lie3Ideal.Quotient⟩

namespace Lie3Ideal.Quotient

section ModuleStructure

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- Additive commutative group structure on the nominal quotient `L ⧸ I`. -/
instance instAddCommGroup (I : Lie3Ideal R L) : AddCommGroup (L ⧸ I) :=
  Submodule.Quotient.addCommGroup I.toSubmodule

/-- `L ⧸ I` is inhabited by `0`. -/
instance instInhabited (I : Lie3Ideal R L) : Inhabited (L ⧸ I) := ⟨0⟩

/-- `R`-module structure on the nominal quotient `L ⧸ I`. -/
instance instModule (I : Lie3Ideal R L) : Module R (L ⧸ I) :=
  Submodule.Quotient.module I.toSubmodule

/-- Canonical `R`-linear equivalence between the nominal quotient `L ⧸ I` and the underlying
submodule quotient `L ⧸ I.toSubmodule`. -/
@[expose] def linearEquiv (I : Lie3Ideal R L) : (L ⧸ I) ≃ₗ[R] (L ⧸ I.toSubmodule) :=
  LinearEquiv.refl R (L ⧸ I.toSubmodule)

end ModuleStructure

section Lie3RingStructure

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Ring L]

/-- Induced ternary bracket on the quotient `L ⧸ I` by a `Lie3Ideal`. -/
instance instTernaryBracket (I : Lie3Ideal R L) : TernaryBracket (L ⧸ I) where
  lie3 x y z :=
    Quotient.liftOn' x
      (fun a ↦ Quotient.liftOn' y
        (fun b ↦ Quotient.liftOn' z
          (fun c ↦ (Submodule.Quotient.mk ⁅a, b, c⁆ : L ⧸ I.toSubmodule))
          fun c₁ c₂ hc ↦ (Submodule.Quotient.eq I.toSubmodule).mpr <| by
            rw [← lie3_sub]
            exact I.lie3_mem_right
              ((Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' hc)) a b)
        fun b₁ b₂ hb ↦ by
          induction z using Quotient.inductionOn with | _ c =>
          exact (Submodule.Quotient.eq I.toSubmodule).mpr <| by
            rw [← lie3_sub_mid]
            exact I.lie3_mem_mid
              ((Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' hb)) a c)
      fun a₁ a₂ ha ↦ by
        induction y using Quotient.inductionOn with | _ b =>
        induction z using Quotient.inductionOn with | _ c =>
        exact (Submodule.Quotient.eq I.toSubmodule).mpr <| by
          rw [← sub_lie3]
          exact I.lie3_mem_left
            ((Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' ha)) b c

/-- Canonical quotient homomorphism `L → L ⧸ I` bundled as a `Lie3Hom`. -/
@[expose] def mk (I : Lie3Ideal R L) : Lie3Hom R L (L ⧸ I) where
  toLinearMap := I.toSubmodule.mkQ
  map_lie3' _ _ _ := rfl

@[simp, grind =] theorem mk_eq_zero {I : Lie3Ideal R L} {x : L} : mk I x = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule

/-- Equality of quotient classes `mk I x = mk I y` iff `x - y ∈ I`. -/
@[simp, grind =] theorem mk_eq_mk_iff {I : Lie3Ideal R L} {x y : L} :
    mk I x = mk I y ↔ x - y ∈ I :=
  Submodule.Quotient.eq I.toSubmodule

/-- The canonical projection `Lie3Ideal.Quotient.mk I` is surjective. -/
theorem mk_surjective (I : Lie3Ideal R L) : Function.Surjective (mk I) :=
  Submodule.Quotient.mk_surjective I.toSubmodule

@[simp] theorem linearEquiv_mk (I : Lie3Ideal R L) (x : L) :
    linearEquiv I (mk I x) = Submodule.Quotient.mk x := rfl

@[simp] theorem linearEquiv_symm_mk (I : Lie3Ideal R L) (x : L) :
    (linearEquiv I).symm (Submodule.Quotient.mk x) = mk I x := rfl

/-- Filippov $3$-Lie ring structure on the quotient `L ⧸ I`. -/
instance instIsLie3Ring (I : Lie3Ideal R L) : IsLie3Ring (L ⧸ I) where
  add_lie3 := Quotient.ind₂ fun a₁ a₂ ↦ Quotient.ind₂ fun b c ↦
    congrArg (mk I) (add_lie3 a₁ a₂ b c)
  lie3_add_mid := Quotient.ind₂ fun a b₁ ↦ Quotient.ind₂ fun b₂ c ↦
    congrArg (mk I) (lie3_add_mid a b₁ b₂ c)
  lie3_add := Quotient.ind₂ fun a b ↦ Quotient.ind₂ fun c₁ c₂ ↦
    congrArg (mk I) (lie3_add a b c₁ c₂)
  lie3_self_left_mid := Quotient.ind₂ fun a c ↦ congrArg (mk I) (lie3_self_left_mid a c)
  lie3_self_left_right := Quotient.ind₂ fun a b ↦ congrArg (mk I) (lie3_self_left_right a b)
  lie3_self_mid_right := Quotient.ind₂ fun a b ↦ congrArg (mk I) (lie3_self_mid_right a b)
  filippov_lie3 := Quotient.ind₂ fun a₁ a₂ ↦ Quotient.ind₂ fun a₃ b ↦ Quotient.ind fun c ↦
    congrArg (mk I) (filippov_lie3 a₁ a₂ a₃ b c)

@[simp] theorem ker_mk (I : Lie3Ideal R L) : (mk I).ker = I :=
  Lie3Ideal.ext fun _ ↦ mk_eq_zero

section Lift

variable {L₂ : Type*} [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂]

/-- Universal property of `L ⧸ I`: any `Lie3Hom` vanishing on `I` descends to `L ⧸ I`. -/
@[expose] def lift (I : Lie3Ideal R L) (f : Lie3Hom R L L₂) (hf : ∀ a ∈ I, f a = 0) :
    Lie3Hom R (L ⧸ I) L₂ where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap fun a ha ↦ hf a ha
  map_lie3' := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦ f.map_lie3 a b c

@[simp, grind =] theorem lift_mk (I : Lie3Ideal R L) (f : Lie3Hom R L L₂)
    (hf : ∀ a ∈ I, f a = 0) (x : L) : lift I f hf (mk I x) = f x := rfl

@[simp] theorem lift_comp_mk (I : Lie3Ideal R L) (f : Lie3Hom R L L₂) (hf : ∀ a ∈ I, f a = 0) :
    (lift I f hf).comp (mk I) = f :=
  Lie3Hom.ext fun _ ↦ rfl

/-- Two `Lie3Hom`s out of `L ⧸ I` agreeing on `mk I x` for all `x : L` are equal. -/
theorem hom_ext {I : Lie3Ideal R L} {g₁ g₂ : Lie3Hom R (L ⧸ I) L₂}
    (h : ∀ x : L, g₁ (mk I x) = g₂ (mk I x)) : g₁ = g₂ :=
  Lie3Hom.ext (Quotient.ind h)

/-- Uniqueness of the descended homomorphism `Lie3Ideal.Quotient.lift`. -/
theorem lift_unique {I : Lie3Ideal R L} {f : Lie3Hom R L L₂} {hf : ∀ a ∈ I, f a = 0}
    {g : Lie3Hom R (L ⧸ I) L₂} (hg : ∀ x : L, g (mk I x) = f x) : g = lift I f hf :=
  hom_ext hg

end Lift

end Lie3RingStructure

section Lie3AlgebraStructure

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Algebra R L]

/-- Filippov $3$-Lie algebra structure over `R` on the quotient `L ⧸ I`. -/
instance instIsLie3Algebra (I : Lie3Ideal R L) : IsLie3Algebra R (L ⧸ I) where
  smul_lie3 r := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    congrArg (mk I) (smul_lie3 r a b c)
  lie3_smul_mid r := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    congrArg (mk I) (lie3_smul_mid r a b c)
  lie3_smul r := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    congrArg (mk I) (lie3_smul r a b c)

end Lie3AlgebraStructure

end Lie3Ideal.Quotient

/-! ### Direct Products -/

section Prod

/-- Componentwise ternary bracket on a binary product `L₁ × L₂`. -/
instance Prod.instTernaryBracket {L₁ L₂ : Type*} [TernaryBracket L₁]
    [TernaryBracket L₂] : TernaryBracket (L₁ × L₂) where
  lie3 a b c := (⁅a.1, b.1, c.1⁆, ⁅a.2, b.2, c.2⁆)

@[simp, grind =] theorem Prod.fst_lie3 {L₁ L₂ : Type*} [TernaryBracket L₁] [TernaryBracket L₂]
    (a b c : L₁ × L₂) : ⁅a, b, c⁆.1 = ⁅a.1, b.1, c.1⁆ := rfl

@[simp, grind =] theorem Prod.snd_lie3 {L₁ L₂ : Type*} [TernaryBracket L₁] [TernaryBracket L₂]
    (a b c : L₁ × L₂) : ⁅a, b, c⁆.2 = ⁅a.2, b.2, c.2⁆ := rfl

@[simp, grind =] theorem Prod.mk_lie3 {L₁ L₂ : Type*} [TernaryBracket L₁] [TernaryBracket L₂]
    (a₁ b₁ c₁ : L₁) (a₂ b₂ c₂ : L₂) :
    ⁅(a₁, a₂), (b₁, b₂), (c₁, c₂)⁆ = (⁅a₁, b₁, c₁⁆, ⁅a₂, b₂, c₂⁆) := rfl

/-- Direct product of two Filippov $3$-Lie rings. -/
instance Prod.instIsLie3Ring {L₁ L₂ : Type*}
    [AddCommGroup L₁] [TernaryBracket L₁] [IsLie3Ring L₁]
    [AddCommGroup L₂] [TernaryBracket L₂] [IsLie3Ring L₂] : IsLie3Ring (L₁ × L₂) where
  add_lie3 _ _ _ _ := Prod.ext (add_lie3 ..) (add_lie3 ..)
  lie3_add_mid _ _ _ _ := Prod.ext (lie3_add_mid ..) (lie3_add_mid ..)
  lie3_add _ _ _ _ := Prod.ext (lie3_add ..) (lie3_add ..)
  lie3_self_left_mid _ _ := Prod.ext (lie3_self_left_mid ..) (lie3_self_left_mid ..)
  lie3_self_left_right _ _ := Prod.ext (lie3_self_left_right ..) (lie3_self_left_right ..)
  lie3_self_mid_right _ _ := Prod.ext (lie3_self_mid_right ..) (lie3_self_mid_right ..)
  filippov_lie3 _ _ _ _ _ := Prod.ext (filippov_lie3 ..) (filippov_lie3 ..)

/-- Direct product of two Filippov $3$-Lie algebras over `R`. -/
instance Prod.instIsLie3Algebra {R L₁ L₂ : Type*} [CommSemiring R]
    [AddCommGroup L₁] [Module R L₁] [TernaryBracket L₁] [IsLie3Algebra R L₁]
    [AddCommGroup L₂] [Module R L₂] [TernaryBracket L₂] [IsLie3Algebra R L₂] :
    IsLie3Algebra R (L₁ × L₂) where
  smul_lie3 _ _ _ _ := Prod.ext (smul_lie3 ..) (smul_lie3 ..)
  lie3_smul_mid _ _ _ _ := Prod.ext (lie3_smul_mid ..) (lie3_smul_mid ..)
  lie3_smul _ _ _ _ := Prod.ext (lie3_smul ..) (lie3_smul ..)

/-- Direct product of two abelian $3$-Lie structures is abelian. -/
instance Prod.instIsLie3Abelian {L₁ L₂ : Type*}
    [Zero L₁] [TernaryBracket L₁] [IsLie3Abelian L₁]
    [Zero L₂] [TernaryBracket L₂] [IsLie3Abelian L₂] : IsLie3Abelian (L₁ × L₂) where
  lie3_eq_zero _ _ _ := Prod.ext (lie3_eq_zero_of_abelian ..) (lie3_eq_zero_of_abelian ..)

end Prod

/-! ### 4. Center, Subspace Bracket, Derived Ideal, and Central-Quotient Basis Spanning -/

namespace Lie3Algebra

section CenterAndBracketSubmodule

/-- The center `{a : L | ∀ b c : L, ⁅a, b, c⁆ = 0}` of a $3$-Lie algebra `L` over `R`, bundled as a
`Lie3Ideal`. -/
@[expose] def center (R L : Type*) [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Algebra R L] : Lie3Ideal R L where
  carrier := {a : L | ∀ b c : L, ⁅a, b, c⁆ = 0}
  zero_mem' b c := zero_lie3 b c
  add_mem' {a₁ a₂} ha₁ ha₂ b c := by rw [add_lie3, ha₁ b c, ha₂ b c, add_zero]
  smul_mem' r {a} ha b c := by rw [smul_lie3, ha b c, smul_zero]
  lie3_mem' {a} b c ha d e := by rw [ha b c, zero_lie3]

/-- Definitional unfolding of membership in `Lie3Algebra.center`. -/
theorem center_def (R L : Type*) [CommSemiring R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] [IsLie3Algebra R L] (a : L) :
    (a ∈ center R L) = ∀ b c : L, ⁅a, b, c⁆ = 0 := rfl

section CenterLemmas

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Algebra R L]

/-- Membership characterization for `Lie3Algebra.center`. -/
@[grind =] theorem mem_center_iff {a : L} :
    a ∈ center R L ↔ ∀ b c : L, ⁅a, b, c⁆ = 0 := Iff.rfl

/-- An element in `center R L` annihilates any pair in the second and third slots. -/
theorem lie3_eq_zero_of_mem_center_left {a : L} (ha : a ∈ center R L) (b c : L) :
    ⁅a, b, c⁆ = 0 := ha b c

/-- An element in `center R L` in the middle slot annihilates any pair in the first and third
slots. -/
theorem lie3_eq_zero_of_mem_center_mid {b : L} (hb : b ∈ center R L) (a c : L) :
    ⁅a, b, c⁆ = 0 := by rw [← lie3_cyclic a b c]; exact hb c a

/-- An element in `center R L` in the third slot annihilates any pair in the first and middle
slots. -/
theorem lie3_eq_zero_of_mem_center_right {c : L} (hc : c ∈ center R L) (a b : L) :
    ⁅a, b, c⁆ = 0 := by rw [← lie3_cyclic_twice a b c]; exact hc a b

end CenterLemmas

/-- The `R`-submodule spanned by all ternary brackets `⁅a, b, c⁆` with `a ∈ A`, `b ∈ B`, `c ∈ C`. -/
@[expose] def bracketSubmodule (R : Type*) {L : Type*} [CommSemiring R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] (A B C : Submodule R L) : Submodule R L :=
  Submodule.span R {x : L | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ⁅a, b, c⁆ = x}

/-- Definitional unfolding of `Lie3Algebra.bracketSubmodule`. -/
theorem bracketSubmodule_def (R : Type*) {L : Type*} [CommSemiring R] [AddCommGroup L]
    [Module R L] [TernaryBracket L] (A B C : Submodule R L) :
    bracketSubmodule R A B C =
      Submodule.span R {x : L | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ⁅a, b, c⁆ = x} := rfl

section BracketSubmoduleLemmas

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- Every ternary bracket `⁅a, b, c⁆` with `a ∈ A`, `b ∈ B`, `c ∈ C` belongs to
`bracketSubmodule R A B C`. -/
theorem lie3_mem_bracketSubmodule {A B C : Submodule R L} {a b c : L}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) : ⁅a, b, c⁆ ∈ bracketSubmodule R A B C :=
  Submodule.subset_span ⟨a, ha, b, hb, c, hc, rfl⟩

@[simp, grind =] theorem bracketSubmodule_le {A B C M : Submodule R L} :
    bracketSubmodule R A B C ≤ M ↔ ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ⁅a, b, c⁆ ∈ M := by
  rw [bracketSubmodule_def, Submodule.span_le]
  refine ⟨fun h a ha b hb c hc ↦ h ⟨a, ha, b, hb, c, hc, rfl⟩, ?_⟩
  rintro h _ ⟨a, ha, b, hb, c, hc, rfl⟩
  exact h a ha b hb c hc

/-- Monotonicity of `Lie3Algebra.bracketSubmodule` in all three submodule arguments. -/
theorem bracketSubmodule_mono {A₁ A₂ B₁ B₂ C₁ C₂ : Submodule R L}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (hC : C₁ ≤ C₂) :
    bracketSubmodule R A₁ B₁ C₁ ≤ bracketSubmodule R A₂ B₂ C₂ :=
  bracketSubmodule_le.mpr fun _ ha _ hb _ hc ↦ lie3_mem_bracketSubmodule (hA ha) (hB hb) (hC hc)

end BracketSubmoduleLemmas

end CenterAndBracketSubmodule

/-- The derived ideal `⁅L, L, L⁆` of a module `L` over `R` carrying a ternary bracket, with
underlying submodule `bracketSubmodule R ⊤ ⊤ ⊤`. -/
@[expose] def derivedIdeal (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] : Lie3Ideal R L where
  toSubmodule := bracketSubmodule R ⊤ ⊤ ⊤
  lie3_mem' _ _ _ := lie3_mem_bracketSubmodule trivial trivial trivial

/-- Definitional unfolding of `(derivedIdeal R L).toSubmodule`. -/
theorem derivedIdeal_def (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] :
    (derivedIdeal R L).toSubmodule = bracketSubmodule R ⊤ ⊤ ⊤ := rfl

section DerivedIdealBasic

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [TernaryBracket L]

@[simp] theorem derivedIdeal_toSubmodule :
    (derivedIdeal R L).toSubmodule = bracketSubmodule R ⊤ ⊤ ⊤ := rfl

/-- Every ternary bracket `⁅a, b, c⁆` in `L` belongs to `derivedIdeal R L`. -/
theorem lie3_mem_derivedIdeal (a b c : L) : ⁅a, b, c⁆ ∈ derivedIdeal R L :=
  lie3_mem_bracketSubmodule trivial trivial trivial

/-- The derived ideal is contained in an ideal `I` iff all ternary brackets lie in `I`. -/
@[grind =] theorem derivedIdeal_le_iff {I : Lie3Ideal R L} :
    derivedIdeal R L ≤ I ↔ ∀ a b c : L, ⁅a, b, c⁆ ∈ I := by
  change (derivedIdeal R L).toSubmodule ≤ I.toSubmodule ↔ ∀ a b c : L, ⁅a, b, c⁆ ∈ I
  rw [derivedIdeal_toSubmodule, bracketSubmodule_le]
  simp

end DerivedIdealBasic

section DerivedIdealAbelian

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Ring L]

/-- A quotient `L ⧸ I` is $3$-Lie abelian iff the derived ideal of `L` is contained in `I`. -/
@[grind =_] theorem isLie3Abelian_quotient_iff {I : Lie3Ideal R L} :
    IsLie3Abelian (L ⧸ I) ↔ (derivedIdeal R L).toSubmodule ≤ I.toSubmodule := by
  rw [isLie3Abelian_iff, derivedIdeal_toSubmodule, bracketSubmodule_le]
  constructor
  · intro h a _ b _ c _
    change ⁅a, b, c⁆ ∈ I
    rw [← Lie3Ideal.Quotient.mk_eq_zero, Lie3Hom.map_lie3]
    exact h _ _ _
  · intro h x y z
    rcases Lie3Ideal.Quotient.mk_surjective I x with ⟨a, rfl⟩
    rcases Lie3Ideal.Quotient.mk_surjective I y with ⟨b, rfl⟩
    rcases Lie3Ideal.Quotient.mk_surjective I z with ⟨c, rfl⟩
    rw [← Lie3Hom.map_lie3, Lie3Ideal.Quotient.mk_eq_zero]
    exact h a trivial b trivial c trivial

/-- A Filippov $3$-Lie ring `L` carrying an `R`-module structure is abelian if and only if its
derived ideal is `⊥`. -/
theorem isLie3Abelian_iff_derivedIdeal_eq_bot : IsLie3Abelian L ↔ derivedIdeal R L = ⊥ := by
  rw [← Lie3Ideal.toSubmodule_inj, Lie3Ideal.bot_toSubmodule, ← le_bot_iff,
    derivedIdeal_toSubmodule, bracketSubmodule_le, isLie3Abelian_iff]
  simp

end DerivedIdealAbelian

section DerivedIdealBasisSpanning

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Algebra R L]

private lemma sub_sum_mem_center_of_basis {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) R (L ⧸ center R L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i) (u : L) :
    u - ∑ i : Fin d, b.equivFun (Lie3Ideal.Quotient.mk (center R L) u) i • e i ∈ center R L := by
  rw [← Lie3Ideal.Quotient.mk_eq_zero, map_sub, map_sum, sub_eq_zero]
  simp_rw [map_smul, he]
  exact (b.equivFun.symm_apply_apply (Lie3Ideal.Quotient.mk (center R L) u)).symm.trans
    (b.equivFun_symm_apply _)

/-- If `b` is a `Fin d`-basis of the central quotient `L ⧸ center R L` and `e : Fin d → L` lifts
`b`, then the derived ideal of `L` is spanned over `R` by all basis-lift triples `⁅e i, e j, e k⁆`.
-/
theorem derivedIdeal_toSubmodule_eq_span_of_basis {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) R (L ⧸ center R L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i) :
    (derivedIdeal R L).toSubmodule =
      Submodule.span R {x : L | ∃ i j k : Fin d, ⁅e i, e j, e k⁆ = x} := by
  apply le_antisymm
  · rw [derivedIdeal_toSubmodule, bracketSubmodule_le]
    intro u _ v _ w _
    let cu := b.equivFun (Lie3Ideal.Quotient.mk (center R L) u)
    let cv := b.equivFun (Lie3Ideal.Quotient.mk (center R L) v)
    let cw := b.equivFun (Lie3Ideal.Quotient.mk (center R L) w)
    let u' := ∑ i : Fin d, cu i • e i
    let v' := ∑ j : Fin d, cv j • e j
    let w' := ∑ k : Fin d, cw k • e k
    have hu : u - u' ∈ center R L := sub_sum_mem_center_of_basis b he u
    have hv : v - v' ∈ center R L := sub_sum_mem_center_of_basis b he v
    have hw : w - w' ∈ center R L := sub_sum_mem_center_of_basis b he w
    have huvw : ⁅u, v, w⁆ = ⁅u', v', w'⁆ := by
      calc
        ⁅u, v, w⁆ = ⁅(u - u') + u', v, w⁆ := by rw [sub_add_cancel]
        _ = ⁅u', v, w⁆ := by rw [add_lie3, lie3_eq_zero_of_mem_center_left hu, zero_add]
        _ = ⁅u', (v - v') + v', w⁆ := by rw [sub_add_cancel]
        _ = ⁅u', v', w⁆ := by rw [lie3_add_mid, lie3_eq_zero_of_mem_center_mid hv, zero_add]
        _ = ⁅u', v', (w - w') + w'⁆ := by rw [sub_add_cancel]
        _ = ⁅u', v', w'⁆ := by rw [lie3_add, lie3_eq_zero_of_mem_center_right hw, zero_add]
    rw [huvw]
    dsimp only [u', v', w']
    rw [sum_lie3]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_lie3, lie3_sum_mid]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    rw [lie3_smul_mid, lie3_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    rw [lie3_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, k, rfl⟩
    exact lie3_mem_derivedIdeal (e i) (e j) (e k)

private lemma span_lie3_eq_span_strictMono {d : ℕ} (e : Fin d → L) :
    Submodule.span R {x : L | ∃ i j k : Fin d, ⁅e i, e j, e k⁆ = x} =
      Submodule.span R {x : L | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅e i, e j, e k⁆ = x} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, k, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact Submodule.subset_span ⟨i, j, k, hij, hjk, rfl⟩
      · rw [lie3_self_mid_right]; exact zero_mem _
      · rcases lt_trichotomy i k with hik | rfl | hki
        · rw [lie3_swap_mid_right (e i) (e k) (e j)]
          exact neg_mem (Submodule.subset_span ⟨i, k, j, hik, hkj, rfl⟩)
        · rw [lie3_self_left_right]; exact zero_mem _
        · rw [← lie3_cyclic_twice (e i) (e j) (e k)]
          exact Submodule.subset_span ⟨k, i, j, hki, hij, rfl⟩
    · rw [lie3_self_left_mid]; exact zero_mem _
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · rcases lt_trichotomy i k with hik | rfl | hki
        · rw [lie3_swap_left_mid (e j) (e i) (e k)]
          exact neg_mem (Submodule.subset_span ⟨j, i, k, hji, hik, rfl⟩)
        · rw [lie3_self_left_right]; exact zero_mem _
        · rw [← lie3_cyclic (e i) (e j) (e k)]
          exact Submodule.subset_span ⟨j, k, i, hjk, hki, rfl⟩
      · rw [lie3_self_mid_right]; exact zero_mem _
      · rw [lie3_swap_left_right (e k) (e j) (e i)]
        exact neg_mem (Submodule.subset_span ⟨k, j, i, hkj, hji, rfl⟩)
  · exact Submodule.span_mono fun _ ⟨i, j, k, _, _, h⟩ ↦ ⟨i, j, k, h⟩

/-- If `b` is a `Fin d`-basis of `L ⧸ center R L` and `e : Fin d → L` lifts `b`, then the derived
ideal of `L` is spanned over `R` by the $\binom{d}{3}$ strictly ordered triples `⁅e i, e j, e k⁆`
with `i < j < k`. -/
theorem derivedIdeal_toSubmodule_eq_span_strictMono_of_basis {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) R (L ⧸ center R L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i) :
    (derivedIdeal R L).toSubmodule =
      Submodule.span R {x : L | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅e i, e j, e k⁆ = x} :=
  (derivedIdeal_toSubmodule_eq_span_of_basis b he).trans (span_lie3_eq_span_strictMono e)

/-- If the central quotient `L ⧸ center R L` of a Filippov $3$-Lie algebra admits a `Fin d`-basis
with `d ≤ 2`, then `L` is abelian. -/
theorem isLie3Abelian_of_basis_le_two {d : ℕ}
    (b : Module.Basis (Fin d) R (L ⧸ center R L)) (hd : d ≤ 2) :
    IsLie3Abelian L := by
  let hsurj := Lie3Ideal.Quotient.mk_surjective (center R L)
  let e : Fin d → L := fun i ↦ Function.surjInv hsurj (b i)
  have he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i :=
    fun i ↦ Function.surjInv_eq hsurj (b i)
  rw [isLie3Abelian_iff_derivedIdeal_eq_bot (R := R), ← Lie3Ideal.toSubmodule_inj,
    Lie3Ideal.bot_toSubmodule, derivedIdeal_toSubmodule_eq_span_strictMono_of_basis b he,
    Submodule.span_eq_bot]
  rintro _ ⟨i, j, k, hij, hjk, rfl⟩
  exfalso
  have h1 : 1 ≤ j.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.val) hij)
  have h2 : 2 ≤ k.val := Nat.le_trans (Nat.succ_le_succ h1) (Nat.succ_le_of_lt hjk)
  have h3 : 3 ≤ d := Nat.le_trans (Nat.succ_le_succ h2) (Nat.succ_le_of_lt k.isLt)
  exact Nat.not_succ_le_self 2 (Nat.le_trans h3 hd)

end DerivedIdealBasisSpanning

end Lie3Algebra

end PaperLib
