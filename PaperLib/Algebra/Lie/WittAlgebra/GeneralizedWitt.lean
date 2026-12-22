module

public import PaperLib.Algebra.Lie.WittAlgebra.WittType
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Generalized Witt Lie Algebras and Rank-One Witt-Type Isomorphism

Formalizes Đoković–Zhao's generalized Witt Lie algebras $W(A, V, \langle \cdot, \cdot \rangle)$
over a commutative ring $F$ (`AddMonoidAlgebra F A ⊗[F] V` with bracket
$[a \otimes v, b \otimes w] = (a + b) \otimes (\langle v, b \rangle w - \langle w, a \rangle v)$)
and their rank-one isomorphism to Witt-type Lie algebras `LieAlgebra.WittType`, proved under
standard Lean axioms.

## Main declarations

* `LieAlgebra.GenWitt.IsNondegenerate`, `LieAlgebra.GenWitt.IsNondegenerate.isAddTorsionFree`,
  `LieAlgebra.GenWitt.IsNondegenerate.infinite`: one-sided pairing non-degeneracy in $A$,
  torsion-freeness, and infinitude of $A$ in characteristic zero.
* `LieAlgebra.GenWitt.genWittBracket`, `LieAlgebra.GenWitt.genWittBracket_skew`,
  `LieAlgebra.GenWitt.genWittBracket_self`, `LieAlgebra.GenWitt.genWittBracket_jacobi`:
  generalized Witt bilinear bracket and Jacobi identity.
* `LieAlgebra.GenWitt`, `LieAlgebra.GenWitt.ofAlg`, `LieAlgebra.GenWitt.toAlgEquiv`,
  `LieAlgebra.GenWitt.toFinsuppEquiv`, `LieAlgebra.GenWitt.genElem`,
  `LieAlgebra.GenWitt.genElemLinear`, `LieAlgebra.GenWitt.lie_genElem_genElem`,
  `LieAlgebra.GenWitt.ext_coeff`, `LieAlgebra.GenWitt.linearMap_ext_genElem`,
  `LieAlgebra.GenWitt.ext_genElem`, `LieAlgebra.GenWitt.not_isLieAbelian_of_ne_zero`,
  `LieAlgebra.GenWitt.not_isLieAbelian`: carrier, Lie algebra instances, and generator API.
* `LieAlgebra.GenWitt.evalVec`, `LieAlgebra.GenWitt.spanEquiv`, `LieAlgebra.GenWitt.coordOfSpan`,
  `LieAlgebra.GenWitt.evalVec_injective_of_span`, `LieAlgebra.GenWitt.wittTypeEquivOfBasisVec`,
  `LieAlgebra.GenWitt.exists_wittType_lieEquiv_of_rank_eq_one`: rank-one isomorphism to
  `LieAlgebra.WittType`.
* `LieAlgebra.GenWitt.stdDotPair`, `LieAlgebra.GenWitt.isNondegenerate_stdDotPair`,
  `LieAlgebra.GenWitt.not_isLieAbelian_stdDotPair`, `LieAlgebra.GenWitt.stdMulPair`,
  `LieAlgebra.GenWitt.isNondegenerate_stdMulPair`,
  `LieAlgebra.GenWitt.not_isLieAbelian_stdMulPair`: concrete non-vacuity witnesses over `ℚ`.

## References

* Ivan Kaygorodov, Mykola Khrypchenko, *Transposed Poisson structures on generalized Witt
  algebras and Block Lie algebras*, arXiv:2302.00403 (2023) (source licensed under CC0 1.0).
-/
public section
open scoped TensorProduct
namespace LieAlgebra
namespace GenWitt

/-! ### 1. Non-degeneracy of the Pairing and Generalized Witt Bracket -/

section Nondegenerate

section Basic
variable {F A V : Type*} [Semiring F] [AddZeroClass A] [AddCommMonoid V] [Module F V]

/-- A pairing `pair : A →+ (V →ₗ[F] F)` is (one-sided) non-degenerate in `A` if
`pair a = 0 ↔ a = 0` for all `a : A` (equivalently, `pair` is injective when `A` is a group;
no non-degeneracy in `V` is required). -/
@[expose] def IsNondegenerate (pair : A →+ (V →ₗ[F] F)) : Prop :=
  ∀ a : A, pair a = 0 ↔ a = 0

/-- Definitional unfolding of `LieAlgebra.GenWitt.IsNondegenerate`. -/
theorem isNondegenerate_def (pair : A →+ (V →ₗ[F] F)) :
    IsNondegenerate pair = ∀ a : A, pair a = 0 ↔ a = 0 := rfl

/-- Characterization of `LieAlgebra.GenWitt.IsNondegenerate`. -/
theorem isNondegenerate_iff {pair : A →+ (V →ₗ[F] F)} :
    IsNondegenerate pair ↔ ∀ a : A, pair a = 0 ↔ a = 0 := Iff.rfl

/-- For non-degenerate `pair` and nonzero `a : A`, there exists `v : V` with `pair a v ≠ 0`. -/
theorem IsNondegenerate.exists_apply_ne_zero {pair : A →+ (V →ₗ[F] F)}
    (hpnd : IsNondegenerate pair) {a : A} (ha : a ≠ 0) : ∃ v : V, pair a v ≠ 0 := by
  by_contra! hzero; exact ha ((hpnd a).mp (LinearMap.ext hzero))

/-- For non-degenerate `pair` and nonzero `a : A`, `pair a` is nonzero. -/
theorem IsNondegenerate.apply_ne_zero {pair : A →+ (V →ₗ[F] F)}
    (hpnd : IsNondegenerate pair) {a : A} (ha : a ≠ 0) : pair a ≠ 0 :=
  fun h ↦ ha ((hpnd a).mp h)

/-- If `A` is nontrivial and `pair` is non-degenerate, then `V` is nontrivial. -/
theorem IsNondegenerate.nontrivial_of_nontrivial [Nontrivial A] {pair : A →+ (V →ₗ[F] F)}
    (hpnd : IsNondegenerate pair) : Nontrivial V := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A); obtain ⟨v, hv⟩ := hpnd.exists_apply_ne_zero ha
  exact ⟨⟨v, 0, fun h ↦ hv (by rw [h, map_zero])⟩⟩

end Basic

section TorsionFree
variable {F A V : Type*} [CommRing F] [IsDomain F] [CharZero F]
  [AddCommGroup A] [AddCommMonoid V] [Module F V]

/-- Non-degeneracy of `pair` over a characteristic-zero integral domain implies `A` is
torsion-free (`IsAddTorsionFree A`). -/
theorem IsNondegenerate.isAddTorsionFree {pair : A →+ (V →ₗ[F] F)}
    (hpnd : IsNondegenerate pair) : IsAddTorsionFree A where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b _ h := by
    have hsub : n • (a - b) = 0 := by rw [smul_sub, h, sub_self]
    have ha : a - b = 0 := (hpnd (a - b)).mp <| LinearMap.ext fun v ↦ by
      have hv : pair (n • (a - b)) v = 0 := by rw [hsub, map_zero, LinearMap.zero_apply]
      rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, mul_eq_zero] at hv
      exact hv.resolve_left (Nat.cast_ne_zero.mpr hn)
    exact sub_eq_zero.mp ha

/-- If `A` is nontrivial and admits a non-degenerate pairing over a characteristic-zero integral
domain `F`, then `A` is infinite. -/
theorem IsNondegenerate.infinite [Nontrivial A] {pair : A →+ (V →ₗ[F] F)}
    (hpnd : IsNondegenerate pair) : Infinite A :=
  let _ : IsAddTorsionFree A := hpnd.isAddTorsionFree
  let ⟨_, ha⟩ := exists_ne (0 : A)
  Infinite.of_injective _ (IsAddTorsionFree.nsmul_left_injective ha)

end TorsionFree

end Nondegenerate

section GenWittBracket

variable {F A V : Type*} [CommRing F] [AddCommMonoid A] [AddCommGroup V] [Module F V]

omit [AddCommMonoid A] in
private lemma linearMap_ext_single_tmul {M : Type*} [AddCommMonoid M] [Module F M]
    {φ₁ φ₂ : (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] M}
    (h : ∀ (a : A) (v : V), φ₁ (AddMonoidAlgebra.single a 1 ⊗ₜ[F] v) =
      φ₂ (AddMonoidAlgebra.single a 1 ⊗ₜ[F] v)) : φ₁ = φ₂ := by
  refine TensorProduct.ext' fun p v ↦ ?_
  let mkL : ((AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] M) → AddMonoidAlgebra F A →ₗ[F] M := fun φ ↦
    { toFun := fun q ↦ φ (q ⊗ₜ[F] v), map_add' := fun _ _ ↦ by simp [TensorProduct.add_tmul],
      map_smul' := fun _ _ ↦ by simp [← TensorProduct.smul_tmul'] }
  change mkL φ₁ p = mkL φ₂ p
  exact DFunLike.congr_fun ((AddMonoidAlgebra.basis A F).ext fun a ↦ by
    simpa [mkL, AddMonoidAlgebra.basis_apply] using h a v) p

omit [AddCommMonoid A] in
private lemma bilinear_ext_single_tmul {M : Type*} [AddCommMonoid M] [Module F M]
    {B₁ B₂ : (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] M}
    (h : ∀ (a b : A) (v w : V),
      B₁ (AddMonoidAlgebra.single a 1 ⊗ₜ[F] v) (AddMonoidAlgebra.single b 1 ⊗ₜ[F] w) =
        B₂ (AddMonoidAlgebra.single a 1 ⊗ₜ[F] v) (AddMonoidAlgebra.single b 1 ⊗ₜ[F] w)) :
    B₁ = B₂ :=
  linearMap_ext_single_tmul fun a v ↦ linearMap_ext_single_tmul fun b w ↦ h a b v w

/-- Left-factor linear map `v ↦ (p ⊗ₜ w ↦ ...)` used to construct `genWittBracket`. -/
noncomputable def genWittRightMap (pair : A →+ (V →ₗ[F] F)) (a : A) :
    V →ₗ[F] (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] (AddMonoidAlgebra F A ⊗[F] V) where
  toFun v := TensorProduct.lift ((AddMonoidAlgebra.basis A F).constr F fun b ↦
    { toFun := fun w ↦ AddMonoidAlgebra.single (a + b) 1 ⊗ₜ[F] (pair b v • w - pair a w • v)
      map_add' := fun _ _ ↦ by
        simp only [map_add, smul_add, add_smul]; rw [← TensorProduct.tmul_add]; congr 1; abel
      map_smul' := fun r _ ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [smul_comm (pair b v) r, ← smul_smul, ← smul_sub, TensorProduct.tmul_smul] })
  map_add' v₁ v₂ := linearMap_ext_single_tmul fun b w ↦ by
    rw [← AddMonoidAlgebra.basis_apply (R := A) F b]
    simp only [LinearMap.add_apply, TensorProduct.lift.tmul, Module.Basis.constr_basis,
      LinearMap.coe_mk, AddHom.coe_mk, map_add, add_smul, smul_add]
    rw [← TensorProduct.tmul_add]; congr 1; abel
  map_smul' r v := linearMap_ext_single_tmul fun b w ↦ by
    rw [← AddMonoidAlgebra.basis_apply (R := A) F b]
    simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul,
      Module.Basis.constr_basis, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
    rw [smul_comm (pair a w) r, ← smul_smul, ← smul_sub, TensorProduct.tmul_smul]

/-- The generalized Witt bilinear bracket on `AddMonoidAlgebra F A ⊗[F] V` induced by `pair`,
sending `(single a 1 ⊗ₜ v, single b 1 ⊗ₜ w)` to
`single (a + b) 1 ⊗ₜ (pair b v • w - pair a w • v)`. -/
@[expose] noncomputable def genWittBracket (pair : A →+ (V →ₗ[F] F)) :
    (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F]
      (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] (AddMonoidAlgebra F A ⊗[F] V) :=
  TensorProduct.lift ((AddMonoidAlgebra.basis A F).constr F (genWittRightMap pair))

/-- Definitional unfolding of `LieAlgebra.GenWitt.genWittBracket`. -/
theorem genWittBracket_def (pair : A →+ (V →ₗ[F] F)) :
    genWittBracket pair =
      TensorProduct.lift ((AddMonoidAlgebra.basis A F).constr F (genWittRightMap pair)) := rfl

/-- Evaluation of `LieAlgebra.GenWitt.genWittBracket` on `single a 1 ⊗ₜ[F] v` and
`single b 1 ⊗ₜ[F] w`. -/
@[simp, grind =] theorem genWittBracket_single_tmul (pair : A →+ (V →ₗ[F] F)) (a b : A) (v w : V) :
    genWittBracket pair (AddMonoidAlgebra.single a 1 ⊗ₜ[F] v)
        (AddMonoidAlgebra.single b 1 ⊗ₜ[F] w) =
      AddMonoidAlgebra.single (a + b) 1 ⊗ₜ[F] (pair b v • w - pair a w • v) := by
  rw [genWittBracket_def, ← AddMonoidAlgebra.basis_apply (R := A) F a,
    TensorProduct.lift.tmul, Module.Basis.constr_basis]
  simp only [genWittRightMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← AddMonoidAlgebra.basis_apply (R := A) F b, TensorProduct.lift.tmul,
    Module.Basis.constr_basis]; rfl

/-- `LieAlgebra.GenWitt.genWittBracket pair` is skew-symmetric for any pairing `pair`. -/
theorem genWittBracket_skew (pair : A →+ (V →ₗ[F] F)) (x y : AddMonoidAlgebra F A ⊗[F] V) :
    genWittBracket pair x y = -genWittBracket pair y x := by
  let B₂ : (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F]
      (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] (AddMonoidAlgebra F A ⊗[F] V) :=
    LinearMap.mk₂ F (fun p q ↦ -genWittBracket pair q p) (fun _ _ _ ↦ by simp; abel)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp)
  have heq : genWittBracket pair = B₂ := bilinear_ext_single_tmul fun a b v w ↦ by
    simp only [B₂, LinearMap.mk₂_apply, genWittBracket_single_tmul,
      add_comm b a, ← TensorProduct.tmul_neg, neg_sub]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

/-- `LieAlgebra.GenWitt.genWittBracket pair` is alternating for any pairing `pair`. -/
theorem genWittBracket_self (pair : A →+ (V →ₗ[F] F)) (x : AddMonoidAlgebra F A ⊗[F] V) :
    genWittBracket pair x x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul p v =>
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hp₁, hp₂, zero_add,
        add_zero]; rw [genWittBracket_skew pair (p₂ ⊗ₜ[F] v) (p₁ ⊗ₜ[F] v), neg_add_cancel]
    | single a r =>
      have hr : AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : F) := by
        simp [AddMonoidAlgebra.smul_single]
      rw [hr, ← TensorProduct.smul_tmul']; simp [genWittBracket_single_tmul]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, zero_add, add_zero]
    rw [genWittBracket_skew pair x₂ x₁, neg_add_cancel]

omit [AddCommMonoid A] in
private noncomputable def cyclicJacobiLinear
    (B : (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F]
      (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] (AddMonoidAlgebra F A ⊗[F] V))
    (y z : AddMonoidAlgebra F A ⊗[F] V) :
    (AddMonoidAlgebra F A ⊗[F] V) →ₗ[F] (AddMonoidAlgebra F A ⊗[F] V) where
  toFun x := B x (B y z) + B y (B z x) + B z (B x y)
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]; abel
  map_smul' _ _ := by simp only [map_smul, LinearMap.smul_apply, smul_add, RingHom.id_apply]

/-- `LieAlgebra.GenWitt.genWittBracket pair` satisfies the cyclic Jacobi identity for any pairing
`pair`. -/
theorem genWittBracket_jacobi (pair : A →+ (V →ₗ[F] F))
    (x y z : AddMonoidAlgebra F A ⊗[F] V) :
    genWittBracket pair x (genWittBracket pair y z) +
      genWittBracket pair y (genWittBracket pair z x) +
      genWittBracket pair z (genWittBracket pair x y) = 0 := by
  have hrot : ∀ p q r : AddMonoidAlgebra F A ⊗[F] V,
      cyclicJacobiLinear (genWittBracket pair) q r p =
        cyclicJacobiLinear (genWittBracket pair) p q r := fun p q r ↦ by
    simp only [cyclicJacobiLinear, LinearMap.coe_mk, AddHom.coe_mk]; abel
  have h1 : ∀ (b c : A) (w u : V), cyclicJacobiLinear (genWittBracket pair)
      (AddMonoidAlgebra.single b 1 ⊗ₜ[F] w) (AddMonoidAlgebra.single c 1 ⊗ₜ[F] u) = 0 :=
    fun b c w u ↦ linearMap_ext_single_tmul fun a v ↦ by
      simp only [cyclicJacobiLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        genWittBracket_single_tmul]
      rw [show a + (b + c) = a + b + c by ac_rfl, show b + (c + a) = a + b + c by ac_rfl,
        show c + (a + b) = a + b + c by ac_rfl, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
      suffices hzero : (pair (b + c) v • (pair c w • u - pair b u • w) -
          pair a (pair c w • u - pair b u • w) • v) + (pair (c + a) w • (pair a u • v -
          pair c v • u) - pair b (pair a u • v - pair c v • u) • w) + (pair (a + b) u •
          (pair b v • w - pair a w • v) - pair c (pair b v • w - pair a w • v) • u) = 0 by
        rw [hzero, TensorProduct.tmul_zero]
      simp only [map_add, LinearMap.add_apply, map_sub, map_smul, smul_eq_mul, sub_smul,
        add_smul, smul_sub, smul_smul, add_mul]
      rw [mul_comm (pair c v) (pair c w), mul_comm (pair b v) (pair b u),
        mul_comm (pair a w) (pair a u)]; abel
  have h2 : ∀ (c : A) (u : V) (p : AddMonoidAlgebra F A ⊗[F] V), cyclicJacobiLinear
      (genWittBracket pair) (AddMonoidAlgebra.single c 1 ⊗ₜ[F] u) p = 0 := fun c u p ↦
    linearMap_ext_single_tmul fun b w ↦ by
      rw [LinearMap.zero_apply, hrot]; exact DFunLike.congr_fun (h1 b c w u) p
  have h3 : ∀ p q : AddMonoidAlgebra F A ⊗[F] V, cyclicJacobiLinear (genWittBracket pair) q p = 0 :=
    fun p q ↦ linearMap_ext_single_tmul fun c u ↦ by
      rw [LinearMap.zero_apply, hrot]; exact DFunLike.congr_fun (h2 c u q) p
  exact DFunLike.congr_fun (h3 z y) x

end GenWittBracket

end GenWitt

/-! ### 2. Canonical Generalized Witt Lie Algebra Carrier `LieAlgebra.GenWitt` -/

/-- The generalized Witt Lie algebra `W(A, V, ⟪·, ·⟫)` over a commutative ring `F` associated to
an abelian group `A`, an `F`-module `V`, and a pairing `pair : A →+ (V →ₗ[F] F)` (where
`⟪v, a⟫ = pair a v`), modeled on `AddMonoidAlgebra F A ⊗[F] V`. -/
@[ext]
structure GenWitt {F A V : Type*} [CommRing F] [AddCommGroup A] [AddCommGroup V] [Module F V]
    (pair : A →+ (V →ₗ[F] F)) where
  /-- Underlying element of `AddMonoidAlgebra F A ⊗[F] V`. -/
  toAlg : AddMonoidAlgebra F A ⊗[F] V

namespace GenWitt

section Carrier

variable {F A V : Type*} [CommRing F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

/-- Construct an element of `GenWitt pair` from an element of `AddMonoidAlgebra F A ⊗[F] V`. -/
@[expose] def ofAlg (x : AddMonoidAlgebra F A ⊗[F] V) : GenWitt pair := ⟨x⟩

@[simp, grind =] theorem toAlg_ofAlg (x : AddMonoidAlgebra F A ⊗[F] V) :
    (ofAlg (pair := pair) x).toAlg = x := rfl

@[simp, grind =] theorem ofAlg_toAlg (x : GenWitt pair) : ofAlg x.toAlg = x := rfl

/-- Injectivity of `LieAlgebra.GenWitt.toAlg`. -/
theorem toAlg_injective : Function.Injective (toAlg : GenWitt pair → AddMonoidAlgebra F A ⊗[F] V) :=
  fun _ _ h ↦ GenWitt.ext h

noncomputable instance instZero : Zero (GenWitt pair) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (GenWitt pair) := ⟨fun x y ↦ ⟨x.toAlg + y.toAlg⟩⟩

noncomputable instance instNeg : Neg (GenWitt pair) := ⟨fun x ↦ ⟨-x.toAlg⟩⟩

noncomputable instance instSub : Sub (GenWitt pair) := ⟨fun x y ↦ ⟨x.toAlg - y.toAlg⟩⟩

noncomputable instance instSMulNat : SMul ℕ (GenWitt pair) := ⟨fun n x ↦ ⟨n • x.toAlg⟩⟩

noncomputable instance instSMulInt : SMul ℤ (GenWitt pair) := ⟨fun z x ↦ ⟨z • x.toAlg⟩⟩

noncomputable instance instSMul : SMul F (GenWitt pair) := ⟨fun c x ↦ ⟨c • x.toAlg⟩⟩

noncomputable instance instBracket : Bracket (GenWitt pair) (GenWitt pair) :=
  ⟨fun x y ↦ ⟨genWittBracket pair x.toAlg y.toAlg⟩⟩

@[simp, grind =] theorem toAlg_zero : (0 : GenWitt pair).toAlg = 0 := rfl

@[simp, grind =] theorem toAlg_add (x y : GenWitt pair) : (x + y).toAlg = x.toAlg + y.toAlg := rfl

@[simp, grind =] theorem toAlg_neg (x : GenWitt pair) : (-x).toAlg = -x.toAlg := rfl

@[simp, grind =] theorem toAlg_sub (x y : GenWitt pair) : (x - y).toAlg = x.toAlg - y.toAlg := rfl

@[simp, grind =] theorem toAlg_smul (c : F) (x : GenWitt pair) : (c • x).toAlg = c • x.toAlg := rfl

@[simp, grind =] theorem toAlg_lie (x y : GenWitt pair) :
    ⁅x, y⁆.toAlg = genWittBracket pair x.toAlg y.toAlg := rfl

noncomputable instance instAddCommGroup : AddCommGroup (GenWitt pair) :=
  toAlg_injective.addCommGroup toAlg rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module F (GenWitt pair) :=
  toAlg_injective.module F { toFun := toAlg, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

noncomputable instance instLieRing : LieRing (GenWitt pair) where
  add_lie _ _ _ := toAlg_injective (by simp)
  lie_add _ _ _ := toAlg_injective (by simp)
  lie_self x := toAlg_injective (by simpa using genWittBracket_self pair x.toAlg)
  leibniz_lie x y z := toAlg_injective <| by
    have hj := genWittBracket_jacobi pair x.toAlg y.toAlg z.toAlg
    rw [genWittBracket_skew pair z.toAlg x.toAlg, map_neg,
      genWittBracket_skew pair z.toAlg (genWittBracket pair x.toAlg y.toAlg)] at hj
    simp only [toAlg_lie, toAlg_add]; exact eq_of_sub_eq_zero (by rw [← hj]; abel)

noncomputable instance instLieAlgebra : LieAlgebra F (GenWitt pair) where
  lie_smul _ _ _ := toAlg_injective (by simp)

/-- `F`-linear equivalence identifying `GenWitt pair` with `AddMonoidAlgebra F A ⊗[F] V`. -/
noncomputable def toAlgEquiv : GenWitt pair ≃ₗ[F] (AddMonoidAlgebra F A ⊗[F] V) :=
  { toFun := toAlg, invFun := ofAlg, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem toAlgEquiv_apply (x : GenWitt pair) :
    (toAlgEquiv : GenWitt pair ≃ₗ[F] _) x = x.toAlg := by rw [toAlgEquiv]; rfl

@[simp] theorem toAlgEquiv_symm_apply (x : AddMonoidAlgebra F A ⊗[F] V) :
    (toAlgEquiv (pair := pair)).symm x = ofAlg x := by rw [toAlgEquiv]; rfl

/-- `F`-linear equivalence identifying `GenWitt pair` with `A →₀ V`. -/
noncomputable def toFinsuppEquiv : GenWitt pair ≃ₗ[F] (A →₀ V) :=
  let _ := Classical.decEq A
  toAlgEquiv.trans (((AddMonoidAlgebra.coeffLinearEquiv F).rTensor V).trans
    (TensorProduct.finsuppScalarLeft F V A))

/-- The canonical homogeneous element `genElem a v` (`a ⊗ v`) of `GenWitt pair`. -/
@[expose] noncomputable def genElem (a : A) (v : V) : GenWitt pair :=
  ⟨AddMonoidAlgebra.single a 1 ⊗ₜ[F] v⟩

/-- Definitional unfolding of `LieAlgebra.GenWitt.genElem`. -/
theorem genElem_def (a : A) (v : V) :
    (genElem a v : GenWitt pair) = ⟨AddMonoidAlgebra.single a 1 ⊗ₜ[F] v⟩ := rfl

@[simp, grind =] theorem toAlg_genElem (a : A) (v : V) :
    (genElem a v : GenWitt pair).toAlg = AddMonoidAlgebra.single a 1 ⊗ₜ[F] v := rfl

@[simp, grind =] theorem toFinsuppEquiv_genElem (a : A) (v : V) :
    toFinsuppEquiv (genElem a v : GenWitt pair) = Finsupp.single a v := by
  let _ := Classical.decEq A
  have hfwd := congrArg (TensorProduct.finsuppScalarLeft F V A)
    (TensorProduct.finsuppScalarLeft_symm_apply_single (R := F) (N := V) (ι := A) a v)
  rw [LinearEquiv.apply_symm_apply] at hfwd
  simpa [toFinsuppEquiv, LinearEquiv.rTensor] using hfwd.symm

@[simp, grind =] theorem toFinsuppEquiv_symm_single (a : A) (v : V) :
    (toFinsuppEquiv : GenWitt pair ≃ₗ[F] (A →₀ V)).symm (Finsupp.single a v) = genElem a v := by
  rw [LinearEquiv.symm_apply_eq, toFinsuppEquiv_genElem]

/-- The `F`-linear embedding `v ↦ genElem a v` into the degree-`a` summand of `GenWitt pair`. -/
noncomputable def genElemLinear (a : A) : V →ₗ[F] GenWitt pair where
  toFun := genElem a
  map_add' _ _ := toAlg_injective (by simp [TensorProduct.tmul_add])
  map_smul' _ _ := toAlg_injective (by simp [TensorProduct.tmul_smul])

@[simp, grind =] theorem genElemLinear_apply (a : A) (v : V) :
    (genElemLinear a : V →ₗ[F] GenWitt pair) v = genElem a v := by simp [genElemLinear]

@[simp] theorem genElem_zero (a : A) : (genElem a (0 : V) : GenWitt pair) = 0 :=
  (genElemLinear a).map_zero

theorem genElem_add (a : A) (v w : V) : (genElem a (v + w) : GenWitt pair) =
    genElem a v + genElem a w := (genElemLinear a).map_add v w

@[simp] theorem genElem_neg (a : A) (v : V) : (genElem a (-v) : GenWitt pair) =
    -(genElem a v : GenWitt pair) := (genElemLinear a).map_neg v

theorem genElem_sub (a : A) (v w : V) : (genElem a (v - w) : GenWitt pair) =
    genElem a v - genElem a w := (genElemLinear a).map_sub v w

theorem genElem_smul (a : A) (c : F) (v : V) : (genElem a (c • v) : GenWitt pair) =
    c • (genElem a v : GenWitt pair) := (genElemLinear a).map_smul c v

/-- Defining Lie bracket relation on generators of `GenWitt pair`:
`⁅genElem a v, genElem b w⁆ = genElem (a + b) (pair b v • w - pair a w • v)`. -/
@[simp, grind =] theorem lie_genElem_genElem (a b : A) (v w : V) :
    ⁅(genElem a v : GenWitt pair), (genElem b w : GenWitt pair)⁆ =
      genElem (a + b) (pair b v • w - pair a w • v) :=
  toAlg_injective (by simp [genWittBracket_single_tmul])

/-- Two elements of `GenWitt pair` are equal iff all their `toFinsuppEquiv` coordinates agree. -/
theorem ext_coeff {x y : GenWitt pair}
    (h : ∀ a : A, toFinsuppEquiv x a = toFinsuppEquiv y a) : x = y :=
  toFinsuppEquiv.injective (Finsupp.ext h)

/-- Two `F`-linear maps out of `GenWitt pair` agree iff they agree on all `genElem a v`. -/
theorem linearMap_ext_genElem {M : Type*} [AddCommMonoid M] [Module F M]
    {φ₁ φ₂ : GenWitt pair →ₗ[F] M}
    (h : ∀ (a : A) (v : V), φ₁ (genElem a v) = φ₂ (genElem a v)) : φ₁ = φ₂ := by
  have hψ : φ₁.comp toAlgEquiv.symm.toLinearMap = φ₂.comp toAlgEquiv.symm.toLinearMap :=
    linearMap_ext_single_tmul fun a v ↦ by simpa [genElem_def, ofAlg] using h a v
  ext x; simpa [ofAlg] using DFunLike.congr_fun hψ x.toAlg

private lemma bilinear_ext_genElem {M : Type*} [AddCommMonoid M] [Module F M]
    {B₁ B₂ : GenWitt pair →ₗ[F] GenWitt pair →ₗ[F] M}
    (h : ∀ (a b : A) (v w : V),
      B₁ (genElem a v) (genElem b w) = B₂ (genElem a v) (genElem b w)) : B₁ = B₂ :=
  linearMap_ext_genElem fun a v ↦ linearMap_ext_genElem fun b w ↦ h a b v w

/-- Two Lie algebra homomorphisms out of `GenWitt pair` agree iff they agree on all generators
`genElem a v`. -/
theorem ext_genElem {L' : Type*} [LieRing L'] [LieAlgebra F L']
    {φ₁ φ₂ : GenWitt pair →ₗ⁅F⁆ L'}
    (h : ∀ (a : A) (v : V), φ₁ (genElem a v) = φ₂ (genElem a v)) : φ₁ = φ₂ :=
  LieHom.ext fun x ↦ DFunLike.congr_fun
    (linearMap_ext_genElem (φ₁ := (φ₁ : GenWitt pair →ₗ[F] L')) h) x

/-- Whenever `v ≠ 0`, the generator `genElem a v` in `GenWitt pair` is nonzero. -/
theorem genElem_ne_zero {a : A} {v : V} (hv : v ≠ 0) : (genElem a v : GenWitt pair) ≠ 0 := by
  intro h; have h1 := congrArg (fun x : GenWitt pair ↦ toFinsuppEquiv x a) h
  simp only [toFinsuppEquiv_genElem, Finsupp.single_eq_same, map_zero, FunLike.coe_zero,
    Pi.zero_apply] at h1; exact hv h1

/-- For any fixed `a : A`, `v ↦ genElem a v` is injective. -/
theorem genElem_injective_right (a : A) :
    Function.Injective (fun v : V ↦ (genElem a v : GenWitt pair)) := fun _ _ h ↦ by
  simpa using congrArg (fun x : GenWitt pair ↦ toFinsuppEquiv x a) h

/-- For any nonzero `v : V`, `a ↦ genElem a v` is injective. -/
theorem genElem_injective_left {v : V} (hv : v ≠ 0) :
    Function.Injective (fun a : A ↦ (genElem a v : GenWitt pair)) := fun a b h ↦ by
  have h1 := congrArg (fun x : GenWitt pair ↦ toFinsuppEquiv x a) h
  simp only [toFinsuppEquiv_genElem, Finsupp.single_eq_same] at h1
  by_contra hne; rw [Finsupp.single_eq_of_ne hne] at h1; exact hv h1

end Carrier

section NonAbelian

variable {F A V : Type*} [Field F] [AddCommGroup A] [AddCommGroup V] [Module F V]
  {pair : A →+ (V →ₗ[F] F)}

/-- Over a field `F`, whenever `pair ≠ 0`, `GenWitt pair` is not Lie abelian. -/
theorem not_isLieAbelian_of_ne_zero (hpair : pair ≠ 0) : ¬IsLieAbelian (GenWitt pair) := by
  intro hab
  obtain ⟨a, ha⟩ : ∃ a : A, pair a ≠ 0 := by by_contra! h0; exact hpair (DFunLike.ext _ _ h0)
  obtain ⟨v, hv⟩ : ∃ v : V, pair a v ≠ 0 := by by_contra! h0; exact ha (LinearMap.ext h0)
  have hv0 : v ≠ 0 := fun h0 ↦ hv (by rw [h0, map_zero])
  have hlie : ⁅(genElem a v : GenWitt pair), (genElem (0 : A) v : GenWitt pair)⁆ = 0 :=
    trivial_lie_zero _ _ _ _
  have hc := congrArg (fun x : GenWitt pair ↦ toFinsuppEquiv x a) hlie
  simp only [lie_genElem_genElem, add_zero, map_zero, LinearMap.zero_apply, zero_smul, zero_sub,
    genElem_neg, map_neg, toFinsuppEquiv_genElem, Finsupp.single_eq_same, FunLike.coe_neg,
    Pi.neg_apply, FunLike.coe_zero, Pi.zero_apply] at hc
  rw [neg_eq_zero, smul_eq_zero] at hc; exact hc.elim hv hv0

/-- Over a field `F`, whenever `A` is nontrivial and `pair` is non-degenerate, `GenWitt pair` is
not Lie abelian. -/
theorem not_isLieAbelian [Nontrivial A] (hpnd : IsNondegenerate pair) :
    ¬IsLieAbelian (GenWitt pair) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact not_isLieAbelian_of_ne_zero fun h0 ↦ ha ((hpnd a).mp (by rw [h0, AddMonoidHom.zero_apply]))

end NonAbelian

/-! ### 3. Rank-1 Isomorphism to Witt-Type Lie Algebras -/

section EvalVec

variable {F A V : Type*} [CommRing F] [AddCommGroup A] [AddCommGroup V] [Module F V]

/-- The additive map `a ↦ pair a v` (`v : V`) induced by `pair : A →+ (V →ₗ[F] F)`. -/
@[expose] def evalVec (pair : A →+ (V →ₗ[F] F)) (v : V) : A →+ F :=
  (LinearMap.applyₗ v).toAddMonoidHom.comp pair

/-- Definitional unfolding of `LieAlgebra.GenWitt.evalVec`. -/
theorem evalVec_def (pair : A →+ (V →ₗ[F] F)) (v : V) :
    evalVec pair v = (LinearMap.applyₗ v).toAddMonoidHom.comp pair := rfl

@[simp, grind =] theorem evalVec_apply (pair : A →+ (V →ₗ[F] F)) (v : V) (a : A) :
    evalVec pair v a = pair a v := rfl

end EvalVec

section RankOne

variable {F A V : Type*} [Field F] [AddCommGroup A] [AddCommGroup V] [Module F V]

/-- Linear equivalence `F ≃ₗ[F] V` determined by a nonzero spanning vector `v : V`. -/
noncomputable def spanEquiv (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) :
    F ≃ₗ[F] V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton F V v)
    ⟨fun c₁ c₂ h ↦ by
      have hc : (c₁ - c₂) • v = 0 := by
        simpa [sub_smul, sub_eq_zero, LinearMap.toSpanSingleton_apply] using h
      exact sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hv), hspan⟩

/-- Coordinate functional `V →ₗ[F] F` relative to a spanning nonzero vector `v : V`. -/
noncomputable def coordOfSpan (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) :
    V →ₗ[F] F :=
  (spanEquiv v hv hspan).symm.toLinearMap

/-- Definitional unfolding of `LieAlgebra.GenWitt.coordOfSpan`. -/
theorem coordOfSpan_def (v : V) (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) :
    coordOfSpan v hv hspan = (spanEquiv v hv hspan).symm.toLinearMap := by rw [coordOfSpan]

/-- Scalar reconstruction `coordOfSpan v hv hspan u • v = u`. -/
@[simp, grind =] theorem coordOfSpan_smul_self (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u) (u : V) : coordOfSpan v hv hspan u • v = u :=
  (spanEquiv v hv hspan).apply_symm_apply u

/-- Normalization `coordOfSpan v hv hspan v = 1` at the spanning vector `v`. -/
@[simp, grind =] theorem coordOfSpan_self (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u) : coordOfSpan v hv hspan v = 1 := by
  have hsub : (coordOfSpan v hv hspan v - 1) • v = 0 := by rw [sub_smul, one_smul]; simp
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

/-- If `pair` is non-degenerate and `v : V` spans `V`, then `evalVec pair v` is injective. -/
theorem evalVec_injective_of_span {pair : A →+ (V →ₗ[F] F)} (hpnd : IsNondegenerate pair)
    {v : V} (hspan : ∀ u : V, ∃ c : F, c • v = u) :
    Function.Injective (evalVec pair v) := by
  intro a b hab
  have hdiff : pair a v - pair b v = 0 := by simpa [evalVec_apply, sub_eq_zero] using hab
  rw [← sub_eq_zero]; refine (hpnd (a - b)).mp (LinearMap.ext fun u ↦ ?_)
  obtain ⟨c, rfl⟩ := hspan u; simp [map_sub, map_smul, smul_eq_mul, hdiff]

/-- Canonical Lie algebra isomorphism `GenWitt pair ≃ₗ⁅F⁆ WittType (evalVec pair v)` determined by
a nonzero spanning vector `v : V`, sending `genElem a u` to `coordOfSpan v hv hspan u • e a`
and `e a` back to `genElem a v`. -/
noncomputable def wittTypeEquivOfBasisVec (pair : A →+ (V →ₗ[F] F)) (v : V) (hv : v ≠ 0)
    (hspan : ∀ u : V, ∃ c : F, c • v = u) :
    GenWitt pair ≃ₗ⁅F⁆ WittType (evalVec pair v) :=
  let toL : GenWitt pair →ₗ[F] WittType (evalVec pair v) :=
    (TensorProduct.lift ((AddMonoidAlgebra.basis A F).constr F fun a ↦
      LinearMap.smulRight (coordOfSpan v hv hspan) (WittType.e a))).comp toAlgEquiv.toLinearMap
  let invL : WittType (evalVec pair v) →ₗ[F] GenWitt pair :=
    (WittType.basis : Module.Basis A F (WittType (evalVec pair v))).constr F fun a ↦ genElem a v
  have hto : ∀ (a : A) (u : V),
      toL (genElem a u) = coordOfSpan v hv hspan u • WittType.e a := fun a u ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toAlgEquiv_apply, toAlg_genElem,
      ← AddMonoidAlgebra.basis_apply (R := A) F a, TensorProduct.lift.tmul,
      Module.Basis.constr_basis, LinearMap.smulRight_apply]
  have hinv : ∀ a : A, invL (WittType.e a) = genElem a v := fun a ↦ by
    rw [← WittType.basis_apply a, Module.Basis.constr_basis]
  { toLinearMap := toL, invFun := invL
    left_inv := fun x ↦ DFunLike.congr_fun (show invL.comp toL = LinearMap.id from
      linearMap_ext_genElem fun a u ↦ by simp [hto a u, hinv a, ← genElem_smul]) x
    right_inv := fun y ↦ DFunLike.congr_fun (show toL.comp invL = LinearMap.id from
      WittType.linearMap_ext_e fun a ↦ by simp [hinv a, hto a v]) y
    map_lie' := fun {x y} ↦ by
      let B₁ : GenWitt pair →ₗ[F] GenWitt pair →ₗ[F] WittType (evalVec pair v) :=
        LinearMap.mk₂ F (fun p q ↦ toL ⁅p, q⁆) (fun _ _ _ ↦ by simp [add_lie])
          (fun _ _ _ ↦ by simp [smul_lie]) (fun _ _ _ ↦ by simp [lie_add])
          (fun _ _ _ ↦ by simp [lie_smul])
      let B₂ : GenWitt pair →ₗ[F] GenWitt pair →ₗ[F] WittType (evalVec pair v) :=
        LinearMap.mk₂ F (fun p q ↦ ⁅toL p, toL q⁆) (fun _ _ _ ↦ by simp [add_lie])
          (fun _ _ _ ↦ by simp [smul_lie]) (fun _ _ _ ↦ by simp [lie_add])
          (fun _ _ _ ↦ by simp [lie_smul])
      have heq : B₁ = B₂ := bilinear_ext_genElem fun a b u w ↦ by
        simp only [B₁, B₂, LinearMap.mk₂_apply, lie_genElem_genElem, hto, smul_lie, lie_smul,
          WittType.lie_e_e, evalVec_apply, smul_smul]
        have hu : u = coordOfSpan v hv hspan u • v := (coordOfSpan_smul_self v hv hspan u).symm
        have hw : w = coordOfSpan v hv hspan w • v := (coordOfSpan_smul_self v hv hspan w).symm
        have hsub : pair b u • w - pair a w • u = (coordOfSpan v hv hspan u *
            coordOfSpan v hv hspan w * (pair b v - pair a v)) • v := by
          conv_lhs => rw [hu, hw]
          simp only [map_smul, smul_eq_mul, smul_smul]; rw [← sub_smul]; congr 1; ring
        rw [hsub, map_smul, smul_eq_mul, coordOfSpan_self, mul_one]; congr 1; ring
      exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y }

@[simp, grind =] theorem wittTypeEquivOfBasisVec_genElem (pair : A →+ (V →ₗ[F] F)) (v : V)
    (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) (a : A) (u : V) :
    wittTypeEquivOfBasisVec pair v hv hspan (genElem a u) =
      coordOfSpan v hv hspan u • WittType.e a := by
  change ((TensorProduct.lift ((AddMonoidAlgebra.basis A F).constr F fun a ↦
    LinearMap.smulRight (coordOfSpan v hv hspan) (WittType.e a))).comp
      toAlgEquiv.toLinearMap) (genElem a u) = _
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toAlgEquiv_apply, toAlg_genElem,
    ← AddMonoidAlgebra.basis_apply (R := A) F a, TensorProduct.lift.tmul,
    Module.Basis.constr_basis, LinearMap.smulRight_apply]

/-- Evaluation of `wittTypeEquivOfBasisVec` at `genElem a v`. -/
@[grind =] theorem wittTypeEquivOfBasisVec_genElem_self (pair : A →+ (V →ₗ[F] F)) (v : V)
    (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) (a : A) :
    wittTypeEquivOfBasisVec pair v hv hspan (genElem a v) = WittType.e a := by simp

@[simp, grind =] theorem wittTypeEquivOfBasisVec_symm_e (pair : A →+ (V →ₗ[F] F)) (v : V)
    (hv : v ≠ 0) (hspan : ∀ u : V, ∃ c : F, c • v = u) (a : A) :
    (wittTypeEquivOfBasisVec pair v hv hspan).symm (WittType.e a) = genElem a v := by
  change ((WittType.basis : Module.Basis A F (WittType (evalVec pair v))).constr F
    fun a ↦ genElem a v) (WittType.e a) = _
  rw [← WittType.basis_apply a, Module.Basis.constr_basis]

/-- When `Module.rank F V = 1`, `char F = 0`, `A` is nontrivial, and `pair` is non-degenerate,
`GenWitt pair` is Lie-isomorphic to a Witt-type Lie algebra `WittType f` for an injective
additive map `f : A →+ F` with infinite range. -/
theorem exists_wittType_lieEquiv_of_rank_eq_one [CharZero F] [Nontrivial A]
    {pair : A →+ (V →ₗ[F] F)} (hrank : Module.rank F V = 1) (hpnd : IsNondegenerate pair) :
    ∃ f : A →+ F, Function.Injective f ∧ Set.Infinite (Set.range f) ∧
      Nonempty (GenWitt pair ≃ₗ⁅F⁆ WittType f) := by
  obtain ⟨v, hv, hspan⟩ := rank_eq_one_iff.mp hrank
  have hf : Function.Injective (evalVec pair v) := evalVec_injective_of_span hpnd hspan
  have _ : Infinite A := hpnd.infinite
  exact ⟨evalVec pair v, hf, Set.infinite_range_of_injective hf,
    ⟨wittTypeEquivOfBasisVec pair v hv hspan⟩⟩

end RankOne

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Standard dot-product pairing `(ℤ × ℤ) →+ ((Fin 2 → ℚ) →ₗ[ℚ] ℚ)`. -/
@[expose] noncomputable def stdDotPair : (ℤ × ℤ) →+ ((Fin 2 → ℚ) →ₗ[ℚ] ℚ) where
  toFun a :=
    { toFun := fun v ↦ (a.1 : ℚ) * v 0 + (a.2 : ℚ) * v 1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_zero' := LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; ring

@[simp, grind =] theorem stdDotPair_apply (a : ℤ × ℤ) (v : Fin 2 → ℚ) :
    stdDotPair a v = (a.1 : ℚ) * v 0 + (a.2 : ℚ) * v 1 := rfl

/-- `LieAlgebra.GenWitt.stdDotPair` is non-degenerate on `(ℤ × ℤ, Fin 2 → ℚ)`. -/
theorem isNondegenerate_stdDotPair : IsNondegenerate stdDotPair := by
  rintro ⟨m, n⟩; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h1 := LinearMap.congr_fun h ![1, 0]; have h2 := LinearMap.congr_fun h ![0, 1]
  simp only [stdDotPair_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_zero, add_zero, zero_add, LinearMap.zero_apply, Int.cast_eq_zero] at h1 h2
  ext <;> simp [h1, h2]

/-- Non-vacuity witness (`dim V = 2`): `GenWitt stdDotPair` is non-abelian. -/
theorem not_isLieAbelian_stdDotPair : ¬IsLieAbelian (GenWitt stdDotPair) :=
  not_isLieAbelian isNondegenerate_stdDotPair

/-- Standard multiplication pairing `ℤ →+ (ℚ →ₗ[ℚ] ℚ)` sending `(m, v)` to `(m : ℚ) * v`. -/
@[expose] noncomputable def stdMulPair : ℤ →+ (ℚ →ₗ[ℚ] ℚ) where
  toFun m := (m : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul]

@[simp, grind =] theorem stdMulPair_apply (m : ℤ) (v : ℚ) :
    stdMulPair m v = (m : ℚ) * v := by simp [stdMulPair]

/-- `LieAlgebra.GenWitt.stdMulPair` is non-degenerate on `(ℤ, ℚ)`. -/
theorem isNondegenerate_stdMulPair : IsNondegenerate stdMulPair := fun m ↦
  ⟨fun h ↦ by simpa using LinearMap.congr_fun h (1 : ℚ), fun h ↦ by subst h; simp⟩

/-- Non-vacuity witness (`dim V = 1`): `GenWitt stdMulPair` is non-abelian. -/
theorem not_isLieAbelian_stdMulPair : ¬IsLieAbelian (GenWitt stdMulPair) :=
  not_isLieAbelian isNondegenerate_stdMulPair

end ConcreteWitnesses

end GenWitt

end LieAlgebra
