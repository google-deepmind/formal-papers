module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Cyclic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.RankTwo.Basic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
public import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Prod

import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Primary.Subgroup
import TauCeti.LinearAlgebra.QuadraticForm.Representation

/-!
# Anisotropic finite quadratic modules, anisotropic cores, and small-universe models

For a finite quadratic module `(A, q)`, we introduce anisotropy (`IsAnisotropic`), prove its
equivalence with the absence of nontrivial quadratic-isotropic subgroups and its prime-by-prime
primary decomposition criterion, characterize maximal quadratic-isotropic subgroups `H ≤ A` by
anisotropy of `H⊥ / H`, construct the anisotropic core `A.anisotropicCore`, and record positive
and negative nontrivial witnesses (`dyadicCyclic 1 1` and `dyadicU 1`).

We also construct the canonical trivial module `zero : FiniteQuadraticModule.{0}`, its left and
right unit-projection isometries (`prodSubsingletonLeftIsometry`, `prodSubsingletonRightIsometry`),
and small-universe transport `smallModel` with its canonical isometry `smallModelIsometry`.

## Main declarations

* `neg_neg`, `IsAnisotropic`, `isAnisotropic_def`, `IsAnisotropic.eq_zero_of_quadratic_eq_zero`,
  `isAnisotropic_iff_forall_isIsotropic_eq_bot`, `isAnisotropic_of_subsingleton`,
  `IsAnisotropic.restrict`, `Isometry.isAnisotropic_iff`, `isAnisotropic_neg_iff`,
  `isAnisotropic_iff_forall_primaryComponent`, `isAnisotropic_iff_forall_primeFactors`,
  `isAnisotropic_orthogonalQuotient_iff_maximal`, `exists_maximal_isIsotropic`,
  `maximalIsotropicSubgroup`, `maximalIsotropicSubgroup_def`, `maximal_maximalIsotropicSubgroup`,
  `isIsotropic_maximalIsotropicSubgroup`, `anisotropicCore`, `anisotropicCore_def`,
  `isAnisotropic_anisotropicCore`, `IsNondegenerate.isNondegenerate_anisotropicCore`,
  `IsNondegenerate.gaussSign_anisotropicCore`, `isAnisotropic_dyadicCyclic_one`,
  `isAnisotropic_oddCyclic_prime`, `not_isAnisotropic_dyadicU`,
  `nontrivial_and_isAnisotropic_dyadicCyclic_one`, `nontrivial_and_not_isAnisotropic_dyadicU_one`:
  anisotropy, primary decomposition, maximal isotropic reduction, anisotropic cores, and witnesses.
* `zero`, `zero_def`, `instSubsingletonZero`, `natCard_zero`, `isNondegenerate_zero`,
  `isMetabolic_zero`, `isAnisotropic_zero`, `gaussSign_zero`, `prodSubsingletonLeftIsometry`,
  `prodSubsingletonRightIsometry`, `smallModel`, `smallModel_def`, `smallModelIsometry`,
  `smallModelIsometry_def`, `isNondegenerate_smallModel_iff`, `IsNondegenerate.smallModel`,
  `isMetabolic_smallModel_iff`, `isAnisotropic_smallModel_iff`, `natCard_smallModel`,
  `gaussSum_smallModel`, `gaussSign_smallModel`: canonical trivial module and small-universe model.

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace TauCeti.FiniteQuadraticModule

/-! ## Anisotropic modules, primary decomposition, and maximal isotropic reduction -/

section Anisotropic

/-- Negating the quadratic form of a finite quadratic module twice recovers the original module. -/
@[simp]
theorem neg_neg (A : FiniteQuadraticModule.{u}) : A.neg.neg = A := by
  rw [← twist_neg_one, ← twist_neg_one, ← twist_mul]; norm_num

/-- A finite quadratic module `(A, q)` is anisotropic if `q(x) = 0` implies `x = 0` for all `x`. -/
def IsAnisotropic (A : FiniteQuadraticModule.{u}) : Prop :=
  A.quadratic.Anisotropic

/-- Unfolded elementwise definition of `IsAnisotropic`. -/
theorem isAnisotropic_def (A : FiniteQuadraticModule.{u}) :
    A.IsAnisotropic ↔ ∀ x : A, A.quadratic x = 0 → x = 0 := Iff.rfl

/-- In an anisotropic module, any element of zero quadratic value vanishes. -/
theorem IsAnisotropic.eq_zero_of_quadratic_eq_zero {A : FiniteQuadraticModule.{u}}
    (hA : A.IsAnisotropic) {x : A} (hx : A.quadratic x = 0) : x = 0 :=
  hA x hx

/-- A finite quadratic module is anisotropic iff `⊥` is its sole quadratic-isotropic subgroup. -/
@[grind =]
theorem isAnisotropic_iff_forall_isIsotropic_eq_bot (A : FiniteQuadraticModule.{u}) :
    A.IsAnisotropic ↔ ∀ H : AddSubgroup A, A.IsIsotropic H → H = ⊥ := by
  rw [isAnisotropic_def]
  refine ⟨fun hA H hH ↦ (AddSubgroup.eq_bot_iff_forall H).mpr fun x hx ↦
    hA x (A.isIsotropic_def.mp hH x hx), fun h x hx ↦ AddSubgroup.zmultiples_eq_bot.mp <|
      h _ ((A.isIsotropic_zmultiples_iff x).mpr ((A.isIsotropicElem_def x).mpr hx))⟩

/-- Every subsingleton finite quadratic module is anisotropic. -/
theorem isAnisotropic_of_subsingleton (A : FiniteQuadraticModule.{u}) [Subsingleton A] :
    A.IsAnisotropic :=
  fun x _ ↦ Subsingleton.elim x 0

/-- Restricting an anisotropic finite quadratic module to any subgroup preserves anisotropy. -/
theorem IsAnisotropic.restrict {A : FiniteQuadraticModule.{u}} (hA : A.IsAnisotropic)
    (S : AddSubgroup A) : (A.restrict S).IsAnisotropic :=
  fun x hx ↦ Subtype.ext (hA x.val ((A.restrict_quadratic S x).symm.trans hx))

/-- Quadratic isometries preserve and reflect anisotropy. -/
theorem Isometry.isAnisotropic_iff {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (e : Isometry A B) : A.IsAnisotropic ↔ B.IsAnisotropic :=
  QuadraticMap.Equivalent.anisotropic_iff ⟨e⟩

/-- Form negation preserves and reflects anisotropy. -/
@[simp, grind =]
theorem isAnisotropic_neg_iff (A : FiniteQuadraticModule.{u}) :
    A.neg.IsAnisotropic ↔ A.IsAnisotropic := by
  rw [isAnisotropic_def, isAnisotropic_def]
  exact forall_congr' fun (x : A) ↦ imp_congr_left (by rw [A.neg_quadratic, neg_eq_zero])

/-- **Primary criterion for anisotropy.** A finite quadratic module `A` is anisotropic if and only
if its restriction to `AddCommGroup.primaryComponent A p` is anisotropic for every prime `p`. -/
theorem isAnisotropic_iff_forall_primaryComponent (A : FiniteQuadraticModule.{u}) :
    A.IsAnisotropic ↔
      ∀ p : ℕ, p.Prime → (A.restrict (AddCommGroup.primaryComponent A p)).IsAnisotropic := by
  refine ⟨fun hA p _ ↦ hA.restrict _, fun h ↦ ?_⟩
  rw [isAnisotropic_iff_forall_isIsotropic_eq_bot]
  refine fun H hH ↦
    (FiniteBilinearModule.addSubgroup_eq_iff_primaryPart_eq H ⊥).mpr fun p hp ↦ ?_
  have hbot : AddSubgroup.primaryPart (⊥ : AddSubgroup A) p = ⊥ := by
    ext x
    rw [AddSubgroup.mem_primaryPart_iff, AddSubgroup.mem_bot, AddSubgroup.mem_bot,
      ZeroMemClass.coe_eq_zero]
  rw [hbot]
  exact (isAnisotropic_iff_forall_isIsotropic_eq_bot _).mp (h p hp)
    (AddSubgroup.primaryPart H p) ((A.isIsotropic_iff_primaryPart H).mp hH p hp)

/-- `A` is anisotropic iff each prime-factor primary restriction is anisotropic. -/
theorem isAnisotropic_iff_forall_primeFactors (A : FiniteQuadraticModule.{u}) :
    A.IsAnisotropic ↔
      ∀ p : (Nat.card A).primeFactors,
        (A.restrict (AddCommGroup.primaryComponent A p.val)).IsAnisotropic := by
  rw [isAnisotropic_iff_forall_primaryComponent]
  refine ⟨fun h p ↦ h p.val (Nat.prime_of_mem_primeFactors p.property), fun h p hp ↦ ?_⟩
  by_cases hdvd : p ∣ Nat.card A
  · exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩⟩
  · have : Subsingleton (A.restrict (AddCommGroup.primaryComponent A p)) :=
      FiniteBilinearModule.subsingleton_primaryComponent_of_not_dvd hp hdvd
    exact isAnisotropic_of_subsingleton (A.restrict (AddCommGroup.primaryComponent A p))

/-- **Maximal isotropic subgroup characterization.** For a quadratic-isotropic subgroup `H ≤ A`,
`H⊥ / H` is anisotropic if and only if `H` is maximal among quadratic-isotropic subgroups of `A`. -/
theorem isAnisotropic_orthogonalQuotient_iff_maximal {A : FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).IsAnisotropic ↔ Maximal A.IsIsotropic H := by
  rw [isAnisotropic_def]
  refine ⟨fun haniso ↦ ⟨hH, fun K hK hHK x hxK ↦ ?_⟩, fun hmax q hq ↦ ?_⟩
  · have hxperp : x ∈ A.toFiniteBilinearModule.orthogonalComplement H :=
      A.toFiniteBilinearModule.orthogonalComplement_anti hHK
        (hK.le_orthogonalComplement hxK)
    let x' : A.toFiniteBilinearModule.orthogonalComplement H := ⟨x, hxperp⟩
    exact (A.orthogonalQuotientMk_eq_zero_iff H hH x').mp <|
      haniso _ ((A.orthogonalQuotient_quadratic_mk H hH x').trans (A.isIsotropic_def.mp hK x hxK))
  · induction q using orthogonalQuotient_induction_on with
    | mk x =>
      have hqx : A.quadratic x.val = 0 := (A.orthogonalQuotient_quadratic_mk H hH x).symm.trans hq
      have hK : A.IsIsotropic (H ⊔ AddSubgroup.zmultiples x.val) := by
        rw [A.isIsotropic_def]
        intro z hz
        obtain ⟨h, hh, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp hz
        have hqw : A.quadratic w = 0 :=
          A.isIsotropic_def.mp ((A.isIsotropic_zmultiples_iff x.val).mpr
            ((A.isIsotropicElem_def x.val).mpr hqx)) w hw
        have hpair : A.toFiniteBilinearModule.pairing h w = 0 := by
          rw [A.toFiniteBilinearModule.pairing_comm]
          exact (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H w).mp
            ((AddSubgroup.zmultiples_le.mpr x.property) hw) h hh
        rw [QuadraticMap.map_add A.quadratic, A.isIsotropic_def.mp hH h hh, hqw,
          A.polar_eq_pairing, hpair, add_zero, add_zero]
      exact (A.orthogonalQuotientMk_eq_zero_iff H hH x).mpr <|
        hmax.2 hK le_sup_left (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x.val))

/-- Every finite quadratic module admits a maximal quadratic-isotropic subgroup. -/
theorem exists_maximal_isIsotropic (A : FiniteQuadraticModule.{u}) :
    ∃ H : AddSubgroup A, Maximal A.IsIsotropic H := by
  have : Finite (AddSubgroup A) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Set.Finite.exists_maximal (Set.toFinite {H : AddSubgroup A | A.IsIsotropic H})
    ⟨⊥, A.isIsotropic_bot⟩

/-- Chosen maximal quadratic-isotropic subgroup of a finite quadratic module `A`. -/
@[expose] noncomputable def maximalIsotropicSubgroup (A : FiniteQuadraticModule.{u}) :
    AddSubgroup A :=
  (exists_maximal_isIsotropic A).choose

/-- Explicit choice formula for `maximalIsotropicSubgroup`. -/
theorem maximalIsotropicSubgroup_def (A : FiniteQuadraticModule.{u}) :
    A.maximalIsotropicSubgroup = (exists_maximal_isIsotropic A).choose := rfl

/-- `A.maximalIsotropicSubgroup` is maximal among quadratic-isotropic subgroups of `A`. -/
theorem maximal_maximalIsotropicSubgroup (A : FiniteQuadraticModule.{u}) :
    Maximal A.IsIsotropic A.maximalIsotropicSubgroup :=
  (exists_maximal_isIsotropic A).choose_spec

/-- `A.maximalIsotropicSubgroup` is quadratically isotropic in `A`. -/
@[simp]
theorem isIsotropic_maximalIsotropicSubgroup (A : FiniteQuadraticModule.{u}) :
    A.IsIsotropic A.maximalIsotropicSubgroup :=
  (maximal_maximalIsotropicSubgroup A).prop

/-- The anisotropic core `H⊥ / H` of `A` along `H = A.maximalIsotropicSubgroup`. -/
@[expose] noncomputable def anisotropicCore (A : FiniteQuadraticModule.{u}) :
    FiniteQuadraticModule.{u} :=
  A.orthogonalQuotient A.maximalIsotropicSubgroup A.isIsotropic_maximalIsotropicSubgroup

/-- Explicit orthogonal-quotient definition of `anisotropicCore`. -/
theorem anisotropicCore_def (A : FiniteQuadraticModule.{u}) :
    A.anisotropicCore =
      A.orthogonalQuotient A.maximalIsotropicSubgroup A.isIsotropic_maximalIsotropicSubgroup := rfl

/-- The anisotropic core of any finite quadratic module is anisotropic. -/
@[simp]
theorem isAnisotropic_anisotropicCore (A : FiniteQuadraticModule.{u}) :
    A.anisotropicCore.IsAnisotropic :=
  (isAnisotropic_orthogonalQuotient_iff_maximal A.isIsotropic_maximalIsotropicSubgroup).mpr
    A.maximal_maximalIsotropicSubgroup

/-- The anisotropic core of a nondegenerate finite quadratic module is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_anisotropicCore {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) : A.anisotropicCore.IsNondegenerate :=
  hA.isNondegenerate_orthogonalQuotient A.isIsotropic_maximalIsotropicSubgroup

/-- The anisotropic core of a nondegenerate finite quadratic module has the same Gauss sign. -/
@[simp]
theorem IsNondegenerate.gaussSign_anisotropicCore {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) : A.anisotropicCore.gaussSign = A.gaussSign :=
  A.gaussSign_orthogonalQuotient hA A.isIsotropic_maximalIsotropicSubgroup

/-- Nikulin's order-`2` dyadic cyclic generator `q_θ^{(2)}(2)` (`θ` odd) is anisotropic. -/
theorem isAnisotropic_dyadicCyclic_one {θ : ℤ} (hθ : Odd θ) :
    (dyadicCyclic 1 θ).IsAnisotropic := by
  rw [isAnisotropic_def]
  intro (x : ZMod (2 ^ 1)) hx
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
  · rfl
  · exact False.elim <| dyadicCyclic_one_quadratic_add_self_ne_zero hθ (by rw [hx, add_zero])

/-- For any odd prime `p` and `θ` coprime to `p`, `q_θ^{(p)}(p)` is anisotropic. -/
theorem isAnisotropic_oddCyclic_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) : (oddCyclic p hp θ).IsAnisotropic := by
  rw [isAnisotropic_def]
  intro (x : ZMod p) hx
  rw [oddCyclic_quadratic, ZMod.toRatAddCircle_eq_zero] at hx
  have hθ0 : (θ : ZMod p) ≠ 0 := ((ZMod.isUnit_intCast_iff_isCoprime θ p).mpr hθ).ne_zero
  have h2 : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' hp.add_one.two_dvd,
      Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero hθ0 (right_ne_zero_of_mul_eq_one h2)))

/-- For `k ≥ 1`, Nikulin's dyadic hyperbolic plane `u^{(2)}(2^k)` is not anisotropic. -/
theorem not_isAnisotropic_dyadicU (k : ℕ) [NeZero k] : ¬ (dyadicU k).IsAnisotropic := by
  intro haniso
  have hq : (dyadicU k).quadratic ((1 : ZMod (2 ^ k)), (0 : ZMod (2 ^ k))) = 0 := by
    rw [dyadicU_quadratic, mul_zero, map_zero]
  have h1 : (1 : ZMod (2 ^ k)) = 0 := congrArg Prod.fst (haniso _ hq)
  have : Fact (1 < 2 ^ k) := ⟨Nat.one_lt_pow (NeZero.ne k) one_lt_two⟩
  exact one_ne_zero h1

/-- Positive `[Nontrivial]` witness for `IsAnisotropic`: `dyadicCyclic 1 1` on `ℤ/2ℤ`. -/
theorem nontrivial_and_isAnisotropic_dyadicCyclic_one :
    Nontrivial (dyadicCyclic 1 1) ∧
      (dyadicCyclic 1 1).IsNondegenerate ∧
      (dyadicCyclic 1 1).IsAnisotropic := by
  have hne : ((0 : ZMod (2 ^ 1)) ≠ (1 : ZMod (2 ^ 1))) := by decide
  exact ⟨⟨⟨(0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1)), hne⟩⟩,
    (isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one,
    isAnisotropic_dyadicCyclic_one odd_one⟩

/-- Negative `[Nontrivial]` witness for `IsAnisotropic`: `dyadicU 1` on `(ℤ/2ℤ)²`. -/
theorem nontrivial_and_not_isAnisotropic_dyadicU_one :
    Nontrivial (dyadicU 1) ∧
      (dyadicU 1).IsNondegenerate ∧
      ¬ (dyadicU 1).IsAnisotropic := by
  have hne : (((0, 0) : ZMod (2 ^ 1) × ZMod (2 ^ 1)) ≠ (1, 0)) := by decide
  exact ⟨⟨⟨((0, 0) : ZMod (2 ^ 1) × ZMod (2 ^ 1)), (1, 0), hne⟩⟩,
    isNondegenerate_dyadicU 1, not_isAnisotropic_dyadicU 1⟩

end Anisotropic

/-! ## Canonical trivial module and small-universe transport -/

section ZeroAndSmallModel

/-- The canonical trivial finite quadratic module `0` in universe `0`, supported on `PUnit`. -/
@[expose] def zero : FiniteQuadraticModule.{0} :=
  ofQuadraticMap (0 : QuadraticMap ℤ PUnit (AddCircle (1 : ℚ)))

/-- Explicit `ofQuadraticMap` formula for `zero`. -/
theorem zero_def : zero = ofQuadraticMap (0 : QuadraticMap ℤ PUnit (AddCircle (1 : ℚ))) := rfl

/-- The canonical trivial finite quadratic module `zero` is a subsingleton. -/
instance instSubsingletonZero : Subsingleton zero := inferInstanceAs (Subsingleton PUnit)

/-- The canonical trivial finite quadratic module `zero` has cardinality `1`. -/
theorem natCard_zero : Nat.card zero = 1 := Nat.card_of_subsingleton (0 : zero)

private theorem isNondegenerate_of_subsingleton (A : FiniteQuadraticModule.{u}) [Subsingleton A] :
    A.IsNondegenerate :=
  A.toFiniteBilinearModule.isNondegenerate_iff_injective.mpr
    (Function.injective_of_subsingleton _)

/-- The canonical trivial finite quadratic module `zero` is nondegenerate. -/
@[simp] theorem isNondegenerate_zero : zero.IsNondegenerate := isNondegenerate_of_subsingleton zero

/-- The canonical trivial finite quadratic module `zero` is metabolic. -/
@[simp high] theorem isMetabolic_zero : zero.IsMetabolic := isMetabolic_of_subsingleton zero

/-- The canonical trivial finite quadratic module `zero` is anisotropic. -/
@[simp] theorem isAnisotropic_zero : zero.IsAnisotropic := isAnisotropic_of_subsingleton zero

/-- The canonical trivial finite quadratic module `zero` has Gauss sign `0`. -/
theorem gaussSign_zero : zero.gaussSign = 0 := gaussSign_eq_zero_of_subsingleton zero

/-- Left-unit projection isometry `(B ⊥ A) ≅ A` for subsingleton `B`. -/
@[expose] def prodSubsingletonLeftIsometry (B : FiniteQuadraticModule.{v})
    (A : FiniteQuadraticModule.{u}) [Subsingleton B] : Isometry (B.prod A) A :=
  let : Unique B := uniqueOfSubsingleton 0
  QuadraticMap.IsometryEquiv.uniqueProd B.quadratic A.quadratic

/-- Evaluation of `prodSubsingletonLeftIsometry` projects onto the right component. -/
@[simp]
theorem prodSubsingletonLeftIsometry_apply (B : FiniteQuadraticModule.{v})
    (A : FiniteQuadraticModule.{u}) [Subsingleton B] (y : B) (x : A) :
    prodSubsingletonLeftIsometry B A (y, x) = x :=
  let : Unique B := uniqueOfSubsingleton 0
  QuadraticMap.IsometryEquiv.uniqueProd_apply B.quadratic A.quadratic (y, x)

/-- Right-unit projection isometry `(A ⊥ B) ≅ A` for subsingleton `B`. -/
@[expose] def prodSubsingletonRightIsometry (A : FiniteQuadraticModule.{u})
    (B : FiniteQuadraticModule.{v}) [Subsingleton B] : Isometry (A.prod B) A :=
  (QuadraticMap.IsometryEquiv.prodComm A.quadratic B.quadratic).trans
    (prodSubsingletonLeftIsometry B A)

/-- Evaluation of `prodSubsingletonRightIsometry` projects onto the left component. -/
@[simp]
theorem prodSubsingletonRightIsometry_apply (A : FiniteQuadraticModule.{u})
    (B : FiniteQuadraticModule.{v}) [Subsingleton B] (x : A) (y : B) :
    prodSubsingletonRightIsometry A B (x, y) = x :=
  prodSubsingletonLeftIsometry_apply B A y x

/-- Canonical `Type 0` model of `A : FiniteQuadraticModule.{u}` via `Shrink.linearEquiv ℤ A`. -/
@[expose] noncomputable def smallModel (A : FiniteQuadraticModule.{u}) :
    FiniteQuadraticModule.{0} :=
  let : Finite (Shrink.{0} A) := Finite.of_equiv A (equivShrink.{0} A)
  ofQuadraticMap (A.quadratic.comp (Shrink.linearEquiv.{0} ℤ A).toLinearMap)

/-- Explicit `Shrink` definition of `smallModel`. -/
theorem smallModel_def (A : FiniteQuadraticModule.{u}) :
    A.smallModel =
      (let : Finite (Shrink.{0} A) := Finite.of_equiv A (equivShrink.{0} A)
      ofQuadraticMap (A.quadratic.comp (Shrink.linearEquiv.{0} ℤ A).toLinearMap)) := rfl

/-- Canonical quadratic isometry `A.smallModel ≅ A`. -/
@[expose] noncomputable def smallModelIsometry (A : FiniteQuadraticModule.{u}) :
    Isometry A.smallModel A where
  toLinearEquiv := Shrink.linearEquiv.{0} ℤ A
  map_app' _ := rfl

/-- Explicit underlying `ℤ`-linear equivalence of `smallModelIsometry`. -/
theorem smallModelIsometry_def (A : FiniteQuadraticModule.{u}) :
    (A.smallModelIsometry).toLinearEquiv = Shrink.linearEquiv.{0} ℤ A := rfl

/-- `A.smallModel` is nondegenerate if and only if `A` is nondegenerate. -/
@[simp] theorem isNondegenerate_smallModel_iff (A : FiniteQuadraticModule.{u}) :
    A.smallModel.IsNondegenerate ↔ A.IsNondegenerate := A.smallModelIsometry.isNondegenerate_iff

/-- `A.smallModel` is nondegenerate whenever `A` is nondegenerate. -/
theorem IsNondegenerate.smallModel {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    A.smallModel.IsNondegenerate := (isNondegenerate_smallModel_iff A).mpr hA

/-- `A.smallModel` is metabolic if and only if `A` is metabolic. -/
@[simp high] theorem isMetabolic_smallModel_iff (A : FiniteQuadraticModule.{u}) :
    A.smallModel.IsMetabolic ↔ A.IsMetabolic := A.smallModelIsometry.isMetabolic_iff

/-- `A.smallModel` is anisotropic if and only if `A` is anisotropic. -/
@[simp] theorem isAnisotropic_smallModel_iff (A : FiniteQuadraticModule.{u}) :
    A.smallModel.IsAnisotropic ↔ A.IsAnisotropic := A.smallModelIsometry.isAnisotropic_iff

/-- `A.smallModel` has the same cardinality as `A`. -/
@[simp] theorem natCard_smallModel (A : FiniteQuadraticModule.{u}) :
    Nat.card A.smallModel = Nat.card A := Nat.card_congr A.smallModelIsometry.toLinearEquiv.toEquiv

/-- `A.smallModel` has the same Gauss sum as `A`. -/
@[simp] theorem gaussSum_smallModel (A : FiniteQuadraticModule.{u}) :
    A.smallModel.gaussSum = A.gaussSum := A.smallModelIsometry.gaussSum_eq

/-- `A.smallModel` has the same modulo-`8` Gauss sign as `A`. -/
@[simp] theorem gaussSign_smallModel (A : FiniteQuadraticModule.{u}) :
    A.smallModel.gaussSign = A.gaussSign := A.smallModelIsometry.gaussSign_eq

end ZeroAndSmallModel

end TauCeti.FiniteQuadraticModule
