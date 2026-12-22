module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Coxeter.Parabolic.Product
public import TauCeti.GroupTheory.Perm.Coxeter
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.GroupTheory.Coxeter.Matrix
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# The Finite Type-$A$ / $\mathrm{GL}_n$ Iwahori–Hecke Algebra in the $t$-Convention

For a commutative ring `R`, a unit `t : Rˣ`, and `n : ℕ`, `HeckeAlgebra.FiniteGL R t n` is the
associative unital `R`-algebra on generators $T_0, \dots, T_{n-2}$ subject to the $t$-convention
quadratic relation $T_i^2 = (t - 1) T_i + t$, adjacent braid relations $T_i T_j T_i = T_j T_i T_j$
($|i - j| = 1$), and distant commutation $T_i T_j = T_j T_i$ ($|i - j| \ge 2$). This convention
needs no square root of $t$ and works directly over any commutative ring with a unit $t$ (such as
$\mathbb{Z}[t, t^{-1}]$).

## Main declarations

* `HeckeAlgebra.FiniteGL.Rel`, `HeckeAlgebra.FiniteGL`, `HeckeAlgebra.FiniteGL.mkAlgHom`,
  `HeckeAlgebra.FiniteGL.T`, `HeckeAlgebra.FiniteGL.lift`, `HeckeAlgebra.FiniteGL.hom_ext`,
  `HeckeAlgebra.FiniteGL.unitT`, `HeckeAlgebra.FiniteGL.t_smul_invT`: presentation, universal
  property, and unit generators satisfying $t T_i^{-1} = T_i + (1 - t)$.
* `HeckeAlgebra.FiniteGL.Tw`, `HeckeAlgebra.FiniteGL.unitTw`, `HeckeAlgebra.FiniteGL.invTwInv`,
  `HeckeAlgebra.FiniteGL.span_range_Tw`: Matsumoto elements $T_w$ and inverse-reversal elements
  $(T_{w^{-1}})^{-1}$ indexed by `Equiv.Perm (Fin n)`.
* `HeckeAlgebra.FiniteGL.regularRep`, `HeckeAlgebra.FiniteGL.basisTw`,
  `HeckeAlgebra.FiniteGL.finrank_eq_factorial`: regular representation, free `R`-basis, and rank.
* `HeckeAlgebra.FiniteGL.algEquivTypeAHeckeAlgebra`: isomorphism with `TauCeti.TypeAHeckeAlgebra`
  when `t = q ^ 2`.
* `HeckeAlgebra.FiniteGL.parabolic`, `HeckeAlgebra.FiniteGL.parabolicBasis`,
  `HeckeAlgebra.FiniteGL.parabolicCosetEquivRight`, `HeckeAlgebra.FiniteGL.parabolicCoord`,
  `HeckeAlgebra.FiniteGL.basisTw_repr_invTwInv_eq_zero_of_not_bruhatLE`,
  `HeckeAlgebra.FiniteGL.parabolicSymm`, `HeckeAlgebra.FiniteGL.oneZero`,
  `HeckeAlgebra.FiniteGL.poincarePoly`, `HeckeAlgebra.FiniteGL.poincarePolyUniv`,
  `HeckeAlgebra.FiniteGL.indexChar`: parabolic subalgebras, coset decomposition, Bruhat
  triangularity of $(T_{w^{-1}})^{-1}$, symmetrizers, Poincaré polynomials, and index character.

## References

* N. Iwahori, *On the structure of a Hecke ring of a Chevalley group over a finite field*,
  J. Fac. Sci. Univ. Tokyo Sect. I 10 (1964), 215–236.
* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Chapter 7.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori–Hecke Algebras*,
  OUP (2000), Chapter 4.
* Aritra Bhattacharya, *The monomial expansion formula for Hall-Littlewood $P$-polynomials*,
  arXiv:2407.14652 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace HeckeAlgebra

open CoxeterSystem TauCeti

/-! ### 1. Presentation, Universal Property, and Unit Generators -/

namespace FiniteGL
/-- The defining relations of `FiniteGL R t n` on `FreeAlgebra R (Fin (n - 1))`: quadratic
relation $T_i^2 = (t - 1) T_i + t$, adjacent braid relation, and distant commutation. -/
inductive Rel (R : Type*) [CommRing R] (t : Rˣ) (n : ℕ) :
    FreeAlgebra R (Fin (n - 1)) → FreeAlgebra R (Fin (n - 1)) → Prop
  | mul_self (i : Fin (n - 1)) :
      Rel R t n (FreeAlgebra.ι R i * FreeAlgebra.ι R i)
        (((t : R) - 1) • FreeAlgebra.ι R i + algebraMap R _ (t : R))
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      Rel R t n (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
        (FreeAlgebra.ι R j * FreeAlgebra.ι R i * FreeAlgebra.ι R j)
  | distant {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      Rel R t n (FreeAlgebra.ι R i * FreeAlgebra.ι R j)
        (FreeAlgebra.ι R j * FreeAlgebra.ι R i)
end FiniteGL

/-- The finite type-$A$ / $\mathrm{GL}_n$ Iwahori–Hecke algebra over a commutative ring `R` with
unit parameter `t : Rˣ` in the $t$-convention $T_i^2 = (t - 1) T_i + t$. -/
@[expose] def FiniteGL (R : Type*) [CommRing R] (t : Rˣ) (n : ℕ) : Type _ :=
  RingQuot (FiniteGL.Rel R t n)

namespace FiniteGL

section Instances
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
/-- Ring structure on `FiniteGL R t n`. -/
instance instRing : Ring (FiniteGL R t n) :=
  inferInstanceAs (Ring (RingQuot (Rel R t n)))
/-- Inhabited instance on `FiniteGL R t n`. -/
instance instInhabited : Inhabited (FiniteGL R t n) :=
  inferInstanceAs (Inhabited (RingQuot (Rel R t n)))
/-- Algebra structure on `FiniteGL R t n` over any commutative semiring `S` under `R`, registered
at priority `900` so typeclass search prefers `instAlgebra` when `S = R`. -/
instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (FiniteGL R t n) :=
  inferInstanceAs (Algebra S (RingQuot (Rel R t n)))
/-- Canonical `R`-algebra structure on `FiniteGL R t n`. -/
instance instAlgebra : Algebra R (FiniteGL R t n) := inferInstance
/-- Scalar tower compatibility for `FiniteGL R t n`. -/
instance instIsScalarTower {S T : Type*} [CommSemiring S] [CommSemiring T] [SMul S T]
    [Algebra S R] [Algebra T R] [IsScalarTower S T R] :
    IsScalarTower S T (FiniteGL R t n) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (Rel R t n)))
/-- Commuting scalar actions on `FiniteGL R t n`. -/
instance instSMulCommClass {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S R] [Algebra T R] :
    SMulCommClass S T (FiniteGL R t n) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (Rel R t n)))
end Instances

section Presentation
variable (R : Type*) [CommRing R] (t : Rˣ) (n : ℕ)
/-- Canonical quotient `R`-algebra map from `FreeAlgebra R (Fin (n - 1))` onto
`FiniteGL R t n`. -/
def mkAlgHom : FreeAlgebra R (Fin (n - 1)) →ₐ[R] FiniteGL R t n :=
  RingQuot.mkAlgHom R (Rel R t n)
variable {R n}
/-- Standard generator $T_i$ of `FiniteGL R t n` for `i : Fin (n - 1)`. -/
def T (i : Fin (n - 1)) : FiniteGL R t n := mkAlgHom R t n (FreeAlgebra.ι R i)
variable {t}
/-- The quotient map sends each free-algebra generator to `T t i`. -/
@[simp, grind =]
theorem mkAlgHom_ι (i : Fin (n - 1)) : mkAlgHom R t n (FreeAlgebra.ι R i) = T t i := (rfl)
/-- The canonical quotient map `mkAlgHom` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R t n) :=
  RingQuot.mkAlgHom_surjective R (Rel R t n)
/-- Elements related by `FiniteGL.Rel` have equal images under `mkAlgHom`. -/
theorem mkAlgHom_rel {x y : FreeAlgebra R (Fin (n - 1))} (h : Rel R t n x y) :
    mkAlgHom R t n x = mkAlgHom R t n y :=
  RingQuot.mkAlgHom_rel R h
/-- The $t$-convention quadratic relation $T_i^2 = (t - 1) T_i + t$. -/
@[simp, grind =]
theorem T_mul_self (i : Fin (n - 1)) :
    T t i * T t i = ((t : R) - 1) • T t i + algebraMap R (FiniteGL R t n) (t : R) := by
  simpa only [map_mul, map_add, map_smul, AlgHom.commutes, mkAlgHom_ι] using
    mkAlgHom_rel (Rel.mul_self (R := R) (t := t) i)
/-- The quadratic relation in factored form: $(T_i - t)(T_i + 1) = 0$. -/
theorem T_sub_algebraMap_mul_T_add_one_eq_zero (i : Fin (n - 1)) :
    (T t i - algebraMap R (FiniteGL R t n) (t : R)) * (T t i + 1) = 0 := by
  simp only [sub_mul, mul_add, mul_one, T_mul_self, Algebra.smul_def, map_sub, map_one, one_mul]
  abel
/-- Adjacent generators satisfy the braid relation $T_i T_j T_i = T_j T_i T_j$. -/
theorem T_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    T t i * T t j * T t i = T t j * T t i * T t j := by
  rcases h with h | h
  · simpa only [map_mul, mkAlgHom_ι] using mkAlgHom_rel (Rel.braid (R := R) (t := t) h)
  · simpa only [map_mul, mkAlgHom_ι] using (mkAlgHom_rel (Rel.braid (R := R) (t := t) h)).symm
/-- Distant generators commute: $T_i T_j = T_j T_i$ whenever $|i - j| \ge 2$. -/
theorem commute_T {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (T t i) (T t j) := by
  rw [commute_iff_eq]
  rcases h with h | h
  · simpa only [map_mul, mkAlgHom_ι] using mkAlgHom_rel (Rel.distant (R := R) (t := t) h)
  · simpa only [map_mul, mkAlgHom_ι] using (mkAlgHom_rel (Rel.distant (R := R) (t := t) h)).symm
/-- Universal property of `FiniteGL R t n`: a family in an `R`-algebra satisfying the
$t$-convention quadratic relation, adjacent braid relations, and distant commutation extends
uniquely to an `R`-algebra homomorphism out of `FiniteGL R t n`. -/
def lift {A : Type*} [Semiring A] [Algebra R A] (f : Fin (n - 1) → A)
    (hself : ∀ i, f i * f i = ((t : R) - 1) • f i + algebraMap R A (t : R))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → f i * f j * f i = f j * f i * f j)
    (hdist : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j → f i * f j = f j * f i) :
    FiniteGL R t n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (i | @⟨i, j, h⟩ | @⟨i, j, h⟩)
    · simpa only [map_mul, map_add, map_smul, AlgHom.commutes, FreeAlgebra.lift_ι_apply] using
        hself i
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hbraid h
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hdist h⟩
/-- The algebra map built by `FiniteGL.lift` evaluates to `f i` on `T t i`. -/
@[simp, grind =]
theorem lift_T {A : Type*} [Semiring A] [Algebra R A] (f : Fin (n - 1) → A)
    (hself) (hbraid) (hdist) (i : Fin (n - 1)) :
    lift (t := t) f hself hbraid hdist (T t i) = f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
/-- Two `R`-algebra maps out of `FiniteGL R t n` agreeing on all generators `T t i` are equal. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {F G : FiniteGL R t n →ₐ[R] A}
    (h : ∀ i, F (T t i) = G (T t i)) : F = G :=
  RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext (funext h)
/-- The generators `T t i` generate `FiniteGL R t n` as an `R`-algebra. -/
theorem adjoin_range_T : Algebra.adjoin R (Set.range (T (R := R) (n := n) t)) = ⊤ := by
  have hrange : Set.range (T (R := R) (n := n) t) =
      mkAlgHom R t n '' Set.range (FreeAlgebra.ι R (X := Fin (n - 1))) := by
    simp only [← Set.range_comp, Function.comp_def, mkAlgHom_ι]
  rw [hrange, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 mkAlgHom_surjective
variable (t) in
/-- The generator `T t i` bundled as a unit of `FiniteGL R t n`, with inverse
$T_i^{-1} = t^{-1} (T_i + 1 - t)$. -/
def unitT (i : Fin (n - 1)) : (FiniteGL R t n)ˣ where
  val := T t i
  inv := (↑t⁻¹ : R) • (T t i + algebraMap R (FiniteGL R t n) (1 - (t : R)))
  val_inv := by
    rw [mul_smul_comm, mul_add, T_mul_self, ← Algebra.commutes, ← Algebra.smul_def,
      add_right_comm, ← add_smul, sub_add_sub_cancel', sub_self, zero_smul, zero_add,
      Algebra.smul_def, ← map_mul, Units.inv_mul, map_one]
  inv_val := by
    rw [smul_mul_assoc, add_mul, T_mul_self, ← Algebra.smul_def, add_right_comm, ← add_smul,
      sub_add_sub_cancel', sub_self, zero_smul, zero_add, Algebra.smul_def, ← map_mul,
      Units.inv_mul, map_one]
/-- The underlying element of `unitT t i` is `T t i`. -/
@[simp, grind =] theorem val_unitT (i : Fin (n - 1)) : (unitT t i : FiniteGL R t n) = T t i := by
  rfl
/-- The inverse of `unitT t i` is $t^{-1} (T_i + 1 - t)$. -/
@[simp, grind =]
theorem val_inv_unitT (i : Fin (n - 1)) :
    (↑(unitT t i)⁻¹ : FiniteGL R t n) =
      (↑t⁻¹ : R) • (T t i + algebraMap R (FiniteGL R t n) (1 - (t : R))) := by rfl
/-- Every generator `T t i` is a unit of `FiniteGL R t n`. -/
theorem isUnit_T (i : Fin (n - 1)) : IsUnit (T t i) := (unitT t i).isUnit
/-- Cleared-denominator inverse identity $t T_i^{-1} = T_i + (1 - t)$. -/
theorem t_smul_invT (i : Fin (n - 1)) :
    (t : R) • (↑(unitT t i)⁻¹ : FiniteGL R t n) =
      T t i + algebraMap R (FiniteGL R t n) (1 - (t : R)) := by
  rw [val_inv_unitT, smul_smul, Units.mul_inv, one_smul]
end Presentation

/-! ### 2. Matsumoto Elements `Tw`, Units `unitTw`, and Inverse-Reversal `invTwInv` -/

section Matsumoto
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
/-- The generators `T t i` satisfy all braid-word relations of the type-$A$ Coxeter matrix. -/
theorem prod_map_T_braidWord (i j : Fin (n - 1)) :
    ((braidWord (CoxeterMatrix.A (n - 1)) i j).map (T (R := R) t)).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) j i).map (T t)).prod := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [braidWord, coxeterMatrixA_eq_three hadj, braidWord, coxeterMatrixA_eq_three hadj.symm,
      prod_map_alternatingWord_three, prod_map_alternatingWord_three]
    exact T_braid hadj.symm
  · have hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [braidWord, coxeterMatrixA_eq_two hdist, braidWord, coxeterMatrixA_eq_two hdist.symm,
      prod_map_alternatingWord_two, prod_map_alternatingWord_two]
    exact (commute_T hdist).eq
variable (t) in
/-- The Matsumoto element $T_w \in \mathrm{FiniteGL}\,R\,t\,n$ attached to $w \in S_n$: the
product of the generators $T_i$ along any reduced expression of $w$ in `permCoxeterSystem n`. -/
noncomputable def Tw (w : Equiv.Perm (Fin n)) : FiniteGL R t n :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (T t) prod_map_T_braidWord).exists.choose w
/-- `Tw t` evaluates along any reduced word to the product of the corresponding generators. -/
theorem Tw_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    Tw t ((permCoxeterSystem n).wordProd ω) = (ω.map (T (R := R) t)).prod :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (T t)
    prod_map_T_braidWord).exists.choose_spec ω hω
/-- The Matsumoto element of the identity permutation is `1`. -/
@[simp, grind =]
theorem Tw_one : Tw (R := R) t (1 : Equiv.Perm (Fin n)) = 1 := by
  have hred : (permCoxeterSystem n).IsReduced [] := by
    rw [CoxeterSystem.IsReduced, wordProd_nil, length_one, List.length_nil]
  simpa only [wordProd_nil, List.map_nil, List.prod_nil] using
    Tw_wordProd (R := R) (t := t) (n := n) hred
/-- The Matsumoto element of a simple reflection is the corresponding generator `T t i`. -/
theorem Tw_simple (i : Fin (n - 1)) :
    Tw (R := R) t ((permCoxeterSystem n).simple i) = T t i := by
  have hred : (permCoxeterSystem n).IsReduced [i] := by
    rw [CoxeterSystem.IsReduced, wordProd_singleton, length_simple, List.length_singleton]
  simpa only [wordProd_singleton, List.map_singleton, List.prod_singleton] using
    Tw_wordProd (R := R) (t := t) (n := n) hred
/-- Length additivity: if $\ell(vw) = \ell(v) + \ell(w)$ then $T_v T_w = T_{vw}$. -/
theorem Tw_mul_Tw {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    Tw (R := R) t v * Tw t w = Tw t (v * w) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced v
  obtain ⟨ω', hω', rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  have hred : (permCoxeterSystem n).IsReduced (ω ++ ω') := by
    rw [CoxeterSystem.IsReduced, wordProd_append, h, hω.eq, hω'.eq, List.length_append]
  rw [← wordProd_append, Tw_wordProd hω, Tw_wordProd hω', Tw_wordProd hred,
    List.map_append, List.prod_append]
/-- Left multiplication by `T t i` in the ascent case: $T_i T_w = T_{s_i w}$. -/
theorem T_mul_Tw_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsLeftDescent w i) :
    T (R := R) t i * Tw t w = Tw t ((permCoxeterSystem n).simple i * w) := by
  rw [← Tw_simple, Tw_mul_Tw]
  rw [(permCoxeterSystem n).not_isLeftDescent_iff.mp h, length_simple, add_comm]
/-- Left multiplication by `T t i` in the descent case:
$T_i T_w = (t - 1) T_w + t T_{s_i w}$. -/
theorem T_mul_Tw_of_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent w i) :
    T (R := R) t i * Tw t w =
      ((t : R) - 1) • Tw t w + (t : R) • Tw t ((permCoxeterSystem n).simple i * w) := by
  have hw : Tw (R := R) t w = T t i * Tw t ((permCoxeterSystem n).simple i * w) := by
    rw [T_mul_Tw_of_not_isLeftDescent, simple_mul_simple_cancel_left]
    rwa [(permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul] at h
  conv_lhs => rw [hw]
  rw [← mul_assoc, T_mul_self, add_mul, smul_mul_assoc, ← hw, ← Algebra.smul_def]
/-- Right multiplication by `T t i` in the ascent case: $T_w T_i = T_{w s_i}$. -/
theorem Tw_mul_T_of_not_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsRightDescent w i) :
    Tw (R := R) t w * T t i = Tw t (w * (permCoxeterSystem n).simple i) := by
  rw [← Tw_simple, Tw_mul_Tw]
  rw [(permCoxeterSystem n).not_isRightDescent_iff.mp h, length_simple]
/-- Right multiplication by `T t i` in the descent case:
$T_w T_i = (t - 1) T_w + t T_{w s_i}$. -/
theorem Tw_mul_T_of_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent w i) :
    Tw (R := R) t w * T t i =
      ((t : R) - 1) • Tw t w + (t : R) • Tw t (w * (permCoxeterSystem n).simple i) := by
  have hw : Tw (R := R) t w = Tw t (w * (permCoxeterSystem n).simple i) * T t i := by
    rw [Tw_mul_T_of_not_isRightDescent, simple_mul_simple_cancel_right]
    rwa [(permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul] at h
  conv_lhs => rw [hw]
  rw [mul_assoc, T_mul_self, mul_add, mul_smul_comm, ← hw, ← Algebra.commutes,
    ← Algebra.smul_def]
/-- Every Matsumoto element `Tw t w` is a unit in `FiniteGL R t n`. -/
theorem isUnit_Tw (w : Equiv.Perm (Fin n)) : IsUnit (Tw (R := R) t w) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [Tw_wordProd hω]
  exact List.prod_isUnit fun _ hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact isUnit_T i
variable (t) in
/-- The Matsumoto element `Tw t w` bundled as a unit of `FiniteGL R t n`. -/
noncomputable def unitTw (w : Equiv.Perm (Fin n)) : (FiniteGL R t n)ˣ :=
  (isUnit_Tw (R := R) (t := t) w).unit
/-- The underlying element of `unitTw t w` is `Tw t w`. -/
@[simp, grind =] theorem coe_unitTw (w : Equiv.Perm (Fin n)) :
    (unitTw (R := R) t w : FiniteGL R t n) = Tw t w := (isUnit_Tw (R := R) (t := t) w).unit_spec
/-- The unit `unitTw t 1` is `1`. -/
@[simp, grind =] theorem unitTw_one : unitTw (R := R) t (1 : Equiv.Perm (Fin n)) = 1 :=
  Units.ext (by rw [coe_unitTw, Units.val_one, Tw_one])
/-- The unit `unitTw t (s i)` is `unitT t i`. -/
theorem unitTw_simple (i : Fin (n - 1)) :
    unitTw (R := R) t ((permCoxeterSystem n).simple i) = unitT t i :=
  Units.ext (by rw [coe_unitTw, val_unitT, Tw_simple])
/-- Length-additive multiplicativity for `unitTw`. -/
theorem unitTw_mul {v w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w) :
    unitTw (R := R) t (v * w) = unitTw t v * unitTw t w :=
  Units.ext (by rw [coe_unitTw, Units.val_mul, coe_unitTw, coe_unitTw, Tw_mul_Tw h])
variable (t) in
/-- The inverse-reversal basis element $(T_{w^{-1}})^{-1}$ of `FiniteGL R t n`. -/
noncomputable def invTwInv (w : Equiv.Perm (Fin n)) : FiniteGL R t n :=
  (↑(unitTw (R := R) t w⁻¹)⁻¹ : FiniteGL R t n)
/-- Definitional formula for `invTwInv`. -/
theorem invTwInv_def (w : Equiv.Perm (Fin n)) :
    invTwInv (R := R) t w = (↑(unitTw (R := R) t w⁻¹)⁻¹ : FiniteGL R t n) := by rfl
/-- At the identity permutation, `invTwInv t 1 = 1`. -/
@[simp, grind =]
theorem invTwInv_one : invTwInv (R := R) t (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [invTwInv, inv_one, unitTw_one, inv_one, Units.val_one]
/-- At a simple reflection, `invTwInv t (s i) = (unitT t i)⁻¹`. -/
theorem invTwInv_simple (i : Fin (n - 1)) :
    invTwInv (R := R) t ((permCoxeterSystem n).simple i) =
      (↑(unitT t i)⁻¹ : FiniteGL R t n) := by
  rw [invTwInv, inv_simple, unitTw_simple]
/-- Length-additive multiplicativity for `invTwInv`: if $\ell(uv) = \ell(u) + \ell(v)$, then
$(T_{(uv)^{-1}})^{-1} = (T_{u^{-1}})^{-1} (T_{v^{-1}})^{-1}$. -/
theorem invTwInv_mul {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    invTwInv (R := R) t (u * v) = invTwInv t u * invTwInv t v := by
  have hinv : (permCoxeterSystem n).length (v⁻¹ * u⁻¹) =
      (permCoxeterSystem n).length v⁻¹ + (permCoxeterSystem n).length u⁻¹ := by
    rw [← mul_inv_rev, length_inv, length_inv, length_inv, h, add_comm]
  rw [invTwInv, mul_inv_rev, unitTw_mul hinv, mul_inv_rev, Units.val_mul]; rfl
/-- Along a reduced word $\omega$, `invTwInv` is the product of the inverse generators along
$\omega$. -/
theorem invTwInv_wordProd {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    invTwInv (R := R) t ((permCoxeterSystem n).wordProd ω) =
      (ω.map fun i ↦ (↑(unitT t i)⁻¹ : FiniteGL R t n)).prod := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : (permCoxeterSystem n).IsReduced ω := by simpa using hω.drop 1
    have hlen : (permCoxeterSystem n).length
        ((permCoxeterSystem n).simple i * (permCoxeterSystem n).wordProd ω) =
        (permCoxeterSystem n).length ((permCoxeterSystem n).simple i) +
          (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd ω) := by
      rw [← wordProd_cons, hω.eq, length_simple, hω'.eq, List.length_cons, add_comm]
    rw [wordProd_cons, invTwInv_mul hlen, invTwInv_simple, ih hω', List.map_cons, List.prod_cons]
/-- Left multiplication of `invTwInv t w` by `T t i` in the descent case:
$T_i (T_{w^{-1}})^{-1} = (T_{(s_i w)^{-1}})^{-1}$. -/
theorem T_mul_invTwInv_of_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent w i) :
    T (R := R) t i * invTwInv t w = invTwInv t ((permCoxeterSystem n).simple i * w) := by
  have hlen : (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple i * ((permCoxeterSystem n).simple i * w)) =
      (permCoxeterSystem n).length ((permCoxeterSystem n).simple i) +
        (permCoxeterSystem n).length ((permCoxeterSystem n).simple i * w) := by
    rw [simple_mul_simple_cancel_left, length_simple,
      ← (permCoxeterSystem n).isLeftDescent_iff.mp h, add_comm]
  have hw := invTwInv_mul (R := R) (t := t) hlen
  rw [simple_mul_simple_cancel_left, invTwInv_simple] at hw
  rw [hw, ← mul_assoc, ← val_unitT, Units.mul_inv, one_mul]
/-- Left multiplication of `invTwInv t w` by `T t i` in the ascent case:
$T_i (T_{w^{-1}})^{-1} = t (T_{(s_i w)^{-1}})^{-1} + (t - 1) (T_{w^{-1}})^{-1}$. -/
theorem T_mul_invTwInv_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsLeftDescent w i) :
    T (R := R) t i * invTwInv t w =
      (t : R) • invTwInv t ((permCoxeterSystem n).simple i * w) +
        ((t : R) - 1) • invTwInv t w := by
  have hlen : (permCoxeterSystem n).length ((permCoxeterSystem n).simple i * w) =
      (permCoxeterSystem n).length ((permCoxeterSystem n).simple i) +
        (permCoxeterSystem n).length w := by
    rw [(permCoxeterSystem n).not_isLeftDescent_iff.mp h, length_simple, add_comm]
  have hT : T (R := R) t i =
      (t : R) • (↑(unitT t i)⁻¹ : FiniteGL R t n) + algebraMap R _ ((t : R) - 1) := by
    rw [t_smul_invT, add_assoc, ← map_add]
    have hsub : (1 - (t : R)) + ((t : R) - 1) = 0 := by ring
    rw [hsub, map_zero, add_zero]
  rw [hT, add_mul, smul_mul_assoc, ← Algebra.smul_def, ← invTwInv_simple (t := t) i,
    ← invTwInv_mul hlen]
private theorem T_mul_mem_span_image_Tw {S : Set (Equiv.Perm (Fin n))} {i : Fin (n - 1)}
    (hS : ∀ w ∈ S, (permCoxeterSystem n).simple i * w ∈ S) {x : FiniteGL R t n}
    (hx : x ∈ Submodule.span R (Tw (R := R) t '' S)) :
    T t i * x ∈ Submodule.span R (Tw (R := R) t '' S) := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    by_cases h : (permCoxeterSystem n).IsLeftDescent w i
    · rw [T_mul_Tw_of_isLeftDescent h]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hS w hw, rfl⟩))
    · rw [T_mul_Tw_of_not_isLeftDescent h]
      exact Submodule.subset_span ⟨_, hS w hw, rfl⟩
  | zero => simp
  | add _ _ _ _ hy hz => simpa only [mul_add] using add_mem hy hz
  | smul r _ _ hy => simpa only [mul_smul_comm] using Submodule.smul_mem _ r hy
/-- If $S \subseteq S_n$ is closed under left multiplication by $s_i$ for all $i \in J$, then the
subalgebra generated by $\{T_i : i \in J\}$ preserves the `R`-span of $\{T_w : w \in S\}$. -/
theorem mul_mem_span_image_Tw {J : Set (Fin (n - 1))} {S : Set (Equiv.Perm (Fin n))}
    (hS : ∀ i ∈ J, ∀ w ∈ S, (permCoxeterSystem n).simple i * w ∈ S) {x y : FiniteGL R t n}
    (hx : x ∈ Algebra.adjoin R (T t '' J)) (hy : y ∈ Submodule.span R (Tw (R := R) t '' S)) :
    x * y ∈ Submodule.span R (Tw (R := R) t '' S) := by
  induction hx using Algebra.adjoin_induction generalizing y with
  | mem _ hx => obtain ⟨i, hi, rfl⟩ := hx; exact T_mul_mem_span_image_Tw (hS i hi) hy
  | algebraMap r => simpa [Algebra.smul_def] using Submodule.smul_mem _ r hy
  | add _ _ _ _ hx hz => simpa only [add_mul] using add_mem (hx hy) (hz hy)
  | mul _ _ _ _ hx hz => simpa only [mul_assoc] using hx (hz hy)
/-- The Matsumoto elements `Tw t w` ($w \in S_n$) span `FiniteGL R t n` as an `R`-module. -/
theorem span_range_Tw : Submodule.span R (Set.range (Tw (R := R) (n := n) t)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx : x ∈ Algebra.adjoin R (T (R := R) (n := n) t '' Set.univ) := by
    rw [Set.image_univ, adjoin_range_T]; trivial
  simpa [Set.image_univ] using mul_mem_span_image_Tw (fun _ _ _ _ ↦ Set.mem_univ _) hx
    (Submodule.subset_span ⟨1, Set.mem_univ _, Tw_one⟩)
end Matsumoto

/-! ### 3. Regular Representation and Free `R`-Basis `basisTw` -/

section RegularRep
open Finsupp
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
private noncomputable def leftOp (t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    Module.End R (Equiv.Perm (Fin n) →₀ R) := by
  classical
  exact linearCombination R fun w ↦
    if (permCoxeterSystem n).IsLeftDescent w i then
      single w ((t : R) - 1) + single ((permCoxeterSystem n).simple i * w) (t : R)
    else single ((permCoxeterSystem n).simple i * w) 1
private noncomputable def rightOp (t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    Module.End R (Equiv.Perm (Fin n) →₀ R) := by
  classical
  exact linearCombination R fun w ↦
    if (permCoxeterSystem n).IsRightDescent w i then
      single w ((t : R) - 1) + single (w * (permCoxeterSystem n).simple i) (t : R)
    else single (w * (permCoxeterSystem n).simple i) 1
private theorem leftOp_single_of_not_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsLeftDescent w i) (r : R) :
    leftOp t n i (single w r) = single ((permCoxeterSystem n).simple i * w) r := by
  simp only [leftOp, linearCombination_single, h, ↓reduceIte, smul_single, smul_eq_mul, mul_one]
private theorem leftOp_single_of_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsLeftDescent w i) (r : R) :
    leftOp t n i (single w r) =
      ((t : R) - 1) • single w r + (t : R) • single ((permCoxeterSystem n).simple i * w) r := by
  simp only [leftOp, linearCombination_single, h, ↓reduceIte, smul_add, smul_single, smul_eq_mul,
    mul_comm]
private theorem rightOp_single_of_not_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsRightDescent w i) (r : R) :
    rightOp t n i (single w r) = single (w * (permCoxeterSystem n).simple i) r := by
  simp only [rightOp, linearCombination_single, h, ↓reduceIte, smul_single, smul_eq_mul, mul_one]
private theorem rightOp_single_of_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent w i) (r : R) :
    rightOp t n i (single w r) =
      ((t : R) - 1) • single w r + (t : R) • single (w * (permCoxeterSystem n).simple i) r := by
  simp only [rightOp, linearCombination_single, h, ↓reduceIte, smul_add, smul_single, smul_eq_mul,
    mul_comm]
private theorem leftOp_mul_self (t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    leftOp t n i * leftOp t n i =
      ((t : R) - 1) • leftOp t n i +
        algebraMap R (Module.End R (Equiv.Perm (Fin n) →₀ R)) (t : R) := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    Module.algebraMap_end_apply]
  by_cases h : (permCoxeterSystem n).IsLeftDescent w i
  · have h' : ¬(permCoxeterSystem n).IsLeftDescent ((permCoxeterSystem n).simple i * w) i :=
      (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp h
    simp only [leftOp_single_of_isLeftDescent h, leftOp_single_of_not_isLeftDescent h',
      map_add, map_smul, simple_mul_simple_cancel_left]
  · have h' : (permCoxeterSystem n).IsLeftDescent ((permCoxeterSystem n).simple i * w) i := by
      rwa [(permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul,
        simple_mul_simple_cancel_left]
    simp only [leftOp_single_of_not_isLeftDescent h, leftOp_single_of_isLeftDescent h',
      simple_mul_simple_cancel_left]
private theorem commute_leftOp_rightOp (t : Rˣ) (n : ℕ) (i j : Fin (n - 1)) :
    Commute (leftOp t n i) (rightOp t n j) := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  simp only [mul_apply_eq_comp]
  have hl := (permCoxeterSystem n).length_simple_mul w i
  have hr := (permCoxeterSystem n).length_mul_simple w j
  have hlr := (permCoxeterSystem n).length_simple_mul (w * (permCoxeterSystem n).simple j) i
  have hrl := (permCoxeterSystem n).length_mul_simple ((permCoxeterSystem n).simple i * w) j
  have hkey :=
    (permCoxeterSystem n).simple_mul_eq_mul_simple_of_length_eq (i := i) (j := j) (w := w)
  rw [mul_assoc] at hrl hkey
  by_cases h₁ : (permCoxeterSystem n).IsLeftDescent w i <;>
    by_cases h₂ : (permCoxeterSystem n).IsRightDescent w j <;>
    by_cases h₃ : (permCoxeterSystem n).IsLeftDescent (w * (permCoxeterSystem n).simple j) i <;>
    by_cases h₄ : (permCoxeterSystem n).IsRightDescent ((permCoxeterSystem n).simple i * w) j <;>
    simp only [leftOp_single_of_isLeftDescent, leftOp_single_of_not_isLeftDescent,
      rightOp_single_of_isRightDescent, rightOp_single_of_not_isRightDescent,
      h₁, h₂, h₃, h₄, not_false_eq_true, map_add, map_smul, smul_add, smul_smul,
      mul_comm (t : R) ((t : R) - 1), mul_assoc] <;>
    simp only [isLeftDescent_iff, isRightDescent_iff, mul_assoc] at h₁ h₂ h₃ h₄
  all_goals first | omega | abel1 | rw [hkey (by omega) (by omega)]
private theorem ext_of_commute_rightOp {f g : Module.End R (Equiv.Perm (Fin n) →₀ R)}
    (hf : ∀ j, Commute f (rightOp t n j)) (hg : ∀ j, Commute g (rightOp t n j))
    (h : f (single 1 1) = g (single 1 1)) : f = g := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  induction hk : (permCoxeterSystem n).length w using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hw : w = 1
    · rw [hw, h]
    obtain ⟨j, hj⟩ := (permCoxeterSystem n).exists_rightDescent_of_ne_one hw
    have hj' : ¬(permCoxeterSystem n).IsRightDescent (w * (permCoxeterSystem n).simple j) j :=
      (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp hj
    have hsingle : single w (1 : R) =
        rightOp t n j (single (w * (permCoxeterSystem n).simple j) 1) := by
      rw [rightOp_single_of_not_isRightDescent hj', simple_mul_simple_cancel_right]
    have hlt : (permCoxeterSystem n).length (w * (permCoxeterSystem n).simple j) < k := hk ▸ hj
    rw [hsingle, ← mul_apply_eq_comp, (hf j).eq, mul_apply_eq_comp, ih _ hlt _ rfl,
      ← mul_apply_eq_comp, ← (hg j).eq, mul_apply_eq_comp]
private theorem prod_map_leftOp_apply_single_one {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) :
    (ω.map (leftOp t n)).prod (single 1 1) =
      single ((permCoxeterSystem n).wordProd ω) (1 : R) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : (permCoxeterSystem n).IsReduced ω := by simpa using hω.drop 1
    have hi : ¬(permCoxeterSystem n).IsLeftDescent ((permCoxeterSystem n).wordProd ω) i := by
      rw [(permCoxeterSystem n).not_isLeftDescent_iff, ← wordProd_cons, hω.eq, hω'.eq,
        List.length_cons]
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hω',
      leftOp_single_of_not_isLeftDescent hi, wordProd_cons]
private theorem prod_map_leftOp_braidWord (t : Rˣ) (n : ℕ) (i j : Fin (n - 1)) :
    ((braidWord (CoxeterMatrix.A (n - 1)) i j).map (leftOp t n)).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) j i).map (leftOp t n)).prod := by
  have hcomm (ω : List (Fin (n - 1))) (k : Fin (n - 1)) :
      Commute (ω.map (leftOp t n)).prod (rightOp t n k) :=
    Commute.list_prod_left _ _ fun f hf ↦ by
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hf; exact commute_leftOp_rightOp t n m k
  refine ext_of_commute_rightOp (hcomm _) (hcomm _) ?_
  rw [prod_map_leftOp_apply_single_one ((permCoxeterSystem n).isReduced_braidWord i j),
    prod_map_leftOp_apply_single_one ((permCoxeterSystem n).isReduced_braidWord j i),
    wordProd_braidWord_eq]
private theorem leftOp_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    leftOp t n i * leftOp t n j * leftOp t n i = leftOp t n j * leftOp t n i * leftOp t n j := by
  have hb := prod_map_leftOp_braidWord t n i j
  rw [braidWord, coxeterMatrixA_eq_three (.inl h), braidWord, coxeterMatrixA_eq_three (.inr h),
    prod_map_alternatingWord_three, prod_map_alternatingWord_three] at hb
  exact hb.symm
private theorem leftOp_distant {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    leftOp t n i * leftOp t n j = leftOp t n j * leftOp t n i := by
  have hb := prod_map_leftOp_braidWord t n i j
  rw [braidWord, coxeterMatrixA_eq_two (.inl h), braidWord, coxeterMatrixA_eq_two (.inr h),
    prod_map_alternatingWord_two, prod_map_alternatingWord_two] at hb
  exact hb
variable (t n) in
/-- The **regular representation** of `FiniteGL R t n` on `Equiv.Perm (Fin n) →₀ R`. -/
noncomputable def regularRep :
    FiniteGL R t n →ₐ[R] Module.End R (Equiv.Perm (Fin n) →₀ R) :=
  lift (leftOp t n) (leftOp_mul_self t n) (fun h ↦ leftOp_braid h) (fun h ↦ leftOp_distant h)
/-- In the regular representation, `Tw t w` maps `single 1 1` to `single w 1`. -/
@[simp]
theorem regularRep_Tw_apply_single_one (w : Equiv.Perm (Fin n)) :
    regularRep (R := R) t n (Tw t w) (single 1 1) = single w (1 : R) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  have hT : ⇑(regularRep (R := R) t n) ∘ T t = leftOp t n := funext fun i ↦ lift_T _ _ _ _ i
  rw [Tw_wordProd hω, map_list_prod, List.map_map, hT, prod_map_leftOp_apply_single_one hω]
private noncomputable def evalOne : FiniteGL R t n →ₗ[R] (Equiv.Perm (Fin n) →₀ R) :=
  LinearMap.applyₗ (single 1 1) ∘ₗ (regularRep (R := R) t n).toLinearMap
/-- The Matsumoto elements `Tw t w` ($w \in S_n$) are `R`-linearly independent over every
commutative ring `R` and every unit `t : Rˣ`. -/
theorem linearIndependent_Tw : LinearIndependent R (Tw (R := R) (n := n) t) := by
  refine LinearIndependent.of_comp (evalOne (R := R) (t := t) (n := n)) ?_
  have h : ⇑(evalOne (R := R) (t := t) (n := n)) ∘ Tw t =
      ⇑(Finsupp.basisSingleOne :
        Module.Basis (Equiv.Perm (Fin n)) R (Equiv.Perm (Fin n) →₀ R)) := by
    funext w
    change regularRep (R := R) t n (Tw t w) (single 1 1) = single w 1
    exact regularRep_Tw_apply_single_one w
  rw [h]; exact Finsupp.basisSingleOne.linearIndependent
variable (t) in
/-- **Iwahori's basis theorem** for `FiniteGL R t n`: the elements `Tw t w` ($w \in S_n$) form a
free `R`-basis of `FiniteGL R t n`. -/
noncomputable def basisTw : Module.Basis (Equiv.Perm (Fin n)) R (FiniteGL R t n) :=
  .mk linearIndependent_Tw span_range_Tw.ge
/-- The basis vectors of `basisTw t` are the Matsumoto elements `Tw t w`. -/
@[simp, grind =] theorem coe_basisTw : ⇑(basisTw (R := R) (n := n) t) = Tw t :=
  Module.Basis.coe_mk _ _
/-- The coordinates of `x` in `basisTw t` are given by `regularRep t n x (single 1 1)`. -/
theorem basisTw_repr_apply (x : FiniteGL R t n) :
    (basisTw t).repr x = regularRep t n x (single 1 1) := by
  have h : ((basisTw (R := R) (n := n) t).repr : FiniteGL R t n →ₗ[R] Equiv.Perm (Fin n) →₀ R) =
      evalOne :=
    (basisTw t).ext fun w ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.repr_self]
      change single w 1 = regularRep t n (basisTw t w) (single 1 1)
      rw [coe_basisTw, regularRep_Tw_apply_single_one]
  exact LinearMap.congr_fun h x
/-- The regular representation `regularRep t n` is faithful. -/
theorem regularRep_injective : Function.Injective (regularRep (R := R) t n) :=
  fun x y h ↦ (basisTw t).repr.injective <| by rw [basisTw_repr_apply, basisTw_repr_apply, h]
/-- `FiniteGL R t n` is a free `R`-module. -/
instance instModuleFree : Module.Free R (FiniteGL R t n) :=
  .of_basis (basisTw (R := R) (n := n) t)
/-- The scalar map `R → FiniteGL R t n` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (FiniteGL R t n)) := by
  intro r s h
  have hr : algebraMap R (FiniteGL R t n) r = r • basisTw t 1 := by
    rw [coe_basisTw, Tw_one, Algebra.algebraMap_eq_smul_one]
  have hs : algebraMap R (FiniteGL R t n) s = s • basisTw t 1 := by
    rw [coe_basisTw, Tw_one, Algebra.algebraMap_eq_smul_one]
  have hc := congrArg (fun x ↦ (basisTw (R := R) (n := n) t).repr x 1) h
  rw [hr, hs, map_smul, map_smul, Module.Basis.repr_self] at hc
  simpa using hc
/-- Over a nontrivial commutative ring, `FiniteGL R t n` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (FiniteGL R t n) :=
  algebraMap_injective.nontrivial
/-- Over a nontrivial commutative ring, the rank of `FiniteGL R t n` is $n!$. -/
theorem finrank_eq_factorial [Nontrivial R] :
    Module.finrank R (FiniteGL R t n) = n.factorial := by
  rw [Module.finrank_eq_card_basis (basisTw (R := R) (n := n) t), Fintype.card_perm,
    Fintype.card_fin]
private theorem basisTw_repr_T_mul_aux (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (x : FiniteGL R t n) :
    (basisTw t).repr (T t i * x) w =
      let _ := Classical.propDecidable
      if (permCoxeterSystem n).IsLeftDescent w i then
        ((t : R) - 1) * (basisTw t).repr x w +
          (basisTw t).repr x ((permCoxeterSystem n).simple i * w)
      else (t : R) * (basisTw t).repr x ((permCoxeterSystem n).simple i * w) := by
  classical
  let b := basisTw (R := R) (n := n) t
  have h : (b.coord w).comp (LinearMap.mulLeft R (T t i)) =
      if (permCoxeterSystem n).IsLeftDescent w i then
        ((t : R) - 1) • b.coord w + b.coord ((permCoxeterSystem n).simple i * w)
      else (t : R) • b.coord ((permCoxeterSystem n).simple i * w) := by
    refine b.ext fun v ↦ ?_
    have heq : (permCoxeterSystem n).simple i * v = w ↔
        v = (permCoxeterSystem n).simple i * w :=
      ⟨fun hv ↦ by rw [← hv, simple_mul_simple_cancel_left],
       fun hv ↦ by rw [hv, simple_mul_simple_cancel_left]⟩
    have hflip := (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul (w := v) (i := i)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, b, coe_basisTw]
    by_cases hv : (permCoxeterSystem n).IsLeftDescent v i
    · rw [T_mul_Tw_of_isLeftDescent hv]
      by_cases hw : (permCoxeterSystem n).IsLeftDescent w i <;>
        simp only [hw, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
          Module.Basis.coord_apply, map_add, map_smul, ← coe_basisTw,
          Module.Basis.repr_self_apply, smul_eq_mul] <;> grind
    · rw [T_mul_Tw_of_not_isLeftDescent hv]
      by_cases hw : (permCoxeterSystem n).IsLeftDescent w i <;>
        simp only [hw, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
          Module.Basis.coord_apply, ← coe_basisTw, Module.Basis.repr_self_apply, smul_eq_mul] <;>
        grind
  by_cases hw : (permCoxeterSystem n).IsLeftDescent w i <;>
    simpa [b, hw] using LinearMap.congr_fun h x
/-- Basis coordinate of `T t i * x` when `i` is a left descent of `w`. -/
theorem basisTw_repr_T_mul_of_isLeftDescent {i : Fin (n - 1)} {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsLeftDescent w i) (x : FiniteGL R t n) :
    (basisTw t).repr (T t i * x) w =
      ((t : R) - 1) * (basisTw t).repr x w +
        (basisTw t).repr x ((permCoxeterSystem n).simple i * w) := by
  simpa [hw] using basisTw_repr_T_mul_aux i w x
/-- Basis coordinate of `T t i * x` when `i` is not a left descent of `w`. -/
theorem basisTw_repr_T_mul_of_not_isLeftDescent {i : Fin (n - 1)} {w : Equiv.Perm (Fin n)}
    (hw : ¬(permCoxeterSystem n).IsLeftDescent w i) (x : FiniteGL R t n) :
    (basisTw t).repr (T t i * x) w =
      (t : R) * (basisTw t).repr x ((permCoxeterSystem n).simple i * w) := by
  simpa [hw] using basisTw_repr_T_mul_aux i w x
private theorem basisTw_repr_mul_T_aux (i : Fin (n - 1)) (w : Equiv.Perm (Fin n))
    (x : FiniteGL R t n) :
    (basisTw t).repr (x * T t i) w =
      let _ := Classical.propDecidable
      if (permCoxeterSystem n).IsRightDescent w i then
        ((t : R) - 1) * (basisTw t).repr x w +
          (basisTw t).repr x (w * (permCoxeterSystem n).simple i)
      else (t : R) * (basisTw t).repr x (w * (permCoxeterSystem n).simple i) := by
  classical
  let b := basisTw (R := R) (n := n) t
  have h : (b.coord w).comp (LinearMap.mulRight R (T t i)) =
      if (permCoxeterSystem n).IsRightDescent w i then
        ((t : R) - 1) • b.coord w + b.coord (w * (permCoxeterSystem n).simple i)
      else (t : R) • b.coord (w * (permCoxeterSystem n).simple i) := by
    refine b.ext fun v ↦ ?_
    have heq : v * (permCoxeterSystem n).simple i = w ↔
        v = w * (permCoxeterSystem n).simple i :=
      ⟨fun hv ↦ by rw [← hv, simple_mul_simple_cancel_right],
       fun hv ↦ by rw [hv, simple_mul_simple_cancel_right]⟩
    have hflip := (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul (w := v) (i := i)
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, b, coe_basisTw]
    by_cases hv : (permCoxeterSystem n).IsRightDescent v i
    · rw [Tw_mul_T_of_isRightDescent hv]
      by_cases hw : (permCoxeterSystem n).IsRightDescent w i <;>
        simp only [hw, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
          Module.Basis.coord_apply, map_add, map_smul, ← coe_basisTw,
          Module.Basis.repr_self_apply, smul_eq_mul] <;> grind
    · rw [Tw_mul_T_of_not_isRightDescent hv]
      by_cases hw : (permCoxeterSystem n).IsRightDescent w i <;>
        simp only [hw, ↓reduceIte, LinearMap.add_apply, LinearMap.smul_apply,
          Module.Basis.coord_apply, ← coe_basisTw, Module.Basis.repr_self_apply, smul_eq_mul] <;>
        grind
  by_cases hw : (permCoxeterSystem n).IsRightDescent w i <;>
    simpa [b, hw] using LinearMap.congr_fun h x
/-- Basis coordinate of `x * T t i` when `i` is a right descent of `w`. -/
theorem basisTw_repr_mul_T_of_isRightDescent {i : Fin (n - 1)} {w : Equiv.Perm (Fin n)}
    (hw : (permCoxeterSystem n).IsRightDescent w i) (x : FiniteGL R t n) :
    (basisTw t).repr (x * T t i) w =
      ((t : R) - 1) * (basisTw t).repr x w +
        (basisTw t).repr x (w * (permCoxeterSystem n).simple i) := by
  simpa [hw] using basisTw_repr_mul_T_aux i w x
/-- Basis coordinate of `x * T t i` when `i` is not a right descent of `w`. -/
theorem basisTw_repr_mul_T_of_not_isRightDescent {i : Fin (n - 1)} {w : Equiv.Perm (Fin n)}
    (hw : ¬(permCoxeterSystem n).IsRightDescent w i) (x : FiniteGL R t n) :
    (basisTw t).repr (x * T t i) w =
      (t : R) * (basisTw t).repr x (w * (permCoxeterSystem n).simple i) := by
  simpa [hw] using basisTw_repr_mul_T_aux i w x
end RegularRep

/-! ### 4. Bridge to `TauCeti.TypeAHeckeAlgebra` when `t = q ^ 2` -/

section Bridge
variable {R : Type*} [CommRing R]
/-- When $t = q^2$ for a unit $q \in R^\times$, `FiniteGL R (q ^ 2) n` is `R`-algebra isomorphic
to `TauCeti.TypeAHeckeAlgebra R q n` via $T_i \mapsto q \widetilde{T}_i$ and
$\widetilde{T}_i \mapsto q^{-1} T_i$. -/
def algEquivTypeAHeckeAlgebra (q : Rˣ) (n : ℕ) :
    FiniteGL R (q ^ 2) n ≃ₐ[R] TauCeti.TypeAHeckeAlgebra R q n :=
  AlgEquiv.ofAlgHom
    (lift (fun i ↦ (q : R) • TauCeti.TypeAHeckeAlgebra.T q i)
      (fun i ↦ by
        rw [smul_mul_smul_comm, TauCeti.TypeAHeckeAlgebra.T_mul_self, smul_add, smul_smul,
          Algebra.algebraMap_eq_smul_one]
        simp only [pow_two, Units.val_mul]
        congr 1; rw [smul_smul]; congr 1
        have hq : (q : R) * (↑q⁻¹ : R) = 1 := q.mul_inv
        linear_combination -(q : R) * hq)
      (fun h ↦ by
        simp only [smul_mul_assoc, mul_smul_comm, TauCeti.TypeAHeckeAlgebra.T_braid (.inl h)])
      (fun h ↦ by
        simp only [smul_mul_assoc, mul_smul_comm,
          (TauCeti.TypeAHeckeAlgebra.commute_T (.inl h)).eq]))
    (TauCeti.TypeAHeckeAlgebra.lift (fun i ↦ (↑q⁻¹ : R) • T (q ^ 2) i)
      (fun i ↦ by
        rw [smul_mul_smul_comm, T_mul_self, smul_add, smul_smul,
          Algebra.algebraMap_eq_smul_one, smul_smul]
        simp only [pow_two, Units.val_mul]
        have hq : (↑q⁻¹ : R) * (q : R) = 1 := q.inv_mul
        congr 1
        · rw [smul_smul]; congr 1
          have hq' : (q : R) * (↑q⁻¹ : R) = 1 := q.mul_inv
          linear_combination (↑q⁻¹ * (q : R) + 1) * hq - hq'
        · have h1 : (↑q⁻¹ : R) * ↑q⁻¹ * ((q : R) * (q : R)) = 1 := by
            linear_combination (↑q⁻¹ * (q : R) + 1) * hq
          rw [h1, one_smul])
      (fun h ↦ by simp only [smul_mul_assoc, mul_smul_comm, T_braid (.inl h)])
      (fun h ↦ by simp only [smul_mul_assoc, mul_smul_comm, (commute_T (.inl h)).eq]))
    (TauCeti.TypeAHeckeAlgebra.hom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, TauCeti.TypeAHeckeAlgebra.lift_T, map_smul,
        lift_T, smul_smul, Units.inv_mul, one_smul])
    (hom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_T, map_smul,
        TauCeti.TypeAHeckeAlgebra.lift_T, smul_smul, Units.mul_inv, one_smul])
/-- The comparison equivalence sends `T (q ^ 2) i` to `q • TypeAHeckeAlgebra.T q i`. -/
@[simp, grind =]
theorem algEquivTypeAHeckeAlgebra_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    algEquivTypeAHeckeAlgebra q n (T (q ^ 2) i) =
      (q : R) • TauCeti.TypeAHeckeAlgebra.T q i :=
  lift_T _ _ _ _ i
/-- The inverse comparison equivalence sends `TypeAHeckeAlgebra.T q i` to
`q⁻¹ • T (q ^ 2) i`. -/
@[simp, grind =]
theorem algEquivTypeAHeckeAlgebra_symm_T (q : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (algEquivTypeAHeckeAlgebra q n).symm (TauCeti.TypeAHeckeAlgebra.T q i) =
      (↑q⁻¹ : R) • T (q ^ 2) i :=
  TauCeti.TypeAHeckeAlgebra.lift_T _ _ _ _ i
/-- On Matsumoto elements, `algEquivTypeAHeckeAlgebra` scales by $q^{\ell(w)}$. -/
theorem algEquivTypeAHeckeAlgebra_Tw (q : Rˣ) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    algEquivTypeAHeckeAlgebra q n (Tw (q ^ 2) w) =
      (q : R) ^ (permCoxeterSystem n).length w •
        TauCeti.TypeAHeckeAlgebra.Tw q (permCoxeterSystem n) w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [Tw_wordProd hω, TauCeti.TypeAHeckeAlgebra.Tw_wordProd _ hω, hω.eq, map_list_prod,
    List.map_map]
  suffices ∀ l : List (Fin (n - 1)),
      (l.map (⇑(algEquivTypeAHeckeAlgebra q n) ∘ T (q ^ 2))).prod =
        (q : R) ^ l.length • (l.map (TauCeti.TypeAHeckeAlgebra.T q)).prod from this ω
  intro l; induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, Function.comp_apply, algEquivTypeAHeckeAlgebra_T, List.prod_cons,
      List.length_cons, pow_succ', smul_mul_assoc]
    rw [ih, mul_smul_comm, smul_smul]
end Bridge

/-! ### 5. Parabolic Subalgebras, Coset Decomposition, Bruhat Support, and Symmetrizers -/

section Parabolic
open MulOpposite
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
variable (t) in
/-- The **parabolic subalgebra** of `FiniteGL R t n` generated by $\{T_i : i \in J\}$. -/
def parabolic (J : Set (Fin (n - 1))) : Subalgebra R (FiniteGL R t n) :=
  Algebra.adjoin R (T t '' J)
/-- Definitional formula for `FiniteGL.parabolic`. -/
theorem parabolic_def (J : Set (Fin (n - 1))) :
    parabolic (R := R) t J = Algebra.adjoin R (T t '' J) := by rfl
/-- Each generator `T t i` with `i ∈ J` lies in `parabolic t J`. -/
theorem T_mem_parabolic {J : Set (Fin (n - 1))} {i : Fin (n - 1)} (hi : i ∈ J) :
    T (R := R) t i ∈ parabolic t J := Algebra.subset_adjoin ⟨i, hi, rfl⟩
/-- Parabolic subalgebras are monotone in the generator set `J`. -/
theorem parabolic_mono {J J' : Set (Fin (n - 1))} (h : J ⊆ J') :
    parabolic (R := R) t J ≤ parabolic t J' := Algebra.adjoin_mono (Set.image_mono h)
/-- The parabolic subalgebra of `Set.univ` is the entire algebra. -/
@[simp] theorem parabolic_univ : parabolic (R := R) (n := n) t Set.univ = ⊤ := by
  rw [parabolic_def, Set.image_univ, adjoin_range_T]
/-- Each Matsumoto element `Tw t w` with `w` in the standard parabolic subgroup lies in
`parabolic t J`. -/
theorem Tw_mem_parabolic {J : Set (Fin (n - 1))} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic J) : Tw (R := R) t w ∈ parabolic t J := by
  obtain ⟨ω, hred, hωJ, rfl⟩ :=
    (permCoxeterSystem n).exists_isReduced_wordProd_eq_of_mem_parabolic hw
  rw [Tw_wordProd hred]
  refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact T_mem_parabolic (hωJ i hi)
/-- The `R`-span of $\{T_w : w \in W_J\}$ equals `(parabolic t J).toSubmodule`. -/
theorem span_image_Tw_parabolic (J : Set (Fin (n - 1))) :
    Submodule.span R (Tw (R := R) t '' ((permCoxeterSystem n).parabolic J : Set _)) =
      (parabolic t J).toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩; exact Tw_mem_parabolic hw
  simpa using mul_mem_span_image_Tw
    (fun i hi _ hw ↦ mul_mem ((permCoxeterSystem n).simple_mem_parabolic hi) hw) hx
    (Submodule.subset_span ⟨1, one_mem _, Tw_one⟩)
/-- An element of `FiniteGL R t n` belongs to `parabolic t J` if and only if the support of its
coordinates in `basisTw t` is contained in the parabolic subgroup `W_J`. -/
theorem mem_parabolic_iff {J : Set (Fin (n - 1))} {x : FiniteGL R t n} :
    x ∈ parabolic t J ↔
      (((basisTw t).repr x).support : Set (Equiv.Perm (Fin n))) ⊆
        ((permCoxeterSystem n).parabolic J : Set (Equiv.Perm (Fin n))) := by
  rw [← Subalgebra.mem_toSubmodule, ← span_image_Tw_parabolic, ← coe_basisTw,
    Module.Basis.mem_span_image]
/-- Each inverse generator `(unitT t i)⁻¹` with `i ∈ J` lies in `parabolic t J`. -/
theorem invT_mem_parabolic {J : Set (Fin (n - 1))} {i : Fin (n - 1)} (hi : i ∈ J) :
    (↑(unitT t i)⁻¹ : FiniteGL R t n) ∈ parabolic t J := by
  rw [val_inv_unitT]
  exact Subalgebra.smul_mem _ (add_mem (T_mem_parabolic hi) (Subalgebra.algebraMap_mem _ _)) _
/-- Each element `invTwInv t w` with `w ∈ W_J` lies in `parabolic t J`. -/
theorem invTwInv_mem_parabolic {J : Set (Fin (n - 1))} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic J) : invTwInv (R := R) t w ∈ parabolic t J := by
  obtain ⟨ω, hred, hωJ, rfl⟩ :=
    (permCoxeterSystem n).exists_isReduced_wordProd_eq_of_mem_parabolic hw
  rw [invTwInv_wordProd hred]
  refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact invT_mem_parabolic (hωJ i hi)
private theorem T_mul_mem_span_image_invTwInv {S : Set (Equiv.Perm (Fin n))} {i : Fin (n - 1)}
    (hS : ∀ w ∈ S, (permCoxeterSystem n).simple i * w ∈ S) {x : FiniteGL R t n}
    (hx : x ∈ Submodule.span R (invTwInv (R := R) t '' S)) :
    T t i * x ∈ Submodule.span R (invTwInv (R := R) t '' S) := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    by_cases h : (permCoxeterSystem n).IsLeftDescent w i
    · rw [T_mul_invTwInv_of_isLeftDescent h]; exact Submodule.subset_span ⟨_, hS w hw, rfl⟩
    · rw [T_mul_invTwInv_of_not_isLeftDescent h]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hS w hw, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩))
  | zero => simp
  | add _ _ _ _ hy hz => simpa only [mul_add] using add_mem hy hz
  | smul r _ _ hy => simpa only [mul_smul_comm] using Submodule.smul_mem _ r hy
/-- The elements $(T_{w^{-1}})^{-1}$ for $w \in W_J$ span `parabolic t J` as an `R`-module. -/
theorem span_invTwInv_parabolic (J : Set (Fin (n - 1))) :
    Submodule.span R (invTwInv (R := R) t '' ((permCoxeterSystem n).parabolic J : Set _)) =
      (parabolic t J).toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩; exact invTwInv_mem_parabolic hw
  have hmul : ∀ y ∈ Submodule.span R (invTwInv (R := R) t ''
      ((permCoxeterSystem n).parabolic J : Set _)),
      x * y ∈ Submodule.span R (invTwInv (R := R) t ''
        ((permCoxeterSystem n).parabolic J : Set _)) := by
    induction hx using Algebra.adjoin_induction with
    | mem _ hmem =>
      obtain ⟨i, hi, rfl⟩ := hmem
      exact fun y hy ↦ T_mul_mem_span_image_invTwInv
        (fun w hw ↦ mul_mem ((permCoxeterSystem n).simple_mem_parabolic hi) hw) hy
    | algebraMap r => exact fun y hy ↦ by simpa [Algebra.smul_def] using Submodule.smul_mem _ r hy
    | add _ _ _ _ ha hb =>
      exact fun y hy ↦ by simpa only [add_mul] using add_mem (ha y hy) (hb y hy)
    | mul _ _ _ _ ha hb => exact fun y hy ↦ by simpa only [mul_assoc] using ha _ (hb y hy)
  simpa using hmul 1 (Submodule.subset_span ⟨1, one_mem _, invTwInv_one⟩)
variable (t) in
/-- The `R`-basis $\{T_w : w \in W_J\}$ of the parabolic subalgebra `parabolic t J`. -/
noncomputable def parabolicBasis (J : Set (Fin (n - 1))) :
    Module.Basis ((permCoxeterSystem n).parabolic J) R (parabolic (R := R) t J) :=
  .mk (v := fun w ↦ ⟨Tw t w.val, Tw_mem_parabolic w.property⟩)
    (LinearIndependent.of_comp (parabolic t J).val.toLinearMap
      (linearIndependent_Tw.comp _ Subtype.val_injective)) <| by
    refine (Submodule.map_injective_of_injective (f := (parabolic t J).val.toLinearMap)
      Subtype.val_injective ?_).ge
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top]
    convert span_image_Tw_parabolic (R := R) (t := t) (n := n) J using 2
    · rw [Set.image_eq_range]; rfl
    · ext x; simp
/-- The basis vectors of `parabolicBasis t J` coerce to `Tw t w.1`. -/
@[simp] theorem coe_parabolicBasis_apply (J : Set (Fin (n - 1)))
    (w : (permCoxeterSystem n).parabolic J) :
    (parabolicBasis (R := R) t J w : FiniteGL R t n) = Tw t w.val := by simp [parabolicBasis]
/-- Coordinates in `parabolicBasis t J` agree with coordinates in `basisTw t`. -/
@[simp] theorem parabolicBasis_repr_apply (J : Set (Fin (n - 1))) (x : parabolic (R := R) t J)
    (w : (permCoxeterSystem n).parabolic J) :
    (parabolicBasis t J).repr x w = (basisTw t).repr x w.val := by
  have key : FunLike.evalLinearMap R _ w ∘ₗ (parabolicBasis (R := R) t J).repr.toLinearMap =
      FunLike.evalLinearMap R _ w.val ∘ₗ (basisTw t).repr.toLinearMap ∘ₗ
        (parabolic (R := R) t J).val.toLinearMap :=
    (parabolicBasis t J).ext fun v ↦ by
      have h := (basisTw (R := R) (n := n) t).repr_self v.val
      rw [coe_basisTw] at h
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        Module.Basis.repr_self, FunLike.evalLinearMap_apply, AlgHom.toLinearMap_apply,
        Subalgebra.coe_val, coe_parabolicBasis_apply, h]
      exact (Finsupp.single_apply_left Subtype.val_injective _ _ _).symm
  exact LinearMap.congr_fun key x

/-! #### Parabolic coset decomposition -/

variable (t) in
/-- **Right parabolic coset isomorphism**: `FiniteGL R t n` is a free right module over
`parabolic t J` with basis $\{T_u : u \in W^J\}$ indexed by minimal left coset representatives. -/
noncomputable def parabolicCosetEquivRight (J : Set (Fin (n - 1))) :
    ({u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u} →₀
        parabolic (R := R) t J) ≃ₗ[R]
      FiniteGL R t n :=
  (Finsupp.basis fun _ ↦ parabolicBasis t J).equiv (basisTw t)
    ((Equiv.sigmaEquivProd _ _).trans ((permCoxeterSystem n).minimalCosetRepProdParabolicEquiv J))
/-- Evaluation of `parabolicCosetEquivRight` as the finite sum $\sum_u T_u h_u$. -/
theorem parabolicCosetEquivRight_apply (J : Set (Fin (n - 1)))
    (h : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u} →₀
      parabolic (R := R) t J) :
    parabolicCosetEquivRight t J h = h.sum fun u b ↦ Tw t u.val * (b : FiniteGL R t n) := by
  have key : (parabolicCosetEquivRight (R := R) t J).toLinearMap =
      Finsupp.lsum R fun u : {u : Equiv.Perm (Fin n) //
          (permCoxeterSystem n).IsMinimalCosetRep J u} ↦
        LinearMap.mulLeft R (Tw t u.val) ∘ₗ (parabolic (R := R) t J).val.toLinearMap := by
    refine (Finsupp.basis fun _ ↦ parabolicBasis t J).ext fun ⟨u, v⟩ ↦ ?_
    rw [parabolicCosetEquivRight, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
    simp [Tw_mul_Tw ((permCoxeterSystem n).length_mul_of_isMinimalCosetRep u.property v.property)]
  exact LinearMap.congr_fun key h
/-- On a single minimal coset representative `u`, `parabolicCosetEquivRight` yields
`Tw t u * b`. -/
@[simp] theorem parabolicCosetEquivRight_single (J : Set (Fin (n - 1)))
    (u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u})
    (b : parabolic (R := R) t J) :
    parabolicCosetEquivRight t J (Finsupp.single u b) = Tw t u.val * (b : FiniteGL R t n) := by
  simp [parabolicCosetEquivRight_apply]
/-- Inverse of `parabolicCosetEquivRight` on `Tw t u * b`. -/
@[simp] theorem parabolicCosetEquivRight_symm_Tw_mul (J : Set (Fin (n - 1)))
    (u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u})
    (b : parabolic (R := R) t J) :
    (parabolicCosetEquivRight t J).symm (Tw t u.val * (b : FiniteGL R t n)) =
      Finsupp.single u b := by
  rw [LinearEquiv.symm_apply_eq, parabolicCosetEquivRight_single]
/-- `parabolicCosetEquivRight` is right-linear over `parabolic t J`. -/
theorem parabolicCosetEquivRight_op_smul (J : Set (Fin (n - 1))) (b : parabolic (R := R) t J)
    (h : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u} →₀
      parabolic (R := R) t J) :
    parabolicCosetEquivRight t J (op b • h) =
      parabolicCosetEquivRight t J h * (b : FiniteGL R t n) := by
  simp only [parabolicCosetEquivRight_apply, Finsupp.sum_mul]
  rw [Finsupp.sum_smul_index' fun _ ↦ by simp]; simp [mul_assoc]
/-- The inverse of `parabolicCosetEquivRight` is right-linear over `parabolic t J`. -/
theorem parabolicCosetEquivRight_symm_mul (J : Set (Fin (n - 1))) (x : FiniteGL R t n)
    (b : parabolic (R := R) t J) :
    (parabolicCosetEquivRight t J).symm (x * (b : FiniteGL R t n)) =
      op b • (parabolicCosetEquivRight t J).symm x := by
  rw [LinearEquiv.symm_apply_eq, parabolicCosetEquivRight_op_smul, LinearEquiv.apply_symm_apply]
variable (t) in
/-- The `R`-linear projection extracting the `parabolic t J`-coefficient of `Tw t u` in the
right parabolic coset decomposition of an element of `FiniteGL R t n`. -/
noncomputable def parabolicCoord (J : Set (Fin (n - 1)))
    (u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}) :
    FiniteGL R t n →ₗ[R] parabolic (R := R) t J :=
  (FunLike.evalLinearMap R _ u).comp (parabolicCosetEquivRight (R := R) t J).symm.toLinearMap
/-- `parabolicCoord` extracts `b` on `Tw t v * b` when `v = u` and `0` otherwise. -/
@[simp] theorem parabolicCoord_Tw_mul (J : Set (Fin (n - 1)))
    (u v : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u})
    (b : parabolic (R := R) t J) :
    parabolicCoord t J u (Tw t v.val * (b : FiniteGL R t n)) = if v = u then b else 0 := by
  simp [parabolicCoord, Finsupp.single_apply, eq_comm]
/-- Reconstruction of any element of `FiniteGL R t n` from its parabolic coset coordinates. -/
theorem sum_Tw_mul_parabolicCoord (J : Set (Fin (n - 1)))
    [Fintype {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}]
    (h : FiniteGL R t n) :
    (∑ u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
      Tw t u.val * (parabolicCoord t J u h : FiniteGL R t n)) = h := by
  have hsum : (∑ u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
      Tw t u.val * (parabolicCoord t J u h : FiniteGL R t n)) =
      parabolicCosetEquivRight t J ((parabolicCosetEquivRight t J).symm h) := by
    rw [parabolicCosetEquivRight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
  rw [hsum, LinearEquiv.apply_symm_apply]
/-- Uniqueness of coefficients in the right parabolic coset decomposition. -/
theorem parabolicCoord_unique (J : Set (Fin (n - 1)))
    [Fintype {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}]
    (c : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u} →
      parabolic (R := R) t J)
    (u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}) :
    parabolicCoord t J u
        (∑ v : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
          Tw t v.val * (c v : FiniteGL R t n)) = c u := by
  have hsum : (∑ v : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
      Tw t v.val * (c v : FiniteGL R t n)) =
      parabolicCosetEquivRight t J (Finsupp.equivFunOnFinite.symm c) := by
    rw [parabolicCosetEquivRight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
  rw [hsum, parabolicCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, FunLike.evalLinearMap_apply]
  rfl
/-- Every element of `FiniteGL R t n` decomposes uniquely as $\sum_{u \in W^J} T_u c_u$ with
$c_u \in H_J$. -/
theorem existsUnique_parabolic_decomp (J : Set (Fin (n - 1)))
    [Fintype {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}]
    (h : FiniteGL R t n) :
    ∃! c : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u} →
        parabolic (R := R) t J,
      h = ∑ u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
        Tw t u.val * (c u : FiniteGL R t n) := by
  refine ⟨fun u ↦ parabolicCoord t J u h, (sum_Tw_mul_parabolicCoord J h).symm, ?_⟩
  intro c hc; funext u; rw [hc, parabolicCoord_unique]

/-! #### Bruhat support of `(T_{w⁻¹})⁻¹` -/

private theorem invTwInv_eq_of_isLeftDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hi : (permCoxeterSystem n).IsLeftDescent w i) :
    invTwInv (R := R) t w =
      (↑t⁻¹ : R) • (T t i * invTwInv t ((permCoxeterSystem n).simple i * w) +
        (1 - (t : R)) • invTwInv t ((permCoxeterSystem n).simple i * w)) := by
  have hadd : (permCoxeterSystem n).length
      ((permCoxeterSystem n).simple i * ((permCoxeterSystem n).simple i * w)) =
      (permCoxeterSystem n).length ((permCoxeterSystem n).simple i) +
        (permCoxeterSystem n).length ((permCoxeterSystem n).simple i * w) := by
    rw [simple_mul_simple_cancel_left, length_simple,
      ← (permCoxeterSystem n).isLeftDescent_iff.mp hi, add_comm]
  have hmul := invTwInv_mul (R := R) (t := t) hadd
  rw [simple_mul_simple_cancel_left, invTwInv_simple] at hmul
  rw [hmul, val_inv_unitT, smul_mul_assoc, add_mul, ← Algebra.smul_def]
/-- **Bruhat triangularity of $(T_{w^{-1}})^{-1}$**: if $v \not\le w$ in the Bruhat order, then
the coefficient of $T_v$ in $(T_{w^{-1}})^{-1}$ vanishes. -/
theorem basisTw_repr_invTwInv_eq_zero_of_not_bruhatLE {v w : Equiv.Perm (Fin n)}
    (h : ¬(permCoxeterSystem n).BruhatLE v w) :
    (basisTw (R := R) t).repr (invTwInv t w) v = 0 := by
  induction hk : (permCoxeterSystem n).length w generalizing w v with
  | zero =>
    have hw : w = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp hk
    subst hw
    have hv : v ≠ 1 := fun hv ↦ h (hv ▸ (permCoxeterSystem n).bruhatLE_refl 1)
    rw [invTwInv_one, ← Tw_one (R := R) (t := t) (n := n), ← coe_basisTw,
      Module.Basis.repr_self_apply]
    simp [Ne.symm hv]
  | succ k ih =>
    have hw : w ≠ 1 := fun h1 ↦ by simp [h1] at hk
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one hw
    have hlen' : (permCoxeterSystem n).length ((permCoxeterSystem n).simple i * w) = k := by
      have := (permCoxeterSystem n).isLeftDescent_iff.mp hi; omega
    have hstep : (permCoxeterSystem n).BruhatLE ((permCoxeterSystem n).simple i * w) w := by
      have hs := (permCoxeterSystem n).bruhatStep_simple_mul
        (w := (permCoxeterSystem n).simple i * w) i (by
          rw [simple_mul_simple_cancel_left, hk, hlen']; exact Nat.lt_succ_self k)
      rw [simple_mul_simple_cancel_left] at hs; exact hs.bruhatLE
    have hv1 : ¬(permCoxeterSystem n).BruhatLE v ((permCoxeterSystem n).simple i * w) :=
      fun hle ↦ h (hle.trans hstep)
    have hv2 : ¬(permCoxeterSystem n).BruhatLE
        ((permCoxeterSystem n).simple i * v) ((permCoxeterSystem n).simple i * w) := by
      intro hle
      have hnot : ¬(permCoxeterSystem n).IsLeftDescent ((permCoxeterSystem n).simple i * w) i :=
        (permCoxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp hi
      have hlift := hle.simple_mul_of_not_isLeftDescent i hnot
      rw [simple_mul_simple_cancel_left, simple_mul_simple_cancel_left] at hlift; exact h hlift
    have hc1 := ih hv1 hlen'; have hc2 := ih hv2 hlen'
    rw [invTwInv_eq_of_isLeftDescent hi, map_smul, map_add, map_smul, smul_apply,
      add_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hvi : (permCoxeterSystem n).IsLeftDescent v i
    · rw [basisTw_repr_T_mul_of_isLeftDescent hvi, hc1, hc2]; ring
    · rw [basisTw_repr_T_mul_of_not_isLeftDescent hvi, hc1, hc2]; ring
/-- Diagonal coefficient of $(T_{w^{-1}})^{-1}$ in `basisTw`: the coefficient of $T_w$ equals
$t^{-\ell(w)}$. -/
theorem basisTw_repr_invTwInv_self (w : Equiv.Perm (Fin n)) :
    (basisTw (R := R) t).repr (invTwInv t w) w =
      (↑t⁻¹ : R) ^ (permCoxeterSystem n).length w := by
  induction hk : (permCoxeterSystem n).length w generalizing w with
  | zero =>
    have hw : w = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp hk
    subst hw
    rw [invTwInv_one, ← Tw_one (R := R) (t := t) (n := n), ← coe_basisTw,
      Module.Basis.repr_self_apply]
    simp
  | succ k ih =>
    have hw : w ≠ 1 := fun h1 ↦ by simp [h1] at hk
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one hw
    have hlen' : (permCoxeterSystem n).length ((permCoxeterSystem n).simple i * w) = k := by
      have := (permCoxeterSystem n).isLeftDescent_iff.mp hi; omega
    rw [invTwInv_eq_of_isLeftDescent hi, map_smul, map_add, map_smul, smul_apply,
      add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      basisTw_repr_T_mul_of_isLeftDescent hi, ih _ hlen', pow_succ']
    ring
/-- Expansion of $(T_{w^{-1}})^{-1}$ supported strictly on permutations Bruhat-below $w$. -/
theorem invTwInv_eq_sum_bruhatLE (w : Equiv.Perm (Fin n))
    [Fintype {v : Equiv.Perm (Fin n) // (permCoxeterSystem n).BruhatLE v w}] :
    invTwInv (R := R) t w =
      ∑ v : {v : Equiv.Perm (Fin n) // (permCoxeterSystem n).BruhatLE v w},
        (basisTw t).repr (invTwInv t w) v.val • Tw t v.val := by
  have hfull : invTwInv (R := R) t w =
      ∑ v : Equiv.Perm (Fin n), (basisTw t).repr (invTwInv t w) v • Tw t v := by
    simpa only [coe_basisTw] using ((basisTw (R := R) (n := n) t).sum_repr (invTwInv t w)).symm
  conv_lhs => rw [hfull]
  symm
  have hsub :
      (∑ v : {v : Equiv.Perm (Fin n) // (permCoxeterSystem n).BruhatLE v w},
        (basisTw (R := R) t).repr (invTwInv t w) v.val • Tw t v.val) =
      ∑ v ∈ Finset.univ.map (Function.Embedding.subtype _),
        (basisTw t).repr (invTwInv t w) v • Tw t v :=
    (Finset.sum_map Finset.univ (Function.Embedding.subtype _)
      (fun v ↦ (basisTw (R := R) t).repr (invTwInv t w) v • Tw t v)).symm
  rw [hsub]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  have hnot : ¬(permCoxeterSystem n).BruhatLE v w := fun hle ↦
    hv (Finset.mem_map.mpr ⟨⟨v, hle⟩, Finset.mem_univ _, rfl⟩)
  rw [basisTw_repr_invTwInv_eq_zero_of_not_bruhatLE hnot, zero_smul]

/-! #### Symmetrizers, Poincaré polynomials, and the index character -/

variable (t) in
/-- The **parabolic symmetrizer** $\sum_{w \in W_J} T_w$ in `FiniteGL R t n`. -/
noncomputable def parabolicSymm (J : Set (Fin (n - 1))) : FiniteGL R t n :=
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  ∑ w : (permCoxeterSystem n).parabolic J, Tw t w.val
/-- Expansion of `parabolicSymm` over any `Fintype` enumeration of the parabolic subgroup. -/
theorem parabolicSymm_eq_sum (J : Set (Fin (n - 1)))
    [Fintype ((permCoxeterSystem n).parabolic J)] :
    parabolicSymm (R := R) t J = ∑ w : (permCoxeterSystem n).parabolic J, Tw t w.val := by
  rw [parabolicSymm, Subsingleton.elim (Fintype.ofFinite ((permCoxeterSystem n).parabolic J))
    (inferInstance : Fintype ((permCoxeterSystem n).parabolic J))]
/-- The parabolic symmetrizer lies in `parabolic t J`. -/
theorem parabolicSymm_mem_parabolic (J : Set (Fin (n - 1))) :
    parabolicSymm (R := R) t J ∈ parabolic t J := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  rw [parabolicSymm_eq_sum]; exact Subalgebra.sum_mem _ fun w _ ↦ Tw_mem_parabolic w.property
variable (t n) in
/-- The **full symmetrizer** $\mathbf{1}_0 = \sum_{w \in S_n} T_w$ of `FiniteGL R t n`. -/
noncomputable def oneZero : FiniteGL R t n := ∑ w : Equiv.Perm (Fin n), Tw t w
/-- The full symmetrizer equals the parabolic symmetrizer for `J = Set.univ`. -/
theorem oneZero_eq_parabolicSymm_univ : oneZero (R := R) t n = parabolicSymm t Set.univ := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
  rw [oneZero, parabolicSymm_eq_sum, (permCoxeterSystem n).sum_parabolic_univ (Tw t)]
variable (t) in
/-- The **parabolic Poincaré polynomial** $P_J(t) = \sum_{w \in W_J} t^{\ell(w)} \in R$. -/
noncomputable def poincarePoly (J : Set (Fin (n - 1))) : R :=
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  ∑ w : (permCoxeterSystem n).parabolic J, (t : R) ^ (permCoxeterSystem n).length w.val
/-- Expansion of `poincarePoly` over any `Fintype` enumeration of the parabolic subgroup. -/
theorem poincarePoly_eq_sum (J : Set (Fin (n - 1)))
    [Fintype ((permCoxeterSystem n).parabolic J)] :
    poincarePoly (R := R) t J =
      ∑ w : (permCoxeterSystem n).parabolic J, (t : R) ^ (permCoxeterSystem n).length w.val := by
  rw [poincarePoly, Subsingleton.elim (Fintype.ofFinite ((permCoxeterSystem n).parabolic J))
    (inferInstance : Fintype ((permCoxeterSystem n).parabolic J))]
variable (t n) in
/-- The **full Poincaré polynomial** $P_{S_n}(t) = \sum_{w \in S_n} t^{\ell(w)} \in R$. -/
noncomputable def poincarePolyUniv : R :=
  ∑ w : Equiv.Perm (Fin n), (t : R) ^ (permCoxeterSystem n).length w
/-- The full Poincaré polynomial equals `poincarePoly t Set.univ`. -/
theorem poincarePolyUniv_eq_poincarePoly_univ :
    poincarePolyUniv (R := R) t n = poincarePoly (n := n) t Set.univ := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
  rw [poincarePolyUniv, poincarePoly_eq_sum,
    (permCoxeterSystem n).sum_parabolic_univ (fun w ↦ (t : R) ^ (permCoxeterSystem n).length w)]
/-- Basis coordinate of `parabolicSymm t J` at `w ∈ W_J` is `1`. -/
theorem basisTw_repr_parabolicSymm_of_mem {J : Set (Fin (n - 1))} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic J) :
    (basisTw (R := R) t).repr (parabolicSymm t J) w = 1 := by
  classical
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  rw [parabolicSymm_eq_sum, map_sum, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single (⟨w, hw⟩ : (permCoxeterSystem n).parabolic J)]
  · rw [← coe_basisTw, Module.Basis.repr_self_apply]; simp
  · intro v _ hv
    have hne : v.val ≠ w := fun h ↦ hv (Subtype.ext h)
    rw [← coe_basisTw, Module.Basis.repr_self_apply]; simp [hne]
  · simp
/-- Basis coordinate of `parabolicSymm t J` at `w ∉ W_J` is `0`. -/
theorem basisTw_repr_parabolicSymm_of_notMem {J : Set (Fin (n - 1))} {w : Equiv.Perm (Fin n)}
    (hw : w ∉ (permCoxeterSystem n).parabolic J) :
    (basisTw (R := R) t).repr (parabolicSymm t J) w = 0 := by
  classical
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  rw [parabolicSymm_eq_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hne : v.val ≠ w := fun h ↦ hw (h ▸ v.property)
  rw [← coe_basisTw, Module.Basis.repr_self_apply]; simp [hne]
/-- Left multiplication of `parabolicSymm t J` by a parabolic generator `T t i` scales by `t`. -/
theorem T_mul_parabolicSymm {J : Set (Fin (n - 1))} {i : Fin (n - 1)} (hi : i ∈ J) :
    T (R := R) t i * parabolicSymm t J = (t : R) • parabolicSymm t J := by
  refine (basisTw t).repr.injective ?_; ext w
  rw [map_smul, smul_apply, smul_eq_mul]
  have hmem : (permCoxeterSystem n).simple i * w ∈ (permCoxeterSystem n).parabolic J ↔
      w ∈ (permCoxeterSystem n).parabolic J :=
    ⟨fun h ↦ by
      have hm := mul_mem ((permCoxeterSystem n).simple_mem_parabolic hi) h
      rwa [simple_mul_simple_cancel_left] at hm,
     fun h ↦ mul_mem ((permCoxeterSystem n).simple_mem_parabolic hi) h⟩
  by_cases hw : w ∈ (permCoxeterSystem n).parabolic J
  · by_cases hd : (permCoxeterSystem n).IsLeftDescent w i
    · rw [basisTw_repr_T_mul_of_isLeftDescent hd, basisTw_repr_parabolicSymm_of_mem hw,
        basisTw_repr_parabolicSymm_of_mem (hmem.mpr hw)]; ring
    · rw [basisTw_repr_T_mul_of_not_isLeftDescent hd, basisTw_repr_parabolicSymm_of_mem hw,
        basisTw_repr_parabolicSymm_of_mem (hmem.mpr hw)]
  · by_cases hd : (permCoxeterSystem n).IsLeftDescent w i
    · rw [basisTw_repr_T_mul_of_isLeftDescent hd, basisTw_repr_parabolicSymm_of_notMem hw,
        basisTw_repr_parabolicSymm_of_notMem (mt hmem.mp hw)]; ring
    · rw [basisTw_repr_T_mul_of_not_isLeftDescent hd, basisTw_repr_parabolicSymm_of_notMem hw,
        basisTw_repr_parabolicSymm_of_notMem (mt hmem.mp hw)]
/-- Right multiplication of `parabolicSymm t J` by a parabolic generator `T t i` scales by `t`. -/
theorem parabolicSymm_mul_T {J : Set (Fin (n - 1))} {i : Fin (n - 1)} (hi : i ∈ J) :
    parabolicSymm (R := R) t J * T t i = (t : R) • parabolicSymm t J := by
  refine (basisTw t).repr.injective ?_; ext w
  rw [map_smul, smul_apply, smul_eq_mul]
  have hmem : w * (permCoxeterSystem n).simple i ∈ (permCoxeterSystem n).parabolic J ↔
      w ∈ (permCoxeterSystem n).parabolic J :=
    ⟨fun h ↦ by
      have hm := mul_mem h ((permCoxeterSystem n).simple_mem_parabolic hi)
      rwa [simple_mul_simple_cancel_right] at hm,
     fun h ↦ mul_mem h ((permCoxeterSystem n).simple_mem_parabolic hi)⟩
  by_cases hw : w ∈ (permCoxeterSystem n).parabolic J
  · by_cases hd : (permCoxeterSystem n).IsRightDescent w i
    · rw [basisTw_repr_mul_T_of_isRightDescent hd, basisTw_repr_parabolicSymm_of_mem hw,
        basisTw_repr_parabolicSymm_of_mem (hmem.mpr hw)]; ring
    · rw [basisTw_repr_mul_T_of_not_isRightDescent hd, basisTw_repr_parabolicSymm_of_mem hw,
        basisTw_repr_parabolicSymm_of_mem (hmem.mpr hw)]
  · by_cases hd : (permCoxeterSystem n).IsRightDescent w i
    · rw [basisTw_repr_mul_T_of_isRightDescent hd, basisTw_repr_parabolicSymm_of_notMem hw,
        basisTw_repr_parabolicSymm_of_notMem (mt hmem.mp hw)]; ring
    · rw [basisTw_repr_mul_T_of_not_isRightDescent hd, basisTw_repr_parabolicSymm_of_notMem hw,
        basisTw_repr_parabolicSymm_of_notMem (mt hmem.mp hw)]
/-- Left multiplication of `parabolicSymm t J` by `Tw t w` ($w \in W_J$) scales by
$t^{\ell(w)}$. -/
theorem Tw_mul_parabolicSymm {J : Set (Fin (n - 1))} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic J) :
    Tw (R := R) t w * parabolicSymm t J =
      (t : R) ^ (permCoxeterSystem n).length w • parabolicSymm t J := by
  obtain ⟨ω, hω, hωJ, rfl⟩ :=
    (permCoxeterSystem n).exists_isReduced_wordProd_eq_of_mem_parabolic hw
  rw [Tw_wordProd hω, hω.eq]
  suffices ∀ l : List (Fin (n - 1)), (∀ i ∈ l, i ∈ J) →
      (l.map (T (R := R) t)).prod * parabolicSymm t J =
        (t : R) ^ l.length • parabolicSymm t J from this ω hωJ
  intro l hl; induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc]
    rw [ih (fun j hj ↦ hl j (List.mem_cons_of_mem i hj)), mul_smul_comm,
      T_mul_parabolicSymm (hl i (by simp)), smul_smul, pow_succ]
/-- Right multiplication of `parabolicSymm t J` by `Tw t w` ($w \in W_J$) scales by
$t^{\ell(w)}$. -/
theorem parabolicSymm_mul_Tw {J : Set (Fin (n - 1))} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic J) :
    parabolicSymm (R := R) t J * Tw t w =
      (t : R) ^ (permCoxeterSystem n).length w • parabolicSymm t J := by
  obtain ⟨ω, hω, hωJ, rfl⟩ :=
    (permCoxeterSystem n).exists_isReduced_wordProd_eq_of_mem_parabolic hw
  rw [Tw_wordProd hω, hω.eq]
  suffices ∀ l : List (Fin (n - 1)), (∀ i ∈ l, i ∈ J) →
      parabolicSymm (R := R) t J * (l.map (T t)).prod =
        (t : R) ^ l.length • parabolicSymm t J from this ω hωJ
  intro l hl; induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ← mul_assoc]
    rw [parabolicSymm_mul_T (hl i (by simp)), smul_mul_assoc,
      ih (fun j hj ↦ hl j (List.mem_cons_of_mem i hj)), smul_smul, pow_succ']
/-- For $i \in J$, $t T_i^{-1}$ fixes `parabolicSymm t J` under left multiplication. -/
theorem t_smul_invT_mul_parabolicSymm {J : Set (Fin (n - 1))} {i : Fin (n - 1)} (hi : i ∈ J) :
    (t : R) • (↑(unitT t i)⁻¹ : FiniteGL R t n) * parabolicSymm t J = parabolicSymm t J := by
  rw [t_smul_invT, add_mul, T_mul_parabolicSymm hi, ← Algebra.smul_def, ← add_smul,
    add_sub_cancel, one_smul]
/-- Left multiplication of `oneZero t n` by `T t i` scales by `t`. -/
theorem T_mul_oneZero (i : Fin (n - 1)) :
    T (R := R) t i * oneZero t n = (t : R) • oneZero t n := by
  rw [oneZero_eq_parabolicSymm_univ]; exact T_mul_parabolicSymm (Set.mem_univ i)
/-- Right multiplication of `oneZero t n` by `T t i` scales by `t`. -/
theorem oneZero_mul_T (i : Fin (n - 1)) :
    oneZero (R := R) t n * T t i = (t : R) • oneZero t n := by
  rw [oneZero_eq_parabolicSymm_univ]; exact parabolicSymm_mul_T (Set.mem_univ i)
/-- Left multiplication of `oneZero t n` by `Tw t w` scales by $t^{\ell(w)}$. -/
theorem Tw_mul_oneZero (w : Equiv.Perm (Fin n)) :
    Tw (R := R) t w * oneZero t n =
      (t : R) ^ (permCoxeterSystem n).length w • oneZero t n := by
  rw [oneZero_eq_parabolicSymm_univ]
  exact Tw_mul_parabolicSymm
    (by rw [(permCoxeterSystem n).parabolic_univ]; exact Subgroup.mem_top w)
/-- Right multiplication of `oneZero t n` by `Tw t w` scales by $t^{\ell(w)}$. -/
theorem oneZero_mul_Tw (w : Equiv.Perm (Fin n)) :
    oneZero (R := R) t n * Tw t w =
      (t : R) ^ (permCoxeterSystem n).length w • oneZero t n := by
  rw [oneZero_eq_parabolicSymm_univ]
  exact parabolicSymm_mul_Tw
    (by rw [(permCoxeterSystem n).parabolic_univ]; exact Subgroup.mem_top w)
/-- Every $t T_i^{-1}$ fixes `oneZero t n` under left multiplication. -/
theorem t_smul_invT_mul_oneZero (i : Fin (n - 1)) :
    (t : R) • (↑(unitT t i)⁻¹ : FiniteGL R t n) * oneZero t n = oneZero t n := by
  rw [oneZero_eq_parabolicSymm_univ]; exact t_smul_invT_mul_parabolicSymm (Set.mem_univ i)
/-- Quasi-idempotence of the parabolic symmetrizer with scalar `poincarePoly t J`. -/
theorem parabolicSymm_mul_parabolicSymm (J : Set (Fin (n - 1))) :
    parabolicSymm (R := R) t J * parabolicSymm t J = poincarePoly t J • parabolicSymm t J := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  conv_lhs => lhs; rw [parabolicSymm_eq_sum]
  rw [poincarePoly_eq_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w _ ↦ Tw_mul_parabolicSymm w.property
/-- Quasi-idempotence of the full symmetrizer: $\mathbf{1}_0^2 = P_{S_n}(t) \mathbf{1}_0$. -/
theorem oneZero_mul_oneZero :
    oneZero (R := R) t n * oneZero t n = poincarePolyUniv t n • oneZero t n := by
  rw [oneZero_eq_parabolicSymm_univ, poincarePolyUniv_eq_poincarePoly_univ]
  exact parabolicSymm_mul_parabolicSymm Set.univ
/-- Parabolic factorization of the full symmetrizer:
$\mathbf{1}_0 = \bigl(\sum_{u \in W^J} T_u\bigr) \bigl(\sum_{v \in W_J} T_v\bigr)$. -/
theorem oneZero_eq_sum_mul_parabolicSymm (J : Set (Fin (n - 1)))
    [Fintype {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}] :
    oneZero (R := R) t n =
      (∑ u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
        Tw t u.val) * parabolicSymm t J := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  rw [oneZero, parabolicSymm_eq_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ((permCoxeterSystem n).minimalCosetRepProdParabolicEquiv J) _ _
    fun p ↦ ?_).symm
  simp only [minimalCosetRepProdParabolicEquiv_apply]
  exact Tw_mul_Tw ((permCoxeterSystem n).length_mul_of_isMinimalCosetRep p.1.property p.2.property)
/-- Multiplying the full symmetrizer on the left by `parabolicSymm t J` scales by
`poincarePoly t J`. -/
theorem parabolicSymm_mul_oneZero (J : Set (Fin (n - 1))) :
    parabolicSymm (R := R) t J * oneZero t n = poincarePoly t J • oneZero t n := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  rw [parabolicSymm_eq_sum, poincarePoly_eq_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w _ ↦ Tw_mul_oneZero w.val
variable (t n) in
/-- The **index character** (trivial one-dimensional representation) of `FiniteGL R t n`, sending
every generator $T_i$ to $t \in R$. -/
def indexChar : FiniteGL R t n →ₐ[R] R :=
  lift (fun _ ↦ (t : R))
    (fun _ ↦ by simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]; ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
/-- The index character maps each generator `T t i` to `t`. -/
@[simp, grind =] theorem indexChar_T (i : Fin (n - 1)) :
    indexChar (R := R) t n (T t i) = (t : R) := lift_T _ _ _ _ i
/-- The index character maps `Tw t w` to $t^{\ell(w)}$. -/
@[simp, grind =] theorem indexChar_Tw (w : Equiv.Perm (Fin n)) :
    indexChar (R := R) t n (Tw t w) = (t : R) ^ (permCoxeterSystem n).length w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [Tw_wordProd hω, hω.eq, map_list_prod, List.map_map]
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [List.map_cons, Function.comp_apply, indexChar_T, List.prod_cons, List.length_cons,
      pow_succ']
    rw [ih (by simpa using hω.drop 1)]
/-- Left multiplication of `oneZero t n` by `h` acts through the index character:
$h \mathbf{1}_0 = \mathrm{ind}(h) \cdot \mathbf{1}_0$. -/
theorem mul_oneZero_eq_indexChar_smul (h : FiniteGL R t n) :
    h * oneZero t n = indexChar t n h • oneZero t n := by
  have hh : h ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) t)) := by
    rw [adjoin_range_T]; trivial
  induction hh using Algebra.adjoin_induction with
  | mem _ hmem => obtain ⟨i, rfl⟩ := hmem; rw [T_mul_oneZero, indexChar_T]
  | algebraMap r => rw [← Algebra.smul_def, AlgHom.commutes]; rfl
  | add a b _ _ ha hb => rw [add_mul, map_add, add_smul, ha, hb]
  | mul a b _ _ ha hb => rw [mul_assoc, hb, mul_smul_comm, ha, map_mul, smul_smul, mul_comm]
/-- Right multiplication of `oneZero t n` by `h` acts through the index character:
$\mathbf{1}_0 h = \mathrm{ind}(h) \cdot \mathbf{1}_0$. -/
theorem oneZero_mul_eq_indexChar_smul (h : FiniteGL R t n) :
    oneZero t n * h = indexChar t n h • oneZero t n := by
  have hh : h ∈ Algebra.adjoin R (Set.range (T (R := R) (n := n) t)) := by
    rw [adjoin_range_T]; trivial
  induction hh using Algebra.adjoin_induction with
  | mem _ hmem => obtain ⟨i, rfl⟩ := hmem; rw [oneZero_mul_T, indexChar_T]
  | algebraMap r => rw [← Algebra.commutes, ← Algebra.smul_def, AlgHom.commutes]; rfl
  | add a b _ _ ha hb => rw [mul_add, map_add, add_smul, ha, hb]
  | mul a b _ _ ha hb => rw [← mul_assoc, ha, smul_mul_assoc, hb, map_mul, smul_smul, mul_comm]
end Parabolic

end FiniteGL

end HeckeAlgebra
