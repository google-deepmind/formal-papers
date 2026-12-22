module

public import PaperLib.Algebra.Octonion.CayleyDickson.Basis
public import PaperLib.Algebra.Octonion.CayleyDickson
public import TauCeti.Algebra.Quaternion.NormForm

import TauCeti.Algebra.Quaternion.SplittingCriterion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The Cayley–Dickson Algebraic Ladder and Splitting Criteria

This module establishes the low-step structural identifications, the Cayley–Dickson algebraic
ladder across dimensions `2^t` (`t = 0, 1, 2, 3` and `t ≥ 4`), real division forms, finite-field
splitting, and rational prime quaternion splitting:

1. **Low-step identifications (`PaperLib.CayleyDickson.Tower`)**:
   - `t = 1`: `Tower.oneEquivQuadraticAlgebra : Tower R 1 γ ≃+* QuadraticAlgebra R (γ 0) 0`,
     intertwining involution, scalar multiplication, trace, and norm.
   - `t = 2`: `Tower.twoEquivQuaternion : Tower R 2 γ ≃+* ℍ[R,γ 0,0,γ 1]`, intertwining
     involution, scalar multiplication, norm form, and invertibility.
   - `t = 3`: `Tower.threeEquivDoubleQuat : Tower R 3 γ ≃+* Double R ℍ[R,γ 0,0,γ 1] (γ 2)`,
     `Tower.threeNegOneEquivCayleyDickson : Tower R 3 (fun _ ↦ -1) ≃+*
     TauCeti.CayleyDickson ℍ[R]`, and `Tower.threeEquivOctonion : Tower R 3 ![1, 1, -1] ≃+*
     TauCeti.Octonion R` (when `[Invertible (2 : R)]`).
2. **The Cayley–Dickson algebraic ladder**:
   - `t ≤ 1`: commutativity and associativity (`Tower.mul_comm_of_le_one`,
     `Tower.mul_assoc_of_le_one`).
   - `t = 2`: associativity (`Tower.mul_assoc_two`) and exact commutativity criterion
     (`Tower.forall_mul_comm_two_iff : ... ↔ (2 : R) = 0`), propagating noncommutativity to all
     `t ≥ 2` (`Tower.not_forall_mul_comm_of_two_le`).
   - `t = 3`: exact associativity criterion
     (`Tower.forall_mul_assoc_three_iff : ... ↔ (2 : R) = 0`), unconditional alternativity via
     `double_isAlternative_of_ring` (`Tower.instIsAlternativeThree`), and norm multiplicativity
     (`Tower.cdNorm_mul_three`, `Tower.cdNorm_mul_of_le_three`) over any commutative ring `R`,
     yielding `Tower.isDivisionRing_of_le_three_iff_forall_cdNorm_ne_zero` and
     `Tower.exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero` over fields.
   - `t ≥ 4`: universal non-alternativity (`Tower.not_isLeftAlternative_of_four_le`,
     `Tower.not_isRightAlternative_of_four_le`, `Tower.not_isAlternative_of_four_le` whenever
     `(2 : R) ≠ 0`), universal non-composition (`Tower.exists_cdNorm_mul_ne_of_four_le` whenever
     `4 * γ 0 * γ 1 * γ 2 * γ 3 ≠ 0`), and the classical sedenion zero-divisor identity
     `(e_3 + e_{10})(e_6 - e_{15}) = 0` (`Tower.sedenion_zeroDivisor_mul_eq_zero`) when
     `γ_k = -1`.
   - Real division forms: anisotropic norms for all `t` when `γ_k = -1` over `ℝ`
     (`Tower.cdNorm_eq_zero_real_iff`), universal two-sided invertibility of nonzero elements
     (`Tower.exists_isTwoSidedInverse_real_of_neg_one`), and
     `IsDivisionRing (Tower ℝ t (fun _ ↦ -1))` for `t ≤ 3`
     (`Tower.isDivisionRing_real_of_le_three`).
3. **Splitting over finite fields and rational prime quaternions**:
   - Over every finite field `F` with `[Invertible (2 : F)]`, `b = x ^ 2 - a * y ^ 2` is solvable
     whenever `a ≠ 0` (`PaperLib.CayleyDickson.FiniteField.exists_eq_sq_sub_mul_sq`), so every
     `ℍ[F,a,b]` (`a, b ∈ Fˣ`) splits as `M₂(F)`
     (`PaperLib.CayleyDickson.QuaternionAlgebra.nonempty_algEquiv_matrix_of_finiteField`), and
     every `Tower F t γ` with `t ≥ 2` and `γ 0 ≠ 0`, `γ 1 ≠ 0` has nonzero elements of zero
     norm, zero divisors, and is not a division algebra
     (`Tower.not_isDivisionRing_of_finiteField_of_two_le`).
   - Over `ℚ`, for prime `q : ℕ`, `(∃ x y : ℚ, (q : ℚ) = x ^ 2 + y ^ 2) ↔ q = 2 ∨ q % 4 = 1`
     (`PaperLib.CayleyDickson.sq_add_sq_rat_prime_iff`), so `ℍ[ℚ,-1,q]` (and
     `Tower ℚ 2 ![-1, q]`) splits as `M₂(ℚ)` if and only if `q = 2 ∨ q % 4 = 1`.

## Main declarations

- `PaperLib.CayleyDickson.Tower.oneEquivQuadraticAlgebra`,
  `PaperLib.CayleyDickson.Tower.twoEquivQuaternion`,
  `PaperLib.CayleyDickson.Tower.threeEquivDoubleQuat`,
  `PaperLib.CayleyDickson.Tower.threeNegOneEquivCayleyDickson`,
  `PaperLib.CayleyDickson.Tower.threeEquivOctonion`
- `PaperLib.CayleyDickson.Tower.mul_comm_of_le_one`,
  `PaperLib.CayleyDickson.Tower.mul_assoc_of_le_one`,
  `PaperLib.CayleyDickson.Tower.mul_assoc_two`,
  `PaperLib.CayleyDickson.Tower.forall_mul_comm_two_iff`,
  `PaperLib.CayleyDickson.Tower.forall_mul_assoc_three_iff`,
  `PaperLib.CayleyDickson.double_isAlternative_of_ring`,
  `PaperLib.CayleyDickson.Tower.instIsAlternativeThree`,
  `PaperLib.CayleyDickson.Tower.cdNorm_mul_three`,
  `PaperLib.CayleyDickson.Tower.cdNorm_mul_of_le_three`,
  `PaperLib.CayleyDickson.Tower.isDivisionRing_of_le_three_iff_forall_cdNorm_ne_zero`,
  `PaperLib.CayleyDickson.Tower.exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero`
- `PaperLib.CayleyDickson.Tower.not_isAlternative_of_four_le`,
  `PaperLib.CayleyDickson.Tower.exists_cdNorm_mul_ne_of_four_le`,
  `PaperLib.CayleyDickson.Tower.sedenion_zeroDivisor_mul_eq_zero`,
  `PaperLib.CayleyDickson.Tower.not_noZeroDivisors_neg_one_of_four_le`,
  `PaperLib.CayleyDickson.Tower.cdNorm_eq_zero_real_iff`,
  `PaperLib.CayleyDickson.Tower.isDivisionRing_real_of_le_three`
- `PaperLib.CayleyDickson.FiniteField.exists_eq_sq_sub_mul_sq`,
  `PaperLib.CayleyDickson.QuaternionAlgebra.nonempty_algEquiv_matrix_of_finiteField`,
  `PaperLib.CayleyDickson.Tower.not_isDivisionRing_of_finiteField_of_two_le`,
  `PaperLib.CayleyDickson.sq_add_sq_rat_prime_iff`,
  `PaperLib.CayleyDickson.QuaternionAlgebra.nonempty_algEquiv_matrix_rat_neg_one_prime_iff`,
  `PaperLib.CayleyDickson.Tower.nonempty_ringEquiv_matrix_rat_neg_one_prime_iff`

## References

- R. D. Schafer, *On the algebras formed by the Cayley--Dickson process*, Amer. J. Math. **76**
  (1954), 435--446. DOI: `10.2307/2372583`.
- A. A. Albert, *Quadratic forms permitting composition*, Ann. of Math. **43** (1942),
  161--177. DOI: `10.2307/1968887`.
- J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145--205.
  DOI: `10.1090/s0273-0979-01-00934-x`.
- R. Brown, *On generalized Cayley--Dickson algebras*, Pacific J. Math. **20** (1967),
  415--422. DOI: `10.2140/pjm.1967.20.415`.
- T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer Monographs in Mathematics, Springer, 2000. DOI: `10.1007/978-3-662-12622-6`.
- W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften
  **270**, Springer, 1985. DOI: `10.1007/978-3-642-69971-9`.
- M.-A. Knus, A. S. Merkurjev, M. Rost, and J.-P. Tignol, *The Book of Involutions*,
  Colloquium Publications **44**, American Mathematical Society, 1998.
  DOI: `10.1090/coll/044`.
* Cristina Flaut, Diana Savin, *Some remarks regarding l elements defined in algebras obtained
  by the Cayley-Dickson process*, arXiv:1807.05601 (2018) (source licensed under CC BY 4.0).
-/

namespace PaperLib

public section

open scoped Quaternion

namespace CayleyDickson

/-! ### 1. General alternativity of doubled associative algebras with scalar involution -/

section DoubleAlternative

/-- The parameterized Cayley–Dickson double `Double R A γ` of any associative unital `R`-algebra
`A` equipped with a scalar involution is an alternative algebra over arbitrary `R`. -/
theorem double_isAlternative_of_ring {R A : Type*} (γ : R) [CommRing R] [Ring A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [StructurableAlgebra.IsScalarInvolution R A] : IsAlternative (Double R A γ) := by
  have hla : ∀ x y : Double R A γ, x * x * y = x * (x * y) := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    obtain ⟨ta, hta⟩ := StructurableAlgebra.IsScalarInvolution.exists_trace (R := R) a
    obtain ⟨nb, hnb⟩ := StructurableAlgebra.IsScalarInvolution.exists_norm (R := R) b
    have hnb' : star b * b = nb • (1 : A) := by
      rw [StructurableAlgebra.IsScalarInvolution.star_mul_self_eq_mul_star R b, hnb]
    ext
    · simp only [Double.mul_fst, Double.mul_snd, star_add, star_mul, star_star, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, smul_add, mul_assoc]
      have hl1 : star b * (b * c) = nb • c := by
        rw [← mul_assoc, hnb', smul_mul_assoc, one_mul]
      have hl2 : star d * (b * a) + star d * (b * star a) = ta • (star d * b) := by
        rw [← mul_add, ← mul_add, hta, mul_smul_comm, mul_one, mul_smul_comm]
      have hr1 : a * (star d * b) + star a * (star d * b) = ta • (star d * b) := by
        rw [← add_mul, hta, smul_mul_assoc, one_mul]
      have hr2 : c * (star b * b) = nb • c := by
        rw [hnb', mul_smul_comm, mul_one]
      rw [hl1, ← smul_add, hl2]
      calc
        a * (a * c) + γ • (nb • c) + γ • (ta • (star d * b))
          = a * (a * c) + γ • (ta • (star d * b)) + γ • (nb • c) := by abel
        _ = a * (a * c) + (γ • (a * (star d * b)) + γ • (star a * (star d * b))) +
              γ • (c * (star b * b)) := by rw [← smul_add, hr1, hr2]
        _ = a * (a * c) + γ • (a * (star d * b)) +
              (γ • (star a * (star d * b)) + γ • (c * (star b * b))) := by abel
    · simp only [Double.mul_fst, Double.mul_snd, star_add, StructurableAlgebra.star_smul,
        star_mul, star_star, add_mul, mul_add, mul_smul_comm, mul_assoc]
      have hl1 : d * (star b * b) = nb • d := by
        rw [hnb', mul_smul_comm, mul_one]
      have hl2 : b * (a * star c) + b * (star a * star c) = ta • (b * star c) := by
        rw [← mul_add, ← add_mul, hta, smul_mul_assoc, one_mul, mul_smul_comm]
      have hr1 : b * (star c * a) + b * (star c * star a) = ta • (b * star c) := by
        rw [← mul_add, ← mul_add, hta, mul_smul_comm, mul_one, mul_smul_comm]
      have hr2 : b * (star b * d) = nb • d := by
        rw [← mul_assoc, hnb, smul_mul_assoc, one_mul]
      rw [hl1]
      calc
        d * (a * a) + γ • (nb • d) + (b * (a * star c) + b * (star a * star c))
          = d * (a * a) + ta • (b * star c) + γ • (nb • d) := by rw [hl2]; abel
        _ = d * (a * a) + (b * (star c * a) + b * (star c * star a)) + γ • (b * (star b * d)) := by
            rw [hr1, hr2]
        _ = d * (a * a) + b * (star c * a) + (b * (star c * star a) + γ • (b * (star b * d))) := by
            abel
  have hL : IsLeftAlternative (Double R A γ) := ⟨hla⟩
  exact {
    left_alt := hla
    right_alt := (isLeftAlternative_iff_isRightAlternative_of_starMul.mp hL).right_alt
  }

end DoubleAlternative

namespace Tower

/-! ### 2. Low-step structural identifications (`t = 1, 2, 3`) -/

section LowStepEquivs

variable (R : Type*) [CommRing R]

/-- At step `t = 1`, `Tower R 1 γ` is ring-isomorphic to the Bourbaki quadratic algebra
`QuadraticAlgebra R (γ 0) 0`. -/
@[expose] def oneEquivQuadraticAlgebra (γ : Fin 1 → R) :
    Tower R 1 γ ≃+* QuadraticAlgebra R (γ 0) 0 where
  toFun x := ⟨zeroEquivBase R _ x.fst, zeroEquivBase R _ x.snd⟩
  invFun z := mkPair (mkZero z.re) (mkZero z.im)
  left_inv _ := by apply ext_succ <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by
    ext <;> simp [zeroEquivBase_map_star, zeroEquivBase_map_smul] <;> ring
  map_add' _ _ := by ext <;> simp

variable {R}

@[simp, grind =] theorem oneEquivQuadraticAlgebra_apply (γ : Fin 1 → R) (x : Tower R 1 γ) :
    oneEquivQuadraticAlgebra R γ x = ⟨zeroEquivBase R _ x.fst, zeroEquivBase R _ x.snd⟩ := rfl

@[simp, grind =] theorem oneEquivQuadraticAlgebra_symm_apply (γ : Fin 1 → R)
    (z : QuadraticAlgebra R (γ 0) 0) :
    (oneEquivQuadraticAlgebra R γ).symm z = mkPair (mkZero z.re) (mkZero z.im) := rfl

@[grind =] theorem oneEquivQuadraticAlgebra_map_star (γ : Fin 1 → R) (x : Tower R 1 γ) :
    oneEquivQuadraticAlgebra R γ (star x) = star (oneEquivQuadraticAlgebra R γ x) := by
  ext <;> simp [zeroEquivBase_map_star]

@[grind =] theorem oneEquivQuadraticAlgebra_map_smul (γ : Fin 1 → R) (r : R) (x : Tower R 1 γ) :
    oneEquivQuadraticAlgebra R γ (r • x) = r • oneEquivQuadraticAlgebra R γ x := by
  ext <;> simp [zeroEquivBase_map_smul]

@[grind =] theorem norm_oneEquivQuadraticAlgebra (γ : Fin 1 → R) (x : Tower R 1 γ) :
    (oneEquivQuadraticAlgebra R γ x).norm = cdNorm x := by
  have h0 : γ (Fin.last 0) = γ 0 := rfl
  simp only [oneEquivQuadraticAlgebra_apply, QuadraticAlgebra.norm_def, zero_mul, add_zero,
    cdNorm_succ_step, cdNorm_zero_step, h0]
  ring

@[grind =] theorem trace_oneEquivQuadraticAlgebra (γ : Fin 1 → R) (x : Tower R 1 γ) :
    (oneEquivQuadraticAlgebra R γ x).trace = cdTrace x := by
  simp [QuadraticAlgebra.trace_def, cdTrace_succ_step, cdTrace_zero_step]

variable (R)

/-- At step `t = 2`, `Tower R 2 γ` is ring-isomorphic to the generalized quaternion algebra
`ℍ[R,γ 0,0,γ 1]`. -/
@[expose] def twoEquivQuaternion (γ : Fin 2 → R) : Tower R 2 γ ≃+* ℍ[R,γ 0,0,γ 1] where
  toFun x := ⟨zeroEquivBase R _ x.fst.fst, zeroEquivBase R _ x.fst.snd,
    zeroEquivBase R _ x.snd.fst, zeroEquivBase R _ x.snd.snd⟩
  invFun q := mkPair (mkPair (mkZero q.re) (mkZero q.imI)) (mkPair (mkZero q.imJ) (mkZero q.imK))
  left_inv _ := by apply ext_succ <;> apply ext_succ <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by
    have h0 : (Fin.init γ) (Fin.last 0) = γ 0 := rfl
    have h1 : γ (Fin.last 1) = γ 1 := rfl
    ext <;> simp only [fst_mul, snd_mul, fst_add, snd_add, fst_smul, snd_smul, fst_star,
      snd_star, map_add, map_mul, map_neg, zeroEquivBase_map_star, zeroEquivBase_map_smul,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, h0, h1, zero_mul, add_zero] <;> ring
  map_add' _ _ := by ext <;> simp

variable {R}

@[simp, grind =] theorem twoEquivQuaternion_apply (γ : Fin 2 → R) (x : Tower R 2 γ) :
    twoEquivQuaternion R γ x =
      ⟨zeroEquivBase R _ x.fst.fst, zeroEquivBase R _ x.fst.snd,
        zeroEquivBase R _ x.snd.fst, zeroEquivBase R _ x.snd.snd⟩ := rfl

@[simp, grind =] theorem twoEquivQuaternion_symm_apply (γ : Fin 2 → R) (q : ℍ[R,γ 0,0,γ 1]) :
    (twoEquivQuaternion R γ).symm q =
      mkPair (mkPair (mkZero q.re) (mkZero q.imI)) (mkPair (mkZero q.imJ) (mkZero q.imK)) := rfl

@[grind =] theorem twoEquivQuaternion_map_star (γ : Fin 2 → R) (x : Tower R 2 γ) :
    twoEquivQuaternion R γ (star x) = star (twoEquivQuaternion R γ x) := by
  ext <;> simp [zeroEquivBase_map_star]

@[grind =] theorem twoEquivQuaternion_symm_map_star (γ : Fin 2 → R) (q : ℍ[R,γ 0,0,γ 1]) :
    (twoEquivQuaternion R γ).symm (star q) = star ((twoEquivQuaternion R γ).symm q) :=
  (twoEquivQuaternion R γ).injective (by
    rw [RingEquiv.apply_symm_apply, twoEquivQuaternion_map_star, RingEquiv.apply_symm_apply])

@[grind =] theorem twoEquivQuaternion_map_smul (γ : Fin 2 → R) (r : R) (x : Tower R 2 γ) :
    twoEquivQuaternion R γ (r • x) = r • twoEquivQuaternion R γ x := by
  ext <;> simp [zeroEquivBase_map_smul]

@[grind =] theorem twoEquivQuaternion_symm_map_smul (γ : Fin 2 → R) (r : R)
    (q : ℍ[R,γ 0,0,γ 1]) :
    (twoEquivQuaternion R γ).symm (r • q) = r • (twoEquivQuaternion R γ).symm q :=
  (twoEquivQuaternion R γ).injective (by
    rw [RingEquiv.apply_symm_apply, twoEquivQuaternion_map_smul, RingEquiv.apply_symm_apply])

@[grind =] theorem normForm_twoEquivQuaternion (γ : Fin 2 → R) (x : Tower R 2 γ) :
    QuaternionAlgebra.normForm (γ 0) 0 (γ 1) (twoEquivQuaternion R γ x) = cdNorm x := by
  have h0 : (Fin.init γ) (Fin.last 0) = γ 0 := rfl
  have h1 : γ (Fin.last 1) = γ 1 := rfl
  simp only [QuaternionAlgebra.normForm_apply_coordinates, twoEquivQuaternion_apply,
    zero_mul, add_zero, sub_zero, cdNorm_succ_step, cdNorm_zero_step, h0, h1]
  ring

@[grind =] theorem re_twoEquivQuaternion (γ : Fin 2 → R) (x : Tower R 2 γ) :
    2 * (twoEquivQuaternion R γ x).re = cdTrace x := by
  simp [cdTrace_succ_step, cdTrace_zero_step]

variable (R)

/-- At step `t = 3`, `Tower R 3 γ` is ring-isomorphic to the parameterized double
`Double R ℍ[R,γ 0,0,γ 1] (γ 2)` of the generalized quaternion algebra. -/
@[expose] def threeEquivDoubleQuat (γ : Fin 3 → R) :
    Tower R 3 γ ≃+* Double R ℍ[R,γ 0,0,γ 1] (γ 2) :=
  (succEquiv R γ).trans
    (Double.congr (twoEquivQuaternion R (Fin.init γ))
      (fun a ↦ twoEquivQuaternion_map_star (Fin.init γ) a)
      (fun r a ↦ twoEquivQuaternion_map_smul (Fin.init γ) r a)
      rfl)

variable {R}

@[grind =] theorem threeEquivDoubleQuat_map_star (γ : Fin 3 → R) (x : Tower R 3 γ) :
    threeEquivDoubleQuat R γ (star x) = star (threeEquivDoubleQuat R γ x) :=
  Double.ext (twoEquivQuaternion_map_star (Fin.init γ) x.fst)
    (map_neg (twoEquivQuaternion R (Fin.init γ)) x.snd)

@[grind =] theorem threeEquivDoubleQuat_map_smul (γ : Fin 3 → R) (r : R) (x : Tower R 3 γ) :
    threeEquivDoubleQuat R γ (r • x) = r • threeEquivDoubleQuat R γ x :=
  Double.ext (twoEquivQuaternion_map_smul (Fin.init γ) r x.fst)
    (twoEquivQuaternion_map_smul (Fin.init γ) r x.snd)

variable (R)

/-- At step `t = 3` with parameters `(-1, -1, -1)`, `Tower R 3 (fun _ ↦ -1)` is ring-isomorphic
to the Cayley–Dickson octonion double `TauCeti.CayleyDickson ℍ[R]`. -/
@[expose] def threeNegOneEquivCayleyDickson :
    Tower R 3 (fun _ ↦ (-1 : R)) ≃+* TauCeti.CayleyDickson ℍ[R] :=
  let e2 : Tower R 2 (Fin.init (fun _ : Fin 3 ↦ (-1 : R))) ≃+* ℍ[R] :=
    (twoEquivQuaternion R (Fin.init (fun _ : Fin 3 ↦ (-1 : R)))).trans
      { toFun := fun q ↦ ⟨q.re, q.imI, q.imJ, q.imK⟩
        invFun := fun q ↦ ⟨q.re, q.imI, q.imJ, q.imK⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun x y ↦ by
          have h0 : Fin.init (fun _ : Fin 3 ↦ (-1 : R)) 0 = -1 := rfl
          have h1 : Fin.init (fun _ : Fin 3 ↦ (-1 : R)) 1 = -1 := rfl
          ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, h0, h1]
        map_add' := fun _ _ ↦ rfl }
  ((succEquiv R (fun _ : Fin 3 ↦ (-1 : R))).trans
    (Double.congr e2
      (fun a ↦ by
        dsimp only [e2, RingEquiv.trans_apply]
        rw [twoEquivQuaternion_map_star]
        ext <;> simp)
      (fun r a ↦ by
        dsimp only [e2, RingEquiv.trans_apply]
        rw [twoEquivQuaternion_map_smul]
        ext <;> simp)
      rfl)).trans (Double.equivCayleyDickson R ℍ[R])

/-- Equivalence `ℍ[R,1,0,1] ≃+* ℍ[R,0,1,1]` over any commutative ring `R` in which `2` is
invertible. -/
@[expose] def quatOneZeroOneEquivZeroOneOne [Invertible (2 : R)] :
    ℍ[R,(1 : R),0,(1 : R)] ≃+* ℍ[R,(0 : R),(1 : R),(1 : R)] where
  toFun q := ⟨q.re - q.imI, 2 * q.imI, q.imJ - q.imK, 2 * q.imK⟩
  invFun q := ⟨q.re + ⅟2 * q.imI, ⅟2 * q.imI, q.imJ + ⅟2 * q.imK, ⅟2 * q.imK⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' _ _ := by
    ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring
  map_add' _ _ := by ext <;> simp <;> ring

theorem quatOneZeroOneEquivZeroOneOne_map_star [Invertible (2 : R)]
    (q : ℍ[R,(1 : R),0,(1 : R)]) :
    quatOneZeroOneEquivZeroOneOne R (star q) = star (quatOneZeroOneEquivZeroOneOne R q) := by
  ext <;> simp [quatOneZeroOneEquivZeroOneOne] <;> ring

theorem quatOneZeroOneEquivZeroOneOne_map_smul [Invertible (2 : R)] (r : R)
    (q : ℍ[R,(1 : R),0,(1 : R)]) :
    quatOneZeroOneEquivZeroOneOne R (r • q) = r • quatOneZeroOneEquivZeroOneOne R q := by
  ext <;> simp [quatOneZeroOneEquivZeroOneOne] <;> ring

/-- At step `t = 3` with `γ = ![1, 1, -1]` and `Invertible (2 : R)`, `Tower R 3 ![1, 1, -1]` is
ring-isomorphic to Zorn's split octonion algebra `TauCeti.Octonion R`. -/
@[expose] def threeEquivOctonion [Invertible (2 : R)] :
    Tower R 3 ![1, 1, (-1 : R)] ≃+* TauCeti.Octonion R :=
  let e21 : ℍ[R,Fin.init (![1, 1, (-1 : R)]) 0,0,Fin.init (![1, 1, (-1 : R)]) 1] ≃+*
      ℍ[R,(1 : R),0,(1 : R)] :=
    { toFun := fun q ↦ ⟨q.re, q.imI, q.imJ, q.imK⟩
      invFun := fun q ↦ ⟨q.re, q.imI, q.imJ, q.imK⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ by
        have h0 : Fin.init (![1, 1, (-1 : R)]) 0 = 1 := rfl
        have h1 : Fin.init (![1, 1, (-1 : R)]) 1 = 1 := rfl
        ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, h0, h1]
      map_add' := fun _ _ ↦ rfl }
  let e2 : Tower R 2 (Fin.init ![1, 1, (-1 : R)]) ≃+* ℍ[R,(0 : R),(1 : R),(1 : R)] :=
    ((twoEquivQuaternion R (Fin.init ![1, 1, (-1 : R)])).trans e21).trans
      (quatOneZeroOneEquivZeroOneOne R)
  ((succEquiv R ![1, 1, (-1 : R)]).trans
    (Double.congr e2
      (fun a ↦ by
        dsimp only [e2, RingEquiv.trans_apply]
        rw [twoEquivQuaternion_map_star]
        have hst : e21 (star (twoEquivQuaternion R _ a)) =
            star (e21 (twoEquivQuaternion R _ a)) := by
          ext <;> simp [e21]
        rw [hst, quatOneZeroOneEquivZeroOneOne_map_star])
      (fun r a ↦ by
        dsimp only [e2, RingEquiv.trans_apply]
        rw [twoEquivQuaternion_map_smul]
        have hsm : e21 (r • twoEquivQuaternion R _ a) =
            r • e21 (twoEquivQuaternion R _ a) := by
          ext <;> simp [e21]
        rw [hsm, quatOneZeroOneEquivZeroOneOne_map_smul])
      rfl)).trans ((Double.equivCayleyDickson R ℍ[R,0,1,1]).trans
        (TauCeti.Octonion.cayleyDicksonRingEquiv R))

end LowStepEquivs

/-! ### 3. The Cayley–Dickson algebraic ladder (`t ≤ 1`, `t = 2`, `t = 3`, `t ≥ 4`) -/

section AlgebraicLadder

variable {R : Type*} [CommRing R]

/-- At `t = 0`, `Tower R 0 γ` is commutative. -/
theorem mul_comm_zero (γ : Fin 0 → R) (x y : Tower R 0 γ) : x * y = y * x :=
  (zeroEquivBase R γ).injective (by rw [map_mul, map_mul, mul_comm])

/-- At `t = 0`, `Tower R 0 γ` is associative. -/
theorem mul_assoc_zero (γ : Fin 0 → R) (x y z : Tower R 0 γ) : x * y * z = x * (y * z) :=
  (zeroEquivBase R γ).injective (by rw [map_mul, map_mul, map_mul, map_mul, mul_assoc])

/-- At `t = 1`, `Tower R 1 γ` is commutative. -/
theorem mul_comm_one (γ : Fin 1 → R) (x y : Tower R 1 γ) : x * y = y * x :=
  (oneEquivQuadraticAlgebra R γ).injective (by rw [map_mul, map_mul, mul_comm])

/-- At `t = 1`, `Tower R 1 γ` is associative. -/
theorem mul_assoc_one (γ : Fin 1 → R) (x y z : Tower R 1 γ) : x * y * z = x * (y * z) :=
  (oneEquivQuadraticAlgebra R γ).injective (by rw [map_mul, map_mul, map_mul, map_mul, mul_assoc])

/-- For `t ≤ 1`, `Tower R t γ` is commutative. -/
theorem mul_comm_of_le_one {t : ℕ} (ht : t ≤ 1) (γ : Fin t → R) (x y : Tower R t γ) :
    x * y = y * x := by
  match t with
  | 0 => exact mul_comm_zero γ x y
  | 1 => exact mul_comm_one γ x y

/-- For `t ≤ 1`, `Tower R t γ` is associative. -/
theorem mul_assoc_of_le_one {t : ℕ} (ht : t ≤ 1) (γ : Fin t → R) (x y z : Tower R t γ) :
    x * y * z = x * (y * z) := by
  match t with
  | 0 => exact mul_assoc_zero γ x y z
  | 1 => exact mul_assoc_one γ x y z

/-- At `t = 2`, `Tower R 2 γ` is associative. -/
theorem mul_assoc_two (γ : Fin 2 → R) (x y z : Tower R 2 γ) : x * y * z = x * (y * z) :=
  (twoEquivQuaternion R γ).injective (by rw [map_mul, map_mul, map_mul, map_mul, mul_assoc])

/-- For `t ≤ 2`, `Tower R t γ` is associative. -/
theorem mul_assoc_of_le_two {t : ℕ} (ht : t ≤ 2) (γ : Fin t → R) (x y z : Tower R t γ) :
    x * y * z = x * (y * z) := by
  match t with
  | 0 => exact mul_assoc_zero γ x y z
  | 1 => exact mul_assoc_one γ x y z
  | 2 => exact mul_assoc_two γ x y z

/-- At `t = 2`, `Tower R 2 γ` is commutative if and only if `(2 : R) = 0`. -/
theorem forall_mul_comm_two_iff (γ : Fin 2 → R) :
    (∀ x y : Tower R 2 γ, x * y = y * x) ↔ (2 : R) = 0 := by
  have heq : (∀ x y : Tower R 2 γ, x * y = y * x) ↔
      (∀ x y : Double R (Tower R 1 (Fin.init γ)) (γ (Fin.last 1)), x * y = y * x) :=
    ⟨fun h x y ↦ by
      have h' := congrArg (succEquiv R γ) (h ((succEquiv R γ).symm x) ((succEquiv R γ).symm y))
      simpa only [map_mul, RingEquiv.apply_symm_apply] using h',
     fun h x y ↦ (succEquiv R γ).injective (by simpa only [map_mul] using h _ _)⟩
  rw [heq, Double.forall_mul_comm_iff]
  refine ⟨fun ⟨_, hstar⟩ ↦ ?_, fun h2 ↦ ⟨mul_comm_one _, fun a ↦ ?_⟩⟩
  · have h := congrArg snd (hstar (doublingUnit R (Fin.init γ)))
    rw [snd_star, snd_doublingUnit] at h
    have h1 := congrArg (zeroEquivBase R _) h
    rw [map_neg, map_one] at h1
    calc
      (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + -1 := congrArg (1 + ·) h1.symm
      _ = 0 := add_neg_cancel 1
  · apply ext_succ
    · apply (zeroEquivBase R _).injective
      rw [fst_star, zeroEquivBase_map_star]
    · have hneg (u : Tower R 0 (Fin.init (Fin.init γ))) : -u = u := by
        apply (zeroEquivBase R (Fin.init (Fin.init γ))).injective
        rw [map_neg]
        calc
          -(zeroEquivBase R (Fin.init (Fin.init γ)) u) =
              zeroEquivBase R (Fin.init (Fin.init γ)) u -
                2 * zeroEquivBase R (Fin.init (Fin.init γ)) u := by ring
          _ = zeroEquivBase R (Fin.init (Fin.init γ)) u := by rw [h2, zero_mul, sub_zero]
      rw [snd_star, hneg]

/-- For `t ≥ 2` over any commutative ring `R` with `(2 : R) ≠ 0`, `Tower R t γ` is
noncommutative. -/
theorem not_forall_mul_comm_of_two_le {t : ℕ} (ht : 2 ≤ t) (h2 : (2 : R) ≠ 0) (γ : Fin t → R) :
    ¬ (∀ x y : Tower R t γ, x * y = y * x) := by
  intro hcomm
  exact h2 ((forall_mul_comm_two_iff (fun i : Fin 2 ↦ γ (Fin.castLE ht i))).mp
    fun a b ↦ embedLe_injective ht γ (by rw [map_mul, map_mul, hcomm]))

/-- At `t = 3`, `Tower R 3 γ` is associative if and only if `(2 : R) = 0`. -/
theorem forall_mul_assoc_three_iff (γ : Fin 3 → R) :
    (∀ x y z : Tower R 3 γ, x * y * z = x * (y * z)) ↔ (2 : R) = 0 := by
  refine ⟨fun hassoc ↦ (forall_mul_comm_two_iff (Fin.init γ)).mp fun a b ↦ ?_,
    fun h2 x y z ↦ ?_⟩
  · have h := hassoc (inl R γ a) (inl R γ b) (doublingUnit R γ)
    rw [← map_mul, inl_mul_doublingUnit, inl_mul_doublingUnit, inl_mul_inr] at h
    exact inr_injective γ h
  · apply (succEquiv R γ).injective
    simp only [map_mul]
    exact (Double.forall_mul_assoc_iff (R := R) (A := Tower R 2 (Fin.init γ))
      (γ := γ (Fin.last 2))).mpr ⟨(forall_mul_comm_two_iff _).mpr h2, mul_assoc_two _⟩ _ _ _

/-- For `t ≥ 3` over any commutative ring `R` with `(2 : R) ≠ 0`, `Tower R t γ` is
nonassociative. -/
theorem not_forall_mul_assoc_of_three_le {t : ℕ} (ht : 3 ≤ t) (h2 : (2 : R) ≠ 0) (γ : Fin t → R) :
    ¬ (∀ x y z : Tower R t γ, x * y * z = x * (y * z)) := by
  intro hassoc
  exact h2 ((forall_mul_assoc_three_iff (fun i : Fin 3 ↦ γ (Fin.castLE ht i))).mp
    fun a b c ↦ embedLe_injective ht γ (by simp only [map_mul, hassoc]))

/-- Every generalized octonion algebra `Tower R 3 γ` over an arbitrary commutative ring `R` is
alternative. -/
instance instIsAlternativeThree (γ : Fin 3 → R) : IsAlternative (Tower R 3 γ) :=
  (threeEquivDoubleQuat R γ).toMulEquiv.isAlternative_iff.mpr (double_isAlternative_of_ring (γ 2))

private lemma normForm_quat_double_mul (g0 g1 g2 : R) (a b c d : ℍ[R,g0,0,g1]) :
    let x1 := a * c + g2 • (star d * b)
    let x2 := d * a + b * star c
    (x1 * star x1).re - g2 * (x2 * star x2).re =
      ((a * star a).re - g2 * (b * star b).re) * ((c * star c).re - g2 * (d * star d).re) := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
    QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
    QuaternionAlgebra.imK_star, smul_eq_mul, zero_mul, add_zero]
  ring

/-- Norm multiplicativity `cdNorm (x * y) = cdNorm x * cdNorm y` at `t = 3` over any commutative
ring `R` and arbitrary parameters `γ : Fin 3 → R`. -/
theorem cdNorm_mul_three (γ : Fin 3 → R) (x y : Tower R 3 γ) :
    cdNorm (x * y) = cdNorm x * cdNorm y := by
  have hnorm : ∀ z : Tower R 3 γ,
      cdNorm z = ((threeEquivDoubleQuat R γ z).fst * star (threeEquivDoubleQuat R γ z).fst).re -
        γ 2 * ((threeEquivDoubleQuat R γ z).snd * star (threeEquivDoubleQuat R γ z).snd).re := by
    intro z
    rw [cdNorm_succ_step, ← normForm_twoEquivQuaternion, ← normForm_twoEquivQuaternion,
      QuaternionAlgebra.normForm_apply, QuaternionAlgebra.normForm_apply]
    rfl
  rw [hnorm (x * y), hnorm x, hnorm y, map_mul]
  exact normForm_quat_double_mul (γ 0) (γ 1) (γ 2)
    (threeEquivDoubleQuat R γ x).fst (threeEquivDoubleQuat R γ x).snd
    (threeEquivDoubleQuat R γ y).fst (threeEquivDoubleQuat R γ y).snd

/-- For every `t ≤ 3`, `Tower R t γ` is alternative. -/
theorem isAlternative_of_le_three {t : ℕ} (ht : t ≤ 3) (γ : Fin t → R) :
    IsAlternative (Tower R t γ) := by
  match t with
  | 0 => exact { left_alt := fun x y ↦ mul_assoc_zero γ x x y,
                 right_alt := fun x y ↦ mul_assoc_zero γ x y y }
  | 1 => exact { left_alt := fun x y ↦ mul_assoc_one γ x x y,
                 right_alt := fun x y ↦ mul_assoc_one γ x y y }
  | 2 => exact { left_alt := fun x y ↦ mul_assoc_two γ x x y,
                 right_alt := fun x y ↦ mul_assoc_two γ x y y }
  | 3 => exact instIsAlternativeThree γ

/-- **Composition property for `t ≤ 3`**: for any commutative ring `R`, `t ≤ 3`, and
`γ : Fin t → R`, `cdNorm (x * y) = cdNorm x * cdNorm y` for all `x, y : Tower R t γ`. -/
theorem cdNorm_mul_of_le_three {t : ℕ} (ht : t ≤ 3) (γ : Fin t → R) (x y : Tower R t γ) :
    cdNorm (x * y) = cdNorm x * cdNorm y := by
  match t with
  | 0 => simp only [cdNorm_zero_step, map_mul]; ring
  | 1 =>
    rw [← norm_oneEquivQuadraticAlgebra, ← norm_oneEquivQuadraticAlgebra,
      ← norm_oneEquivQuadraticAlgebra, map_mul, map_mul]
  | 2 =>
    rw [← normForm_twoEquivQuaternion, ← normForm_twoEquivQuaternion,
      ← normForm_twoEquivQuaternion, map_mul, QuaternionAlgebra.normForm_mul]
  | 3 => exact cdNorm_mul_three γ x y

/-- Over any field `K` and `t ≤ 3`, `Tower K t γ` is a division algebra if and only if every
nonzero element has nonzero norm `cdNorm x ≠ 0`. -/
theorem isDivisionRing_of_le_three_iff_forall_cdNorm_ne_zero {K : Type*} [Field K] {t : ℕ}
    (ht : t ≤ 3) (γ : Fin t → K) :
    NonAssocRing.IsDivisionRing (Tower K t γ) ↔ ∀ x : Tower K t γ, x ≠ 0 → cdNorm x ≠ 0 := by
  rw [isDivisionRing_iff_noZeroDivisors]
  refine ⟨fun hnz x hx hn ↦ ?_, fun hani ↦ ⟨fun {x y} hxy ↦ ?_⟩⟩
  · have hmul : x * star x = 0 := by rw [self_mul_star_eq_cdNorm, hn, zero_smul]
    rcases hnz.eq_zero_or_eq_zero_of_mul_eq_zero hmul with h | h
    · exact hx h
    · exact hx (star_involutive x ▸ h.symm ▸ star_zero (Tower K t γ))
  · by_contra! hne
    have hnx : cdNorm x ≠ 0 := hani x hne.1
    have hny : cdNorm y ≠ 0 := hani y hne.2
    have h0 : cdNorm x * cdNorm y = 0 := by
      rw [← cdNorm_mul_of_le_three ht γ x y, hxy, cdNorm_zero]
    exact mul_ne_zero hnx hny h0

/-- Over any field `K` and `t ≤ 3`, a nonzero element `x : Tower K t γ` is a zero divisor if and
only if `cdNorm x = 0`. -/
theorem exists_mul_eq_zero_of_le_three_iff_cdNorm_eq_zero {K : Type*} [Field K] {t : ℕ}
    (ht : t ≤ 3) (γ : Fin t → K) {x : Tower K t γ} (hx : x ≠ 0) :
    (∃ y : Tower K t γ, y ≠ 0 ∧ x * y = 0) ↔ cdNorm x = 0 := by
  have hAlt : IsAlternative (Tower K t γ) := isAlternative_of_le_three ht γ
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hn ↦ ⟨star x, ?_, ?_⟩⟩
  · by_contra hn
    have hstar : star x = cdTrace x • (1 : Tower K t γ) - x :=
      eq_sub_of_add_eq' (self_add_star_eq_cdTrace x)
    have hstar_self : star x * x = cdTrace x • x - x * x := by
      rw [hstar, sub_mul, smul_mul_assoc, one_mul]
    have hassoc : star x * (x * y) = (star x * x) * y := by
      calc
        star x * (x * y) = (cdTrace x • (1 : Tower K t γ) - x) * (x * y) := by rw [hstar]
        _ = cdTrace x • (x * y) - x * (x * y) := by rw [sub_mul, smul_mul_assoc, one_mul]
        _ = cdTrace x • (x * y) - (x * x) * y := by rw [hAlt.left_alt]
        _ = (cdTrace x • x - x * x) * y := by rw [sub_mul, smul_mul_assoc]
        _ = (star x * x) * y := by rw [hstar_self]
    have hzero : cdNorm x • y = 0 := by
      calc
        cdNorm x • y = (cdNorm x • (1 : Tower K t γ)) * y := by rw [smul_mul_assoc, one_mul]
        _ = (star x * x) * y := by rw [← star_mul_self_eq_cdNorm]
        _ = star x * (x * y) := hassoc.symm
        _ = 0 := by rw [hxy, mul_zero]
    exact hy ((smul_eq_zero.mp hzero).resolve_left hn)
  · intro hst
    exact hx (by simpa using congrArg star hst)
  · rw [self_mul_star_eq_cdNorm, hn, zero_smul]

section StepFourAndAbove

private lemma inl_mul_inl {t : ℕ} (δ : Fin (t + 1) → R) (a b : Tower R t (Fin.init δ)) :
    inl R δ a * inl R δ b = inl R δ (a * b) :=
  (map_mul (inl R δ) a b).symm

private lemma cdNorm_inl_add_inr {t : ℕ} (γ : Fin (t + 1) → R) (a b : Tower R t (Fin.init γ)) :
    cdNorm (inl R γ a + inr R γ b) = cdNorm a - γ (Fin.last t) * cdNorm b := by
  rw [cdNorm_succ_step, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]

private lemma cdNorm_inl_sub_inr {t : ℕ} (γ : Fin (t + 1) → R) (a b : Tower R t (Fin.init γ)) :
    cdNorm (inl R γ a - inr R γ b) = cdNorm a - γ (Fin.last t) * cdNorm b := by
  rw [sub_eq_add_neg, ← map_neg (inr R γ), cdNorm_inl_add_inr, Tower.cdNorm_neg]

private lemma basis4_eq_1 (γ : Fin 4 → R) :
    basis R γ 1 = inl R γ (inl R _ (inl R _ (inr R _ 1))) := by
  rw [basis_apply_lt γ (by decide), basis_apply_lt _ (by decide),
    basis_apply_lt _ (by decide), basis_apply_ge _ (by decide), basis_zero_step]

private lemma basis4_eq_2 (γ : Fin 4 → R) :
    basis R γ 2 = inl R γ (inl R _ (inr R _ (inl R _ 1))) := by
  rw [basis_apply_lt γ (by decide), basis_apply_lt _ (by decide),
    basis_apply_ge _ (by decide), basis_apply_lt _ (by decide), basis_zero_step]

private lemma basis4_eq_3 (γ : Fin 4 → R) :
    basis R γ 3 = inl R γ (inl R _ (inr R _ (inr R _ 1))) := by
  rw [basis_apply_lt γ (by decide), basis_apply_lt _ (by decide),
    basis_apply_ge _ (by decide), basis_apply_ge _ (by decide), basis_zero_step]

private lemma basis4_eq_4 (γ : Fin 4 → R) :
    basis R γ 4 = inl R γ (inr R _ (inl R _ (inl R _ 1))) := by
  rw [basis_apply_lt γ (by decide), basis_apply_ge _ (by decide),
    basis_apply_lt _ (by decide), basis_apply_lt _ (by decide), basis_zero_step]

private lemma basis4_eq_6 (γ : Fin 4 → R) :
    basis R γ 6 = inl R γ (inr R _ (inr R _ (inl R _ 1))) := by
  rw [basis_apply_lt γ (by decide), basis_apply_ge _ (by decide),
    basis_apply_ge _ (by decide), basis_apply_lt _ (by decide), basis_zero_step]

private lemma basis4_eq_10 (γ : Fin 4 → R) :
    basis R γ 10 = inr R γ (inl R _ (inr R _ (inl R _ 1))) := by
  rw [basis_apply_ge γ (by decide), basis_apply_lt _ (by decide),
    basis_apply_ge _ (by decide), basis_apply_lt _ (by decide), basis_zero_step]

private lemma basis4_eq_12 (γ : Fin 4 → R) :
    basis R γ 12 = inr R γ (inr R _ (inl R _ (inl R _ 1))) := by
  rw [basis_apply_ge γ (by decide), basis_apply_ge _ (by decide),
    basis_apply_lt _ (by decide), basis_apply_lt _ (by decide), basis_zero_step]

private lemma basis4_eq_13 (γ : Fin 4 → R) :
    basis R γ 13 = inr R γ (inr R _ (inl R _ (inr R _ 1))) := by
  rw [basis_apply_ge γ (by decide), basis_apply_ge _ (by decide),
    basis_apply_lt _ (by decide), basis_apply_ge _ (by decide), basis_zero_step]

private lemma basis4_eq_14 (γ : Fin 4 → R) :
    basis R γ 14 = inr R γ (inr R _ (inr R _ (inl R _ 1))) := by
  rw [basis_apply_ge γ (by decide), basis_apply_ge _ (by decide),
    basis_apply_ge _ (by decide), basis_apply_lt _ (by decide), basis_zero_step]

private lemma basis4_eq_15 (γ : Fin 4 → R) :
    basis R γ 15 = inr R γ (inr R _ (inr R _ (inr R _ 1))) := by
  rw [basis_apply_ge γ (by decide), basis_apply_ge _ (by decide),
    basis_apply_ge _ (by decide), basis_apply_ge _ (by decide), basis_zero_step]

private lemma four_non_alt_witness (γ : Fin 4 → R) :
    ((basis R γ 1 + basis R γ 10) * (basis R γ 1 + basis R γ 10)) * basis R γ 4 -
      (basis R γ 1 + basis R γ 10) * ((basis R γ 1 + basis R γ 10) * basis R γ 4) =
      (2 : R) • basis R γ 15 := by
  have h0 : (Fin.init (Fin.init (Fin.init γ))) (Fin.last 0) = γ 0 := rfl
  have h1 : (Fin.init (Fin.init γ)) (Fin.last 1) = γ 1 := rfl
  have h3 : γ (Fin.last 3) = γ 3 := rfl
  rw [basis4_eq_1, basis4_eq_10, basis4_eq_4, basis4_eq_15]
  simp only [add_mul, mul_add, inl_mul_inl, inl_mul_inr, inr_mul_inl, inr_mul_inr,
    star_inl, star_inr, star_one, map_neg, inl_smul, inr_smul, smul_mul_assoc,
    neg_mul, mul_neg, mul_one, neg_neg, h0, h1, h3]
  module

private lemma four_non_comp_witness (γ : Fin 4 → R) :
    cdNorm ((basis R γ 1 + basis R γ 14) * (basis R γ 2 + basis R γ 13)) -
      cdNorm (basis R γ 1 + basis R γ 14) * cdNorm (basis R γ 2 + basis R γ 13) =
      -(4 * γ 0 * γ 1 * γ 2 * γ 3) := by
  have h0 : (Fin.init (Fin.init (Fin.init γ))) (Fin.last 0) = γ 0 := rfl
  have h1 : (Fin.init (Fin.init γ)) (Fin.last 1) = γ 1 := rfl
  have h2 : (Fin.init γ) (Fin.last 2) = γ 2 := rfl
  have h3 : γ (Fin.last 3) = γ 3 := rfl
  have hxy : (basis R γ 1 + basis R γ 14) * (basis R γ 2 + basis R γ 13) =
      (1 - γ 3 * γ 2) • basis R γ 3 + (γ 1 - γ 0) • basis R γ 12 := by
    rw [basis4_eq_1, basis4_eq_14, basis4_eq_2, basis4_eq_13, basis4_eq_3, basis4_eq_12]
    simp only [add_mul, mul_add, inl_mul_inl, inl_mul_inr, inr_mul_inl, inr_mul_inr,
      star_inl, star_inr, star_one, map_neg, inl_smul, inr_smul, neg_mul, mul_neg, mul_one,
      neg_neg, h0, h1, h2, h3]
    module
  have hnx : cdNorm (basis R γ 1 + basis R γ 14) = -γ 0 - γ 1 * γ 2 * γ 3 := by
    rw [basis4_eq_1, basis4_eq_14, cdNorm_inl_add_inr]
    simp only [cdNorm_inl, cdNorm_inr, cdNorm_one, h0, h1, h2, h3]
    ring
  have hny : cdNorm (basis R γ 2 + basis R γ 13) = -γ 1 - γ 0 * γ 2 * γ 3 := by
    rw [basis4_eq_2, basis4_eq_13, cdNorm_inl_add_inr]
    simp only [cdNorm_inl, cdNorm_inr, cdNorm_one, h0, h1, h2, h3]
    ring
  have hnxy : cdNorm ((basis R γ 1 + basis R γ 14) * (basis R γ 2 + basis R γ 13)) =
      (1 - γ 3 * γ 2) ^ 2 * (γ 0 * γ 1) + γ 2 * γ 3 * (γ 1 - γ 0) ^ 2 := by
    rw [hxy, basis4_eq_3, basis4_eq_12, ← inl_smul, ← inr_smul, cdNorm_inl_add_inr,
      cdNorm_smul, cdNorm_smul]
    simp only [cdNorm_inl, cdNorm_inr, cdNorm_one, h0, h1, h2, h3]
    ring
  rw [hnx, hny, hnxy]
  ring

/-- At `t = 4`, over any commutative ring `R` with `(2 : R) ≠ 0`, `Tower R 4 γ` fails left
alternativity for **every** parameter tuple `γ : Fin 4 → R`. -/
theorem not_isLeftAlternative_four (h2 : (2 : R) ≠ 0) (γ : Fin 4 → R) :
    ¬ IsLeftAlternative (Tower R 4 γ) := by
  intro h
  have hdiff := four_non_alt_witness (R := R) γ
  rw [h.left_alt, sub_self] at hdiff
  have hr := congrArg (fun z ↦ (basis R γ).repr z 15) hdiff.symm
  rw [(basis R γ).repr.map_zero, zero_apply, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hr
  exact h2 hr

/-- For every `t ≥ 4` and any commutative ring `R` with `(2 : R) ≠ 0`, `Tower R t γ` fails left
alternativity. -/
theorem not_isLeftAlternative_of_four_le {t : ℕ} (ht : 4 ≤ t) (h2 : (2 : R) ≠ 0)
    (γ : Fin t → R) : ¬ IsLeftAlternative (Tower R t γ) := by
  intro h
  apply not_isLeftAlternative_four h2 (fun i : Fin 4 ↦ γ (Fin.castLE ht i))
  exact ⟨fun a b ↦ embedLe_injective ht γ (by simp only [map_mul, h.left_alt])⟩

/-- For every `t ≥ 4` and any commutative ring `R` with `(2 : R) ≠ 0`, `Tower R t γ` fails right
alternativity. -/
theorem not_isRightAlternative_of_four_le {t : ℕ} (ht : 4 ≤ t) (h2 : (2 : R) ≠ 0)
    (γ : Fin t → R) : ¬ IsRightAlternative (Tower R t γ) := by
  intro h
  have hL : IsLeftAlternative (Tower R t γ) :=
    isLeftAlternative_iff_isRightAlternative_of_starMul.mpr h
  exact not_isLeftAlternative_of_four_le ht h2 γ hL

/-- For every `t ≥ 4` and any commutative ring `R` with `(2 : R) ≠ 0`, `Tower R t γ` is not
alternative. -/
theorem not_isAlternative_of_four_le {t : ℕ} (ht : 4 ≤ t) (h2 : (2 : R) ≠ 0)
    (γ : Fin t → R) : ¬ IsAlternative (Tower R t γ) :=
  fun h ↦ not_isLeftAlternative_of_four_le ht h2 γ h.toIsLeftAlternative

/-- **Failure of composition for `t ≥ 4`**: whenever `4 * γ 0 * γ 1 * γ 2 * γ 3 ≠ 0` in `R` (in
particular over any field of characteristic `≠ 2` with nonzero parameters), `Tower R t γ` is not a
composition algebra. -/
theorem exists_cdNorm_mul_ne_of_four_le {t : ℕ} (ht : 4 ≤ t) {γ : Fin t → R}
    (hγ : 4 * γ ⟨0, by omega⟩ * γ ⟨1, by omega⟩ * γ ⟨2, by omega⟩ * γ ⟨3, by omega⟩ ≠ 0) :
    ∃ x y : Tower R t γ, cdNorm (x * y) ≠ cdNorm x * cdNorm y := by
  let γ4 : Fin 4 → R := fun i ↦ γ (Fin.castLE ht i)
  refine ⟨embedLe R ht γ (basis R γ4 1 + basis R γ4 14),
    embedLe R ht γ (basis R γ4 2 + basis R γ4 13), ?_⟩
  rw [← map_mul, cdNorm_embedLe, cdNorm_embedLe, cdNorm_embedLe]
  have hdiff := four_non_comp_witness (R := R) γ4
  intro heq
  rw [heq, sub_self] at hdiff
  exact hγ (neg_eq_zero.mp hdiff.symm)

/-- **Classical sedenion zero-divisor identity** at `t = 4` with `γ_k = -1`:
`(e_3 + e_{10}) * (e_6 - e_{15}) = 0`, where both factors have `cdNorm = 2` and are nonzero
whenever `Nontrivial R`. -/
theorem sedenion_zeroDivisor_mul_eq_zero {γ : Fin 4 → R} (hγ : ∀ k : Fin 4, γ k = -1) :
    (basis R γ 3 + basis R γ 10) * (basis R γ 6 - basis R γ 15) = 0 ∧
      cdNorm (basis R γ 3 + basis R γ 10) = 2 ∧
      cdNorm (basis R γ 6 - basis R γ 15) = 2 := by
  have h0 : (Fin.init (Fin.init (Fin.init γ))) (Fin.last 0) = -1 := hγ 0
  have h1 : (Fin.init (Fin.init γ)) (Fin.last 1) = -1 := hγ 1
  have h2 : (Fin.init γ) (Fin.last 2) = -1 := hγ 2
  have h3 : γ (Fin.last 3) = -1 := hγ 3
  refine ⟨?_, ?_, ?_⟩
  · rw [basis4_eq_3, basis4_eq_10, basis4_eq_6, basis4_eq_15, sub_eq_add_neg]
    simp only [add_mul, mul_add, mul_neg, neg_mul, inl_mul_inl, inl_mul_inr, inr_mul_inl,
      inr_mul_inr, star_inl, star_inr, star_one, map_neg, inl_smul, inr_smul, mul_one, neg_neg,
      h0, h1, h3]
    module
  · rw [basis4_eq_3, basis4_eq_10, cdNorm_inl_add_inr]
    simp only [cdNorm_inl, cdNorm_inr, cdNorm_one, h0, h1, h3]
    ring
  · rw [basis4_eq_6, basis4_eq_15, cdNorm_inl_sub_inr]
    simp only [cdNorm_inl, cdNorm_inr, cdNorm_one, h0, h1, h2, h3]
    ring

/-- For `t ≥ 4` with `γ_k = -1` over any nontrivial commutative ring `R`, `Tower R t γ` contains
nonzero zero divisors and thus fails `NoZeroDivisors`. -/
theorem not_noZeroDivisors_neg_one_of_four_le [Nontrivial R] {t : ℕ} (ht : 4 ≤ t)
    {γ : Fin t → R} (hγ : ∀ k : Fin t, γ k = -1) : ¬ NoZeroDivisors (Tower R t γ) := by
  intro hnz
  let γ4 : Fin 4 → R := fun i ↦ γ (Fin.castLE ht i)
  have hγ4 : ∀ k : Fin 4, γ4 k = -1 := fun k ↦ hγ (Fin.castLE ht k)
  obtain ⟨hmul, _, _⟩ := sedenion_zeroDivisor_mul_eq_zero (R := R) hγ4
  have hmul' : embedLe R ht γ (basis R γ4 3 + basis R γ4 10) *
      embedLe R ht γ (basis R γ4 6 - basis R γ4 15) = 0 := by
    rw [← map_mul, hmul, map_zero]
  rcases hnz.eq_zero_or_eq_zero_of_mul_eq_zero hmul' with ha | hb
  · have ha0 := embedLe_injective ht γ (ha.trans (map_zero _).symm)
    have hr := congrArg (fun z ↦ (basis R γ4).repr z 3) ha0
    simp [(by decide : (3 : Fin 16) ≠ 10)] at hr
  · have hb0 := embedLe_injective ht γ (hb.trans (map_zero _).symm)
    have hr := congrArg (fun z ↦ (basis R γ4).repr z 6) hb0
    simp [(by decide : (6 : Fin 16) ≠ 15)] at hr

/-- For `t ≥ 4` with `γ_k = -1` over any field `K`, `Tower K t γ` is not a division algebra. -/
theorem not_isDivisionRing_neg_one_of_four_le (K : Type*) [Field K] {t : ℕ} (ht : 4 ≤ t)
    {γ : Fin t → K} (hγ : ∀ k : Fin t, γ k = -1) : ¬ NonAssocRing.IsDivisionRing (Tower K t γ) := by
  rw [isDivisionRing_iff_noZeroDivisors]
  exact not_noZeroDivisors_neg_one_of_four_le ht hγ

end StepFourAndAbove

section RealDivisionForms

/-- Over `ℝ`, whenever `γ_k = -1` for all `k`, every `x : Tower ℝ t γ` has nonnegative norm
`0 ≤ cdNorm x`. -/
theorem cdNorm_nonneg_real_of_neg_one {t : ℕ} {γ : Fin t → ℝ} (hγ : ∀ k : Fin t, γ k = -1)
    (x : Tower ℝ t γ) : 0 ≤ cdNorm x := by
  rw [cdNorm_eq_sum_sq_of_neg_one hγ]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Over `ℝ`, whenever `γ_k = -1` for all `k`, `cdNorm x = 0 ↔ x = 0` for every `t`. -/
theorem cdNorm_eq_zero_real_iff {t : ℕ} {γ : Fin t → ℝ} (hγ : ∀ k : Fin t, γ k = -1)
    (x : Tower ℝ t γ) : cdNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, cdNorm_zero]⟩
  rw [cdNorm_eq_sum_sq_of_neg_one hγ,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ((basis ℝ γ).repr x i))] at h
  rw [← (basis ℝ γ).sum_repr x]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : ((basis ℝ γ).repr x i) = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  rw [hi, zero_smul]

/-- Every nonzero element of `Tower ℝ t γ` (with `γ_k = -1`) is two-sided invertible in arbitrary
dimension `t`. -/
theorem exists_isTwoSidedInverse_real_of_neg_one {t : ℕ} {γ : Fin t → ℝ}
    (hγ : ∀ k : Fin t, γ k = -1) {x : Tower ℝ t γ} (hx : x ≠ 0) :
    ∃ y : Tower ℝ t γ, NonAssocRing.IsTwoSidedInverse x y :=
  exists_isTwoSidedInverse_of_cdNorm_ne_zero (mt (cdNorm_eq_zero_real_iff hγ x).mp hx)

/-- **Real division forms**: for `t ≤ 3` (in particular `ℝ`, `ℂ`, `ℍ[ℝ]`, `𝕆`),
`Tower ℝ t (fun _ ↦ -1)` is a division algebra. -/
theorem isDivisionRing_real_of_le_three {t : ℕ} (ht : t ≤ 3) {γ : Fin t → ℝ}
    (hγ : ∀ k : Fin t, γ k = -1) : NonAssocRing.IsDivisionRing (Tower ℝ t γ) :=
  (isDivisionRing_of_le_three_iff_forall_cdNorm_ne_zero ht γ).mpr
    fun x hx ↦ mt (cdNorm_eq_zero_real_iff hγ x).mp hx

end RealDivisionForms

end AlgebraicLadder

end Tower

/-! ### 4. Splitting over finite fields and rational prime quaternions -/

section FiniteFieldSplitting

open Polynomial

/-- Over any finite field `F` in which `2` is invertible, for `a ≠ 0` and any `b : F`, the binary
quadratic equation `b = x ^ 2 - a * y ^ 2` admits a solution `(x, y) ∈ F × F`. -/
theorem FiniteField.exists_eq_sq_sub_mul_sq {F : Type*} [Field F] [Finite F] [Invertible (2 : F)]
    {a : F} (ha : a ≠ 0) (b : F) : ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F ≠ 2 := by
    intro h2
    have h2z : (2 : F) = 0 := by
      simpa using (CharP.cast_eq_zero_iff F (ringChar F) 2).mpr (by rw [h2])
    have h10 : (1 : F) = 0 := by
      calc (1 : F) = ⅟(2 : F) * 2 := (invOf_mul_self (2 : F)).symm
        _ = ⅟(2 : F) * 0 := congrArg (⅟(2 : F) * ·) h2z
        _ = 0 := mul_zero _
    exact one_ne_zero h10
  have hcard : Fintype.card F % 2 = 1 := _root_.FiniteField.odd_card_of_char_ne_two hchar
  have hf : (X ^ 2 : F[X]).degree = 2 := Polynomial.degree_X_pow 2
  have hg : (C (-a) * X ^ 2 - C b : F[X]).degree = 2 := by
    have _hna : (-a : F) ≠ 0 := neg_ne_zero.mpr ha
    compute_degree!
  obtain ⟨x, y, hxy⟩ := _root_.FiniteField.exists_root_sum_quadratic hf hg hcard
  refine ⟨x, y, ?_⟩
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hxy
  linear_combination -hxy

/-- Over any finite field `F` in which `2` is invertible, every quaternion algebra `ℍ[F,a,b]` with
`a, b ∈ Fˣ` splits as `Matrix (Fin 2) (Fin 2) F`. -/
theorem QuaternionAlgebra.nonempty_algEquiv_matrix_of_finiteField {F : Type*} [Field F]
    [Finite F] [Invertible (2 : F)] (a b : Fˣ) :
    Nonempty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :=
  (_root_.TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq a b).mpr
    (FiniteField.exists_eq_sq_sub_mul_sq a.ne_zero b)

namespace Tower

/-- Over any finite field `F` with `[Invertible (2 : F)]`, for every `t ≥ 2` and any parameter
tuple `γ : Fin t → F` with `γ 0 ≠ 0` and `γ 1 ≠ 0`, `Tower F t γ` contains a nonzero element of
norm `0`. -/
theorem exists_ne_zero_cdNorm_eq_zero_of_finiteField_of_two_le {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] {t : ℕ} (ht : 2 ≤ t) {γ : Fin t → F}
    (h0 : γ ⟨0, by omega⟩ ≠ 0) (h1 : γ ⟨1, by omega⟩ ≠ 0) :
    ∃ x : Tower F t γ, x ≠ 0 ∧ cdNorm x = 0 := by
  let γ2 : Fin 2 → F := fun i ↦ γ (Fin.castLE ht i)
  let a : Fˣ := Units.mk0 (γ2 0) h0
  let b : Fˣ := Units.mk0 (γ2 1) h1
  obtain ⟨e⟩ := QuaternionAlgebra.nonempty_algEquiv_matrix_of_finiteField a b
  let eR : ℍ[F,γ2 0,0,γ2 1] ≃+* Matrix (Fin 2) (Fin 2) F := e.toRingEquiv
  let m : Matrix (Fin 2) (Fin 2) F := Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F)
  have hm0 : m ≠ 0 := fun h ↦ by
    have h0 := congrFun₂ h (0 : Fin 2) (0 : Fin 2)
    simp [m] at h0
  let q : ℍ[F,γ2 0,0,γ2 1] := eR.symm m
  have hq0 : q ≠ 0 := fun h ↦ hm0 (by
    rw [← eR.apply_symm_apply m]
    change eR q = 0
    rw [h, map_zero])
  have hq_not_unit : ¬ IsUnit q := by
    intro hu
    have huM : IsUnit (eR q) := hu.map eR
    have heq : eR q = m := eR.apply_symm_apply m
    rw [heq] at huM
    have hdet : IsUnit m.det := (Matrix.isUnit_iff_isUnit_det m).mp huM
    have hdet0 : m.det = 0 := by simp [m, Matrix.det_fin_two]
    rw [hdet0] at hdet
    exact not_isUnit_zero hdet
  have hq_norm : _root_.QuaternionAlgebra.normForm (γ2 0) 0 (γ2 1) q = 0 := by
    by_contra hnz
    exact hq_not_unit
      ((_root_.QuaternionAlgebra.isUnit_iff_normForm_isUnit (γ2 0) 0 (γ2 1) q).mpr (Ne.isUnit hnz))
  let x2 : Tower F 2 γ2 := (twoEquivQuaternion F γ2).symm q
  have hx2_0 : x2 ≠ 0 := fun h ↦ hq0 (by
    rw [← (twoEquivQuaternion F γ2).apply_symm_apply q]
    change twoEquivQuaternion F γ2 x2 = 0
    rw [h, map_zero])
  have hx2_n : cdNorm x2 = 0 := by
    rw [← normForm_twoEquivQuaternion, RingEquiv.apply_symm_apply, hq_norm]
  refine ⟨embedLe F ht γ x2, ?_, ?_⟩
  · intro h
    exact hx2_0 (embedLe_injective ht γ (h.trans (map_zero _).symm))
  · rw [cdNorm_embedLe, hx2_n]

/-- Over any finite field `F` with `[Invertible (2 : F)]`, for every `t ≥ 2` and any parameter
tuple `γ : Fin t → F` with `γ 0 ≠ 0` and `γ 1 ≠ 0`, `Tower F t γ` contains zero divisors and fails
to be a division algebra (in particular, quaternion and octonion algebras over finite fields are
always split). -/
theorem not_isDivisionRing_of_finiteField_of_two_le {F : Type*} [Field F] [Finite F]
    [Invertible (2 : F)] {t : ℕ} (ht : 2 ≤ t) {γ : Fin t → F}
    (h0 : γ ⟨0, by omega⟩ ≠ 0) (h1 : γ ⟨1, by omega⟩ ≠ 0) :
    ¬ NoZeroDivisors (Tower F t γ) ∧ ¬ NonAssocRing.IsDivisionRing (Tower F t γ) := by
  obtain ⟨x, hx0, hxn⟩ := exists_ne_zero_cdNorm_eq_zero_of_finiteField_of_two_le ht h0 h1
  have hno : ¬ NoZeroDivisors (Tower F t γ) := by
    intro hnz
    have hmul : x * star x = 0 := by rw [self_mul_star_eq_cdNorm, hxn, zero_smul]
    rcases hnz.eq_zero_or_eq_zero_of_mul_eq_zero hmul with h | h
    · exact hx0 h
    · exact hx0 (star_involutive x ▸ h.symm ▸ star_zero (Tower F t γ))
  refine ⟨hno, ?_⟩
  rw [isDivisionRing_iff_noZeroDivisors]
  exact hno

end Tower

end FiniteFieldSplitting

section RationalPrimeQuaternionSplitting

/-- **Rational two-squares criterion for primes**: a prime integer `q : ℕ` is a sum of two rational
squares `q = x ^ 2 + y ^ 2` (`x, y ∈ ℚ`) if and only if `q = 2 ∨ q % 4 = 1`. -/
theorem sq_add_sq_rat_prime_iff {q : ℕ} (hq : q.Prime) :
    (∃ x y : ℚ, (q : ℚ) = x ^ 2 + y ^ 2) ↔ q = 2 ∨ q % 4 = 1 := by
  have hfact : Fact q.Prime := ⟨hq⟩
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ?_, ?_⟩
  · by_contra hnot
    have hmod3 : q % 4 = 3 := by
      have h2 : q ≠ 2 := fun h ↦ hnot (Or.inl h)
      have h1 : q % 4 ≠ 1 := fun h ↦ hnot (Or.inr h)
      have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left h2
      omega
    have hdz : x.den * y.den ≠ 0 := mul_ne_zero x.den_nz y.den_nz
    have hq_rat : (q : ℚ) * ((x.den * y.den : ℕ) : ℚ) ^ 2 =
        ((x.num * (y.den : ℤ) : ℤ) : ℚ) ^ 2 + ((y.num * (x.den : ℤ) : ℤ) : ℚ) ^ 2 := by
      have hx : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
      have hy : y * (y.den : ℚ) = (y.num : ℚ) := Rat.mul_den_eq_num y
      push_cast
      calc
        (q : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) ^ 2
          = (x ^ 2 + y ^ 2) * ((x.den : ℚ) * (y.den : ℚ)) ^ 2 := by rw [hxy]
        _ = (x * (x.den : ℚ)) ^ 2 * (y.den : ℚ) ^ 2 +
            (y * (y.den : ℚ)) ^ 2 * (x.den : ℚ) ^ 2 := by ring
        _ = ((x.num : ℚ) * (y.den : ℚ)) ^ 2 + ((y.num : ℚ) * (x.den : ℚ)) ^ 2 := by
            rw [hx, hy]; ring
    have hq_int : (q : ℤ) * ((x.den * y.den : ℕ) : ℤ) ^ 2 =
        (x.num * (y.den : ℤ)) ^ 2 + (y.num * (x.den : ℤ)) ^ 2 := by exact_mod_cast hq_rat
    have hnat : q * (x.den * y.den) ^ 2 =
        (x.num * (y.den : ℤ)).natAbs ^ 2 + (y.num * (x.den : ℤ)).natAbs ^ 2 := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [sq_abs, sq_abs]
      exact hq_int
    have hpadic : Even (padicValNat q (q * (x.den * y.den) ^ 2)) :=
      Nat.eq_sq_add_sq_iff.mp ⟨_, _, hnat⟩ q
        (Nat.mem_primeFactors.mpr
          ⟨hq, dvd_mul_right q _, mul_ne_zero hq.ne_zero (pow_ne_zero 2 hdz)⟩)
        hmod3
    rw [Nat.padicValNat_def, Nat.multiplicity_mul hq.ne_zero (pow_ne_zero 2 hdz),
      Nat.Prime.multiplicity_self, Nat.multiplicity_pow] at hpadic
    rcases hpadic with ⟨k, hk⟩
    omega
  · rintro (rfl | h1)
    · exact ⟨1, 1, by norm_num⟩
    · obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
      refine ⟨a, b, ?_⟩
      exact_mod_cast hab.symm

/-- **Splitting criterion for `ℍ[ℚ,-1,q]`** (`q` prime): `ℍ[ℚ,-1,q] ≃ₐ[ℚ] M₂(ℚ)` if and
only if `q = 2 ∨ q % 4 = 1`. -/
theorem QuaternionAlgebra.nonempty_algEquiv_matrix_rat_neg_one_prime_iff {q : ℕ}
    (hq : q.Prime) :
    Nonempty (ℍ[ℚ,(-1 : ℚ),(q : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ↔ q = 2 ∨ q % 4 = 1 := by
  let a : ℚˣ := Units.mk0 (-1 : ℚ) (by norm_num)
  let b : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)
  change Nonempty (ℍ[ℚ,(a : ℚ),(b : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ↔ q = 2 ∨ q % 4 = 1
  rw [_root_.TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq a b]
  simp only [a, b, Units.val_mk0, neg_mul, one_mul, sub_neg_eq_add]
  exact sq_add_sq_rat_prime_iff hq

/-- **Tower splitting criterion for `A₂(ℚ; (-1, q))`** (`q` prime):
`Tower ℚ 2 ![-1, q]` is ring-isomorphic to `Matrix (Fin 2) (Fin 2) ℚ` if and only if
`q = 2 ∨ q % 4 = 1`. -/
theorem Tower.nonempty_ringEquiv_matrix_rat_neg_one_prime_iff {q : ℕ}
    (hq : q.Prime) :
    Nonempty (Tower ℚ 2 ![-1, (q : ℚ)] ≃+* Matrix (Fin 2) (Fin 2) ℚ) ↔ q = 2 ∨ q % 4 = 1 := by
  let γ : Fin 2 → ℚ := ![-1, (q : ℚ)]
  let a : ℚˣ := Units.mk0 (-1 : ℚ) (by norm_num)
  let b : ℚˣ := Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← QuaternionAlgebra.nonempty_algEquiv_matrix_rat_neg_one_prime_iff hq]
    change Nonempty (ℍ[ℚ,(a : ℚ),(b : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    rw [_root_.TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_forall_isUnit]
    intro hall
    let e' : ℍ[ℚ,(a : ℚ),(b : ℚ)] ≃+* Matrix (Fin 2) (Fin 2) ℚ :=
      (Tower.twoEquivQuaternion ℚ γ).symm.trans e
    let m1 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)
    have hm1 : m1 ≠ 0 := fun h ↦ by
      have h0 := congrFun₂ h (0 : Fin 2) (0 : Fin 2)
      simp [m1] at h0
    have hq1 : e'.symm m1 ≠ 0 := fun h ↦ hm1 (by
      rw [← e'.apply_symm_apply m1, h, map_zero])
    have hu : IsUnit (e'.symm m1) := hall _ hq1
    have hu' : IsUnit (e' (e'.symm m1)) := hu.map e'
    rw [e'.apply_symm_apply] at hu'
    have hdet : IsUnit m1.det := (Matrix.isUnit_iff_isUnit_det m1).mp hu'
    have hdet0 : m1.det = 0 := by simp [m1, Matrix.det_fin_two]
    rw [hdet0] at hdet
    exact not_isUnit_zero hdet
  · obtain ⟨e⟩ :=
      (QuaternionAlgebra.nonempty_algEquiv_matrix_rat_neg_one_prime_iff hq).mpr h
    exact ⟨(Tower.twoEquivQuaternion ℚ γ).trans e.toRingEquiv⟩

end RationalPrimeQuaternionSplitting

end CayleyDickson

end -- public section

end PaperLib
