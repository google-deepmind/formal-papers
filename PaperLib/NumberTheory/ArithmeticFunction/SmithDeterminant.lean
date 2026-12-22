module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import TauCeti.NumberTheory.ArithmeticFunction.JordanTotient

/-!
# Factor-Closed Sets, Smith–Mansion–Apostol GCD Determinants, and LCM Determinants

This module develops factor-closed finite subsets of `ℕ`, divisibility incidence matrices,
$f$-evaluated greatest-common-divisor and least-common-multiple matrices, the
Smith–Mansion–Apostol GCD matrix factorization and determinant formula, weighted positive
definiteness of GCD matrices over star-ordered commutative domains, and Smith's LCM determinant
formulas:

1. **Factor-closed sets and GCD/LCM matrices**: defines `Finset.IsFactorClosed` on `Finset ℕ`,
   its `DecidablePred` instance, closure under union and intersection, factor-closure of `∅`,
   `Finset.Icc 1 n`, and `N.divisors`, and non-examples (`{2}`, `{0, 1}`), together with
   `Matrix.gcdMatrix`, `Matrix.lcmMatrix`, `Matrix.gcdMatrixFinset`, `Matrix.lcmMatrixFinset`,
   and the divisibility incidence matrix `Matrix.dvdIncidenceMatrix`, which is unit upper
   triangular whenever `0 ∉ S`.
2. **Smith–Mansion–Apostol GCD factorization and determinant**: proves
   `gcdMatrixFinset (g * ζ) S = (dvdIncidenceMatrix R S)ᵀ * diagonal g * dvdIncidenceMatrix R S`
   and Möbius inversion `gcdMatrixFinset f S = (dvdIncidenceMatrix R S)ᵀ * diagonal (f * μ) *
   dvdIncidenceMatrix R S` for any factor-closed `S` over any commutative ring `R`, deducing
   `(gcdMatrixFinset f S).det = ∏ d ∈ S, (f * μ) d` and the Jordan and Euler totient power
   specializations.
3. **Weighted positive definiteness**: proves that over any star-ordered commutative integral
   domain `R`, `gcdMatrixFinset f S` is positive definite whenever `S` is factor-closed and
   `0 < (f * μ) d` on `S`, and `gcdMatrix f x` is positive definite for any injective nonzero
   finite tuple `x : I → ℕ` whenever `0 < (f * μ) d` for all `d ≠ 0`.
4. **Smith's LCM determinant formula**: proves the diagonal-congruence reduction and determinant
   identity `(lcmMatrixFinset f S).det = ∏ d ∈ S, (f d ^ 2 * (h * μ) d)` for completely
   multiplicative `f` invertible on `S`, and deduces unconditionally over any commutative ring `R`
   that `det [lcm(x, y)^k]_{x, y ∈ S} = ∏ d ∈ S, (J_k(d) * ∏ p ∈ d.primeFactors, (-p^k))` along
   with its `k = 1` Euler-totient specializations.

## Main declarations

- `Finset.IsFactorClosed`, `Finset.instDecidablePredIsFactorClosed`,
  `Finset.isFactorClosed_Icc_one`, `Finset.isFactorClosed_divisors`: factor-closed finite sets of
  positive integers, decidability, and canonical families.
- `Matrix.gcdMatrix`, `Matrix.lcmMatrix`, `Matrix.gcdMatrixFinset`, `Matrix.lcmMatrixFinset`,
  `Matrix.dvdIncidenceMatrix`: $f$-evaluated GCD/LCM matrices and divisibility incidence matrices.
- `Matrix.isUpperTriangular_dvdIncidenceMatrix`, `Matrix.det_dvdIncidenceMatrix`: unit upper
  triangularity and determinant `1` of `dvdIncidenceMatrix` when `0 ∉ S`.
- `Matrix.gcdMatrixFinset_mul_zeta`, `Matrix.gcdMatrixFinset_eq_transpose_mul_diagonal_mul`,
  `Matrix.det_gcdMatrixFinset`, `Matrix.det_gcd_pow_finset`, `Matrix.det_gcd_finset`,
  `Matrix.det_gcd_Icc_one`, `Matrix.det_gcd_divisors`: Smith–Mansion–Apostol matrix factorization
  and GCD determinant formulas.
- `Matrix.posDef_gcdMatrixFinset`, `Matrix.posDef_gcdMatrix`: weighted positive definiteness of
  $f$-GCD matrices over star-ordered commutative domains.
- `Matrix.lcmMatrixFinset_eq_diagonal_mul_gcdMatrixFinset_mul_diagonal`,
  `Matrix.det_lcmMatrixFinset_of_mul_eq_one`, `Matrix.det_lcmMatrixFinset_of_isUnit`,
  `Matrix.det_lcm_pow_finset`, `Matrix.det_lcm_finset`, `Matrix.det_lcm_Icc_one`: Smith's LCM
  matrix congruence and unconditional power determinant formulas.

## References

* Projesh Nath Choudhury, Krushnachandra Panigrahy, *Positivity of GCD tensors and their
  determinants*, arXiv:2506.24053 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Factor-closed finite subsets of `ℕ` -/

namespace Finset

/-- A finite subset `S` of `ℕ` is factor-closed if `0 ∉ S` and `S` is downward closed under
divisibility (`x ∈ S` and `d ∣ x` imply `d ∈ S`). -/
def IsFactorClosed (S : Finset ℕ) : Prop :=
  0 ∉ S ∧ ∀ ⦃x : ℕ⦄, x ∈ S → ∀ ⦃d : ℕ⦄, d ∣ x → d ∈ S

/-- Definitional unfolding of `Finset.IsFactorClosed`. -/
theorem isFactorClosed_def (S : Finset ℕ) :
    S.IsFactorClosed = (0 ∉ S ∧ ∀ ⦃x : ℕ⦄, x ∈ S → ∀ ⦃d : ℕ⦄, d ∣ x → d ∈ S) := by rfl

/-- Characterization of `Finset.IsFactorClosed` as avoiding `0` and being downward closed under
divisibility. -/
theorem isFactorClosed_iff {S : Finset ℕ} :
    S.IsFactorClosed ↔ 0 ∉ S ∧ ∀ ⦃x : ℕ⦄, x ∈ S → ∀ ⦃d : ℕ⦄, d ∣ x → d ∈ S := by rfl

/-- Zero does not belong to any factor-closed finite set `S`. -/
theorem IsFactorClosed.notMem_zero {S : Finset ℕ} (hS : S.IsFactorClosed) : 0 ∉ S := hS.1

/-- Every element of a factor-closed finite set is nonzero. -/
theorem IsFactorClosed.ne_zero_of_mem {S : Finset ℕ} (hS : S.IsFactorClosed) {x : ℕ}
    (hx : x ∈ S) : x ≠ 0 := fun hx0 ↦ hS.notMem_zero (hx0 ▸ hx)

/-- Every element of a factor-closed finite set is strictly positive. -/
theorem IsFactorClosed.pos_of_mem {S : Finset ℕ} (hS : S.IsFactorClosed) {x : ℕ}
    (hx : x ∈ S) : 0 < x := Nat.pos_of_ne_zero (hS.ne_zero_of_mem hx)

/-- Downward divisibility closure for `Finset.IsFactorClosed`: if `x ∈ S` and `d ∣ x`, then
`d ∈ S`. -/
theorem IsFactorClosed.mem_of_dvd {S : Finset ℕ} (hS : S.IsFactorClosed) {x d : ℕ}
    (hx : x ∈ S) (hd : d ∣ x) : d ∈ S := hS.2 hx hd

/-- If `S` is factor-closed and `x ∈ S`, then `x.gcd y ∈ S` for every `y : ℕ`. -/
theorem IsFactorClosed.gcd_mem {S : Finset ℕ} (hS : S.IsFactorClosed) {x : ℕ}
    (hx : x ∈ S) (y : ℕ) : x.gcd y ∈ S :=
  hS.mem_of_dvd hx (Nat.gcd_dvd_left x y)

/-- Decidability of `Finset.IsFactorClosed` by checking `0 ∉ S` and membership of `x.divisors` for
every `x ∈ S`. -/
instance instDecidablePredIsFactorClosed : DecidablePred IsFactorClosed := fun S ↦
  decidable_of_iff (0 ∉ S ∧ ∀ x ∈ S, ∀ d ∈ x.divisors, d ∈ S) ⟨fun ⟨h0, h⟩ ↦
    isFactorClosed_iff.mpr
      ⟨h0, fun {x} hx {d} hd ↦ h x hx d (Nat.mem_divisors.mpr ⟨hd, fun hx0 ↦ h0 (hx0 ▸ hx)⟩)⟩,
    fun hS ↦
      ⟨hS.notMem_zero, fun _ hx _ hd ↦ hS.mem_of_dvd hx (Nat.dvd_of_mem_divisors hd)⟩⟩

/-- The empty set `∅ : Finset ℕ` is factor-closed. -/
@[simp]
theorem isFactorClosed_empty : (∅ : Finset ℕ).IsFactorClosed := by
  simp [isFactorClosed_iff]

/-- Every initial positive interval `Finset.Icc 1 n` (`{1, ..., n}`) is factor-closed. -/
theorem isFactorClosed_Icc_one (n : ℕ) : (Finset.Icc 1 n).IsFactorClosed := by
  refine ⟨by simp, fun {x} hx {d} hd ↦ ?_⟩
  rw [Finset.mem_Icc] at hx ⊢
  exact ⟨Nat.pos_of_dvd_of_pos hd hx.1, (Nat.le_of_dvd hx.1 hd).trans hx.2⟩

/-- For every `N : ℕ`, the divisor finset `N.divisors` is factor-closed. -/
theorem isFactorClosed_divisors (N : ℕ) : N.divisors.IsFactorClosed := by
  refine ⟨by simp, fun {x} hx {d} hd ↦ ?_⟩
  rw [Nat.mem_divisors] at hx ⊢
  exact ⟨hd.trans hx.1, hx.2⟩

/-- The union of two factor-closed finite sets of natural numbers is factor-closed. -/
theorem IsFactorClosed.union {S T : Finset ℕ} (hS : S.IsFactorClosed)
    (hT : T.IsFactorClosed) : (S ∪ T).IsFactorClosed := by
  refine ⟨Finset.notMem_union.mpr ⟨hS.notMem_zero, hT.notMem_zero⟩, fun {x} hx {d} hd ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hxS | hxT
  · exact Finset.mem_union_left T (hS.mem_of_dvd hxS hd)
  · exact Finset.mem_union_right S (hT.mem_of_dvd hxT hd)

/-- The intersection of two factor-closed finite sets of natural numbers is factor-closed. -/
theorem IsFactorClosed.inter {S T : Finset ℕ} (hS : S.IsFactorClosed)
    (hT : T.IsFactorClosed) : (S ∩ T).IsFactorClosed := by
  refine ⟨fun h0 ↦ hS.notMem_zero (Finset.mem_of_mem_inter_left h0), fun {x} hx {d} hd ↦ ?_⟩
  rw [Finset.mem_inter] at hx ⊢
  exact ⟨hS.mem_of_dvd hx.1 hd, hT.mem_of_dvd hx.2 hd⟩

/-- The singleton `{2}` is not factor-closed because `1 ∣ 2` and `1 ∉ {2}`. -/
theorem not_isFactorClosed_singleton_two : ¬ ({2} : Finset ℕ).IsFactorClosed := by decide

/-- The finite set `{0, 1}` is not factor-closed because `0 ∈ {0, 1}`. -/
theorem not_isFactorClosed_zero_one : ¬ ({0, 1} : Finset ℕ).IsFactorClosed := by decide

/-- There exists a nonempty factor-closed finite subset of `ℕ`. -/
theorem exists_isFactorClosed : ∃ S : Finset ℕ, S.Nonempty ∧ S.IsFactorClosed :=
  ⟨Finset.Icc 1 2, ⟨1, by simp⟩, isFactorClosed_Icc_one 2⟩

/-- There exists a nonempty finite subset of `ℕ` that is not factor-closed. -/
theorem exists_not_isFactorClosed : ∃ S : Finset ℕ, S.Nonempty ∧ ¬ S.IsFactorClosed :=
  ⟨{2}, Finset.singleton_nonempty 2, not_isFactorClosed_singleton_two⟩

end Finset

/-! ### GCD matrices, LCM matrices, and divisibility incidence matrices -/

namespace Matrix

section Defs

variable {R I : Type*}

/-- The $f$-evaluated greatest-common-divisor matrix $M^{\gcd}_f(x)$ indexed by `I`, with
$(i, j)$-entry `f ((x i).gcd (x j))`. -/
def gcdMatrix (f : ℕ → R) (x : I → ℕ) : Matrix I I R :=
  Matrix.of fun i j ↦ f ((x i).gcd (x j))

/-- Definitional unfolding of `Matrix.gcdMatrix`. -/
theorem gcdMatrix_def (f : ℕ → R) (x : I → ℕ) :
    gcdMatrix f x = Matrix.of fun i j ↦ f ((x i).gcd (x j)) := by rfl

/-- Entrywise evaluation of `Matrix.gcdMatrix`: `(gcdMatrix f x) i j = f ((x i).gcd (x j))`. -/
@[simp, grind =]
theorem gcdMatrix_apply (f : ℕ → R) (x : I → ℕ) (i j : I) :
    gcdMatrix f x i j = f ((x i).gcd (x j)) := by rfl

/-- The $f$-evaluated least-common-multiple matrix $M^{\mathrm{lcm}}_f(x)$ indexed by `I`, with
$(i, j)$-entry `f ((x i).lcm (x j))`. -/
def lcmMatrix (f : ℕ → R) (x : I → ℕ) : Matrix I I R :=
  Matrix.of fun i j ↦ f ((x i).lcm (x j))

/-- Definitional unfolding of `Matrix.lcmMatrix`. -/
theorem lcmMatrix_def (f : ℕ → R) (x : I → ℕ) :
    lcmMatrix f x = Matrix.of fun i j ↦ f ((x i).lcm (x j)) := by rfl

/-- Entrywise evaluation of `Matrix.lcmMatrix`: `(lcmMatrix f x) i j = f ((x i).lcm (x j))`. -/
@[simp, grind =]
theorem lcmMatrix_apply (f : ℕ → R) (x : I → ℕ) (i j : I) :
    lcmMatrix f x i j = f ((x i).lcm (x j)) := by rfl

/-- The $f$-evaluated GCD matrix $M^{\gcd}_f(S)$ indexed by a finite set `S : Finset ℕ` along
`Subtype.val : S → ℕ`. -/
def gcdMatrixFinset (f : ℕ → R) (S : Finset ℕ) : Matrix S S R :=
  gcdMatrix f Subtype.val

/-- Definitional unfolding of `Matrix.gcdMatrixFinset`. -/
theorem gcdMatrixFinset_def (f : ℕ → R) (S : Finset ℕ) :
    gcdMatrixFinset f S = gcdMatrix f Subtype.val := by rfl

/-- Entrywise evaluation of `Matrix.gcdMatrixFinset`:
`(gcdMatrixFinset f S) x y = f (x.val.gcd y.val)`. -/
@[simp, grind =]
theorem gcdMatrixFinset_apply (f : ℕ → R) (S : Finset ℕ) (x y : S) :
    gcdMatrixFinset f S x y = f (x.val.gcd y.val) := by rfl

/-- The $f$-evaluated LCM matrix $M^{\mathrm{lcm}}_f(S)$ indexed by a finite set `S : Finset ℕ`
along `Subtype.val : S → ℕ`. -/
def lcmMatrixFinset (f : ℕ → R) (S : Finset ℕ) : Matrix S S R :=
  lcmMatrix f Subtype.val

/-- Definitional unfolding of `Matrix.lcmMatrixFinset`. -/
theorem lcmMatrixFinset_def (f : ℕ → R) (S : Finset ℕ) :
    lcmMatrixFinset f S = lcmMatrix f Subtype.val := by rfl

/-- Entrywise evaluation of `Matrix.lcmMatrixFinset`:
`(lcmMatrixFinset f S) x y = f (x.val.lcm y.val)`. -/
@[simp, grind =]
theorem lcmMatrixFinset_apply (f : ℕ → R) (S : Finset ℕ) (x y : S) :
    lcmMatrixFinset f S x y = f (x.val.lcm y.val) := by rfl

/-- The divisibility incidence matrix $Z_S \in \mathrm{Mat}_{S \times S}(R)$ of a finite subset
`S : Finset ℕ`, with $(d, x)$-entry equal to `1` if `d.val ∣ x.val` and `0` otherwise. -/
def dvdIncidenceMatrix (R : Type*) [Zero R] [One R] (S : Finset ℕ) : Matrix S S R :=
  Matrix.of fun d x ↦ if d.val ∣ x.val then 1 else 0

/-- Definitional unfolding of `Matrix.dvdIncidenceMatrix`. -/
theorem dvdIncidenceMatrix_def (R : Type*) [Zero R] [One R] (S : Finset ℕ) :
    dvdIncidenceMatrix R S = Matrix.of fun d x ↦ if d.val ∣ x.val then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.dvdIncidenceMatrix`: the `(d, x)`-entry is `1` if
`d.val ∣ x.val` and `0` otherwise. -/
@[simp, grind =]
theorem dvdIncidenceMatrix_apply [Zero R] [One R] (S : Finset ℕ) (d x : S) :
    dvdIncidenceMatrix R S d x = if d.val ∣ x.val then 1 else 0 := by rfl

/-- Diagonal entries of `Matrix.dvdIncidenceMatrix` equal `1`. -/
@[grind =]
theorem dvdIncidenceMatrix_diag [Zero R] [One R] (S : Finset ℕ) (d : S) :
    dvdIncidenceMatrix R S d d = 1 := by simp

/-- For any finite subset `S` of `ℕ` avoiding `0`, the divisibility incidence matrix
`dvdIncidenceMatrix R S` is upper triangular with respect to the natural order on `S`. -/
theorem isUpperTriangular_dvdIncidenceMatrix [Zero R] [One R] {S : Finset ℕ} (h0 : 0 ∉ S) :
    (dvdIncidenceMatrix R S).IsUpperTriangular := fun d x hxd ↦ by
  rw [dvdIncidenceMatrix_apply, ite_eq_right_iff]
  intro hdx
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun hx0 ↦ h0 (hx0 ▸ x.property)
  exact absurd (Nat.le_of_dvd hx_pos hdx) (not_le_of_gt hxd)

/-- Over a commutative ring `R`, the divisibility incidence matrix of any finite set `S : Finset ℕ`
with `0 ∉ S` has determinant `1`. -/
@[simp]
theorem det_dvdIncidenceMatrix [CommRing R] {S : Finset ℕ} (h0 : 0 ∉ S) :
    (dvdIncidenceMatrix R S).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_dvdIncidenceMatrix h0)]
  simp

/-- Over a commutative ring `R`, the transpose of the divisibility incidence matrix of any finite
set `S : Finset ℕ` with `0 ∉ S` has determinant `1`. -/
@[grind =]
theorem det_transpose_dvdIncidenceMatrix [CommRing R] {S : Finset ℕ} (h0 : 0 ∉ S) :
    (dvdIncidenceMatrix R S)ᵀ.det = 1 := by
  rw [det_transpose, det_dvdIncidenceMatrix h0]

end Defs

/-! ### Smith–Mansion–Apostol GCD matrix factorization and determinant -/

section SmithMansionGcd

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, for every factor-closed `S : Finset ℕ` and every arithmetic
function `g : ArithmeticFunction R`, the GCD matrix of `g * ζ` factors as
`Z_Sᵀ * diagonal (fun d ↦ g d) * Z_S`. -/
theorem gcdMatrixFinset_mul_zeta (g : ArithmeticFunction R) {S : Finset ℕ}
    (hS : S.IsFactorClosed) :
    gcdMatrixFinset (g * ζ : ArithmeticFunction R) S =
      (dvdIncidenceMatrix R S)ᵀ * Matrix.diagonal (fun d : S ↦ g d.val) *
        dvdIncidenceMatrix R S := by
  ext x y
  rw [gcdMatrixFinset_apply, ArithmeticFunction.coe_mul_zeta_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, dvdIncidenceMatrix_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, ← ite_and]
  rw [Finset.sum_coe_sort S fun d ↦ if d ∣ y.val ∧ d ∣ x.val then g d else 0,
    ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
  refine ⟨fun ⟨⟨hdx, hdy⟩, _⟩ ↦ ⟨hS.mem_of_dvd x.property hdx, hdy, hdx⟩,
    fun ⟨_, hdy, hdx⟩ ↦ ⟨⟨hdx, hdy⟩, Nat.gcd_ne_zero_left (hS.ne_zero_of_mem x.property)⟩⟩

/-- Over a commutative ring `R`, for every factor-closed `S : Finset ℕ` and every
`g : ArithmeticFunction R`, the determinant of `gcdMatrixFinset (g * ζ) S` equals
`∏ d ∈ S, g d`. -/
theorem det_gcdMatrixFinset_mul_zeta (g : ArithmeticFunction R) {S : Finset ℕ}
    (hS : S.IsFactorClosed) :
    (gcdMatrixFinset (g * ζ : ArithmeticFunction R) S).det = ∏ d ∈ S, g d := by
  rw [gcdMatrixFinset_mul_zeta g hS, det_mul, det_mul,
    det_transpose_dvdIncidenceMatrix hS.notMem_zero, det_diagonal,
    det_dvdIncidenceMatrix hS.notMem_zero, one_mul, mul_one, Finset.prod_coe_sort]

/-- Smith–Mansion–Apostol matrix factorization: for every factor-closed `S : Finset ℕ` and every
`f : ArithmeticFunction R` over a commutative ring `R`,
`gcdMatrixFinset f S = Z_Sᵀ * diagonal (fun d ↦ (f * μ) d) * Z_S`. -/
theorem gcdMatrixFinset_eq_transpose_mul_diagonal_mul (f : ArithmeticFunction R) {S : Finset ℕ}
    (hS : S.IsFactorClosed) :
    gcdMatrixFinset f S =
      (dvdIncidenceMatrix R S)ᵀ *
        Matrix.diagonal (fun d : S ↦ (f * (μ : ArithmeticFunction R)) d.val) *
        dvdIncidenceMatrix R S := by
  have hf : f = (f * (μ : ArithmeticFunction R)) * ζ := by
    rw [mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  conv_lhs => rw [hf]
  exact gcdMatrixFinset_mul_zeta (f * (μ : ArithmeticFunction R)) hS

/-- Mansion–Smith–Apostol GCD determinant formula: for every factor-closed `S : Finset ℕ` and every
`f : ArithmeticFunction R` over a commutative ring `R`,
`(gcdMatrixFinset f S).det = ∏ d ∈ S, (f * μ) d`. -/
theorem det_gcdMatrixFinset (f : ArithmeticFunction R) {S : Finset ℕ}
    (hS : S.IsFactorClosed) :
    (gcdMatrixFinset f S).det = ∏ d ∈ S, (f * (μ : ArithmeticFunction R)) d := by
  have hf : f = (f * (μ : ArithmeticFunction R)) * ζ := by
    rw [mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  conv_lhs => rw [hf]
  exact det_gcdMatrixFinset_mul_zeta (f * (μ : ArithmeticFunction R)) hS

/-- Power-GCD determinant formula over a factor-closed finite set `S`: for every `k : ℕ`,
`det [gcd(x, y)^k]_{x, y ∈ S} = ∏ d ∈ S, J_k(d)` in `R`. -/
theorem det_gcd_pow_finset {S : Finset ℕ} (hS : S.IsFactorClosed) (k : ℕ) :
    (Matrix.of fun x y : S ↦ ((x.val.gcd y.val : R) ^ k)).det =
      ∏ d ∈ S, (ArithmeticFunction.jordanTotient k d : R) := by
  have hmat : (Matrix.of fun x y : S ↦ ((x.val.gcd y.val : R) ^ k)) =
      gcdMatrixFinset (ArithmeticFunction.pow k : ArithmeticFunction R) S := by
    ext x y
    have hgcd_ne : x.val.gcd y.val ≠ 0 := Nat.gcd_ne_zero_left (hS.ne_zero_of_mem x.property)
    simp [ArithmeticFunction.pow_apply, hgcd_ne]
  have hj : (ArithmeticFunction.pow k : ArithmeticFunction R) * (μ : ArithmeticFunction R) =
      (ArithmeticFunction.jordanTotient k : ArithmeticFunction R) := by
    rw [ArithmeticFunction.jordanTotient_def, ArithmeticFunction.intCoe_mul,
      ArithmeticFunction.coe_coe, mul_comm]
  rw [hmat, det_gcdMatrixFinset _ hS, hj]
  rfl

/-- Smith's GCD determinant over a factor-closed finite set `S`:
`det [gcd(x, y)]_{x, y ∈ S} = ∏ d ∈ S, φ(d)` in `R`. -/
theorem det_gcd_finset {S : Finset ℕ} (hS : S.IsFactorClosed) :
    (Matrix.of fun x y : S ↦ (x.val.gcd y.val : R)).det = ∏ d ∈ S, (d.totient : R) := by
  simpa using det_gcd_pow_finset (R := R) hS 1

/-- Smith's 1875 determinant formula on `{1, ..., n}`:
`det [gcd(i, j)]_{1 ≤ i, j ≤ n} = ∏ m ∈ Icc 1 n, φ(m)` in `R`. -/
theorem det_gcd_Icc_one (n : ℕ) :
    (Matrix.of fun i j : Finset.Icc 1 n ↦ (i.val.gcd j.val : R)).det =
      ∏ m ∈ Finset.Icc 1 n, (m.totient : R) :=
  det_gcd_finset (Finset.isFactorClosed_Icc_one n)

/-- Smith's GCD determinant on the divisor lattice `N.divisors`:
`det [gcd(x, y)]_{x, y ∈ N.divisors} = ∏ d ∈ N.divisors, φ(d)` in `R`. -/
theorem det_gcd_divisors (N : ℕ) :
    (Matrix.of fun x y : N.divisors ↦ (x.val.gcd y.val : R)).det =
      ∏ d ∈ N.divisors, (d.totient : R) :=
  det_gcd_finset (Finset.isFactorClosed_divisors N)

end SmithMansionGcd

/-! ### Weighted positive definiteness of $f$-GCD matrices -/

section PosDef

variable {R : Type*} [CommRing R] [IsDomain R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Over a star-ordered commutative integral domain `R`, if `S : Finset ℕ` is factor-closed and
`0 < (f * μ) d` for every `d ∈ S`, then `gcdMatrixFinset f S` is positive definite. -/
theorem posDef_gcdMatrixFinset {f : ArithmeticFunction R} {S : Finset ℕ}
    (hS : S.IsFactorClosed) (hpos : ∀ d ∈ S, 0 < (f * (μ : ArithmeticFunction R)) d) :
    (gcdMatrixFinset f S).PosDef := by
  have hconj : (dvdIncidenceMatrix R S)ᴴ = (dvdIncidenceMatrix R S)ᵀ := by
    ext x d
    simp [conjTranspose_apply, apply_ite star]
  rw [gcdMatrixFinset_eq_transpose_mul_diagonal_mul f hS, ← hconj]
  have hdiag : (Matrix.diagonal fun d : S ↦ (f * (μ : ArithmeticFunction R)) d.val).PosDef :=
    .diagonal fun d ↦ hpos d.val d.property
  have hunit : IsUnit (dvdIncidenceMatrix R S) :=
    (isUnit_iff_isUnit_det _).mpr ((det_dvdIncidenceMatrix (R := R) hS.notMem_zero) ▸ isUnit_one)
  exact hdiag.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hunit)

/-- Over a star-ordered commutative integral domain `R`, if `0 < (f * μ) d` for every nonzero
`d : ℕ`, then `gcdMatrix f x` is positive definite for every finite index type `I` and every
injective map `x : I → ℕ` with `x i ≠ 0` for all `i`. -/
theorem posDef_gcdMatrix {I : Type*} [Finite I] {f : ArithmeticFunction R} {x : I → ℕ}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hpos : ∀ d : ℕ, d ≠ 0 → 0 < (f * (μ : ArithmeticFunction R)) d) :
    (gcdMatrix f x).PosDef := by
  have := Fintype.ofFinite I
  let N : ℕ := ∏ i : I, x i
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx0 i
  have hmem (i : I) : x i ∈ N.divisors :=
    Nat.mem_divisors.mpr ⟨Finset.dvd_prod_of_mem x (Finset.mem_univ i), hN0⟩
  have hdiv_pos : ∀ d ∈ N.divisors, 0 < (f * (μ : ArithmeticFunction R)) d :=
    fun d hd ↦ hpos d (Nat.pos_of_mem_divisors hd).ne'
  exact (posDef_gcdMatrixFinset (Finset.isFactorClosed_divisors N) hdiv_pos).submatrix
    (e := fun i ↦ ⟨x i, hmem i⟩) fun i j hij ↦ hx (Subtype.ext_iff.mp hij)

end PosDef

/-! ### Smith's LCM matrix factorization and determinant formulas -/

section SmithLcm

private theorem rat_lcm_factor_eq (k : ℕ) {d : ℕ} (hd : d ≠ 0) :
    ((ArithmeticFunction.pow k : ArithmeticFunction ℚ) d) ^ 2 *
      (((ζ : ArithmeticFunction ℚ).pdiv (ArithmeticFunction.pow k : ArithmeticFunction ℚ)) *
        (μ : ArithmeticFunction ℚ)) d =
      (ArithmeticFunction.jordanTotient k d : ℚ) * ∏ p ∈ d.primeFactors, -((p : ℚ) ^ k) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hdk0 : (d : ℚ) ^ k ≠ 0 := pow_ne_zero k hd0
  have hpow : (ArithmeticFunction.pow k : ArithmeticFunction ℚ) d = (d : ℚ) ^ k := by
    simp [ArithmeticFunction.pow_apply, hd]
  have hconv :
      (((ζ : ArithmeticFunction ℚ).pdiv (ArithmeticFunction.pow k : ArithmeticFunction ℚ)) *
        (μ : ArithmeticFunction ℚ)) d =
        ((d : ℚ) ^ k)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℚ) ^ k) := by
    rw [mul_comm, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun a b ↦
        (μ : ArithmeticFunction ℚ) a *
          ((ζ : ArithmeticFunction ℚ).pdiv (ArithmeticFunction.pow k : ArithmeticFunction ℚ)) b]
    have hsum : ∑ r ∈ d.divisors, (μ : ArithmeticFunction ℚ) r *
        ((ζ : ArithmeticFunction ℚ).pdiv (ArithmeticFunction.pow k : ArithmeticFunction ℚ))
          (d / r) =
        ((d : ℚ) ^ k)⁻¹ *
          ∑ r ∈ d.divisors, (μ r : ℚ) * (ArithmeticFunction.pow k : ArithmeticFunction ℚ) r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_dvd : r ∣ d := Nat.dvd_of_mem_divisors hr
      have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
      have hdr_ne : d / r ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hr_dvd) hr_pos).ne'
      have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.intCoe_apply, ArithmeticFunction.zeta_apply_ne hdr_ne,
        ArithmeticFunction.pow_apply, hdr_ne, hr_pos.ne', and_false, ↓reduceIte, Nat.cast_one,
        Nat.cast_pow, Nat.cast_div hr_dvd hr0, div_pow]
      field_simp
    rw [hsum, ← (ArithmeticFunction.isMultiplicative_pow.natCast (R := ℚ)).prodPrimeFactors_one_sub
      _ hd]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp [ArithmeticFunction.pow_apply, hp0]
  rw [hpow, hconv, ArithmeticFunction.jordanTotient_eq_prod (R := ℚ) k hd, mul_assoc,
    ← Finset.prod_mul_distrib]
  have hfactor :
      ((d : ℚ) ^ k) ^ 2 * (((d : ℚ) ^ k)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℚ) ^ k)) =
        (d : ℚ) ^ k * ∏ p ∈ d.primeFactors, (1 - (p : ℚ) ^ k) := by
    field_simp
  rw [hfactor]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp0
  field_simp
  ring

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, if `S : Finset ℕ` is factor-closed, `f : ArithmeticFunction R` is
completely multiplicative, and `h : ArithmeticFunction R` satisfies `f d * h d = 1` for all
`d ∈ S`, then `lcmMatrixFinset f S` factors as
`diagonal (fun d ↦ f d) * gcdMatrixFinset h S * diagonal (fun d ↦ f d)`. -/
theorem lcmMatrixFinset_eq_diagonal_mul_gcdMatrixFinset_mul_diagonal
    {f h : ArithmeticFunction R} {S : Finset ℕ} (hS : S.IsFactorClosed)
    (hf : f.IsCompletelyMultiplicative) (hfh : ∀ d ∈ S, f d * h d = 1) :
    lcmMatrixFinset f S =
      Matrix.diagonal (fun d : S ↦ f d.val) * gcdMatrixFinset h S *
        Matrix.diagonal (fun d : S ↦ f d.val) := by
  ext x y
  rw [lcmMatrixFinset_apply, mul_diagonal, diagonal_mul, gcdMatrixFinset_apply]
  have hgcd_mem : x.val.gcd y.val ∈ S := hS.gcd_mem x.property y.val
  calc
    f (x.val.lcm y.val)
      = f (x.val.lcm y.val) * (f (x.val.gcd y.val) * h (x.val.gcd y.val)) := by
        rw [hfh _ hgcd_mem, mul_one]
    _ = (f (x.val.gcd y.val) * f (x.val.lcm y.val)) * h (x.val.gcd y.val) := by ring
    _ = f (x.val * y.val) * h (x.val.gcd y.val) := by
        rw [← hf.map_mul, Nat.gcd_mul_lcm]
    _ = f x.val * h (x.val.gcd y.val) * f y.val := by
        rw [hf.map_mul]; ring

/-- Smith's LCM determinant formula for invertible completely multiplicative functions: if
`S : Finset ℕ` is factor-closed, `f : ArithmeticFunction R` is completely multiplicative, and
`h : ArithmeticFunction R` satisfies `f d * h d = 1` for all `d ∈ S`, then
`(lcmMatrixFinset f S).det = ∏ d ∈ S, (f d ^ 2 * (h * μ) d)`. -/
theorem det_lcmMatrixFinset_of_mul_eq_one
    {f h : ArithmeticFunction R} {S : Finset ℕ} (hS : S.IsFactorClosed)
    (hf : f.IsCompletelyMultiplicative) (hfh : ∀ d ∈ S, f d * h d = 1) :
    (lcmMatrixFinset f S).det = ∏ d ∈ S, (f d ^ 2 * (h * (μ : ArithmeticFunction R)) d) := by
  rw [lcmMatrixFinset_eq_diagonal_mul_gcdMatrixFinset_mul_diagonal hS hf hfh,
    det_mul, det_mul, det_diagonal, det_gcdMatrixFinset h hS, Finset.prod_coe_sort,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  ring

/-- Convenience form of `Matrix.det_lcmMatrixFinset_of_mul_eq_one` when `IsUnit (f d)` holds for
every `d ∈ S`, using the pointwise ring inverse `n ↦ Ring.inverse (f n)`. -/
theorem det_lcmMatrixFinset_of_isUnit {f : ArithmeticFunction R} {S : Finset ℕ}
    (hS : S.IsFactorClosed) (hf : f.IsCompletelyMultiplicative)
    (hunit : ∀ d ∈ S, IsUnit (f d)) :
    (lcmMatrixFinset f S).det =
      ∏ d ∈ S,
        (f d ^ 2 *
          ((show ArithmeticFunction R from ⟨fun n ↦ Ring.inverse (f n), by simp⟩) *
            (μ : ArithmeticFunction R)) d) :=
  det_lcmMatrixFinset_of_mul_eq_one hS hf fun d hd ↦ Ring.mul_inverse_cancel (f d) (hunit d hd)

private theorem det_lcm_pow_finset_rat {S : Finset ℕ} (hS : S.IsFactorClosed) (k : ℕ) :
    (Matrix.of fun x y : S ↦ ((x.val.lcm y.val : ℚ) ^ k)).det =
      ∏ d ∈ S, ((ArithmeticFunction.jordanTotient k d : ℚ) *
        ∏ p ∈ d.primeFactors, -((p : ℚ) ^ k)) := by
  let f : ArithmeticFunction ℚ := (ArithmeticFunction.pow k : ArithmeticFunction ℚ)
  let h : ArithmeticFunction ℚ := (ζ : ArithmeticFunction ℚ).pdiv f
  have hf_cm : f.IsCompletelyMultiplicative :=
    (ArithmeticFunction.isCompletelyMultiplicative_pow k).natCast
  have hfh : ∀ d ∈ S, f d * h d = 1 := fun d hd ↦ by
    have hd0 : d ≠ 0 := hS.ne_zero_of_mem hd
    have hdk0 : (d : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hd0)
    simp only [f, h, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne hd0, ArithmeticFunction.pow_apply, hd0, and_false,
      ↓reduceIte, Nat.cast_one, Nat.cast_pow]
    exact mul_div_cancel₀ 1 hdk0
  have hmat : (Matrix.of fun x y : S ↦ ((x.val.lcm y.val : ℚ) ^ k)) =
      lcmMatrixFinset f S := by
    ext x y
    have hlcm0 : x.val.lcm y.val ≠ 0 :=
      Nat.lcm_ne_zero (hS.ne_zero_of_mem x.property) (hS.ne_zero_of_mem y.property)
    simp [f, lcmMatrixFinset_apply, ArithmeticFunction.pow_apply, hlcm0]
  rw [hmat, det_lcmMatrixFinset_of_mul_eq_one hS hf_cm hfh]
  exact Finset.prod_congr rfl fun d hd ↦ rat_lcm_factor_eq k (hS.ne_zero_of_mem hd)

private theorem det_lcm_pow_finset_int {S : Finset ℕ} (hS : S.IsFactorClosed) (k : ℕ) :
    (Matrix.of fun x y : S ↦ ((x.val.lcm y.val : ℤ) ^ k)).det =
      ∏ d ∈ S, (ArithmeticFunction.jordanTotient k d *
        ∏ p ∈ d.primeFactors, -((p : ℤ) ^ k)) := by
  apply Int.cast_injective (α := ℚ)
  have hlhs : (Int.castRingHom ℚ)
      ((Matrix.of fun x y : S ↦ ((x.val.lcm y.val : ℤ) ^ k)).det) =
      (Matrix.of fun x y : S ↦ ((x.val.lcm y.val : ℚ) ^ k)).det := by
    rw [(Int.castRingHom ℚ).map_det]
    congr 1
    ext x y
    simp
  change (Int.castRingHom ℚ) ((Matrix.of fun x y : S ↦ ((x.val.lcm y.val : ℤ) ^ k)).det) = _
  rw [hlhs, det_lcm_pow_finset_rat hS k]
  push_cast
  rfl

/-- Unconditional Smith power-LCM determinant formula: over any commutative ring `R`, for every
factor-closed `S : Finset ℕ` and every `k : ℕ`,
`det [lcm(x, y)^k]_{x, y ∈ S} = ∏ d ∈ S, (J_k(d) * ∏ p ∈ d.primeFactors, (-p^k))`. -/
theorem det_lcm_pow_finset {S : Finset ℕ} (hS : S.IsFactorClosed) (k : ℕ) :
    (Matrix.of fun x y : S ↦ ((x.val.lcm y.val : R) ^ k)).det =
      ∏ d ∈ S, ((ArithmeticFunction.jordanTotient k d : R) *
        ∏ p ∈ d.primeFactors, -((p : R) ^ k)) := by
  have hlhs : (Int.castRingHom R)
      ((Matrix.of fun x y : S ↦ ((x.val.lcm y.val : ℤ) ^ k)).det) =
      (Matrix.of fun x y : S ↦ ((x.val.lcm y.val : R) ^ k)).det := by
    rw [(Int.castRingHom R).map_det]
    congr 1
    ext x y
    simp
  rw [← hlhs, det_lcm_pow_finset_int hS k]
  simp

/-- Smith's LCM determinant over a factor-closed finite set `S`:
`det [lcm(x, y)]_{x, y ∈ S} = ∏ d ∈ S, (φ(d) * ∏ p ∈ d.primeFactors, (-p))` in `R`. -/
theorem det_lcm_finset {S : Finset ℕ} (hS : S.IsFactorClosed) :
    (Matrix.of fun x y : S ↦ (x.val.lcm y.val : R)).det =
      ∏ d ∈ S, ((d.totient : R) * ∏ p ∈ d.primeFactors, -(p : R)) := by
  simpa using det_lcm_pow_finset (R := R) hS 1

/-- Smith's LCM determinant formula on `{1, ..., n}`:
`det [lcm(i, j)]_{1 ≤ i, j ≤ n} = ∏ m ∈ Icc 1 n, (φ(m) * ∏ p ∈ m.primeFactors, (-p))` in `R`. -/
theorem det_lcm_Icc_one (n : ℕ) :
    (Matrix.of fun i j : Finset.Icc 1 n ↦ (i.val.lcm j.val : R)).det =
      ∏ m ∈ Finset.Icc 1 n, ((m.totient : R) * ∏ p ∈ m.primeFactors, -(p : R)) :=
  det_lcm_finset (Finset.isFactorClosed_Icc_one n)

end SmithLcm

end Matrix
