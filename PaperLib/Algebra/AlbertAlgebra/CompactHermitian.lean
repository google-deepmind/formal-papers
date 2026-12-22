module

public import TauCeti.Algebra.Quaternion.Map
public import PaperLib.Algebra.AlbertAlgebra.CubicJordan
public import TauCeti.Algebra.AlbertAlgebra.Compact

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CayleyDickson.Artin
import TauCeti.Data.Fin.Basic

/-!
# Cayley--Dickson Compact Octonionic Hermitian Model of the Albert Algebra

Characteristic-free Springer--McCrimmon cubic norm structure, functorial base change, compatible
cubic Jordan algebra, Jordan identity, cubic Hamilton--Cayley equation, universal norm
multiplicativity of quadratic operators, and rank-one diagonal frame idempotents on the
Cayley--Dickson `27`-dimensional octonionic Hermitian space `TauCeti.CompactAlbertAlgebra R` over
any commutative ring `R`:

1. **Invariants and functorial base change**:
   - Scalar-linearity and norm-squared lemmas for `Quaternion.map` (from
     `TauCeti.Algebra.Quaternion.Map`), and coordinatewise functoriality
     `TauCeti.CayleyDickson.map` (`CayleyDickson A →+* CayleyDickson B`) commuting with `star`,
     scalar multiplication, `normSq`, and `trace`.
   - The cubic determinant `det`, quadratic `spur`, Freudenthal `adjoint`, symmetric `R`-bilinear
     trace pairing `traceBilin`, and functorial base change `TauCeti.CompactAlbertAlgebra.map`
     (`CompactAlbertAlgebra R →+ CompactAlbertAlgebra S`) commuting with `1`, scalar
     multiplication, `det`, `spur`, `trace`, `adjoint`, `traceBilin`,
     `CubicJordan.freudenthalProd`, and `CubicJordan.springerQuadOp`.
2. **Cubic norm structure instance**:
   - Over every commutative ring `R` (including characteristic `2` and `3`), we prove
     `A.adjoint.adjoint = A.det • A` via the middle Moufang and conjugation-cancellation
     identities of `TauCeti.CayleyDickson ℍ[R]`, and transfer all remaining
     `CubicJordan.CubicNorm` axioms from `MvPolynomial (Fin 54) ℤ ↪ MvPolynomial (Fin 54) ℚ`.
3. **Compatible cubic Jordan algebra, Jordan identity, and universal `det (U_A B)`
**:
   - Over every commutative ring `R`, `(CubicJordan.springerQuadOp R A B).det = A.det ^ 2 * B.det`.
   - When `Invertible (2: R)`, `CompactAlbertAlgebra R` satisfies `CubicJordan.IsCubicJordan` and
     hence `IsCommJordan` (`instIsCommJordan`) and the cubic Hamilton--Cayley equation
     `mul_mul_self`, with `CommJordan.quadOp R A B = trace (A * B) • A -
     CubicJordan.freudenthalProd R A.adjoint B`, `(CommJordan.quadOp R A B).det =
     A.det ^ 2 * B.det`, and Jordan invertibility iff `IsUnit A.det` with unique inverse
     `(↑h.unit⁻¹: R) • A.adjoint`.
4. **Rank-one diagonal frame idempotents and separation witnesses
**:
   - Each `diagIdempotent R i` (`i: Fin 3`) is a rank-one idempotent and Freudenthal white point
     over any commutative ring `R`, accompanied by `[Nontrivial R]` separation witnesses.

## Main declarations

- `Quaternion.map_smul`, `Quaternion.normSq_map`, `TauCeti.CayleyDickson.map`,
  `TauCeti.CayleyDickson.normSq_map_quaternion`, `TauCeti.CayleyDickson.trace_map_quaternion`
- `TauCeti.CompactAlbertAlgebra.det`, `TauCeti.CompactAlbertAlgebra.spur`,
  `TauCeti.CompactAlbertAlgebra.adjoint`, `TauCeti.CompactAlbertAlgebra.traceBilin`,
  `TauCeti.CompactAlbertAlgebra.map`, `TauCeti.CompactAlbertAlgebra.adjoint_adjoint`,
  `TauCeti.CompactAlbertAlgebra.instCubicNorm`, `TauCeti.CompactAlbertAlgebra.det_springerQuadOp`
- `TauCeti.CompactAlbertAlgebra.instIsCubicJordan`,
  `TauCeti.CompactAlbertAlgebra.instIsCommJordan`, `TauCeti.CompactAlbertAlgebra.mul_mul_self`,
  `TauCeti.CompactAlbertAlgebra.quadOp_apply_eq`, `TauCeti.CompactAlbertAlgebra.det_quadOp`,
  `TauCeti.CompactAlbertAlgebra.isJordanInverse_iff_eq_inv_smul_adjoint`,
  `TauCeti.CompactAlbertAlgebra.isJordanInvertible_iff_isUnit_det`
- `TauCeti.CompactAlbertAlgebra.isRankOneIdempotent_diagIdempotent`,
  `TauCeti.CompactAlbertAlgebra.isFreudenthalPoint_diagIdempotent`,
  `TauCeti.CompactAlbertAlgebra.exists_det_eq_zero_and_adjoint_ne_zero`,
  `TauCeti.CompactAlbertAlgebra.exists_isRankOneIdempotent_and_not_isJordanInvertible`
-/

public section

open scoped Quaternion

/-! ### 1. Functorial base change of `ℍ[R]` and `TauCeti.CayleyDickson` -/

namespace Quaternion

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Definitional unfolding of `Quaternion.map`. -/
theorem map_def (φ : R →+* S) (q : ℍ[R]) :
    Quaternion.map φ q = ⟨φ q.re, φ q.imI, φ q.imJ, φ q.imK⟩ := by
  ext <;> simp

/-- `Quaternion.map φ` is `φ`-semilinear for scalar multiplication. -/
@[simp, grind =] theorem map_smul (φ : R →+* S) (r : R) (q : ℍ[R]) :
    Quaternion.map φ (r • q) = φ r • Quaternion.map φ q := by ext <;> simp

/-- `Quaternion.map φ` commutes with the quaternion norm squared `normSq`. -/
@[simp, grind =] theorem normSq_map (φ : R →+* S) (q : ℍ[R]) :
    normSq (Quaternion.map φ q) = φ (normSq q) := by simp [normSq_def']

end Quaternion

namespace TauCeti.CayleyDickson

section Map

variable {A B C : Type*} [NonAssocRing A] [StarRing A] [NonAssocRing B] [StarRing B]
  [NonAssocRing C] [StarRing C]

/-- Coordinatewise functoriality of `CayleyDickson` along an involution-preserving ring hom. -/
def map (f : A →+* B) (hf : ∀ a : A, f (star a) = star (f a)) :
    CayleyDickson A →+* CayleyDickson B where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [hf]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Definitional unfolding of `TauCeti.CayleyDickson.map`. -/
theorem map_def (f : A →+* B) (hf : ∀ a : A, f (star a) = star (f a)) (x : CayleyDickson A) :
    map f hf x = ⟨f x.fst, f x.snd⟩ := by rfl

/-- First half of `TauCeti.CayleyDickson.map f hf x`. -/
@[simp, grind =] theorem map_fst (f : A →+* B) (hf : ∀ a : A, f (star a) = star (f a))
    (x : CayleyDickson A) : (map f hf x).fst = f x.fst := by rfl

/-- Second half of `TauCeti.CayleyDickson.map f hf x`. -/
@[simp, grind =] theorem map_snd (f : A →+* B) (hf : ∀ a : A, f (star a) = star (f a))
    (x : CayleyDickson A) : (map f hf x).snd = f x.snd := by rfl

/-- `TauCeti.CayleyDickson.map` of the identity ring homomorphism is the identity. -/
@[simp] theorem map_id : map (RingHom.id A) (fun _ ↦ rfl) = RingHom.id (CayleyDickson A) := by
  ext <;> rfl

/-- `TauCeti.CayleyDickson.map` preserves composition of star-preserving ring homomorphisms. -/
@[simp] theorem map_comp (g : B →+* C) (hg : ∀ b : B, g (star b) = star (g b))
    (f : A →+* B) (hf : ∀ a : A, f (star a) = star (f a)) :
    map (g.comp f) (fun a ↦ by simp [hf, hg]) = (map g hg).comp (map f hf) := by ext <;> rfl

/-- `TauCeti.CayleyDickson.map f hf` commutes with `star`. -/
@[simp, grind =] theorem map_star (f : A →+* B) (hf : ∀ a : A, f (star a) = star (f a))
    (x : CayleyDickson A) : map f hf (star x) = star (map f hf x) := by ext <;> simp [hf]

end Map

section MapQuaternion

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change on `CayleyDickson ℍ[R]` is `φ`-semilinear for scalar multiplication. -/
@[simp, grind =] theorem map_quaternion_smul (φ : R →+* S) (r : R) (x : CayleyDickson ℍ[R]) :
    map (Quaternion.map φ) (Quaternion.map_star φ) (r • x) =
      φ r • map (Quaternion.map φ) (Quaternion.map_star φ) x := by ext <;> simp

/-- Functorial base change commutes with `CayleyDickson.normSq` on `CayleyDickson ℍ[R]`. -/
@[simp, grind =] theorem normSq_map_quaternion (φ : R →+* S) (x : CayleyDickson ℍ[R]) :
    normSq (map (Quaternion.map φ) (Quaternion.map_star φ) x) = φ (normSq x) := by
  simp [normSq_def]

/-- Functorial base change commutes with `CayleyDickson.trace` on `CayleyDickson ℍ[R]`. -/
@[grind =] theorem trace_map_quaternion (φ : R →+* S) (x : CayleyDickson ℍ[R]) :
    trace (map (Quaternion.map φ) (Quaternion.map_star φ) x) = φ (trace x) := by
  simp [trace_apply, map_ofNat]

end MapQuaternion

end TauCeti.CayleyDickson

/-! ### 2. Determinant, spur, adjoint, trace pairing, and base change on `CompactAlbertAlgebra` -/

namespace TauCeti.CompactAlbertAlgebra

section Defs

variable {R : Type*} [CommRing R]

/-- **The determinant** of `A : CompactAlbertAlgebra R` over any commutative ring `R`. -/
def det (A : CompactAlbertAlgebra R) : R :=
  A.diag 0 * A.diag 1 * A.diag 2 - A.diag 0 * CayleyDickson.normSq (A.offDiag 0)
    - A.diag 1 * CayleyDickson.normSq (A.offDiag 1) - A.diag 2 * CayleyDickson.normSq (A.offDiag 2)
    + CayleyDickson.trace (A.offDiag 0 * A.offDiag 1 * A.offDiag 2)

/-- Definitional unfolding of `TauCeti.CompactAlbertAlgebra.det`. -/
theorem det_def (A : CompactAlbertAlgebra R) :
    A.det = A.diag 0 * A.diag 1 * A.diag 2 - A.diag 0 * CayleyDickson.normSq (A.offDiag 0)
      - A.diag 1 * CayleyDickson.normSq (A.offDiag 1)
      - A.diag 2 * CayleyDickson.normSq (A.offDiag 2)
      + CayleyDickson.trace (A.offDiag 0 * A.offDiag 1 * A.offDiag 2) := by rfl

private lemma trace_mul_cycle {x y z : CayleyDickson ℍ[R]} :
    CayleyDickson.trace (x * y * z) = CayleyDickson.trace (z * x * y) := by
  rw [CayleyDickson.trace_mul_comm, CayleyDickson.trace_mul_assoc]

/-- Cyclic rotation invariance of `CompactAlbertAlgebra.det`. -/
theorem det_eq_rotate (A : CompactAlbertAlgebra R) (i : Fin 3) :
    A.det = A.diag i * A.diag (i + 1) * A.diag (i + 2)
      - A.diag i * CayleyDickson.normSq (A.offDiag i)
      - A.diag (i + 1) * CayleyDickson.normSq (A.offDiag (i + 1))
      - A.diag (i + 2) * CayleyDickson.normSq (A.offDiag (i + 2))
      + CayleyDickson.trace (A.offDiag i * A.offDiag (i + 1) * A.offDiag (i + 2)) := by
  have htr : CayleyDickson.trace (A.offDiag i * A.offDiag (i + 1) * A.offDiag (i + 2)) =
      CayleyDickson.trace (A.offDiag 0 * A.offDiag 1 * A.offDiag 2) := by
    fin_cases i
    · rfl
    · exact trace_mul_cycle
    · exact trace_mul_cycle.symm
  rw [htr, det_def]
  fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] <;>
    ring

/-- Determinant of `0 : CompactAlbertAlgebra R` is `0`. -/
@[simp, grind =] theorem det_zero : (0 : CompactAlbertAlgebra R).det = 0 := by simp [det_def]

/-- Determinant of `1 : CompactAlbertAlgebra R` is `1`. -/
@[simp, grind =] theorem det_one : (1 : CompactAlbertAlgebra R).det = 1 := by simp [det_def]

/-- Cubic homogeneity of `CompactAlbertAlgebra.det`: `det (r • A) = r ^ 3 * det A`. -/
@[simp, grind =] theorem det_smul (r : R) (A : CompactAlbertAlgebra R) :
    (r • A).det = r ^ 3 * A.det := by
  simp only [det_def, smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul,
    CayleyDickson.normSq_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul]; ring

/-- Determinant of `-A` equals `-A.det`. -/
@[simp, grind =] theorem det_neg (A : CompactAlbertAlgebra R) : (-A).det = -A.det := by
  rw [← neg_one_smul R A, det_smul]; ring

/-- **The quadratic spur** on `CompactAlbertAlgebra R` over any commutative ring `R`. -/
def spur (A : CompactAlbertAlgebra R) : R :=
  A.diag 0 * A.diag 1 + A.diag 1 * A.diag 2 + A.diag 2 * A.diag 0
    - CayleyDickson.normSq (A.offDiag 0) - CayleyDickson.normSq (A.offDiag 1)
    - CayleyDickson.normSq (A.offDiag 2)

/-- Definitional unfolding of `TauCeti.CompactAlbertAlgebra.spur`. -/
theorem spur_def (A : CompactAlbertAlgebra R) :
    A.spur = A.diag 0 * A.diag 1 + A.diag 1 * A.diag 2 + A.diag 2 * A.diag 0
      - CayleyDickson.normSq (A.offDiag 0) - CayleyDickson.normSq (A.offDiag 1)
      - CayleyDickson.normSq (A.offDiag 2) := by rfl

/-- Quadratic spur of `0 : CompactAlbertAlgebra R` is `0`. -/
@[simp, grind =] theorem spur_zero : (0 : CompactAlbertAlgebra R).spur = 0 := by simp [spur_def]

/-- Quadratic spur of `1 : CompactAlbertAlgebra R` is `3`. -/
@[simp, grind =] theorem spur_one : (1 : CompactAlbertAlgebra R).spur = 3 := by norm_num [spur_def]

/-- Quadratic homogeneity of `CompactAlbertAlgebra.spur`: `spur (r • A) = r ^ 2 * spur A`. -/
@[simp, grind =] theorem spur_smul (r : R) (A : CompactAlbertAlgebra R) :
    (r • A).spur = r ^ 2 * A.spur := by
  simp only [spur_def, smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul,
    CayleyDickson.normSq_smul]; ring

/-- Quadratic spur of `-A` equals `A.spur`. -/
@[simp, grind =] theorem spur_neg (A : CompactAlbertAlgebra R) : (-A).spur = A.spur := by
  rw [← neg_one_smul R A, spur_smul]; ring

/-- **The Freudenthal adjoint** `A^#` on `CompactAlbertAlgebra R` over any commutative ring `R`. -/
@[irreducible]
def adjoint (A : CompactAlbertAlgebra R) : CompactAlbertAlgebra R :=
  ⟨fun i ↦ A.diag (i + 1) * A.diag (i + 2) - CayleyDickson.normSq (A.offDiag i),
    fun i ↦ -A.diag i • A.offDiag i + star (A.offDiag (i + 1) * A.offDiag (i + 2))⟩

/-- Definitional unfolding of `TauCeti.CompactAlbertAlgebra.adjoint`. -/
theorem adjoint_def (A : CompactAlbertAlgebra R) :
    A.adjoint = ⟨fun i ↦ A.diag (i + 1) * A.diag (i + 2) - CayleyDickson.normSq (A.offDiag i),
      fun i ↦ -A.diag i • A.offDiag i + star (A.offDiag (i + 1) * A.offDiag (i + 2))⟩ := by
  rw [adjoint.eq_1]

/-- `i`-th diagonal entry of the Freudenthal adjoint `A.adjoint`. -/
@[simp, grind =] theorem adjoint_diag (A : CompactAlbertAlgebra R) (i : Fin 3) :
    A.adjoint.diag i = A.diag (i + 1) * A.diag (i + 2) - CayleyDickson.normSq (A.offDiag i) := by
  rw [adjoint_def]

/-- `i`-th off-diagonal octonion entry of the Freudenthal adjoint `A.adjoint`. -/
@[simp, grind =] theorem adjoint_offDiag (A : CompactAlbertAlgebra R) (i : Fin 3) :
    A.adjoint.offDiag i =
      -A.diag i • A.offDiag i + star (A.offDiag (i + 1) * A.offDiag (i + 2)) := by
  rw [adjoint_def]

end Defs

/-- Symmetric `R`-bilinear trace pairing on `CompactAlbertAlgebra R` over any commutative ring
`R`. -/
def traceBilin (R : Type*) [CommRing R] : LinearMap.BilinForm R (CompactAlbertAlgebra R) :=
  LinearMap.mk₂ R (fun A B ↦ ∑ i : Fin 3, A.diag i * B.diag i +
      ∑ i : Fin 3, CayleyDickson.trace (A.offDiag i * star (B.offDiag i)))
    (fun _ _ _ ↦ by
      simp only [add_diag, add_offDiag, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
      abel)
    (fun _ _ _ ↦ by
      simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, mul_assoc,
        smul_mul_assoc, map_smul, ← Finset.mul_sum, mul_add])
    (fun _ _ _ ↦ by
      simp only [add_diag, add_offDiag, Pi.add_apply, mul_add, star_add, map_add,
        Finset.sum_add_distrib]; abel)
    (fun _ _ _ ↦ by
      simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        CayleyDickson.star_smul, mul_smul_comm, map_smul, ← Finset.mul_sum, mul_add])

/-- Definitional evaluation formula for `TauCeti.CompactAlbertAlgebra.traceBilin`. -/
@[simp, grind =] theorem traceBilin_apply {R : Type*} [CommRing R] (A B : CompactAlbertAlgebra R) :
    traceBilin R A B = ∑ i : Fin 3, A.diag i * B.diag i +
      ∑ i : Fin 3, CayleyDickson.trace (A.offDiag i * star (B.offDiag i)) := by rfl

section MapLemmas

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Functorial base change of `CompactAlbertAlgebra` along `φ : R →+* S`. -/
def map (φ : R →+* S) : CompactAlbertAlgebra R →+ CompactAlbertAlgebra S where
  toFun A := ⟨fun i ↦ φ (A.diag i),
    fun i ↦ CayleyDickson.map (Quaternion.map φ) (Quaternion.map_star φ) (A.offDiag i)⟩
  map_zero' := by ext <;> simp
  map_add' A B := by ext <;> simp

/-- Definitional unfolding of `TauCeti.CompactAlbertAlgebra.map`. -/
theorem map_def (φ : R →+* S) (A : CompactAlbertAlgebra R) :
    map φ A = ⟨fun i ↦ φ (A.diag i),
      fun i ↦ CayleyDickson.map (Quaternion.map φ) (Quaternion.map_star φ)
        (A.offDiag i)⟩ := by rfl

/-- `i`-th diagonal entry of the base-changed matrix `CompactAlbertAlgebra.map φ A`. -/
@[simp, grind =] theorem map_diag (φ : R →+* S) (A : CompactAlbertAlgebra R) (i : Fin 3) :
    (map φ A).diag i = φ (A.diag i) := by rfl

/-- `i`-th off-diagonal octonion entry of `CompactAlbertAlgebra.map φ A`. -/
@[simp, grind =] theorem map_offDiag (φ : R →+* S) (A : CompactAlbertAlgebra R) (i : Fin 3) :
    (map φ A).offDiag i =
      CayleyDickson.map (Quaternion.map φ) (Quaternion.map_star φ) (A.offDiag i) := by rfl

/-- Base change along `RingHom.id R` is the identity on `CompactAlbertAlgebra R`. -/
@[simp] theorem map_id : map (RingHom.id R) = AddMonoidHom.id (CompactAlbertAlgebra R) := by
  ext A : 1
  exact CompactAlbertAlgebra.ext (funext fun _ ↦ rfl) (funext fun _ ↦ by ext <;> simp)

/-- Base change `CompactAlbertAlgebra.map` preserves composition of ring homomorphisms. -/
@[simp] theorem map_comp (ψ : S →+* T) (φ : R →+* S) :
    CompactAlbertAlgebra.map (ψ.comp φ) =
      (CompactAlbertAlgebra.map ψ).comp (CompactAlbertAlgebra.map φ) := by
  ext A : 1
  exact CompactAlbertAlgebra.ext (funext fun _ ↦ rfl) (funext fun _ ↦ by ext <;> simp)

/-- Base change `CompactAlbertAlgebra.map φ` preserves the basepoint `1`. -/
@[simp, grind =] theorem map_one (φ : R →+* S) : map φ (1 : CompactAlbertAlgebra R) = 1 :=
  CompactAlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Base change `CompactAlbertAlgebra.map φ` is `φ`-semilinear for scalar multiplication. -/
@[simp, grind =] theorem map_smul (φ : R →+* S) (r : R) (A : CompactAlbertAlgebra R) :
    map φ (r • A) = φ r • map φ A :=
  CompactAlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Base change commutes with `CompactAlbertAlgebra.det`. -/
@[simp, grind =] theorem det_map (φ : R →+* S) (A : CompactAlbertAlgebra R) :
    (map φ A).det = φ A.det := by
  simp only [det_def, map_diag, map_offDiag, CayleyDickson.normSq_map_quaternion, ← map_mul,
    CayleyDickson.trace_map_quaternion, map_add, map_sub]

/-- Base change commutes with `CompactAlbertAlgebra.spur`. -/
@[simp, grind =] theorem spur_map (φ : R →+* S) (A : CompactAlbertAlgebra R) :
    (map φ A).spur = φ A.spur := by simp [spur_def]

/-- Base change commutes with `CompactAlbertAlgebra.trace`. -/
@[grind =] theorem trace_map (φ : R →+* S) (A : CompactAlbertAlgebra R) :
    (map φ A).trace = φ A.trace := by simp [trace_apply]

/-- Base change commutes with `CompactAlbertAlgebra.adjoint`. -/
@[simp, grind =] theorem adjoint_map (φ : R →+* S) (A : CompactAlbertAlgebra R) :
    (map φ A).adjoint = map φ A.adjoint :=
  CompactAlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Base change commutes with `CompactAlbertAlgebra.traceBilin`. -/
@[grind =] theorem traceBilin_map (φ : R →+* S) (A B : CompactAlbertAlgebra R) :
    traceBilin S (map φ A) (map φ B) = φ (traceBilin R A B) := by
  simp only [traceBilin_apply, map_diag, map_offDiag, ← CayleyDickson.map_star, ← map_mul,
    CayleyDickson.trace_map_quaternion, map_add, map_sum]

end MapLemmas

/-! ### 3. Springer--McCrimmon cubic norm structure on `CompactAlbertAlgebra` -/

section CubicNormProofs

private lemma normSq_add_eq {R : Type*} [CommRing R] (x y : CayleyDickson ℍ[R]) :
    CayleyDickson.normSq (x + y) = CayleyDickson.normSq x + CayleyDickson.normSq y +
      CayleyDickson.trace (x * star y) := by
  rw [CayleyDickson.normSq_add, ← CayleyDickson.trace_apply]

private lemma trace_star_mul_star {R : Type*} [CommRing R] (x y : CayleyDickson ℍ[R]) :
    CayleyDickson.trace (star x * star y) = CayleyDickson.trace (y * x) := by
  rw [← star_mul, CayleyDickson.trace_star]

private lemma fp_eq {R : Type*} [CommRing R] (A B : CompactAlbertAlgebra R) :
    (A + B).adjoint - A.adjoint - B.adjoint =
      ⟨fun i ↦ A.diag (i + 1) * B.diag (i + 2) + B.diag (i + 1) * A.diag (i + 2) -
          CayleyDickson.trace (A.offDiag i * star (B.offDiag i)),
        fun i ↦ -A.diag i • B.offDiag i - B.diag i • A.offDiag i +
          star (A.offDiag (i + 1) * B.offDiag (i + 2) +
            B.offDiag (i + 1) * A.offDiag (i + 2))⟩ := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [sub_diag, add_diag, add_offDiag, adjoint_diag, Pi.sub_apply, Pi.add_apply,
      normSq_add_eq]; ring
  · simp only [sub_offDiag, add_offDiag, add_diag, adjoint_offDiag, Pi.sub_apply, Pi.add_apply,
      add_mul, mul_add, star_add]; module

private lemma adjoint_smul_aux {R : Type*} [CommRing R] (r : R) (A : CompactAlbertAlgebra R) :
    (r • A).adjoint = r ^ 2 • A.adjoint :=
  CompactAlbertAlgebra.ext (funext fun _ ↦ by simp [CayleyDickson.normSq_smul]; ring)
    (funext fun _ ↦ by
      simp only [adjoint_offDiag, smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul,
        smul_mul_assoc, mul_smul_comm, smul_smul, CayleyDickson.star_smul]; module)

private lemma fp_add_left_aux {R : Type*} [CommRing R] (A B C : CompactAlbertAlgebra R) :
    (A + B + C).adjoint - (A + B).adjoint - C.adjoint =
      ((A + C).adjoint - A.adjoint - C.adjoint) + ((B + C).adjoint - B.adjoint - C.adjoint) := by
  rw [fp_eq (A + B) C, fp_eq A C, fp_eq B C]
  refine CompactAlbertAlgebra.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
  · simp only [add_diag, add_offDiag, Pi.add_apply, add_mul, map_add]; ring
  · simp only [add_diag, add_offDiag, Pi.add_apply, add_mul, mul_add, star_add]; module

private lemma fp_smul_left_aux {R : Type*} [CommRing R] (r : R) (A B : CompactAlbertAlgebra R) :
    (r • A + B).adjoint - (r • A).adjoint - B.adjoint =
      r • ((A + B).adjoint - A.adjoint - B.adjoint) := by
  rw [fp_eq (r • A) B, fp_eq A B]
  refine CompactAlbertAlgebra.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
  · simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, smul_mul_assoc,
      LinearMap.map_smul]; ring
  · simp only [smul_diag, smul_offDiag, Pi.smul_apply, smul_eq_mul, smul_mul_assoc,
      mul_smul_comm, star_add, CayleyDickson.star_smul]; module

private lemma traceBilin_symm_aux {R : Type*} [CommRing R] (A B : CompactAlbertAlgebra R) :
    traceBilin R A B = traceBilin R B A := by
  simp only [traceBilin_apply]; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ CayleyDickson.trace_mul_star_comm _ _

private lemma det_add_aux {R : Type*} [CommRing R] (A B : CompactAlbertAlgebra R) :
    (A + B).det = A.det + traceBilin R A.adjoint B + traceBilin R A B.adjoint + B.det := by
  simp only [det_def, traceBilin_apply, adjoint_diag, adjoint_offDiag, add_diag, add_offDiag,
    Pi.add_apply, normSq_add_eq, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add,
    add_mul, mul_add, neg_smul, neg_mul, mul_neg, star_add, star_neg, star_star,
    CayleyDickson.star_smul, smul_mul_assoc, mul_smul_comm, map_add, map_neg, LinearMap.map_smul,
    smul_eq_mul, trace_star_mul_star, ← CayleyDickson.trace_mul_assoc,
    fun u v ↦ @trace_mul_cycle R _ u v (A.offDiag 0),
    fun u v ↦ @trace_mul_cycle R _ u v (B.offDiag 0),
    fun u v ↦ (@trace_mul_cycle R _ (A.offDiag 0) v u).symm,
    fun u v ↦ (@trace_mul_cycle R _ (B.offDiag 0) v u).symm]
  ring

private lemma traceBilin_adjoint_self_aux {R : Type*} [CommRing R] (A : CompactAlbertAlgebra R) :
    traceBilin R A.adjoint A = 3 * A.det := by
  simp only [det_def, traceBilin_apply, adjoint_diag, adjoint_offDiag, Fin.sum_univ_three,
    Fin.isValue, Fin.reduceAdd, zero_add, add_mul, neg_smul, neg_mul, smul_mul_assoc,
    CayleyDickson.trace_mul_star_self, trace_star_mul_star, map_add, map_neg, LinearMap.map_smul,
    smul_eq_mul, ← CayleyDickson.trace_mul_assoc,
    fun u v ↦ @trace_mul_cycle R _ u v (A.offDiag 0),
    fun u v ↦ (@trace_mul_cycle R _ (A.offDiag 0) v u).symm]
  ring

/-- **Iterated Freudenthal adjoint law** on `CompactAlbertAlgebra R`: $(A^\#)^\# = (\det A) A$. -/
theorem adjoint_adjoint {R : Type*} [CommRing R] (A : CompactAlbertAlgebra R) :
    A.adjoint.adjoint = A.det • A := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [adjoint_diag, adjoint_offDiag, smul_diag, Pi.smul_apply, smul_eq_mul,
      TauCeti.add_one_add_one_fin_three, TauCeti.add_one_add_two_fin_three,
      TauCeti.add_two_add_one_fin_three, TauCeti.add_two_add_two_fin_three]
    have hns : CayleyDickson.normSq (-A.diag i • A.offDiag i) =
        A.diag i ^ 2 * CayleyDickson.normSq (A.offDiag i) := by
      simpa using CayleyDickson.normSq_smul (A.offDiag i) (-A.diag i)
    rw [normSq_add_eq, hns, CayleyDickson.normSq_star, CayleyDickson.normSq_mul, neg_smul,
      neg_mul, smul_mul_assoc, star_star, map_neg, LinearMap.map_smul, smul_eq_mul,
      ← CayleyDickson.trace_mul_assoc, det_eq_rotate A i]
    ring
  · simp only [adjoint_diag, adjoint_offDiag, smul_offDiag, Pi.smul_apply,
      TauCeti.add_one_add_one_fin_three, TauCeti.add_one_add_two_fin_three,
      TauCeti.add_two_add_one_fin_three, TauCeti.add_two_add_two_fin_three]
    set x0 := A.offDiag i; set x1 := A.offDiag (i + 1); set x2 := A.offDiag (i + 2)
    have hprod : star ((-A.diag (i + 1) • x1 + star (x2 * x0)) *
        (-A.diag (i + 2) • x2 + star (x0 * x1))) =
        (A.diag (i + 1) * A.diag (i + 2)) • star (x1 * x2) -
          (A.diag (i + 1) * CayleyDickson.normSq x1) • x0 -
          (A.diag (i + 2) * CayleyDickson.normSq x2) • x0 +
          (x0 * x1) * (x2 * x0) := by
      simp only [add_mul, mul_add, neg_smul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg,
        smul_smul, star_mul, star_star, star_add, star_neg, CayleyDickson.star_smul,
        CayleyDickson.star_mul_mul_left, CayleyDickson.mul_mul_star_right]
      module
    have hmouf : (x0 * x1) * (x2 * x0) =
        CayleyDickson.trace (x0 * x1 * x2) • x0 - CayleyDickson.normSq x0 • star (x1 * x2) := by
      rw [CayleyDickson.moufang_middle, CayleyDickson.flexible x0 (x1 * x2)]
      have htr : x1 * x2 * x0 = CayleyDickson.trace (x1 * x2 * x0) • 1 - star (x1 * x2 * x0) := by
        rw [CayleyDickson.star_eq_trace_smul_one_sub]; abel
      have hcyc : CayleyDickson.trace (x1 * x2 * x0) = CayleyDickson.trace (x0 * x1 * x2) := by
        rw [CayleyDickson.trace_mul_comm, ← CayleyDickson.trace_mul_assoc]
      rw [htr, hcyc, mul_sub, mul_smul_comm, mul_one, star_mul, CayleyDickson.mul_star_mul_left]
    rw [hprod, hmouf, det_eq_rotate A i]; module

private abbrev Poly54Z := MvPolynomial (Fin 54) ℤ

private abbrev Poly54Q := MvPolynomial (Fin 54) ℚ

private def cdFromFun {S : Type*} [Zero S] [One S] [Neg S] (f : Fin 8 → S) :
    CayleyDickson ℍ[S] := ⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩⟩

private def cdToFun {S : Type*} [Zero S] [One S] [Neg S] (x : CayleyDickson ℍ[S]) : Fin 8 → S :=
  ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK, x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK]

private def fromFun27 {S : Type*} [CommRing S] (f : Fin 27 → S) : CompactAlbertAlgebra S :=
  ⟨fun i ↦ f ⟨i.val, by omega⟩,
    fun i ↦ cdFromFun (fun k ↦ f ⟨3 + 8 * i.val + k.val, by omega⟩)⟩

private def toFun27 {S : Type*} [CommRing S] (A : CompactAlbertAlgebra S) (m : Fin 27) : S :=
  if hm : m.val < 3 then A.diag ⟨m.val, hm⟩
  else cdToFun (A.offDiag ⟨(m.val - 3) / 8, by omega⟩) ⟨(m.val - 3) % 8, by omega⟩

private lemma fromFun27_toFun27 {S : Type*} [CommRing S] (A : CompactAlbertAlgebra S) :
    fromFun27 (toFun27 A) = A := by
  refine CompactAlbertAlgebra.ext (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ ?_)
  dsimp only [fromFun27]
  refine Eq.trans ?_ (by ext <;> rfl : cdFromFun (cdToFun (A.offDiag i)) = A.offDiag i)
  congr 1; funext k; fin_cases i <;> fin_cases k <;> rfl

private noncomputable def genAZ : CompactAlbertAlgebra Poly54Z :=
  fromFun27 (fun m ↦ MvPolynomial.X (Fin.castAdd 27 m))

private noncomputable def genBZ : CompactAlbertAlgebra Poly54Z :=
  fromFun27 (fun m ↦ MvPolynomial.X (Fin.natAdd 27 m))

private lemma exists_eval_gen {R : Type*} [CommRing R] (A B : CompactAlbertAlgebra R) :
    ∃ φ : Poly54Z →+* R, map φ genAZ = A ∧ map φ genBZ = B := by
  let φ : Poly54Z →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Fin.append (toFun27 A) (toFun27 B))
  have hmap : ∀ f : Fin 27 → Poly54Z, map φ (fromFun27 f) = fromFun27 (fun m ↦ φ (f m)) :=
    fun f ↦ CompactAlbertAlgebra.ext (funext fun _ ↦ rfl)
      (funext fun _ ↦ by ext <;> simp [fromFun27, cdFromFun])
  refine ⟨φ, ?_, ?_⟩
  · rw [genAZ, hmap]; refine Eq.trans ?_ (fromFun27_toFun27 A)
    congr 1; funext m; rw [MvPolynomial.eval₂Hom_X', Fin.append_left]
  · rw [genBZ, hmap]; refine Eq.trans ?_ (fromFun27_toFun27 B)
    congr 1; funext m; rw [MvPolynomial.eval₂Hom_X', Fin.append_right]

private lemma universal_identities (R : Type*) [CommRing R] :
    (∀ A : CompactAlbertAlgebra R, A.adjoint.det = A.det ^ 2) ∧
    (∀ A B : CompactAlbertAlgebra R,
      (A.adjoint + ((A + B).adjoint - A.adjoint - B.adjoint)).adjoint -
          A.adjoint.adjoint - ((A + B).adjoint - A.adjoint - B.adjoint).adjoint =
        A.det • B + traceBilin R A.adjoint B • A) ∧
    (∀ A B : CompactAlbertAlgebra R,
      (A + ((A.adjoint + B).adjoint - A.adjoint.adjoint - B.adjoint)).adjoint -
          A.adjoint - ((A.adjoint + B).adjoint - A.adjoint.adjoint - B.adjoint).adjoint =
        A.det • B + traceBilin R A B • A.adjoint) ∧
    (∀ A B : CompactAlbertAlgebra R,
      ((A + B).adjoint - A.adjoint - B.adjoint).adjoint +
          ((A.adjoint + B.adjoint).adjoint - A.adjoint.adjoint - B.adjoint.adjoint) =
        traceBilin R A.adjoint B • B + traceBilin R A B.adjoint • A) := by
  let ι : Poly54Z →+* Poly54Q := MvPolynomial.map (Int.castRingHom ℚ)
  have hι : Function.Injective ι :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hmapQ_inj : Function.Injective (map ι) := fun _ _ h ↦
    CompactAlbertAlgebra.ext
      (funext fun i ↦ hι (congrFun (congrArg CompactAlbertAlgebra.diag h) i))
      (funext fun i ↦ by
        have hi := congrFun (congrArg CompactAlbertAlgebra.offDiag h) i
        have h1 := congrArg CayleyDickson.fst hi; have h2 := congrArg CayleyDickson.snd hi
        exact CayleyDickson.ext
          (QuaternionAlgebra.ext (hι (by simpa using congrArg QuaternionAlgebra.re h1))
            (hι (by simpa using congrArg QuaternionAlgebra.imI h1))
            (hι (by simpa using congrArg QuaternionAlgebra.imJ h1))
            (hι (by simpa using congrArg QuaternionAlgebra.imK h1)))
          (QuaternionAlgebra.ext (hι (by simpa using congrArg QuaternionAlgebra.re h2))
            (hι (by simpa using congrArg QuaternionAlgebra.imI h2))
            (hι (by simpa using congrArg QuaternionAlgebra.imJ h2))
            (hι (by simpa using congrArg QuaternionAlgebra.imK h2))))
  have hgenA : genAZ.det ≠ 0 := fun h ↦ by
    obtain ⟨ψ, h1, -⟩ := exists_eval_gen (1 : CompactAlbertAlgebra ℤ) 0
    have hdet : ψ genAZ.det = 1 := by rw [← det_map, h1, det_one]
    rw [h, map_zero] at hdet; exact zero_ne_one hdet
  exact CubicJordan.universal_cubicNorm_identities
    (NP := det) (adjP := adjoint) (tfP := traceBilin Poly54Z)
    (NQ := det) (adjQ := adjoint) (tfQ := traceBilin Poly54Q)
    (NR := det) (adjR := adjoint) (tfR := traceBilin R)
    hι (map ι) hmapQ_inj (map_smul ι) (det_map ι) (adjoint_map ι) (traceBilin_map ι)
    adjoint_smul_aux fp_add_left_aux fp_smul_left_aux traceBilin_symm_aux det_smul det_add_aux
    traceBilin_adjoint_self_aux adjoint_adjoint genAZ genBZ hgenA
    map map_smul det_map adjoint_map traceBilin_map exists_eval_gen

/-- **Springer--McCrimmon cubic norm structure** on `TauCeti.CompactAlbertAlgebra R` over any
commutative ring `R` (including characteristic `2` and `3`). -/
instance instCubicNorm (R : Type*) [CommRing R] :
    CubicJordan.CubicNorm R (CompactAlbertAlgebra R) :=
  { norm := det
    adjoint := adjoint
    traceForm := traceBilin R
    norm_one := det_one
    norm_smul := det_smul
    adjoint_one := by
      exact CompactAlbertAlgebra.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
    adjoint_smul := fun r A ↦ by exact adjoint_smul_aux r A
    freudenthal_add_left := fun A B C ↦ by exact fp_add_left_aux A B C
    freudenthal_smul_left := fun r A B ↦ by exact fp_smul_left_aux r A B
    traceForm_symm := fun A B ↦ by exact traceBilin_symm_aux A B
    traceForm_one_one := by simp [traceBilin_apply]
    one_freudenthal := fun A ↦ by
      rw [fp_eq]
      refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun _ ↦ ?_)
      · simp only [sub_diag, smul_diag, one_diag, one_offDiag, traceBilin_apply, Pi.sub_apply,
          Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul, zero_mul, map_zero,
          add_zero, one_mul, mul_one, TauCeti.sum_fin_three_rotate _ i]; ring
      · simp only [sub_offDiag, smul_offDiag, one_diag, one_offDiag, Pi.sub_apply, Pi.one_apply,
          Pi.zero_apply, zero_mul, mul_zero, add_zero, star_zero, smul_zero, zero_sub]; module
    norm_add := fun A B ↦ by exact det_add_aux A B
    traceForm_adjoint_self := fun A ↦ by exact traceBilin_adjoint_self_aux A
    norm_adjoint := by exact (universal_identities R).1
    adjoint_adjoint := adjoint_adjoint
    adjoint_freudenthal_self := by exact (universal_identities R).2.1
    freudenthal_adjoint_self := by exact (universal_identities R).2.2.1
    adjoint_freudenthal_add := by exact (universal_identities R).2.2.2 }

end CubicNormProofs

section CubicBridges

variable {R : Type*} [CommRing R]

/-- `CubicJordan.norm` on `CompactAlbertAlgebra R` equals `CompactAlbertAlgebra.det`. -/
@[simp, grind =] theorem cubicNorm_eq_det (A : CompactAlbertAlgebra R) :
    CubicJordan.norm R A = A.det := by rw [CubicJordan.norm_def]; rfl

/-- `CubicJordan.adjoint` on `CompactAlbertAlgebra R` equals `CompactAlbertAlgebra.adjoint`. -/
@[simp, grind =] theorem cubicAdjoint_eq_adjoint (A : CompactAlbertAlgebra R) :
    CubicJordan.adjoint R A = A.adjoint := by rw [CubicJordan.adjoint_def]; rfl

/-- `CubicJordan.traceForm` on `CompactAlbertAlgebra R` equals `traceBilin`. -/
@[simp, grind =] theorem cubicTraceForm_eq_traceBilin (A B : CompactAlbertAlgebra R) :
    CubicJordan.traceForm R A B = traceBilin R A B := by rw [CubicJordan.traceForm_def]; rfl

/-- `CubicJordan.trace` on `CompactAlbertAlgebra R` equals `CompactAlbertAlgebra.trace`. -/
@[simp, grind =] theorem cubicTrace_eq_trace (A : CompactAlbertAlgebra R) :
    CubicJordan.trace R A = A.trace := by
  rw [CubicJordan.trace_apply, cubicTraceForm_eq_traceBilin, traceBilin_apply, trace_apply]; simp

/-- `CubicJordan.spur` on `CompactAlbertAlgebra R` equals `CompactAlbertAlgebra.spur`. -/
@[simp, grind =] theorem cubicSpur_eq_spur (A : CompactAlbertAlgebra R) :
    CubicJordan.spur R A = A.spur := by
  simp only [CubicJordan.spur_def, cubicAdjoint_eq_adjoint, cubicTraceForm_eq_traceBilin,
    traceBilin_apply, one_diag, one_offDiag, adjoint_diag, Pi.one_apply, Pi.zero_apply, one_mul,
    zero_mul, map_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_three, Fin.isValue,
    Fin.reduceAdd, zero_add, spur_def]; ring

/-- Functorial base change commutes with `CubicJordan.freudenthalProd` on `CompactAlbertAlgebra`. -/
@[simp, grind =] theorem freudenthalProd_map {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : CompactAlbertAlgebra R) : CubicJordan.freudenthalProd S (map φ A) (map φ B) =
      map φ (CubicJordan.freudenthalProd R A B) := by
  simp only [CubicJordan.freudenthalProd_def, cubicAdjoint_eq_adjoint, ← map_add, adjoint_map,
    map_sub]

/-- Functorial base change commutes with `CubicJordan.springerQuadOp` on `CompactAlbertAlgebra`. -/
@[grind =] theorem springerQuadOp_map {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : CompactAlbertAlgebra R) : CubicJordan.springerQuadOp S (map φ A) (map φ B) =
      map φ (CubicJordan.springerQuadOp R A B) := by
  simp only [CubicJordan.springerQuadOp_apply, cubicTraceForm_eq_traceBilin,
    cubicAdjoint_eq_adjoint, traceBilin_map, adjoint_map, freudenthalProd_map, map_sub, map_smul]

/-- **Universal determinant multiplicativity of Springer's quadratic operator** on
`CompactAlbertAlgebra R` over every commutative ring `R` (including characteristic `2` and `3`):
$\det(U_A(B)) = (\det A)^2 \det B$. -/
theorem det_springerQuadOp (A B : CompactAlbertAlgebra R) :
    (CubicJordan.springerQuadOp R A B).det = A.det ^ 2 * B.det := by
  let ι : Poly54Z →+* Poly54Q := MvPolynomial.map (Int.castRingHom ℚ)
  simpa only [cubicNorm_eq_det] using CubicJordan.universal_norm_springerQuadOp (ι := ι)
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
    (map ι) (fun x ↦ by simp only [cubicNorm_eq_det, det_map]) (springerQuadOp_map ι)
    genAZ genBZ map (fun φ x ↦ by simp only [cubicNorm_eq_det, det_map]) springerQuadOp_map
    exists_eval_gen A B

end CubicBridges

/-! ### 4. Compatible cubic Jordan algebra, Jordan identity, and rank-one diagonal idempotents -/

/-- When `2` is invertible in `R`, `TauCeti.CompactAlbertAlgebra R` is a compatible cubic Jordan
algebra. -/
instance instIsCubicJordan (R : Type*) [CommRing R] [Invertible (2 : R)] :
    CubicJordan.IsCubicJordan R (CompactAlbertAlgebra R) where
  two_smul_mul A B := by
    have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
    rw [CubicJordan.freudenthalProd_def, cubicAdjoint_eq_adjoint, cubicAdjoint_eq_adjoint,
      cubicAdjoint_eq_adjoint, fp_eq, cubicTrace_eq_trace, cubicTrace_eq_trace,
      cubicTraceForm_eq_traceBilin]
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [smul_diag, mul_diag, add_diag, sub_diag, one_diag, traceBilin_apply, trace_apply,
        Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul,
        TauCeti.sum_fin_three_rotate _ i]
      linear_combination
        (CayleyDickson.trace (A.offDiag (i + 1) * star (B.offDiag (i + 1))) +
          CayleyDickson.trace (A.offDiag (i + 2) * star (B.offDiag (i + 2)))) * h2
    · rw [smul_offDiag, Pi.smul_apply, mul_offDiag, smul_smul, h2, one_smul]
      simp only [add_offDiag, sub_offDiag, smul_offDiag, one_offDiag, trace_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, sub_zero,
        TauCeti.sum_fin_three_rotate _ i]; module

/-- **The compact Albert algebra is a commutative Jordan algebra**:
`(A ∘ B) ∘ (A ∘ A) = A ∘ (B ∘ (A ∘ A))`. -/
instance instIsCommJordan (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsCommJordan (CompactAlbertAlgebra R) :=
  CubicJordan.IsCubicJordan.toIsCommJordan R

section CompatibleJordan

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- **The cubic Hamilton--Cayley equation of the compact Albert algebra**:
`A ∘ (A ∘ A) = T(A) • (A ∘ A) - S(A) • A + det A • 1`. -/
theorem mul_mul_self (A : CompactAlbertAlgebra R) :
    A * (A * A) = trace A • (A * A) - A.spur • A + A.det • 1 := by
  simpa only [cubicTrace_eq_trace, cubicSpur_eq_spur, cubicNorm_eq_det] using
    CubicJordan.mul_mul_self R A

/-- Formula $U_A(B) = T(A \circ B) A - A^\# \times B$ for `CommJordan.quadOp` on
`CompactAlbertAlgebra R`. -/
theorem quadOp_apply_eq (A B : CompactAlbertAlgebra R) :
    CommJordan.quadOp R A B = trace (A * B) • A - CubicJordan.freudenthalProd R A.adjoint B := by
  rw [CubicJordan.quadOp_apply_eq, ← CubicJordan.trace_mul_eq_traceForm, cubicTrace_eq_trace,
    cubicAdjoint_eq_adjoint]

/-- Determinant multiplicativity $\det(U_A(B)) = (\det A)^2 \det B$ for `CommJordan.quadOp` on
`CompactAlbertAlgebra R` (valid even in characteristic `3`). -/
theorem det_quadOp (A B : CompactAlbertAlgebra R) :
    (CommJordan.quadOp R A B).det = A.det ^ 2 * B.det := by
  rw [CubicJordan.quadOp_eq_springerQuadOp, det_springerQuadOp]

/-- **Sharp Jordan inverse characterization** on `CompactAlbertAlgebra R`. -/
theorem isJordanInverse_iff_eq_inv_smul_adjoint (A B : CompactAlbertAlgebra R) :
    CommJordan.IsJordanInverse R A B ↔
      ∃ h : IsUnit A.det, B = (↑h.unit⁻¹ : R) • A.adjoint := by
  simpa only [cubicNorm_eq_det, cubicAdjoint_eq_adjoint] using
    CubicJordan.isJordanInverse_iff_eq_inv_smul_adjoint R A B

/-- **Sharp Jordan invertibility criterion** on `CompactAlbertAlgebra R`: `IsUnit A.det`. -/
theorem isJordanInvertible_iff_isUnit_det (A : CompactAlbertAlgebra R) :
    CommJordan.IsJordanInvertible R A ↔ IsUnit A.det := by
  simpa only [cubicNorm_eq_det] using CubicJordan.isJordanInvertible_iff_isUnit_norm R A

end CompatibleJordan

/-- The Freudenthal adjoint of every diagonal frame idempotent `diagIdempotent R i` vanishes. -/
@[simp, grind =] theorem adjoint_diagIdempotent {R : Type*} [CommRing R] (i : Fin 3) :
    (CompactAlbertAlgebra.diagIdempotent R i).adjoint = 0 :=
  CompactAlbertAlgebra.ext (funext fun k ↦ by fin_cases i <;> fin_cases k <;> simp)
    (funext fun _ ↦ by simp)

/-- Each diagonal frame element `diagIdempotent R i` is a rank-one idempotent in
`CompactAlbertAlgebra R` over any commutative ring `R`. -/
theorem isRankOneIdempotent_diagIdempotent (R : Type*) [CommRing R] (i : Fin 3) :
    CubicJordan.IsRankOneIdempotent R (CompactAlbertAlgebra.diagIdempotent R i) := by
  rw [CubicJordan.isRankOneIdempotent_iff, cubicAdjoint_eq_adjoint, cubicTrace_eq_trace]
  exact ⟨adjoint_diagIdempotent i, trace_diagIdempotent i⟩

/-- Each diagonal frame element `diagIdempotent R i` is a Freudenthal white point in
`CompactAlbertAlgebra R` over any commutative ring `R`. -/
theorem isFreudenthalPoint_diagIdempotent (R : Type*) [CommRing R] (i : Fin 3) :
    CubicJordan.IsFreudenthalPoint R (CompactAlbertAlgebra.diagIdempotent R i) :=
  (isRankOneIdempotent_diagIdempotent R i).isFreudenthalPoint

/-- Over any commutative ring `R`, `CompactAlbertAlgebra R` admits rank-one idempotents. -/
theorem exists_isRankOneIdempotent (R : Type*) [CommRing R] :
    ∃ E : CompactAlbertAlgebra R, CubicJordan.IsRankOneIdempotent R E :=
  ⟨diagIdempotent R 0, isRankOneIdempotent_diagIdempotent R 0⟩

/-- Over any nontrivial commutative ring `R`, `CompactAlbertAlgebra R` contains non-white-point
elements. -/
theorem exists_not_isFreudenthalPoint (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ A : CompactAlbertAlgebra R, ¬ CubicJordan.IsFreudenthalPoint R A :=
  ⟨1, CubicJordan.not_isFreudenthalPoint_one R⟩

/-- Over any nontrivial commutative ring `R`, `E₀ + E₁` in `CompactAlbertAlgebra R` satisfies
`det = 0` and `adjoint = E₂ ≠ 0`. -/
theorem exists_det_eq_zero_and_adjoint_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ A : CompactAlbertAlgebra R, A.det = 0 ∧ A.adjoint ≠ 0 := by
  refine ⟨diagIdempotent R 0 + diagIdempotent R 1, by simp [det_def], ?_⟩
  have hadj : (diagIdempotent R 0 + diagIdempotent R 1).adjoint = diagIdempotent R 2 :=
    CompactAlbertAlgebra.ext (funext fun k ↦ by fin_cases k <;> simp) (funext fun _ ↦ by simp)
  rw [hadj]; intro h0
  have h2 := congrFun (congrArg CompactAlbertAlgebra.diag h0) (2 : Fin 3)
  simp only [diagIdempotent_diag, zero_diag, Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, `1` is Jordan-invertible
whereas `diagIdempotent R 0` in `CompactAlbertAlgebra R` is a rank-one idempotent that is not
Jordan-invertible. -/
theorem exists_isRankOneIdempotent_and_not_isJordanInvertible (R : Type*) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] :
    (∃ A : CompactAlbertAlgebra R, CommJordan.IsJordanInvertible R A) ∧
      ∃ E : CompactAlbertAlgebra R,
        CubicJordan.IsRankOneIdempotent R E ∧ ¬ CommJordan.IsJordanInvertible R E := by
  refine ⟨⟨1, CommJordan.isJordanInvertible_one R⟩, diagIdempotent R 0,
    isRankOneIdempotent_diagIdempotent R 0, ?_⟩
  rw [isJordanInvertible_iff_isUnit_det, ← cubicNorm_eq_det,
    ((CubicJordan.isFreudenthalPoint_iff R _).mp (isFreudenthalPoint_diagIdempotent R 0)).2]
  exact not_isUnit_zero

end TauCeti.CompactAlbertAlgebra

end
