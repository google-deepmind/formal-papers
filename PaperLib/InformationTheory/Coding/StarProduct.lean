/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Star Products of Linear Codes and Error-Locating Kernels

This module develops the coordinatewise Schur (or star) product of linear codes on `ι → R`,
its adjointness with the standard Euclidean dot product and `Submodule.euclideanDual`,
compatibility with evaluation `R`-algebra homomorphisms, and the algebraic theory of
error-locating and power error-locating kernels under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Coordinatewise multiplication, dot-product adjointness, and star products**:
   for `R`-submodules `A, B : Submodule R (ι → R)` over a commutative semiring `R`, the canonical
   `R`-algebra multiplication `A * B` coincides with the `R`-linear span of coordinatewise
   products `a * b` (`a ∈ A`, `b ∈ B`), equals the set of finite sums of pure coordinatewise
   products, and has `TauCeti.repetitionCode R ι` as its multiplicative identity `1`.
2. **Euclidean-dual adjointness and Galois connection**: coordinatewise multiplication satisfies
   `(a * b) ⬝ᵥ c = a ⬝ᵥ (b * c)`, identifying `(A * B).euclideanDual` with `B.euclideanDual / A`,
   giving `A * B ≤ C.euclideanDual ↔ A ≤ (B * C).euclideanDual`, inducing a `GaloisConnection`
   over a field `K`, and transporting star products and powers along `R`-algebra homomorphisms.
3. **Error-locating kernels (`Submodule.errorLocatingKernel`)**: for linear codes `A, B` and
   received word `y`, `A.errorLocatingKernel B y` consists of all `a ∈ A` satisfying
   `(a * y) ⬝ᵥ b = 0` for all `b ∈ B`. When `A * C ≤ B.euclideanDual`, any `a ∈ A` with
   `a * e = 0` lies in `A.errorLocatingKernel B (c + e)` (`c ∈ C`), and rank-nullity over a
   field `K` gives `finrank K A ≤ finrank K (A.errorLocatingKernel B y) + finrank K B`.
4. **Power error-locating kernels (`Submodule.powerErrorLocatingKernel`)**: defined as
   `A.errorLocatingKernel (B.euclideanDual * C ^ (i - 1)).euclideanDual (y ^ i)`, recovering
   `A.errorLocatingKernel B y` at `i = 1` over a field `K` and containing every `a ∈ A` with
   `a * e = 0` for all `i ≥ 1` whenever `c ∈ C` and `A * C ≤ B.euclideanDual`.
5. **Non-vacuity and sharpness witnesses**: concrete witnesses on `Fin 4 → ZMod 3` and
   `Fin 2 → ZMod 2` establish `⊥ < A * C < ⊤`, nontrivial kernels, sharpness of `a * e = 0`
   and `1 ≤ i`, and strict higher-order power refinement between `i = 2` and `i = 1`.

## Main definitions

* `Submodule.errorLocatingKernel`: the error-locating kernel `{a ∈ A | ∀ b ∈ B, (a * y) ⬝ᵥ b = 0}`
  associated with linear codes `A, B ≤ R^ι` and a received word `y : ι → R`.
* `Submodule.powerErrorLocatingKernel`: the `i`-th power error-locating kernel
  `A.errorLocatingKernel (B.euclideanDual * C ^ (i - 1)).euclideanDual (y ^ i)`.

## Main results

* `Submodule.dotProduct_mul_left_eq`, `Submodule.dotProduct_mul_right_comm`,
  `Submodule.one_eq_repetitionCode`, `Submodule.mul_eq_span_pointwise`,
  `Submodule.mem_mul_iff_exists_sum`, `Submodule.mul_repetitionCode`,
  `Submodule.repetitionCode_mul`: dot-product adjointness, span and finite-sum characterizations,
  and the repetition-code identity for star products.
* `Submodule.mul_mem_euclideanDual_iff`, `Submodule.mem_euclideanDual_mul_iff`,
  `Submodule.mem_euclideanDual_mul_iff_mul_mem`, `Submodule.euclideanDual_mul_eq_div`,
  `Submodule.mul_le_euclideanDual_iff`, `Submodule.le_euclideanDual_mul_iff`,
  `Submodule.map_algHom_mul_le_euclideanDual`, `Submodule.map_algHom_pow_le_euclideanDual`,
  `Submodule.mul_le_iff_le_euclideanDual_mul_euclideanDual`,
  `Submodule.galoisConnection_mul_euclideanDual`: Euclidean-dual colon identity, adjointness,
  Galois connection over a field, and evaluation `R`-algebra homomorphism transport.
* `Submodule.errorLocatingKernel_eq_inf_comap`, `Submodule.mem_errorLocatingKernel_of_add_eq`,
  `Submodule.mem_errorLocatingKernel_of_mul_sub_eq_zero`,
  `Submodule.finrank_le_finrank_errorLocatingKernel_add`,
  `Submodule.errorLocatingKernel_ne_bot_of_finrank_lt`: preimage representation, error-annihilation
  membership, and Pellikaan--Kötter rank-nullity existence for error-locating kernels.
* `Submodule.powerErrorLocatingKernel_one`, `Submodule.powerErrorLocatingKernel_two`,
  `Submodule.mem_powerErrorLocatingKernel_iff_mul_pow_mem`,
  `Submodule.mem_powerErrorLocatingKernel_of_add_eq`,
  `Submodule.mem_powerErrorLocatingKernel_of_disjoint_support`,
  `Submodule.mem_powerErrorLocatingKernel_of_mul_sub_eq_zero`,
  `Submodule.mem_iInf_powerErrorLocatingKernel_of_add_eq`,
  `Submodule.finrank_add_finrank_le_finrank_powerErrorLocatingKernel_add_card`,
  `Submodule.powerErrorLocatingKernel_ne_bot_of_card_lt`: specializations, higher-order error
  annihilation, and dimension bounds for power error-locating kernels.
* `Submodule.exists_nontrivial_starProduct_and_errorLocatingKernel_zmod_three`,
  `Submodule.exists_powerErrorLocatingKernel_strict_lt_zmod_three`,
  `Submodule.exists_not_mem_powerErrorLocatingKernel_zero_zmod_two`: concrete finite-field
  non-vacuity, sharpness, and strict higher-order refinement witnesses.

## References

* R. Pellikaan, *On decoding by error location and dependent sets of error positions*,
  Discrete Math. **106/107** (1992), 369–381, doi:10.1016/0012-365X(92)90567-Y.
* R. Kötter, *A unified description of an error locating procedure for linear codes*,
  Proc. Algebraic and Combinatorial Coding Theory (ACCT, Voneshta Voda, 1992), 113–117.
* H. Randriambololona, *On products and powers of linear codes under componentwise
  multiplication*, in *Algorithmic Arithmetic, Geometry, and Coding Theory*, Contemp. Math.
  **637**, Amer. Math. Soc., Providence, RI, 2015, pp. 3–78, doi:10.1090/conm/637/12749.
* A. Couvreur, I. Márquez-Corbella, and R. Pellikaan, *Cryptanalysis of McEliece cryptosystem
  based on algebraic geometry codes and their subcodes*, IEEE Trans. Inform. Theory **63**
  (2017), no. 8, 5404–5418, doi:10.1109/TIT.2017.2712636.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland Mathematical Library **16**, North-Holland, Amsterdam, 1977,
  ISBN 0-444-85193-3.
* Isabella Panaccione, *Attaining Sudan's decoding radius with no genus penalty for algebraic
  geometry codes*, arXiv:2103.11188 (2021) (source licensed under CC BY 4.0).

## Tags

coding theory, linear codes, star product, Schur product, error-locating pair,
power error-locating kernel
-/

public section

namespace Submodule

open Module
open scoped Pointwise

/-! ### 1. Coordinatewise Multiplication, Dot-Product Adjointness, and Star Products -/

/-- Coordinatewise multiplication on `ι → R` is associative with the Euclidean dot product:
`(a * b) ⬝ᵥ c = a ⬝ᵥ (b * c)`. -/
theorem dotProduct_mul_left_eq {R ι : Type*} [AddCommMonoid R] [Semigroup R] [Fintype ι]
    (a b c : ι → R) : (a * b) ⬝ᵥ c = a ⬝ᵥ (b * c) := by
  simp only [dotProduct, Pi.mul_apply, mul_assoc]

/-- Over a commutative semiring, the second factor of a coordinatewise product inside a dot
product swaps freely with the right-hand vector: `(a * b) ⬝ᵥ c = (a * c) ⬝ᵥ b`. -/
theorem dotProduct_mul_right_comm {R ι : Type*} [CommSemiring R] [Fintype ι]
    (a b c : ι → R) : (a * b) ⬝ᵥ c = (a * c) ⬝ᵥ b := by
  rw [dotProduct_mul_left_eq, mul_comm b c, ← dotProduct_mul_left_eq]

/-- The multiplicative identity `(1 : Submodule R (ι → R))` for the star product of linear codes
coincides with the repetition code `TauCeti.repetitionCode R ι`. -/
theorem one_eq_repetitionCode (R ι : Type*) [CommSemiring R] :
    (1 : Submodule R (ι → R)) = TauCeti.repetitionCode R ι := by
  ext x; rw [Submodule.mem_one, TauCeti.mem_repetitionCode]; rfl

section StarProductSpan

variable {R ι : Type*} [CommSemiring R]

/-- The star product `A * B` of two submodules `A, B ≤ R^ι` equals the `R`-linear span of all
coordinatewise products `a * b` with `a ∈ A` and `b ∈ B`. -/
theorem mul_eq_span_pointwise (A B : Submodule R (ι → R)) :
    A * B = Submodule.span R {w : ι → R | ∃ a ∈ A, ∃ b ∈ B, w = a * b} := by
  rw [Submodule.mul_eq_span_mul_set]; congr 1; ext w; simp [Set.mem_mul, eq_comm]

/-- A word `w : ι → R` belongs to the star product `A * B` if and only if it is a finite sum of
coordinatewise products `a k * b k` with `a k ∈ A` and `b k ∈ B`. -/
theorem mem_mul_iff_exists_sum {A B : Submodule R (ι → R)} {w : ι → R} :
    w ∈ A * B ↔ ∃ (m : ℕ) (a b : Fin m → ι → R),
      (∀ k, a k ∈ A) ∧ (∀ k, b k ∈ B) ∧ w = ∑ k, a k * b k := by
  refine ⟨fun hw ↦ Submodule.mul_induction_on hw
    (fun x hx y hy ↦ ⟨1, fun _ ↦ x, fun _ ↦ y, fun _ ↦ hx, fun _ ↦ hy, by simp⟩) ?_,
    fun ⟨m, a, b, ha, hb, hw⟩ ↦ hw ▸ Submodule.sum_mem _ fun k _ ↦
      Submodule.mul_mem_mul (ha k) (hb k)⟩
  rintro x y ⟨m₁, a₁, b₁, ha₁, hb₁, rfl⟩ ⟨m₂, a₂, b₂, ha₂, hb₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂,
    fun k ↦ Fin.addCases (motive := fun k ↦ Fin.addCases a₁ a₂ k ∈ A)
      (fun i ↦ by simpa using ha₁ i) (fun j ↦ by simpa using ha₂ j) k,
    fun k ↦ Fin.addCases (motive := fun k ↦ Fin.addCases b₁ b₂ k ∈ B)
      (fun i ↦ by simpa using hb₁ i) (fun j ↦ by simpa using hb₂ j) k, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]

/-- Right star multiplication by the repetition code leaves every linear code unchanged. -/
theorem mul_repetitionCode (C : Submodule R (ι → R)) :
    C * TauCeti.repetitionCode R ι = C := by rw [← one_eq_repetitionCode, mul_one]

/-- Left star multiplication by the repetition code leaves every linear code unchanged. -/
theorem repetitionCode_mul (C : Submodule R (ι → R)) :
    TauCeti.repetitionCode R ι * C = C := by rw [← one_eq_repetitionCode, one_mul]

end StarProductSpan

/-! ### 2. Euclidean Dual, Star-Product Adjointness, and Evaluation Algebra Homomorphisms -/

section EuclideanDualStarSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- A coordinatewise product `a * y` lies in `B.euclideanDual` if and only if `(a * y) ⬝ᵥ b = 0`
for every `b ∈ B`. -/
theorem mul_mem_euclideanDual_iff {B : Submodule R (ι → R)} {a y : ι → R} :
    a * y ∈ B.euclideanDual ↔ ∀ b ∈ B, (a * y) ⬝ᵥ b = 0 := Submodule.mem_euclideanDual'

/-- Membership in the Euclidean dual `(A * B).euclideanDual` of a star product is characterized by
orthogonality to all generator products `x * y` (`x ∈ A`, `y ∈ B`). -/
theorem mem_euclideanDual_mul_iff {A B : Submodule R (ι → R)} {a : ι → R} :
    a ∈ (A * B).euclideanDual ↔ ∀ x ∈ A, ∀ y ∈ B, (x * y) ⬝ᵥ a = 0 := by
  rw [Submodule.mem_euclideanDual]
  refine ⟨fun ha x hx y hy ↦ ha (x * y) (Submodule.mul_mem_mul hx hy), fun ha w hw ↦ ?_⟩
  refine Submodule.mul_induction_on hw (fun x hx y hy ↦ ha x hx y hy) fun u v hu hv ↦ ?_
  rw [add_dotProduct, hu, hv, add_zero]

/-- A word `a` lies in `(A * B).euclideanDual` if and only if `x * a ∈ B.euclideanDual` for every
`x ∈ A`. -/
theorem mem_euclideanDual_mul_iff_mul_mem {A B : Submodule R (ι → R)} {a : ι → R} :
    a ∈ (A * B).euclideanDual ↔ ∀ x ∈ A, x * a ∈ B.euclideanDual := by
  rw [mem_euclideanDual_mul_iff]
  refine ⟨fun ha x hx ↦ mul_mem_euclideanDual_iff.mpr fun y hy ↦ ?_, fun ha x hx y hy ↦ ?_⟩
  · rw [dotProduct_mul_right_comm]; exact ha x hx y hy
  · rw [dotProduct_mul_right_comm]; exact mul_mem_euclideanDual_iff.mp (ha x hx) y hy

/-- The Euclidean dual `(A * B).euclideanDual` of a star product coincides with the submodule
colon (residual) `B.euclideanDual / A`. -/
theorem euclideanDual_mul_eq_div (A B : Submodule R (ι → R)) :
    (A * B).euclideanDual = B.euclideanDual / A := by
  ext a; rw [mem_euclideanDual_mul_iff_mul_mem, Submodule.mem_div_iff_forall_mul_mem]
  simp only [mul_comm a]

/-- Star-product / Euclidean-dual adjointness: `A * B ≤ C.euclideanDual` if and only if
`A ≤ (B * C).euclideanDual`. -/
theorem mul_le_euclideanDual_iff {A B C : Submodule R (ι → R)} :
    A * B ≤ C.euclideanDual ↔ A ≤ (B * C).euclideanDual := by
  rw [Submodule.mul_le]
  refine ⟨fun h a ha ↦ mem_euclideanDual_mul_iff.mpr fun b hb c hc ↦ ?_,
    fun h a ha b hb ↦ Submodule.mem_euclideanDual'.mpr fun c hc ↦ ?_⟩
  · rw [dotProduct_comm, ← dotProduct_mul_left_eq]
    exact Submodule.mem_euclideanDual'.mp (h a ha b hb) c hc
  · rw [dotProduct_mul_left_eq, dotProduct_comm]
    exact mem_euclideanDual_mul_iff.mp (h ha) b hb c hc

/-- Converse orientation of star-product / Euclidean-dual adjointness:
`A ≤ (B * C).euclideanDual` if and only if `A * B ≤ C.euclideanDual`. -/
theorem le_euclideanDual_mul_iff {A B C : Submodule R (ι → R)} :
    A ≤ (B * C).euclideanDual ↔ A * B ≤ C.euclideanDual := mul_le_euclideanDual_iff.symm

/-- Evaluation `R`-algebra homomorphisms transport algebra-level submodule product inclusions into
Euclidean-dual orthogonality relations of evaluation codes. -/
theorem map_algHom_mul_le_euclideanDual {A : Type*} [Semiring A] [Algebra R A]
    (φ : A →ₐ[R] (ι → R)) {M N P : Submodule R A} {B : Submodule R (ι → R)}
    (hMN : M * N ≤ P) (hPB : P.map φ.toLinearMap ≤ B.euclideanDual) :
    M.map φ.toLinearMap * N.map φ.toLinearMap ≤ B.euclideanDual := by
  rw [← Submodule.map_mul]; exact (Submodule.map_mono hMN).trans hPB

/-- Evaluation `R`-algebra homomorphisms transport algebra-level submodule power inclusions into
Euclidean-dual orthogonality relations of iterated star powers of evaluation codes. -/
theorem map_algHom_pow_le_euclideanDual {A : Type*} [Semiring A] [Algebra R A]
    (φ : A →ₐ[R] (ι → R)) {M P : Submodule R A} {B : Submodule R (ι → R)} {i : ℕ}
    (hM : M ^ i ≤ P) (hPB : P.map φ.toLinearMap ≤ B.euclideanDual) :
    (M.map φ.toLinearMap) ^ i ≤ B.euclideanDual := by
  rw [← Submodule.map_pow]; exact (Submodule.map_mono hM).trans hPB

end EuclideanDualStarSemiring

section EuclideanDualStarField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field `K`, `A * B ≤ C` if and only if `A ≤ (B * C.euclideanDual).euclideanDual`. -/
theorem mul_le_iff_le_euclideanDual_mul_euclideanDual {A B C : Submodule K (ι → K)} :
    A * B ≤ C ↔ A ≤ (B * C.euclideanDual).euclideanDual := by
  conv_lhs => rw [← Submodule.euclideanDual_euclideanDual C]
  exact mul_le_euclideanDual_iff

/-- Over a field `K`, left star multiplication `X ↦ A * X` and residual dualization
`Y ↦ (A * Y.euclideanDual).euclideanDual` form a Galois connection on `Submodule K (ι → K)`. -/
theorem galoisConnection_mul_euclideanDual (A : Submodule K (ι → K)) :
    GaloisConnection (fun X : Submodule K (ι → K) ↦ A * X)
      (fun Y : Submodule K (ι → K) ↦ (A * Y.euclideanDual).euclideanDual) := by
  intro X Y; dsimp only; rw [mul_comm A X, mul_le_iff_le_euclideanDual_mul_euclideanDual]

end EuclideanDualStarField

/-! ### 3. Error-Locating Kernels -/

section ErrorLocatingKernelSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The error-locating kernel `A.errorLocatingKernel B y` associated with a pair of linear codes
`A, B ≤ R^ι` and a received word `y : ι → R` is the submodule of words `a ∈ A` satisfying the
syndrome orthogonality equations `(a * y) ⬝ᵥ b = 0` for all `b ∈ B`. -/
def errorLocatingKernel (A B : Submodule R (ι → R)) (y : ι → R) : Submodule R (ι → R) where
  carrier := {a : ι → R | a ∈ A ∧ ∀ b ∈ B, (a * y) ⬝ᵥ b = 0}
  add_mem' {a₁ a₂} ha₁ ha₂ := ⟨A.add_mem ha₁.1 ha₂.1, fun b hb ↦ by
    rw [add_mul, add_dotProduct, ha₁.2 b hb, ha₂.2 b hb, add_zero]⟩
  zero_mem' := ⟨A.zero_mem, fun b _ ↦ by rw [zero_mul, zero_dotProduct]⟩
  smul_mem' r {a} ha := ⟨A.smul_mem r ha.1, fun b hb ↦ by
    rw [smul_mul_assoc, smul_dotProduct, ha.2 b hb, smul_zero]⟩

/-- Unapplied definitional equation for `Submodule.errorLocatingKernel`. -/
theorem errorLocatingKernel_def (A B : Submodule R (ι → R)) (y : ι → R) :
    A.errorLocatingKernel B y =
      { carrier := {a : ι → R | a ∈ A ∧ ∀ b ∈ B, (a * y) ⬝ᵥ b = 0}
        add_mem' := fun {a₁ a₂} ha₁ ha₂ ↦ ⟨A.add_mem ha₁.1 ha₂.1, fun b hb ↦ by
          rw [add_mul, add_dotProduct, ha₁.2 b hb, ha₂.2 b hb, add_zero]⟩
        zero_mem' := ⟨A.zero_mem, fun b _ ↦ by rw [zero_mul, zero_dotProduct]⟩
        smul_mem' := fun r {a} ha ↦ ⟨A.smul_mem r ha.1, fun b hb ↦ by
          rw [smul_mul_assoc, smul_dotProduct, ha.2 b hb, smul_zero]⟩ } := by rfl

/-- Membership characterization of `Submodule.errorLocatingKernel`. -/
@[simp, grind =]
theorem mem_errorLocatingKernel_iff {A B : Submodule R (ι → R)} {y a : ι → R} :
    a ∈ A.errorLocatingKernel B y ↔ a ∈ A ∧ ∀ b ∈ B, (a * y) ⬝ᵥ b = 0 := by rfl

/-- Equivalent Euclidean-dual characterization of `Submodule.errorLocatingKernel`:
`a ∈ A.errorLocatingKernel B y` if and only if `a ∈ A` and `a * y ∈ B.euclideanDual`. -/
theorem mem_errorLocatingKernel_iff_mul_mem_euclideanDual
    {A B : Submodule R (ι → R)} {y a : ι → R} :
    a ∈ A.errorLocatingKernel B y ↔ a ∈ A ∧ a * y ∈ B.euclideanDual := by
  rw [mem_errorLocatingKernel_iff, mul_mem_euclideanDual_iff]

/-- Preimage / intersection representation of `Submodule.errorLocatingKernel` via right
coordinatewise multiplication by `y`. -/
theorem errorLocatingKernel_eq_inf_comap (A B : Submodule R (ι → R)) (y : ι → R) :
    A.errorLocatingKernel B y = A ⊓ B.euclideanDual.comap (LinearMap.mulRight R y) := by
  ext a
  simp only [mem_errorLocatingKernel_iff_mul_mem_euclideanDual, Submodule.mem_inf,
    Submodule.mem_comap, LinearMap.mulRight_apply]

/-- The error-locating kernel `A.errorLocatingKernel B y` is contained in `A`. -/
theorem errorLocatingKernel_le (A B : Submodule R (ι → R)) (y : ι → R) :
    A.errorLocatingKernel B y ≤ A := fun _ ha ↦ ha.1

/-- `Submodule.errorLocatingKernel` is monotone in its first submodule argument `A`. -/
@[gcongr]
theorem errorLocatingKernel_mono_left {A₁ A₂ : Submodule R (ι → R)} (hA : A₁ ≤ A₂)
    (B : Submodule R (ι → R)) (y : ι → R) :
    A₁.errorLocatingKernel B y ≤ A₂.errorLocatingKernel B y := fun _ ha ↦ ⟨hA ha.1, ha.2⟩

/-- `Submodule.errorLocatingKernel` is antitone in its second submodule argument `B`. -/
@[gcongr]
theorem errorLocatingKernel_antitone_right (A : Submodule R (ι → R))
    {B₁ B₂ : Submodule R (ι → R)} (hB : B₁ ≤ B₂) (y : ι → R) :
    A.errorLocatingKernel B₂ y ≤ A.errorLocatingKernel B₁ y :=
  fun _ ha ↦ ⟨ha.1, fun b hb ↦ ha.2 b (hB hb)⟩

/-- At the zero received word `y = 0`, the error-locating kernel equals the entire space `A`. -/
@[simp, grind =]
theorem errorLocatingKernel_zero_right (A B : Submodule R (ι → R)) :
    A.errorLocatingKernel B 0 = A := by ext a; simp

/-- When the candidate locator space is `⊥`, the error-locating kernel is `⊥`. -/
@[simp, grind =]
theorem errorLocatingKernel_bot_left (B : Submodule R (ι → R)) (y : ι → R) :
    (⊥ : Submodule R (ι → R)).errorLocatingKernel B y = ⊥ := by
  ext a; simp only [mem_errorLocatingKernel_iff, Submodule.mem_bot]
  exact ⟨And.left, fun h ↦ ⟨h, fun b _ ↦ by simp [h]⟩⟩

/-- Against the zero check space `B = ⊥`, the error-locating kernel equals `A`. -/
@[simp, grind =]
theorem errorLocatingKernel_bot_right (A : Submodule R (ι → R)) (y : ι → R) :
    A.errorLocatingKernel ⊥ y = A := by ext a; simp

/-- Fundamental error-locating property: if `A * C ≤ B.euclideanDual`, `c ∈ C`, `a ∈ A`, and
`a * e = 0`, then `a` belongs to `A.errorLocatingKernel B y` for `y = c + e`. -/
theorem mem_errorLocatingKernel_of_add_eq {A B C : Submodule R (ι → R)}
    {y c e a : ι → R} (hy : y = c + e) (hc : c ∈ C) (ha : a ∈ A) (hae : a * e = 0)
    (hAB : A * C ≤ B.euclideanDual) : a ∈ A.errorLocatingKernel B y := by
  rw [mem_errorLocatingKernel_iff_mul_mem_euclideanDual, hy, mul_add, hae, add_zero]
  exact ⟨ha, hAB (Submodule.mul_mem_mul ha hc)⟩

end ErrorLocatingKernelSemiring

/-- Difference-form error-locating property over a commutative ring: if `A * C ≤ B.euclideanDual`,
`c ∈ C`, `a ∈ A`, and `a * (y - c) = 0`, then `a ∈ A.errorLocatingKernel B y`. -/
theorem mem_errorLocatingKernel_of_mul_sub_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    {A B C : Submodule R (ι → R)} {y c a : ι → R}
    (hc : c ∈ C) (ha : a ∈ A) (hae : a * (y - c) = 0) (hAB : A * C ≤ B.euclideanDual) :
    a ∈ A.errorLocatingKernel B y :=
  mem_errorLocatingKernel_of_add_eq (add_sub_cancel c y).symm hc ha hae hAB

section ErrorLocatingKernelField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field `K`, rank-nullity bounds the codimension of `A.errorLocatingKernel B y` in `A`
by `finrank K B`: `finrank K A ≤ finrank K (A.errorLocatingKernel B y) + finrank K B`. -/
theorem finrank_le_finrank_errorLocatingKernel_add (A B : Submodule K (ι → K)) (y : ι → K) :
    finrank K A ≤ finrank K (A.errorLocatingKernel B y) + finrank K B := by
  let ψ : A →ₗ[K] (ι → K) ⧸ B.euclideanDual :=
    B.euclideanDual.mkQ.comp ((LinearMap.mulRight K y).comp A.subtype)
  have hker_map : (LinearMap.ker ψ).map A.subtype = A.errorLocatingKernel B y := by
    ext a
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearMap.mulRight_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_errorLocatingKernel_iff_mul_mem_euclideanDual, ψ]
    exact ⟨fun ⟨⟨_, hx⟩, hxb, h⟩ ↦ h ▸ ⟨hx, hxb⟩, fun ⟨ha, hay⟩ ↦ ⟨⟨a, ha⟩, hay, rfl⟩⟩
  have hker_dim : finrank K (LinearMap.ker ψ) = finrank K (A.errorLocatingKernel B y) := by
    rw [← hker_map, Submodule.finrank_map_subtype_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange := Submodule.finrank_le (LinearMap.range ψ)
  have hquot :
      finrank K ((ι → K) ⧸ B.euclideanDual) + finrank K B.euclideanDual = Fintype.card ι := by
    simpa [Module.finrank_pi] using Submodule.finrank_quotient_add_finrank B.euclideanDual
  have hdual := Submodule.finrank_add_finrank_euclideanDual B
  omega

/-- Pellikaan–Kötter existence criterion: if `finrank K B < finrank K A`, then for every received
word `y : ι → K` the error-locating kernel `A.errorLocatingKernel B y` is nontrivial (`≠ ⊥`). -/
theorem errorLocatingKernel_ne_bot_of_finrank_lt {A B : Submodule K (ι → K)}
    (hdim : finrank K B < finrank K A) (y : ι → K) : A.errorLocatingKernel B y ≠ ⊥ := by
  intro hbot
  have hle := finrank_le_finrank_errorLocatingKernel_add A B y
  rw [hbot, finrank_bot, zero_add] at hle; omega

end ErrorLocatingKernelField

/-! ### 4. Power Error-Locating Kernels -/

private lemma mul_add_pow_eq_mul_pow_of_mul_eq_zero {R ι : Type*} [CommSemiring R]
    {a c e : ι → R} (hae : a * e = 0) : ∀ n : ℕ, a * (c + e) ^ n = a * c ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, ← mul_assoc, mul_add_pow_eq_mul_pow_of_mul_eq_zero hae n, mul_add, mul_assoc,
      ← pow_succ, show a * c ^ n * e = (a * e) * c ^ n by ring, hae, zero_mul, add_zero]

section PowerErrorLocatingKernelSemiring

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The `i`-th power error-locating kernel `A.powerErrorLocatingKernel B C i y` associated with
linear codes `A, B, C ≤ R^ι`, order `i : ℕ`, and received word `y : ι → R` is the error-locating
kernel of `y ^ i` in `A` against `(B.euclideanDual * C ^ (i - 1)).euclideanDual`. -/
def powerErrorLocatingKernel (A B C : Submodule R (ι → R)) (i : ℕ) (y : ι → R) :
    Submodule R (ι → R) :=
  A.errorLocatingKernel (B.euclideanDual * C ^ (i - 1)).euclideanDual (y ^ i)

/-- Unapplied definitional equation for `Submodule.powerErrorLocatingKernel`. -/
theorem powerErrorLocatingKernel_def (A B C : Submodule R (ι → R)) (i : ℕ) (y : ι → R) :
    A.powerErrorLocatingKernel B C i y =
      A.errorLocatingKernel (B.euclideanDual * C ^ (i - 1)).euclideanDual (y ^ i) := by rfl

/-- Membership characterization of `Submodule.powerErrorLocatingKernel`. -/
@[simp, grind =]
theorem mem_powerErrorLocatingKernel_iff {A B C : Submodule R (ι → R)} {i : ℕ} {y a : ι → R} :
    a ∈ A.powerErrorLocatingKernel B C i y ↔
      a ∈ A ∧ ∀ b ∈ (B.euclideanDual * C ^ (i - 1)).euclideanDual, (a * y ^ i) ⬝ᵥ b = 0 := by rfl

/-- Every power error-locating kernel `A.powerErrorLocatingKernel B C i y` is contained in `A`. -/
theorem powerErrorLocatingKernel_le (A B C : Submodule R (ι → R)) (i : ℕ) (y : ι → R) :
    A.powerErrorLocatingKernel B C i y ≤ A :=
  errorLocatingKernel_le A _ (y ^ i)

/-- Subtraction-free unfolding of `Submodule.powerErrorLocatingKernel` at order `i + 1`. -/
theorem powerErrorLocatingKernel_succ (A B C : Submodule R (ι → R)) (i : ℕ) (y : ι → R) :
    A.powerErrorLocatingKernel B C (i + 1) y =
      A.errorLocatingKernel (B.euclideanDual * C ^ i).euclideanDual (y ^ (i + 1)) := by
  rfl

/-- At order `i = 2`, `A.powerErrorLocatingKernel B C 2 y` equals
`A.errorLocatingKernel (B.euclideanDual * C).euclideanDual (y ^ 2)`. -/
theorem powerErrorLocatingKernel_two (A B C : Submodule R (ι → R)) (y : ι → R) :
    A.powerErrorLocatingKernel B C 2 y =
      A.errorLocatingKernel (B.euclideanDual * C).euclideanDual (y ^ 2) := by
  simp only [powerErrorLocatingKernel_def, Nat.reduceSub, pow_one]

/-- Key algebraic power error-locating theorem: if `(A, B)` satisfies `A * C ≤ B.euclideanDual`
and `y = c + e` with `c ∈ C`, `a ∈ A`, and `a * e = 0` (meaning `a` annihilates the error vector
`e` coordinatewise), then `a ∈ A.powerErrorLocatingKernel B C i y` for every `i ≥ 1`. -/
theorem mem_powerErrorLocatingKernel_of_add_eq {A B C : Submodule R (ι → R)}
    {y c e a : ι → R} {i : ℕ} (hi : 1 ≤ i) (hy : y = c + e) (hc : c ∈ C) (ha : a ∈ A)
    (hae : a * e = 0) (hAB : A * C ≤ B.euclideanDual) :
    a ∈ A.powerErrorLocatingKernel B C i y := by
  rw [mem_powerErrorLocatingKernel_iff]
  refine ⟨ha, fun b hb ↦ ?_⟩
  have hay : a * y ^ i = (a * c) * c ^ (i - 1) := by
    rw [hy, mul_add_pow_eq_mul_pow_of_mul_eq_zero hae i]
    conv_lhs => rw [show i = 1 + (i - 1) by omega, pow_add, pow_one, ← mul_assoc]
  rw [hay]
  exact Submodule.mem_euclideanDual.mp hb _
    (Submodule.mul_mem_mul (hAB (Submodule.mul_mem_mul ha hc))
      (Submodule.pow_mem_pow C hc (i - 1)))

/-- Simultaneous membership across all orders `1 ≤ i ≤ s`: any `a ∈ A` satisfying `a * e = 0` for
`y = c + e` (`c ∈ C`, `A * C ≤ B.euclideanDual`) lies in the intersection of
`A.powerErrorLocatingKernel B C i y` over `i ∈ Finset.Icc 1 s`. -/
theorem mem_iInf_powerErrorLocatingKernel_of_add_eq {A B C : Submodule R (ι → R)}
    {y c e a : ι → R} (hy : y = c + e) (hc : c ∈ C) (ha : a ∈ A) (hae : a * e = 0)
    (hAB : A * C ≤ B.euclideanDual) (s : ℕ) :
    a ∈ ⨅ i ∈ Finset.Icc 1 s, A.powerErrorLocatingKernel B C i y := by
  simp only [Submodule.mem_iInf]
  exact fun i hi ↦
    mem_powerErrorLocatingKernel_of_add_eq (Finset.mem_Icc.mp hi).1 hy hc ha hae hAB

/-- Support-disjointness form of the power error-locating theorem: if `a ∈ A` has support disjoint
from `Function.support e` for `y = c + e` (`c ∈ C`) and `A * C ≤ B.euclideanDual`, then
`a ∈ A.powerErrorLocatingKernel B C i y` for every `i ≥ 1`. -/
theorem mem_powerErrorLocatingKernel_of_disjoint_support {A B C : Submodule R (ι → R)}
    {y c e a : ι → R} {i : ℕ} (hi : 1 ≤ i) (hy : y = c + e) (hc : c ∈ C) (ha : a ∈ A)
    (hdisj : Disjoint (Function.support a) (Function.support e))
    (hAB : A * C ≤ B.euclideanDual) :
    a ∈ A.powerErrorLocatingKernel B C i y := by
  refine mem_powerErrorLocatingKernel_of_add_eq hi hy hc ha (funext fun j ↦ ?_) hAB
  by_cases hej : e j = 0
  · simp [hej]
  · simp [show a j = 0 by by_contra haj0; exact Set.disjoint_left.mp hdisj haj0 hej]

end PowerErrorLocatingKernelSemiring

/-- Difference-form power error-locating theorem over a commutative ring: if
`A * C ≤ B.euclideanDual`, `c ∈ C`, `a ∈ A`, and `a * (y - c) = 0`, then
`a ∈ A.powerErrorLocatingKernel B C i y` for every `i ≥ 1`. -/
theorem mem_powerErrorLocatingKernel_of_mul_sub_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    {A B C : Submodule R (ι → R)} {y c a : ι → R} {i : ℕ}
    (hi : 1 ≤ i) (hc : c ∈ C) (ha : a ∈ A) (hae : a * (y - c) = 0)
    (hAB : A * C ≤ B.euclideanDual) :
    a ∈ A.powerErrorLocatingKernel B C i y :=
  mem_powerErrorLocatingKernel_of_add_eq hi (add_sub_cancel c y).symm hc ha hae hAB

section PowerErrorLocatingKernelField

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field `K`, the first power error-locating kernel `A.powerErrorLocatingKernel B C 1 y`
reduces to the ordinary error-locating kernel `A.errorLocatingKernel B y`. -/
theorem powerErrorLocatingKernel_one (A B C : Submodule K (ι → K)) (y : ι → K) :
    A.powerErrorLocatingKernel B C 1 y = A.errorLocatingKernel B y := by
  simp only [powerErrorLocatingKernel_def, Nat.sub_self, pow_zero, mul_one, pow_one,
    Submodule.euclideanDual_euclideanDual]

/-- Over a field `K`, `a ∈ A.powerErrorLocatingKernel B C i y` if and only if `a ∈ A` and
`a * y ^ i ∈ B.euclideanDual * C ^ (i - 1)`. -/
theorem mem_powerErrorLocatingKernel_iff_mul_pow_mem {A B C : Submodule K (ι → K)} {i : ℕ}
    {y a : ι → K} :
    a ∈ A.powerErrorLocatingKernel B C i y ↔
      a ∈ A ∧ a * y ^ i ∈ B.euclideanDual * C ^ (i - 1) := by
  rw [powerErrorLocatingKernel_def, mem_errorLocatingKernel_iff_mul_mem_euclideanDual,
    Submodule.euclideanDual_euclideanDual]

/-- Over a field `K`, rank-nullity gives the dimension inequality
`finrank K A + finrank K (B.euclideanDual * C ^ (i - 1))`
`≤ finrank K (A.powerErrorLocatingKernel B C i y) + Fintype.card ι`. -/
theorem finrank_add_finrank_le_finrank_powerErrorLocatingKernel_add_card
    (A B C : Submodule K (ι → K)) (i : ℕ) (y : ι → K) :
    finrank K A + finrank K (B.euclideanDual * C ^ (i - 1)) ≤
      finrank K (A.powerErrorLocatingKernel B C i y) + Fintype.card ι := by
  have h1 := finrank_le_finrank_errorLocatingKernel_add
    A (B.euclideanDual * C ^ (i - 1)).euclideanDual (y ^ i)
  have h2 := Submodule.finrank_add_finrank_euclideanDual (B.euclideanDual * C ^ (i - 1))
  rw [← powerErrorLocatingKernel_def] at h1
  omega

/-- Whenever `Fintype.card ι < finrank K A + finrank K (B.euclideanDual * C ^ (i - 1))`, the
`i`-th power error-locating kernel `A.powerErrorLocatingKernel B C i y` is nontrivial (`≠ ⊥`). -/
theorem powerErrorLocatingKernel_ne_bot_of_card_lt {A B C : Submodule K (ι → K)} {i : ℕ}
    (hdim : Fintype.card ι < finrank K A + finrank K (B.euclideanDual * C ^ (i - 1)))
    (y : ι → K) :
    A.powerErrorLocatingKernel B C i y ≠ ⊥ := by
  intro hbot
  have hle := finrank_add_finrank_le_finrank_powerErrorLocatingKernel_add_card A B C i y
  rw [hbot, finrank_bot, zero_add] at hle
  omega

end PowerErrorLocatingKernelField

/-! ### 5. Non-Vacuity, Sharpness, and Power-Refinement Witnesses -/

section Witnesses

private def ternaryLocA1 : Fin 4 → ZMod 3 := ![1, 2, 0, 0]

private def ternaryLocA2 : Fin 4 → ZMod 3 := ![0, 1, 2, 1]

private def ternaryCodeB0 : Fin 4 → ZMod 3 := ![1, 1, 1, 0]

private def ternaryWitnessA : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  Submodule.span (ZMod 3) {ternaryLocA1, ternaryLocA2}

private def ternaryWitnessC : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  Submodule.span (ZMod 3) {ternaryCodeB0}

private lemma ternaryLocA1_mem : ternaryLocA1 ∈ ternaryWitnessA :=
  Submodule.subset_span (Set.mem_insert _ _)

private lemma ternaryLocA2_mem : ternaryLocA2 ∈ ternaryWitnessA :=
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

private lemma ternaryCodeB0_mem : ternaryCodeB0 ∈ ternaryWitnessC :=
  Submodule.subset_span rfl

private lemma ternaryWitnessC_apply_three {v : Fin 4 → ZMod 3} (hv : v ∈ ternaryWitnessC) :
    v 3 = 0 := by
  rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
  simp [ternaryCodeB0]

private lemma ternaryWitness_mul_le_euclideanDual :
    ternaryWitnessA * ternaryWitnessC ≤ ternaryWitnessC.euclideanDual := by
  rw [Submodule.mul_le]
  intro a ha c hc
  rw [Submodule.mem_euclideanDual', ternaryWitnessC]
  have hdual : ternaryCodeB0 ∈ (ternaryWitnessA * ternaryWitnessC).euclideanDual := by
    rw [ternaryWitnessA, ternaryWitnessC, Submodule.span_mul_span,
      Submodule.mem_euclideanDual_span]
    rintro _ ⟨x, rfl | rfl, y, rfl, rfl⟩ <;> decide
  have hac_zero := Submodule.mem_euclideanDual.mp hdual (a * c) (Submodule.mul_mem_mul ha hc)
  intro b hb
  rcases Submodule.mem_span_singleton.mp hb with ⟨r, rfl⟩
  rw [dotProduct_smul, hac_zero, smul_zero]

/-- Joint non-vacuity and error-annihilation sharpness over `ZMod 3` on `Fin 4`: there exist
linear codes `A, B, C` with `⊥ < A * C < ⊤` and `A * C ≤ B.euclideanDual`, a nonzero codeword
`c ∈ C`, a nonzero error `e`, a nonzero locator `a ∈ A` with `a * e = 0` belonging to
`A.powerErrorLocatingKernel B C i (c + e)` for all `i ≥ 1`, and `a' ∈ A` with `a' * e ≠ 0`
failing membership in `A.errorLocatingKernel B (c + e)`. -/
theorem exists_nontrivial_starProduct_and_errorLocatingKernel_zmod_three :
    ∃ (A B C : Submodule (ZMod 3) (Fin 4 → ZMod 3)) (c e a a' : Fin 4 → ZMod 3),
      ⊥ < A * C ∧ A * C < ⊤ ∧ A * C ≤ B.euclideanDual ∧
      c ∈ C ∧ c ≠ 0 ∧ e ≠ 0 ∧ a ∈ A ∧ a ≠ 0 ∧ a * e = 0 ∧
      (∀ i, 1 ≤ i → a ∈ A.powerErrorLocatingKernel B C i (c + e)) ∧
      a' ∈ A ∧ a' * e ≠ 0 ∧ a' ∉ A.errorLocatingKernel B (c + e) := by
  let e : Fin 4 → ZMod 3 := ![0, 0, 1, 2]
  have ha1e : ternaryLocA1 * e = 0 := by decide
  refine ⟨ternaryWitnessA, ternaryWitnessC, ternaryWitnessC, ternaryCodeB0, e,
    ternaryLocA1, ternaryLocA2, ?_, ?_, ternaryWitness_mul_le_euclideanDual,
    ternaryCodeB0_mem, by decide, by decide, ternaryLocA1_mem, by decide, ha1e,
    fun i hi ↦ mem_powerErrorLocatingKernel_of_add_eq hi rfl ternaryCodeB0_mem ternaryLocA1_mem ha1e
      ternaryWitness_mul_le_euclideanDual,
    ternaryLocA2_mem, by decide, fun hmem ↦ (by decide : (ternaryLocA2 * (ternaryCodeB0 + e)) ⬝ᵥ
      ternaryCodeB0 ≠ 0) (hmem.2 ternaryCodeB0 ternaryCodeB0_mem)⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have hprod := Submodule.mul_mem_mul ternaryLocA1_mem ternaryCodeB0_mem
    rw [hbot, Submodule.mem_bot] at hprod
    exact (by decide : ternaryLocA1 * ternaryCodeB0 ≠ 0) hprod
  · rw [lt_top_iff_ne_top]
    intro htop
    have hmem : Pi.single (3 : Fin 4) (1 : ZMod 3) ∈ ternaryWitnessA * ternaryWitnessC :=
      htop ▸ trivial
    have hzero3 : ∀ w ∈ ternaryWitnessA * ternaryWitnessC, w 3 = 0 := fun w hw ↦
      Submodule.mul_induction_on hw
        (fun u _ v hv ↦ by simp [ternaryWitnessC_apply_three hv])
        (fun u v hu hv ↦ by simp [hu, hv])
    exact (by decide : Pi.single (3 : Fin 4) (1 : ZMod 3) 3 ≠ 0) (hzero3 _ hmem)

/-- Strict higher-order power refinement over `ZMod 3` on `Fin 4`: there exist linear codes
`A, B, C` with `A * C ≤ B.euclideanDual`, a codeword `c ∈ C`, and a nonzero error `e` such that
`⊥ < A.powerErrorLocatingKernel B C 2 (c + e) < A.powerErrorLocatingKernel B C 1 (c + e)`. -/
theorem exists_powerErrorLocatingKernel_strict_lt_zmod_three :
    ∃ (A B C : Submodule (ZMod 3) (Fin 4 → ZMod 3)) (c e : Fin 4 → ZMod 3),
      A * C ≤ B.euclideanDual ∧ c ∈ C ∧ e ≠ 0 ∧
      ⊥ < A.powerErrorLocatingKernel B C 2 (c + e) ∧
      A.powerErrorLocatingKernel B C 2 (c + e) < A.powerErrorLocatingKernel B C 1 (c + e) := by
  let e' : Fin 4 → ZMod 3 := Pi.single 3 1
  have ha1e : ternaryLocA1 * e' = 0 := by decide
  refine ⟨ternaryWitnessA, ternaryWitnessC, ternaryWitnessC, ternaryCodeB0, e',
    ternaryWitness_mul_le_euclideanDual, ternaryCodeB0_mem, by decide, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have hmem := mem_powerErrorLocatingKernel_of_add_eq (i := 2) (by omega) rfl ternaryCodeB0_mem
      ternaryLocA1_mem ha1e ternaryWitness_mul_le_euclideanDual
    rw [hbot, Submodule.mem_bot] at hmem
    exact (by decide : ternaryLocA1 ≠ 0) hmem
  · have hker1 :
        ternaryWitnessA.powerErrorLocatingKernel ternaryWitnessC ternaryWitnessC 1
          (ternaryCodeB0 + e') = ternaryWitnessA := by
      rw [powerErrorLocatingKernel_one]
      refine le_antisymm (errorLocatingKernel_le _ _ _) ?_
      rw [ternaryWitnessA, Submodule.span_le]
      rintro a (rfl | rfl)
      · refine mem_errorLocatingKernel_iff.mpr ⟨ternaryLocA1_mem, fun b hb ↦ ?_⟩
        rcases Submodule.mem_span_singleton.mp hb with ⟨r, rfl⟩
        rw [dotProduct_smul, show (ternaryLocA1 * (ternaryCodeB0 + e')) ⬝ᵥ ternaryCodeB0 = 0
          by decide, smul_zero]
      · refine mem_errorLocatingKernel_iff.mpr ⟨ternaryLocA2_mem, fun b hb ↦ ?_⟩
        rcases Submodule.mem_span_singleton.mp hb with ⟨r, rfl⟩
        rw [dotProduct_smul, show (ternaryLocA2 * (ternaryCodeB0 + e')) ⬝ᵥ ternaryCodeB0 = 0
          by decide, smul_zero]
    rw [hker1, lt_iff_le_and_ne]
    refine ⟨powerErrorLocatingKernel_le _ _ _ _ _, fun heq ↦ ?_⟩
    have ha2_mem : ternaryLocA2 ∈
        ternaryWitnessA.powerErrorLocatingKernel ternaryWitnessC ternaryWitnessC 2
          (ternaryCodeB0 + e') := by
      rw [heq]
      exact ternaryLocA2_mem
    rw [powerErrorLocatingKernel_two, mem_errorLocatingKernel_iff] at ha2_mem
    have he'_dual : e' ∈ (ternaryWitnessC.euclideanDual * ternaryWitnessC).euclideanDual := by
      rw [mem_euclideanDual_mul_iff]
      intro u _ v hv
      change (u * v) ⬝ᵥ Pi.single 3 1 = 0
      rw [dotProduct_single_one]
      simp [ternaryWitnessC_apply_three hv]
    exact (by decide : (ternaryLocA2 * (ternaryCodeB0 + e') ^ 2) ⬝ᵥ e' ≠ 0)
      (ha2_mem.2 e' he'_dual)

/-- Sharpness of `1 ≤ i` in `mem_powerErrorLocatingKernel_of_add_eq`: at `i = 0`, an error
locator `a ∈ A` satisfying `a * e = 0` and `A * C ≤ B.euclideanDual` need not belong to
`A.powerErrorLocatingKernel B C 0 (c + e)`. -/
theorem exists_not_mem_powerErrorLocatingKernel_zero_zmod_two :
    ∃ (A B C : Submodule (ZMod 2) (Fin 2 → ZMod 2)) (c e a : Fin 2 → ZMod 2),
      A * C ≤ B.euclideanDual ∧ c ∈ C ∧ a ∈ A ∧ a * e = 0 ∧
      a ∉ A.powerErrorLocatingKernel B C 0 (c + e) := by
  let a : Fin 2 → ZMod 2 := ![1, 0]
  let c : Fin 2 → ZMod 2 := ![0, 1]
  let A : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {a}
  let C : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {c}
  refine ⟨A, A, C, c, 0, a, ?_, Submodule.subset_span rfl, Submodule.subset_span rfl,
    mul_zero a, fun hmem ↦ ?_⟩
  · change Submodule.span (ZMod 2) {a} * Submodule.span (ZMod 2) {c} ≤ A.euclideanDual
    rw [Submodule.span_mul_span]
    have hset : ({a} : Set (Fin 2 → ZMod 2)) * {c} = {0} := by
      ext w
      simp only [Set.mem_mul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, ha', _, hc', hw⟩ ↦ by subst ha' hc' hw; decide,
        fun hw ↦ hw ▸ ⟨a, rfl, c, rfl, by decide⟩⟩
    rw [hset, Submodule.span_zero_singleton]
    exact bot_le
  · have ha_dual : a ∈ (A.euclideanDual * C ^ (0 - 1)).euclideanDual := by
      change a ∈ (A.euclideanDual * C ^ 0).euclideanDual
      rw [pow_zero, mul_one, Submodule.euclideanDual_euclideanDual]
      exact Submodule.subset_span rfl
    exact (by decide : (a * (c + 0) ^ 0) ⬝ᵥ a ≠ 0) (hmem.2 a ha_dual)

end Witnesses

end Submodule
