module


public import TauCeti.RingTheory.Polynomial.DegreeLT
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Sym.Card
import PaperLib.InformationTheory.Coding.SchurProduct

/-!
# Schur Products of Linear Codes, Polynomial Product Spaces, and GRS Shortenings

This module develops the componentwise Schur (Hadamard) product of linear codes over semirings
and fields (factored onto Pointwise submodule multiplication `A * B` and `A ^ 2`), polynomial
product subspaces in `R[X]` (factored onto `P * Q` and `P ^ 2`), the full polynomial evaluation
bridge for Generalized Reed–Solomon (GRS) codes, and the polynomial ideal correspondence for
shortened GRS codes:

1. **Schur product of linear codes (`CodingTheory.schurCode`, `CodingTheory.schurSquare`)**: for
   submodules `A B : Submodule R (ι → R)` over a semiring `R`, `schurCode A B := A * B` and
   `schurSquare A := A ^ 2`. We establish the membership characterization (`mem_schurCode_iff`),
   commutativity over commutative semirings (`schurCode_comm`), monotonicity, bot/sup
   distributivity, compatibility with puncturing (`puncture_schurCode`) and shortening
   (`schurCode_shorten_le`, whose reverse inclusion fails in general), and the quadratic
   dimension bounds `finrank_schurCode_le` and `finrank_schurSquare_le` over fields.
2. **Polynomial product subspaces (`Polynomial.mulSubspace`, `Polynomial.squareSubspace`)**: for
   submodules `P Q : Submodule R R[X]`, `mulSubspace P Q := P * Q` and `squareSubspace P := P ^ 2`,
   with full algebraic API, quadratic dimension bounds over fields, and the exact degree-bound
   multiplication identity
   `mulSubspace (Polynomial.degreeLT F k) (Polynomial.degreeLT F l) =`
   `Polynomial.degreeLT F (k + l - 1)` for `1 ≤ k` and `1 ≤ l`.
3. **Full polynomial evaluation and Schur-product bridge (`CodingTheory.grsFullEvalLinearMap`)**:
   the unbounded weighted evaluation linear map `F[X] →ₗ[F] (ι → F)` satisfies
   `grsCode α v k = (Polynomial.degreeLT F k).map (grsFullEvalLinearMap α v)`, is injective on
   `Polynomial.degreeLT F (Fintype.card ι)` when `α` is injective, intertwines `mulSubspace` with
   `schurCode` (`schurCode_map_grsFullEvalLinearMap`), preserves dimension below `Fintype.card ι`,
   and yields `schurCode (grsCode α v k) (grsCode α w l) = grsCode α (v * w) (k + l - 1)` for
   `1 ≤ k` and `1 ≤ l`.
4. **Shortening of GRS codes (`CodingTheory.vanishingPoly`, `CodingTheory.shortenGRSMultiplier`)**:
   for an injective evaluation locus `α` and finite deleted coordinate set `I : Finset ι`,
   vanishing on `I` corresponds to divisibility by `vanishingPoly α I = ∏ i ∈ I, (X - C (α i))`,
   identifying `shorten (grsCode α v k) {x | x ∉ I}` with
   `grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card)`.
5. **Concrete witnesses over `ZMod 5`**: non-vacuity and sharpness witnesses verify the Schur
   product, dimension bounds, and GRS shortening identities on Reed–Solomon codes over `ZMod 5`,
   together with witnesses showing that the reverse shortening inclusion and the `k = 0` case of
   `mulSubspace_degreeLT` fail in general.

## Main declarations

* `CodingTheory.schurCode`, `CodingTheory.schurSquare`, `CodingTheory.mem_schurCode_iff`,
  `CodingTheory.mul_mem_schurCode`, `CodingTheory.mul_mem_schurSquare`,
  `CodingTheory.schurCode_comm`, `CodingTheory.schurCode_mono`, `CodingTheory.schurCode_bot_left`,
  `CodingTheory.schurCode_bot_right`, `CodingTheory.schurCode_sup_left`,
  `CodingTheory.schurCode_sup_right`, `CodingTheory.schurCode_shorten_le`,
  `CodingTheory.puncture_schurCode`, `CodingTheory.finrank_schurCode_le`,
  `CodingTheory.finrank_schurSquare_le`.
* `Polynomial.mulSubspace`, `Polynomial.squareSubspace`, `Polynomial.mul_mem_mulSubspace`,
  `Polynomial.mulSubspace_comm`, `Polynomial.mulSubspace_mono`, `Polynomial.mulSubspace_sup_left`,
  `Polynomial.mulSubspace_sup_right`, `Polynomial.finrank_mulSubspace_le`,
  `Polynomial.finrank_squareSubspace_le`, `Polynomial.mulSubspace_degreeLT`.
* `CodingTheory.grsFullEvalLinearMap`, `CodingTheory.grsCode_eq_map_degreeLT`,
  `CodingTheory.injectiveOn_degreeLT_grsFullEvalLinearMap`,
  `CodingTheory.schurCode_map_grsFullEvalLinearMap`,
  `CodingTheory.finrank_schurCode_map_grsFullEvalLinearMap_le`,
  `CodingTheory.finrank_schurCode_map_grsFullEvalLinearMap_eq`,
  `CodingTheory.grsCode_schurCode_grsCode`, `CodingTheory.finrank_schurCode_grsCode`.
* `CodingTheory.vanishingPoly`, `CodingTheory.natDegree_vanishingPoly`,
  `CodingTheory.monic_vanishingPoly`, `CodingTheory.eval_vanishingPoly_eq_zero_iff`,
  `CodingTheory.vanishingPoly_dvd_iff_forall_eval_eq_zero`, `CodingTheory.shortenGRSMultiplier`,
  `CodingTheory.mem_shorten_map_grsFullEvalLinearMap_iff`, `CodingTheory.shorten_grsCode`,
  `CodingTheory.finrank_shorten_grsCode`.

## References

* Alain Couvreur, Rakhi Pratihar, Nihan Tanısalı, Ilaria Zappatore, *On the structure of the
  Schur squares of Twisted Generalized Reed-Solomon codes and application to cryptanalysis*,
  arXiv:2412.15160 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Pointwise

private theorem mem_mul_iff {R E : Type*} [Semiring R] [Semiring E] [Module R E]
    [IsScalarTower R E E] (A B : Submodule R E) (x : E) :
    x ∈ A * B ↔
      ∃ n : ℕ, ∃ a b : Fin n → E,
        (∀ k, a k ∈ A) ∧ (∀ k, b k ∈ B) ∧ x = ∑ k, a k * b k := by
  refine ⟨fun hx ↦ Submodule.mul_induction_on hx
    (fun a ha b hb ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ha, fun _ ↦ hb, by simp⟩) ?_,
    fun ⟨n, a, b, ha, hb, hx⟩ ↦ hx ▸ Submodule.sum_mem _ fun k _ ↦
      Submodule.mul_mem_mul (ha k) (hb k)⟩
  rintro x y ⟨m, a₁, b₁, ha₁, hb₁, rfl⟩ ⟨n, a₂, b₂, ha₂, hb₂, rfl⟩
  refine ⟨m + n, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂,
    fun k ↦ Fin.addCases (motive := fun k ↦ Fin.addCases a₁ a₂ k ∈ A)
      (fun i ↦ by simpa using ha₁ i) (fun j ↦ by simpa using ha₂ j) k,
    fun k ↦ Fin.addCases (motive := fun k ↦ Fin.addCases b₁ b₂ k ∈ B)
      (fun i ↦ by simpa using hb₁ i) (fun j ↦ by simpa using hb₂ j) k, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]

private theorem finrank_le_card_of_le_span_range {F E γ : Type*} [Field F]
    [AddCommGroup E] [Module F E] [Fintype γ] {M : Submodule F E} {φ : γ → E}
    (hM : M ≤ Submodule.span F (Set.range φ)) :
    Module.finrank F M ≤ Fintype.card γ := by
  classical
  have hfin : Module.Finite F (Submodule.span F (Set.range φ)) :=
    Module.Finite.span_of_finite F (Set.finite_range φ)
  refine (Submodule.finrank_mono hM).trans ((finrank_span_le_card (Set.range φ)).trans ?_)
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans_eq Finset.card_univ

private theorem finiteDimensional_of_le_span_range {F E γ : Type*} [Field F]
    [AddCommGroup E] [Module F E] [Finite γ] {M : Submodule F E} {φ : γ → E}
    (hM : M ≤ Submodule.span F (Set.range φ)) :
    FiniteDimensional F M := by
  have hfin : Module.Finite F (Submodule.span F (Set.range φ)) :=
    Module.Finite.span_of_finite F (Set.finite_range φ)
  exact Submodule.finiteDimensional_of_le hM

private theorem eq_sum_finBasis {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (A : Submodule F E) [FiniteDimensional F A] {a : E} (ha : a ∈ A) :
    a = ∑ i, (Module.finBasis F A).repr ⟨a, ha⟩ i • (Module.finBasis F A i : E) := by
  simpa only [map_sum, map_smul, Submodule.coe_subtype] using
    congrArg A.subtype ((Module.finBasis F A).sum_repr ⟨a, ha⟩).symm

private theorem mul_le_span_basis {F E : Type*} [Field F] [Ring E] [Algebra F E]
    (A B : Submodule F E) [FiniteDimensional F A] [FiniteDimensional F B] :
    A * B ≤ Submodule.span F (Set.range fun p :
        Fin (Module.finrank F A) × Fin (Module.finrank F B) ↦
          (Module.finBasis F A p.1 : E) * (Module.finBasis F B p.2 : E)) := by
  rw [Submodule.mul_le]
  intro a ha b hb
  rw [eq_sum_finBasis A ha, eq_sum_finBasis B hb, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [smul_mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

private theorem sq_le_span_sym2 {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (A : Submodule F E) [FiniteDimensional F A] :
    A ^ 2 ≤ Submodule.span F (Set.range
        (Sym2.lift ⟨fun i j : Fin (Module.finrank F A) ↦
          (Module.finBasis F A i : E) * (Module.finBasis F A j : E),
          fun _ _ ↦ mul_comm _ _⟩)) := by
  rw [pow_two, Submodule.mul_le]
  intro a ha b hb
  rw [eq_sum_finBasis A ha, eq_sum_finBasis A hb, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [smul_mul_smul_comm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s(i, j), rfl⟩)

/-! ### Componentwise Schur product of linear codes -/

namespace CodingTheory

open TauCeti

section SchurSemiring

variable {R ι : Type*} [Semiring R]

/-- The **Schur (componentwise) product** `schurCode A B` of two submodules `A, B ≤ ι → R`,
defined as the Pointwise submodule product `A * B`. -/
def schurCode (A B : Submodule R (ι → R)) : Submodule R (ι → R) := A * B

/-- Identification of `CodingTheory.schurCode` with `A * B`. -/
theorem schurCode_eq_mul (A B : Submodule R (ι → R)) : schurCode A B = A * B := by
  rw [schurCode]

/-- Span presentation of `schurCode A B`. -/
theorem schurCode_def (A B : Submodule R (ι → R)) :
    schurCode A B = Submodule.span R { z | ∃ a ∈ A, ∃ b ∈ B, z = a * b } := by
  rw [schurCode_eq_mul]
  exact le_antisymm
    (Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)
    (Submodule.span_le.mpr fun _ ⟨_, ha, _, hb, h⟩ ↦ h ▸ Submodule.mul_mem_mul ha hb)

/-- The **Schur square** `schurSquare A` of a submodule `A ≤ ι → R`, defined as `A ^ 2`. -/
def schurSquare (A : Submodule R (ι → R)) : Submodule R (ι → R) := A ^ 2

/-- Identification of `CodingTheory.schurSquare` with `A ^ 2`. -/
theorem schurSquare_eq_pow (A : Submodule R (ι → R)) : schurSquare A = A ^ 2 := by
  rw [schurSquare]

/-- `schurSquare A` is `schurCode A A`. -/
theorem schurSquare_def (A : Submodule R (ι → R)) : schurSquare A = schurCode A A := by
  rw [schurSquare_eq_pow, schurCode_eq_mul, Submodule.pow_succ, Submodule.pow_one]

/-- The componentwise product `a * b` of `a ∈ A` and `b ∈ B` lies in `schurCode A B`. -/
theorem mul_mem_schurCode {A B : Submodule R (ι → R)} {a b : ι → R}
    (ha : a ∈ A) (hb : b ∈ B) : a * b ∈ schurCode A B :=
  Submodule.mul_mem_mul ha hb

/-- The componentwise product `a * b` of `a, b ∈ A` lies in `schurSquare A`. -/
theorem mul_mem_schurSquare {A : Submodule R (ι → R)} {a b : ι → R}
    (ha : a ∈ A) (hb : b ∈ A) : a * b ∈ schurSquare A := by
  rw [schurSquare_def]; exact mul_mem_schurCode ha hb

/-- An element of `ι → R` belongs to `schurCode A B` if and only if it is a finite sum of
componentwise products `a k * b k` with `a k ∈ A` and `b k ∈ B`. -/
theorem mem_schurCode_iff {A B : Submodule R (ι → R)} {x : ι → R} :
    x ∈ schurCode A B ↔
      ∃ n : ℕ, ∃ a b : Fin n → ι → R,
        (∀ k, a k ∈ A) ∧ (∀ k, b k ∈ B) ∧ x = ∑ k, a k * b k :=
  mem_mul_iff A B x

/-- The Schur product is monotone in both arguments. -/
@[gcongr]
theorem schurCode_mono {A₁ A₂ B₁ B₂ : Submodule R (ι → R)}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : schurCode A₁ B₁ ≤ schurCode A₂ B₂ :=
  mul_le_mul' hA hB

/-- The Schur square is monotone. -/
@[gcongr]
theorem schurSquare_mono {A₁ A₂ : Submodule R (ι → R)} (hA : A₁ ≤ A₂) :
    schurSquare A₁ ≤ schurSquare A₂ := by
  rw [schurSquare_def, schurSquare_def]; exact schurCode_mono hA hA

/-- The Schur product with `⊥` on the left is `⊥`. -/
@[simp]
theorem schurCode_bot_left (B : Submodule R (ι → R)) : schurCode ⊥ B = ⊥ :=
  Submodule.bot_mul B

/-- The Schur product with `⊥` on the right is `⊥`. -/
@[simp]
theorem schurCode_bot_right (A : Submodule R (ι → R)) : schurCode A ⊥ = ⊥ :=
  Submodule.mul_bot A

/-- The Schur square of `⊥` is `⊥`. -/
@[simp]
theorem schurSquare_bot : schurSquare (⊥ : Submodule R (ι → R)) = ⊥ := by
  rw [schurSquare_def]; exact schurCode_bot_left ⊥

/-- The Schur product distributes over finite joins on the left. -/
theorem schurCode_sup_left (A₁ A₂ B : Submodule R (ι → R)) :
    schurCode (A₁ ⊔ A₂) B = schurCode A₁ B ⊔ schurCode A₂ B :=
  Submodule.sup_mul A₁ A₂ B

/-- The Schur product distributes over finite joins on the right. -/
theorem schurCode_sup_right (A B₁ B₂ : Submodule R (ι → R)) :
    schurCode A (B₁ ⊔ B₂) = schurCode A B₁ ⊔ schurCode A B₂ :=
  Submodule.mul_sup A B₁ B₂

end SchurSemiring

section SchurCommSemiring

/-- Over a commutative semiring, the Schur product of linear codes is commutative. -/
theorem schurCode_comm {R ι : Type*} [CommSemiring R] (A B : Submodule R (ι → R)) :
    schurCode A B = schurCode B A :=
  mul_comm A B

end SchurCommSemiring

section SchurField

variable {F ι : Type*} [Field F]

/-- The Schur product of shortened linear codes is contained in the shortening of their Schur
product. (The reverse inclusion fails in general when a product `a * b` vanishes off `s` without
either factor vanishing off `s`.) -/
theorem schurCode_shorten_le (A B : LinearCode F ι) (s : Set ι) :
    schurCode (shorten A s) (shorten B s) ≤ shorten (schurCode A B) s := by
  rw [schurCode_eq_mul, Submodule.mul_le]
  intro u hu v hv
  obtain ⟨a, ha, ha0, hau⟩ := mem_shorten.mp hu
  obtain ⟨b, hb, hb0, hbv⟩ := mem_shorten.mp hv
  refine mem_shorten.mpr ⟨a * b, mul_mem_schurCode ha hb, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · simp [ha0 i hi, hb0 i hi]
  · simp [hau j, hbv j]

/-- The Schur square of a shortened linear code is contained in the shortening of its Schur
square. -/
theorem schurSquare_shorten_le (A : LinearCode F ι) (s : Set ι) :
    schurSquare (shorten A s) ≤ shorten (schurSquare A) s := by
  rw [schurSquare_def, schurSquare_def]; exact schurCode_shorten_le A A s

/-- Puncturing a linear code commutes with the Schur product. -/
theorem puncture_schurCode (A B : LinearCode F ι) (s : Set ι) :
    puncture (schurCode A B) s = schurCode (puncture A s) (puncture B s) := by
  refine le_antisymm ?_ (Submodule.mul_le.mpr fun _ hu _ hv ↦ ?_)
  · rw [puncture_def, Submodule.map_le_iff_le_comap, schurCode_eq_mul, Submodule.mul_le]
    intro a ha b hb
    rw [Submodule.mem_comap]
    convert mul_mem_schurCode (mem_puncture.mpr ⟨a, ha, fun _ ↦ rfl⟩)
      (mem_puncture.mpr ⟨b, hb, fun _ ↦ rfl⟩) using 1
    ext j; rfl
  · obtain ⟨a, ha, hau⟩ := mem_puncture.mp hu
    obtain ⟨b, hb, hbv⟩ := mem_puncture.mp hv
    exact mem_puncture.mpr ⟨a * b, mul_mem_schurCode ha hb, fun j ↦ by simp [hau j, hbv j]⟩

/-- The Schur product of two finite-dimensional linear codes is finite-dimensional. -/
instance finiteDimensional_schurCode (A B : Submodule F (ι → F))
    [FiniteDimensional F A] [FiniteDimensional F B] :
    FiniteDimensional F (schurCode A B) :=
  finiteDimensional_of_le_span_range (mul_le_span_basis A B)

/-- The Schur square of a finite-dimensional linear code is finite-dimensional. -/
instance finiteDimensional_schurSquare (A : Submodule F (ι → F)) [FiniteDimensional F A] :
    FiniteDimensional F (schurSquare A) := by
  rw [schurSquare_def]; exact finiteDimensional_schurCode A A

/-- **Quadratic dimension bound for Schur products**: for finite-dimensional linear codes `A, B`
over a field `F`, `finrank F (schurCode A B) ≤ finrank F A * finrank F B`. -/
theorem finrank_schurCode_le (A B : Submodule F (ι → F))
    [FiniteDimensional F A] [FiniteDimensional F B] :
    Module.finrank F (schurCode A B) ≤ Module.finrank F A * Module.finrank F B := by
  refine (finrank_le_card_of_le_span_range (mul_le_span_basis A B)).trans_eq ?_
  simp

/-- **Symmetric quadratic dimension bound for Schur squares**: for a finite-dimensional linear code
`A` over a field `F`, `finrank F (schurSquare A) ≤ (finrank F A + 1).choose 2`. -/
theorem finrank_schurSquare_le (A : Submodule F (ι → F)) [FiniteDimensional F A] :
    Module.finrank F (schurSquare A) ≤ (Module.finrank F A + 1).choose 2 := by
  refine (finrank_le_card_of_le_span_range (sq_le_span_sym2 A)).trans_eq ?_
  rw [Sym2.card, Fintype.card_fin]

end SchurField

end CodingTheory

/-! ### Polynomial product subspaces -/

namespace Polynomial

section MulSubspaceSemiring

variable {R : Type*} [Semiring R]

/-- The **polynomial product subspace** `mulSubspace P Q` of two `R`-submodules `P, Q ≤ R[X]`,
defined as the Pointwise submodule product `P * Q`. -/
def mulSubspace (P Q : Submodule R R[X]) : Submodule R R[X] := P * Q

/-- Identification of `Polynomial.mulSubspace` with `P * Q`. -/
theorem mulSubspace_eq_mul (P Q : Submodule R R[X]) : mulSubspace P Q = P * Q := by
  rw [mulSubspace]

/-- Span presentation of `mulSubspace P Q`. -/
theorem mulSubspace_def (P Q : Submodule R R[X]) :
    mulSubspace P Q = Submodule.span R { h | ∃ f ∈ P, ∃ g ∈ Q, h = f * g } := by
  rw [mulSubspace_eq_mul]
  exact le_antisymm
    (Submodule.mul_le.mpr fun f hf g hg ↦ Submodule.subset_span ⟨f, hf, g, hg, rfl⟩)
    (Submodule.span_le.mpr fun _ ⟨_, hf, _, hg, h⟩ ↦ h ▸ Submodule.mul_mem_mul hf hg)

/-- The **polynomial square subspace** `squareSubspace P := P ^ 2`. -/
def squareSubspace (P : Submodule R R[X]) : Submodule R R[X] := P ^ 2

/-- Identification of `Polynomial.squareSubspace` with `P ^ 2`. -/
theorem squareSubspace_eq_pow (P : Submodule R R[X]) : squareSubspace P = P ^ 2 := by
  rw [squareSubspace]

/-- `squareSubspace P` is `mulSubspace P P`. -/
theorem squareSubspace_def (P : Submodule R R[X]) : squareSubspace P = mulSubspace P P := by
  rw [squareSubspace_eq_pow, mulSubspace_eq_mul, Submodule.pow_succ, Submodule.pow_one]

/-- The product `f * g` of `f ∈ P` and `g ∈ Q` belongs to `mulSubspace P Q`. -/
theorem mul_mem_mulSubspace {P Q : Submodule R R[X]} {f g : R[X]}
    (hf : f ∈ P) (hg : g ∈ Q) : f * g ∈ mulSubspace P Q :=
  Submodule.mul_mem_mul hf hg

/-- The product `f * g` of `f, g ∈ P` belongs to `squareSubspace P`. -/
theorem mul_mem_squareSubspace {P : Submodule R R[X]} {f g : R[X]}
    (hf : f ∈ P) (hg : g ∈ P) : f * g ∈ squareSubspace P := by
  rw [squareSubspace_def]; exact mul_mem_mulSubspace hf hg

/-- A polynomial belongs to `mulSubspace P Q` if and only if it is a finite sum of products
`f k * g k` with `f k ∈ P` and `g k ∈ Q`. -/
theorem mem_mulSubspace_iff {P Q : Submodule R R[X]} {h : R[X]} :
    h ∈ mulSubspace P Q ↔
      ∃ n : ℕ, ∃ f g : Fin n → R[X],
        (∀ k, f k ∈ P) ∧ (∀ k, g k ∈ Q) ∧ h = ∑ k, f k * g k :=
  mem_mul_iff P Q h

/-- Polynomial product subspaces are monotone in both arguments. -/
@[gcongr]
theorem mulSubspace_mono {P₁ P₂ Q₁ Q₂ : Submodule R R[X]} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂) :
    mulSubspace P₁ Q₁ ≤ mulSubspace P₂ Q₂ :=
  mul_le_mul' hP hQ

/-- Polynomial square subspaces are monotone. -/
@[gcongr]
theorem squareSubspace_mono {P₁ P₂ : Submodule R R[X]} (hP : P₁ ≤ P₂) :
    squareSubspace P₁ ≤ squareSubspace P₂ := by
  rw [squareSubspace_def, squareSubspace_def]; exact mulSubspace_mono hP hP

/-- The polynomial product with `⊥` on the left is `⊥`. -/
@[simp]
theorem mulSubspace_bot_left (Q : Submodule R R[X]) : mulSubspace ⊥ Q = ⊥ :=
  Submodule.bot_mul Q

/-- The polynomial product with `⊥` on the right is `⊥`. -/
@[simp]
theorem mulSubspace_bot_right (P : Submodule R R[X]) : mulSubspace P ⊥ = ⊥ :=
  Submodule.mul_bot P

/-- The polynomial square of `⊥` is `⊥`. -/
@[simp]
theorem squareSubspace_bot : squareSubspace (⊥ : Submodule R R[X]) = ⊥ := by
  rw [squareSubspace_def]; exact mulSubspace_bot_left ⊥

/-- Polynomial product subspaces distribute over finite joins on the left. -/
theorem mulSubspace_sup_left (P₁ P₂ Q : Submodule R R[X]) :
    mulSubspace (P₁ ⊔ P₂) Q = mulSubspace P₁ Q ⊔ mulSubspace P₂ Q :=
  Submodule.sup_mul P₁ P₂ Q

/-- Polynomial product subspaces distribute over finite joins on the right. -/
theorem mulSubspace_sup_right (P Q₁ Q₂ : Submodule R R[X]) :
    mulSubspace P (Q₁ ⊔ Q₂) = mulSubspace P Q₁ ⊔ mulSubspace P Q₂ :=
  Submodule.mul_sup P Q₁ Q₂

end MulSubspaceSemiring

section MulSubspaceCommSemiring

/-- Over a commutative semiring, `mulSubspace` is commutative. -/
theorem mulSubspace_comm {R : Type*} [CommSemiring R] (P Q : Submodule R R[X]) :
    mulSubspace P Q = mulSubspace Q P :=
  mul_comm P Q

end MulSubspaceCommSemiring

section MulSubspaceField

variable {F : Type*} [Field F]

/-- The polynomial product of two finite-dimensional subspaces of `F[X]` is finite-dimensional. -/
instance finiteDimensional_mulSubspace (P Q : Submodule F F[X])
    [FiniteDimensional F P] [FiniteDimensional F Q] :
    FiniteDimensional F (mulSubspace P Q) :=
  finiteDimensional_of_le_span_range (mul_le_span_basis P Q)

/-- The polynomial square of a finite-dimensional subspace of `F[X]` is finite-dimensional. -/
instance finiteDimensional_squareSubspace (P : Submodule F F[X]) [FiniteDimensional F P] :
    FiniteDimensional F (squareSubspace P) := by
  rw [squareSubspace_def]; exact finiteDimensional_mulSubspace P P

/-- **Quadratic dimension bound for polynomial product subspaces**: for finite-dimensional subspaces
`P, Q ≤ F[X]`, `finrank F (mulSubspace P Q) ≤ finrank F P * finrank F Q`. -/
theorem finrank_mulSubspace_le (P Q : Submodule F F[X])
    [FiniteDimensional F P] [FiniteDimensional F Q] :
    Module.finrank F (mulSubspace P Q) ≤ Module.finrank F P * Module.finrank F Q := by
  refine (finrank_le_card_of_le_span_range (mul_le_span_basis P Q)).trans_eq ?_
  simp

/-- **Symmetric quadratic dimension bound for polynomial square subspaces**: for a
finite-dimensional subspace `P ≤ F[X]`,
`finrank F (squareSubspace P) ≤ (finrank F P + 1).choose 2`. -/
theorem finrank_squareSubspace_le (P : Submodule F F[X]) [FiniteDimensional F P] :
    Module.finrank F (squareSubspace P) ≤ (Module.finrank F P + 1).choose 2 := by
  refine (finrank_le_card_of_le_span_range (sq_le_span_sym2 P)).trans_eq ?_
  rw [Sym2.card, Fintype.card_fin]

/-- **Product of bounded-degree polynomial subspaces**: for positive degree bounds `1 ≤ k` and
`1 ≤ l`, `mulSubspace (Polynomial.degreeLT F k) (Polynomial.degreeLT F l)` equals
`Polynomial.degreeLT F (k + l - 1)`. -/
theorem mulSubspace_degreeLT {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    mulSubspace (Polynomial.degreeLT F k) (Polynomial.degreeLT F l) =
      Polynomial.degreeLT F (k + l - 1) := by
  refine le_antisymm ?_ ?_
  · rw [mulSubspace_def, Submodule.span_le]
    rintro _ ⟨f, hf, g, hg, rfl⟩
    by_cases hf0 : f = 0
    · simp [hf0]
    · by_cases hg0 : g = 0
      · simp [hg0]
      · have hdf : f.natDegree < k :=
          (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
        have hdg : g.natDegree < l :=
          (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
        refine Polynomial.mem_degreeLT.mpr ?_
        rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hf0 hg0),
          Polynomial.natDegree_mul hf0 hg0]
        omega
  · intro h hh
    by_cases hh0 : h = 0
    · rw [hh0]; exact Submodule.zero_mem _
    · have hdh : h.natDegree < k + l - 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hh0).mpr (Polynomial.mem_degreeLT.mp hh)
      rw [Polynomial.as_sum_range' h (k + l - 1) hdh]
      refine Submodule.sum_mem _ fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      let a : ℕ := min d (k - 1)
      let b : ℕ := d - a
      have ha : a < k := by omega
      have hb : b < l := by omega
      have hab : a + b = d := by omega
      have hXa : Polynomial.X ^ a ∈ Polynomial.degreeLT F k := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr ha
      have hXb : Polynomial.X ^ b ∈ Polynomial.degreeLT F l := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hb
      have hXd : Polynomial.X ^ d ∈
          mulSubspace (Polynomial.degreeLT F k) (Polynomial.degreeLT F l) := by
        rw [← hab, pow_add]; exact mul_mem_mulSubspace hXa hXb
      rw [← Polynomial.smul_X_eq_monomial]
      exact Submodule.smul_mem _ _ hXd

/-- **Square of a bounded-degree polynomial subspace**: for `1 ≤ k`,
`squareSubspace (Polynomial.degreeLT F k) = Polynomial.degreeLT F (2 * k - 1)`. -/
theorem squareSubspace_degreeLT {k : ℕ} (hk : 1 ≤ k) :
    squareSubspace (Polynomial.degreeLT F k) = Polynomial.degreeLT F (2 * k - 1) := by
  simpa [squareSubspace_def, two_mul] using mulSubspace_degreeLT (F := F) hk hk

end MulSubspaceField

end Polynomial

/-! ### Full polynomial evaluation and Schur-product bridge -/

namespace CodingTheory

open TauCeti

section FullEvalBridge

variable {F ι : Type*} [Field F]

/-- Unbounded weighted polynomial evaluation linear map `F[X] →ₗ[F] (ι → F)` sending `f` to
`fun i ↦ (v i : F) * f.eval (α i)`. -/
def grsFullEvalLinearMap (α : ι → F) (v : ι → Fˣ) : F[X] →ₗ[F] (ι → F) where
  toFun f i := (v i : F) * f.eval (α i)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

/-- Defining linear-map presentation of `grsFullEvalLinearMap`. -/
theorem grsFullEvalLinearMap_def (α : ι → F) (v : ι → Fˣ) :
    grsFullEvalLinearMap α v =
      { toFun := fun f i ↦ (v i : F) * f.eval (α i)
        map_add' := fun f g ↦ by ext i; simp [mul_add]
        map_smul' := fun c f ↦ by ext i; simp [mul_left_comm] } := (rfl)

/-- Pointwise evaluation formula for `grsFullEvalLinearMap`. -/
@[simp, grind =]
theorem grsFullEvalLinearMap_apply (α : ι → F) (v : ι → Fˣ) (f : F[X]) (i : ι) :
    grsFullEvalLinearMap α v f i = (v i : F) * f.eval (α i) := (rfl)

/-- Multiplicativity of `grsFullEvalLinearMap` under polynomial multiplication and componentwise
multiplier multiplication. -/
@[simp]
theorem grsFullEvalLinearMap_mul (α : ι → F) (v w : ι → Fˣ) (f g : F[X]) :
    grsFullEvalLinearMap α (v * w) (f * g) =
      grsFullEvalLinearMap α v f * grsFullEvalLinearMap α w g := by
  ext i
  simp only [grsFullEvalLinearMap_apply, Pi.mul_apply, Units.val_mul, Polynomial.eval_mul]
  ring

/-- `grsCode α v k` is the image of `Polynomial.degreeLT F k` under `grsFullEvalLinearMap α v`. -/
theorem grsCode_eq_map_degreeLT (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    grsCode α v k = (Polynomial.degreeLT F k).map (grsFullEvalLinearMap α v) := by
  ext x; rw [mem_grsCode, Submodule.mem_map]; simp only [grsFullEvalLinearMap_apply, funext_iff]

/-- `reedSolomonCode α k` is the image of `Polynomial.degreeLT F k` under
`grsFullEvalLinearMap α 1`. -/
theorem reedSolomonCode_eq_map_degreeLT (α : ι → F) (k : ℕ) :
    reedSolomonCode α k = (Polynomial.degreeLT F k).map (grsFullEvalLinearMap α 1) := by
  ext x; rw [mem_reedSolomonCode, Submodule.mem_map]
  simp only [grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul, funext_iff]

/-- When `ι` is finite and `α` is injective, `grsFullEvalLinearMap α v` is injective on
`Polynomial.degreeLT F (Fintype.card ι)`. -/
theorem injectiveOn_degreeLT_grsFullEvalLinearMap [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) :
    Set.InjOn (grsFullEvalLinearMap α v) (Polynomial.degreeLT F (Fintype.card ι)) := by
  intro f hf g hg hfg
  have hsub : f - g ∈ Polynomial.degreeLT F (Fintype.card ι) := sub_mem hf hg
  have h0 : grsEvalLinearMap α v (Fintype.card ι) ⟨f - g, hsub⟩ = 0 := by
    ext i
    have hi := congrFun hfg i
    simp only [grsEvalLinearMap_apply, grsFullEvalLinearMap_apply, Polynomial.eval_sub,
      Pi.zero_apply] at hi ⊢
    rw [mul_sub, hi, sub_self]
  have hd0 : (⟨f - g, hsub⟩ : Polynomial.degreeLT F (Fintype.card ι)) = 0 :=
    injective_grsEvalLinearMap hα v le_rfl (h0.trans (map_zero _).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val hd0)

/-- **Schur-product bridge for polynomial subspaces**: for any submodules `P, Q ≤ F[X]`,
`schurCode (P.map (grsFullEvalLinearMap α v)) (Q.map (grsFullEvalLinearMap α w))` equals
`(Polynomial.mulSubspace P Q).map (grsFullEvalLinearMap α (v * w))`. -/
theorem schurCode_map_grsFullEvalLinearMap (α : ι → F) (v w : ι → Fˣ)
    (P Q : Submodule F F[X]) :
    schurCode (P.map (grsFullEvalLinearMap α v)) (Q.map (grsFullEvalLinearMap α w)) =
      (Polynomial.mulSubspace P Q).map (grsFullEvalLinearMap α (v * w)) := by
  refine le_antisymm ?_ ?_
  · rw [schurCode_eq_mul, Submodule.mul_le]
    intro x hx y hy
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
    rw [← grsFullEvalLinearMap_mul]
    exact Submodule.mem_map_of_mem (Polynomial.mul_mem_mulSubspace hf hg)
  · rw [Submodule.map_le_iff_le_comap, Polynomial.mulSubspace_eq_mul, Submodule.mul_le]
    intro f hf g hg
    change grsFullEvalLinearMap α (v * w) (f * g) ∈
      schurCode (P.map (grsFullEvalLinearMap α v)) (Q.map (grsFullEvalLinearMap α w))
    rw [grsFullEvalLinearMap_mul]
    exact mul_mem_schurCode (Submodule.mem_map_of_mem hf) (Submodule.mem_map_of_mem hg)

/-- **Schur-square bridge for polynomial subspaces**: for any submodule `P ≤ F[X]`,
`schurSquare (P.map (grsFullEvalLinearMap α v))` equals
`(Polynomial.squareSubspace P).map (grsFullEvalLinearMap α (v * v))`. -/
theorem schurSquare_map_grsFullEvalLinearMap (α : ι → F) (v : ι → Fˣ)
    (P : Submodule F F[X]) :
    schurSquare (P.map (grsFullEvalLinearMap α v)) =
      (Polynomial.squareSubspace P).map (grsFullEvalLinearMap α (v * v)) := by
  rw [schurSquare_def, Polynomial.squareSubspace_def]
  exact schurCode_map_grsFullEvalLinearMap α v v P P

/-- Evaluation cannot increase the dimension of a finite-dimensional polynomial product subspace. -/
theorem finrank_schurCode_map_grsFullEvalLinearMap_le (α : ι → F) (v w : ι → Fˣ)
    (P Q : Submodule F F[X]) [FiniteDimensional F (Polynomial.mulSubspace P Q)] :
    Module.finrank F
      (schurCode (P.map (grsFullEvalLinearMap α v)) (Q.map (grsFullEvalLinearMap α w))) ≤
      Module.finrank F (Polynomial.mulSubspace P Q) := by
  rw [schurCode_map_grsFullEvalLinearMap]
  exact Submodule.finrank_map_le _ _

/-- When `α` is injective and `Polynomial.mulSubspace P Q ≤ Polynomial.degreeLT F (Fintype.card ι)`,
evaluation preserves the exact dimension of `Polynomial.mulSubspace P Q`. -/
theorem finrank_schurCode_map_grsFullEvalLinearMap_eq [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v w : ι → Fˣ) {P Q : Submodule F F[X]}
    (hsub : Polynomial.mulSubspace P Q ≤ Polynomial.degreeLT F (Fintype.card ι)) :
    Module.finrank F
      (schurCode (P.map (grsFullEvalLinearMap α v)) (Q.map (grsFullEvalLinearMap α w))) =
      Module.finrank F (Polynomial.mulSubspace P Q) := by
  rw [schurCode_map_grsFullEvalLinearMap, ← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro f g hfg
  have hinj := (injectiveOn_degreeLT_grsFullEvalLinearMap hα (v * w)).mono hsub
  exact Subtype.ext (hinj f.property g.property hfg)

/-- **Schur product of Generalized Reed–Solomon codes**: for `1 ≤ k` and `1 ≤ l`,
`schurCode (grsCode α v k) (grsCode α w l) = grsCode α (v * w) (k + l - 1)`. -/
theorem grsCode_schurCode_grsCode (α : ι → F) (v w : ι → Fˣ) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    schurCode (grsCode α v k) (grsCode α w l) = grsCode α (v * w) (k + l - 1) :=
  grsCode_mul α v w hk hl

/-- When `ι` is finite, `α` is injective, `1 ≤ k`, `1 ≤ l`, and `k + l - 1 ≤ Fintype.card ι`,
the Schur product `schurCode (grsCode α v k) (grsCode α w l)` has exact dimension `k + l - 1`. -/
theorem finrank_schurCode_grsCode [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (v w : ι → Fˣ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l - 1 ≤ Fintype.card ι) :
    Module.finrank F (schurCode (grsCode α v k) (grsCode α w l)) = k + l - 1 := by
  rw [grsCode_schurCode_grsCode α v w hk hl, finrank_grsCode hα _ hkl]

/-- **Schur square of a Generalized Reed–Solomon code**: for `1 ≤ k`,
`schurSquare (grsCode α v k) = grsCode α (v * v) (2 * k - 1)`. -/
theorem grsCode_schurSquare (α : ι → F) (v : ι → Fˣ) {k : ℕ} (hk : 1 ≤ k) :
    schurSquare (grsCode α v k) = grsCode α (v * v) (2 * k - 1) :=
  grsCode_sq α v hk

private theorem reedSolomonCode_eq_grsCode (α : ι → F) (k : ℕ) :
    reedSolomonCode α k = grsCode α 1 k := by
  ext x
  simp only [mem_reedSolomonCode, mem_grsCode, Pi.one_apply, Units.val_one, one_mul]

/-- **Schur product of Reed–Solomon codes**: for `1 ≤ k` and `1 ≤ l`,
`schurCode (reedSolomonCode α k) (reedSolomonCode α l) = reedSolomonCode α (k + l - 1)`. -/
theorem reedSolomonCode_schurCode_reedSolomonCode (α : ι → F) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    schurCode (reedSolomonCode α k) (reedSolomonCode α l) =
      reedSolomonCode α (k + l - 1) :=
  reedSolomonCode_mul α hk hl

/-- **Schur square of a Reed–Solomon code**: for `1 ≤ k`,
`schurSquare (reedSolomonCode α k) = reedSolomonCode α (2 * k - 1)`. -/
theorem reedSolomonCode_schurSquare (α : ι → F) {k : ℕ} (hk : 1 ≤ k) :
    schurSquare (reedSolomonCode α k) = reedSolomonCode α (2 * k - 1) :=
  reedSolomonCode_sq α hk

end FullEvalBridge

/-! ### Shortening of GRS codes and polynomial ideal correspondence -/

section ShortenGRS

variable {F ι : Type*} [Field F]

/-- The **vanishing polynomial** `Z_I(X) = ∏ i ∈ I, (X - C (α i))` attached to an evaluation map
`α : ι → F` and a finite subset `I : Finset ι` of deleted coordinates. -/
def vanishingPoly (α : ι → F) (I : Finset ι) : F[X] :=
  ∏ i ∈ I, (Polynomial.X - Polynomial.C (α i))

/-- Defining product formula for `vanishingPoly`. -/
theorem vanishingPoly_def (α : ι → F) (I : Finset ι) :
    vanishingPoly α I = ∏ i ∈ I, (Polynomial.X - Polynomial.C (α i)) := (rfl)

/-- `vanishingPoly α I` is monic. -/
@[simp]
theorem monic_vanishingPoly (α : ι → F) (I : Finset ι) : (vanishingPoly α I).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)

/-- `vanishingPoly α I` is nonzero. -/
@[simp]
theorem vanishingPoly_ne_zero (α : ι → F) (I : Finset ι) : vanishingPoly α I ≠ 0 :=
  (monic_vanishingPoly α I).ne_zero

/-- The natural degree of `vanishingPoly α I` equals `I.card`. -/
@[simp]
theorem natDegree_vanishingPoly (α : ι → F) (I : Finset ι) :
    (vanishingPoly α I).natDegree = I.card := by
  rw [vanishingPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)]
  simp

/-- Pointwise evaluation formula for `vanishingPoly α I`. -/
@[simp]
theorem eval_vanishingPoly (α : ι → F) (I : Finset ι) (x : F) :
    (vanishingPoly α I).eval x = ∏ i ∈ I, (x - α i) := by
  rw [vanishingPoly_def, Polynomial.eval_prod]; simp

/-- When `α` is injective, `(vanishingPoly α I).eval (α j) = 0` if and only if `j ∈ I`. -/
theorem eval_vanishingPoly_eq_zero_iff {α : ι → F} (hα : Function.Injective α)
    (I : Finset ι) (j : ι) : (vanishingPoly α I).eval (α j) = 0 ↔ j ∈ I := by
  rw [eval_vanishingPoly, Finset.prod_eq_zero_iff]; simp [sub_eq_zero, hα.eq_iff]

/-- **Ideal membership characterization of vanishing**: when `α` is injective, a polynomial `f`
vanishes at `α i` for all `i ∈ I` if and only if `vanishingPoly α I ∣ f`. -/
theorem vanishingPoly_dvd_iff_forall_eval_eq_zero {α : ι → F} (hα : Function.Injective α)
    (I : Finset ι) (f : F[X]) :
    vanishingPoly α I ∣ f ↔ ∀ i ∈ I, f.eval (α i) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ i hi
    rw [Polynomial.eval_mul, (eval_vanishingPoly_eq_zero_iff hα I i).mpr hi, zero_mul]
  · classical
    induction I using Finset.induction_on generalizing f with
    | empty =>
      intro _
      simp [vanishingPoly_def]
    | insert a s ha ih =>
      intro hf
      have hfa : (Polynomial.X - Polynomial.C (α a)) ∣ f :=
        Polynomial.dvd_iff_isRoot.mpr (hf a (Finset.mem_insert_self a s))
      obtain ⟨g, rfl⟩ := hfa
      have hg : ∀ i ∈ s, g.eval (α i) = 0 := by
        intro i hi
        have h0 := hf i (Finset.mem_insert_of_mem hi)
        rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, mul_eq_zero] at h0
        refine h0.resolve_left ?_
        rw [sub_eq_zero]
        exact hα.ne (fun hia ↦ ha (hia ▸ hi))
      obtain ⟨q, rfl⟩ := ih g hg
      refine ⟨q, ?_⟩
      rw [vanishingPoly_def α (insert a s), Finset.prod_insert ha,
        ← vanishingPoly_def α s, mul_assoc]

/-- Multiplication by `vanishingPoly α I` shifts `Polynomial.degreeLT F k` to
`Polynomial.degreeLT F (k - I.card)` across all `k : ℕ`. -/
theorem vanishingPoly_mul_mem_degreeLT_iff (α : ι → F) (I : Finset ι) (k : ℕ) (g : F[X]) :
    vanishingPoly α I * g ∈ Polynomial.degreeLT F k ↔
      g ∈ Polynomial.degreeLT F (k - I.card) := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hv0 : vanishingPoly α I ≠ 0 := vanishingPoly_ne_zero α I
    rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT,
      ← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hv0 hg0),
      ← Polynomial.natDegree_lt_iff_degree_lt hg0,
      Polynomial.natDegree_mul hv0 hg0, natDegree_vanishingPoly]
    omega

/-- The **shortened GRS column multiplier** `v_j · ∏_{i ∈ I} (α_j - α_i) ∈ Fˣ` on retained
coordinates `j : ({x | x ∉ I} : Set ι)`. -/
def shortenGRSMultiplier {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (I : Finset ι) (j : ({x | x ∉ I} : Set ι)) : Fˣ :=
  v j.val * Units.mk0 ((vanishingPoly α I).eval (α j.val))
    ((eval_vanishingPoly_eq_zero_iff hα I j.val).not.mpr j.property)

/-- Defining unit-product formula for `shortenGRSMultiplier`. -/
theorem shortenGRSMultiplier_def {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (I : Finset ι) (j : ({x | x ∉ I} : Set ι)) :
    shortenGRSMultiplier hα v I j =
      v j.val * Units.mk0 ((vanishingPoly α I).eval (α j.val))
        ((eval_vanishingPoly_eq_zero_iff hα I j.val).not.mpr j.property) := (rfl)

/-- Underlying field value of `shortenGRSMultiplier hα v I j`. -/
@[simp, grind =]
theorem coe_shortenGRSMultiplier {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (I : Finset ι) (j : ({x | x ∉ I} : Set ι)) :
    (shortenGRSMultiplier hα v I j : F) =
      (v j.val : F) * (vanishingPoly α I).eval (α j.val) := (rfl)

/-- **Shortening of polynomial evaluation codes**: for any polynomial subspace `P ≤ F[X]` and
finite deleted coordinate set `I : Finset ι`, shortening `P.map (grsFullEvalLinearMap α v)` to
`{x | x ∉ I}` consists precisely of the `shortenGRSMultiplier hα v I`-weighted evaluations of
polynomials `g` with `vanishingPoly α I * g ∈ P`. -/
theorem mem_shorten_map_grsFullEvalLinearMap_iff {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (I : Finset ι) (P : Submodule F F[X])
    (y : ({x | x ∉ I} : Set ι) → F) :
    y ∈ shorten (P.map (grsFullEvalLinearMap α v)) {x | x ∉ I} ↔
      ∃ g : F[X], vanishingPoly α I * g ∈ P ∧
        grsFullEvalLinearMap (fun j ↦ α j.val) (shortenGRSMultiplier hα v I) g = y := by
  rw [mem_shorten]
  constructor
  · rintro ⟨x, hxP, hx0, hxy⟩
    obtain ⟨f, hfP, rfl⟩ := Submodule.mem_map.mp hxP
    have hvan : ∀ i ∈ I, f.eval (α i) = 0 := by
      intro i hi
      have hxi := hx0 i (by simp [hi])
      rw [grsFullEvalLinearMap_apply, Units.mul_right_eq_zero] at hxi
      exact hxi
    obtain ⟨g, rfl⟩ := (vanishingPoly_dvd_iff_forall_eval_eq_zero hα I f).mpr hvan
    refine ⟨g, hfP, funext fun j ↦ ?_⟩
    rw [← hxy j]
    simp only [grsFullEvalLinearMap_apply, coe_shortenGRSMultiplier, Polynomial.eval_mul]
    ring
  · rintro ⟨g, hgP, rfl⟩
    refine ⟨grsFullEvalLinearMap α v (vanishingPoly α I * g),
      Submodule.mem_map_of_mem hgP, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · have hiI : i ∈ I := by simpa using hi
      simp [grsFullEvalLinearMap_apply, (eval_vanishingPoly_eq_zero_iff hα I i).mpr hiI]
    · simp only [grsFullEvalLinearMap_apply, coe_shortenGRSMultiplier, Polynomial.eval_mul]
      ring

/-- **Shortening of a Generalized Reed–Solomon code**: shortening `grsCode α v k` to the
retained coordinates `{x | x ∉ I}` yields the Generalized Reed–Solomon code
`grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα v I) (k - I.card)` across all `k : ℕ`. -/
theorem shorten_grsCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (I : Finset ι) (k : ℕ) :
    shorten (grsCode α v k) {x | x ∉ I} =
      grsCode (fun j ↦ α j.val) (shortenGRSMultiplier hα v I) (k - I.card) := by
  ext y
  rw [grsCode_eq_map_degreeLT, mem_shorten_map_grsFullEvalLinearMap_iff hα,
    grsCode_eq_map_degreeLT, Submodule.mem_map]
  simp only [vanishingPoly_mul_mem_degreeLT_iff]

/-- **Shortening of a Reed–Solomon code**: shortening `reedSolomonCode α k` to `{x | x ∉ I}`
yields the Generalized Reed–Solomon code
`grsCode (fun j ↦ α j.1) (shortenGRSMultiplier hα 1 I) (k - I.card)`. -/
theorem shorten_reedSolomonCode {α : ι → F} (hα : Function.Injective α)
    (I : Finset ι) (k : ℕ) :
    shorten (reedSolomonCode α k) {x | x ∉ I} =
      grsCode (fun j ↦ α j.val) (shortenGRSMultiplier hα 1 I) (k - I.card) := by
  rw [reedSolomonCode_eq_grsCode, shorten_grsCode]

/-- When `ι` is finite, `α` is injective, and `k ≤ Fintype.card ι`, shortening `grsCode α v k`
to `{x | x ∉ I}` yields a GRS code of exact dimension `k - I.card`. -/
theorem finrank_shorten_grsCode [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (I : Finset ι) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank F (shorten (grsCode α v k) {x | x ∉ I}) = k - I.card := by
  classical
  rw [shorten_grsCode hα v I k]
  refine finrank_grsCode (fun j₁ j₂ h ↦ Subtype.ext (hα h)) _ ?_
  convert Nat.sub_le_sub_right hk I.card
  convert Fintype.card_compl_set (I : Set ι)
  exact (Fintype.card_coe I).symm

end ShortenGRS

/-! ### Concrete non-vacuity and sharpness witnesses over `ZMod 5` -/

section ConcreteWitnesses

/-- Local primality fact for `5` used in the `ZMod 5` witnesses below. -/
local instance instFactPrimeFive' : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness: the Schur square of the `[5, 2, 4]_5` Reed–Solomon code over `ZMod 5`
is the `[5, 3, 3]_5` Reed–Solomon code. -/
theorem schurSquare_reedSolomonCode_zmod_five :
    schurSquare (reedSolomonCode (id : ZMod 5 → ZMod 5) 2) =
      reedSolomonCode (id : ZMod 5 → ZMod 5) 3 := by
  simpa using reedSolomonCode_schurSquare (id : ZMod 5 → ZMod 5) (k := 2) (by omega)

/-- The Schur square of `reedSolomonCode (id : ZMod 5 → ZMod 5) 2` has dimension `3`, attaining
equality `(2 + 1).choose 2 = 3` in `finrank_schurSquare_le`. -/
theorem finrank_schurSquare_reedSolomonCode_zmod_five :
    Module.finrank (ZMod 5) (schurSquare (reedSolomonCode (id : ZMod 5 → ZMod 5) 2)) = 3 := by
  rw [schurSquare_reedSolomonCode_zmod_five, finrank_reedSolomonCode_zmod_five]

/-- Non-vacuity witness: the Schur product of `reedSolomonCode (id : ZMod 5 → ZMod 5) 2` and
`reedSolomonCode (id : ZMod 5 → ZMod 5) 3` equals `reedSolomonCode (id : ZMod 5 → ZMod 5) 4`. -/
theorem schurCode_reedSolomonCode_zmod_five :
    schurCode (reedSolomonCode (id : ZMod 5 → ZMod 5) 2)
        (reedSolomonCode (id : ZMod 5 → ZMod 5) 3) =
      reedSolomonCode (id : ZMod 5 → ZMod 5) 4 := by
  simpa using reedSolomonCode_schurCode_reedSolomonCode (id : ZMod 5 → ZMod 5)
    (k := 2) (l := 3) (by omega) (by omega)

/-- The Schur product of `reedSolomonCode id 2` and `reedSolomonCode id 3` over `ZMod 5` has
dimension `4` (`< 2 * 3 = 6`). -/
theorem finrank_schurCode_reedSolomonCode_zmod_five :
    Module.finrank (ZMod 5)
      (schurCode (reedSolomonCode (id : ZMod 5 → ZMod 5) 2)
        (reedSolomonCode (id : ZMod 5 → ZMod 5) 3)) = 4 := by
  rw [schurCode_reedSolomonCode_zmod_five]
  exact finrank_reedSolomonCode Function.injective_id (by simp)

/-- Non-vacuity witness: shortening `reedSolomonCode (id : ZMod 5 → ZMod 5) 2` at `{0}` yields
the `[4, 1, 4]_5` GRS code `grsCode (fun j ↦ j.1) (shortenGRSMultiplier injective_id 1 {0}) 1`. -/
theorem shorten_reedSolomonCode_zmod_five :
    shorten (reedSolomonCode (id : ZMod 5 → ZMod 5) 2)
        {x | x ∉ ({0} : Finset (ZMod 5))} =
      grsCode (fun j : ({x | x ∉ ({0} : Finset (ZMod 5))} : Set (ZMod 5)) ↦ j.val)
        (shortenGRSMultiplier Function.injective_id 1 ({0} : Finset (ZMod 5))) 1 := by
  simpa using shorten_reedSolomonCode (α := (id : ZMod 5 → ZMod 5))
    Function.injective_id ({0} : Finset (ZMod 5)) 2

/-- The shortened code `shorten (reedSolomonCode (id : ZMod 5 → ZMod 5) 2) _ ` has dimension `1`
over `ZMod 5`. -/
theorem finrank_shorten_reedSolomonCode_zmod_five :
    Module.finrank (ZMod 5)
      (shorten (reedSolomonCode (id : ZMod 5 → ZMod 5) 2)
        {x | x ∉ ({0} : Finset (ZMod 5))}) = 1 := by
  rw [reedSolomonCode_eq_grsCode]
  exact finrank_shorten_grsCode Function.injective_id 1 ({0} : Finset (ZMod 5)) (by decide)

/-- Sharpness witness for `schurCode_shorten_le`: the reverse inclusion
`shorten (schurCode A B) s ≤ schurCode (shorten A s) (shorten B s)` fails in general. -/
theorem not_shorten_schurCode_le :
    ∃ (A B : LinearCode (ZMod 5) (Fin 2)) (s : Set (Fin 2)),
      ¬ (shorten (schurCode A B) s ≤ schurCode (shorten A s) (shorten B s)) := by
  let a : Fin 2 → ZMod 5 := ![1, 1]
  let b : Fin 2 → ZMod 5 := ![0, 1]
  let A : LinearCode (ZMod 5) (Fin 2) := Submodule.span (ZMod 5) {a}
  let B : LinearCode (ZMod 5) (Fin 2) := Submodule.span (ZMod 5) {b}
  let s : Set (Fin 2) := {1}
  refine ⟨A, B, s, fun hle ↦ ?_⟩
  have hA0 : shorten A s = ⊥ := by
    rw [eq_bot_iff]
    rintro y hy
    obtain ⟨x, hxA, hx0, hxy⟩ := mem_shorten.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxA
    have hc : c = 0 := by simpa [a] using hx0 0 (by simp [s])
    ext j; simp [← hxy j, hc]
  let y : s → ZMod 5 := fun _ ↦ 1
  have hy_mem : y ∈ shorten (schurCode A B) s := by
    refine mem_shorten.mpr ⟨a * b,
      mul_mem_schurCode (Submodule.subset_span (Set.mem_singleton a))
        (Submodule.subset_span (Set.mem_singleton b)),
      fun i hi ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · simp [a, b]
      · exact False.elim (hi (by simp [s]))
    · obtain ⟨j, hj⟩ := j
      obtain rfl : j = 1 := by simpa [s] using hj
      simp [a, b, y]
  have hy_bot : y ∈ (⊥ : LinearCode (ZMod 5) s) := by
    have hprod : schurCode (shorten A s) (shorten B s) = ⊥ := by rw [hA0, schurCode_bot_left]
    exact hprod ▸ hle hy_mem
  rw [Submodule.mem_bot] at hy_bot
  exact one_ne_zero (congrFun hy_bot ⟨1, by simp [s]⟩)

/-- Explicit nonzero codeword witness in the shortened `[4, 1, 4]_5` Reed–Solomon code over
`ZMod 5`: the coordinate inclusion `j ↦ j.1` arises from `X = vanishingPoly id {0} * 1`. -/
theorem coe_mem_shorten_reedSolomonCode_zmod_five :
    (fun j : ({x | x ∉ ({0} : Finset (ZMod 5))} : Set (ZMod 5)) ↦ j.val) ∈
      shorten (reedSolomonCode (id : ZMod 5 → ZMod 5) 2)
        {x | x ∉ ({0} : Finset (ZMod 5))} := by
  refine mem_shorten.mpr ⟨id, mem_reedSolomonCode.mpr ⟨Polynomial.X, ?_, fun _ ↦ by simp⟩,
    fun i hi ↦ by simpa using hi, fun _ ↦ rfl⟩
  rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; decide

/-- Sharpness witness for `Polynomial.mulSubspace_degreeLT`: when `k = 0`,
`mulSubspace (Polynomial.degreeLT F 0) (Polynomial.degreeLT F 2)` is `⊥`, whereas
`Polynomial.degreeLT F (0 + 2 - 1)` contains `1`. -/
theorem mulSubspace_degreeLT_zero_ne (F : Type*) [Field F] :
    Polynomial.mulSubspace (Polynomial.degreeLT F 0) (Polynomial.degreeLT F 2) ≠
      Polynomial.degreeLT F (0 + 2 - 1) := by
  intro h
  have hbot : Polynomial.degreeLT F 0 = ⊥ :=
    Submodule.finrank_eq_zero.mp (Polynomial.finrank_degreeLT 0)
  rw [hbot, Polynomial.mulSubspace_bot_left] at h
  have h1 : (1 : F[X]) ∈ Polynomial.degreeLT F (0 + 2 - 1) := by
    rw [Polynomial.mem_degreeLT]; simp
  rw [← h, Submodule.mem_bot] at h1
  exact one_ne_zero h1

end ConcreteWitnesses

end CodingTheory
