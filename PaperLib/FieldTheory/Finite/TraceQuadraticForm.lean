/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Trace Quadratic Bilinear Forms over Finite Fields and Matrix Rank Bounds

Given a prime $p$, a field extension $F / \mathbb{F}_p$ (`[Fact p.Prime]`, `[Algebra (ZMod p) F]`),
and a coefficient tuple $c : \mathrm{Fin}\,(d + 1) \to F$, this module constructs the
$\mathbb{F}_p$-bilinear trace quadratic form
\[
  B_c(x, y) := 2^{-1}\,\mathrm{Tr}_{F/\mathbb{F}_p}\!\left(
    \sum_{i=0}^{d} c_i \left(x^{p^i} y + x y^{p^i}\right)
  \right)
\]
and its symmetric Gram matrix $M_c \in M_\iota(\mathbb{F}_p)$ with respect to an
$\mathbb{F}_p$-basis of $F$, and establishes the Delsarte--McEliece / trace-quadratic rank lower
bound when $p \ne 2$ and $F$ is finite. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Trace quadratic bilinear form (`FiniteField.traceQuadBilin`)**: symmetry for every prime $p$,
   collapse to the zero form when $p = 2$, diagonal identity
   $B_c(x, x) = \mathrm{Tr}_{F/\mathbb{F}_p}(\sum_i c_i x^{p^i + 1})$ when $p \ne 2$, and
   $\mathbb{F}_p$-linearity in $c$ (`FiniteField.traceQuadBilinLinearMap`).
2. **Gram matrix representation (`FiniteField.traceQuadMatrix`) and kernel-rank identity**:
   `LinearMap.BilinForm.rank_toMatrix_eq_card_sub_finrank_ker` relates the matrix rank of any
   bilinear form over a field in a finite basis to the left-kernel dimension, yielding
   $\mathrm{rank}(M_c) = [F : \mathbb{F}_p] - \dim_{\mathbb{F}_p} \ker(B_c)$.
3. **Frobenius invariance and kernel/rank bounds**: over finite $F$, Frobenius invariance
   $\mathrm{Tr}_{F/\mathbb{F}_p}(z^{p^k}) = \mathrm{Tr}_{F/\mathbb{F}_p}(z)$ reduces
   $x \in \ker(B_c)$ to vanishing of a nonzero $p$-linearized polynomial of degree at most $p^{2d}$
   whenever $c \ne 0$ and $p \ne 2$, forcing $\dim_{\mathbb{F}_p} \ker(B_c) \le 2 d$ and
   $[F : \mathbb{F}_p] - 2 d \le \mathrm{rank}(M_c)$ (in particular $[F : \mathbb{F}_p] - 4 \le
   \mathrm{rank}(M_c)$ for $d = 2$).
4. **Injectivity and exact image cardinality**: when $p \ne 2$ and $2 d < [F : \mathbb{F}_p]$, the
   $\mathbb{F}_p$-linear map $c \mapsto M_c$ is injective (`FiniteField.traceQuadMatrix_injective`)
   and its image has cardinality $|F|^{d + 1}$ (`FiniteField.natCard_range_traceQuadMatrix`).

## Main definitions

* `FiniteField.traceQuadBilin`, `FiniteField.traceQuadBilinLinearMap`: symmetric
  $\mathbb{F}_p$-bilinear trace quadratic form and its $\mathbb{F}_p$-linear dependence on $c$.
* `FiniteField.traceQuadMatrix`, `FiniteField.traceQuadMatrixLinearMap`: basis Gram matrix and its
  $\mathbb{F}_p$-linear dependence on $c$.

## Main results

* `LinearMap.BilinForm.rank_toMatrix_eq_card_sub_finrank_ker`,
  `FiniteField.rank_traceQuadMatrix`, `FiniteField.rank_traceQuadMatrix_eq_finrank_sub`,
  `FiniteField.rank_traceQuadMatrix_le_finrank`: bilinear-form matrix rank / kernel dimension
  identity and upper bound.
* `FiniteField.traceQuadBilin_isSymm`, `FiniteField.traceQuadBilin_of_two_eq`,
  `FiniteField.traceQuadBilin_self`, `FiniteField.traceQuadMatrix_isSymm`,
  `FiniteField.dotProduct_traceQuadMatrix_mulVec_left_right`,
  `FiniteField.dotProduct_traceQuadMatrix_mulVec`: symmetry, characteristic-$2$ collapse, and
  evaluation identities.
* `FiniteField.trace_pow_prime_eq`, `FiniteField.trace_pow_prime_pow_eq`,
  `FiniteField.finrank_ker_traceQuadBilin_le`, `FiniteField.sub_le_rank_traceQuadMatrix`,
  `FiniteField.sub_four_le_rank_traceQuadMatrix`: Frobenius invariance of trace, kernel dimension
  upper bound $\le 2d$, and rank lower bound $[F : \mathbb{F}_p] - 2d$.
* `FiniteField.traceQuadMatrix_ne_zero_of_ne_zero`, `FiniteField.traceQuadBilin_ne_zero_of_ne_zero`,
  `FiniteField.traceQuadMatrix_eq_zero_iff`, `FiniteField.traceQuadMatrix_injective`,
  `FiniteField.traceQuadBilin_injective`, `FiniteField.natCard_range_traceQuadMatrix`:
  injectivity and exact image cardinality when $2 d < [F : \mathbb{F}_p]$.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Springer, 2002, Ch. V–VI and
  Ch. XV, §§1–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and Its
  Applications 20, Cambridge University Press, 1997, Ch. 2 and Ch. 6.
* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).

## Tags

finite field, trace, quadratic form, bilinear form, matrix rank
-/

public section

open Matrix

namespace LinearMap.BilinForm

/-- Over a field $K$, the matrix rank of a bilinear form $B$ in a finite basis $b : \iota \to V$
equals $|\iota| - \dim_K \ker(B)$. -/
theorem rank_toMatrix_eq_card_sub_finrank_ker {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm K V)
    (b : Module.Basis ι K V) :
    (B.toMatrix b).rank = Fintype.card ι - Module.finrank K (LinearMap.ker B) := by
  have hT : (B.toMatrix b)ᵀ = LinearMap.toMatrix b b.dualBasis B := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]
  have hr : (B.toMatrix b).rank = Module.finrank K (LinearMap.range B) := by
    rw [← Matrix.rank_transpose, hT]
    exact LinearMap.rank_toMatrix B b b.dualBasis
  have : Module.Finite K V := Module.Finite.of_basis b
  have hnull := LinearMap.finrank_range_add_finrank_ker B
  rw [Module.finrank_eq_card_basis b, ← hr] at hnull
  omega

end LinearMap.BilinForm

namespace FiniteField

private lemma charP_of_algebra_zmod (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] : CharP F p :=
  (Algebra.charP_iff (ZMod p) F p).mp inferInstance

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)

section BilinearForm

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- The symmetric $\mathbb{F}_p$-bilinear trace quadratic form attached to coefficients
$c : \mathrm{Fin}\,(d + 1) \to F$:
\[
  B_c(x, y) = 2^{-1}\,\mathrm{Tr}_{F/\mathbb{F}_p}\!\left(
    \sum_{i=0}^{d} c_i \left(x^{p^i} y + x y^{p^i}\right)
  \right).
\]
When $p = 2$, $(2 : \mathbb{Z}/2\mathbb{Z})^{-1} = 0$, so $B_c$ is the zero form. -/
@[expose] noncomputable def traceQuadBilin (d : ℕ) (c : Fin (d + 1) → F) :
    LinearMap.BilinForm (ZMod p) F :=
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp inferInstance
  have hcomm (x y : F) :
      (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) =
        ∑ i : Fin (d + 1), c i * (y ^ (p ^ i.val) * x + y * x ^ (p ^ i.val)) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hadd (x₁ x₂ y : F) :
      (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
          (∑ i : Fin (d + 1), c i * ((x₁ + x₂) ^ (p ^ i.val) * y + (x₁ + x₂) * y ^ (p ^ i.val))) =
        (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
            (∑ i : Fin (d + 1), c i * (x₁ ^ (p ^ i.val) * y + x₁ * y ^ (p ^ i.val))) +
          (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
            (∑ i : Fin (d + 1), c i * (x₂ ^ (p ^ i.val) * y + x₂ * y ^ (p ^ i.val))) := by
    have hsum :
        (∑ i : Fin (d + 1), c i * ((x₁ + x₂) ^ (p ^ i.val) * y + (x₁ + x₂) * y ^ (p ^ i.val))) =
          (∑ i : Fin (d + 1), c i * (x₁ ^ (p ^ i.val) * y + x₁ * y ^ (p ^ i.val))) +
            ∑ i : Fin (d + 1), c i * (x₂ ^ (p ^ i.val) * y + x₂ * y ^ (p ^ i.val)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_pow_char_pow]
      ring
    rw [hsum, map_add, mul_add]
  have hsmul (a : ZMod p) (x y : F) :
      (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
          (∑ i : Fin (d + 1), c i * ((a • x) ^ (p ^ i.val) * y + (a • x) * y ^ (p ^ i.val))) =
        a * ((2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
          (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val)))) := by
    have hsum :
        (∑ i : Fin (d + 1), c i * ((a • x) ^ (p ^ i.val) * y + (a • x) * y ^ (p ^ i.val))) =
          a • ∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm : (a • x) ^ (p ^ i.val) = a • x ^ (p ^ i.val) := by
        rw [Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card_pow, ← Algebra.smul_def]
      rw [hsm, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hsum, map_smul, smul_eq_mul, mul_left_comm]
  LinearMap.mk₂' (ZMod p) (ZMod p)
    (fun x y ↦ (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
      (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))))
    hadd
    hsmul
    (fun x y₁ y₂ ↦ by simp only [hcomm x]; exact hadd y₁ y₂ x)
    (fun a x y ↦ by simp only [hcomm x]; exact hsmul a y x)

/-- Definitional unfolding of `FiniteField.traceQuadBilin`. -/
theorem traceQuadBilin_def (d : ℕ) (c : Fin (d + 1) → F) (x y : F) :
    traceQuadBilin p d c x y =
      (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
        (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) :=
  rfl

/-- Evaluation formula for `FiniteField.traceQuadBilin`. -/
@[simp, grind =]
theorem traceQuadBilin_apply (d : ℕ) (c : Fin (d + 1) → F) (x y : F) :
    traceQuadBilin p d c x y =
      (2 : ZMod p)⁻¹ * Algebra.trace (ZMod p) F
        (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) :=
  rfl

/-- For every prime $p$ and coefficient vector $c$, `FiniteField.traceQuadBilin p d c` is
symmetric. -/
theorem traceQuadBilin_isSymm (d : ℕ) (c : Fin (d + 1) → F) :
    (traceQuadBilin p d c).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [traceQuadBilin_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- At $c = 0$, `FiniteField.traceQuadBilin p d 0 = 0`. -/
@[simp, grind =]
theorem traceQuadBilin_zero (d : ℕ) :
    traceQuadBilin p d (0 : Fin (d + 1) → F) = 0 := by
  ext x y
  simp [traceQuadBilin_apply]

/-- Additivity of `FiniteField.traceQuadBilin` in the coefficient vector $c$. -/
theorem traceQuadBilin_add (d : ℕ) (c₁ c₂ : Fin (d + 1) → F) :
    traceQuadBilin p d (c₁ + c₂) = traceQuadBilin p d c₁ + traceQuadBilin p d c₂ := by
  ext x y
  simp only [traceQuadBilin_apply, LinearMap.BilinForm.add_apply, Pi.add_apply]
  have hsum :
      (∑ i : Fin (d + 1), (c₁ i + c₂ i) * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) =
        (∑ i : Fin (d + 1), c₁ i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) +
          ∑ i : Fin (d + 1), c₂ i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _
  rw [hsum, map_add, mul_add]

/-- $\mathbb{F}_p$-scalar homogeneity of `FiniteField.traceQuadBilin` in $c$. -/
theorem traceQuadBilin_smul (d : ℕ) (a : ZMod p) (c : Fin (d + 1) → F) :
    traceQuadBilin p d (a • c) = a • traceQuadBilin p d c := by
  ext x y
  simp only [traceQuadBilin_apply, LinearMap.smul_apply, smul_eq_mul, Pi.smul_apply]
  have hsum :
      (∑ i : Fin (d + 1), (a • c i) * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) =
        a • ∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc]
  rw [hsum, map_smul, smul_eq_mul, mul_left_comm]

end BilinearForm

/-- When $p = 2$, `FiniteField.traceQuadBilin 2 d c` is identically zero. -/
theorem traceQuadBilin_of_two_eq {F : Type*} [Field F] [Algebra (ZMod 2) F] (d : ℕ)
    (c : Fin (d + 1) → F) :
    traceQuadBilin 2 d c = 0 := by
  ext x y
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [traceQuadBilin_apply, h2]

/-- Diagonal evaluation identity for $p \ne 2$:
$B_c(x, x) = \mathrm{Tr}_{F/\mathbb{F}_p}(\sum_{i=0}^d c_i x^{p^i + 1})$. -/
theorem traceQuadBilin_self {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) (x : F) :
    traceQuadBilin p d c x x =
      Algebra.trace (ZMod p) F (∑ i : Fin (d + 1), c i * x ^ (p ^ i.val + 1)) := by
  rw [traceQuadBilin_apply]
  have hsum :
      (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * x + x * x ^ (p ^ i.val))) =
        (2 : ZMod p) • ∑ i : Fin (d + 1), c i * x ^ (p ^ i.val + 1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_ofNat, pow_succ]
    ring
  rw [hsum, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (two_ne_zero_zmod hp)]

/-- Bundled $\mathbb{F}_p$-linear map $c \mapsto B_c$ from `Fin (d + 1) → F` to
`LinearMap.BilinForm (ZMod p) F`. -/
@[expose] noncomputable def traceQuadBilinLinearMap (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (d : ℕ) :
    (Fin (d + 1) → F) →ₗ[ZMod p] LinearMap.BilinForm (ZMod p) F where
  toFun := traceQuadBilin p d
  map_add' := traceQuadBilin_add p d
  map_smul' := traceQuadBilin_smul p d

/-- Definitional unfolding of `FiniteField.traceQuadBilinLinearMap`. -/
theorem traceQuadBilinLinearMap_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) :
    traceQuadBilinLinearMap p F d c = traceQuadBilin p d c :=
  rfl

/-- Application formula for `FiniteField.traceQuadBilinLinearMap`. -/
@[simp, grind =]
theorem traceQuadBilinLinearMap_apply (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (d : ℕ) (c : Fin (d + 1) → F) :
    traceQuadBilinLinearMap p F d c = traceQuadBilin p d c :=
  rfl

section MatrixRepresentation

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric Gram matrix of `FiniteField.traceQuadBilin p d c` with respect to an
$\mathbb{F}_p$-basis $b : \iota \to F$. -/
@[expose] noncomputable def traceQuadMatrix (d : ℕ) (c : Fin (d + 1) → F)
    (b : Module.Basis ι (ZMod p) F) :
    Matrix ι ι (ZMod p) :=
  (traceQuadBilin p d c).toMatrix b

/-- Definitional unfolding of `FiniteField.traceQuadMatrix`. -/
theorem traceQuadMatrix_def (d : ℕ) (c : Fin (d + 1) → F) (b : Module.Basis ι (ZMod p) F) :
    traceQuadMatrix p d c b = (traceQuadBilin p d c).toMatrix b :=
  rfl

/-- Entry formula for `FiniteField.traceQuadMatrix`. -/
@[simp, grind =]
theorem traceQuadMatrix_apply (d : ℕ) (c : Fin (d + 1) → F) (b : Module.Basis ι (ZMod p) F)
    (i j : ι) :
    traceQuadMatrix p d c b i j = traceQuadBilin p d c (b i) (b j) :=
  LinearMap.BilinForm.toMatrix_apply b _ i j

/-- For every prime $p$, coefficient vector $c$, and basis $b$, `FiniteField.traceQuadMatrix` is
symmetric. -/
theorem traceQuadMatrix_isSymm (d : ℕ) (c : Fin (d + 1) → F) (b : Module.Basis ι (ZMod p) F) :
    (traceQuadMatrix p d c b).IsSymm :=
  (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr (traceQuadBilin_isSymm p d c)

/-- Bilinear evaluation via `FiniteField.traceQuadMatrix` in basis coordinates. -/
theorem dotProduct_traceQuadMatrix_mulVec_left_right (d : ℕ) (c : Fin (d + 1) → F)
    (b : Module.Basis ι (ZMod p) F) (x y : F) :
    b.repr x ⬝ᵥ traceQuadMatrix p d c b *ᵥ b.repr y = traceQuadBilin p d c x y :=
  ((traceQuadBilin p d c).apply_eq_dotProduct_toMatrix_mulVec b x y).symm

/-- At $c = 0$, `FiniteField.traceQuadMatrix p d 0 b = 0`. -/
@[simp, grind =]
theorem traceQuadMatrix_zero (d : ℕ) (b : Module.Basis ι (ZMod p) F) :
    traceQuadMatrix p d (0 : Fin (d + 1) → F) b = 0 := by
  simp [traceQuadMatrix_def]

/-- Additivity of `FiniteField.traceQuadMatrix` in $c$. -/
theorem traceQuadMatrix_add (d : ℕ) (c₁ c₂ : Fin (d + 1) → F) (b : Module.Basis ι (ZMod p) F) :
    traceQuadMatrix p d (c₁ + c₂) b = traceQuadMatrix p d c₁ b + traceQuadMatrix p d c₂ b := by
  simp [traceQuadMatrix_def, traceQuadBilin_add, map_add]

/-- $\mathbb{F}_p$-scalar homogeneity of `FiniteField.traceQuadMatrix` in $c$. -/
theorem traceQuadMatrix_smul (d : ℕ) (a : ZMod p) (c : Fin (d + 1) → F)
    (b : Module.Basis ι (ZMod p) F) :
    traceQuadMatrix p d (a • c) b = a • traceQuadMatrix p d c b := by
  simp [traceQuadMatrix_def, traceQuadBilin_smul, map_smul]

/-- Bundled $\mathbb{F}_p$-linear map $c \mapsto M_c$ from `Fin (d + 1) → F` to
`Matrix ι ι (ZMod p)`. -/
@[expose] noncomputable def traceQuadMatrixLinearMap (b : Module.Basis ι (ZMod p) F) (d : ℕ) :
    (Fin (d + 1) → F) →ₗ[ZMod p] Matrix ι ι (ZMod p) :=
  (LinearMap.BilinForm.toMatrix b).toLinearMap.comp (traceQuadBilinLinearMap p F d)

/-- Definitional unfolding of `FiniteField.traceQuadMatrixLinearMap`. -/
theorem traceQuadMatrixLinearMap_def (b : Module.Basis ι (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) :
    traceQuadMatrixLinearMap p b d c = traceQuadMatrix p d c b :=
  rfl

/-- Application formula for `FiniteField.traceQuadMatrixLinearMap`. -/
@[simp, grind =]
theorem traceQuadMatrixLinearMap_apply (b : Module.Basis ι (ZMod p) F) (d : ℕ)
    (c : Fin (d + 1) → F) :
    traceQuadMatrixLinearMap p b d c = traceQuadMatrix p d c b :=
  rfl

/-- Matrix rank of `FiniteField.traceQuadMatrix` equals $|\iota| - \dim_{\mathbb{F}_p} \ker(B_c)$.
-/
theorem rank_traceQuadMatrix (d : ℕ) (c : Fin (d + 1) → F) (b : Module.Basis ι (ZMod p) F) :
    (traceQuadMatrix p d c b).rank =
      Fintype.card ι - Module.finrank (ZMod p) (LinearMap.ker (traceQuadBilin p d c)) :=
  LinearMap.BilinForm.rank_toMatrix_eq_card_sub_finrank_ker (traceQuadBilin p d c) b

/-- Matrix rank of `FiniteField.traceQuadMatrix` equals
$[F : \mathbb{F}_p] - \dim_{\mathbb{F}_p} \ker(B_c)$. -/
theorem rank_traceQuadMatrix_eq_finrank_sub (d : ℕ) (c : Fin (d + 1) → F)
    (b : Module.Basis ι (ZMod p) F) :
    (traceQuadMatrix p d c b).rank =
      Module.finrank (ZMod p) F - Module.finrank (ZMod p) (LinearMap.ker (traceQuadBilin p d c)) :=
  by rw [rank_traceQuadMatrix, Module.finrank_eq_card_basis b]

/-- Upper bound $\mathrm{rank}(M_c) \le [F : \mathbb{F}_p]$. -/
theorem rank_traceQuadMatrix_le_finrank (d : ℕ) (c : Fin (d + 1) → F)
    (b : Module.Basis ι (ZMod p) F) :
    (traceQuadMatrix p d c b).rank ≤ Module.finrank (ZMod p) F := by
  rw [rank_traceQuadMatrix_eq_finrank_sub]
  exact Nat.sub_le _ _

end MatrixRepresentation

/-- Quadratic evaluation formula for `FiniteField.traceQuadMatrix` when $p \ne 2$:
$b.\mathrm{repr}(x)^T M_c b.\mathrm{repr}(x) =
\mathrm{Tr}_{F/\mathbb{F}_p}(\sum_{i=0}^d c_i x^{p^i + 1})$. -/
theorem dotProduct_traceQuadMatrix_mulVec {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (c : Fin (d + 1) → F)
    (b : Module.Basis ι (ZMod p) F) (x : F) :
    b.repr x ⬝ᵥ traceQuadMatrix p d c b *ᵥ b.repr x =
      Algebra.trace (ZMod p) F (∑ i : Fin (d + 1), c i * x ^ (p ^ i.val + 1)) := by
  rw [dotProduct_traceQuadMatrix_mulVec_left_right, traceQuadBilin_self hp]

section RankLowerBound

/-- Frobenius invariance of the absolute trace over $\mathbb{F}_p$: for any finite field $F$
over $\mathbb{Z}/p\mathbb{Z}$ and any $z \in F$, $\mathrm{Tr}_{F/\mathbb{F}_p}(z^p) =
\mathrm{Tr}_{F/\mathbb{F}_p}(z)$. -/
theorem trace_pow_prime_eq {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (z : F) :
    Algebra.trace (ZMod p) F (z ^ p) = Algebra.trace (ZMod p) F z := by
  have : Fintype F := Fintype.ofFinite F
  simpa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) z

/-- Iterated Frobenius invariance of the absolute trace: for any finite field $F$ over
$\mathbb{Z}/p\mathbb{Z}$, $z \in F$, and $k \in \mathbb{N}$,
$\mathrm{Tr}_{F/\mathbb{F}_p}(z^{p^k}) = \mathrm{Tr}_{F/\mathbb{F}_p}(z)$. -/
theorem trace_pow_prime_pow_eq {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (z : F) (k : ℕ) :
    Algebra.trace (ZMod p) F (z ^ (p ^ k)) = Algebra.trace (ZMod p) F z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, trace_pow_prime_eq, ih]

private noncomputable def traceQuadKernelPoly (p : ℕ) {F : Type*} [Field F] (d : ℕ)
    (c : Fin (d + 1) → F) : Polynomial F :=
  ∑ i : Fin (d + 1),
    (Polynomial.C (c i ^ (p ^ d)) * Polynomial.X ^ (p ^ (d + i.val)) +
      Polynomial.C (c i ^ (p ^ (d - i.val))) * Polynomial.X ^ (p ^ (d - i.val)))

private lemma coeff_traceQuadKernelPoly (p : ℕ) {F : Type*} [Field F] (d : ℕ)
    (c : Fin (d + 1) → F) (m : ℕ) :
    (traceQuadKernelPoly p d c).coeff m =
      ∑ i : Fin (d + 1),
        ((if m = p ^ (d + i.val) then c i ^ (p ^ d) else 0) +
          if m = p ^ (d - i.val) then c i ^ (p ^ (d - i.val)) else 0) := by
  rw [← Polynomial.lcoeff_apply]
  dsimp only [traceQuadKernelPoly]
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]

private lemma traceQuadKernelPoly_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*}
    [Field F] [Algebra (ZMod p) F] {d : ℕ} {c : Fin (d + 1) → F} (hc : c ≠ 0) :
    traceQuadKernelPoly p d c ≠ 0 := by
  have : CharP F p := charP_of_algebra_zmod p F
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ : ∃ k : Fin (d + 1), c k ≠ 0 := by
    by_contra! hall
    exact hc (funext hall)
  intro hzero
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
  · have hcoeff : (traceQuadKernelPoly p d c).coeff (p ^ d) = 0 := by
      rw [hzero, Polynomial.coeff_zero]
    rw [coeff_traceQuadKernelPoly, Finset.sum_eq_single k] at hcoeff
    · simp only [hk0, add_zero, tsub_zero, ↓reduceIte, ← two_mul] at hcoeff
      have h2F : (2 : F) ≠ 0 := by
        intro h2
        have h2z : algebraMap (ZMod p) F (2 : ZMod p) = 0 := by rw [map_ofNat]; exact h2
        exact two_ne_zero_zmod hp ((map_eq_zero_iff _ (algebraMap (ZMod p) F).injective).mp h2z)
      exact mul_ne_zero h2F (pow_ne_zero _ hk) hcoeff
    · intro i _ hik
      have hi0 : i.val ≠ 0 := fun h ↦ hik (Fin.ext (h.trans hk0.symm))
      have h1 : p ^ d ≠ p ^ (d + i.val) :=
        fun h ↦ hi0 (by have := Nat.pow_right_injective hp1 h; omega)
      have h2 : p ^ d ≠ p ^ (d - i.val) := fun h ↦ by
        have := Nat.pow_right_injective hp1 h
        have hi_le : i.val ≤ d := Nat.le_of_lt_succ i.isLt
        omega
      simp [h1, h2]
    · simp
  · have hcoeff : (traceQuadKernelPoly p d c).coeff (p ^ (d + k.val)) = 0 := by
      rw [hzero, Polynomial.coeff_zero]
    rw [coeff_traceQuadKernelPoly, Finset.sum_eq_single k] at hcoeff
    · have h2 : p ^ (d + k.val) ≠ p ^ (d - k.val) := fun h ↦ by
        have := Nat.pow_right_injective hp1 h
        omega
      simp only [↓reduceIte, h2, add_zero] at hcoeff
      exact pow_ne_zero _ hk hcoeff
    · intro i _ hik
      have h1 : p ^ (d + k.val) ≠ p ^ (d + i.val) := fun h ↦
        hik (Fin.ext (by have := Nat.pow_right_injective hp1 h; omega))
      have h2 : p ^ (d + k.val) ≠ p ^ (d - i.val) := fun h ↦ by
        have := Nat.pow_right_injective hp1 h
        omega
      simp [h1, h2]
    · simp

private lemma natDegree_traceQuadKernelPoly_le {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (d : ℕ) (c : Fin (d + 1) → F) :
    (traceQuadKernelPoly p d c).natDegree ≤ p ^ (2 * d) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.pow_le_pow_right hp1 (by have := i.isLt; omega))
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.pow_le_pow_right hp1 (by omega))

private lemma eval_traceQuadKernelPoly_eq_zero_of_mem_ker {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F] {d : ℕ} {c : Fin (d + 1) → F}
    {x : F} (hx : x ∈ LinearMap.ker (traceQuadBilin p d c)) :
    (traceQuadKernelPoly p d c).eval x = 0 := by
  have : CharP F p := charP_of_algebra_zmod p F
  have : ExpChar F p := .prime Fact.out
  -- Step 1: cancel `(2 : ZMod p)⁻¹ ≠ 0` from `B_c(x, y) = 0`.
  have hB : ∀ y : F,
      Algebra.trace (ZMod p) F
        (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) = 0 := by
    intro y
    have hy := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
    rw [LinearMap.zero_apply, traceQuadBilin_apply] at hy
    exact (mul_eq_zero.mp hy).resolve_left (inv_ne_zero (two_ne_zero_zmod hp))
  -- Step 2: rewrite `Tr(y ^ p ^ d * P(x))` via Frobenius invariance of `Tr`.
  have htrace_y : ∀ y : F,
      Algebra.trace (ZMod p) F (y ^ (p ^ d) * (traceQuadKernelPoly p d c).eval x) = 0 := by
    intro y
    have heval :
        (traceQuadKernelPoly p d c).eval x =
          ∑ i : Fin (d + 1),
            (c i ^ (p ^ d) * x ^ (p ^ (d + i.val)) +
              c i ^ (p ^ (d - i.val)) * x ^ (p ^ (d - i.val))) := by
      dsimp only [traceQuadKernelPoly]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have hid :
        Algebra.trace (ZMod p) F (y ^ (p ^ d) * (traceQuadKernelPoly p d c).eval x) =
          Algebra.trace (ZMod p) F
            (∑ i : Fin (d + 1), c i * (x ^ (p ^ i.val) * y + x * y ^ (p ^ i.val))) := by
      rw [heval, Finset.mul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_add, map_add]
      have hi_le : i.val ≤ d := Nat.le_of_lt_succ i.isLt
      have h1 :
          Algebra.trace (ZMod p) F (y ^ (p ^ d) * (c i ^ (p ^ d) * x ^ (p ^ (d + i.val)))) =
            Algebra.trace (ZMod p) F (c i * (x ^ (p ^ i.val) * y)) := by
        have hpow1 : y ^ (p ^ d) * (c i ^ (p ^ d) * x ^ (p ^ (d + i.val))) =
            (c i * (x ^ (p ^ i.val) * y)) ^ (p ^ d) := by
          rw [mul_pow, mul_pow, ← pow_mul, show p ^ i.val * p ^ d = p ^ (d + i.val) by
            rw [← pow_add, add_comm]]
          ring
        rw [hpow1, trace_pow_prime_pow_eq]
      have h2 :
          Algebra.trace (ZMod p) F
              (y ^ (p ^ d) * (c i ^ (p ^ (d - i.val)) * x ^ (p ^ (d - i.val)))) =
            Algebra.trace (ZMod p) F (c i * (x * y ^ (p ^ i.val))) := by
        have hpow2 :
            y ^ (p ^ d) * (c i ^ (p ^ (d - i.val)) * x ^ (p ^ (d - i.val))) =
              (c i * (x * y ^ (p ^ i.val))) ^ (p ^ (d - i.val)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hi_le]
          ring
        rw [hpow2, trace_pow_prime_pow_eq]
      rw [h1, h2, ← map_add, ← mul_add]
    rw [hid, hB y]
  -- Step 3: use surjectivity of iterated Frobenius and nondegeneracy of `traceForm`.
  have htrace_z :
      ∀ z : F, Algebra.trace (ZMod p) F ((traceQuadKernelPoly p d c).eval x * z) = 0 := by
    intro z
    obtain ⟨y, hy⟩ := (bijective_iterateFrobenius F p d).2 z
    rw [iterateFrobenius_def] at hy
    rw [mul_comm, ← hy]
    exact htrace_y y
  by_contra hne
  have hnondeg := (traceForm_nondegenerate (ZMod p) F).1
    ((traceQuadKernelPoly p d c).eval x)
  apply hne (hnondeg fun z ↦ ?_)
  simpa [Algebra.traceForm_apply] using htrace_z z

/-- **Kernel dimension bound**: when $p \ne 2$, $F$ is finite over $\mathbb{Z}/p\mathbb{Z}$, and
$c \ne 0$, the left kernel of `FiniteField.traceQuadBilin p d c` has $\mathbb{F}_p$-dimension at
most $2 d$. -/
theorem finrank_ker_traceQuadBilin_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] {d : ℕ} {c : Fin (d + 1) → F} (hc : c ≠ 0) :
    Module.finrank (ZMod p) (LinearMap.ker (traceQuadBilin p d c)) ≤ 2 * d := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let P := traceQuadKernelPoly p d c
  have hP0 : P ≠ 0 := traceQuadKernelPoly_ne_zero hp hc
  let s : Finset F := Finset.univ.filter (fun x ↦ x ∈ LinearMap.ker (traceQuadBilin p d c))
  have hs_roots : s ⊆ P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP0).mpr (eval_traceQuadKernelPoly_eq_zero_of_mem_ker hp hx.2))
  have hcard_le : s.card ≤ p ^ (2 * d) := by
    calc s.card ≤ P.roots.toFinset.card := Finset.card_le_card hs_roots
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p ^ (2 * d) := natDegree_traceQuadKernelPoly_le d c
  have hker_card : Nat.card (LinearMap.ker (traceQuadBilin p d c)) = s.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe s]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [s])
  have hpow : p ^ Module.finrank (ZMod p) (LinearMap.ker (traceQuadBilin p d c)) ≤ p ^ (2 * d) := by
    rw [pow_finrank_eq_natCard p (LinearMap.ker (traceQuadBilin p d c)), hker_card]
    exact hcard_le
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hpow

/-- **Trace-quadratic rank lower bound**: when $p \ne 2$, $F$ is finite over
$\mathbb{Z}/p\mathbb{Z}$, and $c \ne 0$, the symmetric Gram matrix `FiniteField.traceQuadMatrix`
has rank at least $[F : \mathbb{F}_p] - 2 d$. -/
theorem sub_le_rank_traceQuadMatrix {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {c : Fin (d + 1) → F} (hc : c ≠ 0) (b : Module.Basis ι (ZMod p) F) :
    Module.finrank (ZMod p) F - 2 * d ≤ (traceQuadMatrix p d c b).rank := by
  rw [rank_traceQuadMatrix_eq_finrank_sub]
  exact Nat.sub_le_sub_left (finrank_ker_traceQuadBilin_le hp hc) _

/-- Specialization of `FiniteField.sub_le_rank_traceQuadMatrix` at $d = 2$:
$[F : \mathbb{F}_p] - 4 \le \mathrm{rank}(M_c)$ for $c : \mathrm{Fin}\,3 \to F$ nonzero. -/
theorem sub_four_le_rank_traceQuadMatrix {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : Fin 3 → F} (hc : c ≠ 0) (b : Module.Basis ι (ZMod p) F) :
    Module.finrank (ZMod p) F - 4 ≤ (traceQuadMatrix p 2 c b).rank := by
  simpa using sub_le_rank_traceQuadMatrix hp (d := 2) hc b

end RankLowerBound

section InjectivityAndCardinality

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]

/-- When $p \ne 2$ and $2 d < [F : \mathbb{F}_p]$, every nonzero $c : \mathrm{Fin}\,(d + 1) \to F$
produces a nonzero `FiniteField.traceQuadMatrix`. -/
theorem traceQuadMatrix_ne_zero_of_ne_zero (hp : p ≠ 2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 * d < Module.finrank (ZMod p) F) {c : Fin (d + 1) → F} (hc : c ≠ 0)
    (b : Module.Basis ι (ZMod p) F) :
    traceQuadMatrix p d c b ≠ 0 := by
  intro hzero
  have hrank : 0 < (traceQuadMatrix p d c b).rank := by
    have hle := sub_le_rank_traceQuadMatrix hp hc b
    omega
  rw [hzero, Matrix.rank_zero] at hrank
  exact lt_irrefl 0 hrank

/-- When $p \ne 2$ and $2 d < [F : \mathbb{F}_p]$, every nonzero $c : \mathrm{Fin}\,(d + 1) \to F$
produces a nonzero `FiniteField.traceQuadBilin`. -/
theorem traceQuadBilin_ne_zero_of_ne_zero (hp : p ≠ 2) {d : ℕ}
    (hd : 2 * d < Module.finrank (ZMod p) F) {c : Fin (d + 1) → F} (hc : c ≠ 0) :
    traceQuadBilin p d c ≠ 0 := by
  intro hzero
  let b := Module.finBasis (ZMod p) F
  apply traceQuadMatrix_ne_zero_of_ne_zero hp hd hc b
  simp [traceQuadMatrix_def, hzero]

/-- Vanishing characterization when $p \ne 2$ and $2 d < [F : \mathbb{F}_p]$:
`traceQuadMatrix p d c b = 0 ↔ c = 0`. -/
theorem traceQuadMatrix_eq_zero_iff (hp : p ≠ 2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 * d < Module.finrank (ZMod p) F) (c : Fin (d + 1) → F)
    (b : Module.Basis ι (ZMod p) F) :
    traceQuadMatrix p d c b = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, traceQuadMatrix_zero]⟩
  by_contra hc
  exact traceQuadMatrix_ne_zero_of_ne_zero hp hd hc b h

/-- When $p \ne 2$ and $2 d < [F : \mathbb{F}_p]$, the linear map $c \mapsto M_c$ is injective on
$\mathrm{Fin}\,(d + 1) \to F$. -/
theorem traceQuadMatrix_injective (hp : p ≠ 2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 * d < Module.finrank (ZMod p) F) (b : Module.Basis ι (ZMod p) F) :
    Function.Injective (fun c : Fin (d + 1) → F ↦ traceQuadMatrix p d c b) := by
  have hker : LinearMap.ker (traceQuadMatrixLinearMap p b d) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact (traceQuadMatrix_eq_zero_iff hp hd c b).mp hc
  exact LinearMap.ker_eq_bot.mp hker

/-- When $p \ne 2$ and $2 d < [F : \mathbb{F}_p]$, the linear map $c \mapsto B_c$ is injective on
$\mathrm{Fin}\,(d + 1) \to F$. -/
theorem traceQuadBilin_injective (hp : p ≠ 2) {d : ℕ}
    (hd : 2 * d < Module.finrank (ZMod p) F) :
    Function.Injective (fun c : Fin (d + 1) → F ↦ traceQuadBilin p d c) := by
  let b := Module.finBasis (ZMod p) F
  intro c₁ c₂ h
  apply traceQuadMatrix_injective hp hd b
  simp [traceQuadMatrix_def, h]

/-- Exact cardinality of the image of $c \mapsto M_c$ when $p \ne 2$ and $2 d < [F : \mathbb{F}_p]$:
$|\{M_c : c \in F^{d+1}\}| = |F|^{d + 1}$. -/
theorem natCard_range_traceQuadMatrix (hp : p ≠ 2) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 * d < Module.finrank (ZMod p) F) (b : Module.Basis ι (ZMod p) F) :
    Nat.card (Set.range (fun c : Fin (d + 1) → F ↦ traceQuadMatrix p d c b)) =
      Nat.card F ^ (d + 1) := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_range_of_injective (traceQuadMatrix_injective hp hd b), Nat.card_fun, Nat.card_fin]

end InjectivityAndCardinality

section Witnesses

/-- Non-vacuity witness over `GaloisField 3 3` ($d = 1$, $2d = 2 < 3 = [F : \mathbb{F}_3]$):
for $c = ![1, 0]$, `traceQuadMatrix 3 1 c b` is nonzero and has rank $\ge 1$ (in fact $3$). -/
theorem traceQuadMatrix_galoisField_three_three :
    let b := Module.finBasis (ZMod 3) (GaloisField 3 3)
    let c : Fin 2 → GaloisField 3 3 := ![1, 0]
    traceQuadMatrix 3 1 c b ≠ 0 ∧ 1 ≤ (traceQuadMatrix 3 1 c b).rank := by
  intro b c
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
    GaloisField.finrank 3 (n := 3) (by decide)
  have hc : c ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [c] at h0
  refine ⟨traceQuadMatrix_ne_zero_of_ne_zero (by decide) (by omega) hc b, ?_⟩
  have hsub := sub_le_rank_traceQuadMatrix (p := 3) (by decide) (d := 1) hc b
  omega

/-- Sharpness witness over `GaloisField 3 3` ($d = 1$, $c = ![1, 2]$):
$B_c(x, y) = \mathrm{Tr}(x)\,\mathrm{Tr}(y)$, achieving equality
$\dim_{\mathbb{F}_3} \ker(B_c) = 2 = 2 d$ and
$\mathrm{rank}(M_c) = 1 = [\mathbb{F}_{27} : \mathbb{F}_3] - 2 d$. -/
theorem traceQuadMatrix_galoisField_three_three_sharp :
    let b := Module.finBasis (ZMod 3) (GaloisField 3 3)
    let c : Fin 2 → GaloisField 3 3 := ![1, 2]
    (∀ x y : GaloisField 3 3,
      traceQuadBilin 3 1 c x y =
        Algebra.trace (ZMod 3) (GaloisField 3 3) x *
          Algebra.trace (ZMod 3) (GaloisField 3 3) y) ∧
      Module.finrank (ZMod 3) (LinearMap.ker (traceQuadBilin 3 1 c)) = 2 ∧
      (traceQuadMatrix 3 1 c b).rank = 1 := by
  intro b c
  have : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 :=
    GaloisField.finrank 3 (n := 3) (by decide)
  have hcard : Nat.card (GaloisField 3 3) = 27 := by
    simpa using GaloisField.card 3 (n := 3) (by decide)
  have hB : ∀ x y : GaloisField 3 3,
      traceQuadBilin 3 1 c x y =
        Algebra.trace (ZMod 3) (GaloisField 3 3) x *
          Algebra.trace (ZMod 3) (GaloisField 3 3) y := by
    intro x y
    rw [traceQuadBilin_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have h39 : Algebra.trace (ZMod 3) (GaloisField 3 3) (x * y ^ 3) =
        Algebra.trace (ZMod 3) (GaloisField 3 3) (x ^ 9 * y) := by
      rw [← trace_pow_prime_pow_eq (p := 3) (x * y ^ 3) 2]
      have hy27 : y ^ 27 = y := by
        have hF : y ^ Fintype.card (GaloisField 3 3) = y := FiniteField.pow_card y
        rwa [Fintype.card_eq_nat_card, hcard] at hF
      have hpow : (x * y ^ 3) ^ 3 ^ 2 = x ^ 9 * y := by
        calc (x * y ^ 3) ^ 3 ^ 2 = x ^ 9 * (y ^ 3) ^ 9 := by rw [mul_pow]; norm_num
          _ = x ^ 9 * y ^ 27 := by rw [← pow_mul]
          _ = x ^ 9 * y := by rw [hy27]
      rw [hpow]
    have hsum :
        c 0 * (x ^ 3 ^ (0 : ℕ) * y + x * y ^ 3 ^ (0 : ℕ)) +
            c 1 * (x ^ 3 ^ (1 : ℕ) * y + x * y ^ 3 ^ (1 : ℕ)) =
          (2 : ZMod 3) • (x * y + x ^ 3 * y) + (2 : ZMod 3) • (x * y ^ 3) := by
      have hc0 : c 0 = 1 := rfl
      have hc1 : c 1 = 2 := rfl
      rw [hc0, hc1, Algebra.smul_def, Algebra.smul_def, map_ofNat]
      simp only [pow_zero, pow_one]
      ring
    have htr_eq :
        Algebra.trace (ZMod 3) (GaloisField 3 3)
            (c 0 * (x ^ 3 ^ (0 : ℕ) * y + x * y ^ 3 ^ (0 : ℕ)) +
              c 1 * (x ^ 3 ^ (1 : ℕ) * y + x * y ^ 3 ^ (1 : ℕ))) =
          (2 : ZMod 3) * (Algebra.trace (ZMod 3) (GaloisField 3 3) x *
            Algebra.trace (ZMod 3) (GaloisField 3 3) y) := by
      rw [hsum, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h39, ← mul_add,
        ← map_add]
      have htr_sum :
          algebraMap (ZMod 3) (GaloisField 3 3) (Algebra.trace (ZMod 3) (GaloisField 3 3) x) =
            x + x ^ 3 + x ^ 9 := by
        rw [algebraMap_trace_eq_sum_pow (ZMod 3) (GaloisField 3 3), hfin, Nat.card_zmod]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        norm_num
      have hprod : (x * y + x ^ 3 * y) + x ^ 9 * y =
          Algebra.trace (ZMod 3) (GaloisField 3 3) x • y := by
        rw [Algebra.smul_def, htr_sum]
        ring
      rw [hprod, map_smul, smul_eq_mul]
    rw [htr_eq, ← mul_assoc, inv_mul_cancel₀ (by decide : (2 : ZMod 3) ≠ 0), one_mul]
  obtain ⟨y₀, hy₀⟩ : ∃ y : GaloisField 3 3, Algebra.trace (ZMod 3) (GaloisField 3 3) y = 1 :=
    Algebra.trace_surjective (ZMod 3) (GaloisField 3 3) 1
  have hker_eq : LinearMap.ker (traceQuadBilin 3 1 c) =
      LinearMap.ker (Algebra.trace (ZMod 3) (GaloisField 3 3)) := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      have hxy := LinearMap.congr_fun hx y₀
      rw [LinearMap.zero_apply, hB x y₀, hy₀, mul_one] at hxy
      exact hxy
    · intro hx
      ext y
      rw [LinearMap.zero_apply, hB x y, hx, zero_mul]
  have hrange : LinearMap.range (Algebra.trace (ZMod 3) (GaloisField 3 3)) = ⊤ :=
    LinearMap.range_eq_top.mpr (Algebra.trace_surjective (ZMod 3) (GaloisField 3 3))
  have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker (traceQuadBilin 3 1 c)) = 2 := by
    rw [hker_eq]
    have hnull := LinearMap.finrank_range_add_finrank_ker
      (Algebra.trace (ZMod 3) (GaloisField 3 3))
    rw [hrange, finrank_top, Module.finrank_self, hfin] at hnull
    omega
  refine ⟨hB, hker_dim, ?_⟩
  rw [rank_traceQuadMatrix_eq_finrank_sub, hfin, hker_dim]

/-- Non-vacuity witness over `GaloisField 3 5` ($d = 2$, $2d = 4 < 5 = [F : \mathbb{F}_3]$):
for $c = ![1, 0, 1]$, `traceQuadMatrix 3 2 c b` is nonzero and has rank $\ge 1$. -/
theorem traceQuadMatrix_galoisField_three_five :
    let b := Module.finBasis (ZMod 3) (GaloisField 3 5)
    let c : Fin 3 → GaloisField 3 5 := ![1, 0, 1]
    traceQuadMatrix 3 2 c b ≠ 0 ∧ 1 ≤ (traceQuadMatrix 3 2 c b).rank := by
  intro b c
  have hfin : Module.finrank (ZMod 3) (GaloisField 3 5) = 5 :=
    GaloisField.finrank 3 (n := 5) (by decide)
  have hc : c ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [c] at h0
  refine ⟨traceQuadMatrix_ne_zero_of_ne_zero (by decide) (by omega) hc b, ?_⟩
  have hsub := sub_four_le_rank_traceQuadMatrix (p := 3) (by decide) hc b
  omega

/-- Sharpness witness showing the necessity of $2 d < [F : \mathbb{F}_p]$: over
$F = \mathbb{Z}/3\mathbb{Z}$ ($[F : \mathbb{F}_3] = 1$, $d = 1$), $c = ![1, -1] \ne 0$ gives
`traceQuadBilin 3 1 c = 0` and `traceQuadMatrix 3 1 c b = 0`. -/
theorem traceQuadMatrix_zmod_three_not_injective :
    let b := Module.finBasis (ZMod 3) (ZMod 3)
    let c : Fin 2 → ZMod 3 := ![1, -1]
    c ≠ 0 ∧ traceQuadBilin 3 1 c = 0 ∧ traceQuadMatrix 3 1 c b = 0 := by
  intro b c
  have hc : c ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    revert h0
    decide
  have hB : traceQuadBilin 3 1 c = 0 := by
    refine LinearMap.ext₂ fun x y ↦ ?_
    rw [traceQuadBilin_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have hc0 : c 0 = 1 := rfl
    have hc1 : c 1 = -1 := rfl
    have hx3 : x ^ 3 = x := ZMod.pow_card x
    have hy3 : y ^ 3 = y := ZMod.pow_card y
    simp only [pow_zero, pow_one]
    rw [hc0, hc1, hx3, hy3]
    simp
  refine ⟨hc, hB, ?_⟩
  rw [traceQuadMatrix_def, hB, map_zero]

end Witnesses

end FiniteField
