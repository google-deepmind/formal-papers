module

public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear and Linear Complementarity Problems

This module develops the theory of Nonlinear Complementarity Problems
(`Complementarity.IsNCPSolution`) and Linear Complementarity Problems
(`Complementarity.IsLCPSolution`) over finite-dimensional real vectors, uniting projected
fixed-point reformulations, Stampacchia variational inequalities, diagonal scaling invariance,
P-matrix uniqueness, and Banach contraction existence:

1. **Nonlinear and linear complementarity solutions**: `Complementarity.IsNCPSolution`,
   `Complementarity.isNCPSolution_def`, `Complementarity.isNCPSolution_iff`, dot-product
   characterization `Complementarity.isNCPSolution_iff_dotProduct_eq_zero`, and the affine
   specialization `Complementarity.IsLCPSolution`, `Complementarity.isLCPSolution_def`,
   `Complementarity.isLCPSolution_iff`, `Complementarity.isLCPSolution_iff_dotProduct_eq_zero`.
2. **Projected fixed-point, variational inequality, and diagonal scaling equivalences**:
   componentwise projection reformulations `Complementarity.isNCPSolution_iff_max_eq` (with
   positive coordinate steps `η : ι → ℝ`) and `Complementarity.isNCPSolution_iff_max_smul_eq`,
   equivalence with `GameTheory.IsVariationalInequalitySol` on the nonnegative orthant
   (`Complementarity.isNCPSolution_iff_isVariationalInequalitySol`), and positive left/right
   diagonal scaling invariances (`Complementarity.isLCPSolution_left_diag_scale_iff`,
   `Complementarity.isLCPSolution_right_diag_scale_iff`,
   `Complementarity.isLCPSolution_right_diag_inv_scale_iff`).
3. **P-matrix uniqueness and contraction existence theorems**: Samelson–Thrall–Wesler uniqueness
   of `LCP(M, q)` for P-matrices (`Complementarity.eq_of_isLCPSolution_of_isPMatrix` and
   `Complementarity.subsingleton_isLCPSolution_of_isPMatrix`), global Banach contraction unique
   solvability of `NCP(f)` under Lipschitz subtraction maps
   (`Complementarity.existsUnique_isNCPSolution_of_lipschitzWith_sub`) and Fréchet derivative
   bounds (`Complementarity.existsUnique_isNCPSolution_of_norm_sub_fderiv_le`), and Euclidean
   `ℓ₂` operator-norm unique solvability of `LCP(M, q)` when `‖1 - M‖ < 1`
   (`Complementarity.existsUnique_isLCPSolution_of_l2_opNorm_sub_lt_one`).
4. **Nontrivial witnesses**: an explicit `Fin 2` `IsLCPSolution` witness exhibiting both active and
   inactive coordinates, a negative positive-diagonal non-P-matrix witness
   `Matrix.of ![![1, 1], ![1, 1]]` with `q = ![-1, -1]` possessing distinct solutions `![1, 0]` and
   `![0, 1]`, and the swap matrix `Matrix.of ![![0, 1], ![1, 0]]` with `q = ![0, 0]` also admitting
   distinct solutions `![1, 0]` and `![0, 1]`.

## Main declarations

- `Complementarity.IsNCPSolution`, `Complementarity.isNCPSolution_def`,
  `Complementarity.isNCPSolution_iff`, `Complementarity.IsNCPSolution.nonneg`,
  `Complementarity.IsNCPSolution.map_nonneg`, `Complementarity.IsNCPSolution.mul_eq_zero`,
  `Complementarity.isNCPSolution_iff_dotProduct_eq_zero`.
- `Complementarity.IsLCPSolution`, `Complementarity.isLCPSolution_def`,
  `Complementarity.isLCPSolution_iff`, `Complementarity.isLCPSolution_iff_dotProduct_eq_zero`.
- `Complementarity.isNCPSolution_iff_max_eq`, `Complementarity.isNCPSolution_iff_max_smul_eq`,
  `Complementarity.isNCPSolution_iff_isVariationalInequalitySol`,
  `Complementarity.isLCPSolution_left_diag_scale_iff`,
  `Complementarity.isLCPSolution_right_diag_scale_iff`,
  `Complementarity.isLCPSolution_right_diag_inv_scale_iff`.
- `Complementarity.eq_of_isLCPSolution_of_isPMatrix`,
  `Complementarity.subsingleton_isLCPSolution_of_isPMatrix`,
  `Complementarity.existsUnique_isNCPSolution_of_lipschitzWith_sub`,
  `Complementarity.existsUnique_isNCPSolution_of_norm_sub_fderiv_le`,
  `Complementarity.existsUnique_isLCPSolution_of_l2_opNorm_sub_lt_one`.
- `Complementarity.exists_isLCPSolution_active_inactive_fin_two`,
  `Complementarity.exists_ne_isLCPSolution_not_isPMatrix_fin_two`,
  `Complementarity.exists_ne_isLCPSolution_swap_fin_two`.

## References

* Maolin Che, Liqun Qi, Yimin Wei, *Positive Definite Tensors to Nonlinear Complementarity
  Problems*, arXiv:1501.02546 (2015) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Matrix
open scoped NNReal

namespace Complementarity

/-! ### Nonlinear and Linear Complementarity Problems -/

section Definitions

variable {ι : Type*}

/-- A vector `x : ι → ℝ` is a solution to the **nonlinear complementarity problem** `NCP(f)` if
`0 ≤ x i`, `0 ≤ f x i`, and `x i * f x i = 0` for every `i : ι`. -/
def IsNCPSolution (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ f x i) ∧ ∀ i, x i * f x i = 0

/-- Definitional expansion of `Complementarity.IsNCPSolution`. -/
theorem isNCPSolution_def (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    IsNCPSolution f x ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ f x i) ∧ ∀ i, x i * f x i = 0 :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsNCPSolution`. -/
@[simp, grind =]
theorem isNCPSolution_iff {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    IsNCPSolution f x ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ f x i) ∧ ∀ i, x i * f x i = 0 :=
  Iff.rfl

/-- Every coordinate of an NCP solution is nonnegative. -/
theorem IsNCPSolution.nonneg {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hx : IsNCPSolution f x) (i : ι) : 0 ≤ x i :=
  hx.1 i

/-- Every image coordinate `f x i` of an NCP solution is nonnegative. -/
theorem IsNCPSolution.map_nonneg {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hx : IsNCPSolution f x) (i : ι) : 0 ≤ f x i :=
  hx.2.1 i

/-- Complementarity product vanishes at each coordinate of an NCP solution. -/
theorem IsNCPSolution.mul_eq_zero {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hx : IsNCPSolution f x) (i : ι) : x i * f x i = 0 :=
  hx.2.2 i

/-- Over a finite index type, coordinatewise complementarity under nonnegativity is equivalent to
orthogonality `x ⬝ᵥ f x = 0`. -/
theorem isNCPSolution_iff_dotProduct_eq_zero [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    IsNCPSolution f x ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ f x i) ∧ x ⬝ᵥ f x = 0 := by
  refine ⟨fun ⟨hx, hfx, hmul⟩ ↦ ⟨hx, hfx, Finset.sum_eq_zero fun i _ ↦ hmul i⟩, ?_⟩
  rintro ⟨hx, hfx, hdot⟩
  refine ⟨hx, hfx, fun i ↦ ?_⟩
  exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hx j) (hfx j)) |>.mp
    hdot i (Finset.mem_univ i)

/-- A vector `x : ι → ℝ` is a solution to the **linear complementarity problem** `LCP(M, q)` if
it solves `NCP(fun v ↦ M *ᵥ v + q)`. -/
def IsLCPSolution [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) : Prop :=
  IsNCPSolution (fun v ↦ M *ᵥ v + q) x

/-- Definitional expansion of `Complementarity.IsLCPSolution`. -/
theorem isLCPSolution_def [Fintype ι] (M : Matrix ι ι ℝ) (q x : ι → ℝ) :
    IsLCPSolution M q x ↔ IsNCPSolution (fun v ↦ M *ᵥ v + q) x :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsLCPSolution`. -/
@[simp, grind =]
theorem isLCPSolution_iff [Fintype ι] {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    IsLCPSolution M q x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (M *ᵥ x + q) i) ∧ ∀ i, x i * (M *ᵥ x + q) i = 0 :=
  Iff.rfl

/-- Dot-product characterization of linear complementarity solutions. -/
theorem isLCPSolution_iff_dotProduct_eq_zero [Fintype ι] {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    IsLCPSolution M q x ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (M *ᵥ x + q) i) ∧ x ⬝ᵥ (M *ᵥ x + q) = 0 :=
  isNCPSolution_iff_dotProduct_eq_zero

end Definitions

/-! ### Fixed-point, variational inequality, and diagonal scaling equivalences -/

section Equivalences

variable {ι : Type*}

/-- Componentwise fixed-point characterization of `NCP(f)` with positive coordinate steps `η`:
`IsNCPSolution f x ↔ ∀ i, max (x i - η i * f x i) 0 = x i`. -/
theorem isNCPSolution_iff_max_eq {f : (ι → ℝ) → (ι → ℝ)} {x η : ι → ℝ} (hη : ∀ i, 0 < η i) :
    IsNCPSolution f x ↔ ∀ i, max (x i - η i * f x i) 0 = x i := by
  constructor
  · intro ⟨hx, hfx, hmul⟩ i
    rcases (hx i).eq_or_lt with h0 | hpos
    · have : x i - η i * f x i ≤ 0 := by
        rw [← h0, zero_sub, neg_nonpos]
        exact mul_nonneg (hη i).le (hfx i)
      rw [max_eq_right this, ← h0]
    · have hf0 : f x i = 0 := (mul_eq_zero.mp (hmul i)).resolve_left hpos.ne'
      simp [hf0, (hx i)]
  · intro hmax
    have hx : ∀ i, 0 ≤ x i := fun i ↦ by rw [← hmax i]; exact le_max_right _ (0 : ℝ)
    have hfx : ∀ i, 0 ≤ f x i := fun i ↦ by
      have hle : x i - η i * f x i ≤ max (x i - η i * f x i) (0 : ℝ) :=
        le_max_left _ (0 : ℝ)
      rw [hmax i] at hle
      have hmul_nonneg : 0 ≤ η i * f x i := by linarith
      exact nonneg_of_mul_nonneg_right hmul_nonneg (hη i)
    refine ⟨hx, hfx, fun i ↦ ?_⟩
    rcases (hx i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · have hmax_i : max (x i - η i * f x i) (0 : ℝ) = x i := hmax i
      have hsub : x i - η i * f x i = x i := by
        rcases le_total (x i - η i * f x i) (0 : ℝ) with hle | hge
        · rw [max_eq_right hle] at hmax_i
          linarith
        · rwa [max_eq_left hge] at hmax_i
      have hmul0 : η i * f x i = 0 := by linarith
      have hf0 : f x i = 0 := (mul_eq_zero.mp hmul0).resolve_left (hη i).ne'
      rw [hf0, mul_zero]

/-- Constant-step specialization of `Complementarity.isNCPSolution_iff_max_eq` for `0 < η`. -/
theorem isNCPSolution_iff_max_smul_eq {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} {η : ℝ}
    (hη : 0 < η) :
    IsNCPSolution f x ↔ ∀ i, max (x i - η * f x i) 0 = x i :=
  isNCPSolution_iff_max_eq fun _ ↦ hη

/-- Exact equivalence between `Complementarity.IsNCPSolution` and Stampacchia variational
inequality solutions `GameTheory.IsVariationalInequalitySol` on the nonnegative orthant
`{z : EuclideanSpace ℝ ι | ∀ i, 0 ≤ z i}`. -/
theorem isNCPSolution_iff_isVariationalInequalitySol [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : EuclideanSpace ℝ ι) :
    IsNCPSolution f x.ofLp ↔
      GameTheory.IsVariationalInequalitySol {z : EuclideanSpace ℝ ι | ∀ i, 0 ≤ z i}
        (fun z ↦ WithLp.toLp 2 (f z.ofLp)) x := by
  classical
  rw [isNCPSolution_iff, GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hx, hfx, hmul⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hmul_y : 0 ≤ (y i - x i) * f x.ofLp i := by
      rw [sub_mul, hmul i, sub_zero]
      exact mul_nonneg (hy i) (hfx i)
    exact hmul_y
  · rintro ⟨hxK, hvi⟩
    have hx : ∀ i, 0 ≤ x.ofLp i := hxK
    have hfx : ∀ i, 0 ≤ f x.ofLp i := fun i ↦ by
      let y : EuclideanSpace ℝ ι := x + EuclideanSpace.single i 1
      have hyK : y ∈ {z : EuclideanSpace ℝ ι | ∀ j, 0 ≤ z j} := fun j ↦ by
        simp only [y, PiLp.add_apply, EuclideanSpace.single]
        by_cases hij : j = i
        · subst hij; simpa using add_nonneg (hx j) zero_le_one
        · simpa [PiLp.single_apply, hij] using hx j
      have hinner := hvi y hyK
      have hsub : y - x = EuclideanSpace.single i 1 := by simp [y]
      rw [hsub, PiLp.inner_apply] at hinner
      simpa [EuclideanSpace.single, PiLp.single_apply] using hinner
    refine ⟨hx, hfx, fun i ↦ ?_⟩
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update x.ofLp i 0)
    have hyK : y ∈ {z : EuclideanSpace ℝ ι | ∀ j, 0 ≤ z j} := fun j ↦ by
      simp only [y]
      by_cases hij : j = i
      · subst hij; simp
      · simpa [hij] using hx j
    have hinner := hvi y hyK
    rw [PiLp.inner_apply] at hinner
    have hsum :
        (∑ j : ι, inner ℝ ((WithLp.toLp 2 (f x.ofLp)).ofLp j) ((y - x).ofLp j)) =
          -(x.ofLp i * f x.ofLp i) := by
      rw [Finset.sum_eq_single i]
      · simp only [WithLp.ofLp_sub, Pi.sub_apply, y, Function.update_self, zero_sub,
          RCLike.inner_apply, conj_trivial]
        ring
      · intro j _ hji
        simp [y, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, neg_nonneg] at hinner
    exact le_antisymm hinner (mul_nonneg (hx i) (hfx i))

/-- Left multiplication by a positive diagonal matrix preserves `LCP(M, q)` solutions
identically. -/
theorem isLCPSolution_left_diag_scale_iff [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {q x d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    IsLCPSolution (diagonal d * M) (diagonal d *ᵥ q) x ↔ IsLCPSolution M q x := by
  simp only [isLCPSolution_iff, ← mulVec_mulVec, mulVec_diagonal, Pi.add_apply]
  refine and_congr_right fun _ ↦ ?_
  have hfactor : ∀ i, d i * (M *ᵥ x) i + d i * q i = d i * ((M *ᵥ x) i + q i) :=
    fun i ↦ (mul_add (d i) ((M *ᵥ x) i) (q i)).symm
  simp_rw [hfactor]
  constructor
  · rintro ⟨hnonneg, hcomp⟩
    refine ⟨fun i ↦ nonneg_of_mul_nonneg_right (hnonneg i) (hd i), fun i ↦ ?_⟩
    have hi := hcomp i
    rw [mul_left_comm (x i) (d i), mul_eq_zero] at hi
    exact hi.resolve_left (hd i).ne'
  · rintro ⟨hnonneg, hcomp⟩
    refine ⟨fun i ↦ mul_nonneg (hd i).le (hnonneg i), fun i ↦ ?_⟩
    rw [mul_left_comm (x i) (d i), hcomp i, mul_zero]

/-- Right multiplication by a positive diagonal matrix transforms `LCP(M * diagonal d, q)`
solutions via `y ↦ fun i ↦ d i * y i`. -/
theorem isLCPSolution_right_diag_scale_iff [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {q y d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    IsLCPSolution (M * diagonal d) q y ↔ IsLCPSolution M q (fun i ↦ d i * y i) := by
  have hmv : (M * diagonal d) *ᵥ y = M *ᵥ fun i ↦ d i * y i := by
    rw [← mulVec_mulVec]
    congr 1
    ext i
    exact mulVec_diagonal d y i
  simp only [isLCPSolution_iff, hmv]
  refine ⟨fun ⟨hy, hMy, hcomp⟩ ↦ ⟨fun i ↦ mul_nonneg (hd i).le (hy i), hMy, fun i ↦ ?_⟩,
    fun ⟨hdy, hMy, hcomp⟩ ↦ ⟨fun i ↦ nonneg_of_mul_nonneg_right (hdy i) (hd i), hMy, fun i ↦ ?_⟩⟩
  · rw [mul_assoc, hcomp i, mul_zero]
  · have hi := hcomp i
    rw [mul_assoc, mul_eq_zero] at hi
    exact hi.resolve_left (hd i).ne'

/-- Inverse form of right diagonal scaling for `LCP(M * (diagonal d)⁻¹, q)` when `∀ i, 0 < d i`. -/
theorem isLCPSolution_right_diag_inv_scale_iff [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {q y d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    IsLCPSolution (M * (diagonal d)⁻¹) q y ↔ IsLCPSolution M q ((diagonal d)⁻¹ *ᵥ y) := by
  have hinv : (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ := by
    refine inv_eq_left_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hd i).ne']
    · simp [hij]
  rw [hinv, isLCPSolution_right_diag_scale_iff (fun i ↦ inv_pos.mpr (hd i))]
  refine iff_of_eq (congrArg (IsLCPSolution M q) ?_)
  ext i
  exact (mulVec_diagonal (fun j ↦ (d j)⁻¹) y i).symm

end Equivalences

/-! ### Uniqueness under P-matrices and contraction existence theorems -/

section UniquenessAndExistence

/-- **Samelson–Thrall–Wesler uniqueness theorem**: if `M : Matrix ι ι ℝ` is a P-matrix, then
`LCP(M, q)` admits at most one solution. -/
theorem eq_of_isLCPSolution_of_isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) {q x₁ x₂ : ι → ℝ} (h₁ : IsLCPSolution M q x₁)
    (h₂ : IsLCPSolution M q x₂) : x₁ = x₂ := by
  by_contra hne
  have hz : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hi⟩ := hM.exists_mul_mulVec_pos hz
  have hMv : (M *ᵥ (x₁ - x₂)) i = (M *ᵥ x₁ + q) i - (M *ᵥ x₂ + q) i := by
    rw [mulVec_sub]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [Pi.sub_apply, hMv] at hi
  have hprod : (x₁ i - x₂ i) * ((M *ᵥ x₁ + q) i - (M *ᵥ x₂ + q) i) =
      -(x₁ i * (M *ᵥ x₂ + q) i + x₂ i * (M *ᵥ x₁ + q) i) := by
    have h1i := h₁.2.2 i
    have h2i := h₂.2.2 i
    simp only [Pi.add_apply] at h1i h2i ⊢
    linear_combination h1i + h2i
  have hnonneg₁ : 0 ≤ x₁ i * (M *ᵥ x₂ + q) i := mul_nonneg (h₁.1 i) (h₂.2.1 i)
  have hnonneg₂ : 0 ≤ x₂ i * (M *ᵥ x₁ + q) i := mul_nonneg (h₂.1 i) (h₁.2.1 i)
  linarith

/-- Solution-set subsingleton corollary of Samelson–Thrall–Wesler uniqueness for P-matrices. -/
theorem subsingleton_isLCPSolution_of_isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) (q : ι → ℝ) :
    {x : ι → ℝ | IsLCPSolution M q x}.Subsingleton :=
  fun _ h₁ _ h₂ ↦ eq_of_isLCPSolution_of_isPMatrix hM h₁ h₂

/-- Global Banach contraction unique existence for `NCP(f)`: if `f : EuclideanSpace ℝ ι →
EuclideanSpace ℝ ι` admits `η > 0` and `c < 1` such that `x ↦ x - η • f x` is `c`-Lipschitz,
then `NCP(f)` has a unique solution on `EuclideanSpace ℝ ι`. -/
theorem existsUnique_isNCPSolution_of_lipschitzWith_sub {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {η : ℝ} (hη : 0 < η) {c : ℝ≥0} (hc : c < 1)
    (hlip : LipschitzWith c fun x ↦ x - η • f x) :
    ∃! x : EuclideanSpace ℝ ι, IsNCPSolution (fun v ↦ (f (WithLp.toLp 2 v)).ofLp) x.ofLp := by
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ WithLp.toLp 2 fun i ↦ max ((x - η • f x) i) 0
  have hmax_lip : ∀ u v : EuclideanSpace ℝ ι,
      ‖(WithLp.toLp 2 fun i ↦ max (u i) 0) - (WithLp.toLp 2 fun i ↦ max (v i) 0)‖ ≤
        ‖u - v‖ := fun u v ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply]
    have habs : |max (u i) 0 - max (v i) 0| ≤ |u i - v i| := abs_max_sub_max_le_abs (u i) (v i) 0
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hTcontr : ContractingWith c T := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    simp only [dist_eq_norm, T]
    calc
      ‖(WithLp.toLp 2 fun i ↦ max ((u - η • f u) i) 0) -
          (WithLp.toLp 2 fun i ↦ max ((v - η • f v) i) 0)‖
          ≤ ‖(u - η • f u) - (v - η • f v)‖ := hmax_lip _ _
      _ ≤ c * ‖u - v‖ := by simpa [dist_eq_norm] using hlip.dist_le_mul u v
  obtain ⟨xStar, hxStar, -, -⟩ := hTcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  have hfix_iff : ∀ x : EuclideanSpace ℝ ι,
      IsNCPSolution (fun v ↦ (f (WithLp.toLp 2 v)).ofLp) x.ofLp ↔ T x = x := fun x ↦ by
    rw [isNCPSolution_iff_max_smul_eq hη]
    constructor
    · intro hmax
      ext i
      simpa [T, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hmax i
    · intro hT i
      have hi := congrArg (fun w : EuclideanSpace ℝ ι ↦ w i) hT
      simpa [T, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hi
  refine ⟨xStar, (hfix_iff xStar).mpr hxStar, fun y hy ↦ ?_⟩
  exact (hTcontr.eq_or_edist_eq_top_of_fixedPoints ((hfix_iff y).mp hy) hxStar).resolve_right
    (edist_ne_top _ _)

/-- Fréchet-derivative contraction unique existence for `NCP(f)`: if `f` is differentiable on
`EuclideanSpace ℝ ι` and `‖id - η • fderiv ℝ f x‖ ≤ c < 1` everywhere for some `η > 0`, then
`NCP(f)` has a unique solution. -/
theorem existsUnique_isNCPSolution_of_norm_sub_fderiv_le {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Differentiable ℝ f) {η : ℝ} (hη : 0 < η)
    {c : ℝ≥0} (hc : c < 1)
    (hderiv : ∀ x : EuclideanSpace ℝ ι,
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - η • fderiv ℝ f x‖ ≤ c) :
    ∃! x : EuclideanSpace ℝ ι, IsNCPSolution (fun v ↦ (f (WithLp.toLp 2 v)).ofLp) x.ofLp := by
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ x - η • f x
  have hgdiff : Differentiable ℝ g := differentiable_id.sub (hf.const_smul η)
  have hglip : LipschitzWith c g := by
    refine lipschitzWith_of_nnNorm_fderiv_le hgdiff fun x ↦ ?_
    have hfderiv : fderiv ℝ g x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - η • fderiv ℝ f x := by
      have hid : HasFDerivAt (fun u : EuclideanSpace ℝ ι ↦ u)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := hasFDerivAt_id x
      exact (hid.sub ((hf x).hasFDerivAt.const_smul η)).fderiv
    rw [← NNReal.coe_le_coe, coe_nnNorm, hfderiv]
    exact hderiv x
  exact existsUnique_isNCPSolution_of_lipschitzWith_sub hη hc hglip

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- Euclidean `ℓ₂` operator-norm unique existence for `LCP(M, q)`: whenever `‖1 - M‖ < 1` in the
`ℓ₂` operator norm, `LCP(M, q)` admits a unique solution `x : ι → ℝ`. -/
theorem existsUnique_isLCPSolution_of_l2_opNorm_sub_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ‖(1 : Matrix ι ι ℝ) - M‖ < 1) (q : ι → ℝ) :
    ∃! x : ι → ℝ, IsLCPSolution M q x := by
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp + q)
  have hlip : LipschitzWith ‖(1 : Matrix ι ι ℝ) - M‖₊ fun x ↦ x - (1 : ℝ) • f x := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [dist_eq_norm, one_smul]
    have hsub : (u - f u) - (v - f v) = WithLp.toLp 2 ((1 - M) *ᵥ (u - v).ofLp) := by
      ext i
      simp only [f, PiLp.sub_apply, Pi.add_apply, sub_mulVec, one_mulVec, Pi.sub_apply,
        WithLp.ofLp_sub, mulVec_sub]
      ring
    rw [hsub]
    exact ((1 - M).l2_opNorm_mulVec (u - v)).trans_eq rfl
  have hc : ‖(1 : Matrix ι ι ℝ) - M‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm]
    exact hM
  obtain ⟨xStar, hxStar, hxUnique⟩ :=
    existsUnique_isNCPSolution_of_lipschitzWith_sub one_pos hc hlip
  refine ⟨xStar.ofLp, by simpa [IsLCPSolution, f] using hxStar, fun y hy ↦ ?_⟩
  have hy_eq : WithLp.toLp 2 y = xStar := hxUnique (WithLp.toLp 2 y) (by simpa [f] using hy)
  exact congrArg WithLp.ofLp hy_eq

end L2OpNorm

end UniquenessAndExistence

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 2` linear complementarity witness exhibiting simultaneous active (`i = 0`,
`x 0 = 1 > 0`, `(M *ᵥ x + q) 0 = 0`) and inactive (`i = 1`, `x 1 = 0`, `(M *ᵥ x + q) 1 = 1 > 0`)
coordinates. -/
theorem exists_isLCPSolution_active_inactive_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q x : Fin 2 → ℝ),
      IsLCPSolution M q x ∧ 0 < x 0 ∧ (M *ᵥ x + q) 0 = 0 ∧ x 1 = 0 ∧ 0 < (M *ᵥ x + q) 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let q : Fin 2 → ℝ := ![-1, 1]
  let x : Fin 2 → ℝ := ![1, 0]
  have hsol : IsLCPSolution M q x := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x]⟩
  exact ⟨M, q, x, hsol, by norm_num [x], by norm_num [M, q, x], by norm_num [x],
    by norm_num [M, q, x]⟩

/-- Negative sharpness witness: the symmetric non-P-matrix `Matrix.of ![![1, 1], ![1, 1]]`
(which even has strictly positive diagonal entries `1 > 0` while failing `det > 0`) with
`q = ![-1, -1]` admits distinct LCP solutions `![1, 0]` and `![0, 1]`, demonstrating necessity of
the P-matrix hypothesis in `Complementarity.eq_of_isLCPSolution_of_isPMatrix`. -/
theorem exists_ne_isLCPSolution_not_isPMatrix_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q x₁ x₂ : Fin 2 → ℝ),
      ¬ M.IsPMatrix ∧ IsLCPSolution M q x₁ ∧ IsLCPSolution M q x₂ ∧ x₁ ≠ x₂ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  let q : Fin 2 → ℝ := ![-1, -1]
  let x₁ : Fin 2 → ℝ := ![1, 0]
  let x₂ : Fin 2 → ℝ := ![0, 1]
  have hnotP : ¬ M.IsPMatrix := fun hP ↦ by
    have hdet := hP.det_pos
    rw [det_fin_two] at hdet
    norm_num [M] at hdet
  have hMx1 : ∀ i, (M *ᵥ x₁ + q) i = 0 := fun i ↦ by
    fin_cases i <;> simp [M, q, x₁]
  have hMx2 : ∀ i, (M *ᵥ x₂ + q) i = 0 := fun i ↦ by
    fin_cases i <;> simp [M, q, x₂]
  have h1 : IsLCPSolution M q x₁ := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₁],
      fun i ↦ by norm_num [hMx1 i],
      fun i ↦ by simp [hMx1 i]⟩
  have h2 : IsLCPSolution M q x₂ := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₂],
      fun i ↦ by norm_num [hMx2 i],
      fun i ↦ by simp [hMx2 i]⟩
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x₁, x₂] at h0
  exact ⟨M, q, x₁, x₂, hnotP, h1, h2, hne⟩

/-- Negative swap-matrix witness: `Matrix.of ![![0, 1], ![1, 0]]` is not a P-matrix and with
`q = ![0, 0]` admits distinct LCP solutions `![1, 0]` and `![0, 1]`. -/
theorem exists_ne_isLCPSolution_swap_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q x₁ x₂ : Fin 2 → ℝ),
      ¬ M.IsPMatrix ∧ IsLCPSolution M q x₁ ∧ IsLCPSolution M q x₂ ∧ x₁ ≠ x₂ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  let q : Fin 2 → ℝ := ![0, 0]
  let x₁ : Fin 2 → ℝ := ![1, 0]
  let x₂ : Fin 2 → ℝ := ![0, 1]
  have hnotP : ¬ M.IsPMatrix := fun hP ↦ by
    have h0 := hP.diag_pos 0
    norm_num [M] at h0
  have h1 : IsLCPSolution M q x₁ := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₁],
      fun i ↦ by fin_cases i <;> simp [M, q, x₁],
      fun i ↦ by fin_cases i <;> simp [M, q, x₁]⟩
  have h2 : IsLCPSolution M q x₂ := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₂],
      fun i ↦ by fin_cases i <;> simp [M, q, x₂],
      fun i ↦ by fin_cases i <;> simp [M, q, x₂]⟩
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x₁, x₂] at h0
  exact ⟨M, q, x₁, x₂, hnotP, h1, h2, hne⟩

end Witnesses

end Complementarity
