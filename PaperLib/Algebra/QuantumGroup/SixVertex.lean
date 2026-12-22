/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.DYBEScalar
public import PaperLib.RepresentationTheory.QuantumGroup.UniversalRMatrix
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# The Six-Vertex / XXZ $R$-Matrix and Spin-$1/2$ $U_q(\mathfrak{sl}_2)$ Baxterization

This module develops the general algebraic six-vertex $R$-matrix over an arbitrary commutative ring,
the hyperbolic and trigonometric XXZ $R$-matrices over $\mathbb{C}$, and the Baxterization bridge
connecting `PaperLib.UqSl2.fundamentalCheckRMatrix` on $L_1^+ \otimes L_1^+$ to the hyperbolic XXZ
$R$-matrix.

## Main declarations

* `SixVertex.sixVertexMatrix`: general six-vertex matrix with weights $(a, b, c)$, with `_def`,
  `_apply*`, `swapLeg_sixVertexMatrix`, `sixVertexMatrix_mul_sixVertexMatrix`,
  `sixVertexMatrix_regular`, and `sixVertexMatrix_unitarity`.
* `SixVertex.sixVertexMatrix_ybe_iff`: polynomial equivalence for the six-vertex Yang--Baxter
  equation over any commutative ring.
* `SixVertex.sixVertexMatrix_anisotropy_eq_of_ybe`: equality of Baxter's anisotropy invariant
  forced by the six-vertex Yang--Baxter equation.
* `SixVertex.xxzRMatrix`, `SixVertex.xxzTrigRMatrix`: hyperbolic and trigonometric XXZ $R$-matrices
  over $\mathbb{C}$, with `xxzTrigRMatrix_entries`, regularity at $\lambda = 0$, unitarity,
  Yang--Baxter equation, and inverse-YBE rigidity theorems (`xxzRMatrix_ybe_forces_cos_eq`,
  `xxzRMatrix_ybe_forces_difference_real`, `xxzTrigRMatrix_ybe_forces_difference_real`).
* `SixVertex.spinHalfBasis`, `SixVertex.spinHalfEquiv`, `SixVertex.spinHalfTensorCoord`,
  `SixVertex.baxterizedCheckR`, `SixVertex.spinHalfGauge`,
  `SixVertex.baxterizedCheckR_gauge_flip_eq_xxzRMatrix`: spin-$1/2$ basis isomorphism on
  $L_1^+ \otimes L_1^+$ and Baxterization bridge from `PaperLib.UqSl2.fundamentalCheckRMatrix` to
  `xxzRMatrix`.

## References

* Parameshwar R. Pasnoori, *RG Limit Cycles in BKT Flows $\equiv$ Periodic Real-Time Dynamics in
  the Current-Current Perturbed $SU(2)_1$ WZW Model*, arXiv:2609.34248 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace SixVertex

open EllipticDynamicalRMatrix (embed12 embed13 embed23 flipMatrix swapLeg)

/-! ### 1. General six-vertex matrix over a commutative ring -/

section GeneralSixVertex

section ZeroWeights

variable {K : Type*} [Zero K]

/-- General six-vertex $R$-matrix on $K^2 \otimes K^2$ with Boltzmann weights $a$ on $(0, 0)$ and
$(1, 1)$, $b$ on $(0, 1)$ and $(1, 0)$ diagonal entries, and $c$ on
$(0, 1) \leftrightarrow (1, 0)$ swap entries. -/
def sixVertexMatrix (a b c : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun p q ↦
    if p = q then if p.1 = p.2 then a else b
    else if p = q.swap then c
    else 0

/-- Definitional expansion of `sixVertexMatrix`. -/
theorem sixVertexMatrix_def (a b c : K) :
    sixVertexMatrix a b c =
      Matrix.of fun p q ↦
        if p = q then if p.1 = p.2 then a else b
        else if p = q.swap then c
        else 0 := by rfl

/-- Entry formula for `sixVertexMatrix`. -/
theorem sixVertexMatrix_apply (a b c : K) (p q : Fin 2 × Fin 2) :
    sixVertexMatrix a b c p q =
      if p = q then if p.1 = p.2 then a else b
      else if p = q.swap then c
      else 0 := by rfl

/-- Equal-spin diagonal entries `(i, i), (i, i)` of `sixVertexMatrix a b c` equal `a`. -/
@[simp, grind =]
theorem sixVertexMatrix_apply_same (a b c : K) (i : Fin 2) :
    sixVertexMatrix a b c (i, i) (i, i) = a := by simp [sixVertexMatrix_def]

/-- Opposite-spin diagonal entries `(i, j), (i, j)` (`i ≠ j`) equal `b`. -/
@[simp, grind =]
theorem sixVertexMatrix_apply_diag (a b c : K) {i j : Fin 2} (hij : i ≠ j) :
    sixVertexMatrix a b c (i, j) (i, j) = b := by simp [sixVertexMatrix_def, hij]

/-- Opposite-spin swap entries `(i, j), (j, i)` (`i ≠ j`) equal `c`. -/
@[simp, grind =]
theorem sixVertexMatrix_apply_swap (a b c : K) {i j : Fin 2} (hij : i ≠ j) :
    sixVertexMatrix a b c (i, j) (j, i) = c := by
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
  simp [sixVertexMatrix_def, hne]

/-- Entries outside the six-vertex support vanish. -/
theorem sixVertexMatrix_apply_eq_zero (a b c : K) {p q : Fin 2 × Fin 2}
    (h1 : p ≠ q) (h2 : p ≠ q.swap) : sixVertexMatrix a b c p q = 0 := by
  simp [sixVertexMatrix_def, h1, h2]

/-- Invariance under leg swap: `swapLeg (sixVertexMatrix a b c) = sixVertexMatrix a b c`. -/
@[simp, grind =]
theorem swapLeg_sixVertexMatrix (a b c : K) :
    swapLeg (sixVertexMatrix a b c) = sixVertexMatrix a b c := by
  ext p q; rw [EllipticDynamicalRMatrix.swapLeg_apply]
  fin_cases p <;> fin_cases q <;> rfl

/-- Symmetry under matrix transposition. -/
@[simp, grind =]
theorem sixVertexMatrix_transpose (a b c : K) :
    (sixVertexMatrix a b c)ᵀ = sixVertexMatrix a b c := by
  ext p q; rw [Matrix.transpose_apply]
  fin_cases p <;> fin_cases q <;> rfl

end ZeroWeights

section RingWeights

variable {K : Type*} [CommRing K]

/-- Identity matrix as `sixVertexMatrix 1 1 0`. -/
@[simp]
theorem sixVertexMatrix_one :
    (sixVertexMatrix 1 1 0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [sixVertexMatrix_def]

/-- Scalar multiplication scales the three weights `(a, b, c)`. -/
@[simp]
theorem sixVertexMatrix_smul (r a b c : K) :
    r • sixVertexMatrix a b c = sixVertexMatrix (r * a) (r * b) (r * c) := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [sixVertexMatrix_def]

/-- Product of two six-vertex matrices is again a six-vertex matrix. -/
theorem sixVertexMatrix_mul_sixVertexMatrix (a₁ b₁ c₁ a₂ b₂ c₂ : K) :
    sixVertexMatrix a₁ b₁ c₁ * sixVertexMatrix a₂ b₂ c₂ =
      sixVertexMatrix (a₁ * a₂) (b₁ * b₂ + c₁ * c₂) (b₁ * c₂ + c₁ * b₂) := by
  ext p q; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases q <;>
    simp [sixVertexMatrix_def, Fin.sum_univ_two, add_comm, mul_comm]

/-- Regularity: when `b = 0` and `a = c`, `sixVertexMatrix a 0 c` equals `a • flipMatrix 2`. -/
theorem sixVertexMatrix_regular (a c : K) (hac : a = c) :
    sixVertexMatrix a 0 c = a • (flipMatrix 2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) := by
  subst hac; ext p q; fin_cases p <;> fin_cases q <;>
    simp [sixVertexMatrix_def, EllipticDynamicalRMatrix.flipMatrix_apply]

/-- Unitarity equivalence for normalized six-vertex matrices. -/
theorem sixVertexMatrix_unitarity_iff (b₁ c₁ b₂ c₂ : K) :
    sixVertexMatrix 1 b₁ c₁ * swapLeg (sixVertexMatrix 1 b₂ c₂) = 1 ↔
      b₁ * b₂ + c₁ * c₂ = 1 ∧ b₁ * c₂ + c₁ * b₂ = 0 := by
  rw [swapLeg_sixVertexMatrix, sixVertexMatrix_mul_sixVertexMatrix, one_mul]
  constructor
  · intro h
    have h1 := congrFun (congrFun h (0, 1)) (0, 1)
    have h2 := congrFun (congrFun h (0, 1)) (1, 0)
    simp only [sixVertexMatrix_apply_diag _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      sixVertexMatrix_apply_swap _ _ _ (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply] at h1 h2
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨hdiag, hoff⟩; rw [hdiag, hoff, sixVertexMatrix_one]

/-- Unitarity of normalized six-vertex matrices under `b₁ * b₂ + c₁ * c₂ = 1` and
`b₁ * c₂ + c₁ * b₂ = 0`. -/
theorem sixVertexMatrix_unitarity {b₁ c₁ b₂ c₂ : K}
    (hdiag : b₁ * b₂ + c₁ * c₂ = 1) (hoff : b₁ * c₂ + c₁ * b₂ = 0) :
    sixVertexMatrix 1 b₁ c₁ * swapLeg (sixVertexMatrix 1 b₂ c₂) = 1 :=
  (sixVertexMatrix_unitarity_iff b₁ c₁ b₂ c₂).mpr ⟨hdiag, hoff⟩

private theorem mul_12_13_23_apply {N : ℕ}
    (M₁ M₂ M₃ : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed12 M₁ * embed13 M₂ * embed23 M₃) (a, b, c) (d, e, f) =
      ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ s₃ : Fin N,
        M₁ (a, b) (r₁, r₂) * M₂ (r₁, c) (d, s₃) * M₃ (r₂, s₃) (e, f) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_eq_single d]
  · have hinner : ∀ s₂ s₃ : Fin N,
        ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N,
          embed12 M₁ (a, b, c) (r₁, r₂, r₃) * embed13 M₂ (r₁, r₂, r₃) (d, s₂, s₃) *
            embed23 M₃ (d, s₂, s₃) (d, e, f) =
        ∑ r₁ : Fin N, M₁ (a, b) (r₁, s₂) * M₂ (r₁, c) (d, s₃) * M₃ (s₂, s₃) (e, f) := by
      intro s₂ s₃
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_eq_single s₂]
      · rw [Finset.sum_eq_single c]
        · simp [EllipticDynamicalRMatrix.embed12_apply, EllipticDynamicalRMatrix.embed13_apply,
            EllipticDynamicalRMatrix.embed23_apply]
        · intro r₃ _ hr₃; simp [EllipticDynamicalRMatrix.embed12_apply, hr₃.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r₂ _ hr₂
        exact Finset.sum_eq_zero fun r₃ _ ↦ by simp [EllipticDynamicalRMatrix.embed13_apply, hr₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc
      ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N,
          embed12 M₁ (a, b, c) (r₁, r₂, r₃) * embed13 M₂ (r₁, r₂, r₃) (d, s₂, s₃) *
            embed23 M₃ (d, s₂, s₃) (d, e, f)
        = ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ r₁ : Fin N,
            M₁ (a, b) (r₁, s₂) * M₂ (r₁, c) (d, s₃) * M₃ (s₂, s₃) (e, f) :=
          Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun s₃ _ ↦ hinner s₂ s₃
      _ = ∑ s₂ : Fin N, ∑ r₁ : Fin N, ∑ s₃ : Fin N,
            M₁ (a, b) (r₁, s₂) * M₂ (r₁, c) (d, s₃) * M₃ (s₂, s₃) (e, f) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ s₃ : Fin N,
            M₁ (a, b) (r₁, r₂) * M₂ (r₁, c) (d, s₃) * M₃ (r₂, s₃) (e, f) := Finset.sum_comm
  · intro s₁ _ hs₁
    refine Finset.sum_eq_zero fun s₂ _ ↦ Finset.sum_eq_zero fun s₃ _ ↦
      Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦
      Finset.sum_eq_zero fun r₃ _ ↦ by simp [EllipticDynamicalRMatrix.embed23_apply, hs₁]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_23_13_12_apply {N : ℕ}
    (M₁ M₂ M₃ : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed23 M₃ * embed13 M₂ * embed12 M₁) (a, b, c) (d, e, f) =
      ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ s₁ : Fin N,
        M₃ (b, c) (r₂, r₃) * M₂ (a, r₃) (s₁, f) * M₁ (s₁, r₂) (d, e) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ s₁ s₂ : Fin N,
      ∑ s₃ : Fin N, (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N,
          embed23 M₃ (a, b, c) (r₁, r₂, r₃) * embed13 M₂ (r₁, r₂, r₃) (s₁, s₂, s₃)) *
        embed12 M₁ (s₁, s₂, s₃) (d, e, f) =
      ∑ r₃ : Fin N, M₃ (b, c) (s₂, r₃) * M₂ (a, r₃) (s₁, f) * M₁ (s₁, s₂) (d, e) := by
    intro s₁ s₂
    rw [Finset.sum_eq_single f]
    · rw [Finset.sum_mul, Finset.sum_eq_single a]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_eq_single s₂]
        · refine Finset.sum_congr rfl fun r₃ _ ↦ ?_
          simp [EllipticDynamicalRMatrix.embed23_apply, EllipticDynamicalRMatrix.embed13_apply,
            EllipticDynamicalRMatrix.embed12_apply]
        · intro r₂ _ hr₂
          exact Finset.sum_eq_zero fun r₃ _ ↦ by simp [EllipticDynamicalRMatrix.embed13_apply, hr₂]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r₁ _ hr₁
        simp_rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun r₂ _ ↦ Finset.sum_eq_zero fun r₃ _ ↦ by
          simp [EllipticDynamicalRMatrix.embed23_apply, hr₁.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro s₃ _ hs₃; simp [EllipticDynamicalRMatrix.embed12_apply, hs₃]
    · intro h; exact (h (Finset.mem_univ _)).elim
  calc
    ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N,
        (∑ r₁ : Fin N, ∑ r₂ : Fin N, ∑ r₃ : Fin N,
          embed23 M₃ (a, b, c) (r₁, r₂, r₃) * embed13 M₂ (r₁, r₂, r₃) (s₁, s₂, s₃)) *
          embed12 M₁ (s₁, s₂, s₃) (d, e, f)
      = ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ r₃ : Fin N,
          M₃ (b, c) (s₂, r₃) * M₂ (a, r₃) (s₁, f) * M₁ (s₁, s₂) (d, e) :=
        Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ hinner s₁ s₂
    _ = ∑ r₂ : Fin N, ∑ s₁ : Fin N, ∑ r₃ : Fin N,
          M₃ (b, c) (r₂, r₃) * M₂ (a, r₃) (s₁, f) * M₁ (s₁, r₂) (d, e) := Finset.sum_comm
    _ = ∑ r₂ : Fin N, ∑ r₃ : Fin N, ∑ s₁ : Fin N,
          M₃ (b, c) (r₂, r₃) * M₂ (a, r₃) (s₁, f) * M₁ (s₁, r₂) (d, e) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Exact polynomial equivalence for the Yang--Baxter equation of three normalized six-vertex
matrices over an arbitrary commutative ring `K`. -/
theorem sixVertexMatrix_ybe_iff (b₁ c₁ b₂ c₂ b₃ c₃ : K) :
    embed12 (sixVertexMatrix 1 b₁ c₁) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed23 (sixVertexMatrix 1 b₃ c₃) =
      embed23 (sixVertexMatrix 1 b₃ c₃) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed12 (sixVertexMatrix 1 b₁ c₁) ↔
      c₃ * b₁ + b₃ * c₂ * c₁ = c₃ * b₂ ∧
        b₃ * c₁ + c₃ * c₂ * b₁ = b₂ * c₁ ∧
        c₃ * c₁ + b₃ * c₂ * b₁ = c₂ := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h (0, 1, 0)) (0, 0, 1)
    have h2 := congrFun (congrFun h (1, 0, 0)) (0, 1, 0)
    have h3 := congrFun (congrFun h (1, 0, 0)) (0, 0, 1)
    rw [mul_12_13_23_apply, mul_23_13_12_apply] at h1 h2 h3
    simp only [Fin.sum_univ_two, sixVertexMatrix_def, Matrix.of_apply] at h1 h2 h3
    norm_num at h1 h2 h3
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · rintro ⟨h1, h2, h3⟩
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    rw [mul_12_13_23_apply, mul_23_13_12_apply]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
      fin_cases f <;>
      simp only [Fin.sum_univ_two, sixVertexMatrix_def, Matrix.of_apply] <;>
      norm_num <;>
      (first
        | ring1
        | linear_combination h1
        | linear_combination -h1
        | linear_combination h2
        | linear_combination -h2
        | linear_combination h3
        | linear_combination -h3)

end RingWeights

section Anisotropy

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Baxter's anisotropy invariant matches between legs 1 and 2 whenever `c₃ ≠ 0`. -/
theorem sixVertexMatrix_anisotropy_12_of_ybe {b₁ c₁ b₂ c₂ b₃ c₃ : K}
    (hybe : embed12 (sixVertexMatrix 1 b₁ c₁) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed23 (sixVertexMatrix 1 b₃ c₃) =
      embed23 (sixVertexMatrix 1 b₃ c₃) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed12 (sixVertexMatrix 1 b₁ c₁))
    (hc3 : c₃ ≠ 0) :
    (1 + b₁ ^ 2 - c₁ ^ 2) * b₂ = (1 + b₂ ^ 2 - c₂ ^ 2) * b₁ := by
  obtain ⟨e1, e2, e3⟩ := (sixVertexMatrix_ybe_iff b₁ c₁ b₂ c₂ b₃ c₃).mp hybe
  have hmul : c₃ * ((1 + b₁ ^ 2 - c₁ ^ 2) * b₂ - (1 + b₂ ^ 2 - c₂ ^ 2) * b₁) = 0 := by
    linear_combination -(1 - b₁ * b₂) * e1 + c₂ * e2 - b₂ * c₁ * e3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc3)

/-- Baxter's anisotropy invariant matches between legs 2 and 3 whenever `c₁ ≠ 0`. -/
theorem sixVertexMatrix_anisotropy_23_of_ybe {b₁ c₁ b₂ c₂ b₃ c₃ : K}
    (hybe : embed12 (sixVertexMatrix 1 b₁ c₁) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed23 (sixVertexMatrix 1 b₃ c₃) =
      embed23 (sixVertexMatrix 1 b₃ c₃) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed12 (sixVertexMatrix 1 b₁ c₁))
    (hc1 : c₁ ≠ 0) :
    (1 + b₂ ^ 2 - c₂ ^ 2) * b₃ = (1 + b₃ ^ 2 - c₃ ^ 2) * b₂ := by
  obtain ⟨e1, e2, e3⟩ := (sixVertexMatrix_ybe_iff b₁ c₁ b₂ c₂ b₃ c₃).mp hybe
  have hmul : c₁ * ((1 + b₂ ^ 2 - c₂ ^ 2) * b₃ - (1 + b₃ ^ 2 - c₃ ^ 2) * b₂) = 0 := by
    linear_combination -c₂ * e1 + (1 - b₂ * b₃) * e2 + b₂ * c₃ * e3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1)

/-- Baxter's anisotropy invariant matches between legs 1 and 3 whenever `c₁ ≠ 0` and
`c₃ ≠ 0`. -/
theorem sixVertexMatrix_anisotropy_eq_of_ybe {b₁ c₁ b₂ c₂ b₃ c₃ : K}
    (hybe : embed12 (sixVertexMatrix 1 b₁ c₁) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed23 (sixVertexMatrix 1 b₃ c₃) =
      embed23 (sixVertexMatrix 1 b₃ c₃) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed12 (sixVertexMatrix 1 b₁ c₁))
    (hc1 : c₁ ≠ 0) (hc3 : c₃ ≠ 0) :
    (1 + b₁ ^ 2 - c₁ ^ 2) * b₃ = (1 + b₃ ^ 2 - c₃ ^ 2) * b₁ := by
  obtain ⟨e1, e2, e3⟩ := (sixVertexMatrix_ybe_iff b₁ c₁ b₂ c₂ b₃ c₃).mp hybe
  have hmul : c₁ * c₃ * ((1 + b₁ ^ 2 - c₁ ^ 2) * b₃ - (1 + b₃ ^ 2 - c₃ ^ 2) * b₁) = 0 := by
    linear_combination (b₁ * b₃ - 1) * c₁ * e1 - (b₁ * b₃ - 1) * c₃ * e2 +
      (c₃ ^ 2 * b₁ - b₃ * c₁ ^ 2) * e3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc1 hc3))

end Anisotropy

section FieldAnisotropy

variable {K : Type*} [Field K]

/-- Fractional form of Baxter's anisotropy invariant matching across `(1, 3)` over a field. -/
theorem sixVertexMatrix_anisotropy_div_eq_of_ybe {b₁ c₁ b₂ c₂ b₃ c₃ : K}
    (hybe : embed12 (sixVertexMatrix 1 b₁ c₁) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed23 (sixVertexMatrix 1 b₃ c₃) =
      embed23 (sixVertexMatrix 1 b₃ c₃) * embed13 (sixVertexMatrix 1 b₂ c₂) *
        embed12 (sixVertexMatrix 1 b₁ c₁))
    (hb1 : b₁ ≠ 0) (hb3 : b₃ ≠ 0) (hc1 : c₁ ≠ 0) (hc3 : c₃ ≠ 0) :
    (1 + b₁ ^ 2 - c₁ ^ 2) / b₁ = (1 + b₃ ^ 2 - c₃ ^ 2) / b₃ := by
  rw [div_eq_div_iff hb1 hb3]
  exact sixVertexMatrix_anisotropy_eq_of_ybe hybe hc1 hc3

end FieldAnisotropy

end GeneralSixVertex

/-! ### 2. Hyperbolic and trigonometric XXZ $R$-matrices over $\mathbb{C}$ -/

section XXZRMatrix

/-- Hyperbolic XXZ $R$-matrix with crossing parameter $u$ and spectral parameter $\lambda$:
$a = 1$, $b = \sinh(\lambda)/\sinh(\lambda + i u)$, $c = i\sin(u)/\sinh(\lambda + i u)$. -/
noncomputable def xxzRMatrix (u lam : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  sixVertexMatrix 1 (Complex.sinh lam / Complex.sinh (lam + Complex.I * u))
    (Complex.I * Complex.sin u / Complex.sinh (lam + Complex.I * u))

/-- Definitional unfolding of `xxzRMatrix`. -/
theorem xxzRMatrix_def (u lam : ℂ) :
    xxzRMatrix u lam =
      sixVertexMatrix 1 (Complex.sinh lam / Complex.sinh (lam + Complex.I * u))
        (Complex.I * Complex.sin u / Complex.sinh (lam + Complex.I * u)) := by rfl

/-- Equal-spin diagonal entries `(i, i), (i, i)` of `xxzRMatrix u lam` equal `1`. -/
@[simp, grind =]
theorem xxzRMatrix_apply_same (u lam : ℂ) (i : Fin 2) :
    xxzRMatrix u lam (i, i) (i, i) = 1 := by
  simp [xxzRMatrix_def]

/-- Opposite-spin diagonal entries `(i, j), (i, j)` (`i ≠ j`) of `xxzRMatrix u lam`. -/
@[simp, grind =]
theorem xxzRMatrix_apply_diag (u lam : ℂ) {i j : Fin 2} (hij : i ≠ j) :
    xxzRMatrix u lam (i, j) (i, j) =
      Complex.sinh lam / Complex.sinh (lam + Complex.I * u) := by
  simp [xxzRMatrix_def, hij]

/-- Opposite-spin swap entries `(i, j), (j, i)` (`i ≠ j`) of `xxzRMatrix u lam`. -/
@[simp, grind =]
theorem xxzRMatrix_apply_swap (u lam : ℂ) {i j : Fin 2} (hij : i ≠ j) :
    xxzRMatrix u lam (i, j) (j, i) =
      Complex.I * Complex.sin u / Complex.sinh (lam + Complex.I * u) := by
  simp [xxzRMatrix_def, hij]

/-- Trigonometric XXZ $R$-matrix obtained by imaginary Wick rotation $(u, \lambda) \mapsto
(i u, i \lambda)$. -/
noncomputable def xxzTrigRMatrix (u lam : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  xxzRMatrix (Complex.I * u) (Complex.I * lam)

/-- Definitional unfolding of `xxzTrigRMatrix`. -/
theorem xxzTrigRMatrix_def (u lam : ℂ) :
    xxzTrigRMatrix u lam = xxzRMatrix (Complex.I * u) (Complex.I * lam) := by rfl

private theorem sinh_I_mul (z : ℂ) :
    Complex.sinh (Complex.I * z) = Complex.I * Complex.sin z := by
  rw [mul_comm, Complex.sinh_mul_I, mul_comm]

private theorem cosh_I_mul (z : ℂ) : Complex.cosh (Complex.I * z) = Complex.cos z := by
  rw [mul_comm, Complex.cosh_mul_I]

private theorem sin_I_mul (z : ℂ) :
    Complex.sin (Complex.I * z) = Complex.I * Complex.sinh z := by
  rw [mul_comm, Complex.sin_mul_I, mul_comm]

private theorem complex_sinh_eq_exp (z : ℂ) :
    Complex.sinh z = (Complex.exp z - (Complex.exp z)⁻¹) / 2 := by
  rw [← Complex.exp_neg, ← Complex.two_sinh]; ring

private theorem complex_cosh_eq_exp (z : ℂ) :
    Complex.cosh z = (Complex.exp z + (Complex.exp z)⁻¹) / 2 := by
  rw [← Complex.exp_neg, ← Complex.two_cosh]; ring

/-- Explicit trigonometric/hyperbolic entry formula for `xxzTrigRMatrix`. -/
theorem xxzTrigRMatrix_entries (u lam : ℂ) :
    xxzTrigRMatrix u lam =
      sixVertexMatrix 1 (Complex.sin lam / Complex.sin (lam + Complex.I * u))
        (Complex.I * Complex.sinh u / Complex.sin (lam + Complex.I * u)) := by
  rw [xxzTrigRMatrix_def, xxzRMatrix_def]
  have hden :
      Complex.I * lam + Complex.I * (Complex.I * u) = Complex.I * (lam + Complex.I * u) := by
    ring
  rw [hden, sinh_I_mul, sinh_I_mul, sin_I_mul]
  congr 1
  · by_cases hs : Complex.sin (lam + Complex.I * u) = 0 <;>
      simp [hs, mul_div_mul_left _ _ Complex.I_ne_zero]
  · by_cases hs : Complex.sin (lam + Complex.I * u) = 0
    · simp [hs]
    · field_simp [Complex.I_ne_zero, hs]

/-- Equal-spin diagonal entries `(i, i), (i, i)` of `xxzTrigRMatrix u lam` equal `1`. -/
@[simp, grind =]
theorem xxzTrigRMatrix_apply_same (u lam : ℂ) (i : Fin 2) :
    xxzTrigRMatrix u lam (i, i) (i, i) = 1 := by
  simp [xxzTrigRMatrix_entries]

/-- Opposite-spin diagonal entries `(i, j), (i, j)` (`i ≠ j`) of `xxzTrigRMatrix u lam`. -/
@[simp, grind =]
theorem xxzTrigRMatrix_apply_diag (u lam : ℂ) {i j : Fin 2} (hij : i ≠ j) :
    xxzTrigRMatrix u lam (i, j) (i, j) =
      Complex.sin lam / Complex.sin (lam + Complex.I * u) := by
  simp [xxzTrigRMatrix_entries, hij]

/-- Opposite-spin swap entries `(i, j), (j, i)` (`i ≠ j`) of `xxzTrigRMatrix u lam`. -/
@[simp, grind =]
theorem xxzTrigRMatrix_apply_swap (u lam : ℂ) {i j : Fin 2} (hij : i ≠ j) :
    xxzTrigRMatrix u lam (i, j) (j, i) =
      Complex.I * Complex.sinh u / Complex.sin (lam + Complex.I * u) := by
  simp [xxzTrigRMatrix_entries, hij]

/-- Regularity at $\lambda = 0$: `xxzRMatrix u 0 = flipMatrix 2` whenever $\sin u \neq 0$. -/
theorem xxzRMatrix_zero {u : ℂ} (hu : Complex.sin u ≠ 0) :
    xxzRMatrix u 0 = flipMatrix 2 := by
  rw [xxzRMatrix_def, Complex.sinh_zero, zero_div, zero_add, sinh_I_mul,
    div_self (mul_ne_zero Complex.I_ne_zero hu), sixVertexMatrix_regular 1 1 rfl, one_smul]

/-- Regularity of `xxzTrigRMatrix` at $\lambda = 0$: `xxzTrigRMatrix u 0 = flipMatrix 2` whenever
$\sinh u \neq 0$. -/
theorem xxzTrigRMatrix_zero {u : ℂ} (hu : Complex.sinh u ≠ 0) :
    xxzTrigRMatrix u 0 = flipMatrix 2 := by
  rw [xxzTrigRMatrix_entries, Complex.sin_zero, zero_div, zero_add, sin_I_mul,
    div_self (mul_ne_zero Complex.I_ne_zero hu), sixVertexMatrix_regular 1 1 rfl, one_smul]

private theorem sinh_add_mul_sinh_neg_add (v lam : ℂ) :
    Complex.sinh (lam + v) * Complex.sinh (-lam + v) =
      Complex.sinh v ^ 2 - Complex.sinh lam ^ 2 := by
  simp only [complex_sinh_eq_exp, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, mul_inv]
  field_simp [Complex.exp_ne_zero]
  ring

/-- Unitarity of the hyperbolic XXZ $R$-matrix. -/
theorem xxzRMatrix_unitarity {u lam : ℂ}
    (h1 : Complex.sinh (lam + Complex.I * u) ≠ 0)
    (h2 : Complex.sinh (-lam + Complex.I * u) ≠ 0) :
    xxzRMatrix u lam * swapLeg (xxzRMatrix u (-lam)) = 1 := by
  rw [xxzRMatrix_def, xxzRMatrix_def]
  apply sixVertexMatrix_unitarity
  · rw [Complex.sinh_neg, ← sinh_I_mul u]
    have hprod := sinh_add_mul_sinh_neg_add (Complex.I * u) lam
    field_simp [h1, h2]
    linear_combination -hprod
  · rw [Complex.sinh_neg]; field_simp [h1, h2]; ring

/-- Unitarity of the trigonometric XXZ $R$-matrix. -/
theorem xxzTrigRMatrix_unitarity {u lam : ℂ}
    (h1 : Complex.sin (lam + Complex.I * u) ≠ 0)
    (h2 : Complex.sin (-lam + Complex.I * u) ≠ 0) :
    xxzTrigRMatrix u lam * swapLeg (xxzTrigRMatrix u (-lam)) = 1 := by
  rw [xxzTrigRMatrix_def, xxzTrigRMatrix_def, mul_neg Complex.I lam]
  apply xxzRMatrix_unitarity
  · rw [show Complex.I * lam + Complex.I * (Complex.I * u) =
      Complex.I * (lam + Complex.I * u) by ring, sinh_I_mul]
    exact mul_ne_zero Complex.I_ne_zero h1
  · rw [show -(Complex.I * lam) + Complex.I * (Complex.I * u) =
      Complex.I * (-lam + Complex.I * u) by ring, sinh_I_mul]
    exact mul_ne_zero Complex.I_ne_zero h2

private theorem sinh_diff_mul_sinh_add_add_sinh (v lam mu : ℂ) :
    Complex.sinh (lam - mu) * Complex.sinh (lam + v) + Complex.sinh v * Complex.sinh mu =
      Complex.sinh lam * Complex.sinh (lam - mu + v) := by
  simp only [complex_sinh_eq_exp, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, mul_inv]
  field_simp [Complex.exp_ne_zero]
  ring

private theorem sinh_add_mul_sinh_add_sub_mul_sinh (v lam mu : ℂ) :
    Complex.sinh v * Complex.sinh (lam + v) + Complex.sinh mu * Complex.sinh (lam - mu) =
      Complex.sinh (lam - mu + v) * Complex.sinh (mu + v) := by
  simp only [complex_sinh_eq_exp, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, mul_inv]
  field_simp [Complex.exp_ne_zero]
  ring

/-- Yang--Baxter equation for the hyperbolic XXZ $R$-matrix. -/
theorem xxzRMatrix_ybe {u lam mu : ℂ}
    (h12 : Complex.sinh (lam - mu + Complex.I * u) ≠ 0)
    (h13 : Complex.sinh (lam + Complex.I * u) ≠ 0)
    (h23 : Complex.sinh (mu + Complex.I * u) ≠ 0) :
    embed12 (xxzRMatrix u (lam - mu)) * embed13 (xxzRMatrix u lam) *
        embed23 (xxzRMatrix u mu) =
      embed23 (xxzRMatrix u mu) * embed13 (xxzRMatrix u lam) *
        embed12 (xxzRMatrix u (lam - mu)) := by
  rw [xxzRMatrix_def, xxzRMatrix_def, xxzRMatrix_def, ← sinh_I_mul u, sixVertexMatrix_ybe_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h := sinh_diff_mul_sinh_add_add_sinh (Complex.I * u) lam mu
    field_simp [h12, h13, h23]; linear_combination Complex.sinh (Complex.I * u) * h
  · have h := sinh_diff_mul_sinh_add_add_sinh (Complex.I * u) lam (lam - mu)
    rw [sub_sub_cancel] at h
    field_simp [h12, h13, h23]; linear_combination Complex.sinh (Complex.I * u) * h
  · have h := sinh_add_mul_sinh_add_sub_mul_sinh (Complex.I * u) lam mu
    field_simp [h12, h13, h23]; linear_combination Complex.sinh (Complex.I * u) * h

/-- Yang--Baxter equation for the trigonometric XXZ $R$-matrix. -/
theorem xxzTrigRMatrix_ybe {u lam mu : ℂ}
    (h12 : Complex.sin (lam - mu + Complex.I * u) ≠ 0)
    (h13 : Complex.sin (lam + Complex.I * u) ≠ 0)
    (h23 : Complex.sin (mu + Complex.I * u) ≠ 0) :
    embed12 (xxzTrigRMatrix u (lam - mu)) * embed13 (xxzTrigRMatrix u lam) *
        embed23 (xxzTrigRMatrix u mu) =
      embed23 (xxzTrigRMatrix u mu) * embed13 (xxzTrigRMatrix u lam) *
        embed12 (xxzTrigRMatrix u (lam - mu)) := by
  simp only [xxzTrigRMatrix_def, mul_sub]
  apply xxzRMatrix_ybe
  · rw [show Complex.I * lam - Complex.I * mu + Complex.I * (Complex.I * u) =
      Complex.I * (lam - mu + Complex.I * u) by ring, sinh_I_mul]
    exact mul_ne_zero Complex.I_ne_zero h12
  · rw [show Complex.I * lam + Complex.I * (Complex.I * u) =
      Complex.I * (lam + Complex.I * u) by ring, sinh_I_mul]
    exact mul_ne_zero Complex.I_ne_zero h13
  · rw [show Complex.I * mu + Complex.I * (Complex.I * u) =
      Complex.I * (mu + Complex.I * u) by ring, sinh_I_mul]
    exact mul_ne_zero Complex.I_ne_zero h23

/-- Baxter's anisotropy invariant of `xxzRMatrix u lam` equals `Complex.cos u`. -/
theorem xxzRMatrix_anisotropy {u lam : ℂ}
    (hlam : Complex.sinh lam ≠ 0) (hden : Complex.sinh (lam + Complex.I * u) ≠ 0) :
    (1 + (Complex.sinh lam / Complex.sinh (lam + Complex.I * u)) ^ 2 -
        (Complex.I * Complex.sin u / Complex.sinh (lam + Complex.I * u)) ^ 2) /
      (2 * (Complex.sinh lam / Complex.sinh (lam + Complex.I * u))) = Complex.cos u := by
  rw [← sinh_I_mul u, ← cosh_I_mul u]
  have hid : Complex.sinh (lam + Complex.I * u) ^ 2 + Complex.sinh lam ^ 2 -
        Complex.sinh (Complex.I * u) ^ 2 =
      2 * Complex.sinh lam * Complex.cosh (Complex.I * u) * Complex.sinh (lam + Complex.I * u) := by
    simp only [complex_sinh_eq_exp, complex_cosh_eq_exp, Complex.exp_add, mul_inv]
    field_simp [Complex.exp_ne_zero]
    ring
  field_simp [hlam, hden]; linear_combination hid

/-- If three hyperbolic XXZ $R$-matrices satisfy the Yang--Baxter equation away from zeros of
$\sinh \lambda_i$, $\sin u_1$, $\sin u_3$, and the denominators, then
$\cos u_1 = \cos u_2 = \cos u_3$. -/
theorem xxzRMatrix_ybe_forces_cos_eq {u₁ u₂ u₃ lam₁ lam₂ lam₃ : ℂ}
    (hybe : embed12 (xxzRMatrix u₁ lam₁) * embed13 (xxzRMatrix u₂ lam₂) *
        embed23 (xxzRMatrix u₃ lam₃) =
      embed23 (xxzRMatrix u₃ lam₃) * embed13 (xxzRMatrix u₂ lam₂) *
        embed12 (xxzRMatrix u₁ lam₁))
    (hlam₁ : Complex.sinh lam₁ ≠ 0) (hlam₂ : Complex.sinh lam₂ ≠ 0)
    (hlam₃ : Complex.sinh lam₃ ≠ 0)
    (hu₁ : Complex.sin u₁ ≠ 0) (hu₃ : Complex.sin u₃ ≠ 0)
    (hd₁ : Complex.sinh (lam₁ + Complex.I * u₁) ≠ 0)
    (hd₂ : Complex.sinh (lam₂ + Complex.I * u₂) ≠ 0)
    (hd₃ : Complex.sinh (lam₃ + Complex.I * u₃) ≠ 0) :
    Complex.cos u₁ = Complex.cos u₂ ∧ Complex.cos u₂ = Complex.cos u₃ := by
  simp only [xxzRMatrix_def] at hybe
  have hb₁ := div_ne_zero hlam₁ hd₁
  have hb₂ := div_ne_zero hlam₂ hd₂
  have hb₃ := div_ne_zero hlam₃ hd₃
  have hc₁ := div_ne_zero (mul_ne_zero Complex.I_ne_zero hu₁) hd₁
  have hc₃ := div_ne_zero (mul_ne_zero Complex.I_ne_zero hu₃) hd₃
  have h12 := sixVertexMatrix_anisotropy_12_of_ybe hybe hc₃
  have h23 := sixVertexMatrix_anisotropy_23_of_ybe hybe hc₁
  have hdiv12 : (1 + (Complex.sinh lam₁ / Complex.sinh (lam₁ + Complex.I * u₁)) ^ 2 -
        (Complex.I * Complex.sin u₁ / Complex.sinh (lam₁ + Complex.I * u₁)) ^ 2) /
      (2 * (Complex.sinh lam₁ / Complex.sinh (lam₁ + Complex.I * u₁))) =
      (1 + (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2 -
        (Complex.I * Complex.sin u₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2) /
      (2 * (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂))) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hb₁) (mul_ne_zero two_ne_zero hb₂)]
    linear_combination 2 * h12
  have hdiv23 : (1 + (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2 -
        (Complex.I * Complex.sin u₂ / Complex.sinh (lam₂ + Complex.I * u₂)) ^ 2) /
      (2 * (Complex.sinh lam₂ / Complex.sinh (lam₂ + Complex.I * u₂))) =
      (1 + (Complex.sinh lam₃ / Complex.sinh (lam₃ + Complex.I * u₃)) ^ 2 -
        (Complex.I * Complex.sin u₃ / Complex.sinh (lam₃ + Complex.I * u₃)) ^ 2) /
      (2 * (Complex.sinh lam₃ / Complex.sinh (lam₃ + Complex.I * u₃))) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hb₂) (mul_ne_zero two_ne_zero hb₃)]
    linear_combination 2 * h23
  exact ⟨(xxzRMatrix_anisotropy hlam₁ hd₁).symm.trans
      (hdiv12.trans (xxzRMatrix_anisotropy hlam₂ hd₂)),
    (xxzRMatrix_anisotropy hlam₂ hd₂).symm.trans
      (hdiv23.trans (xxzRMatrix_anisotropy hlam₃ hd₃))⟩

/-- For real spectral parameters $\lambda_1, \lambda_2, \lambda_3 \in \mathbb{R}$ and common
crossing parameter $u$ with $\sin u \neq 0$, the hyperbolic XXZ Yang--Baxter equation forces
$\lambda_3 = \lambda_2 - \lambda_1$. -/
theorem xxzRMatrix_ybe_forces_difference_real {u : ℂ} {lam₁ lam₂ lam₃ : ℝ}
    (hu : Complex.sin u ≠ 0)
    (h1 : Complex.sinh ((lam₁ : ℂ) + Complex.I * u) ≠ 0)
    (h2 : Complex.sinh ((lam₂ : ℂ) + Complex.I * u) ≠ 0)
    (h3 : Complex.sinh ((lam₃ : ℂ) + Complex.I * u) ≠ 0)
    (hybe : embed12 (xxzRMatrix u lam₁) * embed13 (xxzRMatrix u lam₂) *
        embed23 (xxzRMatrix u lam₃) =
      embed23 (xxzRMatrix u lam₃) * embed13 (xxzRMatrix u lam₂) *
        embed12 (xxzRMatrix u lam₁)) :
    lam₃ = lam₂ - lam₁ := by
  rw [xxzRMatrix_def, xxzRMatrix_def, xxzRMatrix_def, sixVertexMatrix_ybe_iff] at hybe
  have he1 := hybe.1
  field_simp [h1, h2, h3] at he1
  have hdiff := sinh_diff_mul_sinh_add_add_sinh (Complex.I * u) lam₂ (lam₂ - lam₁)
  rw [sub_sub_cancel, sinh_I_mul] at hdiff
  have hprod : Complex.I * Complex.sin u *
      (Complex.sinh (lam₃ : ℂ) - Complex.sinh ((lam₂ - lam₁ : ℝ) : ℂ)) = 0 := by
    rw [Complex.ofReal_sub]
    linear_combination he1 - hdiff
  have hsinh : Complex.sinh (lam₃ : ℂ) = Complex.sinh ((lam₂ - lam₁ : ℝ) : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero Complex.I_ne_zero hu))
  rw [← Complex.ofReal_sinh, ← Complex.ofReal_sinh, Complex.ofReal_inj] at hsinh
  exact Real.sinh_injective hsinh

private theorem sin_ofReal_add_I_mul_ofReal_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    Complex.sin ((x : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
  intro h
  have hs : Complex.sin ((x : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    rwa [mul_comm (y : ℂ) Complex.I]
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh] at hs
  have hre := congrArg Complex.re hs
  have him := congrArg Complex.im hs
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  have hsinh_ne : Real.sinh y ≠ 0 :=
    fun hz ↦ hy (Real.sinh_injective (hz.trans Real.sinh_zero.symm))
  have hsin : Real.sin x = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (Real.cosh_pos y).ne'
  have hcos : Real.cos x = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hsinh_ne
  have hsq := Real.sin_sq_add_cos_sq x
  rw [hsin, hcos] at hsq; norm_num at hsq

private theorem sin_mul_sin_sub_sin_add_mul_I (u lam₁ lam₃ : ℂ) :
    Complex.sin lam₁ * Complex.sin lam₃ -
        Complex.sin (lam₁ + Complex.I * u) * Complex.sin (lam₃ + Complex.I * u) =
      -(Complex.I * Complex.sinh u * Complex.sin (lam₁ + lam₃ + Complex.I * u)) := by
  have h := sinh_add_mul_sinh_add_sub_mul_sinh (-u) (Complex.I * (lam₁ + lam₃)) (Complex.I * lam₃)
  rw [show Complex.I * (lam₁ + lam₃) - Complex.I * lam₃ = Complex.I * lam₁ by ring,
    show Complex.I * lam₁ + -u = Complex.I * (lam₁ + Complex.I * u) by
      linear_combination -u * Complex.I_sq,
    show Complex.I * lam₃ + -u = Complex.I * (lam₃ + Complex.I * u) by
      linear_combination -u * Complex.I_sq,
    show Complex.I * (lam₁ + lam₃) + -u = Complex.I * (lam₁ + lam₃ + Complex.I * u) by
      linear_combination -u * Complex.I_sq,
    Complex.sinh_neg, sinh_I_mul, sinh_I_mul, sinh_I_mul, sinh_I_mul, sinh_I_mul] at h
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -h +
    (Complex.sin lam₁ * Complex.sin lam₃ -
      Complex.sin (lam₁ + Complex.I * u) * Complex.sin (lam₃ + Complex.I * u)) * hI

/-- For real spectral parameters $\lambda_1, \lambda_2, \lambda_3 \in \mathbb{R}$ and real
nonzero crossing parameter $\bar u \neq 0$, the trigonometric XXZ Yang--Baxter equation forces
$\exp(i \lambda_3) = \exp(i (\lambda_2 - \lambda_1))$. -/
theorem xxzTrigRMatrix_ybe_forces_difference_real {uBar lam₁ lam₂ lam₃ : ℝ} (hu : uBar ≠ 0)
    (hybe : embed12 (xxzTrigRMatrix uBar lam₁) * embed13 (xxzTrigRMatrix uBar lam₂) *
        embed23 (xxzTrigRMatrix uBar lam₃) =
      embed23 (xxzTrigRMatrix uBar lam₃) * embed13 (xxzTrigRMatrix uBar lam₂) *
        embed12 (xxzTrigRMatrix uBar lam₁)) :
    Complex.exp (Complex.I * (lam₃ : ℂ)) =
      Complex.exp (Complex.I * ((lam₂ - lam₁ : ℝ) : ℂ)) := by
  rw [xxzTrigRMatrix_entries, xxzTrigRMatrix_entries, xxzTrigRMatrix_entries,
    sixVertexMatrix_ybe_iff] at hybe
  have h1 := sin_ofReal_add_I_mul_ofReal_ne_zero (x := lam₁) hu
  have h2 := sin_ofReal_add_I_mul_ofReal_ne_zero (x := lam₂) hu
  have h3 := sin_ofReal_add_I_mul_ofReal_ne_zero (x := lam₃) hu
  have he3 := hybe.2.2
  field_simp [h1, h2, h3] at he3
  have hsin_id := sin_mul_sin_sub_sin_add_mul_I (uBar : ℂ) (lam₁ : ℂ) (lam₃ : ℂ)
  have hsinh_ne : Real.sinh uBar ≠ 0 :=
    fun hz ↦ hu (Real.sinh_injective (hz.trans Real.sinh_zero.symm))
  have hc_sinh_ne : Complex.sinh (uBar : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]; exact Complex.ofReal_ne_zero.mpr hsinh_ne
  have hprod : Complex.sinh (uBar : ℂ) * (Complex.I * Complex.sinh (uBar : ℂ) *
      (Complex.sin ((lam₂ : ℂ) + Complex.I * (uBar : ℂ)) -
        Complex.sin (((lam₁ + lam₃ : ℝ) : ℂ) + Complex.I * (uBar : ℂ)))) = 0 := by
    rw [Complex.ofReal_add]
    linear_combination he3 - Complex.sinh (uBar : ℂ) * hsin_id
  have hsin_eq : Complex.sin ((lam₂ : ℂ) + Complex.I * (uBar : ℂ)) =
      Complex.sin (((lam₁ + lam₃ : ℝ) : ℂ) + Complex.I * (uBar : ℂ)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hc_sinh_ne)).resolve_left
      (mul_ne_zero Complex.I_ne_zero hc_sinh_ne))
  rw [show (lam₂ : ℂ) + Complex.I * (uBar : ℂ) = (lam₂ : ℂ) + (uBar : ℂ) * Complex.I by ring,
    show ((lam₁ + lam₃ : ℝ) : ℂ) + Complex.I * (uBar : ℂ) =
      ((lam₁ + lam₃ : ℝ) : ℂ) + (uBar : ℂ) * Complex.I by ring,
    Complex.sin_add_mul_I, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    at hsin_eq
  have hre := congrArg Complex.re hsin_eq
  have him := congrArg Complex.im hsin_eq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im] at hre him
  have hsin_real : Real.sin lam₂ = Real.sin (lam₁ + lam₃) :=
    mul_right_cancel₀ (Real.cosh_pos uBar).ne' (by linarith)
  have hcos_real : Real.cos lam₂ = Real.cos (lam₁ + lam₃) :=
    mul_right_cancel₀ hsinh_ne (by linarith)
  have hexp_eq : Complex.exp (Complex.I * (lam₂ : ℂ)) =
      Complex.exp (Complex.I * ((lam₁ + lam₃ : ℝ) : ℂ)) := by
    rw [mul_comm Complex.I (lam₂ : ℂ), mul_comm Complex.I ((lam₁ + lam₃ : ℝ) : ℂ),
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin_real, hcos_real]
  rw [Complex.ofReal_add, mul_add, Complex.exp_add] at hexp_eq
  have hres := congrArg (· * Complex.exp (-(Complex.I * (lam₁ : ℂ)))) hexp_eq
  rw [← Complex.exp_add, show Complex.I * (lam₂ : ℂ) + -(Complex.I * (lam₁ : ℂ)) =
      Complex.I * ((lam₂ - lam₁ : ℝ) : ℂ) by push_cast; ring,
    mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hres
  exact hres.symm

end XXZRMatrix

/-! ### 3. Spin-$1/2$ $U_q(\mathfrak{sl}_2)$ Baxterization bridge -/

section Baxterization

open TauCeti (IsGenericQuantumParameter UqSl2)
open TauCeti.BialgebraModule (Tensor tmul tensorEquiv)
open TauCeti.UqSl2 (LadderModule)
open PaperLib.UqSl2 (fundamentalCheckRMatrix ladderBraiding)

local notation "L⁺[" q ", " m "]" => LadderModule q m 1
local notation "T⁺[" q ", " m ", " n "]" => Tensor ℂ (UqSl2 q) L⁺[q, m] L⁺[q, n]

/-- Standard spin-$1/2$ basis $\{v_0 \otimes v_0, v_0 \otimes v_1, v_1 \otimes v_0,
v_1 \otimes v_1\}$ of $L_1^+ \otimes L_1^+$. -/
noncomputable def spinHalfBasis (q : ℂ) [Fact (q ≠ 0)] :
    Module.Basis (Fin 2 × Fin 2) ℂ T⁺[q, 1, 1] :=
  ((LadderModule.basis q 1 1).tensorProduct (LadderModule.basis q 1 1)).map
    (tensorEquiv ℂ (UqSl2 q) L⁺[q, 1] L⁺[q, 1]).symm

/-- Action of `spinHalfBasis q` on `(i, j) : Fin 2 × Fin 2`. -/
@[simp, grind =]
theorem spinHalfBasis_apply (q : ℂ) [Fact (q ≠ 0)] (i j : Fin 2) :
    spinHalfBasis q (i, j) =
      tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 i) (LadderModule.vec q 1 1 j) := by
  simp [spinHalfBasis, Module.Basis.tensorProduct_apply, ← LadderModule.vec_coe]

/-- Canonical linear equivalence `T⁺[q, 1, 1] ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ)` induced by
`spinHalfBasis q`. -/
noncomputable def spinHalfEquiv (q : ℂ) [Fact (q ≠ 0)] :
    T⁺[q, 1, 1] ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
  (spinHalfBasis q).equivFun

/-- Coordinate functional extracting the `(a, b)` spin-$1/2$ component from `T⁺[q, 1, 1]`. -/
noncomputable def spinHalfTensorCoord (q : ℂ) [Fact (q ≠ 0)] (a b : Fin 2) :
    T⁺[q, 1, 1] →ₗ[ℂ] ℂ :=
  (LinearMap.proj (a, b)).comp (spinHalfEquiv q).toLinearMap

/-- Evaluation of `spinHalfTensorCoord` on a pure tensor of ladder vectors. -/
@[simp, grind =]
theorem spinHalfTensorCoord_tmul_vec (q : ℂ) [Fact (q ≠ 0)] (a b : Fin 2) (u v : ℤ) :
    spinHalfTensorCoord q a b
        (tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 u) (LadderModule.vec q 1 1 v)) =
      (if (a : ℤ) = u then 1 else 0) * (if (b : ℤ) = v then 1 else 0) := by
  simp [spinHalfTensorCoord, spinHalfEquiv, spinHalfBasis,
    Module.Basis.tensorProduct_repr_tmul_apply, LadderModule.basis_repr_vec, mul_comm]

/-- Evaluation of `spinHalfEquiv` on a pure tensor of ladder vectors. -/
@[simp, grind =]
theorem spinHalfEquiv_tmul_vec (q : ℂ) [Fact (q ≠ 0)] (i j : Fin 2) :
    spinHalfEquiv q (tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 i) (LadderModule.vec q 1 1 j)) =
      Pi.single (i, j) (1 : ℂ) := by
  ext ⟨a, b⟩
  change spinHalfTensorCoord q a b _ = _
  rw [spinHalfTensorCoord_tmul_vec]
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst ha; subst hb; simp
  · subst ha
    have hb' : (b : ℤ) ≠ j := fun h ↦ hb (Fin.ext (Int.ofNat.inj h))
    simp [hb, hb']
  · subst hb
    have ha' : (a : ℤ) ≠ i := fun h ↦ ha (Fin.ext (Int.ofNat.inj h))
    simp [ha, ha']
  · have ha' : (a : ℤ) ≠ i := fun h ↦ ha (Fin.ext (Int.ofNat.inj h))
    have hb' : (b : ℤ) ≠ j := fun h ↦ hb (Fin.ext (Int.ofNat.inj h))
    simp [ha, hb, ha', hb', Prod.ext_iff]

private theorem spinHalfBasis_repr_eq_coord (q : ℂ) [Fact (q ≠ 0)] (w : T⁺[q, 1, 1])
    (p : Fin 2 × Fin 2) :
    (spinHalfBasis q).repr w p = spinHalfTensorCoord q p.1 p.2 w := by
  simp [spinHalfTensorCoord, spinHalfEquiv]

/-- Inverse fundamental Jimbo--Drinfeld $R$-matrix $\check{R}_1^{-1} = s^{-1} c_{1,1}(s)^{-1}$ on
$L_1^+ \otimes L_1^+$. -/
noncomputable def fundamentalCheckRMatrixInv (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    Module.End (UqSl2 q) T⁺[q, 1, 1] :=
  s⁻¹ • (ladderBraiding hq hs 1 1).symm.toLinearMap

/-- Definitional unfolding of `fundamentalCheckRMatrixInv`. -/
theorem fundamentalCheckRMatrixInv_def (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrixInv q hq hs = s⁻¹ • (ladderBraiding hq hs 1 1).symm.toLinearMap := by rfl

private theorem s_ne_zero {q s : ℂ} (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    s ≠ 0 := by
  rintro rfl; exact hq.ne_zero (by simpa using hs.symm)

/-- Right inverse relation $\check{R}_1 \check{R}_1^{-1} = \mathrm{id}$. -/
theorem fundamentalCheckRMatrix_mul_inv (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrix hq hs * fundamentalCheckRMatrixInv q hq hs = 1 := by
  apply LinearMap.ext; intro z
  rw [mul_apply_eq_comp, PaperLib.UqSl2.fundamentalCheckRMatrix_apply,
    fundamentalCheckRMatrixInv_def, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    PaperLib.UqSl2.ladderBraiding_apply, map_smul, ← PaperLib.UqSl2.ladderBraiding_apply hq hs,
    LinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ (s_ne_zero hq hs), one_smul,
    one_apply_eq_self]

/-- Left inverse relation $\check{R}_1^{-1} \check{R}_1 = \mathrm{id}$. -/
theorem fundamentalCheckRMatrixInv_mul (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrixInv q hq hs * fundamentalCheckRMatrix hq hs = 1 := by
  apply LinearMap.ext; intro z
  rw [mul_apply_eq_comp, fundamentalCheckRMatrixInv_def, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, PaperLib.UqSl2.fundamentalCheckRMatrix_apply,
    PaperLib.UqSl2.ladderBraiding_symm_apply, map_smul,
    ← PaperLib.UqSl2.ladderBraiding_symm_apply hq hs, LinearEquiv.symm_apply_apply, smul_smul,
    inv_mul_cancel₀ (s_ne_zero hq hs), one_smul, one_apply_eq_self]

/-- Hecke inverse identity $\check{R}_1^{-1} = \check{R}_1 - (q - q^{-1}) \cdot \mathrm{id}$. -/
theorem fundamentalCheckRMatrixInv_eq_sub (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrixInv q hq hs = fundamentalCheckRMatrix hq hs - (q - q⁻¹) • 1 := by
  set R := fundamentalCheckRMatrix hq hs
  have hecke := PaperLib.UqSl2.fundamentalCheckRMatrix_hecke hq hs
  have h1 : R * (R - (q - q⁻¹) • 1) = 1 := by
    have hmul : (R - q • 1) * (R + q⁻¹ • 1) = R * R - (q - q⁻¹) • R - 1 := by
      rw [sub_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, one_mul, mul_one, smul_smul, mul_inv_cancel₀ hq.ne_zero, one_smul,
        sub_smul]
      abel
    rw [hmul, sub_eq_zero] at hecke
    calc
      R * (R - (q - q⁻¹) • 1) = R * R - (q - q⁻¹) • R := by
        rw [mul_sub, mul_smul_comm, mul_one]
      _ = 1 := hecke
  calc
    fundamentalCheckRMatrixInv q hq hs
      = fundamentalCheckRMatrixInv q hq hs * (R * (R - (q - q⁻¹) • 1)) := by rw [h1, mul_one]
    _ = (fundamentalCheckRMatrixInv q hq hs * R) * (R - (q - q⁻¹) • 1) := (mul_assoc _ _ _).symm
    _ = R - (q - q⁻¹) • 1 := by rw [fundamentalCheckRMatrixInv_mul q hq hs, one_mul]

/-- Baxterized operator $z \check{R}_1 - z^{-1} \check{R}_1^{-1}$ as a $U_q(\mathfrak{sl}_2)$-linear
endomorphism of $L_1^+ \otimes L_1^+$. -/
noncomputable def baxterizedCheckR (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (z : ℂ) :
    Module.End (UqSl2 q) T⁺[q, 1, 1] :=
  z • fundamentalCheckRMatrix hq hs - z⁻¹ • fundamentalCheckRMatrixInv q hq hs

/-- Definitional unfolding of `baxterizedCheckR`. -/
theorem baxterizedCheckR_def (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (z : ℂ) :
    baxterizedCheckR q hq hs z =
      z • fundamentalCheckRMatrix hq hs - z⁻¹ • fundamentalCheckRMatrixInv q hq hs := by rfl

/-- Pointwise evaluation of `baxterizedCheckR`. -/
@[simp, grind =]
theorem baxterizedCheckR_apply (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (z : ℂ) (w : T⁺[q, 1, 1]) :
    baxterizedCheckR q hq hs z w =
      z • fundamentalCheckRMatrix hq hs w -
        z⁻¹ • fundamentalCheckRMatrixInv q hq hs w := by rfl

/-- Diagonal spectral gauge $D(\lambda) = \mathrm{diag}(1, e^{\lambda/2}, e^{-\lambda/2}, 1)$
intertwining the homogeneous and symmetric gradations on $\mathbb{C}^2 \otimes \mathbb{C}^2$. -/
noncomputable def spinHalfGauge (lam : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦ Complex.exp (((p.2 : ℂ) - (p.1 : ℂ)) * (lam / 2)))

/-- Definitional unfolding of `spinHalfGauge`. -/
theorem spinHalfGauge_def (lam : ℂ) :
    spinHalfGauge lam =
      Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦
        Complex.exp (((p.2 : ℂ) - (p.1 : ℂ)) * (lam / 2))) := by rfl

/-- Inverse property `spinHalfGauge lam * spinHalfGauge (-lam) = 1`. -/
@[simp]
theorem spinHalfGauge_mul_neg (lam : ℂ) :
    spinHalfGauge lam * spinHalfGauge (-lam) = 1 := by
  rw [spinHalfGauge_def, spinHalfGauge_def, Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← Complex.exp_add, show ((p.2 : ℂ) - (p.1 : ℂ)) * (lam / 2) +
      ((p.2 : ℂ) - (p.1 : ℂ)) * (-lam / 2) = 0 by ring, Complex.exp_zero]
  · rfl

private theorem fundamentalCheckRMatrix_tmul_00 {q s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrix hq hs
        (tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 0) (LadderModule.vec q 1 1 0)) =
      q • tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 0) (LadderModule.vec q 1 1 0) := by
  simp [PaperLib.UqSl2.fundamentalCheckRMatrix_apply, smul_smul, ← sq, hs]

private theorem fundamentalCheckRMatrix_tmul_11 {q s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrix hq hs
        (tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 1) (LadderModule.vec q 1 1 1)) =
      q • tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 1) (LadderModule.vec q 1 1 1) := by
  simp [PaperLib.UqSl2.fundamentalCheckRMatrix_apply, smul_smul, ← sq, hs]

private theorem fundamentalCheckRMatrix_tmul_01 {q s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrix hq hs
        (tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 0) (LadderModule.vec q 1 1 1)) =
      (q - q⁻¹) • tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 0) (LadderModule.vec q 1 1 1) +
        tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 1) (LadderModule.vec q 1 1 0) := by
  simp [PaperLib.UqSl2.fundamentalCheckRMatrix_apply, smul_add, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ (s_ne_zero hq hs)]

private theorem fundamentalCheckRMatrix_tmul_10 {q s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) :
    fundamentalCheckRMatrix hq hs
        (tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 1) (LadderModule.vec q 1 1 0)) =
      tmul ℂ (UqSl2 q) (LadderModule.vec q 1 1 0) (LadderModule.vec q 1 1 1) := by
  simp [PaperLib.UqSl2.fundamentalCheckRMatrix_apply, smul_smul,
    mul_inv_cancel₀ (s_ne_zero hq hs)]

/-- Explicit $4 \times 4$ matrix representation of `baxterizedCheckR q hq hs z` in
`spinHalfBasis q`. -/
theorem baxterizedCheckR_toMatrix (q : ℂ) {s : ℂ} [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) (hs : s ^ 2 = q) (z : ℂ) :
    LinearMap.toMatrix (spinHalfBasis q) (spinHalfBasis q)
        ((baxterizedCheckR q hq hs z).restrictScalars ℂ) =
      Matrix.of fun p r ↦
        if p = r then
          if p = (0, 0) ∨ p = (1, 1) then z * q - z⁻¹ * q⁻¹
          else if p = (0, 1) then z * (q - q⁻¹)
          else z⁻¹ * (q - q⁻¹)
        else if p = r.swap then z - z⁻¹
        else 0 := by
  ext ⟨p₁, p₂⟩ ⟨r₁, r₂⟩
  rw [LinearMap.toMatrix_apply, Matrix.of_apply, spinHalfBasis_repr_eq_coord]
  simp only [LinearMap.restrictScalars_apply, baxterizedCheckR_apply,
    fundamentalCheckRMatrixInv_eq_sub, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp only [spinHalfBasis_apply, Fin.isValue, Nat.cast_zero, Nat.cast_one]
  · rw [fundamentalCheckRMatrix_tmul_00 hq hs]
    fin_cases p₁ <;> fin_cases p₂ <;>
      (simp only [map_smul, spinHalfTensorCoord_tmul_vec, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Prod.swap_prod_mk,
        Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, or_self,
        or_false, false_or, ite_true, ite_false, smul_eq_mul]; ring1)
  · rw [fundamentalCheckRMatrix_tmul_01 hq hs]
    fin_cases p₁ <;> fin_cases p₂ <;>
      (simp only [map_add, map_smul, spinHalfTensorCoord_tmul_vec, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Prod.swap_prod_mk,
        Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, or_self,
        or_false, false_or, ite_true, ite_false, smul_eq_mul]; ring1)
  · rw [fundamentalCheckRMatrix_tmul_10 hq hs]
    fin_cases p₁ <;> fin_cases p₂ <;>
      (simp only [spinHalfTensorCoord_tmul_vec, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Prod.swap_prod_mk, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false,
        false_and, or_self, or_false, false_or, ite_true, ite_false, smul_eq_mul]; ring1)
  · rw [fundamentalCheckRMatrix_tmul_11 hq hs]
    fin_cases p₁ <;> fin_cases p₂ <;>
      (simp only [map_smul, spinHalfTensorCoord_tmul_vec, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Prod.swap_prod_mk,
        Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and, or_self,
        or_false, false_or, ite_true, ite_false, smul_eq_mul]; ring1)

private theorem exp_sandwich (a b c d : ℂ) (h : a + b + c = 0) :
    Complex.exp a * (Complex.exp b * d * Complex.exp c) = d := by
  calc
    Complex.exp a * (Complex.exp b * d * Complex.exp c)
      = Complex.exp (a + b + c) * d := by rw [Complex.exp_add, Complex.exp_add]; ring
    _ = d := by rw [h, Complex.exp_zero, one_mul]

private theorem exp_sandwich_diag (a c d : ℂ) (h : a + c = 0) :
    Complex.exp a * (d * Complex.exp c) = d := by
  calc
    Complex.exp a * (d * Complex.exp c)
      = Complex.exp (a + c) * d := by rw [Complex.exp_add]; ring
    _ = d := by rw [h, Complex.exp_zero, one_mul]

/-- Unconditional numerator form of the spin-$1/2$ Baxterization bridge: after multiplying on the
left by the permutation matrix $P$ and conjugating by the diagonal gauge $D(\lambda)$,
`baxterizedCheckR` equals the six-vertex matrix with weights $(2\sinh(\lambda + i u),
2\sinh(\lambda), 2 i \sin(u))$. -/
theorem baxterizedCheckR_gauge_flip_eq_sixVertexMatrix
    (q : ℂ) {s u lam z : ℂ} [Fact (q ≠ 0)] (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (hqexp : q = Complex.exp (Complex.I * u)) (hzexp : z = Complex.exp lam) :
    spinHalfGauge lam *
        (flipMatrix 2 *
          LinearMap.toMatrix (spinHalfBasis q) (spinHalfBasis q)
            ((baxterizedCheckR q hq hs z).restrictScalars ℂ)) *
        spinHalfGauge (-lam) =
      sixVertexMatrix (2 * Complex.sinh (lam + Complex.I * u))
        (2 * Complex.sinh lam) (2 * (Complex.I * Complex.sin u)) := by
  have hz_inv : z⁻¹ = Complex.exp (-lam) := by rw [hzexp, Complex.exp_neg]
  have hq_inv : q⁻¹ = Complex.exp (-(Complex.I * u)) := by rw [hqexp, Complex.exp_neg]
  have h1 : z * q - z⁻¹ * q⁻¹ = 2 * Complex.sinh (lam + Complex.I * u) := by
    rw [hz_inv, hq_inv, hzexp, hqexp, ← Complex.exp_add, ← Complex.exp_add,
      ← neg_add, Complex.two_sinh]
  have h2 : z - z⁻¹ = 2 * Complex.sinh lam := by rw [hz_inv, hzexp, Complex.two_sinh]
  have h3 : q - q⁻¹ = 2 * (Complex.I * Complex.sin u) := by
    rw [← sinh_I_mul u, hq_inv, hqexp, Complex.two_sinh]
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [baxterizedCheckR_toMatrix, spinHalfGauge_def, spinHalfGauge_def, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal, EllipticDynamicalRMatrix.flipMatrix_mul_apply,
    Matrix.of_apply, sixVertexMatrix_def, Matrix.of_apply]
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.cast_zero,
      Nat.cast_one, sub_self, zero_mul, mul_zero, one_mul, mul_one, Complex.exp_zero,
      Prod.swap_prod_mk, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      or_self, or_true, or_false, ite_true, ite_false]
  · exact h1
  · rw [h2]; exact exp_sandwich_diag _ _ _ (by ring)
  · rw [h3, hz_inv]; exact exp_sandwich _ _ _ _ (by ring)
  · rw [h3, hzexp]; exact exp_sandwich _ _ _ _ (by ring)
  · rw [h2]; exact exp_sandwich_diag _ _ _ (by ring)
  · exact h1

/-- Spin-$1/2$ $U_q(\mathfrak{sl}_2)$ Baxterization bridge: when $q = e^{i u}$ is generic,
$s^2 = q$, $z = e^\lambda$, and $\sinh(\lambda + i u) \neq 0$, the gauge-transformed flipped
matrix of `baxterizedCheckR q hq hs z` equals $(2\sinh(\lambda + i u)) \cdot \mathrm{xxzRMatrix}(u,
\lambda)$. -/
theorem baxterizedCheckR_gauge_flip_eq_xxzRMatrix
    (q : ℂ) {s u lam z : ℂ} [Fact (q ≠ 0)] (hq : IsGenericQuantumParameter q)
    (hs : s ^ 2 = q) (hqexp : q = Complex.exp (Complex.I * u)) (hzexp : z = Complex.exp lam)
    (hden : Complex.sinh (lam + Complex.I * u) ≠ 0) :
    spinHalfGauge lam *
        (flipMatrix 2 *
          LinearMap.toMatrix (spinHalfBasis q) (spinHalfBasis q)
            ((baxterizedCheckR q hq hs z).restrictScalars ℂ)) *
        spinHalfGauge (-lam) =
      (2 * Complex.sinh (lam + Complex.I * u)) • xxzRMatrix u lam := by
  rw [baxterizedCheckR_gauge_flip_eq_sixVertexMatrix q hq hs hqexp hzexp, xxzRMatrix_def,
    sixVertexMatrix_smul, mul_one, mul_assoc 2, mul_div_cancel₀ _ hden, mul_assoc 2,
    mul_div_cancel₀ _ hden]

/-- Concrete non-vacuity witness for the Baxterization bridge: at $u = -i$ ($q = e$,
$s = e^{1/2}$), $q = \exp(i u)$ is a generic quantum parameter with $s^2 = q$. -/
theorem exists_genericQuantumParameter_exp :
    ∃ (u q s : ℂ) (_ : Fact (q ≠ 0)),
      q = Complex.exp (Complex.I * u) ∧ IsGenericQuantumParameter q ∧ s ^ 2 = q := by
  refine ⟨-Complex.I, Complex.exp 1, Complex.exp (1 / 2 : ℂ), ⟨Complex.exp_ne_zero 1⟩, ?_,
    TauCeti.isGenericQuantumParameter_iff.mpr ⟨Complex.exp_ne_zero 1, fun n hn hpow ↦ ?_⟩, ?_⟩
  · congr 1; simp [Complex.I_mul_I]
  · rw [← Complex.exp_natCast_mul, mul_one] at hpow
    have hre := congrArg Complex.re hpow
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by rfl, Complex.exp_ofReal_re, Complex.one_re] at hre
    have hlt : (1 : ℝ) < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr (Nat.cast_pos.mpr hn)
    linarith
  · rw [← Complex.exp_natCast_mul]; congr 1; norm_num

end Baxterization

end SixVertex
