module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

/-!
# Open Conjectures on Local Non-Global Minimizers of Homogeneous QCQPs

Canonical open conjectures of Mengmeng Song, Hongying Liu, and Yong Xia (2021) concerning local
non-global minimizers of two-constraint homogeneous quadratically constrained quadratic programs
(QCQPs) over `EuclideanSpace ℝ n` (`[Fintype n]`) in dimension `3 ≤ Fintype.card n`:

$$\min_{x \in \mathbb{R}^n} x^\top A_0 x \quad \text{subject to} \quad
x^\top A_1 x = 1,\;\; x^\top A_2 x \le 1,$$

under Polyak's regularity assumptions: existence of $\mu_1, \mu_2 \in \mathbb{R}$ with
$\mu_1 A_1 + \mu_2 A_2 \succ 0$ and existence of a Slater point $x_0$ with $x_0^\top A_1 x_0 = 1$
and $x_0^\top A_2 x_0 < 1$.

## Main declarations

- `Matrix.AtMostFourStrictLocalNonGlobalMinHomogQCQP`: Conjecture 5.5 of Song--Liu--Xia (2021)
  asserting that the set of strict local non-global minimizers is finite and has `Set.ncard ≤ 4`.
- `Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture`: Conjecture 5.8 of Song--Liu--Xia (2021)
  providing second-order degenerate KKT sufficient conditions for a non-strict local non-global
  minimizer.
- `Matrix.not_isStrictLocalMinOn_and_not_isMinOn_of_right_eq_zero`,
  `Matrix.strictLocalNonGlobalMinSet_eq_empty_of_right_eq_zero`: unconditional base-case theorems
  proving that when `A₂ = 0` (single-constraint homogeneous QCQP) no strict local non-global
  minimizer exists (`ncard = 0 ≤ 4`).
- `Matrix.neg_mem_strictLocalNonGlobalMinSet`,
  `Matrix.not_isStrictLocalMinOn_of_tangent_null_curve`: antipodal pairing of strict local
  non-global minimizers and unconditional failure of strict local optimality along a degenerate
  tangent quadric curve.
- `Matrix.strictLocalNonGlobalMin_mem_antipodal_pair_of_conjecture`,
  `Matrix.not_five_distinct_strictLocalNonGlobalMin_of_conjecture`,
  `Matrix.exists_nonStrictLocalNonGlobalMin_of_conjecture`: conditional corollaries under standard
  Lean axioms.
- `Matrix.exists_homogQCQP_conjecture_hypotheses_fin_three`: concrete `Fin 3` witness confirming
  joint satisfiability of the conjecture hypotheses.
- `Matrix.not_nonStrictLocalNonGlobalMin_without_not_posSemidef_fin_three`: `Fin 3` counterexample
  showing Conjecture 5.8 fails if `¬ (A₀ + α • A₁ + β • A₂).PosSemidef` is omitted.

## References

* Mengmeng Song, Hongying Liu, Yong Xia, *On Local Minimizers of Quadratically Constrained
  Nonconvex Homogeneous Quadratic Optimization with at Most Two Constraints*, arXiv:2107.05816
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology Matrix

universe u

namespace Matrix

/-! ### 1. Canonical Open Conjectures (Song, Liu, and Xia, 2021) -/

/-- **Conjecture 5.5 of Mengmeng Song, Hongying Liu, and Yong Xia (2021)**:
for every finite index type `n` with `3 ≤ Fintype.card n` and every triple of real symmetric
matrices `A₀, A₁, A₂ : Matrix n n ℝ` satisfying Polyak's regularity assumptions
(`∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef` and Slater strict feasibility
`∃ x₀ : EuclideanSpace ℝ n, x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1`),
the set of strict local non-global minimizers of `x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp` on
`{x : EuclideanSpace ℝ n | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}`
is finite and has `Set.ncard ≤ 4`. -/
@[expose] def AtMostFourStrictLocalNonGlobalMinHomogQCQP : Prop :=
  ∀ {n : Type u} [Fintype n], 3 ≤ Fintype.card n →
    ∀ {A₀ A₁ A₂ : Matrix n n ℝ}, A₀.IsSymm → A₁.IsSymm → A₂.IsSymm →
      (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) →
      (∃ x₀ : EuclideanSpace ℝ n,
        x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) →
      let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
      let F : Set (EuclideanSpace ℝ n) :=
        {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
      let S : Set (EuclideanSpace ℝ n) :=
        {x | Optimization.IsStrictLocalMinOn f F x ∧ ¬ IsMinOn f F x}
      S.Finite ∧ S.ncard ≤ 4

/-- Definitional unfolding of `Matrix.AtMostFourStrictLocalNonGlobalMinHomogQCQP`. -/
theorem atMostFourStrictLocalNonGlobalMinHomogQCQP_def :
    AtMostFourStrictLocalNonGlobalMinHomogQCQP.{u} =
      (∀ {n : Type u} [Fintype n], 3 ≤ Fintype.card n →
        ∀ {A₀ A₁ A₂ : Matrix n n ℝ}, A₀.IsSymm → A₁.IsSymm → A₂.IsSymm →
          (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) →
          (∃ x₀ : EuclideanSpace ℝ n,
            x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) →
          let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
          let F : Set (EuclideanSpace ℝ n) :=
            {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
          let S : Set (EuclideanSpace ℝ n) :=
            {x | Optimization.IsStrictLocalMinOn f F x ∧ ¬ IsMinOn f F x}
          S.Finite ∧ S.ncard ≤ 4) := rfl

@[simp, grind =]
theorem atMostFourStrictLocalNonGlobalMinHomogQCQP_iff :
    AtMostFourStrictLocalNonGlobalMinHomogQCQP.{u} ↔
      ∀ {n : Type u} [Fintype n], 3 ≤ Fintype.card n →
        ∀ {A₀ A₁ A₂ : Matrix n n ℝ}, A₀.IsSymm → A₁.IsSymm → A₂.IsSymm →
          (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) →
          (∃ x₀ : EuclideanSpace ℝ n,
            x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) →
          let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
          let F : Set (EuclideanSpace ℝ n) :=
            {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
          let S : Set (EuclideanSpace ℝ n) :=
            {x | Optimization.IsStrictLocalMinOn f F x ∧ ¬ IsMinOn f F x}
          S.Finite ∧ S.ncard ≤ 4 := Iff.rfl

/-- **Conjecture 5.8 of Mengmeng Song, Hongying Liu, and Yong Xia (2021)**:
for every finite index type `n` with `3 ≤ Fintype.card n`, every triple of real symmetric
matrices `A₀, A₁, A₂ : Matrix n n ℝ` satisfying Polyak's regularity assumptions, and every
feasible `xStar : EuclideanSpace ℝ n` with `xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1`, if there exist
`α : ℝ` and `0 < β` satisfying KKT stationarity `(A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0`,
non-global indefiniteness `¬ (A₀ + α • A₁ + β • A₂).PosSemidef`, second-order necessary
nonnegativity on the tangent space `{v | vᵀ A₁ xStar = 0 ∧ vᵀ A₂ xStar = 0}`, and a nonzero
tangent direction `vBar` with `vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0` and
`vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0`, then `xStar` is a local non-global minimizer that is
not a strict local minimizer. -/
@[expose] def NonStrictLocalNonGlobalMinHomogQCQPConjecture : Prop :=
  ∀ {n : Type u} [Fintype n], 3 ≤ Fintype.card n →
    ∀ {A₀ A₁ A₂ : Matrix n n ℝ}, A₀.IsSymm → A₁.IsSymm → A₂.IsSymm →
      (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) →
      (∃ x₀ : EuclideanSpace ℝ n,
        x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) →
      ∀ {xStar : EuclideanSpace ℝ n},
        xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 →
        xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1 →
        ∀ {α β : ℝ}, 0 < β →
          (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 →
          ¬ (A₀ + α • A₁ + β • A₂).PosSemidef →
          (∀ v : EuclideanSpace ℝ n,
            v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 →
            v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
            0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) →
          (∃ vBar : EuclideanSpace ℝ n,
            vBar ≠ 0 ∧
            vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧
            vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
            vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
            vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0) →
          let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
          let F : Set (EuclideanSpace ℝ n) :=
            {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
          IsLocalMinOn f F xStar ∧ ¬ IsMinOn f F xStar ∧
            ¬ Optimization.IsStrictLocalMinOn f F xStar

/-- Definitional unfolding of `Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture`. -/
theorem nonStrictLocalNonGlobalMinHomogQCQPConjecture_def :
    NonStrictLocalNonGlobalMinHomogQCQPConjecture.{u} =
      (∀ {n : Type u} [Fintype n], 3 ≤ Fintype.card n →
        ∀ {A₀ A₁ A₂ : Matrix n n ℝ}, A₀.IsSymm → A₁.IsSymm → A₂.IsSymm →
          (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) →
          (∃ x₀ : EuclideanSpace ℝ n,
            x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) →
          ∀ {xStar : EuclideanSpace ℝ n},
            xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 →
            xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1 →
            ∀ {α β : ℝ}, 0 < β →
              (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 →
              ¬ (A₀ + α • A₁ + β • A₂).PosSemidef →
              (∀ v : EuclideanSpace ℝ n,
                v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 →
                v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
                0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) →
              (∃ vBar : EuclideanSpace ℝ n,
                vBar ≠ 0 ∧
                vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0) →
              let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
              let F : Set (EuclideanSpace ℝ n) :=
                {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
              IsLocalMinOn f F xStar ∧ ¬ IsMinOn f F xStar ∧
                ¬ Optimization.IsStrictLocalMinOn f F xStar) := rfl

@[simp, grind =]
theorem nonStrictLocalNonGlobalMinHomogQCQPConjecture_iff :
    NonStrictLocalNonGlobalMinHomogQCQPConjecture.{u} ↔
      ∀ {n : Type u} [Fintype n], 3 ≤ Fintype.card n →
        ∀ {A₀ A₁ A₂ : Matrix n n ℝ}, A₀.IsSymm → A₁.IsSymm → A₂.IsSymm →
          (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) →
          (∃ x₀ : EuclideanSpace ℝ n,
            x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) →
          ∀ {xStar : EuclideanSpace ℝ n},
            xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 →
            xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1 →
            ∀ {α β : ℝ}, 0 < β →
              (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 →
              ¬ (A₀ + α • A₁ + β • A₂).PosSemidef →
              (∀ v : EuclideanSpace ℝ n,
                v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 →
                v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
                0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) →
              (∃ vBar : EuclideanSpace ℝ n,
                vBar ≠ 0 ∧
                vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0) →
              let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
              let F : Set (EuclideanSpace ℝ n) :=
                {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
              IsLocalMinOn f F xStar ∧ ¬ IsMinOn f F xStar ∧
                ¬ Optimization.IsStrictLocalMinOn f F xStar := Iff.rfl

/-! ### 2. Quadratic Form Helpers and Unconditional Base Cases -/

section Helpers

private lemma symm_dotProduct_mulVec_comm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (u v : n → ℝ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  calc u ⬝ᵥ M *ᵥ v = (u ᵥ* M) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = v ⬝ᵥ (u ᵥ* M) := dotProduct_comm _ _
    _ = v ⬝ᵥ Mᵀ *ᵥ u := by rw [mulVec_transpose]
    _ = v ⬝ᵥ M *ᵥ u := by rw [hM.eq]

private lemma quadForm_smul {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    (c • x) ⬝ᵥ M *ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ M *ᵥ x) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

private lemma quadForm_add_smul {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x u : n → ℝ) (t : ℝ) :
    (x + t • u) ⬝ᵥ M *ᵥ (x + t • u) =
      x ⬝ᵥ M *ᵥ x + 2 * t * (x ⬝ᵥ M *ᵥ u) + t ^ 2 * (u ⬝ᵥ M *ᵥ u) := by
  have hcomm : u ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ u := symm_dotProduct_mulVec_comm hM u x
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [hcomm]
  ring

private lemma posDef_of_smul_posDef_of_quad_one {n : Type*} [Fintype n] {A₁ : Matrix n n ℝ}
    {μ₁ : ℝ} (hPD : (μ₁ • A₁).PosDef) {x₀ : n → ℝ} (hx₀ : x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1) :
    A₁.PosDef := by
  have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀
  have hpos : 0 < x₀ ⬝ᵥ (μ₁ • A₁) *ᵥ x₀ := by
    simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hx₀_ne
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hx₀, mul_one] at hpos
  have hA₁ : A₁ = μ₁⁻¹ • (μ₁ • A₁) := by rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    have hsymm := Matrix.isHermitian_iff_isSymm.mp hPD.isHermitian
    simpa [← hA₁] using hsymm.smul μ₁⁻¹
  · rw [hA₁, smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    have hpu : 0 < u ⬝ᵥ (μ₁ • A₁) *ᵥ u := by
      simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hu
    exact mul_pos (inv_pos.mpr hpos) hpu

end Helpers

section Unconditional

/-- **Base-case theorem (`A₂ = 0`, single-constraint homogeneous QCQP)**:
when `A₂ = 0`, under Polyak's regularity assumptions no feasible point is both a strict local
minimizer and a non-global minimizer on `{x | xᵀ A₁ x = 1 ∧ xᵀ A₂ x ≤ 1}`. -/
theorem not_isStrictLocalMinOn_and_not_isMinOn_of_right_eq_zero {n : Type*} [Fintype n]
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm)
    (hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • (0 : Matrix n n ℝ)).PosDef)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ n,
      x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x₀.ofLp < 1)
    (xStar : EuclideanSpace ℝ n) :
    let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
    let F : Set (EuclideanSpace ℝ n) :=
      {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x.ofLp ≤ 1}
    ¬ (Optimization.IsStrictLocalMinOn f F xStar ∧ ¬ IsMinOn f F xStar) := by
  dsimp only
  rintro ⟨hsloc, hnotmin⟩
  obtain ⟨μ₁, μ₂, hPD'⟩ := hPD
  rw [smul_zero, add_zero] at hPD'
  obtain ⟨x₀, hx₀₁, _⟩ := hSlater
  have hA₁_pd : A₁.PosDef := posDef_of_smul_posDef_of_quad_one hPD' hx₀₁
  have hxStar₁ : xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 := hsloc.1.1
  have hex_lt : ∃ y ∈ {x : EuclideanSpace ℝ n |
      x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x.ofLp ≤ 1},
      y.ofLp ⬝ᵥ A₀ *ᵥ y.ofLp < xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp := by
    by_contra! hge; exact hnotmin hge
  obtain ⟨y, hyF, hylt⟩ := hex_lt
  have hy₁ : y.ofLp ⬝ᵥ A₁ *ᵥ y.ofLp = 1 := hyF.1
  let α : ℝ := y.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp
  let u : EuclideanSpace ℝ n := y - α • xStar
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hy_eq : y.ofLp = α • xStar.ofLp := congr_arg WithLp.ofLp (sub_eq_zero.mp hu0)
    have hα2 : α ^ 2 = 1 := by
      have h1 := hy₁; rw [hy_eq, quadForm_smul, hxStar₁, mul_one] at h1; exact h1
    have hfeq : y.ofLp ⬝ᵥ A₀ *ᵥ y.ofLp = xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp := by
      rw [hy_eq, quadForm_smul, hα2, one_mul]
    linarith
  have hu_ofLp_ne : u.ofLp ≠ 0 := fun h0 ↦ hu_ne (by ext i; exact congr_fun h0 i)
  have horth₁ : xStar.ofLp ⬝ᵥ A₁ *ᵥ u.ofLp = 0 := by
    change xStar.ofLp ⬝ᵥ A₁ *ᵥ (y.ofLp - α • xStar.ofLp) = 0
    rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      symm_dotProduct_mulVec_comm hA₁ xStar.ofLp y.ofLp, hxStar₁]
    dsimp [α]; ring
  set d₁ : ℝ := u.ofLp ⬝ᵥ A₁ *ᵥ u.ofLp with hd₁_def
  have hd₁_pos : 0 < d₁ := by
    simpa only [d₁, star_trivial] using hA₁_pd.dotProduct_mulVec_pos hu_ofLp_ne
  have hy_decomp : y = α • xStar + u := by simp [u]
  have hd₁_eq : d₁ = 1 - α ^ 2 := by
    have h1 := hy₁
    rw [congr_arg WithLp.ofLp hy_decomp] at h1
    change (α • xStar.ofLp + u.ofLp) ⬝ᵥ A₁ *ᵥ (α • xStar.ofLp + u.ofLp) = 1 at h1
    rw [← one_smul ℝ u.ofLp, quadForm_add_smul hA₁ (α • xStar.ofLp) u.ofLp 1, one_pow, one_mul,
      mul_one, quadForm_smul, hxStar₁, mul_one, smul_dotProduct, smul_eq_mul, horth₁] at h1
    dsimp [d₁]; linarith
  have hfy_expand : y.ofLp ⬝ᵥ A₀ *ᵥ y.ofLp =
      α ^ 2 * (xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp) +
        2 * α * (xStar.ofLp ⬝ᵥ A₀ *ᵥ u.ofLp) + u.ofLp ⬝ᵥ A₀ *ᵥ u.ofLp := by
    rw [congr_arg WithLp.ofLp hy_decomp]
    change (α • xStar.ofLp + u.ofLp) ⬝ᵥ A₀ *ᵥ (α • xStar.ofLp + u.ofLp) = _
    rw [← one_smul ℝ u.ofLp, quadForm_add_smul hA₀ (α • xStar.ofLp) u.ofLp 1, one_pow, one_mul,
      mul_one, one_smul, quadForm_smul, smul_dotProduct, smul_eq_mul]
    ring
  let z : ℝ → EuclideanSpace ℝ n := fun t ↦ (Real.sqrt (1 + t ^ 2 * d₁))⁻¹ • (xStar + t • u)
  have hz_tend : Tendsto z (𝓝 0) (𝓝 xStar) := by
    have h1 : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * d₁))⁻¹) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * d₁))⁻¹) :=
        (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun t ↦ by
          have : 0 < 1 + t ^ 2 * d₁ := by positivity
          exact (Real.sqrt_pos.2 this).ne'
      simpa using hc.tendsto 0
    have h2 : Tendsto (fun t : ℝ ↦ xStar + t • u) (𝓝 0) (𝓝 xStar) := by
      have hc : Continuous (fun t : ℝ ↦ xStar + t • u) := by fun_prop
      simpa using hc.tendsto 0
    simpa [z] using h1.smul h2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hz_tend.eventually hsloc.2)
  have hz_mem : ∀ t : ℝ, z t ∈ {x : EuclideanSpace ℝ n |
      x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x.ofLp ≤ 1} := fun t ↦ by
    have hpos : 0 < 1 + t ^ 2 * d₁ := by positivity
    refine ⟨?_, by simp⟩
    change ((Real.sqrt (1 + t ^ 2 * d₁))⁻¹ • (xStar.ofLp + t • u.ofLp)) ⬝ᵥ
      A₁ *ᵥ ((Real.sqrt (1 + t ^ 2 * d₁))⁻¹ • (xStar.ofLp + t • u.ofLp)) = 1
    rw [quadForm_smul, inv_pow, Real.sq_sqrt hpos.le,
      quadForm_add_smul hA₁ xStar.ofLp u.ofLp t, hxStar₁, horth₁, ← hd₁_def]
    field_simp [hpos.ne']; ring
  have hz_ne : ∀ {t : ℝ}, t ≠ 0 → z t ≠ xStar := fun {t} ht hzeq ↦ by
    have hpos : 0 < 1 + t ^ 2 * d₁ := by positivity
    have hdot := congr_arg (fun w : EuclideanSpace ℝ n ↦ w.ofLp ⬝ᵥ A₁ *ᵥ u.ofLp) hzeq
    change ((Real.sqrt (1 + t ^ 2 * d₁))⁻¹ • (xStar.ofLp + t • u.ofLp)) ⬝ᵥ A₁ *ᵥ u.ofLp =
      xStar.ofLp ⬝ᵥ A₁ *ᵥ u.ofLp at hdot
    rw [smul_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, horth₁,
      zero_add, ← hd₁_def] at hdot
    have hsq_ne : (Real.sqrt (1 + t ^ 2 * d₁))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
    rcases mul_eq_zero.1 hdot with h0 | h0
    · exact hsq_ne h0
    · rcases mul_eq_zero.1 h0 with ht0 | hd0
      · exact ht ht0
      · exact hd₁_pos.ne' hd0
  have hz_eval : ∀ t : ℝ,
      (z t).ofLp ⬝ᵥ A₀ *ᵥ (z t).ofLp - xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp =
        (2 * t * (xStar.ofLp ⬝ᵥ A₀ *ᵥ u.ofLp) +
          t ^ 2 * (u.ofLp ⬝ᵥ A₀ *ᵥ u.ofLp - d₁ * (xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp))) /
          (1 + t ^ 2 * d₁) := fun t ↦ by
    have hpos : 0 < 1 + t ^ 2 * d₁ := by positivity
    change ((Real.sqrt (1 + t ^ 2 * d₁))⁻¹ • (xStar.ofLp + t • u.ofLp)) ⬝ᵥ
      A₀ *ᵥ ((Real.sqrt (1 + t ^ 2 * d₁))⁻¹ • (xStar.ofLp + t • u.ofLp)) -
      xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp = _
    rw [quadForm_smul, inv_pow, Real.sq_sqrt hpos.le,
      quadForm_add_smul hA₀ xStar.ofLp u.ofLp t]
    field_simp [hpos.ne']; ring
  set b : ℝ := xStar.ofLp ⬝ᵥ A₀ *ᵥ u.ofLp
  set c : ℝ := u.ofLp ⬝ᵥ A₀ *ᵥ u.ofLp - d₁ * (xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp)
  by_cases hb : b = 0
  · have hc_neg : c < 0 := by
      dsimp [c]; rw [hd₁_eq]
      have hfy0 : y.ofLp ⬝ᵥ A₀ *ᵥ y.ofLp =
          α ^ 2 * (xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp) + u.ofLp ⬝ᵥ A₀ *ᵥ u.ofLp := by
        have := hfy_expand; change _ = α ^ 2 * _ + 2 * α * b + _ at this
        rw [hb] at this; linarith
      linarith
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have hdist : dist t 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]; dsimp [t]; linarith
    have hlt := hδ hdist (hz_mem t) (hz_ne ht_pos.ne')
    have hev := hz_eval t
    rw [hb, mul_zero, zero_add] at hev
    have hpos : 0 < 1 + t ^ 2 * d₁ := by positivity
    have hneg : t ^ 2 * c / (1 + t ^ 2 * d₁) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hc_neg) hpos
    linarith
  · let r : ℝ := min (δ / 2) (|b| / (|c| + 1))
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (div_pos (abs_pos.2 hb) (by positivity))
    let t : ℝ := if 0 < b then -r else r
    have habs_t : |t| = r := by dsimp [t]; split_ifs <;> simp [abs_of_pos hr_pos]
    have ht_ne : t ≠ 0 := abs_pos.1 (habs_t ▸ hr_pos)
    have hdist : dist t 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, habs_t]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hlt := hδ hdist (hz_mem t) (hz_ne ht_ne)
    have htb : t * b = -(|b| * r) := by
      dsimp [t]; split_ifs with hbp
      · rw [abs_of_pos hbp]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hbp) hb)]; ring
    have hrc : r * c ≤ |b| := by
      have h1 : r * c ≤ r * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hr_pos.le
      have h2 : r * |c| ≤ (|b| / (|c| + 1)) * |c| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg c)
      have h3 : (|b| / (|c| + 1)) * |c| ≤ |b| := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg b]
      linarith
    have hnum : 2 * t * b + t ^ 2 * c < 0 := by
      have ht2 : t ^ 2 = r ^ 2 := by rw [← sq_abs, habs_t]
      rw [show 2 * t * b = 2 * (t * b) by ring, htb, ht2]
      nlinarith [abs_pos.2 hb]
    have hpos : 0 < 1 + t ^ 2 * d₁ := by positivity
    have hev := hz_eval t
    have hneg : (2 * t * b + t ^ 2 * c) / (1 + t ^ 2 * d₁) < 0 := div_neg_of_neg_of_pos hnum hpos
    linarith

/-- **Empty strict local non-global minimizer set for single-constraint homogeneous QCQPs
(`A₂ = 0`)**: under Polyak's regularity assumptions with `A₂ = 0`, the strict local non-global
minimizer set is `∅`, hence finite with `Set.ncard = 0 ≤ 4`. -/
theorem strictLocalNonGlobalMinSet_eq_empty_of_right_eq_zero {n : Type*} [Fintype n]
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm)
    (hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • (0 : Matrix n n ℝ)).PosDef)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ n,
      x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x₀.ofLp < 1) :
    let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
    let F : Set (EuclideanSpace ℝ n) :=
      {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x.ofLp ≤ 1}
    let S : Set (EuclideanSpace ℝ n) :=
      {x | Optimization.IsStrictLocalMinOn f F x ∧ ¬ IsMinOn f F x}
    S = ∅ ∧ S.Finite ∧ S.ncard = 0 ∧ S.ncard ≤ 4 := by
  dsimp only
  have hempty : {x : EuclideanSpace ℝ n |
      Optimization.IsStrictLocalMinOn (fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp)
        {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x.ofLp ≤ 1} x ∧
      ¬ IsMinOn (fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp)
        {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ (0 : Matrix n n ℝ) *ᵥ x.ofLp ≤ 1} x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦
      not_isStrictLocalMinOn_and_not_isMinOn_of_right_eq_zero hA₀ hA₁ hPD hSlater x hx
  rw [hempty]
  exact ⟨rfl, Set.finite_empty, Set.ncard_empty _, by simp⟩

/-- **Antipodal symmetry of strict local non-global minimizers**:
if `xStar` is a strict local non-global minimizer of the homogeneous QCQP, then `-xStar` is also
a strict local non-global minimizer and `-xStar ≠ xStar`. -/
theorem neg_mem_strictLocalNonGlobalMinSet {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} {xStar : EuclideanSpace ℝ n} :
    let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
    let F : Set (EuclideanSpace ℝ n) :=
      {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
    (Optimization.IsStrictLocalMinOn f F xStar ∧ ¬ IsMinOn f F xStar) →
      (Optimization.IsStrictLocalMinOn f F (-xStar) ∧ ¬ IsMinOn f F (-xStar)) ∧ -xStar ≠ xStar := by
  dsimp only
  rintro ⟨⟨hxF, hxloc⟩, hxnotmin⟩
  have hquad_neg : ∀ (M : Matrix n n ℝ) (w : EuclideanSpace ℝ n),
      (-w).ofLp ⬝ᵥ M *ᵥ (-w).ofLp = w.ofLp ⬝ᵥ M *ᵥ w.ofLp := fun M w ↦ by
    change (-w.ofLp) ⬝ᵥ M *ᵥ (-w.ofLp) = w.ofLp ⬝ᵥ M *ᵥ w.ofLp
    simp [mulVec_neg, dotProduct_neg]
  have hF_neg : ∀ w : EuclideanSpace ℝ n,
      (-w ∈ {x : EuclideanSpace ℝ n | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}) ↔
      (w ∈ {x : EuclideanSpace ℝ n | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}) :=
    fun w ↦ by simp only [Set.mem_ofPred_eq, hquad_neg]
  have hne : -xStar ≠ xStar := by
    intro h0
    have h2x : (2 : ℝ) • xStar = 0 := by
      have : xStar + xStar = 0 := by nth_rw 1 [← h0]; exact neg_add_cancel xStar
      rwa [two_smul]
    have hx0 : xStar = 0 := (smul_eq_zero.1 h2x).resolve_left (by norm_num)
    have h1 := hxF.1
    rw [hx0] at h1
    simp at h1
  refine ⟨⟨⟨(hF_neg xStar).2 hxF, ?_⟩, ?_⟩, hne⟩
  · have hlim : Tendsto (fun y : EuclideanSpace ℝ n ↦ -y) (𝓝 (-xStar)) (𝓝 xStar) := by
      simpa using (continuous_neg.tendsto (-xStar))
    filter_upwards [hlim.eventually hxloc] with y hy hyF hyne
    have hlt := hy ((hF_neg y).2 hyF) fun hneg ↦ hyne (neg_eq_iff_eq_neg.1 hneg)
    simpa only [hquad_neg] using hlt
  · intro hmin; apply hxnotmin; intro y hyF
    change xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp ≤ y.ofLp ⬝ᵥ A₀ *ᵥ y.ofLp
    rw [← hquad_neg A₀ xStar]
    exact hmin hyF

/-- **Unconditional failure of strict local optimality along a degenerate tangent quadric**:
under KKT stationarity at `xStar` (`xStarᵀ A₁ xStar = 1`, `xStarᵀ A₂ xStar = 1`) and a nonzero
tangent direction `vBar` satisfying `vBarᵀ (A₀ + α A₁ + β A₂) vBar = 0` and
`vBarᵀ (A₂ - A₁) vBar = 0`, `xStar` is never a strict local minimizer. -/
theorem not_isStrictLocalMinOn_of_tangent_null_curve {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {xStar : EuclideanSpace ℝ n}
    (hx₁ : xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1) (hx₂ : xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1)
    {α β : ℝ} (hstat : (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0)
    {vBar : EuclideanSpace ℝ n} (hv_ne : vBar ≠ 0)
    (hv₁ : vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0) (hv₂ : vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0)
    (hvL : vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0)
    (hv_diff : vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0) :
    let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
    let F : Set (EuclideanSpace ℝ n) :=
      {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
    ¬ Optimization.IsStrictLocalMinOn f F xStar := by
  dsimp only
  rintro ⟨_, hsloc⟩
  have horth₁ : xStar.ofLp ⬝ᵥ A₁ *ᵥ vBar.ofLp = 0 := by
    rw [symm_dotProduct_mulVec_comm hA₁, hv₁]
  have horth₂ : xStar.ofLp ⬝ᵥ A₂ *ᵥ vBar.ofLp = 0 := by
    rw [symm_dotProduct_mulVec_comm hA₂, hv₂]
  have horth₀ : xStar.ofLp ⬝ᵥ A₀ *ᵥ vBar.ofLp = 0 := by
    have h0 : vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 := by
      rw [hstat, dotProduct_zero]
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hv₁, hv₂, mul_zero, add_zero] at h0
    rw [symm_dotProduct_mulVec_comm hA₀, h0]
  set d : ℝ := vBar.ofLp ⬝ᵥ A₁ *ᵥ vBar.ofLp with hd_def
  have hd₂ : vBar.ofLp ⬝ᵥ A₂ *ᵥ vBar.ofLp = d := by
    have hsub : vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp =
        vBar.ofLp ⬝ᵥ A₂ *ᵥ vBar.ofLp - vBar.ofLp ⬝ᵥ A₁ *ᵥ vBar.ofLp := by
      simp only [sub_mulVec, dotProduct_sub]
    dsimp [d]; linarith
  have hd₀ : vBar.ofLp ⬝ᵥ A₀ *ᵥ vBar.ofLp = -(α + β) * d := by
    have hL := hvL
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hL
    rw [hd₂] at hL; dsimp [d]; linarith
  have hx₀_eq : xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp = -(α + β) := by
    have h0 : xStar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 := by
      rw [hstat, dotProduct_zero]
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hx₁, hx₂, mul_one] at h0
    linarith
  let z : ℝ → EuclideanSpace ℝ n := fun t ↦ (Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar + t • vBar)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t ^ 2 * d := by
    have hc : Continuous (fun t : ℝ ↦ 1 + t ^ 2 * d) := by fun_prop
    exact (hc.tendsto 0).eventually (Ioi_mem_nhds (by norm_num))
  have hz_tend : Tendsto z (𝓝 0) (𝓝 xStar) := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * d))⁻¹) 0 :=
      (Real.continuous_sqrt.continuousAt.comp (by fun_prop)).inv₀ (by norm_num)
    have h1 : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * d))⁻¹) (𝓝 0) (𝓝 1) := by
      simpa using hc1.tendsto
    have h2 : Tendsto (fun t : ℝ ↦ xStar + t • vBar) (𝓝 0) (𝓝 xStar) := by
      have hc : Continuous (fun t : ℝ ↦ xStar + t • vBar) := by fun_prop
      simpa using hc.tendsto 0
    simpa [z] using h1.smul h2
  have hev_all : ∀ᶠ t : ℝ in 𝓝 0,
      0 < 1 + t ^ 2 * d ∧
      (z t ∈ {x : EuclideanSpace ℝ n | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1} →
        z t ≠ xStar → xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp < (z t).ofLp ⬝ᵥ A₀ *ᵥ (z t).ofLp) :=
    hev_pos.and (hz_tend.eventually hsloc)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev_all
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hdist : dist t 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]; dsimp [t]; linarith
  obtain ⟨hpos, hlt⟩ := hδ hdist
  have hz_mem : z t ∈ {x : EuclideanSpace ℝ n |
      x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1} := by
    refine ⟨?_, le_of_eq ?_⟩
    · change ((Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar.ofLp + t • vBar.ofLp)) ⬝ᵥ
        A₁ *ᵥ ((Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar.ofLp + t • vBar.ofLp)) = 1
      rw [quadForm_smul, inv_pow, Real.sq_sqrt hpos.le,
        quadForm_add_smul hA₁ xStar.ofLp vBar.ofLp t, hx₁, horth₁, ← hd_def]
      field_simp [hpos.ne']; ring
    · change ((Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar.ofLp + t • vBar.ofLp)) ⬝ᵥ
        A₂ *ᵥ ((Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar.ofLp + t • vBar.ofLp)) = 1
      rw [quadForm_smul, inv_pow, Real.sq_sqrt hpos.le,
        quadForm_add_smul hA₂ xStar.ofLp vBar.ofLp t, hx₂, horth₂, hd₂]
      field_simp [hpos.ne']; ring
  have hz_ne : z t ≠ xStar := by
    intro hzeq
    have hdot := congr_arg (fun w : EuclideanSpace ℝ n ↦ w.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp) hzeq
    change ((Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar.ofLp + t • vBar.ofLp)) ⬝ᵥ A₁ *ᵥ xStar.ofLp =
      xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp at hdot
    rw [smul_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hx₁, hv₁,
      mul_zero, add_zero, mul_one] at hdot
    have hsq1 : Real.sqrt (1 + t ^ 2 * d) = 1 := inv_eq_one.1 hdot
    have hsc : xStar + t • vBar = xStar := by
      have h1 := congr_arg (fun w : EuclideanSpace ℝ n ↦ Real.sqrt (1 + t ^ 2 * d) • w) hzeq
      dsimp [z] at h1
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_smul, hsq1, one_smul] at h1
      exact h1
    have htv : t • vBar = 0 := add_left_cancel (by simpa using hsc : xStar + t • vBar = xStar + 0)
    rcases smul_eq_zero.1 htv with ht0 | hv0
    · exact ht_pos.ne' ht0
    · exact hv_ne hv0
  have hz_obj : (z t).ofLp ⬝ᵥ A₀ *ᵥ (z t).ofLp = xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp := by
    change ((Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar.ofLp + t • vBar.ofLp)) ⬝ᵥ
      A₀ *ᵥ ((Real.sqrt (1 + t ^ 2 * d))⁻¹ • (xStar.ofLp + t • vBar.ofLp)) = _
    rw [quadForm_smul, inv_pow, Real.sq_sqrt hpos.le,
      quadForm_add_smul hA₀ xStar.ofLp vBar.ofLp t, horth₀, hd₀, hx₀_eq]
    field_simp [hpos.ne']; ring
  linarith [hlt hz_mem hz_ne]

end Unconditional

/-! ### 3. Conditional Corollaries and Non-Vacuity Witness -/

section Conditional

/-- **Conditional exhaustion by two antipodal pairs (Corollary of Conjecture 5.5)**:
assuming `Matrix.AtMostFourStrictLocalNonGlobalMinHomogQCQP`, if a two-constraint homogeneous QCQP
in dimension `3 ≤ Fintype.card n` satisfies Polyak's regularity assumptions and admits two
strict local non-global minimizers `x₁, x₂` with `x₂ ≠ x₁` and `x₂ ≠ -x₁`, then every strict
local non-global minimizer lies in `{x₁, -x₁, x₂, -x₂}`. -/
theorem strictLocalNonGlobalMin_mem_antipodal_pair_of_conjecture
    (hConj : AtMostFourStrictLocalNonGlobalMinHomogQCQP.{u})
    {n : Type u} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ n,
      x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1)
    {x₁ x₂ : EuclideanSpace ℝ n} :
    let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
    let F : Set (EuclideanSpace ℝ n) :=
      {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
    let S : Set (EuclideanSpace ℝ n) :=
      {x | Optimization.IsStrictLocalMinOn f F x ∧ ¬ IsMinOn f F x}
    x₁ ∈ S → x₂ ∈ S → x₂ ≠ x₁ → x₂ ≠ -x₁ →
      ∀ x ∈ S, x = x₁ ∨ x = -x₁ ∨ x = x₂ ∨ x = -x₂ := by
  dsimp only
  intro hx₁ hx₂ hx₂_ne hx₂_neg x hx
  obtain ⟨hS_fin, hS_card⟩ := hConj hn hA₀ hA₁ hA₂ hPD hSlater
  obtain ⟨hx₁_neg_mem, hx₁_neg_ne⟩ := neg_mem_strictLocalNonGlobalMinSet hx₁
  obtain ⟨hx₂_neg_mem, hx₂_neg_ne⟩ := neg_mem_strictLocalNonGlobalMinSet hx₂
  let P : Set (EuclideanSpace ℝ n) := {x₁, -x₁, x₂, -x₂}
  have hsub : P ⊆ {x : EuclideanSpace ℝ n |
      Optimization.IsStrictLocalMinOn (fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp)
        {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1} x ∧
      ¬ IsMinOn (fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp)
        {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1} x} := by
    rintro y (rfl | rfl | rfl | rfl) <;> assumption
  have hP_card : P.ncard = 4 := by
    have h1 : x₁ ∉ ({-x₁, x₂, -x₂} : Set (EuclideanSpace ℝ n)) := by
      simp only [mem_insert_iff, mem_singleton_iff]; push Not
      exact ⟨hx₁_neg_ne.symm, hx₂_ne.symm, fun h ↦ hx₂_neg (neg_eq_iff_eq_neg.2 h).symm⟩
    have h2 : -x₁ ∉ ({x₂, -x₂} : Set (EuclideanSpace ℝ n)) := by
      simp only [mem_insert_iff, mem_singleton_iff]; push Not
      exact ⟨hx₂_neg.symm, fun h ↦ hx₂_ne (neg_inj.1 h).symm⟩
    have h3 : x₂ ∉ ({-x₂} : Set (EuclideanSpace ℝ n)) := by
      simp only [mem_singleton_iff]; exact hx₂_neg_ne.symm
    have hfin1 : ({-x₂} : Set (EuclideanSpace ℝ n)).Finite := Set.finite_singleton _
    have hfin2 : ({x₂, -x₂} : Set (EuclideanSpace ℝ n)).Finite := hfin1.insert _
    have hfin3 : ({-x₁, x₂, -x₂} : Set (EuclideanSpace ℝ n)).Finite := hfin2.insert _
    dsimp [P]
    rw [Set.ncard_insert_of_notMem h1 hfin3, Set.ncard_insert_of_notMem h2 hfin2,
      Set.ncard_insert_of_notMem h3 hfin1, Set.ncard_singleton]
  have hP_eq : P = {x : EuclideanSpace ℝ n |
      Optimization.IsStrictLocalMinOn (fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp)
        {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1} x ∧
      ¬ IsMinOn (fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp)
        {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1} x} :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) hS_fin
  have hxP : x ∈ P := hP_eq.symm ▸ hx
  simpa [P, or_assoc] using hxP

/-- **Impossibility of five distinct strict local non-global minimizers (Corollary of
Conjecture 5.5)**: assuming `Matrix.AtMostFourStrictLocalNonGlobalMinHomogQCQP`, no
two-constraint homogeneous QCQP in dimension `3 ≤ Fintype.card n` satisfying Polyak's regularity
assumptions can admit five pairwise distinct strict local non-global minimizers. -/
theorem not_five_distinct_strictLocalNonGlobalMin_of_conjecture
    (hConj : AtMostFourStrictLocalNonGlobalMinHomogQCQP.{u})
    {n : Type u} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ n,
      x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1)
    (x : Fin 5 → EuclideanSpace ℝ n) (hinj : Function.Injective x) :
    let f : EuclideanSpace ℝ n → ℝ := fun z ↦ z.ofLp ⬝ᵥ A₀ *ᵥ z.ofLp
    let F : Set (EuclideanSpace ℝ n) :=
      {z | z.ofLp ⬝ᵥ A₁ *ᵥ z.ofLp = 1 ∧ z.ofLp ⬝ᵥ A₂ *ᵥ z.ofLp ≤ 1}
    ¬ ∀ i : Fin 5, Optimization.IsStrictLocalMinOn f F (x i) ∧ ¬ IsMinOn f F (x i) := by
  dsimp only
  intro hall
  obtain ⟨hS_fin, hS_card⟩ := hConj hn hA₀ hA₁ hA₂ hPD hSlater
  have hsub : Set.range x ⊆ {z : EuclideanSpace ℝ n |
      Optimization.IsStrictLocalMinOn (fun z ↦ z.ofLp ⬝ᵥ A₀ *ᵥ z.ofLp)
        {z | z.ofLp ⬝ᵥ A₁ *ᵥ z.ofLp = 1 ∧ z.ofLp ⬝ᵥ A₂ *ᵥ z.ofLp ≤ 1} z ∧
      ¬ IsMinOn (fun z ↦ z.ofLp ⬝ᵥ A₀ *ᵥ z.ofLp)
        {z | z.ofLp ⬝ᵥ A₁ *ᵥ z.ofLp = 1 ∧ z.ofLp ⬝ᵥ A₂ *ᵥ z.ofLp ≤ 1} z} := by
    rintro _ ⟨i, rfl⟩; exact hall i
  have hle : (Set.range x).ncard ≤ 4 := (Set.ncard_le_ncard hsub hS_fin).trans hS_card
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

/-- **Proper separation of non-strict and strict local non-global minimizers (Corollary of
Conjecture 5.8)**: assuming `Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture`, any point
`xStar` satisfying its degenerate second-order KKT hypotheses belongs to the local non-global
minimizer set while lying outside the strict local non-global minimizer set. -/
theorem exists_nonStrictLocalNonGlobalMin_of_conjecture
    (hConj : NonStrictLocalNonGlobalMinHomogQCQPConjecture.{u})
    {n : Type u} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ n,
      x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1)
    {xStar : EuclideanSpace ℝ n}
    (hx₁ : xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1) (hx₂ : xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1)
    {α β : ℝ} (hβ : 0 < β) (hstat : (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0)
    (hnot_psd : ¬ (A₀ + α • A₁ + β • A₂).PosSemidef)
    (hsoc : ∀ v : EuclideanSpace ℝ n,
      v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
        0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp)
    (hvBar : ∃ vBar : EuclideanSpace ℝ n,
      vBar ≠ 0 ∧ vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧ vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
        vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
        vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0) :
    let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
    let F : Set (EuclideanSpace ℝ n) :=
      {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
    xStar ∈ {x | IsLocalMinOn f F x ∧ ¬ IsMinOn f F x} ∧
      xStar ∉ {x | Optimization.IsStrictLocalMinOn f F x ∧ ¬ IsMinOn f F x} := by
  dsimp only
  obtain ⟨hloc, hnotmin, hnotstrict⟩ :=
    hConj hn hA₀ hA₁ hA₂ hPD hSlater hx₁ hx₂ hβ hstat hnot_psd hsoc hvBar
  exact ⟨⟨hloc, hnotmin⟩, fun hmem ↦ hnotstrict hmem.1⟩

/-- **Three-dimensional joint non-vacuity witness**: in `EuclideanSpace ℝ (Fin 3)`, explicit
symmetric matrices `A₀, A₁, A₂`, Slater point `x₀ = !₂[0, 0, 1]`, feasible candidate
`xStar = !₂[1, 0, 0]`, multipliers `(α, β) = (1, 1)`, and tangent direction `vBar = !₂[0, 1, 0]`
jointly satisfy Polyak's regularity assumptions and all hypotheses of
`Matrix.NonStrictLocalNonGlobalMinHomogQCQPConjecture`. -/
theorem exists_homogQCQP_conjecture_hypotheses_fin_three :
    ∃ (A₀ A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (xStar vBar : EuclideanSpace ℝ (Fin 3)) (α β : ℝ),
      A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧
      (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 3),
        x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) ∧
      xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 ∧
      xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1 ∧
      0 < β ∧
      (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 ∧
      ¬ (A₀ + α • A₁ + β • A₂).PosSemidef ∧
      (∀ v : EuclideanSpace ℝ (Fin 3),
        v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
          0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) ∧
      vBar ≠ 0 ∧
      vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0 := by
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -2 else if i = 1 ∧ j = 1 then -2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 else 0
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 1]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then -2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let vBar : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hcomb : A₀ + (1 : ℝ) • A₁ + (1 : ℝ) • A₂ = diagonal ![0, 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, A₁, A₂] <;> norm_num
  refine ⟨A₀, A₁, A₂, xStar, vBar, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zero_lt_one, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  · exact isSymm_diagonal _
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  · refine ⟨1, 0, ?_⟩
    have hId : (1 : ℝ) • A₁ + (0 : ℝ) • A₂ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂]
    rw [hId]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun u hu ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by by_contra! h; exact hu (funext h)
    rw [star_trivial, one_mulVec]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  · refine ⟨!₂[0, 0, 1], ?_, ?_⟩
    · simp [A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
    · simp [A₂, dotProduct, mulVec, Fin.sum_univ_three]; norm_num
  · simp [xStar, A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  · simp [xStar, A₂, dotProduct, mulVec, Fin.sum_univ_three]
  · rw [hcomb]; ext i; fin_cases i <;> simp [xStar, mulVec_diagonal]
  · intro hpsd
    have h2 : 0 ≤ star (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ
        (A₀ + (1 : ℝ) • A₁ + (1 : ℝ) • A₂) *ᵥ (![0, 0, 1] : Fin 3 → ℝ) :=
      hpsd.dotProduct_mulVec_nonneg (![0, 0, 1] : Fin 3 → ℝ)
    rw [hcomb] at h2
    simp [star_trivial, dotProduct, mulVec_diagonal, Fin.sum_univ_three] at h2
    linarith
  · intro v hv₁ hv₂
    have hv0 : v 0 = 0 := by
      simpa [xStar, A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three] using hv₁
    have hv2 : v 2 = 0 := by
      have h' : v 0 + v 2 = 0 := by
        simpa [xStar, A₂, dotProduct, mulVec, Fin.sum_univ_three] using hv₂
      linarith
    rw [hcomb]
    simp [dotProduct, mulVec_diagonal, Fin.sum_univ_three, hv2]
  · intro hv0
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hv0
    simp [vBar] at this
  · simp [vBar, xStar, A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  · simp [vBar, xStar, A₂, dotProduct, mulVec, Fin.sum_univ_three]
  · rw [hcomb]; simp [vBar, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  · simp [vBar, A₁, A₂, dotProduct, mulVec, Fin.sum_univ_three]

/-- **Necessity of Hessian indefiniteness in Conjecture 5.8**: without the condition
`¬ (A₀ + α • A₁ + β • A₂).PosSemidef`, the remaining hypotheses of Conjecture 5.8 do not rule out
global minimizers (even when LICQ and Polyak's regularity assumptions hold), as witnessed on
`Fin 3` by `A₁ = 1`, `A₂ = !![1, 0, 1; 0, 1, 0; 1, 0, 0]`, `A₀ = -A₂`, `x₀ = !₂[0, 0, 1]`,
`xStar = !₂[1, 0, 0]`, `(α, β) = (0, 1)`, and `vBar = !₂[0, 1, 0]`. -/
theorem not_nonStrictLocalNonGlobalMin_without_not_posSemidef_fin_three :
    ¬ (∀ {n : Type u} [Fintype n], 3 ≤ Fintype.card n →
        ∀ {A₀ A₁ A₂ : Matrix n n ℝ}, A₀.IsSymm → A₁.IsSymm → A₂.IsSymm →
          (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) →
          (∃ x₀ : EuclideanSpace ℝ n,
            x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1) →
          ∀ {xStar : EuclideanSpace ℝ n},
            xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 →
            xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1 →
            ∀ {α β : ℝ}, 0 < β →
              (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 →
              (∀ v : EuclideanSpace ℝ n,
                v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 →
                v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
                0 ≤ v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) →
              (∃ vBar : EuclideanSpace ℝ n,
                vBar ≠ 0 ∧
                vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
                vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0) →
              let f : EuclideanSpace ℝ n → ℝ := fun x ↦ x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp
              let F : Set (EuclideanSpace ℝ n) :=
                {x | x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1}
              IsLocalMinOn f F xStar ∧ ¬ IsMinOn f F xStar ∧
                ¬ Optimization.IsStrictLocalMinOn f F xStar) := by
  intro hconj
  let A₂raw : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  let A₁ : Matrix (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) ℝ := 1
  let A₂ : Matrix (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) ℝ :=
    Matrix.of fun i j ↦ A₂raw i.down j.down
  let A₀ : Matrix (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) ℝ := -A₂
  let x₀ : EuclideanSpace ℝ (ULift.{u} (Fin 3)) :=
    WithLp.toLp 2 fun i ↦ (![0, 0, 1] : Fin 3 → ℝ) i.down
  let xStar : EuclideanSpace ℝ (ULift.{u} (Fin 3)) :=
    WithLp.toLp 2 fun i ↦ (![1, 0, 0] : Fin 3 → ℝ) i.down
  let vBar : EuclideanSpace ℝ (ULift.{u} (Fin 3)) :=
    WithLp.toLp 2 fun i ↦ (![0, 1, 0] : Fin 3 → ℝ) i.down
  have hdot : ∀ (M : Matrix (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) ℝ)
      (a b : ULift.{u} (Fin 3) → ℝ),
      a ⬝ᵥ M *ᵥ b = (a ∘ ULift.up) ⬝ᵥ (Matrix.of fun i j ↦ M (ULift.up i) (ULift.up j)) *ᵥ
        (b ∘ ULift.up) := fun M a b ↦ by
    simp only [dotProduct, mulVec]
    refine Fintype.sum_equiv (Equiv.ulift (α := Fin 3)) _ _ fun i ↦ congr_arg (a i * ·) ?_
    exact Fintype.sum_equiv (Equiv.ulift (α := Fin 3)) _ _ fun j ↦ by simp [Equiv.ulift]
  have hA₁s : A₁.IsSymm := isSymm_one
  have hA₂s : A₂.IsSymm := by
    ext ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j <;> simp [A₂, A₂raw]
  have hA₀s : A₀.IsSymm := hA₂s.neg
  have hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef := by
    refine ⟨1, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun u hu ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i : ULift.{u} (Fin 3), u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    rw [star_trivial, one_mulVec]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hSlater : x₀.ofLp ⬝ᵥ A₁ *ᵥ x₀.ofLp = 1 ∧ x₀.ofLp ⬝ᵥ A₂ *ᵥ x₀.ofLp < 1 := by
    constructor
    · rw [hdot]; simp [A₁, x₀, dotProduct, mulVec, Fin.sum_univ_three]
    · rw [hdot]; simp [A₂, A₂raw, x₀, dotProduct, mulVec, Fin.sum_univ_three]
  have hx₁ : xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 := by
    rw [hdot]; simp [A₁, xStar, dotProduct, mulVec, Fin.sum_univ_three]
  have hx₂ : xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1 := by
    rw [hdot]; simp [A₂, A₂raw, xStar, dotProduct, mulVec, Fin.sum_univ_three]
  have hcomb : A₀ + (0 : ℝ) • A₁ + (1 : ℝ) • A₂ = 0 := by
    rw [zero_smul, add_zero, one_smul]
    exact neg_add_cancel A₂
  have hstat : (A₀ + (0 : ℝ) • A₁ + (1 : ℝ) • A₂) *ᵥ xStar.ofLp = 0 := by
    rw [hcomb, zero_mulVec]
  have hsoc : ∀ v : EuclideanSpace ℝ (ULift.{u} (Fin 3)),
      v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
      0 ≤ v.ofLp ⬝ᵥ (A₀ + (0 : ℝ) • A₁ + (1 : ℝ) • A₂) *ᵥ v.ofLp := by
    intro v _ _; rw [hcomb, zero_mulVec, dotProduct_zero]
  have hvBar : vBar ≠ 0 ∧ vBar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 ∧ vBar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ (A₀ + (0 : ℝ) • A₁ + (1 : ℝ) • A₂) *ᵥ vBar.ofLp = 0 ∧
      vBar.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ vBar.ofLp = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hv0
      have h1 := congr_arg (fun w : EuclideanSpace ℝ (ULift.{u} (Fin 3)) ↦ w ⟨1⟩) hv0
      simp [vBar] at h1
    · rw [hdot]; simp [A₁, vBar, xStar, dotProduct, mulVec, Fin.sum_univ_three]
    · rw [hdot]; simp [A₂, A₂raw, vBar, xStar, dotProduct, mulVec, Fin.sum_univ_three]
    · rw [hcomb, zero_mulVec, dotProduct_zero]
    · rw [hdot]; simp [A₁, A₂, A₂raw, vBar, dotProduct, mulVec, Fin.sum_univ_three]
  obtain ⟨_, hnot_min, _⟩ := hconj (n := ULift.{u} (Fin 3)) (by simp) hA₀s hA₁s hA₂s hPD
    ⟨x₀, hSlater⟩ hx₁ hx₂ zero_lt_one hstat hsoc ⟨vBar, hvBar⟩
  apply hnot_min
  intro y hy
  change xStar.ofLp ⬝ᵥ (-A₂) *ᵥ xStar.ofLp ≤ y.ofLp ⬝ᵥ (-A₂) *ᵥ y.ofLp
  rw [neg_mulVec, dotProduct_neg, neg_mulVec, dotProduct_neg, neg_le_neg_iff, hx₂]
  exact hy.2

end Conditional

end Matrix
