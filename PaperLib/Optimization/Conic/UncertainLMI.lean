module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Robust Counterpart of Uncertain Linear Matrix Inequalities

For finite index types `p`, `q`, `d` and real matrices, this module formalizes the exact global
uniform-multiplier robust counterpart equivalence for uncertain linear matrix inequalities (LMIs)
with unstructured spectral-norm ($\ell^2$ operator-norm) uncertainty (Ben-Tal, El Ghaoui, and
Nemirovski, *Robust Optimization*, Proposition 6.4.1), proved entirely under standard Lean axioms:

1. **Spectral-norm uncertainty ball**:
   `Matrix.l2UncertaintySet ρ = {Δ : Matrix p q ℝ | ‖Δ‖ ≤ ρ}` (under the scoped
   `Matrix.Norms.L2Operator` norm), together with membership at `0`, transpose invariance,
   quadratic and bilinear norm bounds, and rank-one attainment of the bilinear supremum
   (`Matrix.exists_mem_l2UncertaintySet_dotProduct_mulVec_eq`).
2. **Uncertain LMI and block robust counterpart**:
   `Matrix.uncertainLinearLMI A_hat L R Δ = A_hat + Lᵀ * Δ * R + Rᵀ * Δᵀ * L` and the symmetric
   `(p ⊕ d)`-block LMI
   `Matrix.robustCounterpartLMI A_hat L R ρ lam =
     fromBlocks (lam • 1) (ρ • L) (ρ • Lᵀ) (A_hat - lam • (Rᵀ * R))`,
   with symmetry and quadratic-form identities.
3. **Worst-case norm characterization**:
   `Matrix.forall_posSemidef_uncertainLinearLMI_iff` shows that for symmetric `A_hat` and `0 ≤ ρ`,
   `uncertainLinearLMI A_hat L R Δ` is positive semidefinite for all `Δ ∈ l2UncertaintySet ρ`
   if and only if `2 * ρ * √((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * √((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) ≤ z ⬝ᵥ A_hat *ᵥ z`
   for every `z : d → ℝ`.
4. **Sufficiency, Schur-complement equivalences, and exact global equivalence**:
   unconditional sufficiency
   (`Matrix.posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI`),
   positive-multiplier Schur-complement and Loewner characterizations
   (`Matrix.posSemidef_robustCounterpartLMI_iff_of_pos`,
   `Matrix.posSemidef_robustCounterpartLMI_iff_loewner_of_pos`), and the exact global equivalence
   `Matrix.forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI` under the sharp
   condition `ρ = 0 ∨ R ≠ 0`, proved via Cauchy--Schwarz and Yakubovich's homogeneous
   $\mathcal{S}$-lemma (`Matrix.sLemma_homog_iff`) on `p ⊕ d`.
5. **Non-vacuity and sharpness witnesses**:
   explicit `Fin 2` witnesses demonstrating both a nontrivial feasible robust LMI with `ρ > 0`,
   `L ≠ 0`, `R ≠ 0`, `lam > 0` (`Matrix.exists_uncertainLinearLMI_witness_fin_two`) and the
   necessity of `ρ = 0 ∨ R ≠ 0` (`Matrix.exists_uncertainLinearLMI_zero_R_sharpness_fin_two`).

## Main declarations

- `Matrix.l2UncertaintySet`, `Matrix.l2UncertaintySet_def`, `Matrix.zero_mem_l2UncertaintySet`,
  `Matrix.transpose_mem_l2UncertaintySet_iff`,
  `Matrix.mulVec_dotProduct_le_of_mem_l2UncertaintySet`,
  `Matrix.abs_dotProduct_mulVec_le_of_mem_l2UncertaintySet`,
  `Matrix.exists_mem_l2UncertaintySet_dotProduct_mulVec_eq`:
  spectral-norm uncertainty ball and bilinear attainment.
- `Matrix.uncertainLinearLMI`, `Matrix.uncertainLinearLMI_def`, `Matrix.uncertainLinearLMI_zero`,
  `Matrix.isSymm_uncertainLinearLMI`, `Matrix.dotProduct_uncertainLinearLMI_mulVec`:
  uncertain linear matrix inequality family and quadratic-form expansion.
- `Matrix.robustCounterpartLMI`, `Matrix.robustCounterpartLMI_def`,
  `Matrix.isSymm_robustCounterpartLMI`, `Matrix.sumElim_dotProduct_robustCounterpartLMI_mulVec`:
  block robust counterpart LMI and its block quadratic form.
- `Matrix.forall_posSemidef_uncertainLinearLMI_iff`:
  worst-case Euclidean norm characterization of robust positive semidefiniteness.
- `Matrix.posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI`,
  `Matrix.posSemidef_robustCounterpartLMI_iff_of_pos`,
  `Matrix.posSemidef_robustCounterpartLMI_iff_loewner_of_pos`,
  `Matrix.forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI`:
  sufficiency, Schur-complement equivalences, and exact global robust counterpart theorem.
- `Matrix.exists_uncertainLinearLMI_witness_fin_two`,
  `Matrix.exists_uncertainLinearLMI_zero_R_sharpness_fin_two`:
  `Fin 2` non-vacuity and boundary sharpness witnesses.

## References

* Joshua Pilipovsky, Panagiotis Tsiotras, *Data-Driven Robust Covariance Control for Uncertain
  Linear Systems*, arXiv:2312.05833 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix Set
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Matrix

/-! ### Private Euclidean Helpers -/

private lemma norm_toLp_sq_eq_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, pow_two]

private lemma norm_toLp_eq_sqrt_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (x ⬝ᵥ x) := by
  rw [← norm_toLp_sq_eq_dotProduct, Real.sqrt_sq (norm_nonneg _)]

private lemma inner_toLp_eq_dotProduct {n : Type*} [Fintype n] (x y : n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  rw [← norm_toLp_sq_eq_dotProduct]
  positivity

private lemma dotProduct_self_eq_zero_iff' {n : Type*} [Fintype n] {x : n → ℝ} :
    x ⬝ᵥ x = 0 ↔ x = 0 := by
  rw [← norm_toLp_sq_eq_dotProduct, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro hx
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hx
    simpa using hi
  · intro hx
    subst hx
    ext i
    simp

private lemma abs_dotProduct_le_sqrt_mul_sqrt {n : Type*} [Fintype n] (x y : n → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  rw [← inner_toLp_eq_dotProduct, ← norm_toLp_eq_sqrt_dotProduct, ← norm_toLp_eq_sqrt_dotProduct]
  exact abs_real_inner_le_norm _ _

private lemma dotProduct_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

/-! ### Spectral-Norm Uncertainty Ball -/

section UncertaintyBall

variable {p q : Type*}

/-- The closed spectral-norm ($\ell^2$ operator-norm) ball of radius `ρ` in `Matrix p q ℝ`. -/
def l2UncertaintySet [Fintype p] [Fintype q] [DecidableEq q] (ρ : ℝ) : Set (Matrix p q ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  exact {Δ | ‖Δ‖ ≤ ρ}

/-- Definitional expansion of `Matrix.l2UncertaintySet`. -/
lemma l2UncertaintySet_def [Fintype p] [Fintype q] [DecidableEq q] (ρ : ℝ) :
    l2UncertaintySet (p := p) (q := q) ρ =
      (by open scoped Matrix.Norms.L2Operator in exact {Δ | ‖Δ‖ ≤ ρ}) := by
  rfl

/-- The zero matrix lies in `l2UncertaintySet ρ` whenever `0 ≤ ρ`. -/
lemma zero_mem_l2UncertaintySet [Fintype p] [Fintype q] [DecidableEq q] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Matrix p q ℝ) ∈ l2UncertaintySet (p := p) (q := q) ρ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2UncertaintySet_def, Set.mem_ofPred_eq, norm_zero]
  exact hρ

/-- Membership in `l2UncertaintySet ρ` is invariant under negation. -/
private lemma neg_mem_l2UncertaintySet [Fintype p] [Fintype q] [DecidableEq q] {ρ : ℝ}
    {Δ : Matrix p q ℝ} (hΔ : Δ ∈ l2UncertaintySet (p := p) (q := q) ρ) :
    -Δ ∈ l2UncertaintySet (p := p) (q := q) ρ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2UncertaintySet_def, Set.mem_ofPred_eq] at hΔ ⊢
  rwa [norm_neg]

/-- Membership in `l2UncertaintySet ρ` is invariant under transposition. -/
lemma transpose_mem_l2UncertaintySet_iff [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {ρ : ℝ} {Δ : Matrix p q ℝ} :
    Δᵀ ∈ l2UncertaintySet (p := q) (q := p) ρ ↔ Δ ∈ l2UncertaintySet (p := p) (q := q) ρ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2UncertaintySet_def, l2UncertaintySet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Quadratic $\ell^2$ bound for a matrix in `l2UncertaintySet ρ`. -/
theorem mulVec_dotProduct_le_of_mem_l2UncertaintySet [Fintype p] [Fintype q] [DecidableEq q]
    {ρ : ℝ} {Δ : Matrix p q ℝ} (hΔ : Δ ∈ l2UncertaintySet (p := p) (q := q) ρ) (y : q → ℝ) :
    (Δ *ᵥ y) ⬝ᵥ (Δ *ᵥ y) ≤ ρ ^ 2 * (y ⬝ᵥ y) := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2UncertaintySet_def, Set.mem_ofPred_eq] at hΔ
  have hmul : ‖WithLp.toLp 2 (Δ *ᵥ y)‖ ≤ ‖Δ‖ * ‖WithLp.toLp 2 y‖ :=
    Δ.l2_opNorm_mulVec (WithLp.toLp 2 y)
  have hbound : ‖WithLp.toLp 2 (Δ *ᵥ y)‖ ≤ ρ * ‖WithLp.toLp 2 y‖ :=
    hmul.trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _))
  have hsq := sq_le_sq₀ (norm_nonneg _) (mul_nonneg ((norm_nonneg Δ).trans hΔ) (norm_nonneg _))
    |>.mpr hbound
  simpa [norm_toLp_sq_eq_dotProduct, mul_pow] using hsq

/-- Bilinear Cauchy--Schwarz / operator-norm bound for a matrix in `l2UncertaintySet ρ`. -/
theorem abs_dotProduct_mulVec_le_of_mem_l2UncertaintySet [Fintype p] [Fintype q] [DecidableEq q]
    {ρ : ℝ} {Δ : Matrix p q ℝ} (hΔ : Δ ∈ l2UncertaintySet (p := p) (q := q) ρ)
    (x : p → ℝ) (y : q → ℝ) :
    |x ⬝ᵥ (Δ *ᵥ y)| ≤ ρ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  open scoped Matrix.Norms.L2Operator in
  have hcs := abs_dotProduct_le_sqrt_mul_sqrt x (Δ *ᵥ y)
  have hmv := mulVec_dotProduct_le_of_mem_l2UncertaintySet hΔ y
  have hρ : 0 ≤ ρ :=
    (norm_nonneg Δ).trans (by rwa [l2UncertaintySet_def, Set.mem_ofPred_eq] at hΔ)
  have hsqrt : Real.sqrt ((Δ *ᵥ y) ⬝ᵥ (Δ *ᵥ y)) ≤ ρ * Real.sqrt (y ⬝ᵥ y) := by
    calc Real.sqrt ((Δ *ᵥ y) ⬝ᵥ (Δ *ᵥ y))
        ≤ Real.sqrt (ρ ^ 2 * (y ⬝ᵥ y)) := Real.sqrt_le_sqrt hmv
      _ = Real.sqrt (ρ ^ 2) * Real.sqrt (y ⬝ᵥ y) := Real.sqrt_mul (sq_nonneg ρ) _
      _ = ρ * Real.sqrt (y ⬝ᵥ y) := by rw [Real.sqrt_sq hρ]
  calc |x ⬝ᵥ (Δ *ᵥ y)|
      ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt ((Δ *ᵥ y) ⬝ᵥ (Δ *ᵥ y)) := hcs
    _ ≤ Real.sqrt (x ⬝ᵥ x) * (ρ * Real.sqrt (y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = ρ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by ring

/-- Rank-one attainment of the bilinear supremum over `l2UncertaintySet ρ`. -/
theorem exists_mem_l2UncertaintySet_dotProduct_mulVec_eq [Fintype p] [Fintype q] [DecidableEq q]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : p → ℝ) (y : q → ℝ) :
    ∃ Δ ∈ l2UncertaintySet (p := p) (q := q) ρ,
      x ⬝ᵥ (Δ *ᵥ y) = ρ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  open scoped Matrix.Norms.L2Operator in
  by_cases hx : x ⬝ᵥ x = 0
  · refine ⟨0, zero_mem_l2UncertaintySet hρ, ?_⟩
    simp [hx]
  · by_cases hy : y ⬝ᵥ y = 0
    · refine ⟨0, zero_mem_l2UncertaintySet hρ, ?_⟩
      simp [hy]
    · have hxx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dotProduct_self_nonneg' x) (Ne.symm hx)
      have hyy_pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (dotProduct_self_nonneg' y) (Ne.symm hy)
      set nx : ℝ := Real.sqrt (x ⬝ᵥ x)
      set ny : ℝ := Real.sqrt (y ⬝ᵥ y)
      have hnx_pos : 0 < nx := Real.sqrt_pos.mpr hxx_pos
      have hny_pos : 0 < ny := Real.sqrt_pos.mpr hyy_pos
      set c : ℝ := ρ / (nx * ny)
      have hc_nonneg : 0 ≤ c := div_nonneg hρ (mul_nonneg hnx_pos.le hny_pos.le)
      let Δ : Matrix p q ℝ := Matrix.of fun i j ↦ c * x i * y j
      have hΔ_mulVec : ∀ v : q → ℝ, Δ *ᵥ v = (c * (y ⬝ᵥ v)) • x := by
        intro v
        ext i
        simp only [Δ, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hΔ_mem : Δ ∈ l2UncertaintySet (p := p) (q := q) ρ := by
        rw [l2UncertaintySet_def, Set.mem_ofPred_eq, Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ hρ fun v ↦ ?_
        have hlin :
            ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := p) (n := q)).trans
              LinearMap.toContinuousLinearMap) Δ v =
            (c * (y ⬝ᵥ v.ofLp)) • WithLp.toLp 2 x := by
          simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, hΔ_mulVec]
          rfl
        rw [hlin, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nonneg,
          norm_toLp_eq_sqrt_dotProduct]
        have hv : Real.sqrt (v.ofLp ⬝ᵥ v.ofLp) = ‖v‖ := by
          rw [← norm_toLp_eq_sqrt_dotProduct]
        have hcs : |y ⬝ᵥ v.ofLp| ≤ ny * ‖v‖ := by
          simpa [ny, hv] using abs_dotProduct_le_sqrt_mul_sqrt y v.ofLp
        calc c * |y ⬝ᵥ v.ofLp| * nx
            ≤ c * (ny * ‖v‖) * nx := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcs hc_nonneg) hnx_pos.le
          _ = ρ * ‖v‖ := by
              dsimp only [c]
              field_simp [hnx_pos.ne', hny_pos.ne']
      refine ⟨Δ, hΔ_mem, ?_⟩
      rw [hΔ_mulVec, dotProduct_smul, smul_eq_mul]
      have hnx_sq : nx ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hxx_pos.le
      have hny_sq : ny ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hyy_pos.le
      rw [← hnx_sq, ← hny_sq]
      dsimp only [c]
      field_simp [hnx_pos.ne', hny_pos.ne']

end UncertaintyBall

/-! ### Uncertain LMI and Block Robust Counterpart -/

section UncertainAndRobustLMI

variable {p q d : Type*}

/-- The unstructured uncertain linear matrix inequality perturbation
`A_hat + Lᵀ * Δ * R + Rᵀ * Δᵀ * L`. -/
def uncertainLinearLMI [Fintype p] [Fintype q]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (Δ : Matrix p q ℝ) :
    Matrix d d ℝ :=
  A_hat + Lᵀ * Δ * R + Rᵀ * Δᵀ * L

/-- Definitional expansion of `Matrix.uncertainLinearLMI`. -/
lemma uncertainLinearLMI_def [Fintype p] [Fintype q]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (Δ : Matrix p q ℝ) :
    uncertainLinearLMI A_hat L R Δ = A_hat + Lᵀ * Δ * R + Rᵀ * Δᵀ * L := by
  rfl

/-- Evaluating `Matrix.uncertainLinearLMI` at zero uncertainty recovers the nominal matrix. -/
@[simp, grind =]
lemma uncertainLinearLMI_zero [Fintype p] [Fintype q]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) :
    uncertainLinearLMI A_hat L R 0 = A_hat := by
  simp [uncertainLinearLMI_def]

/-- Symmetry of `Matrix.uncertainLinearLMI` whenever the nominal matrix `A_hat` is symmetric. -/
theorem isSymm_uncertainLinearLMI [Fintype p] [Fintype q]
    {A_hat : Matrix d d ℝ} (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    (Δ : Matrix p q ℝ) :
    (uncertainLinearLMI A_hat L R Δ).IsSymm := by
  rw [uncertainLinearLMI_def, Matrix.IsSymm, transpose_add, transpose_add, transpose_mul,
    transpose_mul, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    transpose_transpose, hA.eq, Matrix.mul_assoc, Matrix.mul_assoc, add_assoc,
    add_comm (Rᵀ * (Δᵀ * L)), ← add_assoc]

/-- Quadratic-form expansion of `Matrix.uncertainLinearLMI`. -/
theorem dotProduct_uncertainLinearLMI_mulVec [Fintype p] [Fintype q] [Fintype d]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (Δ : Matrix p q ℝ)
    (z : d → ℝ) :
    z ⬝ᵥ (uncertainLinearLMI A_hat L R Δ) *ᵥ z =
      z ⬝ᵥ A_hat *ᵥ z + 2 * ((L *ᵥ z) ⬝ᵥ (Δ *ᵥ (R *ᵥ z))) := by
  rw [uncertainLinearLMI_def, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
  have h1 : z ⬝ᵥ (Lᵀ * Δ * R) *ᵥ z = (L *ᵥ z) ⬝ᵥ (Δ *ᵥ (R *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm]
  have h2 : z ⬝ᵥ (Rᵀ * Δᵀ * L) *ᵥ z = (L *ᵥ z) ⬝ᵥ (Δ *ᵥ (R *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm, dotProduct_transpose_mulVec]
  rw [h1, h2]
  ring

/-- The `(p ⊕ d)`-block robust counterpart LMI
`fromBlocks (lam • 1) (ρ • L) (ρ • Lᵀ) (A_hat - lam • (Rᵀ * R))`. -/
def robustCounterpartLMI [DecidableEq p] [Fintype q]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (ρ lam : ℝ) :
    Matrix (p ⊕ d) (p ⊕ d) ℝ :=
  Matrix.fromBlocks (lam • (1 : Matrix p p ℝ)) (ρ • L) (ρ • Lᵀ) (A_hat - lam • (Rᵀ * R))

/-- Definitional expansion of `Matrix.robustCounterpartLMI`. -/
lemma robustCounterpartLMI_def [DecidableEq p] [Fintype q]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (ρ lam : ℝ) :
    robustCounterpartLMI A_hat L R ρ lam =
      Matrix.fromBlocks (lam • (1 : Matrix p p ℝ)) (ρ • L) (ρ • Lᵀ) (A_hat - lam • (Rᵀ * R)) := by
  rfl

/-- Symmetry of `Matrix.robustCounterpartLMI` whenever `A_hat` is symmetric. -/
theorem isSymm_robustCounterpartLMI [DecidableEq p] [Fintype q]
    {A_hat : Matrix d d ℝ} (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    (ρ lam : ℝ) :
    (robustCounterpartLMI A_hat L R ρ lam).IsSymm := by
  rw [robustCounterpartLMI_def, Matrix.IsSymm, fromBlocks_transpose, transpose_smul,
    transpose_one, transpose_smul, transpose_smul, transpose_transpose, transpose_sub,
    transpose_smul, transpose_mul, transpose_transpose, hA.eq]

/-- Recovering symmetry of `A_hat` from symmetry of `Matrix.robustCounterpartLMI`. -/
private lemma isSymm_of_isSymm_robustCounterpartLMI [DecidableEq p] [Fintype q]
    {A_hat : Matrix d d ℝ} {L : Matrix p d ℝ} {R : Matrix q d ℝ} {ρ lam : ℝ}
    (h : (robustCounterpartLMI A_hat L R ρ lam).IsSymm) :
    A_hat.IsSymm := by
  have h22 : (A_hat - lam • (Rᵀ * R)).IsSymm := by
    ext i j
    have hij := congrFun (congrFun h.eq (Sum.inr i)) (Sum.inr j)
    simpa [robustCounterpartLMI_def] using hij
  have hRR : (lam • (Rᵀ * R)).IsSymm := by
    rw [Matrix.IsSymm, transpose_smul, transpose_mul, transpose_transpose]
  rw [← sub_add_cancel A_hat (lam • (Rᵀ * R)), Matrix.IsSymm, transpose_add, h22.eq, hRR.eq]

/-- Quadratic-form expansion of `Matrix.robustCounterpartLMI` on `w ⊕ᵥ z`. -/
theorem sumElim_dotProduct_robustCounterpartLMI_mulVec [Fintype p] [DecidableEq p] [Fintype q]
    [Fintype d] (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (ρ lam : ℝ)
    (w : p → ℝ) (z : d → ℝ) :
    (w ⊕ᵥ z) ⬝ᵥ (robustCounterpartLMI A_hat L R ρ lam) *ᵥ (w ⊕ᵥ z) =
      lam * (w ⬝ᵥ w) + 2 * ρ * (w ⬝ᵥ (L *ᵥ z)) + z ⬝ᵥ A_hat *ᵥ z -
        lam * ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) := by
  rw [robustCounterpartLMI_def, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, one_mulVec, sub_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mul_self_mulVec]
  rw [dotProduct_transpose_mulVec L z w]
  ring

end UncertainAndRobustLMI

/-! ### Worst-Case Norm Characterization and Robust Counterpart Equivalences -/

section RobustCounterpart

variable {p q d : Type*}

/-- Exact worst-case Euclidean norm characterization of robust positive semidefiniteness for
`Matrix.uncertainLinearLMI` over `Matrix.l2UncertaintySet ρ`. -/
theorem forall_posSemidef_uncertainLinearLMI_iff [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype d] {A_hat : Matrix d d ℝ} (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ Δ ∈ l2UncertaintySet (p := p) (q := q) ρ,
      (uncertainLinearLMI A_hat L R Δ).PosSemidef) ↔
      ∀ z : d → ℝ,
        2 * ρ * Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) ≤
          z ⬝ᵥ A_hat *ᵥ z := by
  constructor
  · intro h z
    obtain ⟨Δ, hΔ, hEq⟩ :=
      exists_mem_l2UncertaintySet_dotProduct_mulVec_eq (p := p) (q := q) hρ (L *ᵥ z) (R *ᵥ z)
    have hneg : -Δ ∈ l2UncertaintySet (p := p) (q := q) ρ := neg_mem_l2UncertaintySet hΔ
    have hpsd := (posSemidef_iff_dotProduct_mulVec.mp (h (-Δ) hneg)).2 z
    rw [star_trivial, dotProduct_uncertainLinearLMI_mulVec, neg_mulVec, dotProduct_neg, hEq] at hpsd
    linarith
  · intro h Δ hΔ
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_iff_isSymm.mpr (isSymm_uncertainLinearLMI hA L R Δ), fun z ↦ ?_⟩
    rw [star_trivial, dotProduct_uncertainLinearLMI_mulVec]
    have habs := abs_dotProduct_mulVec_le_of_mem_l2UncertaintySet hΔ (L *ᵥ z) (R *ᵥ z)
    have hlow : -(ρ * Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z))) ≤
        (L *ᵥ z) ⬝ᵥ (Δ *ᵥ (R *ᵥ z)) := (abs_le.mp habs).1
    have hz := h z
    linarith

/-- Unconditional sufficiency of the block robust counterpart LMI: if
`robustCounterpartLMI A_hat L R ρ lam` is positive semidefinite with `0 ≤ lam`, then
`uncertainLinearLMI A_hat L R Δ` is positive semidefinite for every `Δ ∈ l2UncertaintySet ρ`. -/
theorem posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Finite d]
    {A_hat : Matrix d d ℝ} {L : Matrix p d ℝ} {R : Matrix q d ℝ} {ρ lam : ℝ}
    (hlam : 0 ≤ lam) (hRC : (robustCounterpartLMI A_hat L R ρ lam).PosSemidef)
    {Δ : Matrix p q ℝ} (hΔ : Δ ∈ l2UncertaintySet (p := p) (q := q) ρ) :
    (uncertainLinearLMI A_hat L R Δ).PosSemidef := by
  cases nonempty_fintype d
  open scoped Matrix.Norms.L2Operator in
  have hA : A_hat.IsSymm := isSymm_of_isSymm_robustCounterpartLMI hRC.isHermitian.isSymm
  have hρ : 0 ≤ ρ :=
    (norm_nonneg Δ).trans (by rwa [l2UncertaintySet_def, Set.mem_ofPred_eq] at hΔ)
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (isSymm_uncertainLinearLMI hA L R Δ), fun z ↦ ?_⟩
  rw [star_trivial, dotProduct_uncertainLinearLMI_mulVec]
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · have hΔ0 : Δ = 0 := by
      rw [l2UncertaintySet_def, Set.mem_ofPred_eq] at hΔ
      exact norm_eq_zero.mp (le_antisymm hΔ (norm_nonneg Δ))
    subst hΔ0
    have h0 := (posSemidef_iff_dotProduct_mulVec.mp hRC).2 ((0 : p → ℝ) ⊕ᵥ z)
    rw [star_trivial, sumElim_dotProduct_robustCounterpartLMI_mulVec] at h0
    have hRR : 0 ≤ lam * ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) := mul_nonneg hlam (dotProduct_self_nonneg' _)
    simp only [zero_mulVec, dotProduct_zero, mul_zero, zero_add] at h0 ⊢
    linarith
  · set w : p → ℝ := ρ⁻¹ • (Δ *ᵥ (R *ᵥ z))
    have hquad := (posSemidef_iff_dotProduct_mulVec.mp hRC).2 (w ⊕ᵥ z)
    rw [star_trivial, sumElim_dotProduct_robustCounterpartLMI_mulVec] at hquad
    have hw_norm : w ⬝ᵥ w ≤ (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
      have hmv := mulVec_dotProduct_le_of_mem_l2UncertaintySet hΔ (R *ᵥ z)
      have hw_eq : w ⬝ᵥ w = (ρ ^ 2)⁻¹ * ((Δ *ᵥ (R *ᵥ z)) ⬝ᵥ (Δ *ᵥ (R *ᵥ z))) := by
        simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hw_eq]
      calc (ρ ^ 2)⁻¹ * ((Δ *ᵥ (R *ᵥ z)) ⬝ᵥ (Δ *ᵥ (R *ᵥ z)))
          ≤ (ρ ^ 2)⁻¹ * (ρ ^ 2 * ((R *ᵥ z) ⬝ᵥ (R *ᵥ z))) :=
            mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (sq_nonneg ρ))
        _ = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
            field_simp [hρ_pos.ne']
    have hcross : 2 * ρ * (w ⬝ᵥ (L *ᵥ z)) = 2 * ((L *ᵥ z) ⬝ᵥ (Δ *ᵥ (R *ᵥ z))) := by
      simp only [w, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm (Δ *ᵥ (R *ᵥ z)) (L *ᵥ z)]
      field_simp [hρ_pos.ne']
    have hlam_le : lam * (w ⬝ᵥ w) ≤ lam * ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) :=
      mul_le_mul_of_nonneg_left hw_norm hlam
    linarith

/-- Schur-complement equivalence for `Matrix.robustCounterpartLMI` when the multiplier `lam` is
strictly positive. -/
theorem posSemidef_robustCounterpartLMI_iff_of_pos [Fintype p] [DecidableEq p] [Fintype q]
    [Finite d] {A_hat : Matrix d d ℝ} (L : Matrix p d ℝ) (R : Matrix q d ℝ) {ρ lam : ℝ}
    (hlam : 0 < lam) :
    (robustCounterpartLMI A_hat L R ρ lam).PosSemidef ↔
      (A_hat - lam • (Rᵀ * R) - (ρ ^ 2 / lam) • (Lᵀ * L)).PosSemidef := by
  cases nonempty_fintype d
  have hcomplete : ∀ (w : p → ℝ) (z : d → ℝ),
      (w ⊕ᵥ z) ⬝ᵥ (robustCounterpartLMI A_hat L R ρ lam) *ᵥ (w ⊕ᵥ z) =
        lam * ((w + (ρ / lam) • (L *ᵥ z)) ⬝ᵥ (w + (ρ / lam) • (L *ᵥ z))) +
          z ⬝ᵥ (A_hat - lam • (Rᵀ * R) - (ρ ^ 2 / lam) • (Lᵀ * L)) *ᵥ z := by
    intro w z
    rw [sumElim_dotProduct_robustCounterpartLMI_mulVec]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_mul_self_mulVec]
    rw [dotProduct_comm (L *ᵥ z) w]
    field_simp [hlam.ne']
    ring
  constructor
  · intro hRC
    have hA : A_hat.IsSymm := isSymm_of_isSymm_robustCounterpartLMI hRC.isHermitian.isSymm
    have hS_symm : (A_hat - lam • (Rᵀ * R) - (ρ ^ 2 / lam) • (Lᵀ * L)).IsSymm := by
      rw [Matrix.IsSymm, transpose_sub, transpose_sub, transpose_smul, transpose_smul,
        transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, hA.eq]
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hS_symm, fun z ↦ ?_⟩
    have h0 := (posSemidef_iff_dotProduct_mulVec.mp hRC).2 ((-(ρ / lam) • (L *ᵥ z)) ⊕ᵥ z)
    rw [star_trivial, hcomplete] at h0
    have hcancel : -(ρ / lam) • (L *ᵥ z) + (ρ / lam) • (L *ᵥ z) = 0 := by
      rw [neg_smul, neg_add_cancel]
    rw [hcancel, dotProduct_zero, mul_zero, zero_add] at h0
    simpa [star_trivial] using h0
  · intro hS
    have hA : A_hat.IsSymm := by
      have hS_symm := hS.isHermitian.isSymm
      have hRR : (lam • (Rᵀ * R)).IsSymm := by
        rw [Matrix.IsSymm, transpose_smul, transpose_mul, transpose_transpose]
      have hLL : ((ρ ^ 2 / lam) • (Lᵀ * L)).IsSymm := by
        rw [Matrix.IsSymm, transpose_smul, transpose_mul, transpose_transpose]
      have hsum :
          (A_hat - lam • (Rᵀ * R) - (ρ ^ 2 / lam) • (Lᵀ * L)) +
            (ρ ^ 2 / lam) • (Lᵀ * L) + lam • (Rᵀ * R) = A_hat := by
        abel
      rw [← hsum, Matrix.IsSymm, transpose_add, transpose_add, hS_symm.eq, hLL.eq, hRR.eq]
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_iff_isSymm.mpr (isSymm_robustCounterpartLMI hA L R ρ lam), fun x ↦ ?_⟩
    rw [star_trivial, ← Sum.elim_comp_inl_inr x, hcomplete]
    have h1 : 0 ≤ lam * (((x ∘ Sum.inl) + (ρ / lam) • (L *ᵥ (x ∘ Sum.inr))) ⬝ᵥ
        ((x ∘ Sum.inl) + (ρ / lam) • (L *ᵥ (x ∘ Sum.inr)))) :=
      mul_nonneg hlam.le (dotProduct_self_nonneg' _)
    have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ
        (A_hat - lam • (Rᵀ * R) - (ρ ^ 2 / lam) • (Lᵀ * L)) *ᵥ (x ∘ Sum.inr) := by
      simpa [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp hS).2 (x ∘ Sum.inr)
    linarith

/-- Loewner-order Schur-complement equivalence for `Matrix.robustCounterpartLMI` when `0 < lam`. -/
theorem posSemidef_robustCounterpartLMI_iff_loewner_of_pos [Fintype p] [DecidableEq p] [Fintype q]
    [Finite d] {A_hat : Matrix d d ℝ} (L : Matrix p d ℝ) (R : Matrix q d ℝ) {ρ lam : ℝ}
    (hlam : 0 < lam) :
    (robustCounterpartLMI A_hat L R ρ lam).PosSemidef ↔
      lam • (Rᵀ * R) + (ρ ^ 2 / lam) • (Lᵀ * L) ≤ A_hat := by
  rw [posSemidef_robustCounterpartLMI_iff_of_pos L R hlam, Matrix.le_iff, sub_add_eq_sub_sub]

/-- Cauchy--Schwarz reformulation of the worst-case Euclidean norm bound as a homogeneous
quadratic implication on `(w, z) ∈ (p → ℝ) × (d → ℝ)`. -/
private lemma worstCase_norm_iff_quad_imp [Fintype p] [Fintype q] [Fintype d]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ z : d → ℝ,
        2 * ρ * Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) ≤
          z ⬝ᵥ A_hat *ᵥ z) ↔
      (∀ (w : p → ℝ) (z : d → ℝ),
        w ⬝ᵥ w ≤ (R *ᵥ z) ⬝ᵥ (R *ᵥ z) →
          0 ≤ z ⬝ᵥ A_hat *ᵥ z + 2 * ρ * (w ⬝ᵥ (L *ᵥ z))) := by
  constructor
  · intro h w z hw
    have hcs := abs_dotProduct_le_sqrt_mul_sqrt w (L *ᵥ z)
    have hsqrt_w : Real.sqrt (w ⬝ᵥ w) ≤ Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) := Real.sqrt_le_sqrt hw
    have hbound : -(w ⬝ᵥ (L *ᵥ z)) ≤
        Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) := by
      have h1 : -(w ⬝ᵥ (L *ᵥ z)) ≤ |w ⬝ᵥ (L *ᵥ z)| := neg_le_abs _
      calc -(w ⬝ᵥ (L *ᵥ z))
          ≤ Real.sqrt (w ⬝ᵥ w) * Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) := h1.trans hcs
        _ ≤ Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) * Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) :=
            mul_le_mul_of_nonneg_right hsqrt_w (Real.sqrt_nonneg _)
        _ = Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) := mul_comm _ _
    have h2 : 2 * ρ * (-(w ⬝ᵥ (L *ᵥ z))) ≤
        2 * ρ * (Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    have hz := h z
    linarith
  · intro h z
    by_cases hL : (L *ᵥ z) ⬝ᵥ (L *ᵥ z) = 0
    · have h0 := h 0 z (by simpa using dotProduct_self_nonneg' (R *ᵥ z))
      simp only [zero_dotProduct, mul_zero, add_zero] at h0
      simpa [hL] using h0
    · by_cases hR : (R *ᵥ z) ⬝ᵥ (R *ᵥ z) = 0
      · have h0 := h 0 z (by simpa using dotProduct_self_nonneg' (R *ᵥ z))
        simp only [zero_dotProduct, mul_zero, add_zero] at h0
        simpa [hR] using h0
      · have hL_pos : 0 < (L *ᵥ z) ⬝ᵥ (L *ᵥ z) :=
          lt_of_le_of_ne (dotProduct_self_nonneg' _) (Ne.symm hL)
        have hR_pos : 0 < (R *ᵥ z) ⬝ᵥ (R *ᵥ z) :=
          lt_of_le_of_ne (dotProduct_self_nonneg' _) (Ne.symm hR)
        set nL : ℝ := Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z))
        set nR : ℝ := Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z))
        have hnL_pos : 0 < nL := Real.sqrt_pos.mpr hL_pos
        have hnR_pos : 0 < nR := Real.sqrt_pos.mpr hR_pos
        set w : p → ℝ := (-(nR / nL)) • (L *ᵥ z)
        have hw_eq : w ⬝ᵥ w = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
          simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          have hL_sq : nL ^ 2 = (L *ᵥ z) ⬝ᵥ (L *ᵥ z) := Real.sq_sqrt hL_pos.le
          have hR_sq : nR ^ 2 = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := Real.sq_sqrt hR_pos.le
          rw [← hL_sq, ← hR_sq]
          field_simp [hnL_pos.ne']
        have hcross : w ⬝ᵥ (L *ᵥ z) = -(nL * nR) := by
          simp only [w, smul_dotProduct, smul_eq_mul]
          have hL_sq : nL ^ 2 = (L *ᵥ z) ⬝ᵥ (L *ᵥ z) := Real.sq_sqrt hL_pos.le
          rw [← hL_sq]
          field_simp [hnL_pos.ne']
        have h0 := h w z hw_eq.le
        rw [hcross] at h0
        linarith

/-- **Global Robust Counterpart Equivalence for Uncertain LMIs** (Ben-Tal, El Ghaoui, and
Nemirovski, *Robust Optimization*, Proposition 6.4.1):
for symmetric `A_hat`, radius `ρ ≥ 0`, and under the sharp nondegeneracy condition `ρ = 0 ∨ R ≠ 0`,
`A_hat + Lᵀ * Δ * R + Rᵀ * Δᵀ * L` is positive semidefinite for all `Δ` with `‖Δ‖ ≤ ρ` if and only
if there exists a uniform scalar multiplier `lam ≥ 0` such that
`robustCounterpartLMI A_hat L R ρ lam` is positive semidefinite. -/
theorem forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Finite d]
    {A_hat : Matrix d d ℝ} (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ = 0 ∨ R ≠ 0) :
    (∀ Δ ∈ l2UncertaintySet (p := p) (q := q) ρ,
      (uncertainLinearLMI A_hat L R Δ).PosSemidef) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (robustCounterpartLMI A_hat L R ρ lam).PosSemidef := by
  cases nonempty_fintype d
  rcases hR with rfl | hR_ne
  · constructor
    · intro h
      refine ⟨0, le_refl 0, ?_⟩
      have hA_psd : A_hat.PosSemidef := by
        simpa [uncertainLinearLMI_zero] using h 0 (zero_mem_l2UncertaintySet (le_refl 0))
      refine posSemidef_iff_dotProduct_mulVec.mpr
        ⟨isHermitian_iff_isSymm.mpr (isSymm_robustCounterpartLMI hA L R 0 0), fun x ↦ ?_⟩
      rw [star_trivial, ← Sum.elim_comp_inl_inr x, sumElim_dotProduct_robustCounterpartLMI_mulVec]
      simpa [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp hA_psd).2 (x ∘ Sum.inr)
    · rintro ⟨lam, hlam, hRC⟩ Δ hΔ
      exact posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI hlam hRC hΔ
  · rw [forall_posSemidef_uncertainLinearLMI_iff hA L R hρ,
      worstCase_norm_iff_quad_imp A_hat L R hρ]
    let M : Matrix (p ⊕ d) (p ⊕ d) ℝ :=
      Matrix.fromBlocks (0 : Matrix p p ℝ) (-(ρ • L)) (-(ρ • Lᵀ)) (-A_hat)
    let N : Matrix (p ⊕ d) (p ⊕ d) ℝ :=
      Matrix.fromBlocks (1 : Matrix p p ℝ) 0 0 (-(Rᵀ * R))
    have hM_symm : M.IsSymm := by
      dsimp only [M]
      rw [Matrix.IsSymm, fromBlocks_transpose, transpose_zero, transpose_neg, transpose_neg,
        transpose_neg, transpose_smul, transpose_smul, transpose_transpose, hA.eq]
    have hN_symm : N.IsSymm := by
      dsimp only [N]
      rw [Matrix.IsSymm, fromBlocks_transpose, transpose_one, transpose_zero, transpose_zero,
        transpose_neg, transpose_mul, transpose_transpose]
    have hM_quad : ∀ (w : p → ℝ) (z : d → ℝ),
        (w ⊕ᵥ z) ⬝ᵥ M *ᵥ (w ⊕ᵥ z) = -(z ⬝ᵥ A_hat *ᵥ z + 2 * ρ * (w ⬝ᵥ (L *ᵥ z))) := by
      intro w z
      dsimp only [M]
      rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, neg_mulVec,
        smul_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_transpose_mulVec L z w]
      ring
    have hN_quad : ∀ (w : p → ℝ) (z : d → ℝ),
        (w ⊕ᵥ z) ⬝ᵥ N *ᵥ (w ⊕ᵥ z) = w ⬝ᵥ w - (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
      intro w z
      dsimp only [N]
      rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      simp [neg_mulVec, dotProduct_neg, dotProduct_mul_self_mulVec, sub_eq_add_neg]
    have hSlater : ∃ x₀ : p ⊕ d → ℝ, x₀ ⬝ᵥ N *ᵥ x₀ < 0 := by
      classical
      have hex : ∃ i j, R i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hR_ne (Matrix.ext fun i j ↦ hall i j)
      rcases hex with ⟨i, j, hij⟩
      let z₀ : d → ℝ := Pi.single j (1 : ℝ)
      refine ⟨(0 : p → ℝ) ⊕ᵥ z₀, ?_⟩
      rw [hN_quad, zero_dotProduct, zero_sub, neg_lt_zero]
      have hRz_ne : R *ᵥ z₀ ≠ 0 := by
        intro h0
        have hi : R i j = 0 := by
          simpa [z₀, mulVec_single] using congrFun h0 i
        exact hij hi
      exact lt_of_le_of_ne (dotProduct_self_nonneg' _)
        (Ne.symm (mt dotProduct_self_eq_zero_iff'.mp hRz_ne))
    have hquad_iff :
        (∀ (w : p → ℝ) (z : d → ℝ),
          w ⬝ᵥ w ≤ (R *ᵥ z) ⬝ᵥ (R *ᵥ z) →
            0 ≤ z ⬝ᵥ A_hat *ᵥ z + 2 * ρ * (w ⬝ᵥ (L *ᵥ z))) ↔
        (∀ x : p ⊕ d → ℝ, x ⬝ᵥ N *ᵥ x ≤ 0 → x ⬝ᵥ M *ᵥ x ≤ 0) := by
      constructor
      · intro h x hx
        rw [← Sum.elim_comp_inl_inr x, hN_quad] at hx
        rw [← Sum.elim_comp_inl_inr x, hM_quad]
        have h0 := h (x ∘ Sum.inl) (x ∘ Sum.inr) (sub_nonpos.mp hx)
        linarith
      · intro h w z hw
        have h0 := h (w ⊕ᵥ z) (by rw [hN_quad]; linarith)
        rw [hM_quad] at h0
        linarith
    have hneg_eq : ∀ lam : ℝ, -(M - lam • N) = robustCounterpartLMI A_hat L R ρ lam := by
      intro lam
      dsimp only [M, N]
      rw [robustCounterpartLMI_def, sub_eq_add_neg, fromBlocks_smul, fromBlocks_neg,
        fromBlocks_add, fromBlocks_neg]
      simp [sub_eq_add_neg, add_comm]
    rw [hquad_iff, Matrix.sLemma_homog_iff hM_symm hN_symm hSlater]
    refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.le_iff, zero_sub, hneg_eq]

end RobustCounterpart

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness with `ρ > 0`, `L ≠ 0`, `R ≠ 0`, `lam > 0` satisfying both
the block robust counterpart LMI and robust positive semidefiniteness over `l2UncertaintySet ρ`. -/
theorem exists_uncertainLinearLMI_witness_fin_two :
    ∃ (A_hat L R : Matrix (Fin 2) (Fin 2) ℝ) (ρ lam : ℝ),
      A_hat.IsSymm ∧ 0 < ρ ∧ L ≠ 0 ∧ R ≠ 0 ∧ 0 < lam ∧
        (robustCounterpartLMI A_hat L R ρ lam).PosSemidef ∧
        ∀ Δ ∈ l2UncertaintySet (p := Fin 2) (q := Fin 2) ρ,
          (uncertainLinearLMI A_hat L R Δ).PosSemidef := by
  let A_hat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : A_hat.IsSymm := by
    simp [A_hat, Matrix.IsSymm]
  have hRC : (robustCounterpartLMI A_hat L R 1 1).PosSemidef := by
    rw [posSemidef_robustCounterpartLMI_iff_of_pos L R zero_lt_one]
    have hzero : A_hat - (1 : ℝ) • (Rᵀ * R) - ((1 : ℝ) ^ 2 / 1) • (Lᵀ * L) = 0 := by
      simp only [A_hat, L, R, transpose_one, Matrix.mul_one, one_pow, div_one, one_smul]
      rw [two_smul, add_sub_cancel_right, sub_self]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  refine ⟨A_hat, L, R, 1, 1, hA, zero_lt_one, one_ne_zero, one_ne_zero, zero_lt_one, hRC, ?_⟩
  intro Δ hΔ
  exact posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI zero_le_one hRC hΔ

/-- Concrete `Fin 2` sharpness witness showing that the nondegeneracy condition `ρ = 0 ∨ R ≠ 0`
in `Matrix.forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI` cannot be dropped:
when `A_hat = 0`, `L = 1`, `R = 0`, and `ρ = 1`, the uncertain LMI vanishes identically (hence is
robustly positive semidefinite), yet no scalar multiplier `lam ≥ 0` makes
`robustCounterpartLMI A_hat L R ρ lam` positive semidefinite. -/
theorem exists_uncertainLinearLMI_zero_R_sharpness_fin_two :
    ∃ (A_hat L R : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ),
      A_hat.IsSymm ∧ 0 < ρ ∧ L ≠ 0 ∧ R = 0 ∧
        (∀ Δ ∈ l2UncertaintySet (p := Fin 2) (q := Fin 2) ρ,
          (uncertainLinearLMI A_hat L R Δ).PosSemidef) ∧
        ¬ ∃ lam : ℝ, 0 ≤ lam ∧ (robustCounterpartLMI A_hat L R ρ lam).PosSemidef := by
  refine ⟨0, 1, 0, 1, Matrix.isSymm_zero, zero_lt_one, one_ne_zero, rfl, ?_, ?_⟩
  · intro Δ _
    have h0 : uncertainLinearLMI (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 Δ = 0 := by
      simp [uncertainLinearLMI_def]
    rw [h0]
    exact Matrix.PosSemidef.zero
  · rintro ⟨lam, hlam, hRC⟩
    let w : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
    let z : Fin 2 → ℝ := Pi.single 0 (-(lam + 1))
    have hquad := (posSemidef_iff_dotProduct_mulVec.mp hRC).2 (w ⊕ᵥ z)
    rw [star_trivial, sumElim_dotProduct_robustCounterpartLMI_mulVec] at hquad
    have hww : w ⬝ᵥ w = 1 := by simp [w, dotProduct]
    have hwz : w ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z) = -(lam + 1) := by
      simp [w, z, dotProduct]
    rw [hww, hwz] at hquad
    simp only [zero_mulVec, dotProduct_zero, mul_zero, add_zero, sub_zero, mul_one] at hquad
    linarith

end Witnesses

end Matrix
