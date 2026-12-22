module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Positive Operator-Valued Measures and Compatible Projective Measurements

Finite-dimensional quantum measurement theory over `[RCLike 𝕜]` (`ℝ` or `ℂ`) on matrix algebras
`Matrix d d 𝕜`:

- Computational basis rank-one projectors `PaperLib.Matrix.ketbra` (`|y⟩⟨y|`) and trace-duality /
  positivity helpers for `Matrix.PosSemidef` and `Matrix.IsDensityMatrix` under Kronecker
  products (`Matrix.kronecker`, `Matrix.piKronecker`).
- Positive Operator-Valued Measures (`PaperLib.Matrix.POVM d V 𝕜`) with outcome probabilities
  `PaperLib.Matrix.POVM.prob`, induced probability mass functions `PaperLib.Matrix.POVM.pmf`,
  expectation values `PaperLib.Matrix.POVM.expectation`, tensor products
  (`PaperLib.Matrix.POVM.kronecker`, `PaperLib.Matrix.POVM.piKronecker`), and classical
  post-processing (`PaperLib.Matrix.POVM.coarseGrain`).
- Sharp (projective) measurements (`PaperLib.Matrix.POVM.IsSharp`) and mutual orthogonality of
  distinct outcome projectors (`PaperLib.Matrix.POVM.IsSharp.mul_of_ne`).
- Mutual compatibility (`PaperLib.Matrix.POVM.AreCompatible`) and joint commuting product
  measurements (`PaperLib.Matrix.POVM.commProd`) with exact marginal recovery
  (`PaperLib.Matrix.POVM.sum_prob_commProd_eq`).

## Main definitions

- `PaperLib.Matrix.ketbra`, `PaperLib.Matrix.POVM`, `PaperLib.Matrix.POVM.prob`,
  `PaperLib.Matrix.POVM.pmf`, `PaperLib.Matrix.POVM.expectation`,
  `PaperLib.Matrix.POVM.computationalBasis`, `PaperLib.Matrix.POVM.kronecker`,
  `PaperLib.Matrix.POVM.piKronecker`, `PaperLib.Matrix.POVM.coarseGrain`,
  `PaperLib.Matrix.POVM.IsSharp`, `PaperLib.Matrix.POVM.AreCompatible`,
  `PaperLib.Matrix.POVM.noncommProdFinset`, `PaperLib.Matrix.POVM.commProd`.

## Main results

- `PaperLib.Matrix.IsDensityMatrix.kronecker`, `PaperLib.Matrix.IsDensityMatrix.piKronecker`,
  `PaperLib.Matrix.POVM.pmf_coarseGrain`, `PaperLib.Matrix.POVM.IsSharp.mul_of_ne`,
  `PaperLib.Matrix.POVM.IsSharp.commute`, `PaperLib.Matrix.POVM.IsSharp.kronecker`,
  `PaperLib.Matrix.POVM.IsSharp.coarseGrain`, `PaperLib.Matrix.POVM.sum_prob_commProd_eq`,
  `PaperLib.Matrix.POVM.map_eval_pmf_commProd`.

## References

- P. Busch, P. J. Lahti, J.-P. Pellonpää, and K. Ylinen, *Quantum Measurement*, Springer (2016),
  doi:10.1007/978-3-319-43389-9.
- M. Oszmaniec, L. Guerini, P. Wittek, and A. Acín, *Simulating Positive-Operator-Valued Measures
  with Projective Measurements*, Phys. Rev. Lett. 119, 190501 (2017),
  doi:10.1103/physrevlett.119.190501.
* Mohsen Heidari, Arun Padakandla, Wojciech Szpankowski, *A Theoretical Framework for Learning
  from Quantum Data*, arXiv:2107.06406 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

section PosSemidefHelpers

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private theorem posSemidef_trace_mul_eq_ofReal {A B : Matrix m m 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    ((RCLike.re (A * B).trace : ℝ) : 𝕜) = (A * B).trace := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change ((RCLike.re (A * (Cᴴ * C)).trace : ℝ) : 𝕜) = (A * (Cᴴ * C)).trace
  have hpos : (C * A * Cᴴ).PosSemidef := hA.mul_mul_conjTranspose_same C
  have htr : (A * (Cᴴ * C)).trace = (C * A * Cᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Cᴴ) C, ← Matrix.mul_assoc]
  rw [htr]
  have hconj : star (C * A * Cᴴ).trace = (C * A * Cᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, hpos.isHermitian.eq]
  exact RCLike.conj_eq_iff_re.mp hconj

private theorem posSemidef_re_trace_mul_nonneg {A B : Matrix m m 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change 0 ≤ RCLike.re (A * (Cᴴ * C)).trace
  have hpos : (C * A * Cᴴ).PosSemidef := hA.mul_mul_conjTranspose_same C
  have htr : (A * (Cᴴ * C)).trace = (C * A * Cᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Cᴴ) C, ← Matrix.mul_assoc]
  rw [htr]
  exact (RCLike.nonneg_iff.mp hpos.trace_nonneg).1

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem IsDensityMatrix.kronecker {ρ : Matrix m m 𝕜} {σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ ⊗ₖ σ).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨hρ.posSemidef.kronecker hσ.posSemidef, ?_⟩
  rw [Matrix.trace_kronecker, hρ.trace, hσ.trace, mul_one]

/-- The multi-factor Kronecker product of a finite family of density matrices is a density
matrix. -/
theorem IsDensityMatrix.piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ρ : ∀ i, Matrix (α i) (α i) 𝕜} (hρ : ∀ i, (ρ i).IsDensityMatrix) :
    (Matrix.piKronecker ρ).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.piKronecker (fun i ↦ (hρ i).posSemidef), ?_⟩
  rw [Matrix.trace_piKronecker]
  exact Finset.prod_eq_one fun i _ ↦ (hρ i).trace

end PosSemidefHelpers

section KetBra

variable {𝕜 Y : Type*} [RCLike 𝕜] [DecidableEq Y]

/-- The computational-basis rank-one orthogonal projector `|y⟩⟨y|` on `Matrix Y Y 𝕜`. -/
def ketbra (y : Y) : Matrix Y Y 𝕜 := Matrix.single y y 1

/-- Definitional expansion of `PaperLib.Matrix.ketbra`. -/
theorem ketbra_def (y : Y) : (ketbra y : Matrix Y Y 𝕜) = Matrix.single y y 1 := by rfl

@[simp, grind =]
theorem ketbra_apply (y i j : Y) :
    (ketbra y : Matrix Y Y 𝕜) i j = if y = i ∧ y = j then 1 else 0 := by rfl

@[simp]
theorem ketbra_conjTranspose (y : Y) : (ketbra y : Matrix Y Y 𝕜)ᴴ = ketbra y := by
  ext i j
  by_cases h1 : y = i <;> by_cases h2 : y = j <;> simp [ketbra_apply, h1, h2]

/-- Each computational-basis projector `ketbra y` is Hermitian. -/
theorem isHermitian_ketbra (y : Y) : (ketbra y : Matrix Y Y 𝕜).IsHermitian :=
  ketbra_conjTranspose y

/-- Each computational-basis projector `ketbra y` is positive semidefinite. -/
theorem posSemidef_ketbra (y : Y) : (ketbra y : Matrix Y Y 𝕜).PosSemidef := by
  rw [ketbra_def, ← Matrix.diagonal_single]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  by_cases hi : i = y <;> simp [hi]

@[simp]
theorem trace_ketbra [Fintype Y] (y : Y) : (ketbra y : Matrix Y Y 𝕜).trace = 1 := by
  simp [Matrix.trace, ketbra_apply]

/-- Each computational-basis projector `ketbra y` is a density matrix. -/
theorem isDensityMatrix_ketbra [Fintype Y] (y : Y) : (ketbra y : Matrix Y Y 𝕜).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_ketbra y, trace_ketbra y⟩

@[simp]
theorem ketbra_mul_self [Fintype Y] (y : Y) : (ketbra y : Matrix Y Y 𝕜) * ketbra y = ketbra y := by
  ext i j
  simp only [Matrix.mul_apply, ketbra_apply]
  rw [Finset.sum_eq_single y]
  · by_cases h1 : y = i <;> by_cases h2 : y = j <;> simp [h1, h2]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Distinct computational-basis projectors are mutually orthogonal. -/
theorem ketbra_mul_of_ne [Fintype Y] {y y' : Y} (hy : y ≠ y') :
    (ketbra y : Matrix Y Y 𝕜) * ketbra y' = 0 := by
  ext i j
  simp only [Matrix.mul_apply, ketbra_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : y = k <;> by_cases h2 : y' = k
  · exact False.elim (hy (h1.trans h2.symm))
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

@[simp]
theorem sum_ketbra_eq_one [Fintype Y] : ∑ y : Y, (ketbra y : Matrix Y Y 𝕜) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, ketbra_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro y _ hy
      simp only [and_self, ite_eq_right_iff, one_ne_zero, imp_false]
      exact hy
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ite_false]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : y = i <;> by_cases h2 : y = j
    · exact False.elim (hij (h1.symm.trans h2))
    · simp only [h1, true_and, ite_eq_right_iff, one_ne_zero, imp_false]
      exact hij
    · simp only [h2, and_true, ite_eq_right_iff, one_ne_zero, imp_false]
      exact Ne.symm hij
    · simp [h1, h2]

end KetBra

/-- A Positive Operator-Valued Measure (POVM) on `Matrix d d 𝕜` with finite outcome set `V`:
a family of positive semidefinite operators summing to the identity. -/
@[ext]
structure POVM (d V : Type*) [Fintype d] [DecidableEq d] [Fintype V] (𝕜 : Type*)
    [RCLike 𝕜] where
  /-- Measurement operator associated with each outcome `v : V`. -/
  op : V → Matrix d d 𝕜
  /-- Each measurement operator is positive semidefinite. -/
  posSemidef : ∀ v, (op v).PosSemidef
  /-- The measurement operators sum to the identity matrix. -/
  sum_eq_one : ∑ v, op v = 1

namespace POVM

section BasicAPI

variable {𝕜 d V : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype V]

/-- Coercion from a POVM to its outcome-indexed family of measurement matrices. -/
instance instFunLike : FunLike (POVM d V 𝕜) V (Matrix d d 𝕜) where
  coe M := M.op
  coe_injective M N h := by cases M; cases N; congr

@[simp]
theorem coe_mk (op : V → Matrix d d 𝕜) (h1 h2) :
    ((⟨op, h1, h2⟩ : POVM d V 𝕜) : V → Matrix d d 𝕜) = op := rfl

@[simp]
theorem sum_coe_eq_one (M : POVM d V 𝕜) : ∑ v : V, M v = 1 := M.sum_eq_one

/-- Every measurement operator of a POVM is Hermitian. -/
theorem isHermitian (M : POVM d V 𝕜) (v : V) : (M v).IsHermitian :=
  (M.posSemidef v).isHermitian

/-- Outcome probability `Tr(M_v * ρ)` of outcome `v` when measuring state `ρ` with `M`. -/
def prob (M : POVM d V 𝕜) (ρ : Matrix d d 𝕜) (v : V) : ℝ :=
  RCLike.re ((M v * ρ).trace)

/-- Definitional expansion of `PaperLib.Matrix.POVM.prob`. -/
theorem prob_def (M : POVM d V 𝕜) (ρ : Matrix d d 𝕜) (v : V) :
    M.prob ρ v = RCLike.re ((M v * ρ).trace) := by rfl

/-- For positive semidefinite `ρ`, `Tr(M_v * ρ)` equals the scalar cast of `M.prob ρ v`. -/
theorem trace_mul_eq_ofReal (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) (v : V) :
    ((M.prob ρ v : ℝ) : 𝕜) = (M v * ρ).trace :=
  posSemidef_trace_mul_eq_ofReal (M.posSemidef v) hρ

/-- Outcome probabilities of a POVM on a positive semidefinite matrix are nonnegative. -/
theorem prob_nonneg (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.PosSemidef) (v : V) :
    0 ≤ M.prob ρ v :=
  posSemidef_re_trace_mul_nonneg (M.posSemidef v) hρ

@[simp]
theorem sum_prob_eq_one (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    ∑ v : V, M.prob ρ v = 1 := by
  simp only [prob_def, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, sum_coe_eq_one,
    Matrix.one_mul, hρ.re_trace]

/-- The probability mass function on `V` induced by measuring density matrix `ρ` with `M`. -/
def pmf (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) : PMF V :=
  PMF.ofFintype (fun v ↦ ENNReal.ofReal (M.prob ρ v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ M.prob_nonneg hρ.posSemidef v),
      M.sum_prob_eq_one hρ, ENNReal.ofReal_one])

@[simp]
theorem pmf_apply (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) (v : V) :
    M.pmf hρ v = ENNReal.ofReal (M.prob ρ v) := by rfl

/-- Converting `M.pmf hρ v` back to `ℝ` recovers the Born-rule probability `M.prob ρ v`. -/
theorem toReal_pmf_apply (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) (v : V) :
    (M.pmf hρ v).toReal = M.prob ρ v :=
  ENNReal.toReal_ofReal (M.prob_nonneg hρ.posSemidef v)

/-- The expectation value `⟨M⟩_ρ = ∑ v, val v * Tr(M_v * ρ)` of an observable with outcome
values `val : V → ℝ` in state `ρ`. -/
def expectation (M : POVM d V 𝕜) (val : V → ℝ) (ρ : Matrix d d 𝕜) : ℝ :=
  ∑ v : V, val v * M.prob ρ v

/-- Definitional expansion of `PaperLib.Matrix.POVM.expectation`. -/
theorem expectation_def (M : POVM d V 𝕜) (val : V → ℝ) (ρ : Matrix d d 𝕜) :
    M.expectation val ρ = ∑ v : V, val v * M.prob ρ v := by rfl

/-- If all outcome values lie in `[a, b]`, then `M.expectation val ρ` lies in `[a, b]` for every
density matrix `ρ`. -/
theorem expectation_mem_Icc (M : POVM d V 𝕜) {val : V → ℝ} {a b : ℝ}
    (hval : ∀ v, val v ∈ Set.Icc a b) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    M.expectation val ρ ∈ Set.Icc a b := by
  have hnonneg : ∀ v, 0 ≤ M.prob ρ v := fun v ↦ M.prob_nonneg hρ.posSemidef v
  refine ⟨?_, ?_⟩
  · calc a = a * ∑ v : V, M.prob ρ v := by rw [M.sum_prob_eq_one hρ, mul_one]
      _ = ∑ v : V, a * M.prob ρ v := Finset.mul_sum _ _ _
      _ ≤ ∑ v : V, val v * M.prob ρ v :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hval v).1 (hnonneg v)
  · calc ∑ v : V, val v * M.prob ρ v
        ≤ ∑ v : V, b * M.prob ρ v :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hval v).2 (hnonneg v)
      _ = b * ∑ v : V, M.prob ρ v := (Finset.mul_sum _ _ _).symm
      _ = b := by rw [M.sum_prob_eq_one hρ, mul_one]

end BasicAPI

section ComputationalBasis

/-- The computational-basis projective measurement `i ↦ ketbra i` on `Matrix d d 𝕜`. -/
def computationalBasis (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜] : POVM d d 𝕜 where
  op := ketbra
  posSemidef := posSemidef_ketbra
  sum_eq_one := sum_ketbra_eq_one

@[simp]
theorem computationalBasis_apply (d 𝕜 : Type*) [Fintype d] [DecidableEq d] [RCLike 𝕜] (i : d) :
    computationalBasis d 𝕜 i = ketbra i := by rfl

/-- Measuring `ketbra j` in the computational basis yields `i` with probability `δ_{i,j}`. -/
@[simp]
theorem prob_computationalBasis_ketbra {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
    (i j : d) :
    (computationalBasis d 𝕜).prob (ketbra j) i = if i = j then 1 else 0 := by
  rw [prob_def, computationalBasis_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ketbra_mul_of_ne hij]
    simp [hij]

end ComputationalBasis

section TensorAndCoarseGrain

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Bipartite Kronecker product of two POVMs. -/
def kronecker {d₁ d₂ V₁ V₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    [Fintype V₁] [Fintype V₂] (M : POVM d₁ V₁ 𝕜) (N : POVM d₂ V₂ 𝕜) :
    POVM (d₁ × d₂) (V₁ × V₂) 𝕜 where
  op v := M v.1 ⊗ₖ N v.2
  posSemidef v := (M.posSemidef v.1).kronecker (N.posSemidef v.2)
  sum_eq_one := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      Prod.ext_iff]
    have h1 : ∑ x : V₁, M x i₁ j₁ = if i₁ = j₁ then 1 else 0 := by
      simpa [Matrix.sum_apply, Matrix.one_apply] using congrFun₂ M.sum_coe_eq_one i₁ j₁
    have h2 : ∑ y : V₂, N y i₂ j₂ = if i₂ = j₂ then 1 else 0 := by
      simpa [Matrix.sum_apply, Matrix.one_apply] using congrFun₂ N.sum_coe_eq_one i₂ j₂
    simp_rw [← Finset.mul_sum, h2, ← Finset.sum_mul, h1]
    by_cases h11 : i₁ = j₁ <;> by_cases h22 : i₂ = j₂ <;> simp [h11, h22]

@[simp]
theorem kronecker_apply {d₁ d₂ V₁ V₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype V₁] [Fintype V₂]
    (M : POVM d₁ V₁ 𝕜) (N : POVM d₂ V₂ 𝕜) (v : V₁ × V₂) :
    (M.kronecker N) v = M v.1 ⊗ₖ N v.2 := by rfl

/-- Outcome probabilities of a bipartite Kronecker POVM on a Kronecker product state factor into
the product of marginal probabilities. -/
theorem prob_kronecker {d₁ d₂ V₁ V₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype V₁] [Fintype V₂]
    (M : POVM d₁ V₁ 𝕜) (N : POVM d₂ V₂ 𝕜) {ρ₁ : Matrix d₁ d₁ 𝕜} {ρ₂ : Matrix d₂ d₂ 𝕜}
    (h1 : ρ₁.PosSemidef) (h2 : ρ₂.PosSemidef) (v : V₁ × V₂) :
    (M.kronecker N).prob (ρ₁ ⊗ₖ ρ₂) v = M.prob ρ₁ v.1 * N.prob ρ₂ v.2 := by
  rw [prob_def, kronecker_apply, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    ← M.trace_mul_eq_ofReal h1 v.1, ← N.trace_mul_eq_ofReal h2 v.2,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Multi-factor Kronecker product of a finite family of POVMs. -/
def piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d V : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Fintype (V i)]
    (M : ∀ i, POVM (d i) (V i) 𝕜) :
    POVM (∀ i, d i) (∀ i, V i) 𝕜 where
  op v := Matrix.piKronecker (fun i ↦ M i (v i))
  posSemidef v := Matrix.PosSemidef.piKronecker (fun i ↦ (M i).posSemidef (v i))
  sum_eq_one := by
    classical
    have hsum : ∑ v : ∀ i, V i, Matrix.piKronecker (fun i ↦ M i (v i)) =
        Matrix.piKronecker (fun i ↦ ∑ u : V i, M i u) := by
      ext σ τ
      simp only [Matrix.sum_apply, Matrix.piKronecker_apply]
      exact (Fintype.prod_sum fun i u ↦ M i u (σ i) (τ i)).symm
    rw [hsum]
    simp_rw [sum_coe_eq_one]
    exact Matrix.piKronecker_one

@[simp]
theorem piKronecker_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d V : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Fintype (V i)]
    (M : ∀ i, POVM (d i) (V i) 𝕜) (v : ∀ i, V i) :
    (piKronecker M) v = Matrix.piKronecker (fun i ↦ M i (v i)) := by rfl

/-- Outcome probabilities of a multi-factor Kronecker POVM on a product state factor across
coordinates. -/
theorem prob_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d V : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Fintype (V i)]
    (M : ∀ i, POVM (d i) (V i) 𝕜) {ρ : ∀ i, Matrix (d i) (d i) 𝕜}
    (hρ : ∀ i, (ρ i).PosSemidef) (v : ∀ i, V i) :
    (piKronecker M).prob (Matrix.piKronecker ρ) v = ∏ i, (M i).prob (ρ i) (v i) := by
  rw [prob_def, piKronecker_apply, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  have hprod : ∏ i : ι, (M i (v i) * ρ i).trace =
      ((∏ i : ι, (M i).prob (ρ i) (v i) : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ ((M i).trace_mul_eq_ofReal (hρ i) (v i)).symm
  rw [hprod, RCLike.ofReal_re]

/-- Classical post-processing (coarse-graining) of a POVM along `f : V → W`. -/
def coarseGrain {d V W : Type*} [Fintype d] [DecidableEq d] [Fintype V] [Fintype W]
    [DecidableEq W] (f : V → W) (M : POVM d V 𝕜) : POVM d W 𝕜 where
  op w := ∑ v : V, if f v = w then M v else 0
  posSemidef w := Matrix.posSemidef_sum Finset.univ fun v _ ↦ by
    split_ifs
    · exact M.posSemidef v
    · exact Matrix.PosSemidef.zero
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp

@[simp]
theorem coarseGrain_apply {d V W : Type*} [Fintype d] [DecidableEq d] [Fintype V] [Fintype W]
    [DecidableEq W] (f : V → W) (M : POVM d V 𝕜) (w : W) :
    (M.coarseGrain f) w = ∑ v : V, if f v = w then M v else 0 := by rfl

/-- The outcome probability of a coarse-grained POVM at `w` sums `M.prob ρ v` over the fiber
`f v = w`. -/
theorem prob_coarseGrain {d V W : Type*} [Fintype d] [DecidableEq d] [Fintype V] [Fintype W]
    [DecidableEq W] (f : V → W) (M : POVM d V 𝕜) (ρ : Matrix d d 𝕜) (w : W) :
    (M.coarseGrain f).prob ρ w = ∑ v : V, if f v = w then M.prob ρ v else 0 := by
  simp only [prob_def, coarseGrain_apply, Finset.sum_mul, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Coarse-graining a POVM along `f` pushes its induced `PMF` forward along `f`. -/
theorem pmf_coarseGrain {d V W : Type*} [Fintype d] [DecidableEq d] [Fintype V] [Fintype W]
    [DecidableEq W] (f : V → W) (M : POVM d V 𝕜) {ρ : Matrix d d 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    (M.coarseGrain f).pmf hρ = (M.pmf hρ).map f := by
  classical
  ext w
  rw [pmf_apply, prob_coarseGrain, PMF.map_apply, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ by
    split_ifs
    · exact M.prob_nonneg hρ.posSemidef v
    · exact le_rfl)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hfw : f v = w
  · simp [hfw]
  · have hwf : w ≠ f v := fun h ↦ hfw h.symm
    simp [hfw, hwf]

end TensorAndCoarseGrain

section SharpAndCompatible

variable {𝕜 d V : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d] [Fintype V]

/-- A POVM `M` is *sharp* (projective) if every measurement operator is idempotent:
`M v * M v = M v`. -/
@[expose] def IsSharp (M : POVM d V 𝕜) : Prop :=
  ∀ v, M v * M v = M v

/-- Definitional expansion of `PaperLib.Matrix.POVM.IsSharp`. -/
theorem isSharp_def (M : POVM d V 𝕜) : M.IsSharp = (∀ v, M v * M v = M v) := rfl

/-- Characterization of sharpness for a POVM. -/
@[grind =]
theorem isSharp_iff (M : POVM d V 𝕜) : M.IsSharp ↔ ∀ v, M v * M v = M v := Iff.rfl

/-- The computational-basis POVM is sharp. -/
theorem isSharp_computationalBasis : (computationalBasis d 𝕜).IsSharp :=
  fun i ↦ ketbra_mul_self i

omit [DecidableEq d] in
private lemma conjTranspose_mul_self_eq_zero {A : Matrix d d 𝕜} (h : Aᴴ * A = 0) : A = 0 := by
  ext i j
  have hdiag : (Aᴴ * A) j j = 0 := by rw [h, Matrix.zero_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply] at hdiag
  have hre : ∑ k : d, (RCLike.re (A k j) * RCLike.re (A k j) +
      RCLike.im (A k j) * RCLike.im (A k j)) = 0 := by
    simpa [map_sum] using congrArg RCLike.re hdiag
  have hk : RCLike.re (A i j) * RCLike.re (A i j) +
      RCLike.im (A i j) * RCLike.im (A i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp hre i (Finset.mem_univ i)
  have h1 : 0 ≤ RCLike.re (A i j) * RCLike.re (A i j) := mul_self_nonneg _
  have h2 : 0 ≤ RCLike.im (A i j) * RCLike.im (A i j) := mul_self_nonneg _
  have hre0 : RCLike.re (A i j) = 0 := mul_self_eq_zero.mp (by linarith)
  have him0 : RCLike.im (A i j) = 0 := mul_self_eq_zero.mp (by linarith)
  exact RCLike.ext (by simpa using hre0) (by simpa using him0)

/-- Distinct operators of a sharp POVM have zero product (`M v * M w = 0` for `v ≠ w`). -/
theorem IsSharp.mul_of_ne {M : POVM d V 𝕜} (hM : M.IsSharp) {v w : V} (hvw : v ≠ w) :
    M v * M w = 0 := by
  classical
  have hsum : M v * ∑ u : V, M u = M v := by rw [sum_coe_eq_one, Matrix.mul_one]
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hM v] at hsum
  have hzero : ∑ u ∈ Finset.univ.erase v, M v * M u = 0 := by
    have h1 := congrArg (· - M v) hsum
    simpa only [add_sub_cancel_left, sub_self] using h1
  have htr : ∑ u ∈ Finset.univ.erase v, RCLike.re (M v * M u).trace = 0 := by
    have h2 := congrArg (fun X : Matrix d d 𝕜 ↦ RCLike.re X.trace) hzero
    simpa only [Matrix.trace_sum, map_sum, Matrix.trace_zero, map_zero] using h2
  have hnonneg : ∀ u ∈ Finset.univ.erase v, 0 ≤ RCLike.re (M v * M u).trace :=
    fun u _ ↦ posSemidef_re_trace_mul_nonneg (M.posSemidef v) (M.posSemidef u)
  have htr_w : RCLike.re (M v * M w).trace = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htr w (Finset.mem_erase.mpr ⟨hvw.symm,
      Finset.mem_univ w⟩)
  have hmwv_psd : (M w * M v * M w).PosSemidef := by
    have h1 := (M.posSemidef v).mul_mul_conjTranspose_same (M w)
    rwa [(M.isHermitian w).eq] at h1
  have hmwv_tr : RCLike.re (M w * M v * M w).trace = 0 := by
    have hcy : (M w * M v * M w).trace = (M v * M w).trace := by
      rw [Matrix.trace_mul_comm (M w * M v) (M w), ← Matrix.mul_assoc, hM w,
        Matrix.trace_mul_comm (M w) (M v)]
    rw [hcy]
    exact htr_w
  have hmwv_zero : M w * M v * M w = 0 := hmwv_psd.re_trace_eq_zero_iff.mp hmwv_tr
  refine conjTranspose_mul_self_eq_zero ?_
  rw [Matrix.conjTranspose_mul, (M.isHermitian v).eq, (M.isHermitian w).eq]
  calc M w * M v * (M v * M w)
      = M w * (M v * M v) * M w := by simp only [Matrix.mul_assoc]
    _ = M w * M v * M w := by rw [hM v]
    _ = 0 := hmwv_zero

/-- Any two operators of a single sharp POVM commute. -/
theorem IsSharp.commute {M : POVM d V 𝕜} (hM : M.IsSharp) (v w : V) :
    Commute (M v) (M w) := by
  classical
  by_cases hvw : v = w
  · subst hvw
    exact Commute.refl _
  · change M v * M w = M w * M v
    rw [hM.mul_of_ne hvw, hM.mul_of_ne (Ne.symm hvw)]

/-- The Kronecker product of two sharp POVMs is sharp. -/
theorem IsSharp.kronecker {d₁ d₂ V₁ V₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype V₁] [Fintype V₂]
    {M : POVM d₁ V₁ 𝕜} {N : POVM d₂ V₂ 𝕜} (hM : M.IsSharp) (hN : N.IsSharp) :
    (M.kronecker N).IsSharp := by
  intro ⟨v₁, v₂⟩
  rw [kronecker_apply, ← Matrix.mul_kronecker_mul, hM v₁, hN v₂]

/-- Coarse-graining a sharp POVM along any function preserves sharpness. -/
theorem IsSharp.coarseGrain {W : Type*} [Fintype W] [DecidableEq W]
    {M : POVM d V 𝕜} (hM : M.IsSharp) (f : V → W) :
    (M.coarseGrain f).IsSharp := by
  classical
  intro w
  rw [coarseGrain_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hfv : f v = w
  · simp only [hfv, ite_true, Finset.mul_sum]
    rw [Finset.sum_eq_single v]
    · simp [hfv, hM v]
    · intro u _ huv
      split_ifs
      · exact hM.mul_of_ne huv.symm
      · exact Matrix.mul_zero _
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  · simp [hfv]

/-- A family of POVMs `M : ι → POVM d V 𝕜` is *compatible* if all pairs of measurement operators
mutually commute. -/
@[expose] def AreCompatible {ι : Type*} (M : ι → POVM d V 𝕜) : Prop :=
  ∀ i j v w, Commute (M i v) (M j w)

/-- Definitional expansion of `PaperLib.Matrix.POVM.AreCompatible`. -/
theorem areCompatible_def {ι : Type*} (M : ι → POVM d V 𝕜) :
    AreCompatible M = (∀ i j v w, Commute (M i v) (M j w)) := rfl

/-- Characterization of compatibility for a family of POVMs. -/
@[grind =]
theorem areCompatible_iff {ι : Type*} (M : ι → POVM d V 𝕜) :
    AreCompatible M ↔ ∀ i j v w, Commute (M i v) (M j w) := Iff.rfl

/-- Noncommutative product of pairwise commuting operators indexed by a finite set. -/
def noncommProdFinset {ι : Type*} (s : Finset ι) (f : ι → Matrix d d 𝕜)
    (hf : ∀ i j, Commute (f i) (f j)) : Matrix d d 𝕜 :=
  s.noncommProd f (fun i _ j _ _ ↦ hf i j)

private lemma noncommProdFinset_empty {ι : Type*} (f : ι → Matrix d d 𝕜)
    (hf : ∀ i j, Commute (f i) (f j)) :
    noncommProdFinset (∅ : Finset ι) f hf = 1 :=
  Finset.noncommProd_empty f _

private lemma noncommProdFinset_insert {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι) (ha : a ∉ s) (f : ι → Matrix d d 𝕜)
    (hf : ∀ i j, Commute (f i) (f j)) :
    noncommProdFinset (insert a s) f hf = f a * noncommProdFinset s f hf :=
  Finset.noncommProd_insert_of_notMem s a f _ ha

private lemma noncommProdFinset_erase {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι) (ha : a ∈ s) (f : ι → Matrix d d 𝕜)
    (hf : ∀ i j, Commute (f i) (f j)) :
    noncommProdFinset s f hf = f a * noncommProdFinset (s.erase a) f hf :=
  (Finset.mul_noncommProd_erase s ha f _).symm

private lemma noncommProdFinset_congr {ι : Type*}
    (s : Finset ι) (f g : ι → Matrix d d 𝕜)
    (hf : ∀ i j, Commute (f i) (f j)) (_hg : ∀ i j, Commute (g i) (g j))
    (hfg : ∀ i ∈ s, f i = g i) :
    noncommProdFinset s f hf = noncommProdFinset s g _hg :=
  Finset.noncommProd_congr rfl hfg (fun i _ j _ _ ↦ hf i j)

private lemma noncommProdFinset_isHermitian_and_idempotent {ι : Type*}
    (s : Finset ι) (P : ι → Matrix d d 𝕜)
    (hH : ∀ i ∈ s, (P i).IsHermitian) (hIdem : ∀ i ∈ s, P i * P i = P i)
    (hcomm : ∀ i j, Commute (P i) (P j)) :
    (noncommProdFinset s P hcomm).IsHermitian ∧
      noncommProdFinset s P hcomm * noncommProdFinset s P hcomm =
      noncommProdFinset s P hcomm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [noncommProdFinset_empty, Matrix.isHermitian_one]
  | insert a s ha ih =>
    have hH_s : ∀ i ∈ s, (P i).IsHermitian := fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hIdem_s : ∀ i ∈ s, P i * P i = P i := fun i hi ↦ hIdem i (Finset.mem_insert_of_mem hi)
    obtain ⟨ihH, ihIdem⟩ := ih hH_s hIdem_s
    have hPaH : (P a).IsHermitian := hH a (Finset.mem_insert_self a s)
    have hPaIdem : P a * P a = P a := hIdem a (Finset.mem_insert_self a s)
    have hPaComm : Commute (P a) (noncommProdFinset s P hcomm) :=
      Finset.noncommProd_commute s P _ (P a) fun j _ ↦ hcomm a j
    rw [noncommProdFinset_insert s a ha P hcomm]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, ihH.eq, hPaH.eq, hPaComm.eq]
    · calc (P a * noncommProdFinset s P hcomm) * (P a * noncommProdFinset s P hcomm)
          = P a * (noncommProdFinset s P hcomm * P a) * noncommProdFinset s P hcomm := by
            simp only [Matrix.mul_assoc]
        _ = P a * (P a * noncommProdFinset s P hcomm) * noncommProdFinset s P hcomm := by
            rw [hPaComm.eq]
        _ = (P a * P a) * (noncommProdFinset s P hcomm * noncommProdFinset s P hcomm) := by
            simp only [Matrix.mul_assoc]
        _ = P a * noncommProdFinset s P hcomm := by rw [hPaIdem, ihIdem]

private lemma sum_noncommProdFinset {ι : Type*} [DecidableEq ι]
    (M : ι → POVM d V 𝕜) (hcompat : AreCompatible M) (s : Finset ι) :
    ∑ v : ↥s → V,
      noncommProdFinset s (fun i ↦ if h : i ∈ s then M i (v ⟨i, h⟩) else 1)
        (fun i j ↦ by
          split_ifs
          · exact hcompat i j _ _
          · exact Commute.one_right _
          · exact Commute.one_left _
          · exact Commute.one_left _) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    have hterm : ∀ (v : ↥(∅ : Finset ι) → V) (hf),
        noncommProdFinset (∅ : Finset ι)
          (fun i ↦ if h : i ∈ (∅ : Finset ι) then M i (v ⟨i, h⟩) else 1) hf = 1 :=
      fun v hf ↦ noncommProdFinset_empty _ hf
    simp_rw [hterm]
    have huniq : (Finset.univ : Finset (↥(∅ : Finset ι) → V)).card = 1 := Fintype.card_unique
    rw [Finset.sum_const, huniq, one_smul]
  | insert a s ha ih =>
    let e : (↥(insert a s) → V) ≃ V × (↥s → V) :=
      { toFun := fun v ↦ (v ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ v ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        invFun := fun p i ↦ if h : i.val = a then p.1 else p.2 ⟨i.val, by
          rcases Finset.mem_insert.mp i.property with h' | h'
          · exact absurd h' h
          · exact h'⟩
        left_inv := fun v ↦ by
          ext ⟨i, hi⟩
          dsimp
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨u, v⟩ ↦ by
          ext
          · simp
          · rename_i i
            have hia : (i : ι) ≠ a := fun h ↦ ha (h ▸ i.property)
            simp [hia] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hcomm1 : ∀ (u : V) (v : ↥s → V) (i j : ι),
        Commute (if h : i ∈ insert a s then M i (e.symm (u, v) ⟨i, h⟩) else 1)
          (if h : j ∈ insert a s then M j (e.symm (u, v) ⟨j, h⟩) else 1) := by
      intro u v i j
      split_ifs
      · exact hcompat i j _ _
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _
    have hcomm2 : ∀ (v : ↥s → V) (i j : ι),
        Commute (if h : i ∈ s then M i (v ⟨i, h⟩) else 1)
          (if h : j ∈ s then M j (v ⟨j, h⟩) else 1) := by
      intro v i j
      split_ifs
      · exact hcompat i j _ _
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _
    have hsplit : ∀ (u : V) (v : ↥s → V),
        noncommProdFinset (insert a s)
          (fun i ↦ if h : i ∈ insert a s then M i (e.symm (u, v) ⟨i, h⟩) else 1)
          (hcomm1 u v) =
        M a u * noncommProdFinset s (fun i ↦ if h : i ∈ s then M i (v ⟨i, h⟩) else 1)
          (hcomm2 v) := by
      intro u v
      rw [noncommProdFinset_insert s a ha _ (hcomm1 u v)]
      congr 1
      · simp [e]
      · refine noncommProdFinset_congr s _ _ (hcomm1 u v) (hcomm2 v) fun i hi ↦ ?_
        have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [e, hi, hia]
    simp_rw [hsplit, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_coe_eq_one, Matrix.one_mul]
    exact ih

/-- Joint commuting product measurement `∏ i, M i (v i)` of a finite compatible family of
sharp POVMs `M : ι → POVM d V 𝕜`. -/
def commProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → POVM d V 𝕜) (hcompat : AreCompatible M) (hsharp : ∀ i, (M i).IsSharp) :
    POVM d (ι → V) 𝕜 where
  op v := noncommProdFinset Finset.univ (fun i ↦ M i (v i))
    (fun i j ↦ hcompat i j (v i) (v j))
  posSemidef v := by
    have hhi := noncommProdFinset_isHermitian_and_idempotent Finset.univ (fun i ↦ M i (v i))
      (fun i _ ↦ (M i).isHermitian (v i)) (fun i _ ↦ hsharp i (v i))
      (fun i j ↦ hcompat i j (v i) (v j))
    have hsq : noncommProdFinset Finset.univ (fun i ↦ M i (v i))
          (fun i j ↦ hcompat i j (v i) (v j)) =
        (noncommProdFinset Finset.univ (fun i ↦ M i (v i))
          (fun i j ↦ hcompat i j (v i) (v j)))ᴴ *
        noncommProdFinset Finset.univ (fun i ↦ M i (v i))
          (fun i j ↦ hcompat i j (v i) (v j)) := by
      rw [hhi.1.eq, hhi.2]
    exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self _
  sum_eq_one := by
    have h := sum_noncommProdFinset M hcompat Finset.univ
    let e : (↥(Finset.univ : Finset ι) → V) ≃ (ι → V) :=
      { toFun := fun v i ↦ v ⟨i, Finset.mem_univ i⟩
        invFun := fun v i ↦ v i.val
        left_inv := fun v ↦ rfl
        right_inv := fun v ↦ rfl }
    rw [← Equiv.sum_comp e]
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans h
    exact noncommProdFinset_congr Finset.univ _ _ _ _ fun i hi ↦ by simp [e, hi]

@[simp]
theorem commProd_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → POVM d V 𝕜) (hcompat : AreCompatible M) (hsharp : ∀ i, (M i).IsSharp)
    (v : ι → V) :
    (commProd M hcompat hsharp) v = noncommProdFinset Finset.univ (fun i ↦ M i (v i))
      (fun i j ↦ hcompat i j (v i) (v j)) := by rfl

/-- Marginal recovery for `commProd`: summing the outcome probabilities over all coordinates
except `i₀` recovers the exact outcome probability of `M i₀`. -/
theorem sum_prob_commProd_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (M : ι → POVM d V 𝕜) (hcompat : AreCompatible M) (hsharp : ∀ i, (M i).IsSharp)
    (ρ : Matrix d d 𝕜) (i₀ : ι) (u : V) :
    ∑ v : ι → V, (if v i₀ = u then (commProd M hcompat hsharp).prob ρ v else 0) =
      (M i₀).prob ρ u := by
  let e : (ι → V) ≃ V × (∀ j : {j : ι // j ≠ i₀}, V) :=
    Equiv.piSplitAt i₀ (fun _ : ι ↦ V)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hcomm_erase : ∀ (w : ∀ j : {j : ι // j ≠ i₀}, V) (i j : ι),
      Commute (if h : i ∈ Finset.univ.erase i₀ then M i (w ⟨i, Finset.ne_of_mem_erase h⟩) else 1)
        (if h : j ∈ Finset.univ.erase i₀ then M j (w ⟨j, Finset.ne_of_mem_erase h⟩) else 1) := by
    intro w i j
    split_ifs
    · exact hcompat i j _ _
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  have hsplit : ∀ (u' : V) (w : ∀ j : {j : ι // j ≠ i₀}, V),
      (commProd M hcompat hsharp) (e.symm (u', w)) =
      M i₀ u' * noncommProdFinset (Finset.univ.erase i₀)
        (fun i ↦ if h : i ∈ Finset.univ.erase i₀ then M i (w ⟨i, Finset.ne_of_mem_erase h⟩) else 1)
        (hcomm_erase w) := by
    intro u' w
    rw [commProd_apply, noncommProdFinset_erase Finset.univ i₀ (Finset.mem_univ i₀)]
    congr 1
    · simp [e]
    · refine noncommProdFinset_congr (Finset.univ.erase i₀) _ _ _ _ fun j hj ↦ ?_
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp [e, hne, hj]
  have hsum_erase : ∑ w : ∀ j : {j : ι // j ≠ i₀}, V,
      noncommProdFinset (Finset.univ.erase i₀)
        (fun i ↦ if h : i ∈ Finset.univ.erase i₀ then M i (w ⟨i, Finset.ne_of_mem_erase h⟩) else 1)
        (hcomm_erase w) = 1 := by
    let eSub : (∀ j : {j : ι // j ≠ i₀}, V) ≃ (↥(Finset.univ.erase i₀) → V) :=
      { toFun := fun w j ↦ w ⟨j.val, Finset.ne_of_mem_erase j.property⟩
        invFun := fun w j ↦ w ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ j.val⟩⟩
        left_inv := fun w ↦ rfl
        right_inv := fun w ↦ rfl }
    rw [← Equiv.sum_comp eSub.symm]
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans
      (sum_noncommProdFinset M hcompat (Finset.univ.erase i₀))
    exact noncommProdFinset_congr (Finset.univ.erase i₀) _ _ _ _ fun j hj ↦ by
      simp [eSub, hj]
  simp_rw [prob_def]
  have h1 : ∀ u' : V, ∑ w : ∀ j : {j : ι // j ≠ i₀}, V,
      (if e.symm (u', w) i₀ = u then
        RCLike.re (((commProd M hcompat hsharp) (e.symm (u', w)) * ρ).trace) else 0) =
      if u' = u then RCLike.re ((M i₀ u' * ρ).trace) else 0 := by
    intro u'
    have hev : ∀ w, e.symm (u', w) i₀ = u' := fun w ↦ by simp [e]
    simp_rw [hev]
    by_cases hu : u' = u
    · subst hu
      simp only [ite_true]
      simp_rw [hsplit u' _, Matrix.mul_assoc]
      rw [← map_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, hsum_erase,
        Matrix.one_mul]
    · simp [hu]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Projecting the outcome `PMF` of `commProd` onto coordinate `i₀` recovers `(M i₀).pmf hρ`. -/
theorem map_eval_pmf_commProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → POVM d V 𝕜) (hcompat : AreCompatible M) (hsharp : ∀ i, (M i).IsSharp)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) (i₀ : ι) :
    ((commProd M hcompat hsharp).pmf hρ).map (fun v ↦ v i₀) = (M i₀).pmf hρ := by
  classical
  rw [← pmf_coarseGrain]
  ext u
  rw [pmf_apply, pmf_apply, prob_coarseGrain, sum_prob_commProd_eq]

end SharpAndCompatible

end POVM

end PaperLib.Matrix
