/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import PaperLib.Probability.Concentration.SubgaussianMomentClass
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Independent Column and Symmetric Random Matrix Entry Laws

Random column vector (`HasColEntryLaw`) and real symmetric random matrix (`HasSymmEntryLaw`) entry
law predicates, principal-minor and deleted-column independence along `Fin.succAbove`, Hanson–Wright
Euclidean norm concentration for `M *ᵥ X`, real symmetric operator-norm tail bounds via
`1 / 4`-nets, canonical product-space realizations, and non-vacuity witnesses. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.HasColEntryLaw`: measurable, mutually independent coordinates in
  `Fin n → ℝ`, each having law `μ` under `P`.
* `PaperLib.ProbabilityTheory.HasSymmEntryLaw`: entrywise measurable real symmetric random matrices
  whose upper-triangular entries `(A_{i,j})_{i ≤ j}` are mutually independent with law `μ`.
* `PaperLib.ProbabilityTheory.symmMatrixOfUpperTri`: symmetric `n × n` real matrix reconstructed
  from its upper-triangular coordinates.

## Main results

* `PaperLib.ProbabilityTheory.HasSymmEntryLaw.submatrix_succAbove`,
  `PaperLib.ProbabilityTheory.HasSymmEntryLaw.hasColEntryLaw_succAbove`,
  `PaperLib.ProbabilityTheory.HasSymmEntryLaw.indepFun_submatrix_succAbove`,
  `PaperLib.ProbabilityTheory.HasSymmEntryLaw.submatrix_principal`: principal minor and
  deleted-column decomposition along `Fin.succAbove`.
* `PaperLib.ProbabilityTheory.HasColEntryLaw.measureReal_abs_norm_mulVec_sub_frobenius_ge_le`:
  Hanson–Wright concentration of `‖M *ᵥ X‖` around `‖M‖_F` for `X ∼ col_n(μ)` with `μ ∈ Γ_B`.
* `PaperLib.ProbabilityTheory.HasSymmEntryLaw.measureReal_l2_opNorm_gt_le`: real symmetric
  operator-norm tail bound `ℙ(‖A‖ > t B √n) ≤ 2 exp(-(1 / 1024) t² n)` for `t ≥ 64`.
* `PaperLib.ProbabilityTheory.hasColEntryLaw_id_pi`,
  `PaperLib.ProbabilityTheory.hasSymmEntryLaw_symmMatrixOfUpperTri_pi`: canonical product-space
  realizations.

## References

* Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018. DOI: `10.1017/9781108231596`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013.
  DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* Mark Rudelson and Roman Vershynin, "The Littlewood–Offord problem and invertibility of random
  matrices", *Advances in Mathematics* (2008). DOI: `10.1016/j.aim.2008.01.010`.
* Mark Rudelson and Roman Vershynin, "Smallest singular value of a random rectangular matrix",
  *Communications on Pure and Applied Mathematics* (2009). DOI: `10.1002/cpa.20294`.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator ProbabilityTheory RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Random column and symmetric matrix law predicates -/

section EntryLaws

/-- Random column vector predicate `X ∼ col_n(μ)`: measurable, mutually independent coordinates
in `Fin n → ℝ`, each having law `μ` under `P`. -/
public def HasColEntryLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (μ : Measure ℝ) (P : Measure Ω) : Prop :=
  (∀ i, Measurable fun ω ↦ X ω i) ∧ iIndepFun (fun i ω ↦ X ω i) P ∧
    ∀ i, HasLaw (fun ω ↦ X ω i) μ P

/-- Characterization of `PaperLib.ProbabilityTheory.HasColEntryLaw`. -/
public theorem hasColEntryLaw_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (μ : Measure ℝ) (P : Measure Ω) : HasColEntryLaw X μ P ↔
      (∀ i, Measurable fun ω ↦ X ω i) ∧ iIndepFun (fun i ω ↦ X ω i) P ∧
        ∀ i, HasLaw (fun ω ↦ X ω i) μ P := Iff.rfl

/-- Random symmetric matrix predicate `A ∼ Sym_n(μ)`: entrywise measurable real symmetric matrices
whose upper-triangular entries `(A_{i,j})_{i ≤ j}` are mutually independent with law `μ`. -/
public def HasSymmEntryLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) (P : Measure Ω) : Prop :=
  (∀ ω, (A ω).IsSymm) ∧ (∀ i j, Measurable fun ω ↦ A ω i j) ∧
    iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.val.1 p.val.2) P ∧
    ∀ i j, i ≤ j → HasLaw (fun ω ↦ A ω i j) μ P

/-- Characterization of `PaperLib.ProbabilityTheory.HasSymmEntryLaw`. -/
public theorem hasSymmEntryLaw_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure ℝ) (P : Measure Ω) :
    HasSymmEntryLaw A μ P ↔ (∀ ω, (A ω).IsSymm) ∧ (∀ i j, Measurable fun ω ↦ A ω i j) ∧
      iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.val.1 p.val.2) P ∧
      ∀ i j, i ≤ j → HasLaw (fun ω ↦ A ω i j) μ P := Iff.rfl

section BasicMatrixAPI
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure ℝ} {P : Measure Ω}

/-- Coordinate measurability for `HasColEntryLaw`. -/
public theorem HasColEntryLaw.measurable_apply {X : Ω → Fin n → ℝ} (hX : HasColEntryLaw X μ P)
    (i : Fin n) : Measurable fun ω ↦ X ω i := hX.1 i

/-- Measurability of `X : Ω → Fin n → ℝ` as a vector-valued map. -/
public theorem HasColEntryLaw.measurable {X : Ω → Fin n → ℝ} (hX : HasColEntryLaw X μ P) :
    Measurable X := measurable_pi_iff.mpr hX.1

/-- Mutual independence of coordinates for `HasColEntryLaw`. -/
public theorem HasColEntryLaw.iIndepFun {X : Ω → Fin n → ℝ} (hX : HasColEntryLaw X μ P) :
    iIndepFun (fun i ω ↦ X ω i) P := hX.2.1

/-- Coordinate law `HasLaw` for `HasColEntryLaw`. -/
public theorem HasColEntryLaw.hasLaw {X : Ω → Fin n → ℝ} (hX : HasColEntryLaw X μ P) (i : Fin n) :
    HasLaw (fun ω ↦ X ω i) μ P := hX.2.2 i

/-- Every measure carrying `HasColEntryLaw` is a probability measure. -/
public theorem HasColEntryLaw.isProbabilityMeasure {X : Ω → Fin n → ℝ}
    (hX : HasColEntryLaw X μ P) : IsProbabilityMeasure P := hX.2.1.isProbabilityMeasure

/-- Pointwise symmetry `(A ω).IsSymm` for `HasSymmEntryLaw`. -/
public theorem HasSymmEntryLaw.isSymm {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasSymmEntryLaw A μ P) (ω : Ω) : (A ω).IsSymm := hA.1 ω

/-- Entrywise symmetry `A ω j i = A ω i j` for `HasSymmEntryLaw`. -/
public theorem HasSymmEntryLaw.apply_symm {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasSymmEntryLaw A μ P) (ω : Ω) (i j : Fin n) : A ω j i = A ω i j := (hA.1 ω).apply i j

/-- Entrywise measurability for `HasSymmEntryLaw`. -/
public theorem HasSymmEntryLaw.measurable_entry {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasSymmEntryLaw A μ P) (i j : Fin n) : Measurable fun ω ↦ A ω i j := hA.2.1 i j

/-- Matrix-valued measurability of `A` for `HasSymmEntryLaw`. -/
public theorem HasSymmEntryLaw.measurable {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasSymmEntryLaw A μ P) : Measurable A := Matrix.measurable_iff.mpr hA.2.1

/-- Upper-triangular mutual independence for `HasSymmEntryLaw`. -/
public theorem HasSymmEntryLaw.iIndepFun_upperTri {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasSymmEntryLaw A μ P) :
    iIndepFun (fun p : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ fun ω ↦ A ω p.val.1 p.val.2) P :=
  hA.2.2.1

/-- Every entry `A ω i j` (including below the diagonal, by symmetry) has law `μ`. -/
public theorem HasSymmEntryLaw.hasLaw {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasSymmEntryLaw A μ P) (i j : Fin n) : HasLaw (fun ω ↦ A ω i j) μ P := by
  rcases le_total i j with hij | hji
  · exact hA.2.2.2 i j hij
  · rw [show (fun ω ↦ A ω i j) = fun ω ↦ A ω j i from funext fun ω ↦ hA.apply_symm ω j i]
    exact hA.2.2.2 j i hji

/-- Every measure carrying `HasSymmEntryLaw` is a probability measure. -/
public theorem HasSymmEntryLaw.isProbabilityMeasure {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : HasSymmEntryLaw A μ P) : IsProbabilityMeasure P := hA.2.2.1.isProbabilityMeasure

end BasicMatrixAPI

end EntryLaws

/-! ### 2. Principal minor and deleted-column decomposition -/

section PrincipalMinor

/-- Restricting a random symmetric matrix `A` along `i.succAbove` preserves `HasSymmEntryLaw`. -/
public theorem HasSymmEntryLaw.submatrix_succAbove {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hA : HasSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    HasSymmEntryLaw (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove) μ P := by
  refine ⟨fun ω ↦ (hA.isSymm ω).submatrix i.succAbove,
    fun a b ↦ hA.measurable_entry (i.succAbove a) (i.succAbove b), ?_,
    fun a b hab ↦ hA.2.2.2 (i.succAbove a) (i.succAbove b)
      ((Fin.strictMono_succAbove i).monotone hab)⟩
  let U := {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≤ ij.2}
  let g : {ab : Fin n × Fin n // ab.1 ≤ ab.2} → U :=
    fun p ↦ ⟨(i.succAbove p.val.1, i.succAbove p.val.2),
        (Fin.strictMono_succAbove i).monotone p.property⟩
  have hg : Function.Injective g := fun p₁ p₂ hEq ↦ Subtype.ext (Prod.ext
    ((Fin.strictMono_succAbove i).injective (congrArg (fun q : U ↦ q.val.1) hEq))
    ((Fin.strictMono_succAbove i).injective (congrArg (fun q : U ↦ q.val.2) hEq)))
  exact hA.iIndepFun_upperTri.precomp hg

/-- The off-diagonal column `(fun ω j ↦ A ω (i.succAbove j) i)` of a `HasSymmEntryLaw` matrix
satisfies `HasColEntryLaw`. -/
public theorem HasSymmEntryLaw.hasColEntryLaw_succAbove {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hA : HasSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    HasColEntryLaw (fun ω j ↦ A ω (i.succAbove j) i) μ P := by
  refine ⟨fun j ↦ hA.measurable_entry (i.succAbove j) i, ?_,
    fun j ↦ hA.hasLaw (i.succAbove j) i⟩
  let UIdx := {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≤ ij.2}
  let g : Fin n → UIdx := fun j ↦
    if h : i.succAbove j ≤ i then ⟨(i.succAbove j, i), h⟩ else ⟨(i, i.succAbove j), le_of_not_ge h⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ hEq ↦ by
    dsimp only [g] at hEq; split_ifs at hEq with h1 h2 h2
    · exact (Fin.strictMono_succAbove i).injective (congrArg (fun p : UIdx ↦ p.val.1) hEq)
    · exact absurd (congrArg (fun p : UIdx ↦ p.val.1) hEq) (Fin.succAbove_ne i j₁)
    · exact absurd (congrArg (fun p : UIdx ↦ p.val.1) hEq).symm (Fin.succAbove_ne i j₂)
    · exact (Fin.strictMono_succAbove i).injective (congrArg (fun p : UIdx ↦ p.val.2) hEq)
  have hEq : (fun (j : Fin n) ω ↦ A ω (i.succAbove j) i) =
      fun j ω ↦ A ω (g j).val.1 (g j).val.2 := by
    ext j ω; dsimp only [g]; split_ifs with h
    · rfl
    · exact hA.apply_symm ω i (i.succAbove j)
  rw [hEq]; exact hA.iIndepFun_upperTri.precomp hg_inj

/-- Independence of the `i.succAbove` principal minor and the deleted off-diagonal column. -/
public theorem HasSymmEntryLaw.indepFun_submatrix_succAbove {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hA : HasSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    IndepFun (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove)
      (fun ω j ↦ A ω (i.succAbove j) i) P := by
  let UIdx := {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≤ ij.2}
  let S_min : Finset UIdx := Finset.univ.filter fun p : UIdx ↦ p.val.1 ≠ i ∧ p.val.2 ≠ i
  let S_col : Finset UIdx := Finset.univ.filter fun p : UIdx ↦
    (p.val.1 = i ∧ p.val.2 ≠ i) ∨ (p.val.1 ≠ i ∧ p.val.2 = i)
  have hdisj : Disjoint S_min S_col := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S_min, S_col, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.elim (fun h ↦ h1.1 h.1) (fun h ↦ h1.2 h.2)
  have hind_sets := hA.iIndepFun_upperTri.indepFun_finset S_min S_col hdisj
    (fun p ↦ hA.measurable_entry p.val.1 p.val.2)
  let fMin : (S_min → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun u a b ↦
    if h : i.succAbove a ≤ i.succAbove b then
      u ⟨⟨(i.succAbove a, i.succAbove b), h⟩,
        by simp [S_min, Fin.succAbove_ne i a, Fin.succAbove_ne i b]⟩
    else u ⟨⟨(i.succAbove b, i.succAbove a), le_of_not_ge h⟩,
      by simp [S_min, Fin.succAbove_ne i a, Fin.succAbove_ne i b]⟩
  let fCol : (S_col → ℝ) → (Fin n → ℝ) := fun u j ↦
    if h : i.succAbove j ≤ i then
      u ⟨⟨(i.succAbove j, i), h⟩, by simp [S_col, Fin.succAbove_ne i j]⟩
    else u ⟨⟨(i, i.succAbove j), le_of_not_ge h⟩, by simp [S_col, Fin.succAbove_ne i j]⟩
  have hfMin : Measurable fMin := Matrix.measurable_iff.mpr fun a b ↦ by
    dsimp only [fMin]; split_ifs <;> exact measurable_pi_apply _
  have hfCol : Measurable fCol := measurable_pi_iff.mpr fun j ↦ by
    dsimp only [fCol]; split_ifs <;> exact measurable_pi_apply _
  have hcomp := hind_sets.comp hfMin hfCol
  have hEqMin : (fMin ∘ fun ω (p : S_min) ↦ A ω p.val.val.1 p.val.val.2) =
      fun ω ↦ (A ω).submatrix i.succAbove i.succAbove := by
    ext ω a b
    change fMin (fun p ↦ A ω p.val.val.1 p.val.val.2) a b = A ω (i.succAbove a) (i.succAbove b)
    dsimp only [fMin]; split_ifs with h
    · rfl
    · exact hA.apply_symm ω (i.succAbove a) (i.succAbove b)
  have hEqCol : (fCol ∘ fun ω (p : S_col) ↦ A ω p.val.val.1 p.val.val.2) =
      fun ω j ↦ A ω (i.succAbove j) i := by
    ext ω j; change fCol (fun p ↦ A ω p.val.val.1 p.val.val.2) j = A ω (i.succAbove j) i
    dsimp only [fCol]; split_ifs with h
    · rfl
    · exact hA.apply_symm ω (i.succAbove j) i
  rwa [hEqMin, hEqCol] at hcomp

/-- **Principal minor decomposition (`Fin.succAbove`)**: restricting `A` along `i.succAbove`
preserves `HasSymmEntryLaw`, the deleted column `(fun ω j ↦ A ω (i.succAbove j) i)` satisfies
`HasColEntryLaw`, and the principal minor and deleted column are mutually independent. -/
public theorem HasSymmEntryLaw.submatrix_principal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hA : HasSymmEntryLaw A μ P) (i : Fin (n + 1)) :
    HasSymmEntryLaw (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove) μ P ∧
      HasColEntryLaw (fun ω j ↦ A ω (i.succAbove j) i) μ P ∧
      IndepFun (fun ω ↦ (A ω).submatrix i.succAbove i.succAbove)
        (fun ω j ↦ A ω (i.succAbove j) i) P :=
  ⟨hA.submatrix_succAbove i, hA.hasColEntryLaw_succAbove i, hA.indepFun_submatrix_succAbove i⟩

end PrincipalMinor

/-! ### 3. Hanson–Wright norm concentration and symmetric operator-norm tail bounds -/

section NormConcentration

private lemma max_le_abs_sq_sub_one {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (h : δ ≤ |z - 1|) :
    max δ (δ ^ 2) ≤ |z ^ 2 - 1| := by
  rcases le_or_gt 1 z with hz1 | hz1
  · rw [abs_of_nonneg (sub_nonneg.mpr hz1)] at h
    rw [abs_of_nonneg (by nlinarith : 0 ≤ z ^ 2 - 1), max_le_iff]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [abs_of_neg (sub_neg.mpr hz1)] at h
    rw [abs_of_neg (by nlinarith : z ^ 2 - 1 < 0), neg_sub, max_le_iff]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma matrix_sum_sq_pos_of_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M ≠ 0) : 0 < ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  by_contra hle; push Not at hle
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  apply hM; ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).mp (le_antisymm hle hnn) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 j
    (Finset.mem_univ j))

private lemma sum_sq_transpose_mul_self_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j₁ : Fin n, ∑ j₂ : Fin n, (Mᵀ * M) j₁ j₂ ^ 2 ≤
      ‖M‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j₂ _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])
  let c : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ M i j₂)
  have hcol : ∑ j₁ : Fin n, (Mᵀ * M) j₁ j₂ ^ 2 =
      ‖(WithLp.toLp 2 (Mᵀ *ᵥ c.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [c, Matrix.mul_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  have hc_norm : ‖c‖ ^ 2 = ∑ i : Fin m, M i j₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [c, Real.norm_eq_abs]
  have htr_norm : ‖Mᵀ‖ = ‖M‖ := Matrix.l2_opNorm_transpose M
  rw [hcol, ← hc_norm, ← mul_pow, ← htr_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (Mᵀ.l2_opNorm_mulVec c) 2

/-- **Euclidean norm concentration for `M *ᵥ X` via Hanson–Wright**: for `X ∼ col_n(μ)` with
`μ ∈ Γ_B`, any nonzero matrix `M : Matrix (Fin m) (Fin n) ℝ`, and every `t ≥ 0`,
`ℙ(|‖M X‖₂ - ‖M‖_F| ≥ t) ≤ 2 exp(-(1 / 2097152) t² / (B⁴ ‖M‖²))`. -/
public theorem HasColEntryLaw.measureReal_abs_norm_mulVec_sub_frobenius_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {X : Ω → Fin n → ℝ} {μ : Measure ℝ}
    {P : Measure Ω} {B : ℝ} (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |‖(WithLp.toLp 2 (M *ᵥ X ω) : EuclideanSpace ℝ (Fin m))‖ -
        Real.sqrt (∑ i : Fin m, ∑ j : Fin n, M i j ^ 2)|} ≤
      2 * Real.exp (-(1 / 2097152 : ℝ) * t ^ 2 / (B ^ 4 * ‖M‖ ^ 2)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  have hM_norm_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM
  have hn_ne : Nonempty (Fin n) := by
    by_contra hempty; have : IsEmpty (Fin n) := not_nonempty_iff.mp hempty
    exact hM (Matrix.ext fun _ j ↦ isEmptyElim j)
  obtain ⟨j₀⟩ := hn_ne
  have : IsProbabilityMeasure μ := (hX.hasLaw j₀).isProbabilityMeasure_iff.mp inferInstance
  set S₂ : ℝ := ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2
  have hS₂_pos : 0 < S₂ := matrix_sum_sq_pos_of_ne_zero hM
  set F : ℝ := Real.sqrt S₂
  have hF_pos : 0 < F := Real.sqrt_pos.mpr hS₂_pos
  have hF_sq : F ^ 2 = S₂ := Real.sq_sqrt hS₂_pos.le
  set G : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M
  have hG_norm : ‖G‖ = ‖M‖ ^ 2 := by
    simpa [G, sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self M
  have hG_ne : G ≠ 0 := norm_pos_iff.mp (by rw [hG_norm]; positivity)
  set K : ℝ≥0 := ⟨32 * B ^ 2, by positivity⟩
  have hK_pos : 0 < (K : ℝ) := by change 0 < 32 * B ^ 2; positivity
  have hcoord_subg : ∀ j : Fin n, HasSubgaussianMGF (fun ω ↦ X ω j) K P := fun j ↦
    (HasSubgaussianMGF.id_map_iff (hX.measurable_apply j).aemeasurable).mp
      ((hX.hasLaw j).map_eq ▸ IsSubgaussianUnitVar.hasSubgaussianMGF hμ)
  have hquad_eq (ω : Ω) :
      quadForm G (fun j ω' ↦ X ω' j) ω =
        ‖(WithLp.toLp 2 (M *ᵥ X ω) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
    rw [quadForm_def, EuclideanSpace.norm_sq_eq]
    calc ∑ j₁ : Fin n, ∑ j₂ : Fin n, G j₁ j₂ * X ω j₁ * X ω j₂
        = ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ i : Fin m, (M i j₁ * X ω j₁) * (M i j₂ * X ω j₂) :=
          Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by
            simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n, (M i j₁ * X ω j₁) * (M i j₂ * X ω j₂) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ i : Fin m, ‖(WithLp.toLp 2 (M *ᵥ X ω) : EuclideanSpace ℝ (Fin m)) i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, sq]
            change _ = (∑ j₁ : Fin n, M i j₁ * X ω j₁) * ∑ j₂ : Fin n, M i j₂ * X ω j₂
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hquad_mean : ∫ ω', quadForm G (fun j ω'' ↦ X ω'' j) ω' ∂P = F ^ 2 := by
    have hcoord_var (j : Fin n) : IsSubgaussianUnitVar (fun ω ↦ X ω j) P B :=
      (HasLaw.isSubgaussianUnitVar_iff (hX.hasLaw j)).mpr hμ
    have hmem2 (j : Fin n) : MemLp (fun ω ↦ X ω j) 2 P := (hcoord_var j).memLp_two
    have hint_sq (j : Fin n) : Integrable (fun ω ↦ X ω j ^ 2) P :=
      (memLp_two_iff_integrable_sq (hX.measurable_apply j).aestronglyMeasurable).mp (hmem2 j)
    rw [integral_quadForm_eq_sum_diag G hX.iIndepFun (fun j ↦ (hcoord_var j).integrable)
      hint_sq (fun j ↦ (hcoord_var j).integral_eq_zero)]
    have hdiag : ∑ j : Fin n, G j j * ∫ ω', X ω' j ^ 2 ∂P = ∑ j : Fin n, G j j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hcoord_var j).integral_sq_eq_one, mul_one]
    rw [hdiag, hF_sq]; simp only [S₂, G, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  set s : ℝ := max (t * F) (t ^ 2)
  have hs_nn : 0 ≤ s := le_max_of_le_right (sq_nonneg t)
  have hsub : {ω | t ≤ |‖(WithLp.toLp 2 (M *ᵥ X ω) : EuclideanSpace ℝ (Fin m))‖ - F|} ⊆
      {ω | s ≤ |quadForm G (fun j ω' ↦ X ω' j) ω -
        ∫ ω', quadForm G (fun j ω'' ↦ X ω'' j) ω' ∂P|} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; rw [hquad_eq, hquad_mean]
    set Nω : ℝ := ‖(WithLp.toLp 2 (M *ᵥ X ω) : EuclideanSpace ℝ (Fin m))‖
    have hdiv : t / F ≤ |Nω / F - 1| := by
      rw [show Nω / F - 1 = (Nω - F) / F by field_simp [hF_pos.ne'], abs_div, abs_of_pos hF_pos]
      exact div_le_div_of_nonneg_right hω hF_pos.le
    have hmul := mul_le_mul_of_nonneg_right (max_le_abs_sq_sub_one
      (div_nonneg (norm_nonneg _) hF_pos.le) (div_nonneg ht hF_pos.le) hdiv) (sq_nonneg F)
    have hL : max (t / F) ((t / F) ^ 2) * F ^ 2 = s := by
      rw [max_mul_of_nonneg _ _ (sq_nonneg F)]
      dsimp [s]; congr 1 <;> field_simp [hF_pos.ne']
    have hR : |(Nω / F) ^ 2 - 1| * F ^ 2 = |Nω ^ 2 - F ^ 2| :=
      (congrArg (|(Nω / F) ^ 2 - 1| * ·) (abs_of_pos (pow_pos hF_pos 2)).symm).trans
        ((abs_mul _ _).symm.trans (by congr 1; field_simp [hF_pos.ne']))
    rwa [hL, hR] at hmul
  have hhw := hX.iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le_of_hasSubgaussianMGF
    hcoord_subg hK_pos hG_ne hs_nn
  refine (measureReal_mono hsub (measure_ne_top P _)).trans (hhw.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hG_frob : ∑ j₁ : Fin n, ∑ j₂ : Fin n, G j₁ j₂ ^ 2 ≤ ‖M‖ ^ 2 * F ^ 2 := by
    rw [hF_sq]; exact sum_sq_transpose_mul_self_le M
  have hG_frob_pos : 0 < ∑ j₁ : Fin n, ∑ j₂ : Fin n, G j₁ j₂ ^ 2 :=
    matrix_sum_sq_pos_of_ne_zero hG_ne
  have harm1 : t ^ 2 / (1024 * B ^ 4 * ‖M‖ ^ 2) ≤
      s ^ 2 / ((K : ℝ) ^ 2 * ∑ j₁ : Fin n, ∑ j₂ : Fin n, G j₁ j₂ ^ 2) := by
    have hs2_ge : t ^ 2 * F ^ 2 ≤ s ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (le_max_left (t * F) (t ^ 2)) 2; linarith
    have hden_le : (K : ℝ) ^ 2 * (∑ j₁ : Fin n, ∑ j₂ : Fin n, G j₁ j₂ ^ 2) ≤
        (1024 * B ^ 4 * ‖M‖ ^ 2) * F ^ 2 := by
      rw [show (K : ℝ) ^ 2 = 1024 * B ^ 4 by change (32 * B ^ 2) ^ 2 = _; ring]
      exact (mul_le_mul_of_nonneg_left hG_frob (by positivity : 0 ≤ 1024 * B ^ 4)).trans_eq
        (by ring)
    exact (show t ^ 2 / (1024 * B ^ 4 * ‖M‖ ^ 2) =
        (t ^ 2 * F ^ 2) / ((1024 * B ^ 4 * ‖M‖ ^ 2) * F ^ 2) by field_simp [hF_pos.ne']).trans_le
      ((div_le_div_of_nonneg_right hs2_ge (by positivity)).trans
        (div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hden_le))
  have harm2 : t ^ 2 / (1024 * B ^ 4 * ‖M‖ ^ 2) ≤ s / ((K : ℝ) * ‖G‖) := by
    have hB24 : B ^ 2 ≤ 2 * B ^ 4 := by nlinarith [hB2_ge]
    have hden_le : (K : ℝ) * ‖G‖ ≤ 1024 * B ^ 4 * ‖M‖ ^ 2 := by
      rw [show (K : ℝ) = 32 * B ^ 2 from rfl, hG_norm]; nlinarith [hB24, sq_nonneg ‖M‖]
    exact (div_le_div_of_nonneg_right (le_max_right (t * F) (t ^ 2)) (by positivity)).trans
      (div_le_div_of_nonneg_left hs_nn (by rw [hG_norm]; positivity) hden_le)
  have hmin := le_min harm1 harm2
  rw [show -(1 / 2097152 : ℝ) * t ^ 2 / (B ^ 4 * ‖M‖ ^ 2) =
      -(1 / 2048 : ℝ) * (t ^ 2 / (1024 * B ^ 4 * ‖M‖ ^ 2)) by
    field_simp [hB_pos.ne', hM_norm_pos.ne']; ring]
  linarith

end NormConcentration

section OperatorNorm

private lemma sum_filter_diag_real {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 = p.2), f p.1 p.2 =
      ∑ i : Fin n, f i i := by
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun i _ ↦ ⟨(i, i), by simp, rfl⟩) ?_
  · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Prod.ext h (h1.symm.trans (h.trans h2))
  · rintro ⟨i, j⟩ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; subst h; rfl

private lemma sum_symm_eq_sum_upperTri {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hg : ∀ i j, g j i = g i j) :
    ∑ i : Fin n, ∑ j : Fin n, g i j =
      ∑ p : {ij : Fin n × Fin n // ij.1 ≤ ij.2},
        (if p.val.1 = p.val.2 then g p.val.1 p.val.2 else 2 * g p.val.1 p.val.2) := by
  rw [← Fintype.sum_prod_type' g,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
      (fun p ↦ p.1 = p.2), sum_filter_diag_real,
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬p.1 = p.2)) (fun p ↦ p.1 < p.2)]
  have hlt_eq : (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬p.1 = p.2)).filter
      (fun p ↦ p.1 < p.2) = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
  have hgt_eq : (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬p.1 = p.2)).filter
      (fun p ↦ ¬p.1 < p.2) = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hnot⟩ ↦ lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne),
      fun h ↦ ⟨ne_of_gt h, not_lt.mpr h.le⟩⟩
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), g p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), g p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun ⟨_, _⟩ h ↦ by simpa using h)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa using h, rfl⟩) (fun ⟨i, j⟩ _ ↦ hg j i)
  rw [hlt_eq, hgt_eq, hswap, ← two_mul]
  let h : Fin n → Fin n → ℝ := fun i j ↦ if i = j then g i j else 2 * g i j
  have hsub : ∑ p : {ij : Fin n × Fin n // ij.1 ≤ ij.2}, h p.val.1 p.val.2 =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≤ p.2), h p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ p.val)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩)
      (fun _ _ _ _ h' ↦ Subtype.ext h')
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)) (fun p ↦ p.1 = p.2)]
  have heq_f : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).filter
      (fun p ↦ p.1 = p.2) = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨hp.le, hp⟩⟩
  have hlt_f : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).filter
      (fun p ↦ ¬p.1 = p.2) = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hp ↦ ⟨hp.le, ne_of_lt hp⟩⟩
  rw [heq_f, hlt_f, sum_filter_diag_real, Finset.mul_sum]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [h]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [h, ne_of_lt hp]

private lemma symm_quadForm_eq_upperTri_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (y : Fin n → ℝ) :
    y ⬝ᵥ (M *ᵥ y) = ∑ p : {ij : Fin n × Fin n // ij.1 ≤ ij.2},
      (if p.val.1 = p.val.2 then y p.val.1 ^ 2 else 2 * y p.val.1 * y p.val.2) *
        M p.val.1 p.val.2 := by
  have hsum_all : y ⬝ᵥ (M *ᵥ y) = ∑ i : Fin n, ∑ j : Fin n, y i * M i j * y j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_all, sum_symm_eq_sum_upperTri (fun i j ↦ y i * M i j * y j)
    (fun i j ↦ by rw [hM.apply i j]; ring)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with heq
  · rw [heq]; ring
  · ring

private lemma symm_l2_opNorm_le_two_mul_sup_net {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) {S : Finset (EuclideanSpace ℝ (Fin n))}
    (hball : ∀ y ∈ S, ‖y‖ ≤ 1)
    (hcov : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4)
    {u : ℝ} (hu : 0 ≤ u) (hbound : ∀ y ∈ S, |y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤ u) :
    ‖M‖ ≤ 2 * u := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show M = 0 from Matrix.ext fun i _ ↦ Fin.elim0 i, norm_zero]; positivity
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    have hhalf : ‖hMH.eigenvalues‖ ≤ u + (1 / 2 : ℝ) * ‖M‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
      let x : EuclideanSpace ℝ (Fin n) := hMH.eigenvectorBasis k
      have hx_norm : ‖x‖ = 1 := hMH.eigenvectorBasis.norm_eq_one k
      obtain ⟨y, hyS, hxy⟩ := hcov x hx_norm.le
      have hx_quad : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = hMH.eigenvalues k := by
        have heig : M *ᵥ x.ofLp = hMH.eigenvalues k • x.ofLp := by
          simpa [x] using hMH.mulVec_eigenvectorBasis k
        have h1 := EuclideanSpace.norm_sq_eq x
        rw [hx_norm, one_pow] at h1
        have hunit : x.ofLp ⬝ᵥ x.ofLp = 1 := by
          simp only [Real.norm_eq_abs, sq_abs] at h1
          simpa only [dotProduct, sq] using h1.symm
        rw [heig, dotProduct_smul, smul_eq_mul, hunit, mul_one]
      let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
      have hdiff : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) - y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) =
          ⟪x - y, T x⟫ + ⟪y, T (x - y)⟫ := by
        have hinner (a b : EuclideanSpace ℝ (Fin n)) : ⟪a, T b⟫ = a.ofLp ⬝ᵥ (M *ᵥ b.ofLp) := by
          simp [T, PiLp.inner_apply, dotProduct, mul_comm]
        rw [inner_sub_left, map_sub, inner_sub_right, hinner x x, hinner y x, hinner y y]; ring
      have hnorm_diff : |hMH.eigenvalues k - y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤ (1 / 2 : ℝ) * ‖M‖ := by
        rw [← hx_quad, hdiff]
        calc |⟪x - y, T x⟫ + ⟪y, T (x - y)⟫|
            ≤ ‖x - y‖ * (‖T‖ * ‖x‖) + ‖y‖ * (‖T‖ * ‖x - y‖) :=
              ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
                (abs_real_inner_le_norm _ _))).trans (add_le_add
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T x) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T (x - y))
                    (norm_nonneg _)))
          _ = ‖x - y‖ * (‖M‖ * 1) + ‖y‖ * (‖M‖ * ‖x - y‖) := by
              rw [show ‖T‖ = ‖M‖ from Matrix.l2_opNorm_toEuclideanCLM M, hx_norm]
          _ ≤ (1 / 4) * (‖M‖ * 1) + 1 * (‖M‖ * (1 / 4)) := by gcongr; exact hball y hyS
          _ = (1 / 2 : ℝ) * ‖M‖ := by ring
      rw [Real.norm_eq_abs]
      have htri : |hMH.eigenvalues k| ≤
          |hMH.eigenvalues k - y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| + |y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| := by
        simpa [sub_add_cancel] using abs_add_le
          (hMH.eigenvalues k - y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) (y.ofLp ⬝ᵥ (M *ᵥ y.ofLp))
      linarith [hbound y hyS]
    rw [← hMH.l2_opNorm_eq_norm_eigenvalues] at hhalf; linarith

/-- **Real symmetric operator-norm tail bound**: for `A ∼ Sym_n(μ)` with `μ ∈ Γ_B` and every
`t ≥ 64`, `ℙ(‖A‖ > t B √n) ≤ 2 exp(-(1 / 1024) t² n)`. -/
public theorem HasSymmEntryLaw.measureReal_l2_opNorm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    {B : ℝ} (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {t : ℝ} (ht : 64 ≤ t) :
    P.real {ω | t * B * Real.sqrt n < ‖A ω‖} ≤
      2 * Real.exp (-(1 / 1024 : ℝ) * t ^ 2 * (n : ℝ)) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  rcases eq_or_ne n 0 with rfl | hn
  · have hA0 (ω : Ω) : ‖A ω‖ = 0 := by
      rw [show A ω = 0 from Matrix.ext fun i _ ↦ Fin.elim0 i, norm_zero]
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, hA0, lt_self_iff_false, ofPred_false,
      measureReal_empty, Real.exp_zero, mul_one]; norm_num
  · have hB_pos : 0 < B := hμ.pos_bound
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have : IsProbabilityMeasure μ := (hA.hasLaw i₀ i₀).isProbabilityMeasure_iff.mp inferInstance
    obtain ⟨S, hSsub, hScov_m, hScard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
      (E := EuclideanSpace ℝ (Fin n)) (x := 0) (r := 1) (ε := (1 / 4 : ℝ≥0))
      (by norm_num) Subset.rfl
    have hSball : ∀ y ∈ S, ‖y‖ ≤ 1 := fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hSsub hy
    have hScov : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4 := by
      intro x hx
      obtain ⟨y, hyS, hxy⟩ := hScov_m (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      refine ⟨y, Finset.mem_coe.mp hyS, ?_⟩
      change edist x y ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) at hxy
      rw [edist_dist, dist_eq_norm] at hxy
      exact ((ENNReal.ofReal_le_iff_le_toReal (by simp)).mp hxy).trans_eq (by norm_num)
    have hScard9 : (S.card : ℝ) ≤ (9 : ℝ) ^ n := by
      rw [finrank_euclideanSpace_fin] at hScard; exact hScard.trans_eq (by norm_num)
    set K : ℝ≥0 := ⟨32 * B ^ 2, by positivity⟩
    let UIdx := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
    let X : UIdx → Ω → ℝ := fun p ω ↦ A ω p.val.1 p.val.2
    have hX_subG : ∀ p : UIdx, HasSubgaussianMGF (X p) K P := fun p ↦
      (HasSubgaussianMGF.id_map_iff (hA.measurable_entry p.val.1 p.val.2).aemeasurable).mp
        ((hA.2.2.2 p.val.1 p.val.2 p.property).map_eq ▸ IsSubgaussianUnitVar.hasSubgaussianMGF hμ)
    let u : ℝ := t * B * Real.sqrt n / 2
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hsub : {ω | t * B * Real.sqrt n < ‖A ω‖} ⊆
        ⋃ y ∈ S, {ω | u ≤ |y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} := fun ω hω ↦ by
      by_contra hnot; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
      have hle := symm_l2_opNorm_le_two_mul_sup_net (hA.isSymm ω) hSball hScov hu_nn
        fun y hy ↦ (hnot y hy).le
      have hlt : t * B * Real.sqrt n < ‖A ω‖ := hω
      linarith [show 2 * u = t * B * Real.sqrt n by dsimp [u]; ring]
    have hpoint (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ ≤ 1) :
        P.real {ω | u ≤ |y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} ≤
          2 * Real.exp (-(t ^ 2 / 512) * (n : ℝ)) := by
      let coeff : UIdx → ℝ := fun p ↦
        if p.val.1 = p.val.2 then y.ofLp p.val.1 ^ 2 else 2 * y.ofLp p.val.1 * y.ofLp p.val.2
      have hfun : (fun ω ↦ y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)) = fun ω ↦ ∑ p : UIdx, coeff p * X p ω :=
        funext fun ω ↦ symm_quadForm_eq_upperTri_sum (hA.isSymm ω) y.ofLp
      have hvar_sum : ∑ p : UIdx, coeff p ^ 2 ≤ 2 := by
        have hdom : ∑ p : UIdx, coeff p ^ 2 ≤
            ∑ p : UIdx, (if p.val.1 = p.val.2 then 2 * (y.ofLp p.val.1 ^ 2 * y.ofLp p.val.2 ^ 2)
              else 2 * (2 * (y.ofLp p.val.1 ^ 2 * y.ofLp p.val.2 ^ 2))) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          dsimp [coeff]; split_ifs with heq
          · rw [heq]; nlinarith [pow_nonneg (sq_nonneg (y.ofLp p.val.2)) 2]
          · linarith
        rw [← sum_symm_eq_sum_upperTri (fun i j ↦ 2 * (y.ofLp i ^ 2 * y.ofLp j ^ 2))
          (fun _ _ ↦ by ring)] at hdom
        have hfac : ∑ i : Fin n, ∑ j : Fin n, 2 * (y.ofLp i ^ 2 * y.ofLp j ^ 2) =
            2 * (∑ i : Fin n, y.ofLp i ^ 2) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
        have hnrm : ∑ i : Fin n, y.ofLp i ^ 2 = ‖y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
        have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        rw [hfac, hnrm] at hdom; nlinarith [hy2, sq_nonneg ‖y‖]
      let cSum : ℝ≥0 := ∑ p : UIdx, NNReal.mk (coeff p ^ 2) (sq_nonneg _) * K
      have hcSum_le : cSum ≤ 2 * K := by
        rw [← NNReal.coe_le_coe]
        simp only [cSum, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_ofNat,
          ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hvar_sum K.coe_nonneg
      have hsubG_y : HasSubgaussianMGF (fun ω ↦ y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)) (2 * K) P := by
        rw [hfun]
        have hsum : HasSubgaussianMGF (fun ω ↦ ∑ p : UIdx, coeff p * X p ω) cSum P :=
          HasSubgaussianMGF.sum_of_iIndepFun
            (hA.iIndepFun_upperTri.comp (fun p x ↦ coeff p * x) fun _ ↦ by fun_prop)
            (fun p _ ↦ (hX_subG p).const_mul (coeff p))
        exact ⟨hsum.integrable_exp_mul, fun s ↦ (hsum.mgf_le s).trans (Real.exp_le_exp.mpr (by
          have hle : (cSum : ℝ) ≤ ((2 * K : ℝ≥0) : ℝ) := hcSum_le
          gcongr))⟩
      have htail : P.real {ω | u ≤ |y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} ≤
          2 * Real.exp (-u ^ 2 / (2 * ((2 * K : ℝ≥0) : ℝ))) := by
        have hcov_abs : {ω | u ≤ |y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} ⊆
            {ω | u ≤ y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)} ∪ {ω | u ≤ -(y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp))} :=
          fun _ hω ↦ le_abs.mp (mem_ofPred_eq.mp hω)
        have hpos : P.real {ω | u ≤ y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)} ≤
            Real.exp (-u ^ 2 / (2 * ((2 * K : ℝ≥0) : ℝ))) := hsubG_y.measure_ge_le hu_nn
        have hneg : P.real {ω | u ≤ -(y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp))} ≤
            Real.exp (-u ^ 2 / (2 * ((2 * K : ℝ≥0) : ℝ))) := hsubG_y.neg.measure_ge_le hu_nn
        calc P.real {ω | u ≤ |y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|}
            ≤ P.real ({ω | u ≤ y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)} ∪
                {ω | u ≤ -(y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp))}) :=
              measureReal_mono hcov_abs (measure_ne_top P _)
          _ ≤ P.real {ω | u ≤ y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)} +
                P.real {ω | u ≤ -(y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp))} := measureReal_union_le _ _
          _ ≤ 2 * Real.exp (-u ^ 2 / (2 * ((2 * K : ℝ≥0) : ℝ))) := by linarith
      refine htail.trans_eq ?_
      congr 2
      rw [show u ^ 2 = t ^ 2 * B ^ 2 * (n : ℝ) / 4 by
          dsimp [u]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring,
        show ((2 * K : ℝ≥0) : ℝ) = 64 * B ^ 2 by push_cast; change 2 * (32 * B ^ 2) = _; ring]
      field_simp [hB_pos.ne']; ring
    have h9_le : (9 : ℝ) ≤ Real.exp 3 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← exp_natCast_mul]; norm_num]
      exact (by norm_num : (9 : ℝ) ≤ (27 / 10) ^ 3).trans (pow_le_pow_left₀ (by positivity) he 3)
    have hcard_exp : (S.card : ℝ) * Real.exp (-(t ^ 2 / 512) * (n : ℝ)) ≤
        Real.exp (-(1 / 1024 : ℝ) * t ^ 2 * (n : ℝ)) := by
      have htn : 4096 * (n : ℝ) ≤ t ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hn_pos.le
      refine (mul_le_mul_of_nonneg_right
        (hScard9.trans (pow_le_pow_left₀ (by positivity) h9_le n)) (Real.exp_nonneg _)).trans ?_
      rw [← exp_natCast_mul, ← Real.exp_add, show (n : ℝ) * 3 = 3 * (n : ℝ) by ring]
      exact Real.exp_le_exp.mpr (by linarith)
    calc P.real {ω | t * B * Real.sqrt n < ‖A ω‖}
        ≤ ∑ y ∈ S, P.real {ω | u ≤ |y.ofLp ⬝ᵥ (A ω *ᵥ y.ofLp)|} :=
          (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le S _)
      _ ≤ ∑ _y ∈ S, 2 * Real.exp (-(t ^ 2 / 512) * (n : ℝ)) :=
          Finset.sum_le_sum fun y hy ↦ hpoint y (hSball y hy)
      _ = 2 * ((S.card : ℝ) * Real.exp (-(t ^ 2 / 512) * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * Real.exp (-(1 / 1024 : ℝ) * t ^ 2 * (n : ℝ)) := by gcongr

end OperatorNorm

/-! ### 4. Canonical product-space realizations and `[Nontrivial]` witnesses -/

section CanonicalModelsAndWitnesses

/-- The identity coordinate map on `(Fin n → ℝ, Measure.pi (fun _ ↦ μ))` satisfies
`HasColEntryLaw`. -/
public theorem hasColEntryLaw_id_pi {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasColEntryLaw id μ (Measure.pi fun _ : Fin n ↦ μ) :=
  ⟨fun i ↦ measurable_pi_apply i, iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw⟩

-- Negative witness on the `[Nontrivial]` carrier `Fin 2 → ℝ`: the constant zero column vector
-- fails `HasColEntryLaw` for `Measure.dirac (1 : ℝ)`.
example :
    ¬ HasColEntryLaw (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) (Measure.dirac (1 : ℝ))
        (Measure.pi fun _ : Fin 2 ↦ Measure.dirac (1 : ℝ)) := by
  intro h
  have hid := (h.hasLaw 0).integral_comp (f := id) aestronglyMeasurable_id
  simp at hid

/-- Symmetric `n × n` real matrix reconstructed from its upper-triangular coordinates
`u : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → ℝ`. -/
public def symmMatrixOfUpperTri {n : ℕ} (u : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩

/-- Evaluation of `symmMatrixOfUpperTri` on or above the diagonal (`i ≤ j`). -/
@[simp, grind =]
public theorem symmMatrixOfUpperTri_apply_of_le {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → ℝ) {i j : Fin n} (h : i ≤ j) :
    symmMatrixOfUpperTri u i j = u ⟨(i, j), h⟩ := by
  dsimp [symmMatrixOfUpperTri]; simp [h]

/-- Evaluation of `symmMatrixOfUpperTri` below the diagonal (`j ≤ i`). -/
public theorem symmMatrixOfUpperTri_apply_of_ge {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → ℝ) {i j : Fin n} (h : j ≤ i) :
    symmMatrixOfUpperTri u i j = u ⟨(j, i), h⟩ := by
  dsimp [symmMatrixOfUpperTri]
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · simp [not_le.mpr hlt]

/-- Every `symmMatrixOfUpperTri u` is symmetric. -/
public theorem isSymm_symmMatrixOfUpperTri {n : ℕ}
    (u : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → ℝ) : (symmMatrixOfUpperTri u).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply]
  rcases le_total i j with hij | hji
  · rw [symmMatrixOfUpperTri_apply_of_le u hij, symmMatrixOfUpperTri_apply_of_ge u hij]
  · rw [symmMatrixOfUpperTri_apply_of_le u hji, symmMatrixOfUpperTri_apply_of_ge u hji]

/-- Canonical product-space realization of `Sym_n(μ)`: `symmMatrixOfUpperTri` on
`Measure.pi (fun _ ↦ μ)` satisfies `HasSymmEntryLaw`. -/
public theorem hasSymmEntryLaw_symmMatrixOfUpperTri_pi {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    HasSymmEntryLaw symmMatrixOfUpperTri μ
      (Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ μ) := by
  refine ⟨isSymm_symmMatrixOfUpperTri, fun i j ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · rcases le_total i j with hij | hji
    · simpa only [symmMatrixOfUpperTri_apply_of_le _ hij] using
        measurable_pi_apply (⟨(i, j), hij⟩ : {ij : Fin n × Fin n // ij.1 ≤ ij.2})
    · simpa only [symmMatrixOfUpperTri_apply_of_ge _ hji] using
        measurable_pi_apply (⟨(j, i), hji⟩ : {ij : Fin n × Fin n // ij.1 ≤ ij.2})
  · have hEq : (fun (p : {ij : Fin n × Fin n // ij.1 ≤ ij.2}) u ↦
        symmMatrixOfUpperTri u p.val.1 p.val.2) = fun p u ↦ u p := by
      ext p u; simpa using symmMatrixOfUpperTri_apply_of_le u p.property
    rw [hEq]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  · rw [show (fun u : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → ℝ ↦ symmMatrixOfUpperTri u i j) =
        fun u ↦ u ⟨(i, j), hij⟩ from funext fun u ↦ symmMatrixOfUpperTri_apply_of_le u hij]
    exact (measurePreserving_eval (fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ μ)
      ⟨(i, j), hij⟩).hasLaw

-- Negative witness on the `[Nontrivial]` carrier `Matrix (Fin 2) (Fin 2) ℝ`: the constant zero
-- matrix fails `HasSymmEntryLaw` for `Measure.dirac (1 : ℝ)`.
example :
    ¬ HasSymmEntryLaw
        (fun _ : {ij : Fin 2 × Fin 2 // ij.1 ≤ ij.2} → ℝ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (Measure.dirac (1 : ℝ))
        (Measure.pi fun _ : {ij : Fin 2 × Fin 2 // ij.1 ≤ ij.2} ↦ Measure.dirac (1 : ℝ)) := by
  intro h
  have hid := (h.hasLaw 0 0).integral_comp (f := id) aestronglyMeasurable_id
  simp at hid

end CanonicalModelsAndWitnesses

end PaperLib.ProbabilityTheory
