module

public import PaperLib.Combinatorics.Polytope.CubeCover.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.LinearAlgebra.Matrix.BangSign
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Hoeffding's Inequality and Bang's Small-Column-Norm Cube Escape

This module formalizes Hoeffding's concentration inequality for finite sums of independent bounded
mean-zero random variables and Bang's probabilistic escape proposition for hyperplane systems whose
row vectors have unit Euclidean norm and whose columns have small support and small Euclidean norm.

1. **Hoeffding's inequality (`PaperLib.ProbabilityTheory.iIndepFun`)**: one-sided upper tail
   `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_mem_Icc` and two-sided tail
   `PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_mem_Icc` (together with
   `Fintype` specializations over `Finset.univ`), derived from Mathlib's sub-Gaussian MGF API.
2. **Small-column-norm Bang escape (`PaperLib.BooleanCube`, `PaperLib.Matrix`)**:
   `PaperLib.BooleanCube.colSupport` and the escape theorems
   `PaperLib.BooleanCube.not_isHyperplaneCover_of_colNorm_le`,
   `PaperLib.BooleanCube.exists_not_covered_of_colNorm_le`, and
   `PaperLib.Matrix.not_isEssential_of_colNorm_le`. Given a matrix `V : Matrix κ ι ℝ` whose rows
   have squared Euclidean norm `1` and whose columns have support size at most `α` and squared
   Euclidean norm at most `β` with `2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1`, Bang's
   sign-vector lemma produces a point `y ∈ [0, 1]^ι` separated from every hyperplane
   `⟨V i, x⟩ = μ i` by at least `√(2 * log (4 * |κ|)) / 2`, and rounding `y` to `{0, 1}^ι` via
   independent Bernoulli coordinates shows via Hoeffding's inequality and a union bound that some
   vertex of `{0, 1}^ι` escapes all hyperplanes.
3. **Non-vacuity and sharpness**: an internal rational `2 × 25` non-vacuity check for
   `PaperLib.BooleanCube.exists_not_covered_of_colNorm_le` (with `[Nontrivial κ]` and
   `[Nontrivial ι]`), and a `2 × 1` hyperplane cover showing that the conclusion fails when
   `2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1` is violated.

## Main declarations

- `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_mem_Icc`: one-sided and
  two-sided Hoeffding inequalities over arbitrary `Finset ι`.
- `PaperLib.ProbabilityTheory.iIndepFun.measureReal_fintype_sum_ge_le_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_fintype_sum_ge_le_of_mem_Icc`: `Fintype`
  forms over `Finset.univ`.
- `PaperLib.BooleanCube.colSupport`: column support `{i : κ | v i j ≠ 0}` of a matrix/row-family.
- `PaperLib.BooleanCube.not_isHyperplaneCover_of_colNorm_le`,
  `PaperLib.BooleanCube.exists_not_covered_of_colNorm_le`: Bang's small-column-norm escape theorem.
- `PaperLib.Matrix.not_isEssential_of_colNorm_le`: matrix essential-cover obstruction corollary.
- `PaperLib.BooleanCube.exists_isHyperplaneCover_not_bangCond_fin_two_one`: sharpness witness.

## References

* Hesam Nikpey, Jungyeol Kim, Xingran Chen, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group
  Testing With Correlation Under Edge-Faulty Graphs*, arXiv:2202.02467 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory.iIndepFun

open MeasureTheory Real _root_.ProbabilityTheory

section Hoeffding

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Hoeffding's inequality** (one-sided upper tail): for mutually independent mean-zero random
variables `Z j` (`j ∈ s`) almost surely taking values in `[a j, b j]` on a probability space `P`,
and any `t ≥ 0`,
`P.real {ω | t ≤ ∑ j ∈ s, Z j ω} ≤ Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2)`. -/
theorem measureReal_sum_ge_le_of_mem_Icc {ι : Type*} {Z : ι → Ω → ℝ}
    (h_indep : _root_.ProbabilityTheory.iIndepFun Z P) {s : Finset ι} {a b : ι → ℝ}
    (hmeas : ∀ j ∈ s, AEMeasurable (Z j) P)
    (hmean : ∀ j ∈ s, ∫ ω, Z j ω ∂P = 0)
    (hbdd : ∀ j ∈ s, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ j ∈ s, Z j ω} ≤
      Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let c : ι → NNReal := fun j ↦ (‖b j - a j‖₊ / 2) ^ 2
  have hsubG : ∀ j ∈ s, HasSubgaussianMGF (Z j) (c j) P := fun j hj ↦
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas j hj) (hbdd j hj) (hmean j hj)
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep hsubG ht).trans_eq ?_
  have hc : 2 * ((∑ j ∈ s, c j : NNReal) : ℝ) = (∑ j ∈ s, (b j - a j) ^ 2) / 2 := by
    have hterm : ∀ j, (c j : ℝ) = (b j - a j) ^ 2 / 4 := fun j ↦ by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        NNReal.coe_ofNat, div_pow, sq_abs]
      norm_num
    rw [NNReal.coe_sum]
    simp_rw [hterm, ← Finset.sum_div]
    ring
  congr 1
  rw [hc]
  ring

/-- **Hoeffding's inequality** (two-sided tail): for mutually independent mean-zero random
variables `Z j` (`j ∈ s`) almost surely taking values in `[a j, b j]` on a probability space `P`,
and any `t ≥ 0`,
`P.real {ω | t ≤ |∑ j ∈ s, Z j ω|} ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2)`. -/
theorem measureReal_abs_sum_ge_le_of_mem_Icc {ι : Type*} {Z : ι → Ω → ℝ}
    (h_indep : _root_.ProbabilityTheory.iIndepFun Z P) {s : Finset ι} {a b : ι → ℝ}
    (hmeas : ∀ j ∈ s, AEMeasurable (Z j) P)
    (hmean : ∀ j ∈ s, ∫ ω, Z j ω ∂P = 0)
    (hbdd : ∀ j ∈ s, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ j ∈ s, Z j ω|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have h_upper := measureReal_sum_ge_le_of_mem_Icc h_indep hmeas hmean hbdd ht
  have hneg_indep : _root_.ProbabilityTheory.iIndepFun (fun j ω ↦ -Z j ω) P :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hneg_meas : ∀ j ∈ s, AEMeasurable (fun ω ↦ -Z j ω) P :=
    fun j hj ↦ (hmeas j hj).neg
  have hneg_mean : ∀ j ∈ s, ∫ ω, -Z j ω ∂P = 0 := fun j hj ↦ by
    rw [integral_neg, hmean j hj, neg_zero]
  have hneg_bdd : ∀ j ∈ s, ∀ᵐ ω ∂P, (-Z j ω) ∈ Set.Icc (-b j) (-a j) := fun j hj ↦ by
    filter_upwards [hbdd j hj] with ω ⟨ha, hb⟩
    exact ⟨neg_le_neg hb, neg_le_neg ha⟩
  have h_lower := measureReal_sum_ge_le_of_mem_Icc hneg_indep hneg_meas hneg_mean hneg_bdd ht
  have hdenom : ∑ j ∈ s, (-a j - -b j) ^ 2 = ∑ j ∈ s, (b j - a j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdenom] at h_lower
  have hsub : {ω | t ≤ |∑ j ∈ s, Z j ω|} ⊆
      {ω | t ≤ ∑ j ∈ s, Z j ω} ∪ {ω | t ≤ ∑ j ∈ s, -Z j ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib] at hω ⊢
    exact le_abs.mp hω
  calc
    P.real {ω | t ≤ |∑ j ∈ s, Z j ω|}
      ≤ P.real ({ω | t ≤ ∑ j ∈ s, Z j ω} ∪ {ω | t ≤ ∑ j ∈ s, -Z j ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ j ∈ s, Z j ω} + P.real {ω | t ≤ ∑ j ∈ s, -Z j ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2) +
          Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2) := add_le_add h_upper h_lower
    _ = 2 * Real.exp (-2 * t ^ 2 / ∑ j ∈ s, (b j - a j) ^ 2) := by ring

/-- **Hoeffding's inequality** (`Fintype` one-sided upper tail over `Finset.univ`). -/
theorem measureReal_fintype_sum_ge_le_of_mem_Icc {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ}
    (h_indep : _root_.ProbabilityTheory.iIndepFun Z P) {a b : ι → ℝ}
    (hmeas : ∀ j : ι, AEMeasurable (Z j) P)
    (hmean : ∀ j : ι, ∫ ω, Z j ω ∂P = 0)
    (hbdd : ∀ j : ι, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ j : ι, Z j ω} ≤
      Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) :=
  measureReal_sum_ge_le_of_mem_Icc h_indep (fun j _ ↦ hmeas j) (fun j _ ↦ hmean j)
    (fun j _ ↦ hbdd j) ht

/-- **Hoeffding's inequality** (`Fintype` two-sided tail over `Finset.univ`). -/
theorem measureReal_abs_fintype_sum_ge_le_of_mem_Icc {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ}
    (h_indep : _root_.ProbabilityTheory.iIndepFun Z P) {a b : ι → ℝ}
    (hmeas : ∀ j : ι, AEMeasurable (Z j) P)
    (hmean : ∀ j : ι, ∫ ω, Z j ω ∂P = 0)
    (hbdd : ∀ j : ι, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ j : ι, Z j ω|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ j : ι, (b j - a j) ^ 2) :=
  measureReal_abs_sum_ge_le_of_mem_Icc h_indep (fun j _ ↦ hmeas j) (fun j _ ↦ hmean j)
    (fun j _ ↦ hbdd j) ht

end Hoeffding

end PaperLib.ProbabilityTheory.iIndepFun

namespace PaperLib.BooleanCube

/-! ### Column Support and Small-Column-Norm Bang Escape -/

section ColSupport

open scoped _root_.Matrix

variable {κ ι : Type*} [Fintype κ]

/-- The row support $\{i \in \kappa \mid V_{ij} \neq 0\}$ of column `j` in a matrix
`V : Matrix κ ι ℝ`. -/
@[expose]
noncomputable def colSupport (V : _root_.Matrix κ ι ℝ) (j : ι) : Finset κ :=
  by classical exact Finset.univ.filter (fun i ↦ V i j ≠ 0)

/-- Definitional unfolding of `PaperLib.BooleanCube.colSupport`. -/
lemma colSupport_def (V : _root_.Matrix κ ι ℝ) (j : ι) :
    colSupport V j = by classical exact Finset.univ.filter (fun i ↦ V i j ≠ 0) := rfl

/-- Membership characterization for `PaperLib.BooleanCube.colSupport`. -/
@[simp, grind =]
lemma mem_colSupport_iff {V : _root_.Matrix κ ι ℝ} {j : ι} {i : κ} :
    i ∈ colSupport V j ↔ V i j ≠ 0 := by
  classical simp [colSupport_def]

/-- The column support of `V` at column `j` coincides with the row support of `Vᵀ` at `j`. -/
lemma colSupport_eq_rowSupport_transpose (V : _root_.Matrix κ ι ℝ) (j : ι) :
    colSupport V j = rowSupport Vᵀ j := by
  ext i
  rw [mem_colSupport_iff, mem_rowSupport_iff (v := Vᵀ)]
  rfl

end ColSupport

section BangEscape

open _root_.Matrix MeasureTheory _root_.ProbabilityTheory

private lemma bang_mulVec_transpose_eq_dot {κ ι : Type*} [Fintype κ] [Fintype ι]
    (V : _root_.Matrix κ ι ℝ) (θ : ℝ) (ε : κ → ℝ) (i : κ) :
    ((V * Vᵀ) *ᵥ fun r ↦ θ * ε r) i = V i ⬝ᵥ (fun j ↦ θ * ∑ r : κ, V r j * ε r) := by
  simp only [mulVec, dotProduct, _root_.Matrix.mul_apply, transpose_apply]
  calc
    ∑ r : κ, (∑ j : ι, V i j * V r j) * (θ * ε r)
      = ∑ r : κ, ∑ j : ι, V i j * (θ * (V r j * ε r)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = ∑ j : ι, ∑ r : κ, V i j * (θ * (V r j * ε r)) := Finset.sum_comm
    _ = ∑ j : ι, V i j * (θ * ∑ r : κ, V r j * ε r) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]

private lemma bernoulli_coord_integral {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (u : ι → ℝ) (j : ι) :
    ∫ w : ι → Bool, ((vertex w j - (p j : ℝ)) * u j) ∂
      (Measure.pi fun k : ι ↦ bernoulliMeasure true false (p k)) = 0 := by
  let f : Bool → ℝ := fun b ↦ ((if b then (1 : ℝ) else 0) - (p j : ℝ)) * u j
  have hf_eq : (fun w : ι → Bool ↦ (vertex w j - (p j : ℝ)) * u j) =
      fun w ↦ f (w j) := by
    ext w
    simp [f, vertex_apply]
  rw [hf_eq, MeasureTheory.integral_comp_eval (Measurable.of_discrete.aestronglyMeasurable)]
  rw [_root_.ProbabilityTheory.integral_bernoulliMeasure]
  simp only [f, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

/-- **Bang's small-column-norm escape theorem** (hyperplane-cover negation form): if `V` is a
`κ × ι` real matrix whose rows have squared Euclidean norm `1`, and every column of `V` has at
most `α` nonzero entries and squared Euclidean norm at most `β` satisfying
`2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1`, then for every threshold vector `μ : κ → ℝ`, the
hyperplanes `⟨V i, x⟩ = μ i` do not cover `{0, 1}^ι`. -/
theorem not_isHyperplaneCover_of_colNorm_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    (V : _root_.Matrix κ ι ℝ) {α β : ℝ}
    (hrow : ∀ i : κ, ∑ j : ι, V i j ^ 2 = 1)
    (hcol_supp : ∀ j : ι, ((colSupport V j).card : ℝ) ≤ α)
    (hcol_norm : ∀ j : ι, ∑ i : κ, V i j ^ 2 ≤ β)
    (hcond : 2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1)
    (μ : κ → ℝ) :
    ¬ IsHyperplaneCover V μ := by
  classical
  by_cases hκ : IsEmpty κ
  · exact fun hcov ↦ isEmptyElim hcov.nonempty_rows.some
  have : Nonempty κ := not_isEmpty_iff.mp hκ
  by_cases hι : IsEmpty ι
  · obtain ⟨i₀⟩ := ‹Nonempty κ›
    have h0 := hrow i₀
    simp at h0
  have : Nonempty ι := not_isEmpty_iff.mp hι
  have hκ_pos : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos (α := κ)
  have hlog_pos : 0 < Real.log (4 * Fintype.card κ) :=
    Real.log_pos (by linarith)
  let θ : ℝ := Real.sqrt (2 * Real.log (4 * Fintype.card κ))
  have hθ_nonneg : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ_sq : θ ^ 2 = 2 * Real.log (4 * Fintype.card κ) :=
    Real.sq_sqrt (by positivity)
  let ζ : κ → ℝ := fun i ↦ 2 * μ i - ∑ j : ι, V i j
  obtain ⟨ε, hε, hbang⟩ :=
    _root_.Matrix.exists_bangSign_mulVec_transpose_sub_ge V (fun _ : κ ↦ hθ_nonneg) ζ
  let y' : ι → ℝ := fun j ↦ θ * ∑ i : κ, V i j * ε i
  have hy'_abs : ∀ j : ι, |y' j| ≤ 1 := by
    intro j
    rw [← sq_le_one_iff_abs_le_one]
    have hsum_supp : ∑ i : κ, V i j * ε i = ∑ i ∈ colSupport V j, V i j * ε i := by
      refine (Finset.sum_subset (Finset.subset_univ (colSupport V j)) fun i _ hi ↦ ?_).symm
      have hv0 : V i j = 0 := not_not.mp (mt mem_colSupport_iff.mpr hi)
      simp [hv0]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (colSupport V j) (fun i ↦ V i j) ε
    have hε_sq : ∑ i ∈ colSupport V j, ε i ^ 2 = ((colSupport V j).card : ℝ) := by
      have hterm : ∀ i, ε i ^ 2 = 1 := fun i ↦ by
        rcases hε i with hi | hi <;> simp [hi]
      simp [hterm]
    have hnorm_supp : ∑ i ∈ colSupport V j, V i j ^ 2 ≤ ∑ i : κ, V i j ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (V i j)
    have hβ_nonneg : 0 ≤ β := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (V i j)).trans (hcol_norm j)
    have hcs' : (∑ i : κ, V i j * ε i) ^ 2 ≤ β * α := by
      rw [hsum_supp]
      calc
        (∑ i ∈ colSupport V j, V i j * ε i) ^ 2
          ≤ (∑ i ∈ colSupport V j, V i j ^ 2) * ∑ i ∈ colSupport V j, ε i ^ 2 := hcs
        _ ≤ (∑ i : κ, V i j ^ 2) * ((colSupport V j).card : ℝ) := by
            rw [hε_sq]
            exact mul_le_mul hnorm_supp le_rfl (by positivity) (by positivity)
        _ ≤ β * α := mul_le_mul (hcol_norm j) (hcol_supp j) (by positivity) hβ_nonneg
    calc
      (y' j) ^ 2 = θ ^ 2 * (∑ i : κ, V i j * ε i) ^ 2 := by dsimp [y']; ring
      _ ≤ θ ^ 2 * (β * α) := mul_le_mul_of_nonneg_left hcs' (sq_nonneg θ)
      _ = 2 * α * β * Real.log (4 * Fintype.card κ) := by rw [hθ_sq]; ring
      _ ≤ 1 := hcond
  let p : ι → unitInterval := fun j ↦
    ⟨(y' j + 1) / 2, by
      have h := abs_le.mp (hy'_abs j)
      exact ⟨by linarith, by linarith⟩⟩
  have hy_sep : ∀ i : κ, θ / 2 ≤ |V i ⬝ᵥ (fun j ↦ (p j : ℝ)) - μ i| := by
    intro i
    have hbi := hbang i
    rw [hrow i, one_mul, bang_mulVec_transpose_eq_dot] at hbi
    have hdiff : V i ⬝ᵥ y' - ζ i = 2 * (V i ⬝ᵥ (fun j ↦ (p j : ℝ)) - μ i) := by
      simp only [dotProduct, ζ, p]
      rw [mul_sub, Finset.mul_sum]
      have hsum : ∑ j : ι, 2 * (V i j * ((y' j + 1) / 2)) =
          ∑ j : ι, V i j * y' j + ∑ j : ι, V i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbi
    linarith
  let P : Measure (ι → Bool) := Measure.pi fun j : ι ↦ bernoulliMeasure true false (p j)
  have hrow_prob : ∀ i : κ,
      P.real {w : ι → Bool | V i ⬝ᵥ vertex w = μ i} ≤ 1 / (2 * (Fintype.card κ : ℝ)) := by
    intro i
    let Z : ι → (ι → Bool) → ℝ := fun j w ↦ (vertex w j - (p j : ℝ)) * V i j
    let a : ι → ℝ := fun j ↦ min (-(p j : ℝ) * V i j) ((1 - (p j : ℝ)) * V i j)
    let b : ι → ℝ := fun j ↦ max (-(p j : ℝ) * V i j) ((1 - (p j : ℝ)) * V i j)
    have hsub : {w : ι → Bool | V i ⬝ᵥ vertex w = μ i} ⊆
        {w : ι → Bool | θ / 2 ≤ |∑ j : ι, Z j w|} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      have hsumZ : ∑ j : ι, Z j w = V i ⬝ᵥ vertex w - V i ⬝ᵥ (fun j ↦ (p j : ℝ)) := by
        simp only [Z, dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsumZ, hw, abs_sub_comm]
      exact hy_sep i
    have hindep : _root_.ProbabilityTheory.iIndepFun Z P :=
      iIndepFun_pi (X := fun j (b : Bool) ↦ ((if b then (1 : ℝ) else 0) - (p j : ℝ)) * V i j)
        fun _ ↦ Measurable.of_discrete.aemeasurable
    have hmeas : ∀ j : ι, AEMeasurable (Z j) P := fun j ↦ by
      have hZ_eq : Z j =
          (fun b : Bool ↦ ((if b then (1 : ℝ) else 0) - (p j : ℝ)) * V i j) ∘
            (fun w : ι → Bool ↦ w j) := by
        ext w
        simp [Z, vertex_apply]
      rw [hZ_eq]
      exact (Measurable.of_discrete.comp (measurable_pi_apply j)).aemeasurable
    have hmean : ∀ j : ι, ∫ w, Z j w ∂P = 0 := fun j ↦
      bernoulli_coord_integral p (V i) j
    have hbdd : ∀ j : ι, ∀ᵐ w ∂P, Z j w ∈ Set.Icc (a j) (b j) := fun j ↦ by
      refine Filter.Eventually.of_forall fun w ↦ ?_
      cases hwj : w j
      · simp only [Z, a, b, vertex_apply, hwj, Bool.false_eq_true, ↓reduceIte, zero_sub,
          Set.mem_Icc]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      · simp only [Z, a, b, vertex_apply, hwj, ↓reduceIte, Set.mem_Icc]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hhoef := PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_fintype_sum_ge_le_of_mem_Icc
      hindep (t := θ / 2) hmeas hmean hbdd (div_nonneg hθ_nonneg (by norm_num))
    have hdenom : ∑ j : ι, (b j - a j) ^ 2 = 1 := by
      have hsq : ∀ j : ι, (b j - a j) ^ 2 = V i j ^ 2 := fun j ↦ by
        dsimp only [a, b]
        rcases le_total (-(p j : ℝ) * V i j) ((1 - (p j : ℝ)) * V i j) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; ring
        · rw [max_eq_left hle, min_eq_right hle]; ring
      simp_rw [hsq, hrow i]
    have hexp : 2 * Real.exp (-2 * (θ / 2) ^ 2 / ∑ j : ι, (b j - a j) ^ 2) =
        1 / (2 * (Fintype.card κ : ℝ)) := by
      rw [hdenom, div_one]
      have harg : -2 * (θ / 2) ^ 2 = -Real.log (4 * Fintype.card κ) := by
        calc
          -2 * (θ / 2) ^ 2 = -(θ ^ 2 / 2) := by ring
          _ = -Real.log (4 * Fintype.card κ) := by rw [hθ_sq]; ring
      rw [harg, Real.exp_neg, Real.exp_log (by linarith)]
      have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := by linarith
      field_simp
      norm_num
    exact (measureReal_mono hsub).trans (hhoef.trans_eq hexp)
  have hunion_lt : P.real (⋃ i : κ, {w : ι → Bool | V i ⬝ᵥ vertex w = μ i}) < 1 := by
    calc
      P.real (⋃ i : κ, {w : ι → Bool | V i ⬝ᵥ vertex w = μ i})
        ≤ ∑ i : κ, P.real {w : ι → Bool | V i ⬝ᵥ vertex w = μ i} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : κ, (1 / (2 * (Fintype.card κ : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hrow_prob i
      _ = 1 / 2 := by
          have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := by linarith
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
      _ < 1 := by norm_num
  intro hcov
  have huniv : (⋃ i : κ, {w : ι → Bool | V i ⬝ᵥ vertex w = μ i}) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hcov w
  rw [huniv] at hunion_lt
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hunion_lt
  exact lt_irrefl (1 : ℝ) hunion_lt

/-- **Bang's small-column-norm escape theorem** (explicit uncovered-vertex form): under the
hypotheses of `PaperLib.BooleanCube.not_isHyperplaneCover_of_colNorm_le`, for every `μ : κ → ℝ`
there exists a Boolean cube vertex `x : ι → Bool` satisfying
`V i ⬝ᵥ PaperLib.BooleanCube.vertex x ≠ μ i` for all `i : κ`. -/
theorem exists_not_covered_of_colNorm_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    (V : _root_.Matrix κ ι ℝ) {α β : ℝ}
    (hrow : ∀ i : κ, ∑ j : ι, V i j ^ 2 = 1)
    (hcol_supp : ∀ j : ι, ((colSupport V j).card : ℝ) ≤ α)
    (hcol_norm : ∀ j : ι, ∑ i : κ, V i j ^ 2 ≤ β)
    (hcond : 2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1)
    (μ : κ → ℝ) :
    ∃ x : ι → Bool, ∀ i : κ, V i ⬝ᵥ vertex x ≠ μ i := by
  have hnc := not_isHyperplaneCover_of_colNorm_le V hrow hcol_supp hcol_norm hcond μ
  by_contra hall
  push Not at hall
  exact hnc hall

end BangEscape

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity check for `PaperLib.BooleanCube.exists_not_covered_of_colNorm_le` on nontrivial
finite dimensions (`Fin 2 × Fin 25`) with rational entries `± 1 / 5`, row squared norm `1`, column
support `2`, and column squared norm `2 / 25`. -/
private theorem exists_bangEscape_fin_two_twentyFive_witness :
    ∃ (V : _root_.Matrix (Fin 2) (Fin 25) ℝ) (α β : ℝ),
      (∀ i : Fin 2, ∑ j : Fin 25, V i j ^ 2 = 1) ∧
      (∀ j : Fin 25, ((colSupport V j).card : ℝ) ≤ α) ∧
      (∀ j : Fin 25, ∑ i : Fin 2, V i j ^ 2 ≤ β) ∧
      2 * α * β * Real.log (4 * Fintype.card (Fin 2)) ≤ 1 ∧
      ∀ μ : Fin 2 → ℝ, ∃ x : Fin 25 → Bool, ∀ i : Fin 2, V i ⬝ᵥ vertex x ≠ μ i := by
  let V : _root_.Matrix (Fin 2) (Fin 25) ℝ := _root_.Matrix.of fun i j ↦
    if i = 1 ∧ j.val % 2 = 1 then -(1 / 5 : ℝ) else (1 / 5 : ℝ)
  have hsq : ∀ i j, V i j ^ 2 = (1 / 25 : ℝ) := fun i j ↦ by
    dsimp [V]
    split_ifs <;> norm_num
  have hrow : ∀ i : Fin 2, ∑ j : Fin 25, V i j ^ 2 = 1 := fun i ↦ by
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hcol_supp : ∀ j : Fin 25, ((colSupport V j).card : ℝ) ≤ 2 := fun j ↦ by
    have hcard : (colSupport V j).card ≤ 2 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    exact_mod_cast hcard
  have hcol_norm : ∀ j : Fin 25, ∑ i : Fin 2, V i j ^ 2 ≤ (2 / 25 : ℝ) := fun j ↦ by
    simp only [hsq, Fin.sum_univ_two]
    norm_num
  have hlog : Real.log 8 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp3 : (2.7 : ℝ) ^ 3 < Real.exp 3 := by
      have hpow : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [← hpow]
      gcongr
    linarith [show (8 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
  have hcond : 2 * (2 : ℝ) * (2 / 25 : ℝ) * Real.log (4 * Fintype.card (Fin 2)) ≤ 1 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    norm_num
    nlinarith
  exact ⟨V, 2, 2 / 25, hrow, hcol_supp, hcol_norm, hcond,
    exists_not_covered_of_colNorm_le V hrow hcol_supp hcol_norm hcond⟩

/-- Sharpness witness showing that dropping `2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1` in
`PaperLib.BooleanCube.not_isHyperplaneCover_of_colNorm_le` falsifies the conclusion: the `2 × 1`
all-ones matrix has unit-norm rows, `α = β = 2`, and covers `{0, 1}^1` at `μ = ![0, 1]`. -/
theorem exists_isHyperplaneCover_not_bangCond_fin_two_one :
    ∃ (V : _root_.Matrix (Fin 2) (Fin 1) ℝ) (α β : ℝ) (μ : Fin 2 → ℝ),
      (∀ i : Fin 2, ∑ j : Fin 1, V i j ^ 2 = 1) ∧
      (∀ j : Fin 1, ((colSupport V j).card : ℝ) ≤ α) ∧
      (∀ j : Fin 1, ∑ i : Fin 2, V i j ^ 2 ≤ β) ∧
      1 < 2 * α * β * Real.log (4 * Fintype.card (Fin 2)) ∧
      IsHyperplaneCover V μ := by
  let V : _root_.Matrix (Fin 2) (Fin 1) ℝ := fun _ _ ↦ 1
  let μ : Fin 2 → ℝ := ![0, 1]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 1, V i j ^ 2 = 1 := fun _ ↦ by simp [V]
  have hcol_supp : ∀ j : Fin 1, ((colSupport V j).card : ℝ) ≤ 2 := fun j ↦ by
    have hcard : (colSupport V j).card ≤ 2 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    exact_mod_cast hcard
  have hcol_norm : ∀ j : Fin 1, ∑ i : Fin 2, V i j ^ 2 ≤ 2 := fun _ ↦ by
    simp [V]
  have hlog : (1 : ℝ) < Real.log 8 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hcond : 1 < 2 * (2 : ℝ) * 2 * Real.log (4 * Fintype.card (Fin 2)) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    norm_num
    linarith
  have hcov : IsHyperplaneCover V μ := by
    intro x
    cases hx : x 0
    · exact ⟨0, by rw [dotProduct, Fin.sum_univ_one]; simp [V, μ, hx]⟩
    · exact ⟨1, by rw [dotProduct, Fin.sum_univ_one]; simp [V, μ, hx]⟩
  exact ⟨V, 2, 2, μ, hrow, hcol_supp, hcol_norm, hcond, hcov⟩

end Witnesses

end PaperLib.BooleanCube

namespace PaperLib.Matrix

/-- **Bang's small-column-norm essential-matrix obstruction**: if a `κ × ι` real matrix `V` has
unit-norm rows and columns of support at most `α` and squared norm at most `β` satisfying
`2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1`, then `V` is not essential. -/
theorem not_isEssential_of_colNorm_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    (V : _root_.Matrix κ ι ℝ) {α β : ℝ}
    (hrow : ∀ i : κ, ∑ j : ι, V i j ^ 2 = 1)
    (hcol_supp : ∀ j : ι, ((BooleanCube.colSupport V j).card : ℝ) ≤ α)
    (hcol_norm : ∀ j : ι, ∑ i : κ, V i j ^ 2 ≤ β)
    (hcond : 2 * α * β * Real.log (4 * Fintype.card κ) ≤ 1) :
    ¬ IsEssential V := by
  rintro ⟨μ, hμ⟩
  exact BooleanCube.not_isHyperplaneCover_of_colNorm_le V hrow hcol_supp hcol_norm hcond μ
    hμ.isHyperplaneCover

end PaperLib.Matrix
