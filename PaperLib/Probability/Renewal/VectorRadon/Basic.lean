module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Vector-Valued Radon Matrix Renewal Theory and Irreducible Asymptotics

Matrix-valued nonnegative finite Radon renewal measures on $\mathbb{R}$, additive convolution
powers, renewal measure matrices, simple-cycle path measures and closed renewal subgroups
$\mathcal{G}_U$, discrete-shift specializations $U = \delta_T A$, unconditional (under standard
Lean axioms) irreducible discrete-shift renewal asymptotics with multiplier
$\varrho T B = \varrho\, u v^{\mathsf{T}}$, and general lattice Radon renewal reductions from
Blackwell's interval limit.

## Main declarations

* `ProbabilityTheory.IsNonnegRadonMatrix`, `ProbabilityTheory.IsNondegenAtZeroMatrix`,
  `ProbabilityTheory.isNondegenAtZeroMatrix_iff_support_ne_singleton_zero`,
  `ProbabilityTheory.totalMassMatrix`, `ProbabilityTheory.firstMomentMatrix`,
  `ProbabilityTheory.matrixMeasureConv`, `ProbabilityTheory.matrixMeasureConvPow`,
  `ProbabilityTheory.matrixRenewalMeasure`,
  `ProbabilityTheory.totalMassMatrix_matrixMeasureConvPow`, `ProbabilityTheory.pathMeasure`,
  `ProbabilityTheory.IsSimpleCycle`, `ProbabilityTheory.renewalClosedSubgroup`,
  `ProbabilityTheory.matrixConvVec`, `ProbabilityTheory.SatisfiesRadonRenewalEq`.
* `ProbabilityTheory.diracMatrixMeasure`, `ProbabilityTheory.totalMassMatrix_diracMatrixMeasure`,
  `ProbabilityTheory.firstMomentMatrix_diracMatrixMeasure`,
  `ProbabilityTheory.matrixMeasureConvPow_diracMatrixMeasure`,
  `ProbabilityTheory.renewalClosedSubgroup_diracMatrixMeasure`,
  `ProbabilityTheory.discreteRenewalSol`,
  `ProbabilityTheory.satisfiesDiscreteRenewalEq_discreteRenewalSol`,
  `ProbabilityTheory.eq_discreteRenewalSol_of_vanish_neg`,
  `ProbabilityTheory.matrixConvVec_matrixRenewalMeasure_diracMatrixMeasure`.
* `ProbabilityTheory.exists_bound_discreteRenewalSol_irreducible`,
  `ProbabilityTheory.tendsto_discreteRenewalSol_irreducible`,
  `ProbabilityTheory.tendsto_diracRenewalMeasure_interval`,
  `ProbabilityTheory.tendsto_radonRenewal_lattice_of_blackwell`.

## References

* H. Kesten, *Random difference equations and Renewal theory for products of random matrices*,
  Acta Math. **131** (1973), 207–248, DOI `10.1007/bf02392040`.
* H. Kesten, *Renewal Theory for Functionals of a Markov Chain with General State Space*,
  Ann. Probab. **2** (1974), no. 3, 355–386, DOI `10.1214/aop/1176996654`.
* K. B. Athreya, D. McDonald, and P. Ney, *Limit Theorems for Semi-Markov Processes and Renewal
  Theory for Markov Chains*, Ann. Probab. **6** (1978), no. 5, 788–797,
  DOI `10.1214/aop/1176995429`.
-/

public section

open MeasureTheory Filter Set
open scoped Matrix NNReal ENNReal Topology MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Matrix Radon measures, convolutions, renewal matrix, and closed renewal subgroup -/

section RadonMatrixDefs

variable {ι : Type*}

/-- A square matrix `U` of Borel measures on `ℝ` is a nonnegative Radon renewal matrix if every
entry is a finite measure vanishing on `(-∞, 0)`. -/
@[expose] def IsNonnegRadonMatrix (U : Matrix ι ι (Measure ℝ)) : Prop :=
  ∀ i j, IsFiniteMeasure (U i j) ∧ U i j (Set.Iio 0) = 0

@[grind =]
theorem isNonnegRadonMatrix_iff (U : Matrix ι ι (Measure ℝ)) :
    IsNonnegRadonMatrix U ↔ ∀ i j, IsFiniteMeasure (U i j) ∧ U i j (Set.Iio 0) = 0 := Iff.rfl

/-- Every entry of a nonnegative Radon renewal matrix is a finite measure. -/
theorem IsNonnegRadonMatrix.isFiniteMeasure {U : Matrix ι ι (Measure ℝ)}
    (hU : IsNonnegRadonMatrix U) (i j : ι) : IsFiniteMeasure (U i j) := (hU i j).1

/-- Every entry of a nonnegative Radon renewal matrix assigns measure `0` to `(-∞, 0)`. -/
theorem IsNonnegRadonMatrix.measure_Iio_zero {U : Matrix ι ι (Measure ℝ)}
    (hU : IsNonnegRadonMatrix U) (i j : ι) : U i j (Set.Iio 0) = 0 := (hU i j).2

/-- A matrix of measures on `ℝ` is non-degenerate at `0` if every nonzero entry assigns positive
measure to `(0, ∞)`. -/
@[expose] def IsNondegenAtZeroMatrix (U : Matrix ι ι (Measure ℝ)) : Prop :=
  ∀ i j, U i j ≠ 0 → U i j (Set.Ioi 0) ≠ 0

@[grind =]
theorem isNondegenAtZeroMatrix_iff (U : Matrix ι ι (Measure ℝ)) :
    IsNondegenAtZeroMatrix U ↔ ∀ i j, U i j ≠ 0 → U i j (Set.Ioi 0) ≠ 0 := Iff.rfl

/-- For a nonnegative Radon matrix `U`, non-degeneracy at `0` is equivalent to every nonzero entry
having topological support different from `{0}`. -/
theorem isNondegenAtZeroMatrix_iff_support_ne_singleton_zero {U : Matrix ι ι (Measure ℝ)}
    (hU : IsNonnegRadonMatrix U) :
    IsNondegenAtZeroMatrix U ↔ ∀ i j, U i j ≠ 0 → (U i j).support ≠ {0} := by
  have hcompl_eq : ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi, ne_iff_lt_or_gt]
  refine ⟨fun h i j hne hsupp ↦ h i j hne (measure_mono_null (by
      rw [hsupp]; exact fun x hx hx0 ↦ ne_of_gt hx (Set.mem_singleton_iff.mp hx0))
    (Measure.measure_compl_support (μ := U i j))), fun h i j hne hpos ↦ ?_⟩
  have hcompl : U i j ({0}ᶜ) = 0 := hcompl_eq ▸ measure_union_null (hU.measure_Iio_zero i j) hpos
  have hnot (y : ℝ) (hy0 : y ≠ 0) : y ∉ (U i j).support := fun hy ↦
    ((Measure.mem_support_iff_forall y).mp hy ({0}ᶜ)
      (isClosed_singleton.isOpen_compl.mem_nhds hy0)).ne' hcompl
  apply h i j hne
  refine Set.Subset.antisymm (fun x hx ↦ by_contra fun hx0 ↦ hnot x hx0 hx) fun x hx ↦ ?_
  rw [Set.mem_singleton_iff.mp hx]; by_contra h0
  have hsub : (U i j).support = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
    by_cases hy0 : y = 0 <;> [exact h0 (hy0 ▸ hy); exact hnot y hy0 hy]
  have hcs := Measure.measure_compl_support (μ := U i j)
  rw [hsub, Set.compl_empty] at hcs; exact hne (Measure.measure_univ_eq_zero.mp hcs)

/-- Total mass matrix `U(+∞)` with entries `(U i j).real Set.univ`. -/
@[expose] noncomputable def totalMassMatrix (U : Matrix ι ι (Measure ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (U i j).real Set.univ

@[simp, grind =]
theorem totalMassMatrix_apply (U : Matrix ι ι (Measure ℝ)) (i j : ι) :
    totalMassMatrix U i j = (U i j).real Set.univ := rfl

/-- Every entry of `totalMassMatrix U` is nonnegative. -/
theorem totalMassMatrix_nonneg (U : Matrix ι ι (Measure ℝ)) (i j : ι) :
    0 ≤ totalMassMatrix U i j := measureReal_nonneg

/-- First moment matrix `M` with entries `∫ x in Set.Ici 0, x ∂(U i j)`. -/
@[expose] noncomputable def firstMomentMatrix (U : Matrix ι ι (Measure ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x in Set.Ici (0 : ℝ), x ∂(U i j)

@[simp, grind =]
theorem firstMomentMatrix_apply (U : Matrix ι ι (Measure ℝ)) (i j : ι) :
    firstMomentMatrix U i j = ∫ x in Set.Ici (0 : ℝ), x ∂(U i j) := rfl

/-- Every entry of `firstMomentMatrix U` is nonnegative. -/
theorem firstMomentMatrix_nonneg (U : Matrix ι ι (Measure ℝ)) (i j : ι) :
    0 ≤ firstMomentMatrix U i j := setIntegral_nonneg measurableSet_Ici fun _ hx ↦ hx

/-- Matrix additive convolution `(U * V) i j = ∑ k, (U i k) ∗ (V k j)`. -/
@[expose] noncomputable def matrixMeasureConv [Fintype ι] (U V : Matrix ι ι (Measure ℝ)) :
    Matrix ι ι (Measure ℝ) :=
  Matrix.of fun i j ↦ ∑ k : ι, (U i k) ∗ (V k j)

@[simp, grind =]
theorem matrixMeasureConv_apply [Fintype ι] (U V : Matrix ι ι (Measure ℝ)) (i j : ι) :
    matrixMeasureConv U V i j = ∑ k : ι, (U i k) ∗ (V k j) := rfl

private lemma conv_Iio_zero_eq_zero {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) : (μ ∗ ν) (Set.Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
  refine measure_mono_null (t := (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0))
    (fun p (hp : p.1 + p.2 < 0) ↦ by
      by_cases h1 : p.1 < 0 <;> [exact Or.inl ⟨h1, trivial⟩;
        exact Or.inr ⟨trivial, show p.2 < 0 by linarith⟩])
    (measure_union_null (by rw [Measure.prod_prod, hμ, zero_mul])
      (by rw [Measure.prod_prod, hν, mul_zero]))

/-- Matrix convolution preserves `IsNonnegRadonMatrix`. -/
theorem isNonnegRadonMatrix_matrixMeasureConv [Fintype ι] {U V : Matrix ι ι (Measure ℝ)}
    (hU : IsNonnegRadonMatrix U) (hV : IsNonnegRadonMatrix V) :
    IsNonnegRadonMatrix (matrixMeasureConv U V) := fun i j ↦ by
  have hfin (k : ι) : IsFiniteMeasure ((U i k) ∗ (V k j)) := by
    have _ := hU.isFiniteMeasure i k; have _ := hV.isFiniteMeasure k j; infer_instance
  refine ⟨⟨by
    rw [matrixMeasureConv_apply, FunLike.coe_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun k _ ↦ (hfin k).measure_univ_lt_top⟩, ?_⟩
  rw [matrixMeasureConv_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have _ := hV.isFiniteMeasure k j
  exact conv_Iio_zero_eq_zero (hU.measure_Iio_zero i k) (hV.measure_Iio_zero k j)

/-- Taking total masses turns matrix measure convolution into matrix multiplication. -/
theorem totalMassMatrix_matrixMeasureConv [Fintype ι] {U V : Matrix ι ι (Measure ℝ)}
    (hU : IsNonnegRadonMatrix U) (hV : IsNonnegRadonMatrix V) :
    totalMassMatrix (matrixMeasureConv U V) = totalMassMatrix U * totalMassMatrix V := by
  ext i j
  rw [totalMassMatrix_apply, matrixMeasureConv_apply, Matrix.mul_apply, Measure.real_def,
    FunLike.coe_sum, Finset.sum_apply]
  have hterm (k : ι) : ((U i k) ∗ (V k j)) Set.univ = (U i k) Set.univ * (V k j) Set.univ := by
    have _ := hU.isFiniteMeasure i k; have _ := hV.isFiniteMeasure k j
    rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum fun k _ ↦
      ENNReal.mul_ne_top (hU.isFiniteMeasure i k).measure_univ_lt_top.ne
        (hV.isFiniteMeasure k j).measure_univ_lt_top.ne]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.toReal_mul, totalMassMatrix_apply, totalMassMatrix_apply, Measure.real_def,
      Measure.real_def]

/-- The `k`-fold matrix additive convolution power `U^{*k}`, with `U^{*0} = diag(δ_0)` and
`U^{*(k+1)} = U * U^{*k}`. -/
@[expose] noncomputable def matrixMeasureConvPow [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι (Measure ℝ)) : ℕ → Matrix ι ι (Measure ℝ)
  | 0 => Matrix.of fun i j ↦ if i = j then Measure.dirac 0 else 0
  | k + 1 => matrixMeasureConv U (matrixMeasureConvPow U k)

@[simp, grind =]
theorem matrixMeasureConvPow_zero [Fintype ι] [DecidableEq ι] (U : Matrix ι ι (Measure ℝ))
    (i j : ι) : matrixMeasureConvPow U 0 i j = if i = j then Measure.dirac 0 else 0 := rfl

@[simp, grind =]
theorem matrixMeasureConvPow_succ [Fintype ι] [DecidableEq ι] (U : Matrix ι ι (Measure ℝ))
    (k : ℕ) : matrixMeasureConvPow U (k + 1) = matrixMeasureConv U (matrixMeasureConvPow U k) := rfl

/-- Every convolution power of a nonnegative Radon matrix is a nonnegative Radon matrix. -/
theorem isNonnegRadonMatrix_matrixMeasureConvPow [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι (Measure ℝ)} (hU : IsNonnegRadonMatrix U) (k : ℕ) :
    IsNonnegRadonMatrix (matrixMeasureConvPow U k) := by
  induction k with
  | zero =>
    intro i j; rw [matrixMeasureConvPow_zero]; split_ifs
    · exact ⟨inferInstance, by simp [Measure.dirac_apply' _ measurableSet_Iio]⟩
    · exact ⟨inferInstance, by simp⟩
  | succ k ih => exact isNonnegRadonMatrix_matrixMeasureConv hU ih

/-- Total masses of convolution powers match matrix powers: `(U^{*k})(+∞) = (U(+∞))^k`. -/
theorem totalMassMatrix_matrixMeasureConvPow [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι (Measure ℝ)} (hU : IsNonnegRadonMatrix U) (k : ℕ) :
    totalMassMatrix (matrixMeasureConvPow U k) = (totalMassMatrix U) ^ k := by
  induction k with
  | zero =>
    ext i j; rw [totalMassMatrix_apply, matrixMeasureConvPow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp [Measure.real_def]
  | succ k ih =>
    rw [matrixMeasureConvPow_succ,
      totalMassMatrix_matrixMeasureConv hU (isNonnegRadonMatrix_matrixMeasureConvPow hU k), ih,
      pow_succ']

/-- The matrix renewal measure `W = ∑_{k=0}^∞ U^{*k}`. -/
@[expose] noncomputable def matrixRenewalMeasure [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι (Measure ℝ)) : Matrix ι ι (Measure ℝ) :=
  Matrix.of fun i j ↦ Measure.sum fun k : ℕ ↦ matrixMeasureConvPow U k i j

@[simp, grind =]
theorem matrixRenewalMeasure_apply [Fintype ι] [DecidableEq ι] (U : Matrix ι ι (Measure ℝ))
    (i j : ι) :
    matrixRenewalMeasure U i j = Measure.sum fun k : ℕ ↦ matrixMeasureConvPow U k i j := rfl

/-- Convolution measure along a state path `η = [i₁, ..., iₖ]`. -/
@[expose] noncomputable def pathMeasure (U : Matrix ι ι (Measure ℝ)) : List ι → Measure ℝ
  | [] => Measure.dirac 0
  | [_] => Measure.dirac 0
  | [i, j] => U i j
  | i :: j :: k :: rest => (U i j) ∗ pathMeasure U (j :: k :: rest)

@[simp, grind =]
theorem pathMeasure_nil (U : Matrix ι ι (Measure ℝ)) : pathMeasure U [] = Measure.dirac 0 := rfl

@[simp, grind =]
theorem pathMeasure_singleton (U : Matrix ι ι (Measure ℝ)) (i : ι) :
    pathMeasure U [i] = Measure.dirac 0 := rfl

@[simp, grind =]
theorem pathMeasure_pair (U : Matrix ι ι (Measure ℝ)) (i j : ι) :
    pathMeasure U [i, j] = U i j := rfl

@[simp, grind =]
theorem pathMeasure_cons_cons_cons (U : Matrix ι ι (Measure ℝ)) (i j k : ι) (rest : List ι) :
    pathMeasure U (i :: j :: k :: rest) = (U i j) ∗ pathMeasure U (j :: k :: rest) := rfl

/-- A list `η = [i₁, ..., iₖ]` is a simple cycle if `k ≥ 2`, `i₁ = iₖ`, and `η.dropLast.Nodup`. -/
@[expose] def IsSimpleCycle (η : List ι) : Prop :=
  2 ≤ η.length ∧ η.head? = η.getLast? ∧ η.dropLast.Nodup

@[grind =]
theorem isSimpleCycle_iff (η : List ι) :
    IsSimpleCycle η ↔ 2 ≤ η.length ∧ η.head? = η.getLast? ∧ η.dropLast.Nodup := Iff.rfl

/-- The closed additive subgroup `𝒢_U ⊆ ℝ` generated by the supports of all simple-cycle
path measures `U_η`. -/
@[expose] noncomputable def renewalClosedSubgroup (U : Matrix ι ι (Measure ℝ)) : AddSubgroup ℝ :=
  (AddSubgroup.closure
    (⋃ η ∈ {η : List ι | IsSimpleCycle η}, (pathMeasure U η).support)).topologicalClosure

theorem renewalClosedSubgroup_def (U : Matrix ι ι (Measure ℝ)) :
    renewalClosedSubgroup U =
      (AddSubgroup.closure
        (⋃ η ∈ {η : List ι | IsSimpleCycle η}, (pathMeasure U η).support)).topologicalClosure :=
  rfl

/-- Vector-valued renewal convolution `(U * f)_i(x) = ∑_j ∫_{t ≥ 0} f_j(x - t) dU_{ij}(t)`. -/
@[expose] noncomputable def matrixConvVec [Fintype ι] (U : Matrix ι ι (Measure ℝ))
    (f : ι → ℝ → ℝ) (i : ι) (x : ℝ) : ℝ :=
  ∑ j : ι, ∫ t in Set.Ici (0 : ℝ), f j (x - t) ∂(U i j)

@[simp, grind =]
theorem matrixConvVec_apply [Fintype ι] (U : Matrix ι ι (Measure ℝ)) (f : ι → ℝ → ℝ)
    (i : ι) (x : ℝ) :
    matrixConvVec U f i x = ∑ j : ι, ∫ t in Set.Ici (0 : ℝ), f j (x - t) ∂(U i j) := rfl

/-- Vector-valued Radon renewal equation `f(x) = z(x) + (U * f)(x)` for `x ≥ 0`. -/
@[expose] def SatisfiesRadonRenewalEq [Fintype ι] (U : Matrix ι ι (Measure ℝ))
    (f z : ι → ℝ → ℝ) : Prop :=
  ∀ i (x : ℝ), 0 ≤ x → f i x = z i x + matrixConvVec U f i x

@[grind =]
theorem satisfiesRadonRenewalEq_iff [Fintype ι] (U : Matrix ι ι (Measure ℝ)) (f z : ι → ℝ → ℝ) :
    SatisfiesRadonRenewalEq U f z ↔ ∀ i (x : ℝ), 0 ≤ x → f i x = z i x + matrixConvVec U f i x :=
  Iff.rfl

end RadonMatrixDefs

/-! ### 2. Discrete-shift Dirac matrix measures and renewal solutions -/

section DiracMatrix

variable {ι : Type*}

/-- The discrete-shift Dirac matrix measure `U = δ_T A` with entries `ENNReal.ofReal (A i j) • δ_T`.
-/
@[expose] noncomputable def diracMatrixMeasure (T : ℝ) (A : Matrix ι ι ℝ) :
    Matrix ι ι (Measure ℝ) :=
  Matrix.of fun i j ↦ ENNReal.ofReal (A i j) • Measure.dirac T

@[simp, grind =]
theorem diracMatrixMeasure_apply (T : ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    diracMatrixMeasure T A i j = ENNReal.ofReal (A i j) • Measure.dirac T := rfl

/-- For `T ≥ 0`, `diracMatrixMeasure T A` is a nonnegative Radon matrix. -/
theorem isNonnegRadonMatrix_diracMatrixMeasure {T : ℝ} (hT : 0 ≤ T) (A : Matrix ι ι ℝ) :
    IsNonnegRadonMatrix (diracMatrixMeasure T A) := fun i j ↦ by
  rw [diracMatrixMeasure_apply]
  exact ⟨⟨by simp⟩, by simp [Measure.dirac_apply' _ measurableSet_Iio, not_lt.mpr hT]⟩

/-- For `T > 0`, `diracMatrixMeasure T A` is non-degenerate at `0`. -/
theorem isNondegenAtZeroMatrix_diracMatrixMeasure {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℝ) :
    IsNondegenAtZeroMatrix (diracMatrixMeasure T A) := fun i j hne ↦ by
  rw [diracMatrixMeasure_apply] at hne ⊢
  have hc : ENNReal.ofReal (A i j) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  simpa [Measure.dirac_apply' _ measurableSet_Ioi, hT] using hc

/-- The total mass matrix of `δ_T A` equals `A` whenever `A` is entrywise nonnegative. -/
theorem totalMassMatrix_diracMatrixMeasure (T : ℝ) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    totalMassMatrix (diracMatrixMeasure T A) = A := by
  ext i j; simp [totalMassMatrix_apply, diracMatrixMeasure_apply, Measure.real_def,
    ENNReal.toReal_ofReal (hA i j)]

/-- The first moment matrix of `δ_T A` equals `T • A` whenever `T ≥ 0` and `A ≥ 0`. -/
theorem firstMomentMatrix_diracMatrixMeasure {T : ℝ} (hT : 0 ≤ T) {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : firstMomentMatrix (diracMatrixMeasure T A) = T • A := by
  ext i j
  rw [firstMomentMatrix_apply, diracMatrixMeasure_apply, Matrix.smul_apply, smul_eq_mul,
    Measure.restrict_smul, integral_smul_measure, setIntegral_dirac (fun x : ℝ ↦ x) T (Set.Ici 0),
    ite_eq_left (Set.mem_Ici.mpr hT), smul_eq_mul, ENNReal.toReal_ofReal (hA i j), mul_comm]

/-- Convolution powers of `δ_T A` equal `δ_{k T} (A ^ k)` for nonnegative `A`. -/
theorem matrixMeasureConvPow_diracMatrixMeasure [Fintype ι] [DecidableEq ι] (T : ℝ)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    matrixMeasureConvPow (diracMatrixMeasure T A) k = diracMatrixMeasure ((k : ℝ) * T) (A ^ k) := by
  induction k with
  | zero =>
    ext i j; rw [matrixMeasureConvPow_zero, diracMatrixMeasure_apply, Nat.cast_zero, zero_mul,
      pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    ext i j
    rw [matrixMeasureConvPow_succ, matrixMeasureConv_apply, ih, diracMatrixMeasure_apply,
      pow_succ', Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg fun l _ ↦
        mul_nonneg (hA i l) (Matrix.pow_apply_nonneg hA k l j)]
    have hterm (l : ι) :
        (diracMatrixMeasure T A i l) ∗ (diracMatrixMeasure ((k : ℝ) * T) (A ^ k) l j) =
          ENNReal.ofReal (A i l * (A ^ k) l j) • Measure.dirac (((k + 1 : ℕ) : ℝ) * T) := by
      rw [diracMatrixMeasure_apply, diracMatrixMeasure_apply, Measure.conv_smul_left,
        Measure.conv_smul_right, Measure.dirac_conv_dirac, smul_smul, ENNReal.ofReal_mul (hA i l)]
      congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.sum_smul]

private lemma pathMeasure_diracMatrixMeasure (T : ℝ) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (η : List ι), 2 ≤ η.length →
      ∃ w : ℝ, 0 ≤ w ∧
        (0 < w ↔ ∀ idx (h : idx + 1 < η.length), 0 < A η[idx] η[idx + 1]) ∧
        pathMeasure (diracMatrixMeasure T A) η =
          ENNReal.ofReal w • Measure.dirac (((η.length - 1 : ℕ) : ℝ) * T)
  | [], h => by simp at h
  | [_], h => by simp at h
  | [i, j], _ => ⟨A i j, hA i j, ⟨fun hpos idx hidx ↦ by
      have : idx = 0 := by simp at hidx; omega
      subst this; simpa using hpos, fun h ↦ by simpa using h 0 (by simp)⟩, by simp⟩
  | i :: j :: k :: rest, _ => by
    obtain ⟨w, hw0, hwpos, hpath⟩ := pathMeasure_diracMatrixMeasure T hA (j :: k :: rest) (by simp)
    refine ⟨A i j * w, mul_nonneg (hA i j) hw0, ⟨fun hmul idx hidx ↦ ?_, fun hall ↦ ?_⟩, ?_⟩
    · cases idx with
      | zero =>
        change 0 < A i j; exact lt_of_le_of_ne (hA i j) fun h0 ↦ hmul.ne' (by rw [← h0, zero_mul])
      | succ m =>
        have hposw : 0 < w := lt_of_le_of_ne hw0 fun h0 ↦ hmul.ne' (by rw [← h0, mul_zero])
        exact hwpos.mp hposw m (by simp at hidx ⊢; omega)
    · exact mul_pos (by simpa using hall 0 (by simp))
        (hwpos.mpr fun m hm ↦ hall (m + 1) (by simp at hm ⊢; omega))
    · rw [pathMeasure_cons_cons_cons, diracMatrixMeasure_apply, hpath, Measure.conv_smul_left,
        Measure.conv_smul_right, Measure.dirac_conv_dirac, smul_smul, ENNReal.ofReal_mul (hA i j)]
      congr 2; simp only [List.length_cons, Nat.add_sub_cancel]; push_cast; ring

private lemma exists_positive_walk_of_pow_pos [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (m : ℕ) (i j : ι), 0 < (A ^ m) i j →
      ∃ η : List ι, η.length = m + 1 ∧ η.head? = some i ∧ η.getLast? = some j ∧
        ∀ idx (h : idx + 1 < η.length), 0 < A η[idx] η[idx + 1]
  | 0, i, j, hpos => by
    by_cases hij : i = j
    · subst hij; exact ⟨[i], rfl, rfl, rfl, fun _ h ↦ by simp at h⟩
    · simp [hij] at hpos
  | m + 1, i, j, hpos => by
    rw [pow_succ', Matrix.mul_apply] at hpos
    obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦
      mul_nonneg (hA i k) (Matrix.pow_apply_nonneg hA m k j)).mp hpos
    have hik : 0 < A i k := lt_of_le_of_ne (hA i k) fun h0 ↦ hk.ne' (by rw [← h0, zero_mul])
    have hkj : 0 < (A ^ m) k j :=
      lt_of_le_of_ne (Matrix.pow_apply_nonneg hA m k j) fun h0 ↦ hk.ne' (by rw [← h0, mul_zero])
    obtain ⟨η, hlen, hhead, hlast, hedges⟩ := exists_positive_walk_of_pow_pos hA m k j hkj
    refine ⟨i :: η, by simp [hlen], rfl, by cases η with | nil => simp at hlen | cons _ _ => simpa,
      fun idx hidx ↦ ?_⟩
    cases idx with
    | zero =>
      cases η with
      | nil => simp at hlen
      | cons _ _ => simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; simpa
    | succ r => exact hedges r (by simpa using hidx)

private lemma pow_pos_of_positive_walk [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (η : List ι) (i j : ι), 1 ≤ η.length → η.head? = some i → η.getLast? = some j →
      (∀ idx (h : idx + 1 < η.length), 0 < A η[idx] η[idx + 1]) → 0 < (A ^ (η.length - 1)) i j
  | [], _, _, hlen, _, _, _ => by simp at hlen
  | [a], i, j, _, hhead, hlast, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    subst hhead; subst hlast; simp
  | a :: b :: rest, i, j, _, hhead, hlast, hedges => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have htail := pow_pos_of_positive_walk hA (b :: rest) b j (by simp) rfl (by simpa using hlast)
      fun idx h ↦ hedges (idx + 1) (by simp at h ⊢; omega)
    simpa [Nat.add_comm] using Matrix.pow_apply_add_pos_of_pos hA
      (show 0 < (A ^ 1) a b by simpa using hedges 0 (by simp)) htail

private lemma isClosed_zmultiples_real {c : ℝ} (hc : 0 < c) :
    IsClosed (AddSubgroup.zmultiples c : Set ℝ) := by
  rw [← isSeqClosed_iff_isClosed]; intro u l hu hlim
  choose k hk using fun n ↦ AddSubgroup.mem_zmultiples_iff.mp (hu n)
  have hk' (n : ℕ) : (k n : ℝ) * c = u n := by simpa [zsmul_eq_mul] using hk n
  have hdiff : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff c hc
  have hconst : ∀ n ≥ N, k n = k N := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hlt : |u (m + 1) - u m| < c := by simpa [Real.dist_eq] using hN m hm
      rw [← hk' (m + 1), ← hk' m, ← sub_mul, abs_mul, abs_of_pos hc] at hlt
      have habs : |(k (m + 1) - k m : ℤ)| < 1 := by
        exact_mod_cast (show |((k (m + 1) - k m : ℤ) : ℝ)| < 1 by push_cast; nlinarith)
      rw [abs_lt] at habs; omega
  have hl : l = (k N : ℝ) * c := tendsto_nhds_unique
    (hlim.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by rw [← hk' n, hconst n hn]⟩))
    tendsto_const_nhds
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k N, by rw [zsmul_eq_mul, hl]⟩

private lemma walk_length_mem_simpleCycle_closure {A : Matrix ι ι ℝ}
    (T : ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ m : ℕ, 1 ≤ m →
      ∀ η : List ι, η.length = m + 1 → η.head? = η.getLast? →
        (∀ idx (h : idx + 1 < η.length), 0 < A η[idx] η[idx + 1]) →
        ((m : ℝ) * T) ∈ renewalClosedSubgroup (diracMatrixMeasure T A) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 η hlen hclosed hedges
    by_cases hnodup : η.dropLast.Nodup
    · have hcyc : IsSimpleCycle η := ⟨by omega, hclosed, hnodup⟩
      obtain ⟨w, _, hwpos, hpath⟩ := pathMeasure_diracMatrixMeasure T hA η (by omega)
      have hsupp : ((m : ℝ) * T) ∈ (pathMeasure (diracMatrixMeasure T A) η).support := by
        rw [hpath, Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr (hwpos.mpr hedges)).ne',
          Measure.support_dirac, isClosed_singleton.closure_eq, Set.mem_singleton_iff, hlen,
          Nat.add_sub_cancel]
      exact AddSubgroup.le_topologicalClosure _
        (AddSubgroup.subset_closure (Set.mem_biUnion hcyc hsupp))
    · rw [List.nodup_iff_injective_getElem, Function.Injective] at hnodup; push Not at hnodup
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, heq, hne⟩ := hnodup
      have ha_lt : a < m := by simp [List.length_dropLast, hlen] at ha; omega
      have hb_lt : b < m := by simp [List.length_dropLast, hlen] at hb; omega
      have hab_eq : η[a]'(by omega) = η[b]'(by omega) := by simpa [List.getElem_dropLast] using heq
      obtain ⟨p, q, hpq, hqm, hpq_eq⟩ :
          ∃ p q, ∃ (_ : p < q) (_ : q < m), η[p]'(by omega) = η[q]'(by omega) := by
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
        · exact ⟨a, b, hlt, hb_lt, hab_eq⟩
        · exact ⟨b, a, hgt, ha_lt, hab_eq.symm⟩
      let η₁ : List ι := (η.drop p).take (q - p + 1)
      have hη₁_len : η₁.length = (q - p) + 1 := by
        simp [η₁, List.length_take, List.length_drop, hlen]; omega
      have hη₁_get (idx : ℕ) (hidx : idx < η₁.length) : η₁[idx] = η[p + idx]'(by omega) := by
        simp [η₁, List.getElem_take, List.getElem_drop]
      have hη₁_closed : η₁.head? = η₁.getLast? := by
        rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega), hη₁_get 0 (by omega),
          hη₁_get (η₁.length - 1) (by omega)]
        congr 1; simp [show p + (η₁.length - 1) = q by omega, hpq_eq]
      let η₂ : List ι := η.take p ++ η.drop q
      have hη₂_len : η₂.length = (m - (q - p)) + 1 := by
        simp [η₂, List.length_append, List.length_take, List.length_drop, hlen]; omega
      have hη₂_get (idx : ℕ) (hidx : idx < η₂.length) :
          η₂[idx] = if h : idx < p then η[idx]'(by omega) else η[q + (idx - p)]'(by omega) := by
        dsimp only [η₂]; split_ifs with hlt
        · rw [List.getElem_append_left (by simp [List.length_take, hlen]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take, hlen]; omega),
            List.getElem_drop]
          congr 1; simp [List.length_take, hlen]; omega
      have hη_end : η[0]'(by omega) = η[m]'(by omega) := by
        rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at hclosed
        simp only [Option.some.injEq, hlen, Nat.add_sub_cancel] at hclosed; exact hclosed
      have hη₂_closed : η₂.head? = η₂.getLast? := by
        rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega), hη₂_get 0 (by omega),
          hη₂_get (η₂.length - 1) (by omega)]
        congr 1; by_cases hp0 : 0 < p
        · simp only [dite_eq_left hp0, dite_eq_right (show ¬ (η₂.length - 1 < p) by omega)]
          simpa [show q + (η₂.length - 1 - p) = m by omega] using hη_end
        · have hpz : p = 0 := by omega
          subst hpz
          simp only [dite_eq_right (show ¬ (0 < 0) by omega),
            dite_eq_right (show ¬ (η₂.length - 1 < 0) by omega), Nat.sub_zero, Nat.add_zero]
          have hidx_eq : q + (η₂.length - 1) = m := by omega
          simpa only [hidx_eq] using hpq_eq.symm.trans hη_end
      have hmem₁ := ih (q - p) (by omega) (by omega) η₁ hη₁_len hη₁_closed fun idx hidx ↦ by
        rw [hη₁_get idx (by omega), hη₁_get (idx + 1) hidx]
        simpa [Nat.add_assoc] using hedges (p + idx) (by omega)
      have hmem₂ := ih (m - (q - p)) (by omega) (by omega) η₂ hη₂_len hη₂_closed fun idx hidx ↦ by
        rw [hη₂_get idx (by omega), hη₂_get (idx + 1) hidx]
        by_cases h1 : idx + 1 < p
        · simp only [dite_eq_left (show idx < p by omega), dite_eq_left h1]
          exact hedges idx (by omega)
        · by_cases h2 : idx < p
          · simp only [dite_eq_left h2, dite_eq_right h1]
            have hstep : η[q + (idx + 1 - p)]'(by omega) = η[idx + 1]'(by omega) := by
              have hq1 : η[q + (idx + 1 - p)]'(by omega) = η[q]'(by omega) := by
                congr 1; omega
              have hp1 : η[p]'(by omega) = η[idx + 1]'(by omega) := by
                congr 1; omega
              exact hq1.trans (hpq_eq.symm.trans hp1)
            rw [hstep]; exact hedges idx (by omega)
          · simp only [dite_eq_right h2, dite_eq_right h1]
            have hstep : q + (idx + 1 - p) = (q + (idx - p)) + 1 := by omega
            simpa only [hstep] using hedges (q + (idx - p)) (by omega)
      have hsum := (renewalClosedSubgroup (diracMatrixMeasure T A)).add_mem hmem₁ hmem₂
      rwa [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (by omega)] at hsum

/-- For an irreducible real matrix `A` and shift `T > 0`, the closed renewal subgroup of `δ_T A`
is the discrete lattice `ℤ · (matrixPeriod A * T)`. -/
theorem renewalClosedSubgroup_diracMatrixMeasure [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ℝ} (hT : 0 < T) {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    renewalClosedSubgroup (diracMatrixMeasure T A) =
      AddSubgroup.zmultiples ((Matrix.matrixPeriod A : ℝ) * T) := by
  set ϱ := Matrix.matrixPeriod A
  have hϱ_pos : 0 < ϱ := Matrix.one_le_matrixPeriod_of_isIrreducible hA
  refine le_antisymm ?_ ?_
  · rw [renewalClosedSubgroup_def]
    refine AddSubgroup.topologicalClosure_minimal _ ?_
      (isClosed_zmultiples_real (mul_pos (Nat.cast_pos.mpr hϱ_pos) hT))
    rw [AddSubgroup.closure_le]
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨η, hcyc, hxsupp⟩ := hx
    obtain ⟨w, _, hwpos, hpath⟩ := pathMeasure_diracMatrixMeasure T hA.nonneg η hcyc.1
    rw [hpath] at hxsupp
    have hw_ne : ENNReal.ofReal w ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, Measure.support_zero] at hxsupp; exact hxsupp
    rw [Measure.support_smul_measure _ _ hw_ne, Measure.support_dirac,
      isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hxsupp
    subst hxsupp
    obtain ⟨a, tl, rfl⟩ : ∃ a tl, η = a :: tl := by
      cases η with | nil => simp [isSimpleCycle_iff] at hcyc | cons a tl => exact ⟨a, tl, rfl⟩
    have hpow := pow_pos_of_positive_walk hA.nonneg (a :: tl) a a (by have := hcyc.1; omega) rfl
      hcyc.2.1.symm (hwpos.mp (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hw_ne)))
    obtain ⟨q, hq⟩ : ϱ ∣ (a :: tl).length - 1 := by
      dsimp only [ϱ]; rw [Matrix.matrixPeriod_eq_statePeriod hA a]
      exact Matrix.statePeriod_dvd_of_pow_pos (by have := hcyc.1; omega) hpow
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(q : ℤ), by rw [zsmul_eq_mul, hq]; push_cast; ring⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let G : AddSubgroup ℤ := (renewalClosedSubgroup (diracMatrixMeasure T A)).comap
      { toFun := fun z : ℤ ↦ (z : ℝ) * T
        map_zero' := by simp
        map_add' := fun _ _ ↦ by push_cast; ring }
    have hle : Matrix.returnTimeSubgroup A i₀ ≤ G := by
      rw [Matrix.returnTimeSubgroup_def, AddSubgroup.closure_le]
      rintro _ ⟨m, ⟨hm1, hmpos⟩, rfl⟩
      obtain ⟨η, hlen, hhead, hlast, hedges⟩ :=
        exists_positive_walk_of_pow_pos hA.nonneg m i₀ i₀ hmpos
      exact walk_length_mem_simpleCycle_closure T hA.nonneg m hm1 η hlen
        (hhead.trans hlast.symm) hedges
    have hmem_gen : ((ϱ : ℝ) * T) ∈ renewalClosedSubgroup (diracMatrixMeasure T A) := by
      have h1 : (ϱ : ℤ) ∈ Matrix.returnTimeSubgroup A i₀ := by
        rw [Matrix.returnTimeSubgroup_eq_zmultiples_statePeriod,
          ← Matrix.matrixPeriod_eq_statePeriod hA i₀]
        exact AddSubgroup.mem_zmultiples (ϱ : ℤ)
      simpa [G] using hle h1
    rintro _ ⟨n, rfl⟩
    exact (renewalClosedSubgroup (diracMatrixMeasure T A)).zsmul_mem hmem_gen n

/-- The canonical series solution `f_i(x) = ∑'_{k : ℕ} (A ^ k *ᵥ z(x - k T))_i` of the
discrete-shift matrix renewal equation `f(x) = A f(x - T) + z(x)`. -/
@[expose] noncomputable def discreteRenewalSol [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (T : ℝ) (z : ι → ℝ → ℝ) (i : ι) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i

theorem discreteRenewalSol_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (T : ℝ)
    (z : ι → ℝ → ℝ) (i : ι) (x : ℝ) :
    discreteRenewalSol A T z i x =
      ∑' k : ℕ, ((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i := rfl

/-- When `T > 0` and `z` vanishes on `(-∞, 0)`, `discreteRenewalSol A T z` vanishes on `(-∞, 0)`.
-/
theorem discreteRenewalSol_eq_zero_of_neg [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hvan : ∀ j (y : ℝ), y < 0 → z j y = 0)
    (i : ι) {x : ℝ} (hx : x < 0) : discreteRenewalSol A T z i x = 0 := by
  rw [discreteRenewalSol_def]
  have hzero (k : ℕ) : ((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i = 0 := by
    have hfun : (fun j ↦ z j (x - (k : ℝ) * T)) = 0 :=
      funext fun j ↦ hvan j _ (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    simp [hfun]
  simp [hzero]

/-- When `T > 0` and `z` vanishes on `(-∞, 0)`, `discreteRenewalSol A T z i x` reduces to a finite
sum over `k ≤ N` whenever `x < (N + 1) * T`. -/
theorem discreteRenewalSol_eq_finset_sum [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hvan : ∀ j (y : ℝ), y < 0 → z j y = 0)
    (i : ι) {x : ℝ} {N : ℕ} (hN : x < ((N : ℝ) + 1) * T) :
    discreteRenewalSol A T z i x =
      ∑ k ∈ Finset.range (N + 1), ((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i := by
  rw [discreteRenewalSol_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hk_real : ((N : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfun : (fun j ↦ z j (x - (k : ℝ) * T)) = 0 := funext fun j ↦ hvan j _ (by nlinarith)
  simp [hfun]

/-- `discreteRenewalSol A T z` satisfies `f(x) = (A *ᵥ f(x - T)) + z(x)` everywhere on `ℝ` when
`T > 0` and `z` vanishes on `(-∞, 0)`. -/
theorem satisfiesDiscreteRenewalEq_discreteRenewalSol [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ}
    (hvan : ∀ j (y : ℝ), y < 0 → z j y = 0) (i : ι) (x : ℝ) :
    discreteRenewalSol A T z i x =
      (A *ᵥ (fun j ↦ discreteRenewalSol A T z j (x - T))) i + z i x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max x 0 / T)
  have hxN : x < ((N : ℝ) + 1) * T := by
    have h1 := (div_lt_iff₀ hT).mp hN; linarith [le_max_left x 0]
  rw [discreteRenewalSol_eq_finset_sum A hT hvan i (N := N + 1) (by push_cast; linarith),
    Finset.sum_range_succ', pow_zero, Matrix.one_mulVec, Nat.cast_zero, zero_mul, sub_zero]
  congr 1
  have hshift (j : ι) :
      discreteRenewalSol A T z j (x - T) =
        ∑ k ∈ Finset.range (N + 1), ((A ^ k) *ᵥ (fun l ↦ z l (x - ((k + 1 : ℕ) : ℝ) * T))) j := by
    rw [discreteRenewalSol_eq_finset_sum A hT hvan j (by linarith)]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; funext l; congr 1; push_cast; ring
  calc
    ∑ k ∈ Finset.range (N + 1), ((A ^ (k + 1)) *ᵥ (fun l ↦ z l (x - ((k + 1 : ℕ) : ℝ) * T))) i
      = ∑ k ∈ Finset.range (N + 1),
          ∑ j : ι, A i j * ((A ^ k) *ᵥ (fun l ↦ z l (x - ((k + 1 : ℕ) : ℝ) * T))) j :=
        Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    _ = ∑ j : ι, ∑ k ∈ Finset.range (N + 1),
          A i j * ((A ^ k) *ᵥ (fun l ↦ z l (x - ((k + 1 : ℕ) : ℝ) * T))) j := Finset.sum_comm
    _ = (A *ᵥ (fun j ↦ discreteRenewalSol A T z j (x - T))) i := by
        dsimp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hshift j, Finset.mul_sum]; rfl

/-- Uniqueness of solutions vanishing on `(-∞, 0)` to the discrete-shift matrix renewal equation. -/
theorem eq_discreteRenewalSol_of_vanish_neg [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {T : ℝ} (hT : 0 < T) {f z : ι → ℝ → ℝ}
    (hvan_z : ∀ j (y : ℝ), y < 0 → z j y = 0) (hvan_f : ∀ j (y : ℝ), y < 0 → f j y = 0)
    (heq : ∀ i (x : ℝ), 0 ≤ x → f i x = (A *ᵥ (fun j ↦ f j (x - T))) i + z i x) :
    f = discreteRenewalSol A T z := by
  have hstep : ∀ n : ℕ, ∀ i (x : ℝ), x < (n : ℝ) * T → f i x = discreteRenewalSol A T z i x := by
    intro n; induction n with
    | zero =>
      intro i x hx; rw [Nat.cast_zero, zero_mul] at hx
      rw [hvan_f i x hx, discreteRenewalSol_eq_zero_of_neg A hT hvan_z i hx]
    | succ n ih =>
      intro i x hx; by_cases hx0 : x < 0
      · rw [hvan_f i x hx0, discreteRenewalSol_eq_zero_of_neg A hT hvan_z i hx0]
      · push Not at hx0
        rw [heq i x hx0, satisfiesDiscreteRenewalEq_discreteRenewalSol A hT hvan_z i x]
        congr 1; congr 1; funext j; exact ih j (x - T) (by push_cast at hx; linarith)
  funext i x; obtain ⟨n, hn⟩ := exists_nat_gt (x / T); exact hstep n i x ((div_lt_iff₀ hT).mp hn)

/-- Equivalence between `SatisfiesRadonRenewalEq (diracMatrixMeasure T A) f z` and the
discrete-shift matrix renewal equation when `T ≥ 0` and `A ≥ 0`. -/
theorem satisfiesRadonRenewalEq_diracMatrixMeasure_iff [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (f z : ι → ℝ → ℝ) :
    SatisfiesRadonRenewalEq (diracMatrixMeasure T A) f z ↔
      ∀ i (x : ℝ), 0 ≤ x → f i x = (A *ᵥ (fun j ↦ f j (x - T))) i + z i x := by
  have hconv (i : ι) (x : ℝ) :
      matrixConvVec (diracMatrixMeasure T A) f i x = (A *ᵥ (fun j ↦ f j (x - T))) i := by
    rw [matrixConvVec_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diracMatrixMeasure_apply, Measure.restrict_smul, integral_smul_measure,
      setIntegral_dirac (fun t : ℝ ↦ f j (x - t)) T (Set.Ici 0), ite_eq_left (Set.mem_Ici.mpr hT),
      smul_eq_mul, ENNReal.toReal_ofReal (hA i j)]
  simp only [satisfiesRadonRenewalEq_iff, hconv, add_comm]

private lemma integrable_smul_dirac (f : ℝ → ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) (a : ℝ) :
    Integrable f (c • Measure.dirac a) := by
  have hae : f =ᵐ[c • Measure.dirac a] fun _ ↦ f a := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (t := ({a}ᶜ : Set ℝ))
      (fun t ht (hta : t = a) ↦ ht (by rw [hta])) (by simp)
  have _ : IsFiniteMeasure (c • Measure.dirac a) := ⟨by simp [lt_top_iff_ne_top.mpr hc]⟩
  exact (integrable_const (f a)).congr hae.symm

private lemma integral_finset_sum_smul_dirac {α : Type*} (s : Finset α) (f : ℝ → ℝ)
    (w : α → ℝ≥0∞) (hw : ∀ k ∈ s, w k ≠ ∞) (p : α → ℝ) :
    Integrable f (∑ k ∈ s, w k • Measure.dirac (p k)) ∧
      ∫ t, f t ∂(∑ k ∈ s, w k • Measure.dirac (p k)) = ∑ k ∈ s, (w k).toReal * f (p k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, hval_s⟩ := ih fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)
    have hint_a := integrable_smul_dirac f (hw a (Finset.mem_insert_self a s)) (p a)
    rw [Finset.sum_insert ha]
    refine ⟨hint_a.add_measure hint_s, ?_⟩
    rw [integral_add_measure hint_a hint_s, hval_s, integral_smul_measure, integral_dirac,
      smul_eq_mul, Finset.sum_insert ha]

private lemma setIntegral_Ici_of_eq_sum_dirac {μ : Measure ℝ} {w : ℕ → ℝ≥0∞} {p : ℕ → ℝ}
    {g : ℝ → ℝ} {x : ℝ} {N : ℕ}
    (hμ : μ.restrict (Set.Ici 0) = Measure.sum fun k : ℕ ↦ w k • Measure.dirac (p k))
    (hw : ∀ k, w k ≠ ∞) (hvan : ∀ y < 0, g y = 0)
    (hp_gt : ∀ k : ℕ, x < p (k + (N + 1))) :
    ∫ t in Set.Ici (0 : ℝ), g (x - t) ∂μ =
      ∑ k ∈ Finset.range (N + 1), (w k).toReal * g (x - p k) := by
  let μ₁ : Measure ℝ := ∑ k ∈ Finset.range (N + 1), w k • Measure.dirac (p k)
  let μ₂ : Measure ℝ := Measure.sum fun k : ℕ ↦ w (k + (N + 1)) • Measure.dirac (p (k + (N + 1)))
  have hsplit : μ.restrict (Set.Ici 0) = μ₁ + μ₂ := by
    rw [hμ]; ext s hs
    rw [Measure.sum_apply _ hs, add_apply, FunLike.coe_sum, Finset.sum_apply,
      Measure.sum_apply _ hs]
    exact ((CompleteLattice.summable (f := fun k : ℕ ↦
      (w (k + (N + 1)) • Measure.dirac (p (k + (N + 1)))) s)).sum_add_tsum_nat_add').symm
  have hμ₂_Iic : μ₂ (Set.Iic x) = 0 := by
    rw [Measure.sum_apply _ measurableSet_Iic, tsum_eq_zero_iff]; intro k
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic]
    rw [Set.indicator_of_notMem (not_le.mpr (hp_gt k)), mul_zero]
  have htail_ae : (fun t ↦ g (x - t)) =ᵐ[μ₂] fun _ ↦ 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun t ht ↦ by_contra fun hnot ↦
      ht (hvan (x - t) (by linarith [not_le.mp hnot]))) hμ₂_Iic
  have hint₂ := (integrable_zero ℝ ℝ μ₂).congr htail_ae.symm
  obtain ⟨hint₁, hval₁⟩ := integral_finset_sum_smul_dirac (Finset.range (N + 1))
    (fun t ↦ g (x - t)) w (fun k _ ↦ hw k) p
  rw [hsplit, integral_add_measure hint₁ hint₂, hval₁, integral_congr_ae htail_ae, integral_zero,
    add_zero]

/-- For `T > 0`, `A ≥ 0`, and `z` vanishing on `(-∞, 0)`, the Radon renewal convolution
`matrixConvVec (matrixRenewalMeasure (diracMatrixMeasure T A)) z` agrees identically with
`discreteRenewalSol A T z` on `ℝ`. -/
theorem matrixConvVec_matrixRenewalMeasure_diracMatrixMeasure [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z : ι → ℝ → ℝ} (hvan : ∀ j (y : ℝ), y < 0 → z j y = 0) (i : ι) (x : ℝ) :
    matrixConvVec (matrixRenewalMeasure (diracMatrixMeasure T A)) z i x =
      discreteRenewalSol A T z i x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max x 0 / T)
  have hxN : x < ((N : ℝ) + 1) * T := by
    have h1 := (div_lt_iff₀ hT).mp hN; linarith [le_max_left x 0]
  rw [matrixConvVec_apply, discreteRenewalSol_eq_finset_sum A hT hvan i hxN]
  rw [show ∑ k ∈ Finset.range (N + 1), ((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i =
      ∑ j : ι, ∑ k ∈ Finset.range (N + 1), (A ^ k) i j * z j (x - (k : ℝ) * T) by
    simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμ : (matrixRenewalMeasure (diracMatrixMeasure T A) i j).restrict (Set.Ici 0) =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((A ^ k) i j) • Measure.dirac ((k : ℝ) * T) := by
    ext s hs
    rw [Measure.restrict_apply hs, matrixRenewalMeasure_apply,
      Measure.sum_apply _ (hs.inter measurableSet_Ici), Measure.sum_apply _ hs]
    refine tsum_congr fun k ↦ ?_
    rw [matrixMeasureConvPow_diracMatrixMeasure T hA, diracMatrixMeasure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hs.inter measurableSet_Ici),
      Measure.dirac_apply' _ hs]
    have hk0 : (k : ℝ) * T ∈ Set.Ici (0 : ℝ) := mul_nonneg (Nat.cast_nonneg k) hT.le
    by_cases hmem : (k : ℝ) * T ∈ s
    · simp [Set.indicator_of_mem (Set.mem_inter hmem hk0), Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem (fun (h : _ ∈ s ∩ Set.Ici 0) ↦ hmem h.1),
        Set.indicator_of_notMem hmem]
  rw [setIntegral_Ici_of_eq_sum_dirac hμ (fun _ ↦ ENNReal.ofReal_ne_top) (hvan j) fun k ↦ by
    have : ((N : ℝ) + 1) ≤ ((k + (N + 1) : ℕ) : ℝ) := by push_cast; linarith
    nlinarith]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.toReal_ofReal (Matrix.pow_apply_nonneg hA k i j)]

end DiracMatrix

/-! ### 3. Unconditional irreducible discrete-shift renewal theorem -/

section IrreducibleRenewal

variable {ι : Type*}

private lemma tendsto_weighted_lattice_sum {w : ℤ → ℝ} {M L P : ℝ}
    (hM : 0 ≤ M) (hw_bdd : ∀ k : ℤ, |w k| ≤ M)
    (hw_lim : Tendsto (fun n : ℕ ↦ w (n : ℤ)) atTop (𝓝 L))
    (k₀ c : ℤ) (hP : 0 < P) {g : ℝ → ℝ} (hg : SummableUnitIntervalSup g) :
    Tendsto
      (fun x : ℝ ↦
        (∑' n : ℕ, w (k₀ + (n : ℤ)) * g (x + ((c - (k₀ + (n : ℤ)) : ℤ) : ℝ) * P)) -
          L * periodicLatticeSum g P x)
      atTop (𝓝 0) := by
  classical
  set S : ℝ := (⌈P⁻¹⌉₊ : ℝ) * ∑' m : ℤ, unitIntervalSup g m
  have hS0 : 0 ≤ S :=
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun m ↦ unitIntervalSup_nonneg g m)
  have hL_le : |L| ≤ M := le_of_tendsto hw_lim.abs (Eventually.of_forall fun n ↦ hw_bdd (n : ℤ))
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε / (2 * (S + 1)); have hδ : 0 < δ := div_pos hε (by positivity)
  set η : ℝ := ε / (2 * (2 * M + 1)); have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨Q₀, hQ₀⟩ := Metric.tendsto_atTop.mp hw_lim δ hδ
  obtain ⟨N, _, hN⟩ := hg.exists_uniform_tail_lt hP hη
  refine ⟨max (N + (|(c - k₀ : ℤ)| : ℝ) * P + P)
    (N + ((Q₀ : ℝ) + (|c| : ℝ) + (|k₀| : ℝ) + 1) * P), fun x hx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  let a : ℤ → ℝ := fun l ↦ if l ≤ c - k₀ then w (c - l) * g (x + (l : ℝ) * P) else 0
  have ha_abs_le (l : ℤ) : |a l| ≤ M * |g (x + (l : ℝ) * P)| := by
    dsimp only [a]; split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw_bdd _) (abs_nonneg _)
    · rw [abs_zero]; exact mul_nonneg hM (abs_nonneg _)
  have ha_summ : Summable a :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ha_abs_le
      ((hg.summable_abs_shift hP x).mul_left M)).of_abs
  have htsum_eq :
      (∑' n : ℕ, w (k₀ + (n : ℤ)) * g (x + ((c - (k₀ + (n : ℤ)) : ℤ) : ℝ) * P)) =
        ∑' l : ℤ, a l := by
    let e : ℕ → ℤ := fun n ↦ c - (k₀ + (n : ℤ))
    have he : Function.Injective e := fun m n h ↦ by dsimp only [e] at h; omega
    have hcomp : (fun n : ℕ ↦ w (k₀ + (n : ℤ)) * g (x + ((c - (k₀ + (n : ℤ)) : ℤ) : ℝ) * P)) =
        fun n : ℕ ↦ a (e n) := funext fun n ↦ by
      dsimp only [a, e]
      rw [ite_eq_left (by omega), show c - (c - (k₀ + (n : ℤ))) = k₀ + (n : ℤ) by omega]
    rw [hcomp]
    refine Function.Injective.tsum_eq he fun l hl ↦ ?_
    by_contra hnot; apply hl
    dsimp only [a]; exact ite_eq_right fun hle ↦ hnot ⟨(c - k₀ - l).toNat, by dsimp only [e]; omega⟩
  rw [htsum_eq, periodicLatticeSum_def, ← tsum_mul_left,
    ← ha_summ.tsum_sub ((hg.summable_shift hP x).mul_left L)]
  have hdiff_abs_summ : Summable (fun l : ℤ ↦ |a l - L * g (x + (l : ℝ) * P)|) :=
    (ha_summ.sub ((hg.summable_shift hP x).mul_left L)).abs
  have hnorm_le : |∑' l : ℤ, (a l - L * g (x + (l : ℝ) * P))| ≤
      ∑' l : ℤ, |a l - L * g (x + (l : ℝ) * P)| := by
    have hns : Summable (fun l : ℤ ↦ ‖a l - L * g (x + (l : ℝ) * P)‖) := by
      simpa only [Real.norm_eq_abs] using hdiff_abs_summ
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
  have hbound (l : ℤ) :
      |a l - L * g (x + (l : ℝ) * P)| ≤ δ * |g (x + (l : ℝ) * P)| +
        (2 * M) * (if N < |x + (l : ℝ) * P| then |g (x + (l : ℝ) * P)| else 0) := by
    by_cases htail : N < |x + (l : ℝ) * P|
    · rw [ite_eq_left htail]
      have h1 : |a l - L * g (x + (l : ℝ) * P)| ≤ (2 * M) * |g (x + (l : ℝ) * P)| :=
        (abs_sub _ _).trans (by
          have h2 : |L * g (x + (l : ℝ) * P)| ≤ M * |g (x + (l : ℝ) * P)| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hL_le (abs_nonneg _)
          linarith [ha_abs_le l])
      linarith [mul_nonneg hδ.le (abs_nonneg (g (x + (l : ℝ) * P)))]
    · rw [ite_eq_right htail, mul_zero, add_zero]; push Not at htail
      have hx_lo := abs_le.mp htail
      have hX1 : N + (|(c - k₀ : ℤ)| : ℝ) * P + P ≤ x := (le_max_left _ _).trans hx
      have hX2 : N + ((Q₀ : ℝ) + (|c| : ℝ) + (|k₀| : ℝ) + 1) * P ≤ x := (le_max_right _ _).trans hx
      have hl_le : l ≤ c - k₀ := by
        have habs_le : -((|(c - k₀ : ℤ)| : ℝ)) ≤ ((c - k₀ : ℤ) : ℝ) := by
          simpa only [Int.cast_abs] using neg_abs_le ((c - k₀ : ℤ) : ℝ)
        exact le_of_lt (by exact_mod_cast lt_of_mul_lt_mul_right (by nlinarith : (l : ℝ) * P <
          ((c - k₀ : ℤ) : ℝ) * P) hP.le)
      have hcl_ge : (Q₀ : ℤ) ≤ c - l := by
        have h2 : (Q₀ : ℝ) + (|c| : ℝ) + (|k₀| : ℝ) + 1 ≤ -(l : ℝ) :=
          le_of_mul_le_mul_right (by nlinarith : ((Q₀ : ℝ) + (|c| : ℝ) + (|k₀| : ℝ) + 1) * P ≤
            -(l : ℝ) * P) hP
        have hc_ge : -((|c| : ℝ)) ≤ (c : ℝ) := by simpa only [Int.cast_abs] using neg_abs_le (c : ℝ)
        exact_mod_cast (show (Q₀ : ℝ) ≤ ((c - l : ℤ) : ℝ) by
          push_cast; linarith [abs_nonneg (k₀ : ℝ)])
      have hdist : |w (c - l) - L| < δ := by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ c - l)]
        simpa [Real.dist_eq] using hQ₀ (c - l).toNat (by omega)
      dsimp only [a]; rw [ite_eq_left hl_le, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hdist.le (abs_nonneg _)
  have htail_summ : Summable (fun l : ℤ ↦
      if N < |x + (l : ℝ) * P| then |g (x + (l : ℝ) * P)| else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) (hg.summable_abs_shift hP x)
  calc |∑' l : ℤ, (a l - L * g (x + (l : ℝ) * P))|
      ≤ ∑' l : ℤ, (δ * |g (x + (l : ℝ) * P)| +
          (2 * M) * (if N < |x + (l : ℝ) * P| then |g (x + (l : ℝ) * P)| else 0)) :=
        hnorm_le.trans (hdiff_abs_summ.tsum_le_tsum hbound
          (((hg.summable_abs_shift hP x).mul_left δ).add (htail_summ.mul_left (2 * M))))
    _ = δ * (∑' l : ℤ, |g (x + (l : ℝ) * P)|) +
          (2 * M) * (∑' l : ℤ, if N < |x + (l : ℝ) * P| then |g (x + (l : ℝ) * P)| else 0) := by
        rw [((hg.summable_abs_shift hP x).mul_left δ).tsum_add (htail_summ.mul_left (2 * M)),
          tsum_mul_left, tsum_mul_left]
    _ ≤ δ * S + (2 * M) * η := add_le_add
        (mul_le_mul_of_nonneg_left (hg.tsum_abs_shift_le hP x) hδ.le)
        (mul_le_mul_of_nonneg_left (hN x).le (by positivity))
    _ < ε / 2 + ε / 2 := add_lt_add
        (by dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
            nlinarith)
        (by dsimp only [η]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith)
    _ = ε := add_halves ε

/-- Entrywise uniform upper bound on all powers `A ^ k` of an irreducible matrix with a strictly
positive `1`-eigenvector. -/
theorem exists_bound_pow_of_isIrreducible_mulVec [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hAu : A *ᵥ u = u) : ∃ M ≥ 0, ∀ (k : ℕ) (i j : ι), (A ^ k) i j ≤ M := by
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ u = u := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hAu]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ u p.1 / u p.2
  have hM0 : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (div_nonneg (hu i₀).le (hu i₀).le).trans
      (Finset.le_sup' (f := fun p : ι × ι ↦ u p.1 / u p.2) (Finset.mem_univ (i₀, i₀)))
  refine ⟨M, hM0, fun k i j ↦ ?_⟩
  have hle : (A ^ k) i j * u j ≤ u i :=
    (Finset.single_le_sum (fun l _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hA k i l) (hu l).le)
      (Finset.mem_univ j)).trans_eq (congrFun (hpow k) i)
  exact ((le_div_iff₀ (hu j)).mpr hle).trans
    (Finset.le_sup' (f := fun p : ι × ι ↦ u p.1 / u p.2) (Finset.mem_univ (i, j)))

/-- Global boundedness of `discreteRenewalSol A T z` when `A` is irreducible with Perron root `1`,
`T > 0`, and each forcing component satisfies `SummableUnitIntervalSup`. -/
theorem exists_bound_discreteRenewalSol_irreducible [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hρ : Matrix.perronRoot A = 1)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hz : ∀ j, SummableUnitIntervalSup (z j)) :
    ∃ C ≥ 0, ∀ i (x : ℝ), |discreteRenewalSol A T z i x| ≤ C := by
  obtain ⟨r, u, _, hr, hu, _, hAu, _, _⟩ := Matrix.exists_left_right_perron_eigenvectors hA
  have hr1 : r = 1 := by linarith [Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu]
  subst hr1; rw [one_smul] at hAu
  obtain ⟨M, hM0, hM⟩ := exists_bound_pow_of_isIrreducible_mulVec hA.nonneg hu hAu
  set C : ℝ := ∑ j : ι, M * ((⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, unitIntervalSup (z j) m)
  refine ⟨C, Finset.sum_nonneg fun j _ ↦ mul_nonneg hM0
    (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun m ↦ unitIntervalSup_nonneg _ m)), fun i x ↦ ?_⟩
  have hinj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (neg_injective h)
  have hnat (j : ι) : Summable (fun k : ℕ ↦ |z j (x - (k : ℝ) * T)|) :=
    (((hz j).summable_abs_shift hT x).comp_injective hinj).congr fun k ↦ by simp [sub_eq_add_neg]
  have hterm_summ (j : ι) : Summable (fun k : ℕ ↦ |(A ^ k) i j * z j (x - (k : ℝ) * T)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      rw [abs_mul, abs_of_nonneg (Matrix.pow_apply_nonneg hA.nonneg k i j)]
      exact mul_le_mul_of_nonneg_right (hM k i j) (abs_nonneg _)) ((hnat j).mul_left M)
  have habs_summ : Summable (fun k : ℕ ↦ |((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ Finset.abs_sum_le_sum_abs _ _)
      (summable_sum fun j _ ↦ hterm_summ j)
  have hnorm_summ : Summable (fun k : ℕ ↦ ‖((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i‖) := by
    simpa only [Real.norm_eq_abs] using habs_summ
  have hle0 : |discreteRenewalSol A T z i x| ≤
      ∑' k : ℕ, |((A ^ k) *ᵥ (fun j ↦ z j (x - (k : ℝ) * T))) i| := by
    rw [discreteRenewalSol_def]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
  have hle1 : |discreteRenewalSol A T z i x| ≤
      ∑' k : ℕ, ∑ j : ι, |(A ^ k) i j * z j (x - (k : ℝ) * T)| :=
    hle0.trans (habs_summ.tsum_le_tsum (fun k ↦ Finset.abs_sum_le_sum_abs _ _)
      (summable_sum fun j _ ↦ hterm_summ j))
  refine hle1.trans ?_
  rw [Summable.tsum_finsetSum fun j _ ↦ hterm_summ j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc ∑' k : ℕ, |(A ^ k) i j * z j (x - (k : ℝ) * T)|
      ≤ M * ∑' k : ℕ, |z j (x - (k : ℝ) * T)| := by
        rw [← tsum_mul_left]
        exact (hterm_summ j).tsum_le_tsum (fun k ↦ by
          rw [abs_mul, abs_of_nonneg (Matrix.pow_apply_nonneg hA.nonneg k i j)]
          exact mul_le_mul_of_nonneg_right (hM k i j) (abs_nonneg _)) ((hnat j).mul_left M)
    _ ≤ M * ∑' l : ℤ, |z j (x + (l : ℝ) * T)| := by
        refine mul_le_mul_of_nonneg_left ?_ hM0
        exact Summable.tsum_le_tsum_of_inj (fun k : ℕ ↦ -(k : ℤ)) hinj (fun _ _ ↦ abs_nonneg _)
          (fun k ↦ by simp [sub_eq_add_neg]) (hnat j) ((hz j).summable_abs_shift hT x)
    _ ≤ M * ((⌈T⁻¹⌉₊ : ℝ) * ∑' m : ℤ, unitIntervalSup (z j) m) :=
        mul_le_mul_of_nonneg_left ((hz j).tsum_abs_shift_le hT x) hM0

/-- **Irreducible discrete-shift matrix renewal theorem**: for an irreducible nonnegative matrix
`A` with Perron root `1`, strictly positive normalized right and left `1`-eigenvectors `u, v`
(`v ⬝ᵥ u = 1`), period `ϱ = matrixPeriod A`, shift `T > 0`, and forcing `z` satisfying
`SummableUnitIntervalSup`, the shifted discrete renewal solution approaches the `(ϱ * T)`-periodic
lattice sum scaled by `ϱ • (u vᵀ)` (equivalently `(ϱ * T) • B` for `B = (T * (v ⬝ᵥ u))⁻¹ •
(u vᵀ)`). -/
theorem tendsto_discreteRenewalSol_irreducible [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hAu : A *ᵥ u = u) (hvA : v ᵥ* A = v) (hvu : v ⬝ᵥ u = 1)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hz : ∀ j, SummableUnitIntervalSup (z j))
    (i₀ i : ι) :
    Tendsto
      (fun x : ℝ ↦
        discreteRenewalSol A T z i (x + (Matrix.firstPassageTime A i i₀ : ℝ) * T) -
          (Matrix.matrixPeriod A : ℝ) * u i *
            ∑ j : ι, v j *
              periodicLatticeSum (z j) ((Matrix.matrixPeriod A : ℝ) * T)
                (x + (Matrix.firstPassageTime A j i₀ : ℝ) * T))
      atTop (𝓝 0) := by
  set ϱ := Matrix.matrixPeriod A
  have hϱ_pos : 0 < ϱ := Matrix.one_le_matrixPeriod_of_isIrreducible hA
  have hϱT_pos : 0 < (ϱ : ℝ) * T := mul_pos (Nat.cast_pos.mpr hϱ_pos) hT
  obtain ⟨M, hM0, hM⟩ := exists_bound_pow_of_isIrreducible_mulVec hA.nonneg hu hAu
  have hinj_neg : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (neg_injective h)
  have hterm_summ (j : ι) (x : ℝ) :
      Summable (fun k : ℕ ↦ (A ^ k) i j * z j (x + (Matrix.firstPassageTime A i i₀ : ℝ) * T -
        (k : ℝ) * T)) := by
    have hnat : Summable (fun k : ℕ ↦
        |z j (x + (Matrix.firstPassageTime A i i₀ : ℝ) * T - (k : ℝ) * T)|) :=
      (((hz j).summable_abs_shift hT (x + (Matrix.firstPassageTime A i i₀ : ℝ) * T)).comp_injective
        hinj_neg).congr fun k ↦ by simp [sub_eq_add_neg]
    refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hnat.mul_left M)).of_abs
    rw [abs_mul, abs_of_nonneg (Matrix.pow_apply_nonneg hA.nonneg k i j)]
    exact mul_le_mul_of_nonneg_right (hM k i j) (abs_nonneg _)
  have hcoord (j : ι) :
      Tendsto
        (fun x : ℝ ↦
          (∑' k : ℕ, (A ^ k) i j * z j (x + (Matrix.firstPassageTime A i i₀ : ℝ) * T -
              (k : ℝ) * T)) -
            ((ϱ : ℝ) * u i * v j) *
              periodicLatticeSum (z j) ((ϱ : ℝ) * T)
                (x + (Matrix.firstPassageTime A j i₀ : ℝ) * T))
        atTop (𝓝 0) := by
    set r : ℕ := Matrix.firstPassageTime A i j % ϱ
    have hr_mod : (r : ℤ) ≡ (Matrix.firstPassageTime A i j : ℤ) [ZMOD (ϱ : ℤ)] := by
      change (r : ℤ) % (ϱ : ℤ) = (Matrix.firstPassageTime A i j : ℤ) % (ϱ : ℤ)
      exact_mod_cast Nat.mod_mod (Matrix.firstPassageTime A i j) ϱ
    have hpow_lim : Tendsto (fun q : ℕ ↦ (A ^ (q * ϱ + r)) i j) atTop
        (𝓝 ((ϱ : ℝ) * u i * v j)) := by
      simpa only [inv_one, one_pow, one_mul] using
        Matrix.tendsto_pow_cyclic_of_isIrreducible hA zero_lt_one hu hv (by simpa using hAu)
          (by simpa using hvA) hvu i j r
          ((Matrix.exists_pow_cyclic_pos_iff_modEq hA i j r).mpr hr_mod)
    have hcomb_pos :
        0 < (A ^ (Matrix.firstPassageTime A i j + Matrix.firstPassageTime A j i₀)) i i₀ :=
      Matrix.pow_apply_add_pos_of_pos hA.nonneg (Matrix.pow_firstPassageTime_pos (hA.hasAccess i j))
        (Matrix.pow_firstPassageTime_pos (hA.hasAccess j i₀))
    have hcomb_mod :
        ((Matrix.firstPassageTime A i j + Matrix.firstPassageTime A j i₀ : ℕ) : ℤ) ≡
          (Matrix.firstPassageTime A i i₀ : ℤ) [ZMOD (ϱ : ℤ)] :=
      (Matrix.exists_pow_cyclic_pos_iff_modEq hA i i₀ _).mp ⟨0, by simpa using hcomb_pos⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ,
        (Matrix.firstPassageTime A i i₀ : ℤ) - (r : ℤ) - (Matrix.firstPassageTime A j i₀ : ℤ) =
          (ϱ : ℤ) * c := by
      rw [Int.modEq_iff_dvd] at hr_mod hcomb_mod
      obtain ⟨c₁, hc₁⟩ := hr_mod; obtain ⟨c₂, hc₂⟩ := hcomb_mod
      refine ⟨c₁ + c₂, ?_⟩; push_cast at hc₂; linarith
    have hcollapse (x : ℝ) :
        (∑' k : ℕ, (A ^ k) i j * z j (x + (Matrix.firstPassageTime A i i₀ : ℝ) * T -
            (k : ℝ) * T)) =
          ∑' q : ℕ, (A ^ (q * ϱ + r)) i j *
            z j (x + (Matrix.firstPassageTime A j i₀ : ℝ) * T +
              (((c - (q : ℤ) : ℤ) : ℝ) * ((ϱ : ℝ) * T))) := by
      let e : ℕ → ℕ := fun q ↦ q * ϱ + r
      have he : Function.Injective e := fun q₁ q₂ h ↦
        Nat.eq_of_mul_eq_mul_right hϱ_pos (Nat.add_right_cancel h)
      have harg (q : ℕ) :
          x + (Matrix.firstPassageTime A i i₀ : ℝ) * T - ((q * ϱ + r : ℕ) : ℝ) * T =
            x + (Matrix.firstPassageTime A j i₀ : ℝ) * T +
              (((c - (q : ℤ) : ℤ) : ℝ) * ((ϱ : ℝ) * T)) := by
        have hc' : (Matrix.firstPassageTime A i i₀ : ℝ) - (r : ℝ) -
            (Matrix.firstPassageTime A j i₀ : ℝ) = (ϱ : ℝ) * (c : ℝ) := by exact_mod_cast hc
        push_cast; nlinarith
      simp_rw [← harg]; symm
      refine Function.Injective.tsum_eq (f := fun k : ℕ ↦ (A ^ k) i j *
          z j (x + (Matrix.firstPassageTime A i i₀ : ℝ) * T - (k : ℝ) * T)) he fun k hk ↦ ?_
      by_contra hnot; apply hk
      have hnotmod : ¬ ((k % ϱ : ℕ) : ℤ) ≡ (Matrix.firstPassageTime A i j : ℤ) [ZMOD (ϱ : ℤ)] := by
        intro hmod; apply hnot
        have hrem : k % ϱ = r := by
          have h1 : (k % ϱ) % ϱ = Matrix.firstPassageTime A i j % ϱ := by exact_mod_cast hmod
          rwa [Nat.mod_mod] at h1
        exact ⟨k / ϱ, by dsimp only [e]; rw [← hrem, mul_comm]; exact Nat.div_add_mod k ϱ⟩
      have hzero : (A ^ k) i j = 0 := by
        rw [show k = (k / ϱ) * ϱ + k % ϱ by rw [mul_comm]; exact (Nat.div_add_mod k ϱ).symm]
        exact Matrix.pow_cyclic_eq_zero_of_not_modEq hA i j (k % ϱ) hnotmod (k / ϱ)
      simp [hzero]
    let w : ℤ → ℝ := fun k ↦ if 0 ≤ k then (A ^ (k.toNat * ϱ + r)) i j else 0
    have hw_bdd (k : ℤ) : |w k| ≤ M := by
      dsimp only [w]; split_ifs
      · rw [abs_of_nonneg (Matrix.pow_apply_nonneg hA.nonneg _ i j)]; exact hM _ i j
      · rw [abs_zero]; exact hM0
    have hcore := (tendsto_weighted_lattice_sum hM0 hw_bdd
      (hpow_lim.congr fun q ↦ by simp [w]) 0 c hϱT_pos (hz j)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (Matrix.firstPassageTime A j i₀ : ℝ) * T)))
    exact hcore.congr fun x ↦ by
      simp only [Function.comp_apply, id_eq, hcollapse x, zero_add]; simp [w]
  have hsum_lim := tendsto_finsetSum Finset.univ fun j _ ↦ hcoord j
  simp only [Finset.sum_const_zero] at hsum_lim
  refine hsum_lim.congr fun x ↦ ?_
  rw [Finset.sum_sub_distrib, ← Summable.tsum_finsetSum fun j _ ↦ hterm_summ j x,
    discreteRenewalSol_def, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Lattice Blackwell limit for `δ_T A`**: for an irreducible matrix `A` with Perron root `1`,
normalized positive right/left `1`-eigenvectors `u, v`, period `ϱ = matrixPeriod A`, and `T > 0`,
`W_{ij}(x + t_{ij} T, x + t_{ij} T + ϱ T] → ϱ * u i * v j` as `x → +∞`. -/
theorem tendsto_diracRenewalMeasure_interval [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hAu : A *ᵥ u = u) (hvA : v ᵥ* A = v) (hvu : v ⬝ᵥ u = 1)
    {T : ℝ} (hT : 0 < T) (i j : ι) :
    Tendsto
      (fun x : ℝ ↦
        (matrixRenewalMeasure (diracMatrixMeasure T A) i j).real
          (Set.Ioc (x + (Matrix.firstPassageTime A i j : ℝ) * T)
            (x + (Matrix.firstPassageTime A i j : ℝ) * T + (Matrix.matrixPeriod A : ℝ) * T)))
      atTop (𝓝 ((Matrix.matrixPeriod A : ℝ) * u i * v j)) := by
  set ϱ := Matrix.matrixPeriod A
  have hϱ_pos : 0 < ϱ := Matrix.one_le_matrixPeriod_of_isIrreducible hA
  have hϱT_pos : 0 < (ϱ : ℝ) * T := mul_pos (Nat.cast_pos.mpr hϱ_pos) hT
  set t := Matrix.firstPassageTime A i j
  have hpow_lim : Tendsto (fun q : ℕ ↦ (A ^ (q * ϱ + t)) i j) atTop
      (𝓝 ((ϱ : ℝ) * u i * v j)) := by
    simpa only [inv_one, one_pow, one_mul] using
      Matrix.tendsto_pow_cyclic_of_isIrreducible hA zero_lt_one hu hv (by simpa using hAu)
        (by simpa using hvA) hvu i j t
        ((Matrix.exists_pow_cyclic_pos_iff_modEq hA i j t).mpr Int.ModEq.rfl)
  let qFun : ℝ → ℕ := fun x ↦ Nat.floor (x / ((ϱ : ℝ) * T)) + 1
  have hq_tendsto : Tendsto qFun atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ) * ((ϱ : ℝ) * T), fun x hx ↦ by
      have hfl : b ≤ Nat.floor (x / ((ϱ : ℝ) * T)) := Nat.le_floor ((le_div_iff₀ hϱT_pos).mpr hx)
      dsimp only [qFun]; omega⟩
  refine (hpow_lim.comp hq_tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Measure.real_def, matrixRenewalMeasure_apply,
    Measure.sum_apply _ measurableSet_Ioc]
  simp_rw [matrixMeasureConvPow_diracMatrixMeasure T hA.nonneg, diracMatrixMeasure_apply]
  have hmem : ((qFun x * ϱ + t : ℕ) : ℝ) * T ∈
      Set.Ioc (x + (t : ℝ) * T) (x + (t : ℝ) * T + (ϱ : ℝ) * T) := by
    have h1 := (div_lt_iff₀ hϱT_pos).mp (show x / ((ϱ : ℝ) * T) < (qFun x : ℝ) by
      dsimp only [qFun]; push_cast; exact Nat.lt_floor_add_one _)
    have h2 := (le_div_iff₀ hϱT_pos).mp (show (qFun x : ℝ) - 1 ≤ x / ((ϱ : ℝ) * T) by
      dsimp only [qFun]; push_cast; linarith [Nat.floor_le (div_nonneg hx hϱT_pos.le)])
    exact ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  rw [tsum_eq_single (qFun x * ϱ + t)]
  · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc,
      Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
      ENNReal.toReal_ofReal (Matrix.pow_apply_nonneg hA.nonneg _ i j)]
  · intro k hk
    by_cases hmod : ((k % ϱ : ℕ) : ℤ) ≡ (t : ℤ) [ZMOD (ϱ : ℤ)]
    · have hnotmem : ((k : ℝ) * T) ∉
          Set.Ioc (x + (t : ℝ) * T) (x + (t : ℝ) * T + (ϱ : ℝ) * T) := by
        intro hkm
        obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
        have hkm' : (k : ℤ) - (t : ℤ) = (ϱ : ℤ) * ((k / ϱ : ℕ) + m) := by
          have hdiv : (k : ℤ) = (ϱ : ℤ) * (k / ϱ : ℕ) + (k % ϱ : ℕ) := by
            exact_mod_cast (Nat.div_add_mod k ϱ).symm
          linarith
        have hcast : ((k : ℝ) - (t : ℝ)) = (ϱ : ℝ) * (((k / ϱ : ℕ) + m : ℤ) : ℝ) := by
          exact_mod_cast hkm'
        have h1z : (qFun x : ℤ) - 1 < (k / ϱ : ℕ) + m := by
          exact_mod_cast (show (qFun x : ℝ) - 1 < ((k / ϱ : ℕ) + m : ℤ) by
            have : ((qFun x * ϱ + t : ℕ) : ℝ) * T - (ϱ : ℝ) * T < (k : ℝ) * T := by
              linarith [hmem.2, hkm.1]
            push_cast at this; nlinarith)
        have h2z : (k / ϱ : ℕ) + m < (qFun x : ℤ) + 1 := by
          exact_mod_cast (show (((k / ϱ : ℕ) + m : ℤ) : ℝ) < (qFun x : ℝ) + 1 by
            have : (k : ℝ) * T < ((qFun x * ϱ + t : ℕ) : ℝ) * T + (ϱ : ℝ) * T := by
              linarith [hmem.1, hkm.2]
            push_cast at this; nlinarith)
        have hEqZ : (k : ℤ) = (qFun x * ϱ + t : ℕ) := by push_cast; nlinarith
        exact hk (by exact_mod_cast hEqZ)
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc,
        Set.indicator_of_notMem hnotmem, mul_zero]
    · have hzero : (A ^ k) i j = 0 := by
        rw [show k = (k / ϱ) * ϱ + k % ϱ by rw [mul_comm]; exact (Nat.div_add_mod k ϱ).symm]
        exact Matrix.pow_cyclic_eq_zero_of_not_modEq hA i j (k % ϱ) hmod (k / ϱ)
      simp [hzero]

end IrreducibleRenewal

/-! ### 4. General lattice Radon renewal theorem from Blackwell's interval limit -/

section GeneralRadonFromBlackwell

variable {ι : Type*}

/-- **Lattice vector renewal theorem from Blackwell's interval limit**: given a matrix `W` of
Borel measures supported on shifted lattices `a i j + ϱ ℤ` within `[0, ∞)` with finite singleton
masses and Blackwell interval limits `(W i j).real (x + a i j, x + a i j + ϱ] → ϱ * B i j`,
together with a coherent shift table `a` and a forcing vector `z` satisfying
`SummableUnitIntervalSup` and vanishing on `(-∞, 0)`, the shifted renewal convolution
`(W * z)_i(x + a i i₀)` approaches `ϱ * ∑_j B i j * periodicLatticeSum (z j) ϱ (x + a j i₀)` as
`x → +∞`. -/
theorem tendsto_radonRenewal_lattice_of_blackwell [Fintype ι]
    {W : Matrix ι ι (Measure ℝ)} {B : Matrix ι ι ℝ} {ϱ : ℝ} (hϱ : 0 < ϱ) (a : ι → ι → ℝ)
    (hW_Iio : ∀ i j, W i j (Set.Iio 0) = 0)
    (hW_supp : ∀ i j, W i j ({t : ℝ | ∃ k : ℤ, t = a i j + (k : ℝ) * ϱ}ᶜ) = 0)
    (hW_fin : ∀ i j (k : ℤ), W i j {a i j + (k : ℝ) * ϱ} ≠ ∞)
    (hW_lim : ∀ i j, Tendsto
      (fun x : ℝ ↦ (W i j).real (Set.Ioc (x + a i j) (x + a i j + ϱ))) atTop (𝓝 (ϱ * B i j)))
    (ha_coh : ∀ i j i₀, ∃ m : ℤ, a i i₀ - a i j - a j i₀ = (m : ℝ) * ϱ)
    {z : ι → ℝ → ℝ} (hz : ∀ j, SummableUnitIntervalSup (z j))
    (hvan : ∀ j (y : ℝ), y < 0 → z j y = 0) (i₀ i : ι) :
    Tendsto
      (fun x : ℝ ↦
        matrixConvVec W z i (x + a i i₀) -
          ϱ * ∑ j : ι, B i j * periodicLatticeSum (z j) ϱ (x + a j i₀))
      atTop (𝓝 0) := by
  have hcoord (j : ι) :
      Tendsto
        (fun x : ℝ ↦
          (∫ t in Set.Ici (0 : ℝ), z j (x + a i i₀ - t) ∂(W i j)) -
            (ϱ * B i j) * periodicLatticeSum (z j) ϱ (x + a j i₀))
        atTop (𝓝 0) := by
    let p : ℤ → ℝ := fun k ↦ a i j + (k : ℝ) * ϱ
    let w : ℤ → ℝ := fun k ↦ (W i j).real {p k}
    have hsing_eq (k : ℤ) :
        w k = (W i j).real (Set.Ioc (((k : ℝ) * ϱ - ϱ / 2) + a i j)
          (((k : ℝ) * ϱ - ϱ / 2) + a i j + ϱ)) := by
      dsimp only [w, p]; rw [Measure.real_def, Measure.real_def]; congr 1
      have hsymm : W i j (Set.Ioc (((k : ℝ) * ϱ - ϱ / 2) + a i j)
          (((k : ℝ) * ϱ - ϱ / 2) + a i j + ϱ) \ {a i j + (k : ℝ) * ϱ}) = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) (hW_supp i j)
        rintro ⟨k', rfl⟩
        have h1' : (2 * k - 1 : ℤ) < 2 * k' := by
          exact_mod_cast (by push_cast; nlinarith [ht.1.1] :
            ((2 * k - 1 : ℤ) : ℝ) < ((2 * k' : ℤ) : ℝ))
        have h2' : 2 * k' ≤ (2 * k + 1 : ℤ) := by
          exact_mod_cast (by push_cast; nlinarith [ht.1.2] :
            ((2 * k' : ℤ) : ℝ) ≤ ((2 * k + 1 : ℤ) : ℝ))
        exact ht.2 (by rw [show k' = k by omega]; exact Set.mem_singleton _)
      have hmem : a i j + (k : ℝ) * ϱ ∈ Set.Ioc (((k : ℝ) * ϱ - ϱ / 2) + a i j)
          (((k : ℝ) * ϱ - ϱ / 2) + a i j + ϱ) := ⟨by linarith, by linarith⟩
      symm
      rw [← measure_inter_add_sdiff (Set.Ioc _ _) (measurableSet_singleton (a i j + (k : ℝ) * ϱ)),
        hsymm, add_zero, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem)]
    have hw_lim : Tendsto (fun n : ℕ ↦ w (n : ℤ)) atTop (𝓝 (ϱ * B i j)) :=
      ((hW_lim i j).comp ((tendsto_natCast_atTop_atTop.atTop_mul_const hϱ).atTop_add
        (tendsto_const_nhds (x := -(ϱ / 2))))).congr fun n ↦ by
          simpa [sub_eq_add_neg] using (hsing_eq (n : ℤ)).symm
    let k₀ : ℤ := ⌈-a i j / ϱ⌉
    have hk₀_iff (k : ℤ) : k₀ ≤ k ↔ 0 ≤ p k := by
      dsimp only [k₀, p]; rw [Int.ceil_le, div_le_iff₀ hϱ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hw_zero_lt (k : ℤ) (hk : k < k₀) : w k = 0 := by
      have hsub : ({p k} : Set ℝ) ⊆ Set.Iio 0 :=
        Set.singleton_subset_iff.mpr (not_le.mp fun h ↦ not_le.mpr hk ((hk₀_iff k).mpr h))
      rw [show w k = (W i j).real {p k} from rfl, Measure.real_def,
        measure_mono_null hsub (hW_Iio i j), ENNReal.toReal_zero]
    obtain ⟨M₁, hM₁⟩ := (hw_lim.norm.isBoundedUnder_le).bddAbove_range
    let finSet : Finset ℤ := Finset.Icc k₀ 0
    set M : ℝ := max (max M₁ 0) (∑ k ∈ finSet, |w k|)
    have hM0 : 0 ≤ M := (le_max_right M₁ 0).trans (le_max_left _ _)
    have hw_bdd (k : ℤ) : |w k| ≤ M := by
      by_cases hk1 : k < k₀
      · rw [hw_zero_lt k hk1, abs_zero]; exact hM0
      · push Not at hk1; by_cases hk2 : 0 ≤ k
        · have h1 : |w k| ≤ M₁ := by
            rw [← Int.toNat_of_nonneg hk2]; simpa only [Real.norm_eq_abs] using hM₁ ⟨k.toNat, rfl⟩
          exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
        · push Not at hk2
          exact (Finset.single_le_sum (f := fun k ↦ |w k|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_Icc.mpr ⟨hk1, hk2.le⟩)).trans (le_max_right _ _)
    have hμ_sum : (W i j).restrict (Set.Ici 0) =
        Measure.sum fun n : ℕ ↦ W i j {p (k₀ + (n : ℤ))} • Measure.dirac (p (k₀ + (n : ℤ))) := by
      ext s hs; rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
      let L : Set ℝ := {t : ℝ | ∃ k : ℤ, t = p k}
      have hcov : Set.Ici (0 : ℝ) ∩ L = ⋃ n : ℕ, {p (k₀ + (n : ℤ))} := by
        ext t; simp only [L, Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨ht0, k, hk⟩ ↦ ?_,
          fun ⟨n, h⟩ ↦ h ▸ ⟨(hk₀_iff _).mp (by omega), ⟨k₀ + n, rfl⟩⟩⟩
        subst hk; have := (hk₀_iff k).mpr ht0; exact ⟨(k - k₀).toNat, by congr 1; omega⟩
      have hmeas_lat : MeasurableSet L := by
        rw [show L = ⋃ k : ℤ, {p k} by ext; simp [L, eq_comm]]
        exact MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _
      have hdrop : W i j (s ∩ Set.Ici 0) = W i j (s ∩ (Set.Ici 0 ∩ L)) := by
        have hsub : (s ∩ Set.Ici 0) \ (s ∩ (Set.Ici 0 ∩ L)) ⊆ Lᶜ :=
          fun _ ht hp ↦ ht.2 ⟨ht.1.1, ht.1.2, hp⟩
        have hsub2 : s ∩ (Set.Ici 0 ∩ L) ⊆ s ∩ Set.Ici 0 := fun _ ht ↦ ⟨ht.1, ht.2.1⟩
        rw [← measure_inter_add_sdiff (s ∩ Set.Ici 0)
            (hs.inter (measurableSet_Ici.inter hmeas_lat)),
          measure_mono_null hsub (hW_supp i j), add_zero, Set.inter_eq_right.mpr hsub2]
      rw [hdrop, hcov, Set.inter_iUnion, measure_iUnion]
      · refine tsum_congr fun n ↦ ?_
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
        by_cases hmem : p (k₀ + (n : ℤ)) ∈ s
        · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem),
            Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        · rw [Set.inter_singleton_eq_empty.mpr hmem, measure_empty,
            Set.indicator_of_notMem hmem, mul_zero]
      · intro n₁ n₂ hne; refine Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ hne ?_
        have h1 := Set.mem_singleton_iff.mp ht₁.2; have h2 := Set.mem_singleton_iff.mp ht₂.2
        have h3 : ((k₀ + (n₁ : ℤ) : ℤ) : ℝ) = ((k₀ + (n₂ : ℤ) : ℤ) : ℝ) :=
          mul_right_cancel₀ hϱ.ne' (by dsimp only [p] at h1 h2; push_cast at h1 h2 ⊢; linarith)
        have h4 : k₀ + (n₁ : ℤ) = k₀ + (n₂ : ℤ) := by exact_mod_cast h3
        omega
      · exact fun _ ↦ hs.inter (measurableSet_singleton _)
    obtain ⟨m, hm⟩ := ha_coh i j i₀
    have hint_eq (x : ℝ) :
        ∫ t in Set.Ici (0 : ℝ), z j (x + a i i₀ - t) ∂(W i j) =
          ∑' n : ℕ, w (k₀ + (n : ℤ)) *
            z j (x + a j i₀ + ((m - (k₀ + (n : ℤ)) : ℤ) : ℝ) * ϱ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt ((max (x + a i i₀) 0 - a i j) / ϱ - (k₀ : ℝ))
      have hxN : x + a i i₀ < p (k₀ + (N : ℤ)) := by
        have h2 := (div_lt_iff₀ hϱ).mp
          (by linarith : (max (x + a i i₀) 0 - a i j) / ϱ < (k₀ : ℝ) + N)
        dsimp only [p]; push_cast; linarith [le_max_left (x + a i i₀) 0]
      rw [setIntegral_Ici_of_eq_sum_dirac hμ_sum (fun n ↦ hW_fin i j _) (hvan j) (N := N)
        (fun n ↦ by dsimp only [p] at hxN ⊢; push_cast at hxN ⊢; nlinarith)]
      symm
      refine (tsum_eq_sum (s := Finset.range (N + 1)) fun n hn ↦ ?_).trans
        (Finset.sum_congr rfl fun n _ ↦ ?_)
      · rw [Finset.mem_range, not_lt] at hn
        have hlt : x + a j i₀ + ((m - (k₀ + (n : ℤ)) : ℤ) : ℝ) * ϱ < 0 := by
          have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          dsimp only [p] at hxN; push_cast at hxN ⊢; nlinarith [hm]
        rw [hvan j _ hlt, mul_zero]
      · dsimp only [w, p, Measure.real_def]; congr 2; push_cast; linarith [hm]
    have hcore := (tendsto_weighted_lattice_sum hM0 hw_bdd hw_lim k₀ m hϱ (hz j)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := a j i₀)))
    exact hcore.congr fun x ↦ by simp only [Function.comp_apply, id_eq, hint_eq x]
  have hsum_lim := tendsto_finsetSum Finset.univ fun j _ ↦ hcoord j
  simp only [Finset.sum_const_zero] at hsum_lim
  refine hsum_lim.congr fun x ↦ ?_
  rw [Finset.sum_sub_distrib, matrixConvVec_apply, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

end GeneralRadonFromBlackwell

/-! ### 5. Private non-vacuity witnesses -/

section Witnesses

private theorem isNonnegRadonMatrix_fin_two_swap :
    IsNonnegRadonMatrix
      (diracMatrixMeasure 2 (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)) :=
  isNonnegRadonMatrix_diracMatrixMeasure (by norm_num) _

private theorem isNondegenAtZeroMatrix_fin_two_swap :
    IsNondegenAtZeroMatrix
      (diracMatrixMeasure 2 (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)) :=
  isNondegenAtZeroMatrix_diracMatrixMeasure (by norm_num) _

private theorem not_isNondegenAtZeroMatrix_dirac_zero :
    ¬ IsNondegenAtZeroMatrix (diracMatrixMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have hne : diracMatrixMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0; simp at h1
  have hpos := h 0 0 hne
  simp [diracMatrixMeasure_apply, Measure.dirac_apply' _ measurableSet_Ioi] at hpos

private theorem renewalClosedSubgroup_fin_two_swap :
    renewalClosedSubgroup
        (diracMatrixMeasure 2 (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)) =
      AddSubgroup.zmultiples (4 : ℝ) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  have hsq : A ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hirr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨2, by omega, by simp [hsq]⟩
    · exact ⟨1, le_rfl, by simp [A]⟩
    · exact ⟨1, le_rfl, by simp [A]⟩
    · exact ⟨2, by omega, by simp [hsq]⟩
  have hper : Matrix.matrixPeriod A = 2 := by
    rw [Matrix.matrixPeriod_eq_statePeriod hirr 0]
    refine Nat.dvd_antisymm
      (Matrix.statePeriod_dvd_of_pow_pos (A := A) (i := 0) (k := 2) (by omega) (by simp [hsq])) ?_
    refine Matrix.dvd_statePeriod_iff.mpr fun n _ hn ↦ ?_
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact dvd_mul_right 2 k
    · exfalso; rw [pow_succ, pow_mul, hsq, one_pow, one_mul] at hn; simp [A] at hn
  rw [renewalClosedSubgroup_diracMatrixMeasure (by norm_num) hirr, hper]; norm_num

end Witnesses

end ProbabilityTheory
