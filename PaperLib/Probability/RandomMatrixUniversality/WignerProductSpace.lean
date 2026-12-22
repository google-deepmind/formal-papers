module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import PaperLib.Probability.RandomMatrixUniversality.MomentLargeDev
public import PaperLib.Probability.RandomMatrixUniversality.MinorResolvent

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Wigner Upper-Triangular Product Space and Row/Column Operators

Represents an `N × N` Hermitian Wigner matrix on its independent upper-triangular product space
`UpperIdx N → ℂ`, constructs the row/column conditional expectation `E_i` (`rowColExp`) and
fluctuation operator `Q_i = I - E_i` (`rowColFluct`), establishes independence/orthogonality
properties, `L^k` contraction bounds, and unconditional measurability of all minor resolvents.

## Main declarations

* `UpperIdx`, `upperPair`, `hermOfUpper`, `upperProj`, `wignerProdMeasure`,
  `map_upperProj_eq_wignerProdMeasure`, `wignerProdMeasure_marginal_stats`.
* `rowColPred`, `rowColEquiv`, `rowColInMeasure`, `rowColOutMeasure`,
  `measurePreserving_rowColEquiv`, `IndepOfRowCol`, `rowColExp`, `rowColFluct`.
* `indepOfRowCol_minorResEntry`, `integral_mul_rowColFluct_eq_zero`,
  `integral_norm_rowColExp_pow_le`, `integral_norm_rowColFluct_pow_le`,
  `measurable_minorResEntry_hermOfUpper`.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Complex MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal Matrix NNReal

/-- Upper-triangular index type `{(i, j) : Fin N × Fin N | i ≤ j}`. -/
abbrev UpperIdx (N : ℕ) : Type := {ij : Fin N × Fin N // ij.1 ≤ ij.2}

end ProbabilityTheory
end

public section
noncomputable section

open Complex MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Upper-triangular product space and Hermitian reconstruction -/

section UpperTriangular

variable {N : ℕ}

/-- Canonical upper-triangular index associated with an unordered pair `(i, j)`. -/
def upperPair (i j : Fin N) : UpperIdx N :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

/-- Definitional expansion of `ProbabilityTheory.upperPair`. -/
theorem upperPair_def (i j : Fin N) :
    upperPair i j = if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩ := (rfl)

@[simp, grind =] theorem upperPair_of_le {i j : Fin N} (h : i ≤ j) :
    upperPair i j = ⟨(i, j), h⟩ := by simp [upperPair_def, h]

@[simp, grind =] theorem upperPair_of_lt {i j : Fin N} (h : j < i) :
    upperPair i j = ⟨(j, i), h.le⟩ := by simp [upperPair_def, not_le.mpr h]

theorem upperPair_symm (i j : Fin N) : upperPair i j = upperPair j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [upperPair_of_le h.le, upperPair_of_lt h]
  · rfl
  · rw [upperPair_of_lt h, upperPair_of_le h.le]

/-- Reconstruct an `N × N` Hermitian matrix from upper-triangular coordinates, projecting diagonal
entries onto `ℝ` so Hermiticity holds unconditionally for every `x : UpperIdx N → ℂ`. -/
def hermOfUpper (x : UpperIdx N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦
    if hlt : i < j then x ⟨(i, j), hlt.le⟩
    else if heq : i = j then ((x ⟨(i, i), le_rfl⟩).re : ℂ)
    else star (x ⟨(j, i), (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)).le⟩)

/-- Definitional expansion of `ProbabilityTheory.hermOfUpper`. -/
theorem hermOfUpper_def (x : UpperIdx N → ℂ) (i j : Fin N) :
    hermOfUpper x i j =
      if hlt : i < j then x ⟨(i, j), hlt.le⟩
      else if heq : i = j then ((x ⟨(i, i), le_rfl⟩).re : ℂ)
      else star (x ⟨(j, i), (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)).le⟩) := (rfl)

@[simp, grind =] theorem hermOfUpper_apply_lt (x : UpperIdx N → ℂ) {i j : Fin N} (h : i < j) :
    hermOfUpper x i j = x ⟨(i, j), h.le⟩ := by simp [hermOfUpper_def, h]

@[simp, grind =] theorem hermOfUpper_apply_self (x : UpperIdx N → ℂ) (i : Fin N) :
    hermOfUpper x i i = ((x ⟨(i, i), le_rfl⟩).re : ℂ) := by simp [hermOfUpper_def]

@[simp, grind =] theorem hermOfUpper_apply_gt (x : UpperIdx N → ℂ) {i j : Fin N} (h : j < i) :
    hermOfUpper x i j = star (x ⟨(j, i), h.le⟩) := by
  simp [hermOfUpper_def, not_lt.mpr h.le, ne_of_gt h]

/-- `hermOfUpper x` is always Hermitian. -/
theorem isHermitian_hermOfUpper (x : UpperIdx N → ℂ) : (hermOfUpper x).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hermOfUpper_apply_gt x h, hermOfUpper_apply_lt x h, star_star]
  · rw [hermOfUpper_apply_self x i]; simp
  · rw [hermOfUpper_apply_lt x h, hermOfUpper_apply_gt x h]

/-- Every entry `x ↦ hermOfUpper x i j` is measurable. -/
theorem measurable_hermOfUpper_apply (i j : Fin N) :
    Measurable (fun x : UpperIdx N → ℂ ↦ hermOfUpper x i j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [hermOfUpper_apply_lt _ h] using measurable_pi_apply (⟨(i, j), h.le⟩ : UpperIdx N)
  · have heq : (fun x : UpperIdx N → ℂ ↦ hermOfUpper x i i) =
        Complex.ofReal ∘ Complex.re ∘ (fun x : UpperIdx N → ℂ ↦ x ⟨(i, i), le_rfl⟩) :=
      funext fun x ↦ by simp [hermOfUpper_apply_self]
    rw [heq]
    exact Complex.continuous_ofReal.measurable.comp
      (Complex.continuous_re.measurable.comp (measurable_pi_apply (⟨(i, i), le_rfl⟩ : UpperIdx N)))
  · have heq : (fun x : UpperIdx N → ℂ ↦ hermOfUpper x i j) =
        starRingEnd ℂ ∘ (fun x : UpperIdx N → ℂ ↦ x ⟨(j, i), h.le⟩) :=
      funext fun x ↦ by simp [hermOfUpper_apply_gt _ h]
    rw [heq]
    exact Complex.continuous_conj.measurable.comp
      (measurable_pi_apply (⟨(j, i), h.le⟩ : UpperIdx N))

/-- Norm of `hermOfUpper x i j` is bounded by `‖x (upperPair i j)‖`. -/
theorem norm_hermOfUpper_apply_le (x : UpperIdx N → ℂ) (i j : Fin N) :
    ‖hermOfUpper x i j‖ ≤ ‖x (upperPair i j)‖ := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le]
  · simp [Complex.abs_re_le_norm]
  · simp [h]

/-- For `i ≠ j`, `‖hermOfUpper x i j‖ = ‖x (upperPair i j)‖`. -/
theorem norm_hermOfUpper_apply_of_ne (x : UpperIdx N → ℂ) {i j : Fin N} (hij : i ≠ j) :
    ‖hermOfUpper x i j‖ = ‖x (upperPair i j)‖ := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [h, h.le]
  · simp [h]

/-- Projection of a matrix-valued random variable onto its upper-triangular entries. -/
def upperProj {Ω : Type*} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) (p : UpperIdx N) : ℂ :=
  H ω p.val.1 p.val.2

/-- Definitional expansion of `ProbabilityTheory.upperProj`. -/
theorem upperProj_def {Ω : Type*} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) (p : UpperIdx N) :
    upperProj H ω p = H ω p.val.1 p.val.2 := (rfl)

/-- For any Hermitian matrix `H ω`, `hermOfUpper (upperProj H ω) = H ω`. -/
theorem hermOfUpper_upperProj_eq {Ω : Type*} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {ω : Ω}
    (hH : (H ω).IsHermitian) : hermOfUpper (upperProj H ω) = H ω := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hermOfUpper_apply_lt _ h, upperProj_def]
  · rw [hermOfUpper_apply_self, upperProj_def]
    have him : (H ω i i).im = 0 := by
      have hself : conj (H ω i i) = H ω i i := hH.apply i i
      have := congrArg Complex.im hself
      simp only [Complex.conj_im] at this
      linarith
    exact Complex.ext rfl (by simp [him])
  · rw [hermOfUpper_apply_gt _ h, upperProj_def]
    exact hH.apply i j

/-- Product measure on `UpperIdx N → ℂ` formed from the marginals of `H` under `P`. -/
def wignerProdMeasure {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) : Measure (UpperIdx N → ℂ) :=
  Measure.pi fun p : UpperIdx N ↦ P.map fun ω ↦ H ω p.val.1 p.val.2

/-- Definitional expansion of `ProbabilityTheory.wignerProdMeasure`. -/
theorem wignerProdMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) :
    wignerProdMeasure H P = Measure.pi fun p : UpperIdx N ↦ P.map fun ω ↦ H ω p.val.1 p.val.2 :=
        (rfl)

/-- The pushforward of `P` along `upperProj H` equals `wignerProdMeasure H P`. -/
theorem map_upperProj_eq_wignerProdMeasure {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    P.map (upperProj H) = wignerProdMeasure H P := by
  have ⟨_, _, _, _, hmeas, hindep, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  rw [wignerProdMeasure_def]
  exact hindep.map_fun_eq_pi_map fun p ↦ (hmeas p.val.1 p.val.2).aemeasurable

/-- `wignerProdMeasure H P` is a probability measure whenever `P` is. -/
theorem isProbabilityMeasure_wignerProdMeasure {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    IsProbabilityMeasure (wignerProdMeasure H P) := by
  have ⟨_, _, _, _, hmeas, _, _, _, _, _, _⟩ := (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  let _ : ∀ p : UpperIdx N, IsProbabilityMeasure (P.map fun ω ↦ H ω p.val.1 p.val.2) := fun p ↦
    (Measure.isProbabilityMeasure_map_iff (hmeas p.val.1 p.val.2).aemeasurable).mpr inferInstance
  rw [wignerProdMeasure_def]
  infer_instance

/-- Uniform marginal statistics (probability, mean zero, `L^k`, rescaled moment bounds, and exact
second moments) of the coordinate measures `μ p = P.map (fun ω ↦ H ω p.1.1 p.1.2)`. -/
theorem wignerProdMeasure_marginal_stats {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ϑ B : ℝ} (hN : 1 ≤ N)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (htail : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B) :
    let μ : UpperIdx N → Measure ℂ := fun p ↦ P.map fun ω ↦ H ω p.val.1 p.val.2
    (∀ p, IsProbabilityMeasure (μ p)) ∧
    (∀ p, ∫ z : ℂ, z ∂μ p = 0) ∧
    (∀ p (k : ℕ), MemLp (id : ℂ → ℂ) k (μ p)) ∧
    (∀ p (k : ℕ), ∫ z : ℂ, ‖z‖ ^ (2 * k) ∂μ p ≤
      (B * Real.Gamma (((2 * k : ℕ) : ℝ) / ϑ + 1)) * (N : ℝ)⁻¹ ^ k) ∧
    (∀ i j : Fin N, ∫ z : ℂ, ‖z‖ ^ 2 ∂μ (upperPair i j) = ∫ ω, ‖H ω i j‖ ^ 2 ∂P) := by
  intro μ
  have ⟨_, _, _, hherm, hmeas, _, _, hmean, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := fun p ↦
    (Measure.isProbabilityMeasure_map_iff (hmeas p.val.1 p.val.2).aemeasurable).mpr inferInstance
  have hmean_μ : ∀ p, ∫ z : ℂ, z ∂μ p = 0 := fun p ↦ by
    have h := integral_map (hmeas p.val.1 p.val.2).aemeasurable (aestronglyMeasurable_id (μ := μ p))
    simpa only [id_eq] using h.trans (hmean p.val.1 p.val.2)
  have hlp_H (i j : Fin N) (k : ℕ) : MemLp (fun ω ↦ H ω i j) k P := by
    have hscaled : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) k P :=
      (htail i j).memLp_of_nat (measurable_const.mul (hmeas i j)).aemeasurable k
    have hinv := hscaled.const_mul (((Real.sqrt N : ℝ) : ℂ)⁻¹)
    have hsq_ne : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hNpos)
    have heq : (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ * (((Real.sqrt N : ℝ) : ℂ) * H ω i j)) =
        fun ω ↦ H ω i j := funext fun ω ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hsq_ne, one_mul]
    rwa [heq] at hinv
  have hlp_μ : ∀ p (k : ℕ), MemLp (id : ℂ → ℂ) k (μ p) := fun p k ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hmeas p.val.1 p.val.2).aemeasurable).mpr
      (hlp_H p.val.1 p.val.2 k)
  have hmom_μ : ∀ p (k : ℕ), ∫ z : ℂ, ‖z‖ ^ (2 * k) ∂μ p ≤
      (B * Real.Gamma (((2 * k : ℕ) : ℝ) / ϑ + 1)) * (N : ℝ)⁻¹ ^ k := fun p k ↦ by
    have hpush : ∫ z : ℂ, ‖z‖ ^ (2 * k) ∂μ p = ∫ ω, ‖H ω p.val.1 p.val.2‖ ^ (2 * k) ∂P :=
      integral_map (hmeas p.val.1 p.val.2).aemeasurable
        ((continuous_norm.pow (2 * k)).aestronglyMeasurable (μ := μ p))
    rw [hpush]
    have hraw := (htail p.val.1 p.val.2).integral_norm_pow_le
      (measurable_const.mul (hmeas p.val.1 p.val.2)).aemeasurable (2 * k)
    have hscale : ∀ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω p.val.1 p.val.2‖ ^ (2 * k) =
        (N : ℝ) ^ k * ‖H ω p.val.1 p.val.2‖ ^ (2 * k) := fun ω ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, pow_mul, Real.sq_sqrt hNpos.le]
    simp_rw [hscale] at hraw
    rw [integral_const_mul] at hraw
    have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hNpos k
    have hdiv := (le_div_iff₀' hNk_pos).mpr hraw
    simpa only [div_eq_mul_inv, inv_pow] using hdiv
  have hvar_μ : ∀ i j : Fin N, ∫ z : ℂ, ‖z‖ ^ 2 ∂μ (upperPair i j) =
      ∫ ω, ‖H ω i j‖ ^ 2 ∂P := fun i j ↦ by
    have hpush : ∫ z : ℂ, ‖z‖ ^ 2 ∂μ (upperPair i j) =
        ∫ ω, ‖H ω (upperPair i j).val.1 (upperPair i j).val.2‖ ^ 2 ∂P :=
      integral_map (hmeas _ _).aemeasurable
        ((continuous_norm.pow 2).aestronglyMeasurable (μ := μ (upperPair i j)))
    rw [hpush]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    rcases le_or_gt i j with h | h
    · simp [h]
    · simp only [upperPair_of_lt h]
      have hsym : H ω i j = star (H ω j i) := ((hherm ω).apply i j).symm
      rw [hsym, norm_star]
  exact ⟨hprob, hmean_μ, hlp_μ, hmom_μ, hvar_μ⟩

end UpperTriangular

/-! ### Row/column product decomposition, `rowColExp` (`E_i`), and `rowColFluct` (`Q_i`) -/

section RowColDecomposition

variable {N : ℕ}

/-- Predicate selecting upper-triangular indices lying in row or column `i`. -/
def rowColPred (i : Fin N) (p : UpperIdx N) : Prop := p.val.1 = i ∨ p.val.2 = i

/-- Definitional expansion of `ProbabilityTheory.rowColPred`. -/
theorem rowColPred_def (i : Fin N) (p : UpperIdx N) :
    rowColPred i p ↔ p.val.1 = i ∨ p.val.2 = i := Iff.rfl

instance instDecidablePredRowColPred (i : Fin N) : DecidablePred (rowColPred i) := fun p ↦
  show Decidable (p.val.1 = i ∨ p.val.2 = i) from inferInstance

/-- Measurable equivalence splitting `UpperIdx N → ℂ` into row/column `i` and its complement. -/
def rowColEquiv (N : ℕ) (i : Fin N) :
    (UpperIdx N → ℂ) ≃ᵐ
      ({p : UpperIdx N // rowColPred i p} → ℂ) × ({p : UpperIdx N // ¬ rowColPred i p} → ℂ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperIdx N ↦ ℂ) (rowColPred i)

/-- Product measure on the coordinates belonging to row/column `i`. -/
def rowColInMeasure (μ : UpperIdx N → Measure ℂ) (i : Fin N) :
    Measure ({p : UpperIdx N // rowColPred i p} → ℂ) :=
  Measure.pi fun p : {p : UpperIdx N // rowColPred i p} ↦ μ p.val

/-- Definitional expansion of `ProbabilityTheory.rowColInMeasure`. -/
theorem rowColInMeasure_def (μ : UpperIdx N → Measure ℂ) (i : Fin N) :
    rowColInMeasure μ i = Measure.pi fun p : {p : UpperIdx N // rowColPred i p} ↦ μ p.val := (rfl)

/-- Product measure on the coordinates outside row/column `i`. -/
def rowColOutMeasure (μ : UpperIdx N → Measure ℂ) (i : Fin N) :
    Measure ({p : UpperIdx N // ¬ rowColPred i p} → ℂ) :=
  Measure.pi fun p : {p : UpperIdx N // ¬ rowColPred i p} ↦ μ p.val

/-- Definitional expansion of `ProbabilityTheory.rowColOutMeasure`. -/
theorem rowColOutMeasure_def (μ : UpperIdx N → Measure ℂ) (i : Fin N) :
    rowColOutMeasure μ i =
      Measure.pi fun p : {p : UpperIdx N // ¬ rowColPred i p} ↦ μ p.val := (rfl)

instance instSigmaFiniteRowColInMeasure (μ : UpperIdx N → Measure ℂ)
    [∀ p, SigmaFinite (μ p)] (i : Fin N) : SigmaFinite (rowColInMeasure μ i) := by
  rw [rowColInMeasure_def]; infer_instance

instance instIsProbabilityMeasureRowColInMeasure (μ : UpperIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N) : IsProbabilityMeasure (rowColInMeasure μ i) := by
  rw [rowColInMeasure_def]; infer_instance

instance instIsProbabilityMeasureRowColOutMeasure (μ : UpperIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N) :
    IsProbabilityMeasure (rowColOutMeasure μ i) := by
  rw [rowColOutMeasure_def]; infer_instance

/-- `rowColEquiv N i` preserves the product measure `Measure.pi μ`. -/
theorem measurePreserving_rowColEquiv (μ : UpperIdx N → Measure ℂ)
    [∀ p, SigmaFinite (μ p)] (i : Fin N) :
    MeasurePreserving (rowColEquiv N i) (Measure.pi μ)
      ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) := by
  rw [rowColEquiv, rowColInMeasure_def, rowColOutMeasure_def]
  exact measurePreserving_piEquivPiSubtypeProd μ (rowColPred i)

/-- Partial expectation `E_i f` integrating out all matrix entries in row/column `i`. -/
def rowColExp (μ : UpperIdx N → Measure ℂ) (i : Fin N)
    (f : (UpperIdx N → ℂ) → ℂ) (x : UpperIdx N → ℂ) : ℂ :=
  ∫ w : {p : UpperIdx N // rowColPred i p} → ℂ,
    f ((rowColEquiv N i).symm (w, (rowColEquiv N i x).2)) ∂rowColInMeasure μ i

/-- Definitional expansion of `ProbabilityTheory.rowColExp`. -/
theorem rowColExp_def (μ : UpperIdx N → Measure ℂ) (i : Fin N)
    (f : (UpperIdx N → ℂ) → ℂ) (x : UpperIdx N → ℂ) :
    rowColExp μ i f x =
      ∫ w : {p : UpperIdx N // rowColPred i p} → ℂ,
        f ((rowColEquiv N i).symm (w, (rowColEquiv N i x).2)) ∂rowColInMeasure μ i := (rfl)

/-- Row/column fluctuation operator `Q_i f = f - E_i f`. -/
def rowColFluct (μ : UpperIdx N → Measure ℂ) (i : Fin N)
    (f : (UpperIdx N → ℂ) → ℂ) (x : UpperIdx N → ℂ) : ℂ :=
  f x - rowColExp μ i f x

/-- Definitional expansion of `ProbabilityTheory.rowColFluct`. -/
theorem rowColFluct_def (μ : UpperIdx N → Measure ℂ) (i : Fin N)
    (f : (UpperIdx N → ℂ) → ℂ) (x : UpperIdx N → ℂ) :
    rowColFluct μ i f x = f x - rowColExp μ i f x := (rfl)

/-- Predicate asserting that `g` does not depend on any coordinate in row or column `i`. -/
def IndepOfRowCol {α : Type*} (i : Fin N) (g : (UpperIdx N → ℂ) → α) : Prop :=
  ∀ x y : UpperIdx N → ℂ, (∀ p : UpperIdx N, ¬ rowColPred i p → x p = y p) → g x = g y

/-- Definitional expansion of `ProbabilityTheory.IndepOfRowCol`. -/
theorem indepOfRowCol_def {α : Type*} (i : Fin N) (g : (UpperIdx N → ℂ) → α) :
    IndepOfRowCol i g ↔
      ∀ x y : UpperIdx N → ℂ, (∀ p : UpperIdx N, ¬ rowColPred i p → x p = y p) → g x = g y :=
  Iff.rfl

/-- Evaluation of `(rowColEquiv N i).symm (w, y)` at a coordinate outside row/column `i`. -/
theorem rowColEquiv_symm_apply_of_not_pred (i : Fin N)
    (w : {p : UpperIdx N // rowColPred i p} → ℂ)
    (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) (p : UpperIdx N) (hp : ¬ rowColPred i p) :
    (rowColEquiv N i).symm (w, y) p = y ⟨p, hp⟩ := by
  simp [rowColEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp]

/-- Evaluation of `(rowColEquiv N i).symm (w, y)` at a coordinate inside row/column `i`. -/
theorem rowColEquiv_symm_apply_of_pred (i : Fin N)
    (w : {p : UpperIdx N // rowColPred i p} → ℂ)
    (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) (p : UpperIdx N) (hp : rowColPred i p) :
    (rowColEquiv N i).symm (w, y) p = w ⟨p, hp⟩ := by
  simp [rowColEquiv, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp]

/-- Evaluation of the second projection `(rowColEquiv N i x).2`. -/
theorem rowColEquiv_snd_apply (i : Fin N) (x : UpperIdx N → ℂ)
    (p : {p : UpperIdx N // ¬ rowColPred i p}) :
    (rowColEquiv N i x).2 p = x p.val := (rfl)

/-- A function independent of row/column `i` is invariant under resampling row/column `i`. -/
theorem indepOfRowCol_eq_of_snd_eq {α : Type*} {i : Fin N}
    {g : (UpperIdx N → ℂ) → α} (hg : IndepOfRowCol i g) {x : UpperIdx N → ℂ}
    (w : {p : UpperIdx N // rowColPred i p} → ℂ) :
    g ((rowColEquiv N i).symm (w, (rowColEquiv N i x).2)) = g x := by
  refine hg _ _ fun p hp ↦ ?_
  rw [rowColEquiv_symm_apply_of_not_pred i w _ p hp, rowColEquiv_snd_apply]

/-- Every `T`-minor resolvent entry with `i ∈ T` is independent of row/column `i`. -/
theorem indepOfRowCol_minorResEntry (z : ℂ) {T : Finset (Fin N)} {i : Fin N} (hi : i ∈ T)
    (a b : Fin N) : IndepOfRowCol i (fun x ↦ minorResEntry (hermOfUpper x) z T a b) := by
  intro x y hxy
  have hmat : minorMatrix (hermOfUpper x) T = minorMatrix (hermOfUpper y) T := by
    ext u v
    rw [minorMatrix_apply, minorMatrix_apply]
    have hu : u.val ≠ i := fun h ↦ u.property (h ▸ hi)
    have hv : v.val ≠ i := fun h ↦ v.property (h ▸ hi)
    rcases lt_trichotomy u.val v.val with h | heq | h
    · rw [hermOfUpper_apply_lt _ h, hermOfUpper_apply_lt _ h]
      exact hxy ⟨(u.val, v.val), h.le⟩ (by simp [rowColPred_def, hu, hv])
    · rw [heq, hermOfUpper_apply_self, hermOfUpper_apply_self]
      have heq' := hxy ⟨(v.val, v.val), le_rfl⟩ (by simp [rowColPred_def, hv])
      rw [heq']
    · rw [hermOfUpper_apply_gt _ h, hermOfUpper_apply_gt _ h]
      exact congrArg star (hxy ⟨(v.val, u.val), h.le⟩ (by simp [rowColPred_def, hu, hv]))
  simp only [minorResEntry_def, minorRes_def, hmat]

/-- `E_i f` is always independent of row/column `i`. -/
theorem indepOfRowCol_rowColExp (μ : UpperIdx N → Measure ℂ) (i : Fin N)
    (f : (UpperIdx N → ℂ) → ℂ) : IndepOfRowCol i (rowColExp μ i f) := by
  intro x y hxy
  have hsnd : (rowColEquiv N i x).2 = (rowColEquiv N i y).2 := by
    funext p; exact hxy p.val p.property
  simp only [rowColExp_def, hsnd]

/-- `E_i` preserves independence from any other row/column `j`. -/
theorem indepOfRowCol_rowColExp_of_indep (μ : UpperIdx N → Measure ℂ) (i j : Fin N)
    {f : (UpperIdx N → ℂ) → ℂ} (hf : IndepOfRowCol j f) :
    IndepOfRowCol j (rowColExp μ i f) := by
  intro x y hxy
  simp only [rowColExp_def]
  refine integral_congr_ae (.of_forall fun w ↦ hf _ _ fun p hpj ↦ ?_)
  by_cases hpi : rowColPred i p
  · rw [rowColEquiv_symm_apply_of_pred i w _ p hpi, rowColEquiv_symm_apply_of_pred i w _ p hpi]
  · rw [rowColEquiv_symm_apply_of_not_pred i w _ p hpi,
      rowColEquiv_symm_apply_of_not_pred i w _ p hpi,
      rowColEquiv_snd_apply, rowColEquiv_snd_apply, hxy p hpj]

/-- `Q_i` preserves independence from any row/column `j`. -/
theorem indepOfRowCol_rowColFluct_of_indep (μ : UpperIdx N → Measure ℂ) (i j : Fin N)
    {f : (UpperIdx N → ℂ) → ℂ} (hf : IndepOfRowCol j f) :
    IndepOfRowCol j (rowColFluct μ i f) := by
  intro x y hxy
  simp only [rowColFluct_def, hf x y hxy, indepOfRowCol_rowColExp_of_indep μ i j hf x y hxy]

/-- `E_i g = g` whenever `g` is independent of row/column `i`. -/
theorem rowColExp_of_indepOfRowCol {μ : UpperIdx N → Measure ℂ} [∀ p, IsProbabilityMeasure (μ p)]
    {i : Fin N} {g : (UpperIdx N → ℂ) → ℂ} (hg : IndepOfRowCol i g) (x : UpperIdx N → ℂ) :
    rowColExp μ i g x = g x := by
  rw [rowColExp_def]
  have hconst : (fun w : {p : UpperIdx N // rowColPred i p} → ℂ ↦
      g ((rowColEquiv N i).symm (w, (rowColEquiv N i x).2))) = fun _ ↦ g x :=
    funext fun w ↦ indepOfRowCol_eq_of_snd_eq hg w
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- `Q_i g = 0` whenever `g` is independent of row/column `i`. -/
@[simp] theorem rowColFluct_of_indepOfRowCol {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] {i : Fin N} {g : (UpperIdx N → ℂ) → ℂ}
    (hg : IndepOfRowCol i g) (x : UpperIdx N → ℂ) :
    rowColFluct μ i g x = 0 := by
  rw [rowColFluct_def, rowColExp_of_indepOfRowCol hg x, sub_self]

/-- Pull-out property `E_i (g * f) = g * E_i f` for `g` independent of row/column `i`. -/
theorem rowColExp_mul_of_indepOfRowCol (μ : UpperIdx N → Measure ℂ) {i : Fin N}
    {g f : (UpperIdx N → ℂ) → ℂ} (hg : IndepOfRowCol i g) (x : UpperIdx N → ℂ) :
    rowColExp μ i (fun y ↦ g y * f y) x = g x * rowColExp μ i f x := by
  rw [rowColExp_def, rowColExp_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [indepOfRowCol_eq_of_snd_eq hg w]

/-- Pull-out property `Q_i (g * f) = g * Q_i f` for `g` independent of row/column `i`. -/
theorem rowColFluct_mul_of_indepOfRowCol (μ : UpperIdx N → Measure ℂ) {i : Fin N}
    {g f : (UpperIdx N → ℂ) → ℂ} (hg : IndepOfRowCol i g) (x : UpperIdx N → ℂ) :
    rowColFluct μ i (fun y ↦ g y * f y) x = g x * rowColFluct μ i f x := by
  rw [rowColFluct_def, rowColFluct_def, rowColExp_mul_of_indepOfRowCol μ hg x, mul_sub]

/-- `E_i` commutes with complex conjugation. -/
theorem rowColExp_star (μ : UpperIdx N → Measure ℂ) (i : Fin N)
    (f : (UpperIdx N → ℂ) → ℂ) (x : UpperIdx N → ℂ) :
    rowColExp μ i (fun y ↦ star (f y)) x = star (rowColExp μ i f x) := by
  simpa only [rowColExp_def, Complex.star_def] using
    integral_conj (μ := rowColInMeasure μ i)
      (f := fun w ↦ f ((rowColEquiv N i).symm (w, (rowColEquiv N i x).2)))

/-- `Q_i` commutes with complex conjugation. -/
theorem rowColFluct_star (μ : UpperIdx N → Measure ℂ) (i : Fin N)
    (f : (UpperIdx N → ℂ) → ℂ) (x : UpperIdx N → ℂ) :
    rowColFluct μ i (fun y ↦ star (f y)) x = star (rowColFluct μ i f x) := by
  rw [rowColFluct_def, rowColFluct_def, rowColExp_star, star_sub]

/-- `E_i f` is strongly measurable whenever `f` is strongly measurable. -/
theorem stronglyMeasurable_rowColExp (μ : UpperIdx N → Measure ℂ) [∀ p, SigmaFinite (μ p)]
    (i : Fin N) {f : (UpperIdx N → ℂ) → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (rowColExp μ i f) := by
  have hcomp : StronglyMeasurable
      (Function.uncurry fun (w : {p : UpperIdx N // rowColPred i p} → ℂ)
        (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) ↦ f ((rowColEquiv N i).symm (w, y))) :=
    hf.comp_measurable (rowColEquiv N i).symm.measurable
  exact hcomp.integral_prod_left.comp_measurable
    (measurable_snd.comp (rowColEquiv N i).measurable)

/-- `Q_i f` is strongly measurable whenever `f` is strongly measurable. -/
theorem stronglyMeasurable_rowColFluct (μ : UpperIdx N → Measure ℂ) [∀ p, SigmaFinite (μ p)]
    (i : Fin N) {f : (UpperIdx N → ℂ) → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (rowColFluct μ i f) :=
  hf.sub (stronglyMeasurable_rowColExp μ i hf)

private lemma integral_norm_pow_le_of_prob {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {k : ℕ} (hk : 1 ≤ k) {g : α → ℂ}
    (hg_sm : StronglyMeasurable g) (hg_int : Integrable (fun w ↦ ‖g w‖ ^ k) ν) :
    ‖∫ w, g w ∂ν‖ ^ k ≤ ∫ w, ‖g w‖ ^ k ∂ν := by
  have hg_norm_int : Integrable (fun w ↦ ‖g w‖) ν := by
    refine ((integrable_const (1 : ℝ)).add hg_int).mono' hg_sm.norm.aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
    by_cases h1 : ‖g w‖ ≤ 1
    · linarith [pow_nonneg (norm_nonneg (g w)) k]
    · push Not at h1
      have : ‖g w‖ ≤ ‖g w‖ ^ k := by simpa using pow_le_pow_right₀ h1.le hk
      linarith
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_integral_le (μ := ν)
    (g := fun t : ℝ ↦ t ^ k) (f := fun w ↦ ‖g w‖)
    (continuousOn_pow k) isClosed_Ici (ae_of_all ν fun _ ↦ norm_nonneg _)
    hg_norm_int (by simpa [Function.comp_def] using hg_int)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) k).trans hj

/-- `L^k` contraction of `E_i`: `∫ ‖E_i f‖^k ≤ ∫ ‖f‖^k` for `k ≥ 1`. -/
theorem integral_norm_rowColExp_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N) {k : ℕ} (hk : 1 ≤ k)
    {f : (UpperIdx N → ℂ) → ℂ} (hf_sm : StronglyMeasurable f)
    (hf_int : Integrable (fun x ↦ ‖f x‖ ^ k) (Measure.pi μ)) :
    Integrable (fun x ↦ ‖rowColExp μ i f x‖ ^ k) (Measure.pi μ) ∧
      ∫ x, ‖rowColExp μ i f x‖ ^ k ∂Measure.pi μ ≤ ∫ x, ‖f x‖ ^ k ∂Measure.pi μ := by
  have hmpe := measurePreserving_rowColEquiv μ i
  let F (u : ({p : UpperIdx N // rowColPred i p} → ℂ) ×
      ({p : UpperIdx N // ¬ rowColPred i p} → ℂ)) : ℂ := f ((rowColEquiv N i).symm u)
  let G (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) : ℂ :=
    ∫ w, F (w, y) ∂rowColInMeasure μ i
  have hF_int : Integrable (fun u ↦ ‖F u‖ ^ k)
      ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
    (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mp
      (by simpa [F, Function.comp_def] using hf_int)
  have hF_ae : ∀ᵐ y ∂rowColOutMeasure μ i, Integrable (fun w ↦ ‖F (w, y)‖ ^ k)
      (rowColInMeasure μ i) := hF_int.prod_left_ae
  have hpt : ∀ᵐ y ∂rowColOutMeasure μ i,
      ‖G y‖ ^ k ≤ ∫ w, ‖F (w, y)‖ ^ k ∂rowColInMeasure μ i := by
    filter_upwards [hF_ae] with y hy
    have hsm : StronglyMeasurable (fun w ↦ F (w, y)) :=
      hf_sm.comp_measurable
        ((rowColEquiv N i).symm.measurable.comp (measurable_id.prodMk measurable_const))
    exact integral_norm_pow_le_of_prob hk hsm hy
  have hF_unc : StronglyMeasurable
      (Function.uncurry fun (w : {p : UpperIdx N // rowColPred i p} → ℂ)
        (y : {p : UpperIdx N // ¬ rowColPred i p} → ℂ) ↦ F (w, y)) :=
    hf_sm.comp_measurable (rowColEquiv N i).symm.measurable
  have hG_sm : StronglyMeasurable G := hF_unc.integral_prod_left
  have hG_int_out : Integrable (fun y ↦ ‖G y‖ ^ k) (rowColOutMeasure μ i) := by
    refine hF_int.integral_prod_right.mono' (hG_sm.norm.pow k).aestronglyMeasurable ?_
    filter_upwards [hpt] with y hy
    rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hG_prod_int : Integrable (fun u : ({p : UpperIdx N // rowColPred i p} → ℂ) ×
      ({p : UpperIdx N // ¬ rowColPred i p} → ℂ) ↦ ‖G u.2‖ ^ k)
      ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
    hG_int_out.comp_snd (rowColInMeasure μ i)
  have hG_eq : ∀ x, ‖rowColExp μ i f x‖ ^ k = ‖G (rowColEquiv N i x).2‖ ^ k := fun _ ↦ rfl
  have hmem_int : Integrable (fun x ↦ ‖rowColExp μ i f x‖ ^ k) (Measure.pi μ) := by
    simp_rw [hG_eq]
    exact (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mpr hG_prod_int
  have hle : ∫ x, ‖rowColExp μ i f x‖ ^ k ∂Measure.pi μ ≤ ∫ x, ‖f x‖ ^ k ∂Measure.pi μ := by
    have hlhs : ∫ x, ‖rowColExp μ i f x‖ ^ k ∂Measure.pi μ =
        ∫ y, ‖G y‖ ^ k ∂rowColOutMeasure μ i := by
      simp_rw [hG_eq]
      rw [hmpe.integral_comp' (fun u ↦ ‖G u.2‖ ^ k), integral_prod_symm _ hG_prod_int]
      simp [integral_const, probReal_univ]
    have hrhs : ∫ x, ‖f x‖ ^ k ∂Measure.pi μ =
        ∫ y, ∫ w, ‖F (w, y)‖ ^ k ∂rowColInMeasure μ i ∂rowColOutMeasure μ i := by
      have heq : (fun x ↦ ‖f x‖ ^ k) = fun x ↦ ‖F (rowColEquiv N i x)‖ ^ k :=
        funext fun x ↦ by simp [F]
      rw [heq, hmpe.integral_comp' (fun u ↦ ‖F u‖ ^ k), integral_prod_symm _ hF_int]
    rw [hlhs, hrhs]
    exact integral_mono_ae hG_int_out hF_int.integral_prod_right hpt
  exact ⟨hmem_int, hle⟩

/-- `L^k` bound for `Q_i`: `∫ ‖Q_i f‖^k ≤ 2 ^ k * ∫ ‖f‖^k` for `k ≥ 1`. -/
theorem integral_norm_rowColFluct_pow_le {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N) {k : ℕ} (hk : 1 ≤ k)
    {f : (UpperIdx N → ℂ) → ℂ} (hf_sm : StronglyMeasurable f)
    (hf_int : Integrable (fun x ↦ ‖f x‖ ^ k) (Measure.pi μ)) :
    Integrable (fun x ↦ ‖rowColFluct μ i f x‖ ^ k) (Measure.pi μ) ∧
      ∫ x, ‖rowColFluct μ i f x‖ ^ k ∂Measure.pi μ ≤
        (2 : ℝ) ^ k * ∫ x, ‖f x‖ ^ k ∂Measure.pi μ := by
  have hexp := integral_norm_rowColExp_pow_le i hk hf_sm hf_int
  have hpt (x : UpperIdx N → ℂ) :
      ‖rowColFluct μ i f x‖ ^ k ≤
        (2 : ℝ) ^ (k - 1) * (‖f x‖ ^ k + ‖rowColExp μ i f x‖ ^ k) := by
    have h1 : ‖rowColFluct μ i f x‖ ≤ ‖f x‖ + ‖rowColExp μ i f x‖ := norm_sub_le _ _
    have h2 : (‖f x‖ + ‖rowColExp μ i f x‖) ^ k ≤
        (2 : ℝ) ^ (k - 1) * (‖f x‖ ^ k + ‖rowColExp μ i f x‖ ^ k) := by
      have hconv := (convexOn_pow k).2 (Set.mem_Ici.mpr (norm_nonneg (f x)))
        (Set.mem_Ici.mpr (norm_nonneg (rowColExp μ i f x)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      have hlhs : (2 : ℝ) ^ k * (1 / 2 * ‖f x‖ + 1 / 2 * ‖rowColExp μ i f x‖) ^ k =
          (‖f x‖ + ‖rowColExp μ i f x‖) ^ k := by
        rw [← mul_pow]; congr 1; ring
      have hrhs : (2 : ℝ) ^ k * (1 / 2 * ‖f x‖ ^ k + 1 / 2 * ‖rowColExp μ i f x‖ ^ k) =
          (2 : ℝ) ^ (k - 1) * (‖f x‖ ^ k + ‖rowColExp μ i f x‖ ^ k) := by
        have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        rw [h2k]; ring
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 k).trans h2
  have hdom : Integrable (fun x ↦ (2 : ℝ) ^ (k - 1) * (‖f x‖ ^ k + ‖rowColExp μ i f x‖ ^ k))
      (Measure.pi μ) := (hf_int.add hexp.1).const_mul _
  have hfluct_int : Integrable (fun x ↦ ‖rowColFluct μ i f x‖ ^ k) (Measure.pi μ) :=
    hdom.mono' ((stronglyMeasurable_rowColFluct μ i hf_sm).norm.pow k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt x)
  have hle : ∫ x, ‖rowColFluct μ i f x‖ ^ k ∂Measure.pi μ ≤
      (2 : ℝ) ^ k * ∫ x, ‖f x‖ ^ k ∂Measure.pi μ := by
    calc ∫ x, ‖rowColFluct μ i f x‖ ^ k ∂Measure.pi μ
        ≤ ∫ x, (2 : ℝ) ^ (k - 1) * (‖f x‖ ^ k + ‖rowColExp μ i f x‖ ^ k) ∂Measure.pi μ :=
          integral_mono hfluct_int hdom hpt
      _ = (2 : ℝ) ^ (k - 1) * (∫ x, ‖f x‖ ^ k ∂Measure.pi μ +
            ∫ x, ‖rowColExp μ i f x‖ ^ k ∂Measure.pi μ) := by
          rw [integral_const_mul, integral_add hf_int hexp.1]
      _ ≤ (2 : ℝ) ^ (k - 1) * (∫ x, ‖f x‖ ^ k ∂Measure.pi μ +
            ∫ x, ‖f x‖ ^ k ∂Measure.pi μ) :=
          mul_le_mul_of_nonneg_left (by linarith [hexp.2]) (by positivity)
      _ = (2 : ℝ) ^ k * ∫ x, ‖f x‖ ^ k ∂Measure.pi μ := by
          have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
          rw [h2k]; ring
  exact ⟨hfluct_int, hle⟩

/-- **Orthogonality of `Q_i`**: if `g` does not depend on row/column `i`, then `∫ g * Q_i f = 0`. -/
theorem integral_mul_rowColFluct_eq_zero {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] {i : Fin N} {g f : (UpperIdx N → ℂ) → ℂ}
    (hg_ind : IndepOfRowCol i g)
    (hgf_int : Integrable (fun x ↦ g x * f x) (Measure.pi μ))
    (hgEf_int : Integrable (fun x ↦ g x * rowColExp μ i f x) (Measure.pi μ)) :
    ∫ x, g x * rowColFluct μ i f x ∂Measure.pi μ = 0 := by
  have hmpe := measurePreserving_rowColEquiv μ i
  have hsub : (fun x ↦ g x * rowColFluct μ i f x) =
      fun x ↦ g x * f x - g x * rowColExp μ i f x := funext fun x ↦ by
    rw [rowColFluct_def, mul_sub]
  rw [hsub, integral_sub hgf_int hgEf_int]
  suffices h : ∫ x, g x * rowColExp μ i f x ∂Measure.pi μ = ∫ x, g x * f x ∂Measure.pi μ by
    rw [h, sub_self]
  let F (u : ({p : UpperIdx N // rowColPred i p} → ℂ) ×
      ({p : UpperIdx N // ¬ rowColPred i p} → ℂ)) : ℂ :=
    g ((rowColEquiv N i).symm u) * f ((rowColEquiv N i).symm u)
  let G (u : ({p : UpperIdx N // rowColPred i p} → ℂ) ×
      ({p : UpperIdx N // ¬ rowColPred i p} → ℂ)) : ℂ :=
    g ((rowColEquiv N i).symm u) *
      (∫ w', f ((rowColEquiv N i).symm (w', u.2)) ∂rowColInMeasure μ i)
  have hF_int : Integrable F ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
    (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mp
      (by simpa [F, Function.comp_def] using hgf_int)
  have hG_int : Integrable G ((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) :=
    (hmpe.integrable_comp_emb (rowColEquiv N i).measurableEmbedding).mp
      (by
        convert hgEf_int using 1
        ext x; simp [G, rowColExp_def])
  have hlhs : ∫ x, g x * rowColExp μ i f x ∂Measure.pi μ =
      ∫ u, G u ∂((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) := by
    have heq : (fun x ↦ g x * rowColExp μ i f x) = fun x ↦ G (rowColEquiv N i x) :=
      funext fun x ↦ by simp [G, rowColExp_def]
    rw [heq, hmpe.integral_comp' G]
  have hrhs : ∫ x, g x * f x ∂Measure.pi μ =
      ∫ u, F u ∂((rowColInMeasure μ i).prod (rowColOutMeasure μ i)) := by
    have heq : (fun x ↦ g x * f x) = fun x ↦ F (rowColEquiv N i x) :=
      funext fun x ↦ by simp [F]
    rw [heq, hmpe.integral_comp' F]
  rw [hlhs, hrhs, integral_prod_symm G hG_int, integral_prod_symm F hF_int]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hg_const (w w' : {p : UpperIdx N // rowColPred i p} → ℂ) :
      g ((rowColEquiv N i).symm (w, y)) = g ((rowColEquiv N i).symm (w', y)) :=
    hg_ind _ _ fun p hp ↦ by
      rw [rowColEquiv_symm_apply_of_not_pred i w y p hp,
        rowColEquiv_symm_apply_of_not_pred i w' y p hp]
  let w0 : {p : UpperIdx N // rowColPred i p} → ℂ := fun _ ↦ 0
  have hG_eq : (fun w ↦ G (w, y)) =
      fun _ ↦ g ((rowColEquiv N i).symm (w0, y)) *
        ∫ w', f ((rowColEquiv N i).symm (w', y)) ∂rowColInMeasure μ i :=
    funext fun w ↦ by simp only [G, hg_const w w0]
  have hF_eq : (fun w ↦ F (w, y)) =
      fun w ↦ g ((rowColEquiv N i).symm (w0, y)) * f ((rowColEquiv N i).symm (w, y)) :=
    funext fun w ↦ by simp only [F, hg_const w w0]
  rw [hG_eq, hF_eq, integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Right-hand orthogonality of `Q_i`: if `g` does not depend on row/column `i`,
then `∫ Q_i f * g = 0`. -/
theorem integral_rowColFluct_mul_eq_zero {μ : UpperIdx N → Measure ℂ}
    [∀ p, IsProbabilityMeasure (μ p)] {i : Fin N} {f g : (UpperIdx N → ℂ) → ℂ}
    (hg_ind : IndepOfRowCol i g)
    (hfg_int : Integrable (fun x ↦ f x * g x) (Measure.pi μ))
    (hEfg_int : Integrable (fun x ↦ rowColExp μ i f x * g x) (Measure.pi μ)) :
    ∫ x, rowColFluct μ i f x * g x ∂Measure.pi μ = 0 := by
  simpa only [mul_comm] using integral_mul_rowColFluct_eq_zero hg_ind
    (by simpa only [mul_comm] using hfg_int) (by simpa only [mul_comm] using hEfg_int)

end RowColDecomposition

/-! ### Unconditional measurability of minor resolvent entries -/

section MinorMeasurability

variable {N : ℕ}

private lemma measurable_matrix_det {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {M : α → Matrix m m ℂ} (hM : ∀ i j, Measurable fun x ↦ M x i j) :
    Measurable (fun x ↦ (M x).det) := by
  have heq : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℂ) * ∏ i : m, M x (σ i) i :=
    funext fun x ↦ by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hM (σ i) i)

private lemma measurable_matrix_inv_apply {α m : Type*} [MeasurableSpace α] [Fintype m]
    [DecidableEq m] {M : α → Matrix m m ℂ} (hM : ∀ i j, Measurable fun x ↦ M x i j) (a b : m) :
    Measurable (fun x ↦ (M x)⁻¹ a b) := by
  have hadj : Measurable (fun x ↦ (M x).adjugate a b) := by
    have heq : (fun x ↦ (M x).adjugate a b) =
        fun x ↦ ((M x).updateRow b (Pi.single a 1)).det :=
      funext fun x ↦ Matrix.adjugate_apply (M x) a b
    rw [heq]
    refine measurable_matrix_det fun i j ↦ ?_
    by_cases hib : i = b
    · subst hib
      simpa only [Matrix.updateRow_self] using measurable_const
    · simpa only [Matrix.updateRow_ne hib] using hM i j
  have heq : (fun x ↦ (M x)⁻¹ a b) = fun x ↦ ((M x).det)⁻¹ * (M x).adjugate a b :=
    funext fun x ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact ((measurable_matrix_det hM).inv).mul hadj

/-- Every `T`-minor resolvent entry `x ↦ minorResEntry (hermOfUpper x) z T a b` is measurable. -/
theorem measurable_minorResEntry_hermOfUpper (z : ℂ) (T : Finset (Fin N)) (a b : Fin N) :
    Measurable (fun x : UpperIdx N → ℂ ↦ minorResEntry (hermOfUpper x) z T a b) := by
  by_cases h : a ∉ T ∧ b ∉ T
  · have heq : (fun x : UpperIdx N → ℂ ↦ minorResEntry (hermOfUpper x) z T a b) =
        fun x ↦ (minorMatrix (hermOfUpper x) T - z • 1)⁻¹ ⟨a, h.1⟩ ⟨b, h.2⟩ :=
      funext fun x ↦ by rw [minorResEntry_of_notMem _ _ _ h.1 h.2, minorRes_def]
    rw [heq]
    refine measurable_matrix_inv_apply (m := {y : Fin N // y ∉ T}) (fun u v ↦ ?_) ⟨a, h.1⟩ ⟨b, h.2⟩
    have hsub : (fun x : UpperIdx N → ℂ ↦ (minorMatrix (hermOfUpper x) T - z • 1) u v) =
        fun x ↦ hermOfUpper x u.val v.val - z * (1 : Matrix {y : Fin N // y ∉ T} _ ℂ) u v :=
      funext fun x ↦ by simp [minorMatrix_apply]
    rw [hsub]
    exact (measurable_hermOfUpper_apply u.val v.val).sub measurable_const
  · have heq : (fun x : UpperIdx N → ℂ ↦ minorResEntry (hermOfUpper x) z T a b) = fun _ ↦ 0 :=
      funext fun x ↦ by simp [minorResEntry_def, h]
    rw [heq]; exact measurable_const

end MinorMeasurability

end ProbabilityTheory
