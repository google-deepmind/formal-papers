module

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Data.Matrix.PEquiv
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Haar Probability Twirling, Unitary Designs, and the Roy--Scott Cardinality Bound

Normalized Haar probability twirling on finite-dimensional complex unitary groups
`Matrix.unitaryGroup d ℂ`, finite empirical twirling channels, unitary `k`-designs and `1`-designs,
Schur's unitary commutant characterization, first-moment Haar depolarization, and the Roy--Scott
operator-frame expansion and sharp cardinality bound `|d| ^ 2 ≤ |S|`.

## Main declarations
* `Matrix.haarTwirl`, `Matrix.haarTensorTwirl`: first-order and `k`-fold Bochner twirling against
  `TauCeti.haarProb (Matrix.unitaryGroup d ℂ)`.
* `Matrix.empiricalTwirl`, `Matrix.empiricalTensorTwirl`: uniform empirical first-order and `k`-fold
  twirling over a finite matrix ensemble `S : Finset (Matrix d d ℂ)`.
* `Matrix.IsUnitaryDesign`, `Matrix.IsUnitaryOneDesign`, `Matrix.isUnitaryDesign_one_iff`: finite
  unitary `k`-designs and direct `1`-designs, together with their `k = 1` equivalence.
* `Matrix.commute_forall_unitaryGroup_iff`, `Matrix.haarTwirl_eq_trace_smul_one`,
  `Matrix.isUnitaryOneDesign_iff_depolarizing`: Schur's unitary commutant lemma, exact first-moment
  depolarization `(O.trace / |d|) • 1`, and algebraic `1`-design characterization.
* `Matrix.empiricalTwirl_entry_of_depolarizing`,
  `Matrix.eq_sum_trace_conjTranspose_mul_smul_of_depolarizing`,
  `Matrix.span_eq_top_of_depolarizing`,
  `Matrix.eq_sum_trace_conjTranspose_mul_smul_of_isUnitaryOneDesign`,
  `Matrix.span_eq_top_of_isUnitaryOneDesign`, `Matrix.card_sq_le_card_of_isUnitaryOneDesign`,
  `Matrix.card_eq_card_sq_iff_linearIndependent_of_isUnitaryOneDesign`,
  `Matrix.not_isUnitaryOneDesign_singleton_one_fin_two`: Roy--Scott operator-frame reconstruction,
  spanning, sharp minimum design cardinality `|d| ^ 2 ≤ |S|`, equality iff `ℂ`-linear independence,
  and two-level singleton non-example.

## References

* Keiya Ichikawa, Kenji Yasunaga, *Lower Bounds on Pauli Manipulation Detection Codes*,
  arXiv:2504.00357 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Haar twirling operators, empirical twirls, and finite unitary designs -/

section EmpiricalTwirl

variable {d : Type*} [Fintype d]

/-- Uniform first-order empirical twirl `(S.card : ℂ)⁻¹ • ∑ V ∈ S, V * O * Vᴴ` of a matrix
`O : Matrix d d ℂ` over a finite ensemble `S : Finset (Matrix d d ℂ)`, taking the value `0` when
`S = ∅` via `0⁻¹ = 0`. -/
def empiricalTwirl (S : Finset (Matrix d d ℂ)) (O : Matrix d d ℂ) : Matrix d d ℂ :=
  (S.card : ℂ)⁻¹ • ∑ V ∈ S, V * O * Vᴴ

/-- Definitional expansion of `Matrix.empiricalTwirl`. -/
theorem empiricalTwirl_def (S : Finset (Matrix d d ℂ)) (O : Matrix d d ℂ) :
    empiricalTwirl S O = (S.card : ℂ)⁻¹ • ∑ V ∈ S, V * O * Vᴴ := by rfl

/-- First-order empirical twirl over the empty ensemble is `0`. -/
@[simp, grind =]
theorem empiricalTwirl_empty (O : Matrix d d ℂ) :
    empiricalTwirl (∅ : Finset (Matrix d d ℂ)) O = 0 := by
  simp [empiricalTwirl_def]

/-- First-order empirical twirl of the zero matrix is `0`. -/
@[simp]
theorem empiricalTwirl_zero (S : Finset (Matrix d d ℂ)) :
    empiricalTwirl S (0 : Matrix d d ℂ) = 0 := by
  simp [empiricalTwirl_def]

/-- First-order empirical twirling is additive in the input matrix `O`. -/
theorem empiricalTwirl_add (S : Finset (Matrix d d ℂ)) (O₁ O₂ : Matrix d d ℂ) :
    empiricalTwirl S (O₁ + O₂) = empiricalTwirl S O₁ + empiricalTwirl S O₂ := by
  simp only [empiricalTwirl_def, mul_add, add_mul, Finset.sum_add_distrib, smul_add]

/-- First-order empirical twirling is `ℂ`-homogeneous in the input matrix `O`. -/
theorem empiricalTwirl_smul (S : Finset (Matrix d d ℂ)) (c : ℂ) (O : Matrix d d ℂ) :
    empiricalTwirl S (c • O) = c • empiricalTwirl S O := by
  rw [empiricalTwirl_def, empiricalTwirl_def]
  simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- First-order empirical twirling commutes with conjugate transposition. -/
@[simp]
theorem empiricalTwirl_conjTranspose (S : Finset (Matrix d d ℂ)) (O : Matrix d d ℂ) :
    (empiricalTwirl S O)ᴴ = empiricalTwirl S Oᴴ := by
  simp only [empiricalTwirl_def, conjTranspose_smul, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 1
  simp [star_inv₀]

/-- Uniform `k`-fold empirical twirl of `O : Matrix (Fin k → d) (Fin k → d) ℂ` over a finite
ensemble `S : Finset (Matrix d d ℂ)` via `k`-fold Kronecker powers `piKronecker (fun _ ↦ V)`. -/
def empiricalTensorTwirl (S : Finset (Matrix d d ℂ)) (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  (S.card : ℂ)⁻¹ • ∑ V ∈ S,
    piKronecker (fun _ : Fin k ↦ V) * O * (piKronecker (fun _ : Fin k ↦ V))ᴴ

/-- Definitional expansion of `Matrix.empiricalTensorTwirl`. -/
theorem empiricalTensorTwirl_def (S : Finset (Matrix d d ℂ)) (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    empiricalTensorTwirl S k O =
      (S.card : ℂ)⁻¹ • ∑ V ∈ S,
        piKronecker (fun _ : Fin k ↦ V) * O * (piKronecker (fun _ : Fin k ↦ V))ᴴ := by rfl

/-- `k`-fold empirical twirl over the empty ensemble is `0`. -/
@[simp, grind =]
theorem empiricalTensorTwirl_empty (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    empiricalTensorTwirl (∅ : Finset (Matrix d d ℂ)) k O = 0 := by
  simp [empiricalTensorTwirl_def]

end EmpiricalTwirl

section EmpiricalTwirlUnitary

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Over a nonempty finite subset `S` of the unitary group `Matrix.unitaryGroup d ℂ`, the empirical
twirl preserves matrix trace. -/
theorem trace_empiricalTwirl_of_unitary {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) (O : Matrix d d ℂ) :
    (empiricalTwirl S O).trace = O.trace := by
  rw [empiricalTwirl_def, trace_smul, trace_sum]
  have hterm : ∀ V ∈ S, (V * O * Vᴴ).trace = O.trace := fun V hV ↦ by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem (hU V hV), Matrix.one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hS.card_ne_zero)]

/-- Over a nonempty finite subset `S` of `Matrix.unitaryGroup d ℂ`, the empirical twirl fixes the
identity matrix `1`. -/
theorem empiricalTwirl_one_of_unitary {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) :
    empiricalTwirl S (1 : Matrix d d ℂ) = 1 := by
  rw [empiricalTwirl_def]
  have hterm : ∀ V ∈ S, V * (1 : Matrix d d ℂ) * Vᴴ = 1 := fun V hV ↦ by
    rw [Matrix.mul_one, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hU V hV)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hS.card_ne_zero)]

/-- First-order Haar twirl `∫ U, U * O * Uᴴ ∂haarProb (unitaryGroup d ℂ)` of `O : Matrix d d ℂ`
against the normalized Haar probability measure on `Matrix.unitaryGroup d ℂ`. -/
def haarTwirl (O : Matrix d d ℂ) : Matrix d d ℂ :=
  ∫ U : Matrix.unitaryGroup d ℂ,
    (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)

/-- Definitional expansion of `Matrix.haarTwirl`. -/
theorem haarTwirl_def (O : Matrix d d ℂ) :
    haarTwirl O =
      ∫ U : Matrix.unitaryGroup d ℂ,
        (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by rfl

/-- `k`-fold Haar twirl of `O : Matrix (Fin k → d) (Fin k → d) ℂ` obtained by integrating
conjugation by `piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))` against normalized Haar
probability measure on `Matrix.unitaryGroup d ℂ`. -/
def haarTensorTwirl (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix (Fin k → d) (Fin k → d) ℂ :=
  ∫ U : Matrix.unitaryGroup d ℂ,
    piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
      (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)

/-- Definitional expansion of `Matrix.haarTensorTwirl`. -/
theorem haarTensorTwirl_def (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirl k O =
      ∫ U : Matrix.unitaryGroup d ℂ,
        piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by rfl

/-- A finite subset `S : Finset (Matrix d d ℂ)` is a *unitary `k`-design* if `S` is nonempty,
every element of `S` belongs to `Matrix.unitaryGroup d ℂ`, and the `k`-fold empirical twirl over
`S` agrees with the `k`-fold Haar twirl on all `O : Matrix (Fin k → d) (Fin k → d) ℂ`. -/
def IsUnitaryDesign (k : ℕ) (S : Finset (Matrix d d ℂ)) : Prop :=
  S.Nonempty ∧ (∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) ∧
    ∀ O : Matrix (Fin k → d) (Fin k → d) ℂ, empiricalTensorTwirl S k O = haarTensorTwirl k O

/-- Definitional expansion of `Matrix.IsUnitaryDesign`. -/
theorem isUnitaryDesign_def (k : ℕ) (S : Finset (Matrix d d ℂ)) :
    IsUnitaryDesign k S ↔
      S.Nonempty ∧ (∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) ∧
        ∀ O : Matrix (Fin k → d) (Fin k → d) ℂ,
          empiricalTensorTwirl S k O = haarTensorTwirl k O := by rfl

/-- A finite subset `S : Finset (Matrix d d ℂ)` is a *unitary `1`-design* (in direct form on
`Matrix d d ℂ`) if `S` is nonempty, `S ⊆ Matrix.unitaryGroup d ℂ`, and `empiricalTwirl S O =
haarTwirl O` for every `O : Matrix d d ℂ`. -/
def IsUnitaryOneDesign (S : Finset (Matrix d d ℂ)) : Prop :=
  S.Nonempty ∧ (∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) ∧
    ∀ O : Matrix d d ℂ, empiricalTwirl S O = haarTwirl O

/-- Definitional expansion of `Matrix.IsUnitaryOneDesign`. -/
theorem isUnitaryOneDesign_def (S : Finset (Matrix d d ℂ)) :
    IsUnitaryOneDesign S ↔
      S.Nonempty ∧ (∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) ∧
        ∀ O : Matrix d d ℂ, empiricalTwirl S O = haarTwirl O := by rfl

end EmpiricalTwirlUnitary

/-! ### 2. Translation invariance and structural properties of Haar twirling -/

section HaarInvariance

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Normalized Haar probability measure on `Matrix.unitaryGroup d ℂ` assigns mass `1` to `univ`. -/
theorem haarProb_unitaryGroup_univ :
    TauCeti.haarProb (Matrix.unitaryGroup d ℂ) Set.univ = 1 :=
  measure_univ

/-- Right-translation invariance of the Bochner integral against `TauCeti.haarProb` on
`Matrix.unitaryGroup d ℂ`. -/
theorem integral_unitaryGroup_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup d ℂ → E) (V : Matrix.unitaryGroup d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ, f (U * V) ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ∫ U : Matrix.unitaryGroup d ℂ, f U ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) :=
  integral_mul_right_eq_self f V

/-- Left-translation invariance of the Bochner integral against `TauCeti.haarProb` on
`Matrix.unitaryGroup d ℂ`. -/
theorem integral_unitaryGroup_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup d ℂ → E) (V : Matrix.unitaryGroup d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ, f (V * U) ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ∫ U : Matrix.unitaryGroup d ℂ, f U ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) :=
  integral_mul_left_eq_self f V

/-- Inversion invariance of the Bochner integral against `TauCeti.haarProb` on
`Matrix.unitaryGroup d ℂ`. -/
theorem integral_unitaryGroup_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup d ℂ → E) :
    (∫ U : Matrix.unitaryGroup d ℂ, f U⁻¹ ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ∫ U : Matrix.unitaryGroup d ℂ, f U ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) :=
  integral_inv_eq_self f (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))

/-- Unitary conjugation `U ↦ U * O * Uᴴ` is continuous on `Matrix.unitaryGroup d ℂ`. -/
theorem continuous_unitaryGroup_conj (O : Matrix d d ℂ) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) :=
  (continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.matrix_conjTranspose

/-- Unitary conjugation `U ↦ U * O * Uᴴ` is Bochner-integrable against normalized Haar measure on
`Matrix.unitaryGroup d ℂ`. -/
theorem integrable_unitaryGroup_conj (O : Matrix d d ℂ) :
    Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ)
        (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
  TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ) ⟨_, continuous_unitaryGroup_conj O⟩

private lemma continuous_unitaryGroup_piKronecker (k : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))) := by
  refine continuous_matrix fun σ τ ↦ ?_
  simp only [piKronecker_apply]
  exact continuous_finsetProd _ fun r _ ↦ continuous_subtypeVal.matrix_elem (σ r) (τ r)

/-- `k`-fold unitary Kronecker conjugation is continuous on `Matrix.unitaryGroup d ℂ`. -/
theorem continuous_unitaryGroup_piKronecker_conj (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) :=
  ((continuous_unitaryGroup_piKronecker k).mul continuous_const).mul
    (continuous_unitaryGroup_piKronecker k).matrix_conjTranspose

/-- `k`-fold unitary Kronecker conjugation is Bochner-integrable against normalized Haar measure on
`Matrix.unitaryGroup d ℂ`. -/
theorem integrable_unitaryGroup_piKronecker_conj (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ)
          (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
  TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ)
    ⟨_, continuous_unitaryGroup_piKronecker_conj k O⟩

private def matrixApplyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun M N ↦ rfl
      map_smul' := fun c M ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact norm_apply_le_l2_opNorm M i j

private lemma integral_matrix_apply {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (i j : m) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  ((matrixApplyCLM i j).integral_comp_comm hf).symm

private def mulLeftRightCLM {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℂ] Matrix m m ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by simp [mul_add, add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖A‖ * ‖B‖) fun X ↦ by
      change ‖A * X * B‖ ≤ (‖A‖ * ‖B‖) * ‖X‖
      calc
        ‖A * X * B‖ ≤ ‖A * X‖ * ‖B‖ := l2_opNorm_mul (A * X) B
        _ ≤ (‖A‖ * ‖X‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul A X) (norm_nonneg B)
        _ = (‖A‖ * ‖B‖) * ‖X‖ := by ring

private lemma mul_integral_mul {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (A B : Matrix m m ℂ) :
    A * (∫ x, f x ∂μ) * B = ∫ x, A * f x * B ∂μ :=
  ((mulLeftRightCLM A B).integral_comp_comm hf).symm

private def conjTransposeCLM {m : Type*} [Fintype m] [DecidableEq m] :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ :=
  LinearMap.mkContinuous
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r X ↦ by simp }
    1 fun X ↦ by
      change ‖Xᴴ‖ ≤ 1 * ‖X‖
      rw [one_mul, l2_opNorm_conjTranspose]

private lemma conjTranspose_integral {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ)ᴴ = ∫ x, (f x)ᴴ ∂μ :=
  (conjTransposeCLM.integral_comp_comm hf).symm

private def traceMatrixCLM {m : Type*} [Fintype m] [DecidableEq m] :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous (traceLinearMap m ℂ ℂ) (Fintype.card m) norm_trace_le_card_mul_l2_opNorm

private lemma trace_integral {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).trace = ∫ x, (f x).trace ∂μ :=
  (traceMatrixCLM.integral_comp_comm hf).symm

/-- Conjugating `haarTwirl O` by any `V : Matrix.unitaryGroup d ℂ` leaves `haarTwirl O`
invariant. -/
theorem unitary_conj_haarTwirl (O : Matrix d d ℂ) (V : Matrix.unitaryGroup d ℂ) :
    (V : Matrix d d ℂ) * haarTwirl O * (V : Matrix d d ℂ)ᴴ = haarTwirl O := by
  rw [haarTwirl_def,
    mul_integral_mul (integrable_unitaryGroup_conj O) (V : Matrix d d ℂ) (V : Matrix d d ℂ)ᴴ]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      (V : Matrix d d ℂ) * ((U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) * (V : Matrix d d ℂ)ᴴ) =
      fun U : Matrix.unitaryGroup d ℂ ↦
        (((V * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) * O *
          ((V * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)ᴴ) := by
    funext U
    simp [Matrix.mul_assoc]
  rw [hfun]
  exact integral_unitaryGroup_mul_left
    (fun U : Matrix.unitaryGroup d ℂ ↦ (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) V

/-- For every matrix `O : Matrix d d ℂ`, `haarTwirl O` commutes with every unitary matrix
`V : Matrix.unitaryGroup d ℂ`. -/
theorem commute_haarTwirl_unitary (O : Matrix d d ℂ) (V : Matrix.unitaryGroup d ℂ) :
    haarTwirl O * (V : Matrix d d ℂ) = (V : Matrix d d ℂ) * haarTwirl O := by
  calc
    haarTwirl O * (V : Matrix d d ℂ)
      = ((V : Matrix d d ℂ) * haarTwirl O * (V : Matrix d d ℂ)ᴴ) * (V : Matrix d d ℂ) := by
          rw [unitary_conj_haarTwirl O V]
    _ = (V : Matrix d d ℂ) * haarTwirl O * ((V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ)) := by
          simp only [Matrix.mul_assoc]
    _ = (V : Matrix d d ℂ) * haarTwirl O := by
          rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem V.property, Matrix.mul_one]

/-- Conjugating `haarTensorTwirl k O` by the `k`-fold Kronecker power of any
`V : Matrix.unitaryGroup d ℂ` leaves `haarTensorTwirl k O` invariant. -/
theorem unitary_piKronecker_conj_haarTensorTwirl (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) (V : Matrix.unitaryGroup d ℂ) :
    piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) * haarTensorTwirl k O *
      (piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)))ᴴ = haarTensorTwirl k O := by
  let VK := piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ))
  rw [haarTensorTwirl_def,
    mul_integral_mul (integrable_unitaryGroup_piKronecker_conj k O) VK VKᴴ]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      VK * (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) * VKᴴ) =
      fun U : Matrix.unitaryGroup d ℂ ↦
        piKronecker (fun _ : Fin k ↦ ((V * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin k ↦ ((V * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)))ᴴ := by
    funext U
    simp only [VK, Submonoid.coe_mul, ← piKronecker_mul, piKronecker_conjTranspose,
      conjTranspose_mul, Matrix.mul_assoc]
  rw [hfun]
  exact integral_unitaryGroup_mul_left
    (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) V

/-- First-order Haar twirl of the zero matrix is `0`. -/
@[simp]
theorem haarTwirl_zero : haarTwirl (0 : Matrix d d ℂ) = 0 := by
  simp [haarTwirl_def]

/-- First-order Haar twirl fixes the identity matrix `1`. -/
@[simp]
theorem haarTwirl_one : haarTwirl (1 : Matrix d d ℂ) = 1 := by
  rw [haarTwirl_def]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      (U : Matrix d d ℂ) * (1 : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ) =
      fun _ : Matrix.unitaryGroup d ℂ ↦ (1 : Matrix d d ℂ) := by
    funext U
    rw [Matrix.mul_one, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.property]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- First-order Haar twirling is additive in `O`. -/
theorem haarTwirl_add (O₁ O₂ : Matrix d d ℂ) :
    haarTwirl (O₁ + O₂) = haarTwirl O₁ + haarTwirl O₂ := by
  simp only [haarTwirl_def, mul_add, add_mul]
  exact integral_add (integrable_unitaryGroup_conj O₁) (integrable_unitaryGroup_conj O₂)

/-- First-order Haar twirling is `ℂ`-homogeneous in `O`. -/
theorem haarTwirl_smul (c : ℂ) (O : Matrix d d ℂ) :
    haarTwirl (c • O) = c • haarTwirl O := by
  simp only [haarTwirl_def, mul_smul_comm, smul_mul_assoc, integral_smul]

/-- First-order Haar twirling commutes with conjugate transposition. -/
@[simp]
theorem haarTwirl_conjTranspose (O : Matrix d d ℂ) :
    (haarTwirl O)ᴴ = haarTwirl Oᴴ := by
  rw [haarTwirl_def, haarTwirl_def, conjTranspose_integral (integrable_unitaryGroup_conj O)]
  congr 1
  funext U
  simp [Matrix.mul_assoc]

/-- First-order Haar twirling preserves matrix trace. -/
@[simp]
theorem trace_haarTwirl (O : Matrix d d ℂ) :
    (haarTwirl O).trace = O.trace := by
  rw [haarTwirl_def, trace_integral (integrable_unitaryGroup_conj O)]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      ((U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ).trace) =
      fun _ : Matrix.unitaryGroup d ℂ ↦ O.trace := by
    funext U
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem U.property, Matrix.one_mul]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- First-order Haar twirling preserves Hermiticity. -/
theorem IsHermitian.haarTwirl {O : Matrix d d ℂ} (hO : O.IsHermitian) :
    (Matrix.haarTwirl O).IsHermitian := by
  rw [IsHermitian, haarTwirl_conjTranspose, hO.eq]

/-- First-order Haar twirling preserves positive semidefiniteness. -/
theorem PosSemidef.haarTwirl {O : Matrix d d ℂ} (hO : O.PosSemidef) :
    (Matrix.haarTwirl O).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hO.isHermitian.haarTwirl fun x ↦ ?_
  have hquad : star x ⬝ᵥ (Matrix.haarTwirl O *ᵥ x) =
      ∫ U : Matrix.unitaryGroup d ℂ,
        star x ⬝ᵥ (((U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) *ᵥ x)
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
    let qCLM : Matrix d d ℂ →L[ℂ] ℂ :=
      ∑ i : d, ∑ j : d, (star (x i) * x j) • matrixApplyCLM i j
    have hq_apply (M : Matrix d d ℂ) : qCLM M = star x ⬝ᵥ (M *ᵥ x) := by
      have heval (i j : d) : matrixApplyCLM i j M = M i j := rfl
      simp only [qCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, heval,
        smul_eq_mul, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hq_apply, haarTwirl_def, ← qCLM.integral_comp_comm (integrable_unitaryGroup_conj O)]
    congr 1
    funext U
    exact hq_apply _
  have hq_int : Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      star x ⬝ᵥ (((U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) *ᵥ x))
        (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) := by
    refine TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ) ⟨_, ?_⟩
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
      continuous_finsetSum _ fun j _ ↦
        ((continuous_unitaryGroup_conj O).matrix_elem i j).mul continuous_const
  have hpsd (U : Matrix.unitaryGroup d ℂ) :
      0 ≤ star x ⬝ᵥ (((U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) *ᵥ x) :=
    (hO.mul_mul_conjTranspose_same (U : Matrix d d ℂ)).dotProduct_mulVec_nonneg x
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hq_int]
    exact integral_nonneg fun U ↦ (Complex.nonneg_iff.mp (hpsd U)).1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hq_int]
    have him : (fun U : Matrix.unitaryGroup d ℂ ↦
        Complex.imCLM (star x ⬝ᵥ (((U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) *ᵥ x))) = 0 := by
      funext U
      exact ((Complex.nonneg_iff.mp (hpsd U)).2).symm
    rw [him, Pi.zero_def, integral_zero]

private lemma piKronecker_fin_one_conj {m : Type*} [Fintype m] (V : Matrix m m ℂ)
    (O : Matrix (Fin 1 → m) (Fin 1 → m) ℂ) :
    piKronecker (fun _ : Fin 1 ↦ V) * O * (piKronecker (fun _ : Fin 1 ↦ V))ᴴ =
      (V * O.submatrix (Equiv.funUnique (Fin 1) m).symm (Equiv.funUnique (Fin 1) m).symm *
        Vᴴ).submatrix (Equiv.funUnique (Fin 1) m) (Equiv.funUnique (Fin 1) m) := by
  let e := Equiv.funUnique (Fin 1) m
  have hpi : piKronecker (fun _ : Fin 1 ↦ V) = V.submatrix e e := by
    ext σ τ
    simp [piKronecker_apply, e, Equiv.funUnique]
  have hct : (V.submatrix e e)ᴴ = Vᴴ.submatrix e e := by ext σ τ; rfl
  have hO : O = (O.submatrix e.symm e.symm).submatrix e e := by
    ext σ τ; simp only [submatrix_apply, Equiv.symm_apply_apply]
  rw [hpi, hct]
  conv_lhs => rw [hO]
  rw [submatrix_mul_equiv _ _ _ e, submatrix_mul_equiv _ _ _ e]

/-- Under the canonical equivalence `Equiv.funUnique (Fin 1) d : (Fin 1 → d) ≃ d`, a finite
ensemble `S` is a unitary `k`-design for `k = 1` if and only if `S` is a unitary `1`-design on
`Matrix d d ℂ`. -/
theorem isUnitaryDesign_one_iff {S : Finset (Matrix d d ℂ)} :
    IsUnitaryDesign 1 S ↔ IsUnitaryOneDesign S := by
  let e := Equiv.funUnique (Fin 1) d
  have hemp (O : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) :
      empiricalTensorTwirl S 1 O =
        (empiricalTwirl S (O.submatrix e.symm e.symm)).submatrix e e := by
    rw [empiricalTensorTwirl_def, empiricalTwirl_def]
    ext σ τ
    simp only [piKronecker_fin_one_conj, submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, e]
  have hhaar (O : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) :
      haarTensorTwirl 1 O =
        (haarTwirl (O.submatrix e.symm e.symm)).submatrix e e := by
    rw [haarTensorTwirl_def, haarTwirl_def]
    ext σ τ
    rw [integral_matrix_apply (integrable_unitaryGroup_piKronecker_conj 1 O) σ τ, submatrix_apply,
      integral_matrix_apply (integrable_unitaryGroup_conj (O.submatrix e.symm e.symm)) (e σ) (e τ)]
    congr 1
    funext U
    have hU := piKronecker_fin_one_conj (U : Matrix d d ℂ) O
    have hU' : (piKronecker (fun _ : Fin 1 ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin 1 ↦ (U : Matrix d d ℂ)))ᴴ) σ τ =
        ((U : Matrix d d ℂ) * O.submatrix e.symm e.symm * (U : Matrix d d ℂ)ᴴ) (e σ) (e τ) := by
      rw [hU, submatrix_apply]
    exact hU'
  refine ⟨fun ⟨hne, hU, htw⟩ ↦ ⟨hne, hU, fun O₀ ↦ ?_⟩,
    fun ⟨hne, hU, htw⟩ ↦ ⟨hne, hU, fun O ↦ ?_⟩⟩
  · have h := htw (O₀.submatrix e e)
    rw [hemp, hhaar] at h
    have hsub : (O₀.submatrix e e).submatrix e.symm e.symm = O₀ := by
      ext i j; simp only [submatrix_apply, Equiv.apply_symm_apply]
    rw [hsub] at h
    exact submatrix_injective e.surjective e.surjective h
  · rw [hemp, hhaar, htw]

end HaarInvariance

/-! ### 3. Unitary commutant lemma and first-moment Haar depolarization -/

section FirstMoment

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma signDiag_mem_unitaryGroup (i : d) :
    (diagonal fun x : d ↦ if x = i then (-1 : ℂ) else 1) ∈ Matrix.unitaryGroup d ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hct : (diagonal fun x : d ↦ if x = i then (-1 : ℂ) else 1)ᴴ =
      diagonal fun x : d ↦ if x = i then (-1 : ℂ) else 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i <;> simp [hai]
    · simp [diagonal_apply_ne _ hab, diagonal_apply_ne _ (Ne.symm hab)]
  rw [hct, diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i <;> simp [hai]
  · simp [diagonal_apply_ne _ hab, one_apply_ne hab]

private lemma swapPerm_mem_unitaryGroup (i j : d) :
    ((Equiv.swap i j).toPEquiv.toMatrix : Matrix d d ℂ) ∈ Matrix.unitaryGroup d ℂ := by
  rw [mem_unitaryGroup_iff]
  have hstar : star ((Equiv.swap i j).toPEquiv.toMatrix : Matrix d d ℂ) =
      ((Equiv.swap i j).symm.toPEquiv.toMatrix : Matrix d d ℂ) := by
    rw [star_eq_conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
    ext a b
    simp [PEquiv.toMatrix_apply]
  rw [hstar, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
    Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

variable [Nonempty d]

/-- **Schur's unitary commutant lemma on `Matrix d d ℂ`:** over a nonempty finite index set `d`, a
matrix `A : Matrix d d ℂ` commutes with every `V : Matrix.unitaryGroup d ℂ` if and only if `A` is a
scalar multiple `c • 1` of the identity matrix. -/
theorem commute_forall_unitaryGroup_iff {A : Matrix d d ℂ} :
    (∀ V : Matrix.unitaryGroup d ℂ, (V : Matrix d d ℂ) * A = A * (V : Matrix d d ℂ)) ↔
      ∃ c : ℂ, A = c • 1 := by
  refine ⟨fun hA ↦ ?_, fun ⟨c, hc⟩ V ↦ by subst hc; simp⟩
  have hoff : ∀ i j : d, i ≠ j → A i j = 0 := fun i j hij ↦ by
    let D : Matrix.unitaryGroup d ℂ := ⟨_, signDiag_mem_unitaryGroup i⟩
    have hD : ((D : Matrix d d ℂ) * A) i j = (A * (D : Matrix d d ℂ)) i j := by rw [hA D]
    simp only [D, diagonal_mul, mul_diagonal, ↓reduceIte, neg_one_mul, hij.symm, mul_one] at hD
    have h2 : (2 : ℂ) * A i j = 0 := by linear_combination -hD
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hdiag : ∀ i j : d, A j j = A i i := fun i j ↦ by
    let P : Matrix.unitaryGroup d ℂ := ⟨_, swapPerm_mem_unitaryGroup i j⟩
    have hP : ((P : Matrix d d ℂ) * A) i j = (A * (P : Matrix d d ℂ)) i j := by rw [hA P]
    simpa only [P, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply,
      id_eq, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] using hP
  obtain ⟨i₀⟩ := ‹Nonempty d›
  refine ⟨A i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa [one_apply_eq] using hdiag i₀ i
  · simp [hoff i j hij, one_apply_ne hij]

/-- Every matrix `A : Matrix d d ℂ` on a nonempty finite index set `d` that commutes with all of
`Matrix.unitaryGroup d ℂ` equals `(A.trace / Fintype.card d) • 1`. -/
theorem eq_trace_div_card_smul_one_of_commute_unitaryGroup {A : Matrix d d ℂ}
    (hA : ∀ V : Matrix.unitaryGroup d ℂ, (V : Matrix d d ℂ) * A = A * (V : Matrix d d ℂ)) :
    A = (A.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by
  obtain ⟨c, rfl⟩ := commute_forall_unitaryGroup_iff.mp hA
  have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [trace_smul, trace_one, smul_eq_mul, mul_div_cancel_right₀ c hcard]

/-- **First-moment Haar depolarization formula:** over a nonempty finite index set `d`, the
first-order Haar twirl of any `O : Matrix d d ℂ` equals `(O.trace / Fintype.card d) • 1`. -/
theorem haarTwirl_eq_trace_smul_one (O : Matrix d d ℂ) :
    haarTwirl O = (O.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by
  rw [eq_trace_div_card_smul_one_of_commute_unitaryGroup
    fun V ↦ (commute_haarTwirl_unitary O V).symm, trace_haarTwirl]

/-- **Algebraic characterization of unitary `1`-designs:** over a nonempty finite index set `d`, a
finite ensemble `S : Finset (Matrix d d ℂ)` is a unitary `1`-design if and only if every `V ∈ S` is
unitary and `empiricalTwirl S` is the completely depolarizing channel
`O ↦ (O.trace / Fintype.card d) • 1`. -/
theorem isUnitaryOneDesign_iff_depolarizing {S : Finset (Matrix d d ℂ)} :
    IsUnitaryOneDesign S ↔
      (∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) ∧
        ∀ O : Matrix d d ℂ,
          empiricalTwirl S O = (O.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ) := by
  refine ⟨fun ⟨_, hU, htw⟩ ↦ ⟨hU, fun O ↦ by rw [htw O, haarTwirl_eq_trace_smul_one]⟩,
    fun ⟨hU, hdep⟩ ↦ ?_⟩
  have hne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    have h1 := hdep 1
    have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [empiricalTwirl_empty, trace_one, div_self hcard, one_smul] at h1
    obtain ⟨i₀⟩ := ‹Nonempty d›
    have h01 : (0 : Matrix d d ℂ) i₀ i₀ = (1 : Matrix d d ℂ) i₀ i₀ := by rw [h1]
    simp at h01
  exact ⟨hne, hU, fun O ↦ by rw [hdep O, haarTwirl_eq_trace_smul_one]⟩

end FirstMoment

/-! ### 4. Roy--Scott operator-frame reconstruction and minimum design size -/

section RoyScottNonempty

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Matrix-unit entry orthogonality identity for any finite ensemble `S : Finset (Matrix d d ℂ)`
whose empirical twirl equals the depolarizing channel `O ↦ (O.trace / Fintype.card d) • 1`. -/
theorem empiricalTwirl_entry_of_depolarizing {S : Finset (Matrix d d ℂ)}
    (h : ∀ O : Matrix d d ℂ, empiricalTwirl S O = (O.trace / (Fintype.card d : ℂ)) • 1)
    (i j k l : d) :
    (S.card : ℂ)⁻¹ * ∑ V ∈ S, V i j * star (V l k) =
      if j = k ∧ i = l then (Fintype.card d : ℂ)⁻¹ else 0 := by
  have hE : empiricalTwirl S (single j k (1 : ℂ)) i l =
      (((single j k (1 : ℂ)).trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)) i l := by
    rw [h]
  have hmul (V : Matrix d d ℂ) :
      (V * single j k (1 : ℂ) * Vᴴ) i l = V i j * star (V l k) := by
    simp only [Matrix.mul_apply, single_apply, conjTranspose_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [haj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro b _ hbk
      have h0 : ∑ a : d, V i a * (if j = a ∧ k = b then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [hbk.symm]
      rw [h0, zero_mul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have htr : (single j k (1 : ℂ)).trace = if j = k then 1 else 0 := by
    rw [trace, Finset.sum_eq_single j]
    · simp [single_apply, eq_comm]
    · intro x _ hxj; simp [hxj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [empiricalTwirl_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hE
  simp_rw [hmul] at hE
  rw [hE, htr, Matrix.smul_apply, smul_eq_mul]
  by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [hjk, hil, Matrix.one_apply, one_div]

variable [Nonempty d]

/-- **Roy--Scott operator-frame reconstruction:** over a nonempty finite index set `d`, if the
empirical twirl over `S : Finset (Matrix d d ℂ)` equals the completely depolarizing channel
`O ↦ (O.trace / Fintype.card d) • 1`, then every matrix `M : Matrix d d ℂ` expands as
`(|d| / |S|) • ∑ V ∈ S, (Vᴴ * M).trace • V`. -/
theorem eq_sum_trace_conjTranspose_mul_smul_of_depolarizing {S : Finset (Matrix d d ℂ)}
    (h : ∀ O : Matrix d d ℂ, empiricalTwirl S O = (O.trace / (Fintype.card d : ℂ)) • 1)
    (M : Matrix d d ℂ) :
    M = ((Fintype.card d : ℂ) / (S.card : ℂ)) • ∑ V ∈ S, (Vᴴ * M).trace • V := by
  have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hinv : (S.card : ℂ)⁻¹ * ∑ V ∈ S, (Vᴴ * M).trace * V i j =
      M i j * (Fintype.card d : ℂ)⁻¹ := by
    have hsum : (S.card : ℂ)⁻¹ * ∑ V ∈ S, (Vᴴ * M).trace * V i j =
        ∑ k : d, ∑ l : d, M l k * ((S.card : ℂ)⁻¹ * ∑ V ∈ S, V i j * star (V l k)) := by
      have htr (V : Matrix d d ℂ) :
          (Vᴴ * M).trace * V i j = ∑ k : d, ∑ l : d, M l k * (V i j * star (V l k)) := by
        simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      simp_rw [htr]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := S)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.mul_sum]
      ring
    rw [hsum]
    simp_rw [empiricalTwirl_entry_of_depolarizing h i j]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [hli.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro k _ hkj
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hkj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  calc
    M i j = (Fintype.card d : ℂ) * (M i j * (Fintype.card d : ℂ)⁻¹) := by
      rw [mul_comm (M i j), mul_inv_cancel_left₀ hcard]
    _ = (Fintype.card d : ℂ) * ((S.card : ℂ)⁻¹ * ∑ V ∈ S, (Vᴴ * M).trace * V i j) := by
      rw [hinv]
    _ = ((Fintype.card d : ℂ) / (S.card : ℂ)) * ∑ V ∈ S, (Vᴴ * M).trace * V i j := by
      rw [← mul_assoc, div_eq_mul_inv]

/-- Over a nonempty finite index set `d`, any finite ensemble `S : Finset (Matrix d d ℂ)` whose
empirical twirl equals the completely depolarizing channel `O ↦ (O.trace / Fintype.card d) • 1`
spans `Matrix d d ℂ` over `ℂ`. -/
theorem span_eq_top_of_depolarizing {S : Finset (Matrix d d ℂ)}
    (h : ∀ O : Matrix d d ℂ, empiricalTwirl S O = (O.trace / (Fintype.card d : ℂ)) • 1) :
    Submodule.span ℂ (S : Set (Matrix d d ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [eq_sum_trace_conjTranspose_mul_smul_of_depolarizing h M]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun V hV ↦ Submodule.smul_mem _ _ (Submodule.subset_span hV))

/-- **Roy--Scott operator-frame reconstruction for unitary `1`-designs:** if `S` is a unitary
`1`-design on a nonempty finite index set `d`, every matrix `M : Matrix d d ℂ` expands as
`(|d| / |S|) • ∑ V ∈ S, (Vᴴ * M).trace • V`. -/
theorem eq_sum_trace_conjTranspose_mul_smul_of_isUnitaryOneDesign {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) (M : Matrix d d ℂ) :
    M = ((Fintype.card d : ℂ) / (S.card : ℂ)) • ∑ V ∈ S, (Vᴴ * M).trace • V :=
  eq_sum_trace_conjTranspose_mul_smul_of_depolarizing
    (isUnitaryOneDesign_iff_depolarizing.mp hS).2 M

/-- Every unitary `1`-design on a nonempty finite index set `d` spans `Matrix d d ℂ` over `ℂ`. -/
theorem span_eq_top_of_isUnitaryOneDesign {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) :
    Submodule.span ℂ (S : Set (Matrix d d ℂ)) = ⊤ :=
  span_eq_top_of_depolarizing (isUnitaryOneDesign_iff_depolarizing.mp hS).2

end RoyScottNonempty

section RoyScottBound

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Roy--Scott cardinality bound for unitary `1`-designs:** for every finite index set `d`
(including `IsEmpty d`) and every unitary `1`-design `S : Finset (Matrix d d ℂ)`,
`Fintype.card d ^ 2 ≤ S.card`. -/
theorem card_sq_le_card_of_isUnitaryOneDesign {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryOneDesign S) :
    Fintype.card d ^ 2 ≤ S.card := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hle := finrank_span_le_card (R := ℂ) (S : Set (Matrix d d ℂ))
    rw [span_eq_top_of_isUnitaryOneDesign hS, finrank_top, Module.finrank_matrix,
      Module.finrank_self, mul_one, Finset.toFinset_coe, ← sq] at hle
    exact hle
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp [Fintype.card_eq_zero]

/-- **Roy--Scott cardinality bound for `k = 1` tensor designs:** every `IsUnitaryDesign 1 S`
satisfies `Fintype.card d ^ 2 ≤ S.card`. -/
theorem card_sq_le_card_of_isUnitaryDesign_one {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 1 S) :
    Fintype.card d ^ 2 ≤ S.card :=
  card_sq_le_card_of_isUnitaryOneDesign (isUnitaryDesign_one_iff.mp hS)

/-- Over a nonempty finite index set `d`, a unitary `1`-design `S` achieves the minimum cardinality
`S.card = Fintype.card d ^ 2` if and only if `S` is `ℂ`-linearly independent. -/
theorem card_eq_card_sq_iff_linearIndependent_of_isUnitaryOneDesign [Nonempty d]
    {S : Finset (Matrix d d ℂ)} (hS : IsUnitaryOneDesign S) :
    S.card = Fintype.card d ^ 2 ↔ LinearIndependent ℂ ((↑) : S → Matrix d d ℂ) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, Subtype.range_coe,
    Set.finrank, span_eq_top_of_isUnitaryOneDesign hS, finrank_top, Module.finrank_matrix,
    Module.finrank_self, mul_one, ← sq]

/-- On two-level systems `Fin 2`, the singleton unitary ensemble `{1}` is not a unitary
`1`-design. -/
theorem not_isUnitaryOneDesign_singleton_one_fin_two :
    ¬ IsUnitaryOneDesign ({(1 : Matrix (Fin 2) (Fin 2) ℂ)} : Finset (Matrix (Fin 2) (Fin 2) ℂ)) :=
  fun h ↦ by
    have hcard := card_sq_le_card_of_isUnitaryOneDesign h
    norm_num at hcard

end RoyScottBound

end Matrix
