module

public import PaperLib.Geometry.BlaschkePetkantschin.RelativeGrassmannian
public import PaperLib.Geometry.BlaschkePetkantschin.SpecialFunctions
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Tuple Parallelepiped Volume and the Classical Blaschke–Petkantschin Formula

This module develops the Gram parallelepiped volume `EuclideanSpace.tupleGramVol`, the sphere
constants `EuclideanSpace.bpSphereConst`, Borel measurability of Grassmannian tuple slice
integrals, and the classical tuple Blaschke–Petkantschin formula in `lintegral` and `integral`
forms.

## Main declarations

- `EuclideanSpace.tupleGramVol`, `EuclideanSpace.tupleGramVol_linearCombination`,
  `EuclideanSpace.tupleGramVol_eq_abs_det`, `EuclideanSpace.tupleGramVol_pos_iff_linearIndependent`,
  `EuclideanSpace.tupleGramVol_snoc`, `EuclideanSpace.volume_setOf_tupleGramVol_eq_zero`,
  `EuclideanSpace.ae_linearIndependent_volume`
- `EuclideanSpace.bpSphereConst`, `EuclideanSpace.bpSphereConst_pos`,
  `EuclideanSpace.bpSphereConst_pred_self`, `EuclideanSpace.bpSphereConst_pred_mul_div`
- `EuclideanSpace.measurable_lintegral_grassmannian_slice`,
  `EuclideanSpace.lintegral_tuple_blaschke_petkantschin`,
  `EuclideanSpace.integral_tuple_blaschke_petkantschin`,
  `EuclideanSpace.integral_real_tuple_blaschke_petkantschin`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace EuclideanSpace

/-! ### 1. Tuple Parallelepiped Gram Volume `tupleGramVol` -/

section TupleGramVol
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}
/-- The $m$-dimensional parallelepiped Gram volume $\sqrt{\det(\langle x_i, x_j \rangle)}$. -/
def tupleGramVol (x : Fin m → E) : ℝ := Real.sqrt (Matrix.of fun i j : Fin m ↦ ⟪x i, x j⟫_ℝ).det

/-- Definitional unfolding of `EuclideanSpace.tupleGramVol`. -/
theorem tupleGramVol_def (x : Fin m → E) :
    tupleGramVol x = Real.sqrt (Matrix.of fun i j : Fin m ↦ ⟪x i, x j⟫_ℝ).det := by rfl

/-- Identification of `tupleGramVol` with `Real.sqrt (Matrix.gram ℝ x).det`. -/
theorem tupleGramVol_eq_sqrt_det_gram (x : Fin m → E) :
    tupleGramVol x = Real.sqrt (Matrix.gram ℝ x).det := by rfl

/-- `tupleGramVol x` is nonnegative for every tuple `x : Fin m → E`. -/
theorem tupleGramVol_nonneg (x : Fin m → E) : 0 ≤ tupleGramVol x := Real.sqrt_nonneg _

/-- Squaring `tupleGramVol x` recovers the Gram determinant. -/
theorem tupleGramVol_sq (x : Fin m → E) :
    tupleGramVol x ^ 2 = (Matrix.of fun i j : Fin m ↦ ⟪x i, x j⟫_ℝ).det :=
  Real.sq_sqrt (Matrix.posSemidef_gram ℝ x).det_nonneg

/-- At `m = 0`, the empty tuple has Gram volume `1`. -/
@[simp, grind =] theorem tupleGramVol_zero (x : Fin 0 → E) : tupleGramVol x = 1 := by
  simp [tupleGramVol]

/-- At `m = 1`, `tupleGramVol x` equals `‖x 0‖`. -/
@[simp, grind =] theorem tupleGramVol_one (x : Fin 1 → E) : tupleGramVol x = ‖x 0‖ := by
  rw [tupleGramVol_def, Matrix.det_fin_one, Matrix.of_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg (x 0))]

/-- `tupleGramVol` is continuous on `Fin m → E`. -/
@[continuity, fun_prop]
theorem continuous_tupleGramVol : Continuous (tupleGramVol : (Fin m → E) → ℝ) :=
  Real.continuous_sqrt.comp <| Continuous.matrix_det <| continuous_matrix fun i j ↦
    Continuous.inner (continuous_apply i) (continuous_apply j)

/-- `tupleGramVol` is Borel measurable on `Fin m → E` whenever `E` is second-countable. -/
@[fun_prop] theorem measurable_tupleGramVol [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] : Measurable (tupleGramVol : (Fin m → E) → ℝ) :=
  continuous_tupleGramVol.measurable

/-- Linear isometries preserve `tupleGramVol`. -/
@[simp, grind =] theorem tupleGramVol_comp_linearIsometry (φ : E →ₗᵢ[ℝ] F) (x : Fin m → E) :
    tupleGramVol (φ ∘ x) = tupleGramVol x := by simp [tupleGramVol_def]

/-- `tupleGramVol` is intrinsic to any linear subspace `K : Submodule ℝ E`. -/
@[simp] theorem tupleGramVol_coe_submodule (K : Submodule ℝ E) (y : Fin m → K) :
    tupleGramVol (fun i ↦ (y i : E)) = tupleGramVol y :=
  tupleGramVol_comp_linearIsometry K.subtypeₗᵢ y

/-- Reindexing along `σ : Fin m₁ ≃ Fin m₂` preserves `tupleGramVol`. -/
theorem tupleGramVol_reindex {m₁ m₂ : ℕ} (σ : Fin m₁ ≃ Fin m₂) (x : Fin m₂ → E) :
    tupleGramVol (x ∘ σ) = tupleGramVol x := by
  rw [tupleGramVol_eq_sqrt_det_gram, tupleGramVol_eq_sqrt_det_gram]
  exact congrArg Real.sqrt (Matrix.det_submatrix_equiv_self σ (Matrix.gram ℝ x))

/-- Right-multiplying `u : Fin m → E` by `R : Matrix (Fin m) (Fin m) ℝ` scales by `|R.det|`. -/
theorem tupleGramVol_linearCombination (R : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → E) :
    tupleGramVol (fun j ↦ ∑ i : Fin m, R i j • u i) = |R.det| * tupleGramVol u := by
  have hgram : Matrix.gram ℝ (fun j ↦ ∑ i : Fin m, R i j • u i) = Rᵀ * Matrix.gram ℝ u * R := by
    ext; simp only [Matrix.gram_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [tupleGramVol_eq_sqrt_det_gram, tupleGramVol_eq_sqrt_det_gram, hgram, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

/-- On `EuclideanSpace ℝ (Fin m)`, `tupleGramVol x` equals the absolute coordinate determinant. -/
theorem tupleGramVol_eq_abs_det (x : Fin m → EuclideanSpace ℝ (Fin m)) :
    tupleGramVol x = |(Matrix.of fun i j : Fin m ↦ (x j).ofLp i).det| := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ; let R := Matrix.of fun i j ↦ (x j).ofLp i
  have hx : x = fun j ↦ ∑ i : Fin m, R i j • b i :=
    funext fun j ↦ by simpa [R, b] using (b.sum_repr (x j)).symm
  have hb : tupleGramVol b = 1 := by
    rw [tupleGramVol_eq_sqrt_det_gram, Matrix.gram_eq_one_iff_orthonormal.mpr b.orthonormal,
      Matrix.det_one, Real.sqrt_one]
  conv_lhs => rw [hx]
  rw [tupleGramVol_linearCombination, hb, mul_one]

/-- `tupleGramVol x` is strictly positive if and only if `x` is linearly independent over `ℝ`. -/
theorem tupleGramVol_pos_iff_linearIndependent (x : Fin m → E) :
    0 < tupleGramVol x ↔ LinearIndependent ℝ x := by
  rw [tupleGramVol_eq_sqrt_det_gram, Real.sqrt_pos,
    lt_iff_le_and_ne.trans (and_iff_right (Matrix.posSemidef_gram ℝ x).det_nonneg), ne_comm,
    Matrix.det_gram_ne_zero_iff_linearIndependent]

/-- `tupleGramVol x` vanishes if and only if `x` is linearly dependent over `ℝ`. -/
theorem tupleGramVol_eq_zero_iff (x : Fin m → E) :
    tupleGramVol x = 0 ↔ ¬ LinearIndependent ℝ x := by
  rw [← tupleGramVol_pos_iff_linearIndependent]
  exact ⟨fun h hp ↦ hp.ne' h, fun h ↦ le_antisymm (not_lt.mp h) (tupleGramVol_nonneg x)⟩
end TupleGramVol

section TupleGramVolSnocAndNull
private lemma measurable_snoc {α V : Type*} [MeasurableSpace α] [MeasurableSpace V] {k : ℕ}
    {g : α → Fin k → V} {h : α → V} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ V) (g a) (h a) :=
  Measurable.of_eval fun i ↦ i.lastCases (by simpa only [Fin.snoc_last] using hh) fun j ↦ by
    have hj : Measurable fun a : α ↦ g a j := (measurable_pi_apply j).comp hg
    simpa only [Fin.snoc_castSucc] using hj

private lemma lintegral_pi_snoc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (k : ℕ)
    {g : (Fin (k + 1) → V) → ℝ≥0∞} (hg : Measurable g) : ∫⁻ w : Fin (k + 1) → V, g w ∂volume =
      ∫⁻ x : Fin k → V, ∫⁻ v : V, g (Fin.snoc x v) ∂volume ∂volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ V) (Fin.last k)).symm
  have hmp : MeasurePreserving e ((volume : Measure V).prod (volume : Measure (Fin k → V)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ V) (Fin.last k)).symm
  have he : ∀ p : V × (Fin k → V), e p = Fin.snoc p.2 p.1 := fun p ↦ funext fun i ↦
    i.lastCases (by simp [e, MeasurableEquiv.piFinSuccAbove])
      fun _ ↦ by simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [← hmp.map_eq, lintegral_map hg e.measurable,
    lintegral_prod_symm (fun p ↦ g (e p)) (hg.comp e.measurable).aemeasurable]; simp_rw [he]

/-- Inductive height formula for `tupleGramVol` under `Fin.snoc`. -/
theorem tupleGramVol_snoc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (x : Fin m → E) (v : E) : tupleGramVol (Fin.snoc x v) =
      tupleGramVol x * ‖(Submodule.span ℝ (Set.range x))ᗮ.starProjection v‖ := by
  let H : Submodule ℝ E := Submodule.span ℝ (Set.range x); let z : E := Hᗮ.starProjection v
  have _ : FiniteDimensional ℝ H := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have hv_eq : H.starProjection v + z = v :=
    Submodule.starProjection_add_starProjection_orthogonal v
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (Submodule.starProjection_apply_mem H v)
  let w : Fin (m + 1) → E := Fin.snoc x z
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun a b ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
      (fun i ↦ Fin.lastCases (c i) (fun j ↦ if i = j then 1 else 0) b) a
  have hwR : Fin.snoc x v = fun b ↦ ∑ a : Fin (m + 1), R a b • w a := funext fun b ↦ by
    rw [Fin.sum_univ_castSucc]; refine b.lastCases ?_ fun _ ↦ ?_
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, w, R, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, one_smul, hc, hv_eq]
    · simp only [Fin.snoc_castSucc, w, R, Matrix.of_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last, zero_smul, add_zero, ite_smul, one_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  have hsign : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_succ_row R (Fin.last m), Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun _ _ ↦ by simp [R], zero_add,
      show R.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = 1 from
        Matrix.ext fun _ _ ↦ by simp [R, Fin.succAbove_last, Matrix.one_apply],
      Matrix.det_one, hsign]; simp [R]
  have hgram_w : (Matrix.gram ℝ w).det = ‖z‖ ^ 2 * (Matrix.gram ℝ x).det := by
    rw [Matrix.det_succ_column (Matrix.gram ℝ w) (Fin.last m), Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun i _ ↦ by
        have horth : ⟪x i, z⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (⟨i, rfl⟩ : x i ∈ Set.range x))
          (Submodule.starProjection_apply_mem Hᗮ v)
        simp [w, horth], zero_add]
    have hsub : (Matrix.gram ℝ w).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        Matrix.gram ℝ x := Matrix.ext fun _ _ ↦ by simp [w, Fin.succAbove_last]
    simp only [hsign, one_mul, Matrix.gram_apply, w, Fin.snoc_last, real_inner_self_eq_norm_sq,
      hsub]
  rw [hwR, tupleGramVol_linearCombination, hR_det, abs_one, one_mul, tupleGramVol_eq_sqrt_det_gram,
    tupleGramVol_eq_sqrt_det_gram, hgram_w, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg z), mul_comm]

/-- For `m ≤ Module.finrank ℝ E`, `{x : Fin m → E | tupleGramVol x = 0}` has `volume` zero. -/
theorem volume_setOf_tupleGramVol_eq_zero_of_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (hm : m ≤ Module.finrank ℝ E) :
    (volume : Measure (Fin m → E)) {x | tupleGramVol x = 0} = 0 := by
  classical
  induction m with
  | zero => simp
  | succ k ih =>
    let S : Set (Fin (k + 1) → E) := {y | tupleGramVol y = 0}
    have hS : MeasurableSet S := measurable_tupleGramVol (measurableSet_singleton 0)
    rw [← lintegral_indicator_one hS, lintegral_pi_snoc k (measurable_one.indicator hS)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr (ih (Nat.le_of_succ_le hm))] with x hx
    have hx' : tupleGramVol x ≠ 0 := hx; let H : Submodule ℝ E := Submodule.span ℝ (Set.range x)
    have hpre : (fun v : E ↦ Fin.snoc x v) ⁻¹' S = (H : Set E) := by
      ext v; simp only [mem_preimage, S, mem_ofPred_eq, tupleGramVol_snoc, mul_eq_zero, hx',
        false_or, norm_eq_zero]
      rw [eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal v), sub_eq_zero,
        eq_comm, Submodule.starProjection_eq_self_iff]; rfl
    have hm_H : MeasurableSet (H : Set E) :=
      hpre ▸ (measurable_snoc measurable_const measurable_id) hS
    simp_rw [show ∀ v : E, S.indicator (1 : (Fin (k + 1) → E) → ℝ≥0∞) (Fin.snoc x v) =
      ((fun v ↦ Fin.snoc x v) ⁻¹' S).indicator 1 v from fun _ ↦ rfl, hpre,
      lintegral_indicator_one hm_H]
    refine Measure.addHaar_submodule volume H fun htop ↦ ?_
    have hfin : Module.finrank ℝ H ≤ k := (finrank_span_le_card (Set.range x)).trans
      ((Set.toFinset_card (Set.range x)).trans_le
        ((Fintype.card_range_le x).trans_eq (Fintype.card_fin k)))
    rw [htop, finrank_top] at hfin; omega

/-- For `m ≤ Module.finrank ℝ E`, Lebesgue-a.e. `x : Fin m → E` is linearly independent. -/
theorem ae_linearIndependent_volume_of_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (hm : m ≤ Module.finrank ℝ E) : ∀ᵐ x : Fin m → E ∂volume, LinearIndependent ℝ x := by
  filter_upwards [compl_mem_ae_iff.mpr (volume_setOf_tupleGramVol_eq_zero_of_le_finrank hm)]
    with x hx using (tupleGramVol_eq_zero_iff x).not_left.mp hx

/-- For `m ≤ n`, `{x | tupleGramVol x = 0}` in `Fin m → EuclideanSpace ℝ (Fin n)` is null. -/
theorem volume_setOf_tupleGramVol_eq_zero {n m : ℕ} (hm : m ≤ n) :
    (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n))) {x | tupleGramVol x = 0} = 0 :=
  volume_setOf_tupleGramVol_eq_zero_of_le_finrank (by simpa [finrank_euclideanSpace_fin] using hm)

/-- For `m ≤ n`, Lebesgue-a.e. `m`-tuple in `Fin m → EuclideanSpace ℝ (Fin n)` is independent. -/
theorem ae_linearIndependent_volume {n m : ℕ} (hm : m ≤ n) :
    ∀ᵐ x : Fin m → EuclideanSpace ℝ (Fin n) ∂volume, LinearIndependent ℝ x :=
  ae_linearIndependent_volume_of_le_finrank (by simpa [finrank_euclideanSpace_fin] using hm)
end TupleGramVolSnocAndNull

/-! ### 2. Blaschke–Petkantschin Sphere-Product Constant `bpSphereConst` -/

section BpSphereConst
/-- The Blaschke–Petkantschin sphere-product constant. -/
def bpSphereConst (n m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, sphereArea (n - m + j + 1) / sphereArea (j + 1)

/-- Definitional unfolding of `EuclideanSpace.bpSphereConst`. -/
theorem bpSphereConst_def (n m : ℕ) : bpSphereConst n m =
    ∏ j ∈ Finset.range m, sphereArea (n - m + j + 1) / sphereArea (j + 1) := by rfl

/-- At `m = 0`, `bpSphereConst n 0 = 1`. -/
@[simp, grind =] theorem bpSphereConst_zero (n : ℕ) : bpSphereConst n 0 = 1 := by
  simp [bpSphereConst]

/-- At `m = n`, `bpSphereConst n n = 1` for every `n : ℕ`. -/
@[simp, grind =] theorem bpSphereConst_self (n : ℕ) : bpSphereConst n n = 1 := by
  rw [bpSphereConst_def, Nat.sub_self]
  exact Finset.prod_eq_one fun _ _ ↦ by
    rw [zero_add]; exact div_self (sphereArea_ne_zero (by omega))

/-- For `1 ≤ n`, `bpSphereConst n 1 = sphereArea n / 2`. -/
theorem bpSphereConst_one {n : ℕ} (hn : 1 ≤ n) : bpSphereConst n 1 = sphereArea n / 2 := by
  rw [bpSphereConst_def, Finset.prod_range_one, add_zero, Nat.sub_add_cancel hn, zero_add,
    sphereArea_one]

/-- `bpSphereConst n m` is strictly positive for all `n, m : ℕ`. -/
theorem bpSphereConst_pos (n m : ℕ) : 0 < bpSphereConst n m := Finset.prod_pos fun j _ ↦
  div_pos (sphereArea_pos (Nat.succ_pos _)) (sphereArea_pos (Nat.succ_pos j))

/-- `bpSphereConst n m` is nonnegative for all `n, m : ℕ`. -/
theorem bpSphereConst_nonneg (n m : ℕ) : 0 ≤ bpSphereConst n m := (bpSphereConst_pos n m).le

/-- `bpSphereConst n m` is nonzero for all `n, m : ℕ`. -/
theorem bpSphereConst_ne_zero (n m : ℕ) : bpSphereConst n m ≠ 0 := (bpSphereConst_pos n m).ne'

/-- Telescoping evaluation `bpSphereConst m (m - 1) = sphereArea m / 2` for `1 ≤ m`. -/
theorem bpSphereConst_pred_self {m : ℕ} (hm : 1 ≤ m) :
    bpSphereConst m (m - 1) = sphereArea m / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  rw [Nat.add_sub_cancel, bpSphereConst_def]; simp_rw [Nat.add_sub_cancel_left k 1]
  have htel : ∀ d : ℕ, (∏ j ∈ Finset.range d, sphereArea (1 + j + 1) / sphereArea (j + 1)) =
      sphereArea (d + 1) / sphereArea 1 := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ih, show 1 + d + 1 = d + 1 + 1 by omega]
      field_simp [sphereArea_ne_zero (Nat.succ_pos d), sphereArea_ne_zero Nat.one_pos]
  rw [htel k, sphereArea_one]

/-- Inductive recurrence relating `bpSphereConst n (m - 1)` and `bpSphereConst n m`. -/
theorem bpSphereConst_pred_mul_div {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) :
    bpSphereConst n (m - 1) * (sphereArea (n - m + 1) / sphereArea 1) /
      bpSphereConst m (m - 1) = bpSphereConst n m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hm1
  rw [Nat.add_sub_cancel, bpSphereConst_def n (k + 1), Finset.prod_range_succ',
    show n - (k + 1) + 0 + 1 = n - (k + 1) + 1 by omega, zero_add, bpSphereConst_def n k,
    bpSphereConst_def (k + 1) k, mul_div_right_comm, ← Finset.prod_div_distrib]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show n - (k + 1) + (j + 1) + 1 = n - k + j + 1 by omega,
    show k + 1 - k + j + 1 = j + 1 + 1 by omega]
  field_simp [sphereArea_ne_zero (Nat.succ_pos j), sphereArea_ne_zero (Nat.succ_pos (j + 1))]
end BpSphereConst

/-! ### 3. Grassmannian Tuple Slice Measurability and Classical Blaschke–Petkantschin Formula -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Orth (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private abbrev ofR := ENNReal.ofReal

private lemma measurable_pi_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (M : Submodule ℝ E) (m : ℕ) : Measurable fun y : Fin m → M ↦ (fun i ↦ (y i).val : Fin m → E) :=
  Measurable.of_eval fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i)

section SliceMeasurability
open Filter Grassmannian ProbabilityTheory
private lemma measurePreserving_pi_linearIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
    [BorelSpace E₂] (m : ℕ) (e : E₁ ≃ₗᵢ[ℝ] E₂) :
    MeasurePreserving (fun y : Fin m → E₁ ↦ fun i ↦ e (y i)) volume volume where
  measurable := Measurable.of_eval fun i ↦ e.continuous.measurable.comp (measurable_pi_apply i)
  map_eq := by
    have hsf : ∀ _ : Fin m, SigmaFinite (Measure.map (⇑e) (volume : Measure E₁)) :=
      fun _ ↦ e.measurePreserving.map_eq.symm ▸ inferInstance
    simpa [volume_pi, e.measurePreserving.map_eq] using @Measure.pi_map_pi (Fin m) _
      (fun _ ↦ E₁) (fun _ ↦ E₂) _ (fun _ ↦ (volume : Measure E₁)) _ (fun _ ↦ ⇑e) hsf
      (fun _ ↦ e.continuous.measurable.aemeasurable)

private def submoduleMapEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (U : E₁ ≃ₗᵢ[ℝ] E₂) (M : Submodule ℝ E₁) :
    M ≃ₗᵢ[ℝ] M.map U.toLinearMap :=
  ⟨LinearEquiv.submoduleMap U.toLinearEquiv M, fun x ↦ U.norm_map x.val⟩

private lemma measurable_measure_of_orthAct_equivariant {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n q : ℕ} (hq : q ≤ n) (μ : Grassmannian n q → Measure X)
    [∀ K, IsFiniteMeasure (μ K)] (huniv : ∀ K, μ K Set.univ = μ (stdCoord n q hq) Set.univ)
    (act : Orth n → X → X) (hact_cont : Continuous fun p : Orth n × X ↦ act p.1 p.2)
    (hequiv : ∀ Q, μ (orthAct Q (stdCoord n q hq)) = (μ (stdCoord n q hq)).map (act Q)) :
    Measurable μ := by
  let K₀ := stdCoord n q hq
  have hc_orb : Continuous fun Q ↦ orthAct Q K₀ :=
    (continuous_orthAct n q).comp (continuous_id.prodMk continuous_const)
  have hquot : Topology.IsQuotientMap (fun Q ↦ orthAct Q K₀) :=
    hc_orb.isClosedMap.isQuotientMap hc_orb fun K ↦ exists_orthAct_eq K₀ K
  have huniv_m : Measurable fun K : Grassmannian n q ↦ μ K Set.univ := by
    simp_rw [huniv]; exact measurable_const
  refine Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen
    (fun U hU ↦ ?_) huniv_m
  by_cases hU_univ : U = Set.univ
  · subst hU_univ; exact huniv_m
  have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_univ
  let g : ℕ → X → ℝ≥0∞ := fun k x ↦ ofR (min 1 ((k : ℝ) * Metric.infDist x Uᶜ))
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun _ ↦ ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)))
  have hg_mono : Monotone g := fun _ _ hij _ ↦ ENNReal.ofReal_le_ofReal
    (min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Metric.infDist_nonneg))
  have hg_sup : ∀ x : X, (⨆ k : ℕ, g k x) = U.indicator 1 x := fun x ↦ by
    by_cases hx : x ∈ U
    · have hd_pos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp fun hc ↦ hc hx
      rw [Set.indicator_of_mem hx, Pi.one_apply]
      refine le_antisymm (iSup_le fun _ ↦
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one) ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (Metric.infDist x Uᶜ)⁻¹
      have h1 : 1 ≤ (k : ℝ) * Metric.infDist x Uᶜ :=
        (inv_mul_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right hk hd_pos.le)
      exact le_iSup_of_le k (by dsimp only [g]; rw [min_eq_left h1, ofR, ENNReal.ofReal_one])
    · simp [g, ofR, Set.indicator_of_notMem hx, Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)]
  have heq : (fun K : Grassmannian n q ↦ μ K U) = fun K ↦ ⨆ k : ℕ, ∫⁻ x, g k x ∂μ K := by
    funext K; rw [← lintegral_iSup (fun k ↦ (hg_cont k).measurable) hg_mono]; simp_rw [hg_sup]
    exact (lintegral_indicator_one hU.measurableSet).symm
  rw [heq]; refine Measurable.iSup fun k ↦ Continuous.measurable (hquot.continuous_iff.mpr ?_)
  have hpull : ((fun K : Grassmannian n q ↦ ∫⁻ x, g k x ∂μ K) ∘ fun Q ↦ orthAct Q K₀) =
      fun Q ↦ ∫⁻ x, g k (act Q x) ∂μ K₀ := funext fun Q ↦ by
    have hQm : Measurable (act Q) :=
      (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [Function.comp_apply, hequiv Q, lintegral_map (hg_cont k).measurable hQm]
  rw [hpull, continuous_iff_continuousAt]; intro _
  exact tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun _ ↦
      ((hg_cont k).comp (hact_cont.comp (continuous_const.prodMk continuous_id))).measurable)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one) (by simp)
    (Eventually.of_forall fun _ ↦
      ((hg_cont k).comp (hact_cont.comp (continuous_id.prodMk continuous_const))).continuousAt)

private def tupleSliceMeasure (n q m : ℕ) (K : Grassmannian n q) : Measure (Fin m → Euc n) :=
  (volume : Measure (Fin m → K.toSubmodule)).map (fun y i ↦ (y i).val)

private def tupleSliceBallMeasure (n q m R : ℕ) (K : Grassmannian n q) : Measure (Fin m → Euc n) :=
  (tupleSliceMeasure n q m K).restrict (closedBall (0 : Fin m → Euc n) R)

private lemma tupleSliceBallMeasure_univ_eq (n q m R : ℕ) (K : Grassmannian n q) :
    tupleSliceBallMeasure n q m R K Set.univ =
      (volume : Measure (Fin m → Euc q)) (closedBall (0 : Fin m → Euc q) R) := by
  let e : Euc q ≃ₗᵢ[ℝ] K.toSubmodule :=
    ((stdOrthonormalBasis ℝ K.toSubmodule).reindex (finCongr K.finrank_eq)).repr.symm
  have hpre₁ : (fun y : Fin m → K.toSubmodule ↦ fun i ↦ (y i).val) ⁻¹'
      closedBall (0 : Fin m → Euc n) R = closedBall (0 : Fin m → K.toSubmodule) R := by
    ext; simp [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
  have hpre₂ : (fun z : Fin m → Euc q ↦ fun i ↦ e (z i)) ⁻¹'
      closedBall (0 : Fin m → K.toSubmodule) R = closedBall (0 : Fin m → Euc q) R := by
    ext; simp [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
  rw [tupleSliceBallMeasure, Measure.restrict_apply_univ, tupleSliceMeasure,
    Measure.map_apply (measurable_pi_coe _ m) measurableSet_closedBall, hpre₁,
    ← (measurePreserving_pi_linearIsometryEquiv m e).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, hpre₂]

private instance instIsFiniteMeasureTupleSliceBallMeasure (n q m R : ℕ) (K : Grassmannian n q) :
    IsFiniteMeasure (tupleSliceBallMeasure n q m R K) where
  measure_univ_lt_top := by rw [tupleSliceBallMeasure_univ_eq]; exact measure_closedBall_lt_top

private lemma tupleSliceBallMeasure_orthAct {n q m R : ℕ} (Q : Orth n) (K : Grassmannian n q) :
    tupleSliceBallMeasure n q m R (orthAct Q K) =
      (tupleSliceBallMeasure n q m R K).map (fun x i ↦ orthToLinearIsometryEquiv Q (x i)) := by
  let U := orthToLinearIsometryEquiv Q
  let actPi : (Fin m → Euc n) → Fin m → Euc n := fun x i ↦ U (x i)
  have hact_m : Measurable actPi :=
    Measurable.of_eval fun i ↦ U.continuous.measurable.comp (measurable_pi_apply i)
  have hslice : tupleSliceMeasure n q m (orthAct Q K) = (tupleSliceMeasure n q m K).map actPi := by
    let eU : K.toSubmodule ≃ₗᵢ[ℝ] (orthAct Q K).toSubmodule :=
      (submoduleMapEquiv U K.toSubmodule).trans
        (LinearIsometryEquiv.ofEq _ _ (toSubmodule_orthAct Q K).symm)
    rw [tupleSliceMeasure, tupleSliceMeasure,
      ← (measurePreserving_pi_linearIsometryEquiv m eU).map_eq,
      Measure.map_map (measurable_pi_coe _ m)
        (measurePreserving_pi_linearIsometryEquiv m eU).measurable,
      Measure.map_map hact_m (measurable_pi_coe _ m)]; congr 1
  ext s hs
  have hpre : actPi ⁻¹' closedBall (0 : Fin m → Euc n) R = closedBall (0 : Fin m → Euc n) R := by
    ext; simp [actPi, mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
  rw [tupleSliceBallMeasure, Measure.restrict_apply hs, hslice,
    Measure.map_apply hact_m (hs.inter measurableSet_closedBall), Set.preimage_inter, hpre,
    Measure.map_apply hact_m hs, tupleSliceBallMeasure, Measure.restrict_apply (hact_m hs)]

private lemma measurable_tupleSliceBallMeasure (n q m R : ℕ) (hq : q ≤ n) :
    Measurable (tupleSliceBallMeasure n q m R) :=
  measurable_measure_of_orthAct_equivariant hq (tupleSliceBallMeasure n q m R)
    (fun _ ↦ by simp_rw [tupleSliceBallMeasure_univ_eq])
    (fun Q x i ↦ orthToLinearIsometryEquiv Q (x i))
    (continuous_pi fun i ↦ ((continuous_orthToLinearIsometryEquiv n).comp continuous_fst).clm_apply
      ((continuous_apply i).comp continuous_snd)) (fun Q ↦ tupleSliceBallMeasure_orthAct Q _)

private lemma measurable_lintegral_of_isFiniteMeasure {γ β : Type*} [MeasurableSpace γ]
    [MeasurableSpace β] (κ : Kernel γ β) (hfin : ∀ a, IsFiniteMeasure (κ a))
    {f : γ × β → ℝ≥0∞} (hf : Measurable f) : Measurable fun a : γ ↦ ∫⁻ b : β, f (a, b) ∂κ a := by
  let S : ℕ → SimpleFunc (γ × β) ℝ≥0∞ := SimpleFunc.eapprox f
  have heq : (fun a : γ ↦ ∫⁻ b : β, f (a, b) ∂κ a) = fun a ↦ ⨆ k : ℕ, ∫⁻ b, S k (a, b) ∂κ a :=
    funext fun a ↦ by
      simp_rw [← fun b ↦ SimpleFunc.iSup_eapprox_apply hf (a, b)]
      exact lintegral_iSup (fun k ↦ (S k).measurable.comp measurable_prodMk_left)
        (fun _ _ hij b ↦ SimpleFunc.monotone_eapprox f hij (a, b))
  rw [heq]; refine Measurable.iSup fun k ↦ SimpleFunc.induction
    (motive := fun g ↦ Measurable fun a : γ ↦ ∫⁻ b : β, g (a, b) ∂κ a) ?_ ?_ (S k)
  · intro c t ht; simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator]
    rw [show (fun a : γ ↦ ∫⁻ b : β, t.indicator (Function.const (γ × β) c) (a, b) ∂κ a) =
        fun a ↦ c * κ a (Prod.mk a ⁻¹' t) from
      funext fun a ↦ lintegral_indicator_const_comp measurable_prodMk_left ht c]
    exact (Kernel.measurable_kernel_prodMk_left_of_finite ht hfin).const_mul c
  · intro g₁ g₂ _ hm₁ hm₂; simp only [FunLike.coe_add, Pi.add_apply]
    rw [show (fun a : γ ↦ ∫⁻ b : β, (g₁ (a, b) + g₂ (a, b)) ∂κ a) =
        (fun a ↦ ∫⁻ b : β, g₁ (a, b) ∂κ a) + fun a ↦ ∫⁻ b : β, g₂ (a, b) ∂κ a from
      funext fun a ↦ lintegral_add_left (g₁.measurable.comp measurable_prodMk_left) _]
    exact hm₁.add hm₂

private lemma lintegral_tupleSlice_eq_iSup {n q m : ℕ} (K : Grassmannian n q)
    {g : (Fin m → Euc n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y : Fin m → K.toSubmodule, g (fun i ↦ (y i).val) ∂volume =
      ⨆ R : ℕ, ∫⁻ x, g x ∂tupleSliceBallMeasure n q m R K := by
  rw [← lintegral_map hg (measurable_pi_coe _ m)]; change ∫⁻ x, g x ∂tupleSliceMeasure n q m K = _
  unfold tupleSliceBallMeasure; simp_rw [← lintegral_indicator measurableSet_closedBall]
  rw [← lintegral_iSup (fun _ ↦ hg.indicator measurableSet_closedBall) (fun _ _ hR x ↦
    Set.indicator_le_indicator_of_subset (closedBall_subset_closedBall (Nat.cast_le.mpr hR))
      (fun _ ↦ zero_le) x)]
  refine lintegral_congr fun x ↦ ?_; obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
  have hxR : x ∈ closedBall (0 : Fin m → Euc n) R := by rwa [mem_closedBall, dist_zero_right]
  exact le_antisymm (le_iSup_of_le R (by rw [Set.indicator_of_mem hxR]))
    (iSup_le fun _ ↦ Set.indicator_le_self _ _ x)

private lemma measurable_lintegral_grassmannian_slice_prod {α : Type*} [MeasurableSpace α]
    {n q m : ℕ} (hq : q ≤ n) {F : α × Grassmannian n q × (Fin m → Euc n) → ℝ≥0∞}
    (hF : Measurable F) : Measurable fun p : α × Grassmannian n q ↦
      ∫⁻ y : Fin m → p.2.toSubmodule, F (p.1, p.2, fun i ↦ (y i).val) ∂volume := by
  let κ : ℕ → Kernel (α × Grassmannian n q) (Fin m → Euc n) := fun R ↦
    ⟨fun p ↦ tupleSliceBallMeasure n q m R p.2,
      (measurable_tupleSliceBallMeasure n q m R hq).comp measurable_snd⟩
  rw [show (fun p : α × Grassmannian n q ↦
      ∫⁻ y : Fin m → p.2.toSubmodule, F (p.1, p.2, fun i ↦ (y i).val) ∂volume) =
      fun p ↦ ⨆ R : ℕ, ∫⁻ x, F (p.1, p.2, x) ∂κ R p from funext fun p ↦
    lintegral_tupleSlice_eq_iSup p.2
      (hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))]
  exact Measurable.iSup fun R ↦ measurable_lintegral_of_isFiniteMeasure (κ R)
    (fun p ↦ instIsFiniteMeasureTupleSliceBallMeasure n q m R p.2)
    (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- For `q ≤ n` and Borel measurable `h : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞`, the slice
integral `K ↦ ∫⁻ y : Fin m → K.toSubmodule, h (fun i ↦ (y i).1) ∂volume` is Borel measurable. -/
theorem measurable_lintegral_grassmannian_slice {n q m : ℕ} (hq : q ≤ n)
    {h : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun K : Grassmannian n q ↦
      ∫⁻ y : Fin m → K.toSubmodule, h (fun i ↦ (y i).val) ∂volume := by
  rw [show (fun K : Grassmannian n q ↦ ∫⁻ y : Fin m →
      K.toSubmodule, h (fun i ↦ (y i).val) ∂volume) =
      fun K ↦ ⨆ R : ℕ, ∫⁻ x, h x ∂tupleSliceBallMeasure n q m R K from
    funext fun K ↦ lintegral_tupleSlice_eq_iSup K hh]
  exact Measurable.iSup fun R ↦
    (Measure.measurable_lintegral hh).comp (measurable_tupleSliceBallMeasure n q m R hq)
end SliceMeasurability

section LineBaseCase
open Grassmannian
private def negOneOrthogonal (n : ℕ) : Orth n := ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩

private lemma orthToLinearIsometryEquiv_negOne {n : ℕ} (x : Euc n) :
    orthToLinearIsometryEquiv (negOneOrthogonal n) x = -x := by
  rw [orthToLinearIsometryEquiv_apply]; apply WithLp.ofLp_injective 2
  change (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = -x.ofLp
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]

private def sphereOrthAct {n : ℕ} (Q : Orth n) (u : sphere (0 : Euc n) 1) : sphere (0 : Euc n) 1 :=
  ⟨orthToLinearIsometryEquiv Q u.val, by
    rw [mem_sphere_zero_iff_norm, (orthToLinearIsometryEquiv Q).norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property⟩

private lemma sphereOrthAct_mul {n : ℕ} (Q₁ Q₂ : Orth n) (u : sphere (0 : Euc n) 1) :
    sphereOrthAct (Q₁ * Q₂) u = sphereOrthAct Q₁ (sphereOrthAct Q₂ u) := by
  apply Subtype.ext; change orthToLinearIsometryEquiv (Q₁ * Q₂) u.val = _; rw [map_mul]; rfl

private lemma exists_sphereOrthAct_eq {n : ℕ} (u w : sphere (0 : Euc n) 1) :
    ∃ Q : Orth n, sphereOrthAct Q u = w := by
  have hu_ne : (u : Euc n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hw_ne : (w : Euc n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  obtain ⟨Q, hQ⟩ := exists_orthAct_eq ⟨Submodule.span ℝ {u.val}, finrank_span_singleton hu_ne⟩
    ⟨Submodule.span ℝ {w.val}, finrank_span_singleton hw_ne⟩
  have hmem : orthToLinearIsometryEquiv Q u.val ∈ Submodule.span ℝ {w.val} := by
    have h1 : orthToLinearIsometryEquiv Q u.val ∈
        (orthAct Q ⟨Submodule.span ℝ {u.val}, finrank_span_singleton hu_ne⟩).toSubmodule := by
      rw [toSubmodule_orthAct]; exact ⟨u.val, Submodule.mem_span_singleton_self _, rfl⟩
    rwa [hQ] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hnorm : |c| = 1 := by
    have h := congrArg norm hc
    rwa [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.property, mul_one,
      (orthToLinearIsometryEquiv Q).norm_map, mem_sphere_zero_iff_norm.mp u.property] at h
  rcases (abs_eq (zero_le_one' ℝ)).mp hnorm with rfl | rfl
  · exact ⟨Q, Subtype.ext (by simpa [sphereOrthAct] using hc.symm)⟩
  · refine ⟨negOneOrthogonal n * Q, Subtype.ext ?_⟩
    change orthToLinearIsometryEquiv (negOneOrthogonal n * Q) u.val = w.val; rw [map_mul]
    change orthToLinearIsometryEquiv (negOneOrthogonal n) (orthToLinearIsometryEquiv Q u.val) =
        w.val
    rw [orthToLinearIsometryEquiv_negOne, ← hc, neg_one_smul, neg_neg]

private lemma lintegral_toSphere_eq_orthogonalHaar {n : ℕ} (hn : 1 ≤ n)
    (u₀ : sphere (0 : Euc n) 1) {g : sphere (0 : Euc n) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w ∂(volume : Measure (Euc n)).toSphere = ofR (sphereArea n) *
      ∫⁻ Q, g (sphereOrthAct Q u₀) ∂orthogonalHaarProbMeasure n := by
  let σ := (volume : Measure (Euc n)).toSphere; let γ := orthogonalHaarProbMeasure n
  have hcont : Continuous fun p : Orth n × sphere (0 : Euc n) 1 ↦ sphereOrthAct p.1 p.2 :=
    (((continuous_orthToLinearIsometryEquiv n).comp continuous_fst).clm_apply
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  have hσ_inv : ∀ Q : Orth n, σ.map (sphereOrthAct Q) = σ := fun Q ↦ by
    let U := orthToLinearIsometryEquiv Q
    rw [show sphereOrthAct Q = Subtype.map ⇑U (fun _ hx ↦ by simpa using hx) from
      funext fun _ ↦ Subtype.ext rfl]
    simpa [σ, U.measurePreserving.map_eq] using
      LinearIsometryEquiv.map_toSphere U (volume : Measure (Euc n))
  have hLHS : ∫⁻ Q, (∫⁻ w, g (sphereOrthAct Q w) ∂σ) ∂γ = ∫⁻ w, g w ∂σ := by
    have hinner : ∀ Q, ∫⁻ w, g (sphereOrthAct Q w) ∂σ = ∫⁻ w, g w ∂σ := fun Q ↦ by
      have hmQ : Measurable (sphereOrthAct Q) :=
        (hcont.comp (continuous_const.prodMk continuous_id)).measurable
      rw [← lintegral_map hg hmQ, hσ_inv Q]
    simp_rw [hinner]; simp [γ]
  have hRHS : ∫⁻ w, (∫⁻ Q, g (sphereOrthAct Q w) ∂γ) ∂σ =
      ofR (sphereArea n) * ∫⁻ Q, g (sphereOrthAct Q u₀) ∂γ := by
    have hinner : ∀ w, ∫⁻ Q, g (sphereOrthAct Q w) ∂γ =
        ∫⁻ Q, g (sphereOrthAct Q u₀) ∂γ := fun w ↦ by
      obtain ⟨R, rfl⟩ := exists_sphereOrthAct_eq u₀ w; simp_rw [← sphereOrthAct_mul]
      exact lintegral_mul_right_eq_self (fun Q ↦ g (sphereOrthAct Q u₀)) R
    simp_rw [hinner]; rw [lintegral_const, show σ Set.univ = ofR (sphereArea n) from
      toSphere_volume_univ_euclideanSpace hn, mul_comm]
  have hfub := (lintegral_prod (μ := γ) (ν := σ) (fun p ↦ g (sphereOrthAct p.1 p.2))
    (hg.comp hcont.measurable).aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := σ) (fun p ↦ g (sphereOrthAct p.1 p.2))
      (hg.comp hcont.measurable).aemeasurable)
  rwa [hLHS, hRHS] at hfub

private lemma lintegral_line_blaschke_petkantschin {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin 1 → Euc n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin 1 → Euc n, f x ∂volume = ofR (bpSphereConst n 1) *
      ∫⁻ K : Grassmannian n 1, (∫⁻ y : Fin 1 → K.toSubmodule,
        f (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - 1)) ∂volume) ∂probMeasure n 1 hn := by
  let f₁ : Euc n → ℝ≥0∞ := fun x ↦ f (fun _ ↦ x)
  have hf₁ : Measurable f₁ := hf.comp (Measurable.of_eval fun _ ↦ measurable_id)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let u₀ : sphere (0 : Euc n) 1 := ⟨b ⟨0, hn⟩, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 _)⟩
  have hu₀_ne : (u₀ : Euc n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have _ : Nontrivial (Euc n) := ⟨⟨u₀.val, 0, hu₀_ne⟩⟩
  let L₀ : Grassmannian n 1 := ⟨Submodule.span ℝ {u₀.val}, finrank_span_singleton hu₀_ne⟩
  have hLHS1 : ∫⁻ x : Fin 1 → Euc n, f x ∂volume = ∫⁻ v : Euc n, f₁ v ∂volume := by
    rw [← (volume_preserving_funUnique (Fin 1) (Euc n)).map_eq,
      lintegral_map hf₁ (MeasurableEquiv.funUnique (Fin 1) _).measurable]
    exact lintegral_congr fun x ↦ congrArg f (funext fun i ↦ congrArg x (Subsingleton.elim i 0))
  let rayInt : sphere (0 : Euc n) 1 → ℝ≥0∞ := fun u ↦
    ∫⁻ r in Ioi (0 : ℝ), ofR (r ^ (n - 1)) * f₁ (r • u.val)
  have hray_m : Measurable rayInt := Measurable.lintegral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0)) (f := fun p : sphere (0 : Euc n) 1 × ℝ ↦
      ofR (p.2 ^ (n - 1)) * f₁ (p.2 • p.1.val)) (((measurable_snd.pow_const _).ennreal_ofReal).mul
        (hf₁.comp (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst))))
  have hLHS2 : ∫⁻ v : Euc n, f₁ v ∂volume = ofR (sphereArea n) *
      ∫⁻ Q, rayInt (sphereOrthAct Q u₀) ∂orthogonalHaarProbMeasure n := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf₁, finrank_euclideanSpace_fin]
    exact lintegral_toSphere_eq_orthogonalHaar hn u₀ hray_m
  have hline : ∀ Q : Orth n, ∫⁻ y : Fin 1 → (orthAct Q L₀).toSubmodule,
      f (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - 1)) ∂volume =
      rayInt (sphereOrthAct Q u₀) + rayInt (sphereOrthAct (negOneOrthogonal n * Q) u₀) := by
    intro Q; let K := orthAct Q L₀
    have hwQ_mem : (sphereOrthAct Q u₀).val ∈ K.toSubmodule := by
      change orthToLinearIsometryEquiv Q u₀.val ∈ K.toSubmodule
      rw [toSubmodule_orthAct]; exact ⟨u₀.val, Submodule.mem_span_singleton_self _, rfl⟩
    let wQ : K.toSubmodule := ⟨(sphereOrthAct Q u₀).val, hwQ_mem⟩
    have hwQ_norm : ‖wQ‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereOrthAct Q u₀).property
    have hwQ_ne : wQ ≠ 0 := norm_ne_zero_iff.mp (by rw [hwQ_norm]; exact one_ne_zero)
    have hvol_K : (volume : Measure K.toSubmodule) = (volume : Measure ℝ).map (· • wQ) := by
      rw [volume_eq_of_finrank_eq_one K.finrank_eq hwQ_ne,
        show ‖wQ‖ₑ = 1 by rw [← ofReal_norm, hwQ_norm, ENNReal.ofReal_one], one_smul]
    let gK : K.toSubmodule → ℝ≥0∞ := fun v ↦ f₁ v.val * ofR (‖v‖ ^ (n - 1))
    have hgK : Measurable gK :=
      (hf₁.comp measurable_subtypeVal).mul ((measurable_norm.pow_const _).ennreal_ofReal)
    have h1 : ∫⁻ y : Fin 1 → K.toSubmodule, f (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - 1))
        ∂volume = ∫⁻ v : K.toSubmodule, gK v ∂volume := by
      rw [← (volume_preserving_funUnique (Fin 1) K.toSubmodule).map_eq,
        lintegral_map hgK (MeasurableEquiv.funUnique (Fin 1) K.toSubmodule).measurable]
      refine lintegral_congr fun y ↦ ?_
      have hy : (fun i : Fin 1 ↦ (y i).val) = fun _ ↦ (y 0).val :=
        funext fun i ↦ congrArg (fun j ↦ (y j).val) (Subsingleton.elim i 0)
      simp [gK, ofR, f₁, hy]
    have hsmul_m : Measurable (fun t : ℝ ↦ t • wQ) := measurable_id.smul_const wQ
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = ({0}ᶜ : Set ℝ) := Set.ext fun t ↦ by
      simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h h0 ↦ by rcases h with h | h <;> linarith, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    rw [h1, hvol_K, lintegral_map hgK hsmul_m,
      ← restrict_compl_singleton (μ := (volume : Measure ℝ)) (a := (0 : ℝ)), ← hcompl,
      lintegral_union measurableSet_Iio (Set.disjoint_left.mpr fun _ ht1 ht2 ↦ lt_asymm ht1 ht2)]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      change f₁ (r • wQ.val) * ofR (‖r • wQ‖ ^ (n - 1)) = _
      rw [norm_smul, hwQ_norm, mul_one, Real.norm_of_nonneg hr.le, mul_comm]
    · have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := Set.ext fun _ ↦ neg_lt_zero
      have hneg : ((volume : Measure ℝ).restrict (Ioi 0)).map Neg.neg =
          (volume : Measure ℝ).restrict (Iio 0) := by
        rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Iio,
          Measure.map_neg_eq_self (volume : Measure ℝ)]
      rw [← hneg, lintegral_map (f := fun t : ℝ ↦ gK (t • wQ)) (hgK.comp hsmul_m) measurable_neg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hvec : (-r) • wQ.val = r • (sphereOrthAct (negOneOrthogonal n * Q) u₀).val := by
        change (-r) • orthToLinearIsometryEquiv Q u₀.val =
          r • orthToLinearIsometryEquiv (negOneOrthogonal n * Q) u₀.val; rw [map_mul]
        change (-r) • orthToLinearIsometryEquiv Q u₀.val =
          r • orthToLinearIsometryEquiv (negOneOrthogonal n) (orthToLinearIsometryEquiv Q u₀.val)
        rw [orthToLinearIsometryEquiv_negOne, smul_neg, neg_smul]
      change f₁ ((-r) • wQ.val) * ofR (‖(-r) • wQ‖ ^ (n - 1)) = _
      rw [hvec, norm_smul, hwQ_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr.le,
        mul_comm]
  have hslice_m : Measurable fun K : Grassmannian n 1 ↦ ∫⁻ y : Fin 1 → K.toSubmodule,
      f (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - 1)) ∂volume := by
    simpa only [tupleGramVol_coe_submodule] using measurable_lintegral_grassmannian_slice hn
      (h := fun x : Fin 1 → Euc n ↦ f x * ofR (tupleGramVol x ^ (n - 1)))
      (hf.mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal))
  have hQ_m : Measurable fun Q : Orth n ↦ orthAct Q L₀ :=
    ((continuous_orthAct n 1).comp (continuous_id.prodMk continuous_const)).measurable
  have hc_act : Continuous fun Q : Orth n ↦ sphereOrthAct Q u₀ :=
    ((continuous_orthToLinearIsometryEquiv n).clm_apply continuous_const).subtype_mk _
  rw [hLHS1, hLHS2, bpSphereConst_one hn, probMeasure_eq_map_orthogonalHaarProbMeasure hn L₀,
    lintegral_map hslice_m hQ_m]; simp_rw [hline]
  rw [lintegral_add_left (f := fun Q ↦ rayInt (sphereOrthAct Q u₀)) (hray_m.comp hc_act.measurable),
    lintegral_mul_left_eq_self (fun Q ↦ rayInt (sphereOrthAct Q u₀)) (negOneOrthogonal n),
    ← two_mul, ← mul_assoc]; simp only [ofR]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (div_nonneg (sphereArea_nonneg n) zero_le_two),
    div_mul_cancel₀ _ two_ne_zero]
end LineBaseCase

section OrthDecompAndFlagSwap
open Grassmannian ProbabilityTheory
section OrthSubspaces
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma starProjection_orth_left {A B : Submodule ℝ E} (hB : B ≤ Aᗮ) (u : A) (z : B) :
    A.starProjection (u.val + z.val) = u.val :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero u.property fun _ hw ↦ by
    rw [add_sub_cancel_left, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hw (hB z.property)

private lemma starProjection_orth_right {A B : Submodule ℝ E} (hB : B ≤ Aᗮ) (u : A) (z : B) :
    B.starProjection (u.val + z.val) = z.val :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero z.property fun _ hw ↦ by
    rw [add_sub_cancel_right]; exact Submodule.inner_right_of_mem_orthogonal u.property (hB hw)

private lemma starProjection_orth_add_eq {A B : Submodule ℝ E} (hB : B ≤ Aᗮ) (u : A) (z : B) :
    Aᗮ.starProjection (u.val + z.val) = z.val :=
        starProjection_orth_right (le_refl Aᗮ) u ⟨z.val, hB z.property⟩

private def orthSupLinearIsometryEquiv {A B : Submodule ℝ E} (hB : B ≤ Aᗮ) :
    WithLp 2 (A × B) ≃ₗᵢ[ℝ] ↥(A ⊔ B) where
  toFun p := ⟨p.ofLp.1.val +
      p.ofLp.2.val, Submodule.add_mem_sup p.ofLp.1.property p.ofLp.2.property⟩
  invFun z := WithLp.toLp 2 (⟨A.starProjection z.val, Submodule.starProjection_apply_mem A z.val⟩,
    ⟨B.starProjection z.val, Submodule.starProjection_apply_mem B z.val⟩)
  left_inv p := by
    apply WithLp.ofLp_injective 2; apply Prod.ext <;> apply Subtype.ext
    · exact starProjection_orth_left hB p.ofLp.1 p.ofLp.2
    · exact starProjection_orth_right hB p.ofLp.1 p.ofLp.2
  right_inv z := Subtype.ext <| by
    obtain ⟨u, hu, w, hw, hzw⟩ := Submodule.mem_sup.mp z.property
    change A.starProjection z.val + B.starProjection z.val = z.val
    rw [← hzw, starProjection_orth_left hB ⟨u, hu⟩ ⟨w, hw⟩,
      starProjection_orth_right hB ⟨u, hu⟩ ⟨w, hw⟩]
  map_add' p q := Subtype.ext <| by
    change (p.ofLp.1.val + q.ofLp.1.val) + (p.ofLp.2.val + q.ofLp.2.val) =
      (p.ofLp.1.val + p.ofLp.2.val) + (q.ofLp.1.val + q.ofLp.2.val); abel
  map_smul' c p := Subtype.ext <| by
    change c • p.ofLp.1.val + c • p.ofLp.2.val = c • (p.ofLp.1.val + p.ofLp.2.val); rw [smul_add]
  norm_map' p := by
    have h1 : ⟪p.ofLp.1.val, p.ofLp.2.val⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal p.ofLp.1.property (hB p.ofLp.2.property)
    have h2 : ⟪p.ofLp.2.val, p.ofLp.1.val⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    change ⟪p.ofLp.1.val + p.ofLp.2.val, p.ofLp.1.val + p.ofLp.2.val⟫_ℝ =
      ⟪p.ofLp.1.val, p.ofLp.1.val⟫_ℝ + ⟪p.ofLp.2.val, p.ofLp.2.val⟫_ℝ
    rw [inner_add_left, inner_add_right, inner_add_right, h1, h2]; ring

private def orthDecompLinearIsometryEquiv (A : Submodule ℝ E) : WithLp 2 (A × Aᗮ) ≃ₗᵢ[ℝ] E :=
  (orthSupLinearIsometryEquiv (le_refl Aᗮ)).trans
    (LinearIsometryEquiv.ofTop E (A ⊔ Aᗮ) Submodule.sup_orthogonal_of_hasOrthogonalProjection)

private lemma measurePreserving_orthSup [MeasurableSpace E] [BorelSpace E] {A B : Submodule ℝ E}
    (hB : B ≤ Aᗮ) : MeasurePreserving
      (fun p : A × B ↦ (⟨p.1.val +
          p.2.val, Submodule.add_mem_sup p.1.property p.2.property⟩ : ↥(A ⊔ B)))
      ((volume : Measure A).prod (volume : Measure B)) volume :=
  (orthSupLinearIsometryEquiv hB).measurePreserving.comp (WithLp.volume_preserving_toLp A B)

private lemma measurePreserving_orthDecomp [MeasurableSpace E] [BorelSpace E] (A : Submodule ℝ E) :
    MeasurePreserving (fun p : A × Aᗮ ↦ p.1.val + p.2.val)
      ((volume : Measure A).prod (volume : Measure Aᗮ)) volume :=
  (orthDecompLinearIsometryEquiv A).measurePreserving.comp (WithLp.volume_preserving_toLp A Aᗮ)
end OrthSubspaces
private def withLpProdCongr {A₁ B₁ A₂ B₂ : Type*} [NormedAddCommGroup A₁] [InnerProductSpace ℝ A₁]
    [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [NormedAddCommGroup A₂]
    [InnerProductSpace ℝ A₂] [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂]
    (eA : A₁ ≃ₗᵢ[ℝ] A₂) (eB : B₁ ≃ₗᵢ[ℝ] B₂) : WithLp 2 (A₁ × B₁) ≃ₗᵢ[ℝ] WithLp 2 (A₂ × B₂) :=
  { (WithLp.linearEquiv 2 ℝ (A₁ × B₁)).trans ((LinearEquiv.prodCongr eA.toLinearEquiv
      eB.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ (A₂ × B₂)).symm) with
    norm_map' := fun _ ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      exact congrArg₂ (· + ·) (eA.inner_map_map _ _) (eB.inner_map_map _ _) }

private lemma exists_orthAct_stabilizer_eq {n p q : ℕ} {M₀ : Grassmannian n q}
    (L₀ L₁ : ContainedIn M₀.toSubmodule p) :
    ∃ Q : Orth n, orthAct Q L₀.val = L₁.val ∧ orthAct Q M₀ = M₀ := by
  let eM : Euc q ≃ₗᵢ[ℝ] M₀.toSubmodule :=
    ((stdOrthonormalBasis ℝ M₀.toSubmodule).reindex (finCongr M₀.finrank_eq)).repr.symm
  let W₀ := (embedContainedIn eM).symm L₀; let W₁ := (embedContainedIn eM).symm L₁
  obtain ⟨Q₀, hQ₀⟩ := exists_orthAct_eq W₀ W₁; let U₀ := orthToLinearIsometryEquiv Q₀
  let eK : M₀.toSubmodule ≃ₗᵢ[ℝ] M₀.toSubmodule := eM.symm.trans (U₀.trans eM)
  let U : Euc n ≃ₗᵢ[ℝ] Euc n := (orthDecompLinearIsometryEquiv M₀.toSubmodule).symm.trans
    ((withLpProdCongr eK (.refl ℝ _)).trans (orthDecompLinearIsometryEquiv M₀.toSubmodule))
  have hUM : ∀ m : M₀.toSubmodule, U m.val = (eK m).val := fun m ↦ by
    have hs : (orthDecompLinearIsometryEquiv M₀.toSubmodule).symm m.val =
        WithLp.toLp 2 (m, (0 : M₀.toSubmoduleᗮ)) :=
      (orthDecompLinearIsometryEquiv M₀.toSubmodule).symm_apply_eq.mpr
        (by change m.val = m.val + 0; simp)
    change orthDecompLinearIsometryEquiv M₀.toSubmodule
      (withLpProdCongr eK (.refl ℝ _)
          ((orthDecompLinearIsometryEquiv M₀.toSubmodule).symm m.val)) = _
    rw [hs]; change (eK m).val + (0 : M₀.toSubmoduleᗮ).val = (eK m).val; simp
  obtain ⟨Q, hQ⟩ := orthToLinearIsometryEquiv_surjective n U
  refine ⟨Q, Grassmannian.ext ?_, Grassmannian.ext ?_⟩
  · have hL₀ : L₀.val.toSubmodule =
        W₀.toSubmodule.map (M₀.toSubmodule.subtype.comp eM.toLinearIsometry.toLinearMap) := by
      conv_lhs => rw [← (embedContainedIn eM).apply_symm_apply L₀]
      exact toSubmodule_embedContainedIn eM W₀
    have hL₁ : L₁.val.toSubmodule = (W₀.toSubmodule.map U₀.toLinearMap).map
        (M₀.toSubmodule.subtype.comp eM.toLinearIsometry.toLinearMap) := by
      conv_lhs => rw [← (embedContainedIn eM).apply_symm_apply L₁]
      change (embedContainedIn eM W₁).val.toSubmodule = _
      rw [← hQ₀, toSubmodule_embedContainedIn, toSubmodule_orthAct]
    rw [toSubmodule_orthAct, hQ, hL₀, hL₁, ← Submodule.map_comp, ← Submodule.map_comp]
    refine congrArg (Submodule.map · W₀.toSubmodule) (LinearMap.ext fun w ↦ ?_)
    change U (eM w).val = (eM (U₀ w)).val; rw [hUM (eM w)]
    change (eM (U₀ (eM.symm (eM w)))).val = (eM (U₀ w)).val; rw [eM.symm_apply_apply]
  · rw [toSubmodule_orthAct, hQ]
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq U.toLinearEquiv _)
    rintro _ ⟨x, hx, rfl⟩; change U x ∈ M₀.toSubmodule; rw [hUM ⟨x, hx⟩]; exact
        (eK ⟨x, hx⟩).property

private def flagContainedInSlice (n r q : ℕ) (hrq : r ≤ q) (K : Grassmannian n q) :
    Measure (Grassmannian n r) :=
  (containedInProbMeasure K.toSubmodule r (hrq.trans_eq K.finrank_eq.symm)).map Subtype.val

private instance instIsProbabilityMeasureFlagContainedInSlice (n r q : ℕ) (hrq : r ≤ q)
    (K : Grassmannian n q) : IsProbabilityMeasure (flagContainedInSlice n r q hrq K) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance

private lemma flagContainedInSlice_orthAct {n r q : ℕ} (hrq : r ≤ q) (Q : Orth n)
    (K : Grassmannian n q) : flagContainedInSlice n r q hrq (orthAct Q K) =
      (flagContainedInSlice n r q hrq K).map (orthAct Q) := by
  let U := orthToLinearIsometryEquiv Q
  have hrK : r ≤ Module.finrank ℝ K.toSubmodule := hrq.trans_eq K.finrank_eq.symm
  have hrQK : r ≤ Module.finrank ℝ (K.toSubmodule.map U.toLinearMap) := by
    rw [LinearEquiv.finrank_map_eq, K.finrank_eq]; exact hrq
  have hcongr : ∀ (S : Submodule ℝ (Euc n)) (hS : S = K.toSubmodule.map U.toLinearMap)
      (hrS : r ≤ Module.finrank ℝ S), (containedInProbMeasure S r hrS).map Subtype.val =
        (containedInProbMeasure (K.toSubmodule.map U.toLinearMap) r hrQK).map Subtype.val := by
    rintro _ rfl _; rfl
  have hQ_m : Measurable (orthAct Q : Grassmannian n r → Grassmannian n r) :=
    ((continuous_orthAct n r).comp (continuous_const.prodMk continuous_id)).measurable
  rw [flagContainedInSlice, flagContainedInSlice, hcongr _ (toSubmodule_orthAct Q K) _,
    ← (measurePreserving_mapContainedIn U hrK hrQK).map_eq,
    Measure.map_map measurable_subtypeVal (mapContainedIn U).continuous.measurable,
    show (Subtype.val : ContainedIn (K.toSubmodule.map U.toLinearMap) r → _) ∘ mapContainedIn U =
      orthAct Q ∘ Subtype.val from funext fun L ↦ coe_mapContainedIn U L,
    ← Measure.map_map hQ_m measurable_subtypeVal]

private lemma measurable_flagContainedInSlice (n r q : ℕ) (hrq : r ≤ q) (hq : q ≤ n) :
    Measurable (flagContainedInSlice n r q hrq) :=
  measurable_measure_of_orthAct_equivariant hq (flagContainedInSlice n r q hrq) (by simp)
    orthAct (continuous_orthAct n r) (fun Q ↦ flagContainedInSlice_orthAct hrq Q _)

private lemma lintegral_containedIn_eq_flagSlice {n p q : ℕ} (hpq : p ≤ q)
    {Ψ : Grassmannian n p × Grassmannian n q → ℝ≥0∞} (hΨ : Measurable Ψ) (M : Grassmannian n q) :
    ∫⁻ L : ContainedIn M.toSubmodule p, Ψ (L.val, M)
        ∂containedInProbMeasure M.toSubmodule p (hpq.trans_eq M.finrank_eq.symm) =
      ∫⁻ L : Grassmannian n p, Ψ (L, M) ∂flagContainedInSlice n p q hpq M :=
  (lintegral_map (hΨ.comp (measurable_id.prodMk measurable_const)) measurable_subtypeVal).symm

private lemma measurable_lintegral_containedIn {n p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n)
    {Ψ : Grassmannian n p × Grassmannian n q → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable fun M : Grassmannian n q ↦ ∫⁻ L : ContainedIn M.toSubmodule p, Ψ (L.val, M)
      ∂containedInProbMeasure M.toSubmodule p (hpq.trans_eq M.finrank_eq.symm) := by
  let κ : Kernel (Grassmannian n q) (Grassmannian n p) :=
    ⟨flagContainedInSlice n p q hpq, measurable_flagContainedInSlice n p q hpq hq⟩
  simp_rw [lintegral_containedIn_eq_flagSlice hpq hΨ]
  exact measurable_lintegral_of_isFiniteMeasure κ
    (fun M ↦ inferInstanceAs (IsFiniteMeasure (flagContainedInSlice n p q hpq M)))
    (hΨ.comp measurable_swap)

private lemma lintegral_containedIn_eq_orthogonalHaar {n p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n)
    {L₀ : Grassmannian n p} {M₀ : Grassmannian n q} (h₀ : L₀.toSubmodule ≤ M₀.toSubmodule)
    {Ψ : Grassmannian n p × Grassmannian n q → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ M : Grassmannian n q, (∫⁻ L : ContainedIn M.toSubmodule p, Ψ (L.val, M)
        ∂containedInProbMeasure M.toSubmodule p (hpq.trans_eq M.finrank_eq.symm))
      ∂probMeasure n q hq = ∫⁻ Q, Ψ (orthAct Q L₀, orthAct Q M₀) ∂orthogonalHaarProbMeasure n := by
  have hm_orb : Measurable fun Q : Orth n ↦ orthAct Q M₀ :=
    ((continuous_orthAct n q).comp (continuous_id.prodMk continuous_const)).measurable
  rw [probMeasure_eq_map_orthogonalHaarProbMeasure hq M₀,
    lintegral_map (measurable_lintegral_containedIn hpq hq hΨ) hm_orb]
  have hstep : ∀ Q : Orth n, ∫⁻ L : ContainedIn (orthAct Q M₀).toSubmodule p, Ψ
      (L.val, orthAct Q M₀)
        ∂containedInProbMeasure (orthAct Q M₀).toSubmodule p
          (hpq.trans_eq (orthAct Q M₀).finrank_eq.symm) =
      ∫⁻ L' : ContainedIn M₀.toSubmodule p, Ψ (orthAct Q L'.val, orthAct Q M₀)
        ∂containedInProbMeasure M₀.toSubmodule p (hpq.trans_eq M₀.finrank_eq.symm) := fun Q ↦ by
    have hQm : Measurable (orthAct Q : Grassmannian n p → Grassmannian n p) :=
      ((continuous_orthAct n p).comp (continuous_const.prodMk continuous_id)).measurable
    have hm1 : Measurable fun L : Grassmannian n p ↦ Ψ (L, orthAct Q M₀) :=
      hΨ.comp (measurable_id.prodMk measurable_const)
    have hm2 : Measurable fun L : Grassmannian n p ↦ Ψ (orthAct Q L, orthAct Q M₀) :=
      hΨ.comp (hQm.prodMk measurable_const)
    rw [lintegral_containedIn_eq_flagSlice hpq hΨ (orthAct Q M₀),
      flagContainedInSlice_orthAct hpq Q M₀, lintegral_map hm1 hQm, flagContainedInSlice,
      lintegral_map hm2 measurable_subtypeVal]
  simp_rw [hstep]
  have hjm : Measurable fun x : Orth n × ContainedIn M₀.toSubmodule p ↦
      Ψ (orthAct x.1 x.2.val, orthAct x.1 M₀) :=
    hΨ.comp ((((continuous_orthAct n p).comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).prodMk
      ((continuous_orthAct n q).comp (continuous_fst.prodMk continuous_const))).measurable)
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  have hconst : ∀ L' : ContainedIn M₀.toSubmodule p,
      ∫⁻ Q, Ψ (orthAct Q L'.val, orthAct Q M₀) ∂orthogonalHaarProbMeasure n =
      ∫⁻ Q, Ψ (orthAct Q L₀, orthAct Q M₀) ∂orthogonalHaarProbMeasure n := fun L' ↦ by
    obtain ⟨R, hRL, hRM⟩ := exists_orthAct_stabilizer_eq ⟨L₀, h₀⟩ L'
    simp_rw [show ∀ Q, Ψ (orthAct Q L'.val, orthAct Q M₀) =
      Ψ (orthAct (Q * R) L₀, orthAct (Q * R) M₀) from fun Q ↦ by
        rw [orthAct_mul, orthAct_mul, hRL, hRM]]
    exact lintegral_mul_right_eq_self (fun Q ↦ Ψ (orthAct Q L₀, orthAct Q M₀)) R
  simp_rw [hconst]; simp

private lemma containing_slice_eq_orthCompl {n r q : ℕ} (hrq : r ≤ q) (hq : q ≤ n)
    {Φ : Grassmannian n r × Grassmannian n q → ℝ≥0∞} (hΦ : Measurable Φ) (H : Grassmannian n r) :
    ∫⁻ K : Containing H.toSubmodule q, Φ (H, K.val)
      ∂containingProbMeasure H.toSubmodule q (H.finrank_eq.trans_le hrq) hq =
    ∫⁻ A : ContainedIn (orthComplEquiv (hrq.trans hq) H).toSubmodule (n - q),
      Φ (H, (orthComplEquiv hq).symm A.val)
      ∂containedInProbMeasure (orthComplEquiv (hrq.trans hq) H).toSubmodule (n - q)
        ((Nat.sub_le_sub_left hrq n).trans_eq
          (orthComplEquiv (hrq.trans hq) H).finrank_eq.symm) := by
  have hnq : n - q ≤ Module.finrank ℝ H.toSubmoduleᗮ :=
    (Nat.sub_le_sub_left hrq n).trans_eq (orthComplEquiv (hrq.trans hq) H).finrank_eq.symm
  have hmp := measurePreserving_orthComplContainingEquiv H.toSubmodule
    (H.finrank_eq.trans_le hrq) hq hnq
  have hmA : Measurable fun A : ContainedIn H.toSubmoduleᗮ (n - q) ↦
      Φ (H, (orthComplEquiv hq).symm A.val) :=
    hΦ.comp (measurable_const.prodMk
      ((orthComplEquiv hq).symm.continuous.measurable.comp measurable_subtypeVal))
  change _ = ∫⁻ A : ContainedIn H.toSubmoduleᗮ (n - q), Φ (H, (orthComplEquiv hq).symm A.val)
    ∂containedInProbMeasure H.toSubmoduleᗮ (n - q) hnq
  rw [← hmp.map_eq, lintegral_map hmA hmp.measurable]
  exact lintegral_congr fun _ ↦ congrArg (fun X ↦ Φ (H, X)) (by
    rw [coe_orthComplContainingEquiv, Homeomorph.symm_apply_apply])

private lemma lintegral_flag_swap {n r q : ℕ} (hrq : r ≤ q) (hq : q ≤ n)
    {Φ : Grassmannian n r × Grassmannian n q → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ H : Grassmannian n r, (∫⁻ K : Containing H.toSubmodule q, Φ (H, K.val)
        ∂containingProbMeasure H.toSubmodule q (H.finrank_eq.trans_le hrq) hq)
      ∂probMeasure n r (hrq.trans hq) =
    ∫⁻ K : Grassmannian n q, (∫⁻ H : ContainedIn K.toSubmodule r, Φ (H.val, K)
        ∂containedInProbMeasure K.toSubmodule r (hrq.trans_eq K.finrank_eq.symm))
      ∂probMeasure n q hq := by
  have hr : r ≤ n := hrq.trans hq; let H₀ := stdCoord n r hr
  obtain ⟨⟨K₀, h₀⟩⟩ := nonempty_containing_iff.mpr ⟨H₀.finrank_eq.trans_le hrq, hq⟩
  let Ψ : Grassmannian n (n - q) × Grassmannian n (n - r) → ℝ≥0∞ := fun p ↦
    Φ ((orthComplEquiv hr).symm p.2, (orthComplEquiv hq).symm p.1)
  have hΨ : Measurable Ψ := hΦ.comp
    (((orthComplEquiv hr).symm.continuous.measurable.comp measurable_snd).prodMk
      ((orthComplEquiv hq).symm.continuous.measurable.comp measurable_fst))
  simp_rw [containing_slice_eq_orthCompl hrq hq hΦ]
  have hLHS : ∫⁻ H : Grassmannian n r,
      (∫⁻ A : ContainedIn (orthComplEquiv hr H).toSubmodule (n - q),
        Φ (H, (orthComplEquiv hq).symm A.val)
        ∂containedInProbMeasure (orthComplEquiv hr H).toSubmodule (n - q)
          ((Nat.sub_le_sub_left hrq n).trans_eq (orthComplEquiv hr H).finrank_eq.symm))
      ∂probMeasure n r hr =
      ∫⁻ B : Grassmannian n (n - r), (∫⁻ A : ContainedIn B.toSubmodule (n - q), Ψ (A.val, B)
        ∂containedInProbMeasure B.toSubmodule (n - q)
          ((Nat.sub_le_sub_left hrq n).trans_eq B.finrank_eq.symm))
        ∂probMeasure n (n - r) (Nat.sub_le n r) := by
    rw [← (measurePreserving_orthComplEquiv hr).map_eq,
      lintegral_map (measurable_lintegral_containedIn (Nat.sub_le_sub_left hrq n)
        (Nat.sub_le n r) hΨ) (orthComplEquiv hr).continuous.measurable]
    exact lintegral_congr fun _ ↦ by simp only [Ψ, Homeomorph.symm_apply_apply]
  rw [hLHS, lintegral_containedIn_eq_orthogonalHaar (Nat.sub_le_sub_left hrq n) (Nat.sub_le n r)
      (L₀ := orthComplEquiv hq K₀) (M₀ := orthComplEquiv hr H₀) (Submodule.orthogonal_le h₀) hΨ,
    lintegral_containedIn_eq_orthogonalHaar hrq hq h₀ hΦ]
  exact lintegral_congr fun _ ↦ by
    simp only [Ψ, ← orthComplEquiv_orthAct, Homeomorph.symm_apply_apply]
end OrthDecompAndFlagSwap

section TupleBlaschkePetkantschin
section PrivateBP
open Grassmannian
private lemma lintegral_orthDecomp_fin_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Submodule ℝ E) {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ v : E, h v ∂volume = ∫⁻ z : Fin 1 → Aᗮ, ∫⁻ u : A, h (u.val + (z 0).val) ∂volume ∂volume := by
  have hm_uz : Measurable fun p : A × Aᗮ ↦ h (p.1.val + p.2.val) :=
    hh.comp ((measurable_subtypeVal.comp measurable_fst).add
      (measurable_subtypeVal.comp measurable_snd))
  rw [← (measurePreserving_orthDecomp A).map_eq,
    lintegral_map hh (measurePreserving_orthDecomp A).measurable,
    lintegral_prod_symm _ hm_uz.aemeasurable, ← (volume_preserving_funUnique (Fin 1) Aᗮ).map_eq,
    lintegral_map (Measurable.lintegral_prod_left' hm_uz)
      (MeasurableEquiv.funUnique (Fin 1) Aᗮ).measurable]; rfl

private lemma lintegral_orthSup_fin_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A B : Submodule ℝ E} (hB : B ≤ Aᗮ)
    {h : E → ℝ≥0∞} (hh : Measurable h) : ∫⁻ v : ↥(A ⊔ B), h v.val ∂volume =
      ∫⁻ z : Fin 1 → B, ∫⁻ u : A, h (u.val + (z 0).val) ∂volume ∂volume := by
  have hhv : Measurable fun v : ↥(A ⊔ B) ↦ h v.val := hh.comp measurable_subtypeVal
  have hm_uz : Measurable fun p : A × B ↦ h (p.1.val + p.2.val) :=
    hh.comp ((measurable_subtypeVal.comp measurable_fst).add
      (measurable_subtypeVal.comp measurable_snd))
  rw [← (measurePreserving_orthSup hB).map_eq,
    lintegral_map hhv (measurePreserving_orthSup hB).measurable,
    lintegral_prod_symm _ hm_uz.aemeasurable, ← (volume_preserving_funUnique (Fin 1) B).map_eq,
    lintegral_map (Measurable.lintegral_prod_left' hm_uz)
      (MeasurableEquiv.funUnique (Fin 1) B).measurable]; rfl

private lemma measurable_lintegral_containedIn_slice {n q m e : ℕ} (hq : q ≤ n)
    (M : Submodule ℝ (Euc n)) {g : (Fin m → M) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun L : ContainedIn M q ↦ ∫⁻ w : Fin m → L.val.toSubmodule,
      g (fun i ↦ ⟨(w i).val, L.property (w i).property⟩) * ofR (tupleGramVol w ^ e) ∂volume := by
  let g_ext : (Fin m → Euc n) → ℝ≥0∞ := fun x ↦
    g (fun i ↦ ⟨M.starProjection (x i), Submodule.starProjection_apply_mem M (x i)⟩) *
      ofR (tupleGramVol x ^ e)
  have hproj : Continuous fun x : Fin m → Euc n ↦ (fun i : Fin m ↦
      (⟨M.starProjection (x i), Submodule.starProjection_apply_mem M (x i)⟩ : M)) :=
    continuous_pi fun i ↦ (M.starProjection.continuous.comp (continuous_apply i)).subtype_mk _
  have hm_ext : Measurable g_ext :=
    (hg.comp hproj.measurable).mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
  have hraw : Measurable fun L : ContainedIn M q ↦
      ∫⁻ y : Fin m → L.val.toSubmodule, g_ext (fun i ↦ (y i).val) ∂volume :=
    (measurable_lintegral_grassmannian_slice (m := m) hq hm_ext).comp measurable_subtypeVal
  have heq : (fun L : ContainedIn M q ↦
        ∫⁻ y : Fin m → L.val.toSubmodule, g_ext (fun i ↦ (y i).val) ∂volume) =
      fun L ↦ ∫⁻ w : Fin m → L.val.toSubmodule,
        g (fun i ↦ ⟨(w i).val, L.property (w i).property⟩) * ofR (tupleGramVol w ^ e) ∂volume :=
    funext fun L ↦ lintegral_congr fun w ↦ by
      have hw : (fun i : Fin m ↦ (⟨M.starProjection (w i).val,
          Submodule.starProjection_apply_mem M (w i).val⟩ : M)) =
              fun i ↦ ⟨(w i).val, L.property (w i).property⟩ :=
        funext fun i ↦ Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (L.property
            (w i).property))
      simp only [g_ext, hw, tupleGramVol_coe_submodule]
  rwa [heq] at hraw

private def embedContainedInSubspaceEquiv {n m p : ℕ} {M : Submodule ℝ (Euc n)}
    (e : Euc m ≃ₗᵢ[ℝ] M) (W : Grassmannian m p) :
    W.toSubmodule ≃ₗᵢ[ℝ] (embedContainedIn e W).val.toSubmodule :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun w ↦ ⟨(e w.val).val, by rw [toSubmodule_embedContainedIn]; exact ⟨w.val,
        w.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      norm_map' := fun w ↦ e.norm_map w.val }
    (W.finrank_eq.trans (embedContainedIn e W).val.finrank_eq.symm)

private lemma lintegral_subspace_bp_of_eq {n d m p : ℕ} (hp : p = m) (hm : m ≤ d)
    (M : Submodule ℝ (Euc n)) (hM : Module.finrank ℝ M = d)
    (hbp : ∀ {h : (Fin m → Euc d) → ℝ≥0∞}, Measurable h → ∫⁻ x : Fin m → Euc d, h x ∂volume =
      ofR (bpSphereConst d m) * ∫⁻ L : Grassmannian d m, (∫⁻ y : Fin m → L.toSubmodule,
        h (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (d - m)) ∂volume) ∂probMeasure d m hm)
    {g : (Fin m → M) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : Fin m → M, g z ∂volume = ofR (bpSphereConst d m) *
      ∫⁻ L : ContainedIn M p, (∫⁻ w : Fin m → L.val.toSubmodule,
        g (fun i ↦ ⟨(w i).val, L.property (w i).property⟩) * ofR (tupleGramVol w ^ (d - m)) ∂volume)
      ∂containedInProbMeasure M p ((hp.trans_le hm).trans_eq hM.symm) := by
  subst p; let e : Euc d ≃ₗᵢ[ℝ] M := ((stdOrthonormalBasis ℝ M).reindex (finCongr hM)).repr.symm
  have hpi_e := measurePreserving_pi_linearIsometryEquiv m e
  have hm_n : m ≤ n := hm.trans ((hM ▸ Submodule.finrank_le M).trans_eq finrank_euclideanSpace_fin)
  have hge : Measurable fun a : Fin m → Euc d ↦ g (fun i ↦ e (a i)) := hg.comp hpi_e.measurable
  rw [← hpi_e.map_eq, lintegral_map hg hpi_e.measurable, hbp hge,
    containedInProbMeasure_eq_map_embedContainedIn e hm (hm.trans_eq hM.symm),
    lintegral_map (measurable_lintegral_containedIn_slice hm_n M hg)
      (embedContainedIn e).continuous.measurable]
  congr 1; refine lintegral_congr fun W ↦ ?_
  let eW := embedContainedInSubspaceEquiv e W
  have hmpW := measurePreserving_pi_linearIsometryEquiv m eW
  have hsub_c : Continuous fun z : Fin m → (embedContainedIn e W).val.toSubmodule ↦
      (fun i : Fin m ↦ (⟨(z i).val, (embedContainedIn e W).property (z i).property⟩ : M)) :=
    continuous_pi fun i ↦ (continuous_subtypeVal.comp (continuous_apply i)).subtype_mk _
  have hmw : Measurable fun z : Fin m → (embedContainedIn e W).val.toSubmodule ↦
      g (fun i ↦ ⟨(z i).val, (embedContainedIn e W).property (z i).property⟩) * ofR
          (tupleGramVol z ^ (d - m)) :=
    (hg.comp hsub_c.measurable).mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
  dsimp only [Function.comp_apply]; rw [← hmpW.map_eq, lintegral_map hmw hmpW.measurable]
  refine lintegral_congr fun y ↦ ?_
  have heW : (fun i : Fin m ↦ (⟨(eW (y i)).val, (embedContainedIn e W).property (eW
      (y i)).property⟩ : M)) =
      fun i ↦ e (y i).val := funext fun _ ↦ Subtype.ext rfl
  have hvol : tupleGramVol (fun i ↦ eW (y i)) = tupleGramVol y :=
    tupleGramVol_comp_linearIsometry eW.toLinearIsometry y
  simp only [heW, hvol]

private lemma lintegral_tuple_bp_step_H {n k : ℕ} (hm : k + 1 ≤ n)
    {f : (Fin (k + 1) → Euc n) → ℝ≥0∞} (hf : Measurable f)
    {Ψ : (Fin k → Euc n) × Grassmannian n (k + 1) → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hΨ_eq : ∀ x K, Ψ (x, K) = ∫⁻ v : K.toSubmodule,
      f (Fin.snoc x v.val) * ofR (tupleGramVol (Fin.snoc x v.val) ^ (n - (k + 1))) ∂volume)
    (H : Grassmannian n k) :
    ∫⁻ y : Fin k → H.toSubmodule, (∫⁻ v : Euc n, f (Fin.snoc (fun i ↦ (y i).val) v) ∂volume) *
      ofR (tupleGramVol y ^ (n - k)) ∂volume = ofR (bpSphereConst (n - k) 1) *
      ∫⁻ K : Containing H.toSubmodule (k + 1), (∫⁻ y : Fin k → H.toSubmodule,
        Ψ (fun i ↦ (y i).val, K.val) * ofR (tupleGramVol y) ∂volume)
      ∂containingProbMeasure H.toSubmodule (k + 1) (H.finrank_eq.trans_le (Nat.le_succ k)) hm := by
  have hjm : Measurable fun p : Containing H.toSubmodule (k + 1) × (Fin k → H.toSubmodule) ↦
      Ψ (fun i ↦ (p.2 i).val, p.1.val) * ofR (tupleGramVol p.2) :=
    (hΨ.comp (((measurable_pi_coe _ k).comp measurable_snd).prodMk
      (measurable_subtypeVal.comp measurable_fst))).mul
      ((measurable_tupleGramVol.comp measurable_snd).ennreal_ofReal)
  rw [lintegral_lintegral_swap hjm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_linearIndependent_volume_of_le_finrank H.finrank_eq.ge] with y hy
  let xy : Fin k → Euc n := fun i ↦ (y i).val
  have hspan_H : Submodule.span ℝ (Set.range xy) = H.toSubmodule := by
    have hmap := congrArg (Submodule.map H.toSubmodule.subtype) (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hy).trans (by rw [Fintype.card_fin, H.finrank_eq])))
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap
  have hd : 1 ≤ n - k := by omega
  have hH_orth : Module.finrank ℝ H.toSubmoduleᗮ = n - k := by
    have h := Submodule.finrank_add_finrank_orthogonal H.toSubmodule
    rw [finrank_euclideanSpace_fin, H.finrank_eq] at h; omega
  let g_orth : (Fin 1 → H.toSubmoduleᗮ) → ℝ≥0∞ := fun z ↦
    ∫⁻ u : H.toSubmodule, f (Fin.snoc xy (u.val + (z 0).val)) ∂volume
  have hg_orth : Measurable g_orth := Measurable.lintegral_prod_left'
    (f := fun p : H.toSubmodule × (Fin 1 →
        H.toSubmoduleᗮ) ↦ f (Fin.snoc xy (p.1.val + (p.2 0).val)))
    (hf.comp (measurable_snoc measurable_const ((measurable_subtypeVal.comp measurable_fst).add
      (measurable_subtypeVal.comp ((measurable_pi_apply 0).comp measurable_snd)))))
  have hp₁ : k + 1 - Module.finrank ℝ H.toSubmodule = 1 := by rw [H.finrank_eq]; omega
  have hf_w : Measurable fun w : Fin (k + 1) → Euc n ↦
      f w * ofR (tupleGramVol w ^ (n - (k + 1))) :=
    hf.mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
  have hf_snoc : Measurable fun v : Euc n ↦ f (Fin.snoc xy v) :=
    hf.comp (measurable_snoc measurable_const measurable_id)
  have hfw_snoc : Measurable fun v : Euc n ↦
      f (Fin.snoc xy v) * ofR (tupleGramVol (Fin.snoc xy v) ^ (n - (k + 1))) :=
    hf_w.comp (measurable_snoc measurable_const measurable_id)
  have hm_K : Measurable fun K : Containing H.toSubmodule (k + 1) ↦ Ψ (xy, K.val) :=
    hΨ.comp (measurable_const.prodMk measurable_subtypeVal)
  rw [lintegral_orthDecomp_fin_one H.toSubmodule hf_snoc,
    lintegral_subspace_bp_of_eq hp₁ hd H.toSubmoduleᗮ hH_orth
      (fun hh ↦ lintegral_line_blaschke_petkantschin hd hh) hg_orth,
    mul_assoc, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; congr 1
  rw [lintegral_containingProbMeasure_eq_containedInProbMeasure H.toSubmodule
      (H.finrank_eq.trans_le (Nat.le_succ k)) hm (by rw [hp₁, hH_orth]; exact hd) hm_K,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ℓ ↦ ?_; rw [hΨ_eq]; dsimp only
  rw [lintegral_orthSup_fin_one ℓ.property hfw_snoc, ← lintegral_mul_const' _ _
      ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w ↦ ?_
  rw [mul_assoc]; simp only [ofR]
  rw [← ENNReal.ofReal_mul (pow_nonneg (tupleGramVol_nonneg w) _)]; dsimp only [g_orth]
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  have hsnoc_vol : tupleGramVol (Fin.snoc xy (u.val + (w 0).val)) = tupleGramVol y * ‖w 0‖ := by
    rw [tupleGramVol_snoc, hspan_H, tupleGramVol_coe_submodule,
      starProjection_orth_add_eq ℓ.property u (w 0), Submodule.norm_coe]
  have hpow_eq : tupleGramVol w ^ (n - k - 1) * tupleGramVol y ^ (n - k) =
      tupleGramVol (Fin.snoc xy (u.val + (w 0).val)) ^ (n - (k + 1)) * tupleGramVol y := by
    rw [tupleGramVol_one, show n - k - 1 = n - (k + 1) by omega,
      show n - k = (n - (k + 1)) + 1 by omega, pow_succ, hsnoc_vol, mul_pow]; ring
  rw [hpow_eq, ENNReal.ofReal_mul (pow_nonneg (tupleGramVol_nonneg _) _), mul_assoc]

private lemma lintegral_tuple_bp_aux :
    ∀ (m n : ℕ), 1 ≤ n → 1 ≤ m → ∀ (hm : m ≤ n) {f : (Fin m → Euc n) → ℝ≥0∞}, Measurable f →
      ∫⁻ x : Fin m → Euc n, f x ∂volume = ofR (bpSphereConst n m) *
        ∫⁻ K : Grassmannian n m, (∫⁻ y : Fin m → K.toSubmodule,
          f (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - m)) ∂volume) ∂probMeasure n m hm := by
  intro m; induction m with
  | zero => intro _ _ hm1; omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · intro n hn _ _ f hf; exact lintegral_line_blaschke_petkantschin hn hf
    · intro n hn _ hm f hf; have hk : k ≤ n := Nat.le_of_succ_le hm
      let f_w : (Fin (k + 1) → Euc n) → ℝ≥0∞ := fun w ↦
        f w * ofR (tupleGramVol w ^ (n - (k + 1)))
      have hf_w : Measurable f_w := hf.mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
      let Ψ : (Fin k → Euc n) × Grassmannian n (k + 1) → ℝ≥0∞ := fun p ↦
        ∫⁻ v : p.2.toSubmodule, f_w (Fin.snoc p.1 v.val) ∂volume
      have hΨ : Measurable Ψ := by
        have hraw := measurable_lintegral_grassmannian_slice_prod hm
          (F := fun q : (Fin k → Euc n) × Grassmannian n (k + 1) × (Fin 1 → Euc n) ↦
            f_w (Fin.snoc q.1 (q.2.2 0))) (hf_w.comp (measurable_snoc measurable_fst
              ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))))
        rwa [show (fun p : (Fin k → Euc n) × Grassmannian n (k + 1) ↦
            ∫⁻ y : Fin 1 → p.2.toSubmodule, f_w (Fin.snoc p.1 (y 0).val) ∂volume) = Ψ from
          funext fun p ↦ by
            have hfv : Measurable fun v : p.2.toSubmodule ↦ f_w (Fin.snoc p.1 v.val) :=
              hf_w.comp (measurable_snoc measurable_const measurable_subtypeVal)
            dsimp only [Ψ]; rw [← (volume_preserving_funUnique (Fin 1) p.2.toSubmodule).map_eq,
              lintegral_map hfv (MeasurableEquiv.funUnique (Fin 1) p.2.toSubmodule).measurable]
            rfl] at hraw
      let Φ : Grassmannian n k × Grassmannian n (k + 1) → ℝ≥0∞ := fun p ↦
        ∫⁻ y : Fin k → p.1.toSubmodule, Ψ (fun i ↦ (y i).val, p.2) * ofR (tupleGramVol y) ∂volume
      have hΦ : Measurable Φ := by
        have hF : Measurable fun q : Grassmannian n (k + 1) × Grassmannian n k × (Fin k → Euc n) ↦
            Ψ (q.2.2, q.1) * ofR (tupleGramVol q.2.2) :=
          (hΨ.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).mul
            ((measurable_tupleGramVol.comp (measurable_snd.comp measurable_snd)).ennreal_ofReal)
        simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, tupleGramVol_coe_submodule]
          using (measurable_lintegral_grassmannian_slice_prod hk hF).comp measurable_swap
      have hstep_K : ∀ K : Grassmannian n (k + 1), ofR (bpSphereConst (k + 1) k) *
            (∫⁻ H : ContainedIn K.toSubmodule k, Φ (H.val, K)
              ∂containedInProbMeasure K.toSubmodule k
                ((Nat.le_succ k).trans_eq K.finrank_eq.symm)) =
          ∫⁻ y : Fin (k + 1) → K.toSubmodule,
            f (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - (k + 1))) ∂volume := by
        intro K; let gK : (Fin k → K.toSubmodule) → ℝ≥0∞ := fun y ↦ Ψ (fun i ↦ (y i).val, K)
        have hgK : Measurable gK := hΨ.comp ((measurable_pi_coe _ k).prodMk measurable_const)
        have hbpK := lintegral_subspace_bp_of_eq rfl (Nat.le_succ k) K.toSubmodule K.finrank_eq
          (fun hh ↦ ih (k + 1) (Nat.succ_pos k) hk1 (Nat.le_succ k) hh) hgK
        rw [Nat.add_sub_cancel_left k 1] at hbpK; simp only [pow_one] at hbpK; rw [← hbpK]
        have hfw_sub : Measurable fun y : Fin (k + 1) → K.toSubmodule ↦ f_w (fun i ↦ (y i).val) :=
          hf_w.comp (measurable_pi_coe _ (k + 1))
        have hsnoc_sub : ∀ (y : Fin k → K.toSubmodule) (v : K.toSubmodule),
            (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ K.toSubmodule) y v i).val) =
              Fin.snoc (fun i ↦ (y i).val) v.val :=
          fun y v ↦ funext fun i ↦ i.lastCases (by simp) fun _ ↦ by simp
        dsimp only [gK, Ψ]; simp_rw [← hsnoc_sub]; rw [← lintegral_pi_snoc k hfw_sub]
        exact lintegral_congr fun y ↦ by dsimp only [f_w]; rw [tupleGramVol_coe_submodule]
      have hf_int : Measurable fun x : Fin k → Euc n ↦ ∫⁻ v : Euc n, f (Fin.snoc x v) ∂volume :=
        Measurable.lintegral_prod_right' (f := fun p : (Fin k → Euc n) × Euc n ↦
          f (Fin.snoc p.1 p.2)) (hf.comp (measurable_snoc measurable_fst measurable_snd))
      rw [lintegral_pi_snoc k hf, ih n hn hk1 hk hf_int]
      simp_rw [lintegral_tuple_bp_step_H hm hf hΨ (fun _ _ ↦ rfl)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        lintegral_flag_swap (Nat.le_succ k) hm hΦ]
      have hconst_eq : bpSphereConst n k * bpSphereConst (n - k) 1 =
          bpSphereConst n (k + 1) * bpSphereConst (k + 1) k := by
        have hrec := bpSphereConst_pred_mul_div (n := n) (m := k + 1) (Nat.succ_pos k) hm
        rwa [Nat.add_sub_cancel, show n - (k + 1) + 1 = n - k by omega, sphereArea_one,
          ← bpSphereConst_one (by omega : 1 ≤ n - k),
          div_eq_iff (bpSphereConst_ne_zero (k + 1) k)] at hrec
      simp only [ofR]; rw [← ENNReal.ofReal_mul (bpSphereConst_nonneg n k), hconst_eq,
        ENNReal.ofReal_mul (bpSphereConst_nonneg n (k + 1)), mul_assoc,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [ofR] at hstep_K; simp_rw [hstep_K]
end PrivateBP

/-- Classical tuple Blaschke–Petkantschin formula (`lintegral` form) on `(ℝ^n)^m`. -/
theorem lintegral_tuple_blaschke_petkantschin {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ n)
    {f : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin m → EuclideanSpace ℝ (Fin n), f x ∂volume =
      ENNReal.ofReal (bpSphereConst n m) *
        ∫⁻ K : Grassmannian n m,
          (∫⁻ y : Fin m → K.toSubmodule,
            f (fun i ↦ (y i).val) * ENNReal.ofReal (tupleGramVol y ^ (n - m)) ∂volume)
          ∂Grassmannian.probMeasure n m hm :=
  lintegral_tuple_bp_aux m n hn hm1 hm hf

/-- Classical tuple Blaschke–Petkantschin formula (Bochner `integral` form). -/
theorem integral_tuple_blaschke_petkantschin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ n)
    {f : (Fin m → EuclideanSpace ℝ (Fin n)) → F} (hf : Integrable f volume) :
    ∫ x : Fin m → EuclideanSpace ℝ (Fin n), f x ∂volume =
      bpSphereConst n m •
        ∫ K : Grassmannian n m,
          (∫ y : Fin m → K.toSubmodule,
            tupleGramVol y ^ (n - m) • f (fun i ↦ (y i).val) ∂volume)
          ∂Grassmannian.probMeasure n m hm := by
  let X := Fin m → Euc n
  let μK (K : Grassmannian n m) : Measure (Fin m → K.toSubmodule) :=
    (volume : Measure (Fin m → K.toSubmodule)).withDensity fun y ↦ ofR (tupleGramVol y ^ (n - m))
  let η_fun (K : Grassmannian n m) : Measure X :=
    ofR (bpSphereConst n m) • (μK K).map (fun y i ↦ (y i).val)
  have hη_apply : ∀ (s : Set X) (_ : MeasurableSet s) (K : Grassmannian n m),
      η_fun K s = ofR (bpSphereConst n m) * ∫⁻ y : Fin m → K.toSubmodule,
        s.indicator 1 (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - m)) ∂volume := by
    intro s hs K
    have hcoe_m : Measurable (fun y : Fin m → K.toSubmodule ↦ (fun i ↦ (y i).val : X)) :=
      measurable_pi_coe _ m
    rw [smul_apply, smul_eq_mul, Measure.map_apply hcoe_m hs, withDensity_apply _ (hcoe_m hs),
      ← lintegral_indicator (hcoe_m hs)]
    congr 1; refine lintegral_congr fun y ↦ ?_
    by_cases hy : (fun i ↦ (y i).val : X) ∈ s <;> simp [hy]
  have hslice_ind : ∀ {s : Set X}, MeasurableSet s → Measurable fun K : Grassmannian n m ↦
      ∫⁻ y : Fin m → K.toSubmodule,
        s.indicator 1 (fun i ↦ (y i).val) * ofR (tupleGramVol y ^ (n - m)) ∂volume := by
    intro s hs
    simpa only [tupleGramVol_coe_submodule] using measurable_lintegral_grassmannian_slice hm
      (h := fun x : X ↦ s.indicator 1 x * ofR (tupleGramVol x ^ (n - m)))
      ((measurable_one.indicator hs).mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal))
  have hη_meas : Measurable η_fun := Measure.measurable_of_measurable_coe η_fun fun s hs ↦ by
    simp_rw [hη_apply s hs]; exact (hslice_ind hs).const_mul _
  let η : ProbabilityTheory.Kernel (Grassmannian n m) X := ⟨η_fun, hη_meas⟩
  let κ₀ := ProbabilityTheory.Kernel.const Unit (Grassmannian.probMeasure n m hm)
  have hcomp_eq : (η ∘ₖ κ₀) () = (volume : Measure X) := Measure.ext fun s hs ↦ by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply,
      Measure.bind_apply hs η.measurable.aemeasurable]
    change ∫⁻ K, η_fun K s ∂Grassmannian.probMeasure n m hm = volume s; simp_rw [hη_apply s hs]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_tuple_blaschke_petkantschin hn hm1 hm (measurable_one.indicator hs),
      lintegral_indicator_one hs]
  have hf' : Integrable f ((η ∘ₖ κ₀) ()) := hcomp_eq.symm ▸ hf
  have hint := ProbabilityTheory.Kernel.integral_comp hf'
  rw [hcomp_eq, ProbabilityTheory.Kernel.const_apply] at hint; rw [hint, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun K ↦ ?_)
  have hemb : MeasurableEmbedding (fun y : Fin m → K.toSubmodule ↦ (fun i ↦ (y i).val : X)) :=
    (Isometry.of_dist_eq fun _ _ ↦ by
      simp [dist_pi_def, Subtype.nnDist_eq]).isClosedEmbedding.measurableEmbedding
  change ∫ x, f x ∂(ofR (bpSphereConst n m) • (μK K).map (fun y i ↦ (y i).val)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (bpSphereConst_nonneg n m), hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [ofR]; rw [ENNReal.toReal_ofReal (pow_nonneg (tupleGramVol_nonneg y) _)]

/-- Real-valued Bochner specialization of `integral_tuple_blaschke_petkantschin`. -/
theorem integral_real_tuple_blaschke_petkantschin {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hm : m ≤ n) {f : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ} (hf : Integrable f volume) :
    ∫ x : Fin m → EuclideanSpace ℝ (Fin n), f x ∂volume =
      bpSphereConst n m *
        ∫ K : Grassmannian n m,
          (∫ y : Fin m → K.toSubmodule,
            f (fun i ↦ (y i).val) * tupleGramVol y ^ (n - m) ∂volume)
          ∂Grassmannian.probMeasure n m hm := by
  rw [integral_tuple_blaschke_petkantschin hn hm1 hm hf, smul_eq_mul]
  simp_rw [smul_eq_mul, mul_comm (tupleGramVol _ ^ _)]
end TupleBlaschkePetkantschin

end EuclideanSpace

end
