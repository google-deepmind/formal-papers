module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward

/-!
# Bundled Parabolic Cauchy and Terminal-Data Operators

This module constructs the bundled forward Cauchy and backward terminal-data continuous linear
operators on order-two parabolic Hölder spaces `ParabolicC2HolderSpace α E F ht` over closed
space-time slabs `E × [t₀, t₁]` (`α ≤ 1`, `t₀ < t₁`), together with their operator-norm and
coordinate-sum Lipschitz bounds, degenerate-elliptic injectivity, and reusable inverse-stability
lemmas:

1. **General Banach-valued bundled operators**: `cauchyDataL` pairs `parabolicOperatorL` with
   `spatialTraceL` at `t₀`, and `terminalDataL` pairs `backwardParabolicOperatorL` with
   `spatialTraceL` at `t₁`, with operator norm bound `1 + ‖A‖ + 24 (‖B‖ + ‖C‖)` and Lipschitz
   dependence on `(A, B, C)`.
2. **Euclidean scalar-coefficient bundled operators**: `euclideanCauchyDataL` and
   `euclideanTerminalDataL` specialize to coordinate Hölder coefficients `(a, b, c)` on
   `EuclideanSpace ℝ ι × [t₀, t₁]` with coordinate-sum operator-norm and Lipschitz bounds and
   degenerate-elliptic injectivity (`injective_euclideanCauchyDataL`,
   `injective_euclideanTerminalDataL`).
3. **Shared inverse-stability and coefficient-bound helpers**:
   `continuousOn_inverse_of_coeff_lipschitz`, `symm_bounds_of_parabolic_le`,
   `symm_sub_le_of_parabolic_opNorm`, `coeff_bounds_of_tuple`, and `quadraticForm'_le_card_sq_mul`
   supply the common analytic steps for both the forward Cauchy and backward terminal-value Banach
   isomorphisms.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.cauchyDataL`, `TauCeti.ParabolicC2HolderSpace.terminalDataL`,
  `TauCeti.ParabolicC2HolderSpace.norm_cauchyDataL_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_cauchyDataL_sub_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_terminalDataL_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_terminalDataL_sub_le`.
* `TauCeti.ParabolicC2HolderSpace.euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.euclideanTerminalDataL`,
  `TauCeti.ParabolicC2HolderSpace.norm_euclideanCauchyDataL_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_euclideanCauchyDataL_sub_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_euclideanTerminalDataL_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_euclideanTerminalDataL_sub_le`,
  `TauCeti.ParabolicC2HolderSpace.injective_euclideanCauchyDataL`,
  `TauCeti.ParabolicC2HolderSpace.injective_euclideanTerminalDataL`.
* `TauCeti.ParabolicC2HolderSpace.continuousOn_inverse_of_coeff_lipschitz`,
  `TauCeti.ParabolicC2HolderSpace.symm_bounds_of_parabolic_le`,
  `TauCeti.ParabolicC2HolderSpace.symm_sub_le_of_parabolic_opNorm`,
  `TauCeti.ParabolicC2HolderSpace.coeff_bounds_of_tuple`,
  `TauCeti.ParabolicC2HolderSpace.quadraticForm'_le_card_sq_mul`.
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction Topology

/-! ### Bundled Forward Cauchy and Backward Terminal-Data Operators -/

section GeneralDataOperators

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

/-- Local shortcut for Hessian norm synthesis in second-order operator coefficient spaces. -/
local instance instNormedAddCommGroupHessianCauchy :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

/-- Local shortcut for scalar operations on Hessians in second-order operator coefficient spaces. -/
local instance instNormedSpaceHessianCauchy :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

private lemma norm_prod_spatialTraceL_le
    {P : ParabolicC2HolderSpace α E F ht →L[ℝ] HolderSpace α (slab (E := E) t₀ t₁) F}
    {K : ℝ} (hK1 : 1 ≤ K) (hP : ‖P‖ ≤ K) (t : Icc t₀ t₁) :
    ‖P.prod (spatialTraceL t)‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hK1) fun u ↦ ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  exact max_le (P.le_of_opNorm_le hP u)
    ((u.norm_spatialTraceL_le t).trans (le_mul_of_one_le_left (norm_nonneg u) hK1))

private lemma norm_prod_sub_prod_le
    (P P' : ParabolicC2HolderSpace α E F ht →L[ℝ] HolderSpace α (slab (E := E) t₀ t₁) F)
    (T : ParabolicC2HolderSpace α E F ht →L[ℝ] CkHolderSpace 2 α E F) :
    ‖P.prod T - P'.prod T‖ ≤ ‖P - P'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  rw [_root_.sub_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
  exact max_le ((P - P').le_of_opNorm_le le_rfl u) (mul_nonneg (norm_nonneg _) (norm_nonneg u))

/-- Bundled forward Cauchy data operator `u ↦ (parabolicOperatorL hα A B C u, spatialTraceL t₀ u)`
from `ParabolicC2HolderSpace α E F ht` (`α ≤ 1`, `t₀ < t₁`) to
`HolderSpace α (slab t₀ t₁) F × CkHolderSpace 2 α E F`. -/
def cauchyDataL (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F)) :
    ParabolicC2HolderSpace α E F ht →L[ℝ]
      HolderSpace α (slab (E := E) t₀ t₁) F × CkHolderSpace 2 α E F :=
  (parabolicOperatorL hα A B C).prod (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩)

/-- Bundled backward terminal-data operator
`u ↦ (backwardParabolicOperatorL hα A B C u, spatialTraceL t₁ u)` from
`ParabolicC2HolderSpace α E F ht` (`α ≤ 1`, `t₀ < t₁`) to
`HolderSpace α (slab t₀ t₁) F × CkHolderSpace 2 α E F`. -/
def terminalDataL (hα : α ≤ 1)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F)) :
    ParabolicC2HolderSpace α E F ht →L[ℝ]
      HolderSpace α (slab (E := E) t₀ t₁) F × CkHolderSpace 2 α E F :=
  (backwardParabolicOperatorL hα A B C).prod (spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩)

variable (hα : α ≤ 1)
  {A A' : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F)}
  {B B' : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F)}
  {C C' : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F)}

/-- Definitional unfolding of `cauchyDataL` as the product of `parabolicOperatorL` and the initial
`spatialTraceL` at `t₀`. -/
theorem cauchyDataL_def : cauchyDataL (ht := ht) hα A B C =
    (parabolicOperatorL hα A B C).prod (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩) := by rfl

/-- Applying `cauchyDataL` to `u` yields `(parabolicOperatorL hα A B C u, spatialTraceL t₀ u)`. -/
@[simp, grind =] theorem cauchyDataL_apply (u : ParabolicC2HolderSpace α E F ht) :
    cauchyDataL hα A B C u =
      (parabolicOperatorL hα A B C u, spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u) := by
  rw [cauchyDataL_def, ContinuousLinearMap.prod_apply]

/-- Composing `cauchyDataL` with the first product projection recovers `parabolicOperatorL`. -/
@[simp] theorem cauchyDataL_fst :
    (ContinuousLinearMap.fst ℝ (HolderSpace α (slab (E := E) t₀ t₁) F)
      (CkHolderSpace 2 α E F)).comp (cauchyDataL (ht := ht) hα A B C) =
      parabolicOperatorL hα A B C := by ext u p; simp

/-- Composing `cauchyDataL` with the second product projection recovers the initial
`spatialTraceL` at `t₀`. -/
@[simp] theorem cauchyDataL_snd :
    (ContinuousLinearMap.snd ℝ (HolderSpace α (slab (E := E) t₀ t₁) F)
      (CkHolderSpace 2 α E F)).comp (cauchyDataL (ht := ht) hα A B C) =
      spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ := by ext u x; simp

/-- The first coordinate of `cauchyDataL hα A B C u` is `parabolicOperatorL hα A B C u`. -/
theorem cauchyDataL_fst_apply (u : ParabolicC2HolderSpace α E F ht) :
    (cauchyDataL hα A B C u).1 = parabolicOperatorL hα A B C u := by rw [cauchyDataL_apply]

/-- The second coordinate of `cauchyDataL hα A B C u` is the initial trace `spatialTraceL t₀ u`. -/
theorem cauchyDataL_snd_apply (u : ParabolicC2HolderSpace α E F ht) :
    (cauchyDataL hα A B C u).2 = spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u := by simp

/-- Operator norm bound for `cauchyDataL`: `‖cauchyDataL hα A B C‖ ≤ 1 + ‖A‖ + 24 (‖B‖ + ‖C‖)`. -/
theorem norm_cauchyDataL_le :
    ‖cauchyDataL (ht := ht) hα A B C‖ ≤ 1 + ‖A‖ + 24 * (‖B‖ + ‖C‖) := by
  rw [cauchyDataL_def]
  exact norm_prod_spatialTraceL_le (by linarith [norm_nonneg A, norm_nonneg B, norm_nonneg C])
    (norm_parabolicOperatorL_le hα) _

/-- Lipschitz dependence of `cauchyDataL` on operator-valued Hölder coefficients. -/
theorem norm_cauchyDataL_sub_le :
    ‖cauchyDataL (ht := ht) hα A B C - cauchyDataL hα A' B' C'‖ ≤
      ‖A - A'‖ + 24 * (‖B - B'‖ + ‖C - C'‖) := by
  rw [cauchyDataL_def, cauchyDataL_def]
  exact (norm_prod_sub_prod_le _ _ _).trans (norm_parabolicOperatorL_sub_le hα)

/-- Definitional unfolding of `terminalDataL` as the product of `backwardParabolicOperatorL` and
the terminal `spatialTraceL` at `t₁`. -/
theorem terminalDataL_def : terminalDataL (ht := ht) hα A B C =
    (backwardParabolicOperatorL hα A B C).prod (spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩) := by
  rfl

/-- Applying `terminalDataL` to `u` yields
`(backwardParabolicOperatorL hα A B C u, spatialTraceL t₁ u)`. -/
@[simp, grind =] theorem terminalDataL_apply (u : ParabolicC2HolderSpace α E F ht) :
    terminalDataL hα A B C u =
      (backwardParabolicOperatorL hα A B C u, spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u) := by
  rw [terminalDataL_def, ContinuousLinearMap.prod_apply]

/-- Composing `terminalDataL` with the first product projection recovers
`backwardParabolicOperatorL`. -/
@[simp] theorem terminalDataL_fst :
    (ContinuousLinearMap.fst ℝ (HolderSpace α (slab (E := E) t₀ t₁) F)
      (CkHolderSpace 2 α E F)).comp (terminalDataL (ht := ht) hα A B C) =
      backwardParabolicOperatorL hα A B C := by ext u p; simp

/-- Composing `terminalDataL` with the second product projection recovers the terminal
`spatialTraceL` at `t₁`. -/
@[simp] theorem terminalDataL_snd :
    (ContinuousLinearMap.snd ℝ (HolderSpace α (slab (E := E) t₀ t₁) F)
      (CkHolderSpace 2 α E F)).comp (terminalDataL (ht := ht) hα A B C) =
      spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ := by ext u x; simp

/-- The first coordinate of `terminalDataL hα A B C u` is
`backwardParabolicOperatorL hα A B C u`. -/
theorem terminalDataL_fst_apply (u : ParabolicC2HolderSpace α E F ht) :
    (terminalDataL hα A B C u).1 = backwardParabolicOperatorL hα A B C u := by simp

/-- The second coordinate of `terminalDataL hα A B C u` is the terminal trace
`spatialTraceL t₁ u`. -/
theorem terminalDataL_snd_apply (u : ParabolicC2HolderSpace α E F ht) :
    (terminalDataL hα A B C u).2 = spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u := by simp

/-- Operator norm bound: `‖terminalDataL hα A B C‖ ≤ 1 + ‖A‖ + 24 (‖B‖ + ‖C‖)`. -/
theorem norm_terminalDataL_le :
    ‖terminalDataL (ht := ht) hα A B C‖ ≤ 1 + ‖A‖ + 24 * (‖B‖ + ‖C‖) := by
  rw [terminalDataL_def]
  exact norm_prod_spatialTraceL_le (by linarith [norm_nonneg A, norm_nonneg B, norm_nonneg C])
    (norm_backwardParabolicOperatorL_le hα) _

/-- Lipschitz dependence of `terminalDataL` on operator-valued Hölder coefficients. -/
theorem norm_terminalDataL_sub_le :
    ‖terminalDataL (ht := ht) hα A B C - terminalDataL hα A' B' C'‖ ≤
      ‖A - A'‖ + 24 * (‖B - B'‖ + ‖C - C'‖) := by
  rw [terminalDataL_def, terminalDataL_def]
  exact (norm_prod_sub_prod_le _ _ _).trans (norm_backwardParabolicOperatorL_sub_le hα)

end GeneralDataOperators

/-! ### Coordinate Coefficient Helpers and Euclidean Bundled Data Operators -/

section EuclideanCoeffBounds

variable {α : ℝ≥0}

private lemma norm_lsmul_const_apply_le {X G : Type*} [MetricSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : HolderSpace α X ℝ) {L : G} (hL : ‖L‖ ≤ 1) :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ f (HolderSpace.const L)‖ ≤ ‖f‖ := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le f (HolderSpace.const L)
  have hmf : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := G)‖ * ‖f‖ ≤ 1 * ‖f‖ :=
    mul_le_mul_of_nonneg_right ContinuousLinearMap.opNorm_lsmul_le (norm_nonneg f)
  have hconst : ‖HolderSpace.const (α := α) (X := X) L‖ ≤ 1 :=
    (HolderSpace.norm_const_le L).trans hL
  exact h1.trans ((mul_le_mul hmf hconst (norm_nonneg _) (by positivity)).trans_eq (by ring))

private lemma norm_euclideanZerothOrderCoeff_le_norm {ι : Type*} [Fintype ι] {t₀ t₁ : ℝ}
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ‖euclideanZerothOrderCoeff c‖ ≤ ‖c‖ := by
  have heq : euclideanZerothOrderCoeff c = (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ c
      (HolderSpace.const (ContinuousLinearMap.id ℝ ℝ)) :=
    HolderSpace.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
  rw [heq]; exact norm_lsmul_const_apply_le c ContinuousLinearMap.norm_id_le

end EuclideanCoeffBounds

section EuclideanDataOperators

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

private local instance : NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private lemma norm_euclideanSecondOrderCoeff_le_sum
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ‖euclideanSecondOrderCoeff a‖ ≤ ∑ i, ∑ j, ‖a i j‖ := by
  let ev (i j : ι) : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
  have hev (i j : ι) : ‖ev i j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ by
    simpa [ev, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1] using
      H.le_opNorm₂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have heq : euclideanSecondOrderCoeff a =
      ∑ i, ∑ j, (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (a i j) (HolderSpace.const (ev i j)) :=
    HolderSpace.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ev]
  rw [heq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ norm_lsmul_const_apply_le (a i j) (hev i j)))

private lemma norm_euclideanFirstOrderCoeff_le_sum
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ‖euclideanFirstOrderCoeff b‖ ≤ ∑ i, ‖b i‖ := by
  let ev (i : ι) : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hev (i : ι) : ‖ev i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [ev, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1] using
      v.le_opNorm (EuclideanSpace.single i 1)
  have heq : euclideanFirstOrderCoeff b =
      ∑ i, (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (b i) (HolderSpace.const (ev i)) :=
    HolderSpace.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [ev]
  rw [heq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    norm_lsmul_const_apply_le (b i) (hev i))

private lemma norm_euclideanCoeff_sub_sum_le
    (a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ‖euclideanSecondOrderCoeff a - euclideanSecondOrderCoeff a'‖ +
      24 * (‖euclideanFirstOrderCoeff b - euclideanFirstOrderCoeff b'‖ +
        ‖euclideanZerothOrderCoeff c - euclideanZerothOrderCoeff c'‖) ≤
      ∑ i, ∑ j, ‖a i j - a' i j‖ + 24 * ∑ i, ‖b i - b' i‖ + 24 * ‖c - c'‖ := by
  rw [← euclideanSecondOrderCoeff_sub, ← euclideanFirstOrderCoeff_sub,
    ← euclideanZerothOrderCoeff_sub]
  have hA : ‖euclideanSecondOrderCoeff (a - a')‖ ≤ ∑ i, ∑ j, ‖a i j - a' i j‖ := by
    simpa only [Pi.sub_apply] using norm_euclideanSecondOrderCoeff_le_sum (a - a')
  have hB : ‖euclideanFirstOrderCoeff (b - b')‖ ≤ ∑ i, ‖b i - b' i‖ := by
    simpa only [Pi.sub_apply] using norm_euclideanFirstOrderCoeff_le_sum (b - b')
  linarith [norm_euclideanZerothOrderCoeff_le_norm (c - c')]

/-- Bundled forward Cauchy data operator
`u ↦ (euclideanParabolicOperatorL hα a b c u, spatialTraceL t₀ u)` on `ℝⁿ × [t₀, t₁]`. -/
def euclideanCauchyDataL (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ :=
  cauchyDataL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
    (euclideanZerothOrderCoeff c)

/-- Bundled backward terminal-data operator
`u ↦ (euclideanBackwardParabolicOperatorL hα a b c u, spatialTraceL t₁ u)` on `ℝⁿ × [t₀, t₁]`. -/
def euclideanTerminalDataL (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ :=
  terminalDataL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
    (euclideanZerothOrderCoeff c)

variable (hα : α ≤ 1)
  {a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {b b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
  {c c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}

/-- Definitional unfolding of `euclideanCauchyDataL` in terms of `cauchyDataL` and the Euclidean
coordinate coefficient maps. -/
theorem euclideanCauchyDataL_def : euclideanCauchyDataL (ht := ht) hα a b c =
    cauchyDataL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
      (euclideanZerothOrderCoeff c) := by rfl

/-- `euclideanCauchyDataL` is the product of `euclideanParabolicOperatorL` and `spatialTraceL`. -/
theorem euclideanCauchyDataL_eq_prod : euclideanCauchyDataL (ht := ht) hα a b c =
    (euclideanParabolicOperatorL hα a b c).prod (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩) := by
  rw [euclideanCauchyDataL_def, cauchyDataL_def, ← euclideanParabolicOperatorL_def]

/-- Applying `euclideanCauchyDataL` to `u` yields
`(euclideanParabolicOperatorL hα a b c u, spatialTraceL t₀ u)`. -/
@[simp, grind =] theorem euclideanCauchyDataL_apply
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    euclideanCauchyDataL hα a b c u =
      (euclideanParabolicOperatorL hα a b c u, spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u) := by
  rw [euclideanCauchyDataL_eq_prod, ContinuousLinearMap.prod_apply]

/-- Composing `euclideanCauchyDataL` with the first product projection recovers
`euclideanParabolicOperatorL`. -/
@[simp] theorem euclideanCauchyDataL_fst :
    (ContinuousLinearMap.fst ℝ (HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)).comp (euclideanCauchyDataL (ht := ht) hα a b c) =
      euclideanParabolicOperatorL hα a b c := by ext u p; simp

/-- Composing `euclideanCauchyDataL` with the second product projection recovers the initial
`spatialTraceL` at `t₀`. -/
@[simp] theorem euclideanCauchyDataL_snd :
    (ContinuousLinearMap.snd ℝ (HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)).comp (euclideanCauchyDataL (ht := ht) hα a b c) =
      spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ := by ext u x; simp

/-- Operator norm bound for `euclideanCauchyDataL` in terms of coordinate coefficient norms. -/
theorem norm_euclideanCauchyDataL_le :
    ‖euclideanCauchyDataL (ht := ht) hα a b c‖ ≤
      1 + ∑ i, ∑ j, ‖a i j‖ + 24 * ∑ i, ‖b i‖ + 24 * ‖c‖ := by
  rw [euclideanCauchyDataL_def]
  linarith [norm_cauchyDataL_le (ht := ht) hα (A := euclideanSecondOrderCoeff a)
      (B := euclideanFirstOrderCoeff b) (C := euclideanZerothOrderCoeff c),
    norm_euclideanSecondOrderCoeff_le_sum a, norm_euclideanFirstOrderCoeff_le_sum b,
    norm_euclideanZerothOrderCoeff_le_norm c]

/-- Coordinate-sum Lipschitz bound for `euclideanCauchyDataL` in operator norm. -/
theorem norm_euclideanCauchyDataL_sub_le :
    ‖euclideanCauchyDataL (ht := ht) hα a b c - euclideanCauchyDataL hα a' b' c'‖ ≤
      ∑ i, ∑ j, ‖a i j - a' i j‖ + 24 * ∑ i, ‖b i - b' i‖ + 24 * ‖c - c'‖ :=
  (norm_cauchyDataL_sub_le hα).trans (norm_euclideanCoeff_sub_sum_le a a' b b' c c')

/-- Definitional unfolding of `euclideanTerminalDataL` in terms of `terminalDataL` and the
Euclidean coordinate coefficient maps. -/
theorem euclideanTerminalDataL_def : euclideanTerminalDataL (ht := ht) hα a b c =
    terminalDataL hα (euclideanSecondOrderCoeff a) (euclideanFirstOrderCoeff b)
      (euclideanZerothOrderCoeff c) := by rfl

/-- `euclideanTerminalDataL` is the product of `euclideanBackwardParabolicOperatorL` and
`spatialTraceL`. -/
theorem euclideanTerminalDataL_eq_prod : euclideanTerminalDataL (ht := ht) hα a b c =
    (euclideanBackwardParabolicOperatorL hα a b c).prod
      (spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩) := by
  rw [euclideanTerminalDataL_def, terminalDataL_def, ← euclideanBackwardParabolicOperatorL_def]

/-- Applying `euclideanTerminalDataL` to `u` yields
`(euclideanBackwardParabolicOperatorL hα a b c u, spatialTraceL t₁ u)`. -/
@[simp, grind =] theorem euclideanTerminalDataL_apply
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    euclideanTerminalDataL hα a b c u =
      (euclideanBackwardParabolicOperatorL hα a b c u,
        spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ u) := by
  rw [euclideanTerminalDataL_eq_prod, ContinuousLinearMap.prod_apply]

/-- Composing `euclideanTerminalDataL` with the first product projection recovers
`euclideanBackwardParabolicOperatorL`. -/
@[simp] theorem euclideanTerminalDataL_fst :
    (ContinuousLinearMap.fst ℝ (HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)).comp
        (euclideanTerminalDataL (ht := ht) hα a b c) =
      euclideanBackwardParabolicOperatorL hα a b c := by ext u p; simp

/-- Composing `euclideanTerminalDataL` with the second product projection recovers the terminal
`spatialTraceL` at `t₁`. -/
@[simp] theorem euclideanTerminalDataL_snd :
    (ContinuousLinearMap.snd ℝ (HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
      (CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)).comp
        (euclideanTerminalDataL (ht := ht) hα a b c) =
      spatialTraceL ⟨t₁, right_mem_Icc.2 ht.le⟩ := by ext u x; simp

/-- Operator norm bound for `euclideanTerminalDataL` in terms of coordinate coefficient norms. -/
theorem norm_euclideanTerminalDataL_le :
    ‖euclideanTerminalDataL (ht := ht) hα a b c‖ ≤
      1 + ∑ i, ∑ j, ‖a i j‖ + 24 * ∑ i, ‖b i‖ + 24 * ‖c‖ := by
  rw [euclideanTerminalDataL_def]
  linarith [norm_terminalDataL_le (ht := ht) hα (A := euclideanSecondOrderCoeff a)
      (B := euclideanFirstOrderCoeff b) (C := euclideanZerothOrderCoeff c),
    norm_euclideanSecondOrderCoeff_le_sum a, norm_euclideanFirstOrderCoeff_le_sum b,
    norm_euclideanZerothOrderCoeff_le_norm c]

/-- Coordinate-sum Lipschitz bound for `euclideanTerminalDataL` in operator norm. -/
theorem norm_euclideanTerminalDataL_sub_le :
    ‖euclideanTerminalDataL (ht := ht) hα a b c - euclideanTerminalDataL hα a' b' c'‖ ≤
      ∑ i, ∑ j, ‖a i j - a' i j‖ + 24 * ∑ i, ‖b i - b' i‖ + 24 * ‖c - c'‖ :=
  (norm_terminalDataL_sub_le hα).trans (norm_euclideanCoeff_sub_sum_le a a' b b' c c')

/-- Degenerate-elliptic uniqueness (`0 ≤ (a p).toQuadraticForm' ξ`) for `euclideanCauchyDataL`. -/
theorem injective_euclideanCauchyDataL
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    Function.Injective (euclideanCauchyDataL (ht := ht) hα a b c) := fun _ _ huv ↦ by
  rw [euclideanCauchyDataL_apply, euclideanCauchyDataL_apply, Prod.mk.injEq] at huv
  exact eq_of_euclideanParabolicOperatorL_eq hα ha huv.1 fun x ↦ by
    simpa only [spatialTraceL_apply] using congrArg (fun g ↦ g x) huv.2

/-- Degenerate-elliptic uniqueness (`0 ≤ (a p).toQuadraticForm' ξ`) for `euclideanTerminalDataL`. -/
theorem injective_euclideanTerminalDataL
    (ha : ∀ p (ξ : EuclideanSpace ℝ ι), 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    Function.Injective (euclideanTerminalDataL (ht := ht) hα a b c) := fun _ _ huv ↦ by
  rw [euclideanTerminalDataL_apply, euclideanTerminalDataL_apply, Prod.mk.injEq] at huv
  exact eq_of_euclideanBackwardParabolicOperatorL_eq hα ha huv.1 fun x ↦ by
    simpa only [spatialTraceL_apply] using congrArg (fun g ↦ g x) huv.2

end EuclideanDataOperators

/-! ### Shared Inverse-Stability and Coefficient-Bound Helpers -/

section InverseStabilityHelpers

variable {α : ℝ≥0} {ι : Type*} [Fintype ι]

private lemma continuousWithinAt_sum {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ} {θ₀ : Θ}
    {κ : Type*} (s : Finset κ) {f : κ → Θ → ℝ}
    (hf : ∀ k ∈ s, ContinuousWithinAt (f k) S θ₀) :
    ContinuousWithinAt (fun θ ↦ ∑ k ∈ s, f k θ) S θ₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousWithinAt_const : ContinuousWithinAt (fun _ ↦ (0 : ℝ)) S θ₀)
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Operator-norm continuity of `θ ↦ (L θ).inverse` on a subset `S` for any family
`L : Θ → X →L[ℝ] Y` satisfying the parabolic coordinate-sum Lipschitz bound in continuous Hölder
coefficients `(a θ, b θ, c θ)` and pointwise invertibility on `S`. -/
theorem continuousOn_inverse_of_coeff_lipschitz {Θ X Y : Type*} [TopologicalSpace Θ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {t₀ t₁ : ℝ} {S : Set Θ} {L : Θ → X →L[ℝ] Y}
    {a : Θ → ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : Θ → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : Θ → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (hsub : ∀ θ θ₀, ‖L θ - L θ₀‖ ≤
      ∑ i, ∑ j, ‖a θ i j - a θ₀ i j‖ + 24 * ∑ i, ‖b θ i - b θ₀ i‖ + 24 * ‖c θ - c θ₀‖)
    (ha : ∀ i j, ContinuousOn (fun θ ↦ a θ i j) S)
    (hb : ∀ i, ContinuousOn (fun θ ↦ b θ i) S)
    (hc : ContinuousOn c S) (hinv : ∀ θ ∈ S, (L θ).IsInvertible) :
    ContinuousOn (fun θ ↦ (L θ).inverse) S := by
  have hL : ContinuousOn L S := fun θ₀ hθ₀ ↦ by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun θ ↦ hsub θ θ₀) ?_
    have hA : ContinuousWithinAt (fun θ ↦ ∑ i, ∑ j, ‖a θ i j - a θ₀ i j‖) S θ₀ :=
      continuousWithinAt_sum Finset.univ fun i _ ↦ continuousWithinAt_sum Finset.univ fun j _ ↦
        ((ha i j θ₀ hθ₀).sub continuousWithinAt_const).norm
    have hB : ContinuousWithinAt (fun θ ↦ 24 * ∑ i, ‖b θ i - b θ₀ i‖) S θ₀ :=
      continuousWithinAt_const.mul <| continuousWithinAt_sum Finset.univ fun i _ ↦
        ((hb i θ₀ hθ₀).sub continuousWithinAt_const).norm
    have hC : ContinuousWithinAt (fun θ ↦ 24 * ‖c θ - c θ₀‖) S θ₀ :=
      continuousWithinAt_const.mul ((hc θ₀ hθ₀).sub continuousWithinAt_const).norm
    have hRHS := (hA.add hB).add hC
    have h0 : ∑ i, ∑ j, ‖a θ₀ i j - a θ₀ i j‖ + 24 * ∑ i, ‖b θ₀ i - b θ₀ i‖ +
        24 * ‖c θ₀ - c θ₀‖ = 0 := by simp
    exact h0 ▸ hRHS.tendsto
  exact fun θ hθ ↦ ContinuousAt.comp_continuousWithinAt (f := L)
    (((hinv θ hθ).contDiffAt_map_inverse (n := 0)).continuousAt) (hL θ hθ)

/-- Converts an a priori parabolic estimate `‖u‖ ≤ C * (‖(e u).1‖ + ‖(e u).2‖)` for a continuous
linear equivalence `e` into the pointwise inverse estimate `‖e.symm (f, g)‖ ≤ C * (‖f‖ + ‖g‖)` and
the operator norm bound `‖e.symm.toContinuousLinearMap‖ ≤ 2 * C`. -/
theorem symm_bounds_of_parabolic_le {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (e : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht ≃L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ u, ‖u‖ ≤ C * (‖(e u).1‖ + ‖(e u).2‖)) :
    (∀ f g, ‖e.symm (f, g)‖ ≤ C * (‖f‖ + ‖g‖)) ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 2 * C := by
  have hpt : ∀ f g, ‖e.symm (f, g)‖ ≤ C * (‖f‖ + ‖g‖) := fun f g ↦ by
    have h := hu (e.symm (f, g)); rwa [e.apply_symm_apply] at h
  refine ⟨hpt, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨f, g⟩ ↦ ?_⟩
  have h1 : ‖f‖ ≤ ‖(f, g)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖g‖ ≤ ‖(f, g)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hsum : ‖f‖ + ‖g‖ ≤ 2 * ‖(f, g)‖ := by linarith
  have hcoe : e.symm.toContinuousLinearMap (f, g) = e.symm (f, g) := rfl
  rw [hcoe]; exact (hpt f g).trans ((mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring))

/-- Resolvent perturbation bound for two parabolic continuous linear equivalences `e₁`, `e₂` with
inverse operator norms bounded by `2 * C`: `‖e₁⁻¹ - e₂⁻¹‖ ≤ 4 * C ^ 2 * D` whenever
`‖e₁ - e₂‖ ≤ D`. -/
theorem symm_sub_le_of_parabolic_opNorm {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (e₁ e₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht ≃L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ ×
        CkHolderSpace 2 α (EuclideanSpace ℝ ι) ℝ)
    {C D : ℝ} (hC : 0 ≤ C) (he₁ : ‖e₁.symm.toContinuousLinearMap‖ ≤ 2 * C)
    (he₂ : ‖e₂.symm.toContinuousLinearMap‖ ≤ 2 * C)
    (hdiff : ‖e₁.toContinuousLinearMap - e₂.toContinuousLinearMap‖ ≤ D) :
    ‖e₁.symm.toContinuousLinearMap - e₂.symm.toContinuousLinearMap‖ ≤ 4 * C ^ 2 * D := by
  have hid : e₁.symm.toContinuousLinearMap - e₂.symm.toContinuousLinearMap =
      e₁.symm.toContinuousLinearMap.comp
        ((e₂.toContinuousLinearMap - e₁.toContinuousLinearMap).comp
          e₂.symm.toContinuousLinearMap) := ContinuousLinearMap.ext fun y ↦ by simp
  rw [hid]
  have hcomp₁ := e₁.symm.toContinuousLinearMap.opNorm_comp_le
    ((e₂.toContinuousLinearMap - e₁.toContinuousLinearMap).comp e₂.symm.toContinuousLinearMap)
  have hcomp₂ := (e₂.toContinuousLinearMap - e₁.toContinuousLinearMap).opNorm_comp_le
    e₂.symm.toContinuousLinearMap
  rw [norm_sub_rev e₂.toContinuousLinearMap] at hcomp₂
  have hprod : ‖e₁.symm.toContinuousLinearMap‖ *
      (‖e₁.toContinuousLinearMap - e₂.toContinuousLinearMap‖ *
        ‖e₂.symm.toContinuousLinearMap‖) ≤ (2 * C) * (D * (2 * C)) :=
    mul_le_mul he₁ (mul_le_mul hdiff he₂ (norm_nonneg _) ((norm_nonneg _).trans hdiff))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  exact (hcomp₁.trans (mul_le_mul_of_nonneg_left hcomp₂ (norm_nonneg _))).trans
    (hprod.trans_eq (by ring))

/-- Extracts uniform upper ellipticity and coordinate Hölder norm bounds `M_coeff ≥ 1`, `Lam ≥ 1`
from an arbitrary scalar Euclidean coefficient tuple `(a, b, c)` on a closed slab. -/
theorem coeff_bounds_of_tuple [DecidableEq ι] {t₀ t₁ : ℝ}
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ∃ M_coeff Lam : ℝ, 1 ≤ M_coeff ∧ 1 ≤ Lam ∧
      (∀ p (ξ : EuclideanSpace ℝ ι),
        (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) ∧
      (∀ i j, ‖a i j‖ ≤ M_coeff) ∧ (∀ i, ‖b i‖ ≤ M_coeff) ∧ ‖c‖ ≤ M_coeff := by
  let M_coeff : ℝ := max 1 (max (∑ i, ∑ j, ‖a i j‖) (max (∑ i, ‖b i‖) ‖c‖))
  have ha_norm : ∀ i j, ‖a i j‖ ≤ M_coeff := fun i j ↦
    ((Finset.single_le_sum (fun k _ ↦ norm_nonneg (a i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (a i' k))
        (Finset.mem_univ i))).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb_norm : ∀ i, ‖b i‖ ≤ M_coeff := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (b k)) (Finset.mem_univ i)).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  let Lam : ℝ := max 1 (∑ i, ∑ j, ‖a i j‖)
  refine ⟨M_coeff, Lam, le_max_left _ _, le_max_left _ _, fun p ξ ↦ ?_, ha_norm, hb_norm,
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  let A_p := Matrix.of fun i j ↦ a i j p
  have hsum : ∑ i, ∑ j, |A_p i j| ≤ Lam :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      simpa [A_p, Real.norm_eq_abs] using (a i j).norm_apply_le p).trans (le_max_right _ _)
  exact (PDE.toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A_p ξ).trans
    (mul_le_mul_of_nonneg_right
      ((PDE.norm_matrixBilinearForm_le_sum_abs A_p).trans hsum) (sq_nonneg ‖ξ‖))

/-- Pointwise upper quadratic-form bound `(a p).toQuadraticForm' ξ ≤ (card ι)^2 * M_coeff * ‖ξ‖^2`
from entrywise Hölder norm bounds `‖a i j‖ ≤ M_coeff`. -/
theorem quadraticForm'_le_card_sq_mul [DecidableEq ι] {t₀ t₁ M_coeff : ℝ}
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    (ha_norm : ∀ i j, ‖a i j‖ ≤ M_coeff) (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁)
    (ξ : EuclideanSpace ℝ ι) :
    (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤
      ((Fintype.card ι : ℝ) ^ 2 * M_coeff) * ‖ξ‖ ^ 2 := by
  let A_p := Matrix.of fun i j ↦ a i j p
  have hsum : ∑ i, ∑ j, |A_p i j| ≤ (Fintype.card ι : ℝ) ^ 2 * M_coeff := by
    calc ∑ i : ι, ∑ j : ι, |A_p i j|
        ≤ ∑ _i : ι, ∑ _j : ι, M_coeff := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simpa [A_p, Real.norm_eq_abs] using ((a i j).norm_apply_le p).trans (ha_norm i j)
      _ = (Fintype.card ι : ℝ) ^ 2 * M_coeff := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (PDE.toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A_p ξ).trans
    (mul_le_mul_of_nonneg_right
      ((PDE.norm_matrixBilinearForm_le_sum_abs A_p).trans hsum) (sq_nonneg ‖ξ‖))

end InverseStabilityHelpers

end TauCeti.ParabolicC2HolderSpace

end
