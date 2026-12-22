module

public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barrier Subproblems, Condensed KKT Schur Reduction, and Outer Augmented Lagrangian

Interior-point barrier, primal-dual KKT condensation, Schur-complement Cholesky factorization, and
outer Augmented Lagrangian updates complementing
`PaperLib.Optimization.AugmentedLagrangian.SlackFormulation`:

1. **Box logarithmic barrier and interior KKT**: `boxLogBarrier`, `barrierLowerDual`,
   `barrierUpperDual`, `hasFDerivAt_add_boxLogBarrier`, `boxLogBarrierHessianEntry_pos`,
   `IsBoxKKT`, `IsBarrierKKT`, `exists_isBoxKKT_iff`, `exists_isBarrierKKT_iff`, and
   `tendsto_isBoxKKT_of_isBarrierKKT`.
2. **Primal-dual Newton condensation and `V = W` sharpness**: `sigmaDiag`, `sigmaBox`,
   `primalDualKKT_iff_condensed`, `primalDualKKT_V_iff_eq_diagonal`, and
   `exists_counterexample_primalDualKKT_V_ne_diagonal`.
3. **Schur-complement reduction, sign sharpness, `PosDef`, and `TauCeti.cholesky`**:
   `regularizedKKTMatrix`, `schurKKTMatrix`, `schurKKTMatrix_eq_damping`,
   `regularizedKKTMatrix_mulVec_iff_schur`, `schurWrongSign_iff_rhs_zero`,
   `exists_counterexample_schurWrongSign`, `posDef_regularizedKKTMatrix_iff`,
   `posDef_schurKKTMatrix_of_posDef_primal`, `posDef_regularizedKKTMatrix_of_posDef_primal`, and
   `existsUnique_cholesky_schurKKTMatrix`.
4. **Projected-gradient residual and outer step**: `projGradResidual`,
   `projGradResidual_eq_zero_iff`, `outerAugLagStep`, `outerAugLagStep_pos`, and
   `zeroTolStationary_kkt`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace AugmentedLagrangian

/-! ### 1. Two-Sided Box Logarithmic Barrier and Interior KKT Perturbation -/

section BoxLogBarrier

/-- Two-sided logarithmic barrier
$B_\mu(w) = -\mu \sum_i (\log(w_i - w_i^\flat) + \log(w_i^\sharp - w_i))$. -/
def boxLogBarrier {WIdx : Type*} [Fintype WIdx]
    (wMin wMax : WIdx → ℝ) (μ : ℝ) (w : WIdx → ℝ) : ℝ :=
  -μ * ∑ i : WIdx, (Real.log (w i - wMin i) + Real.log (wMax i - w i))

lemma boxLogBarrier_def {WIdx : Type*} [Fintype WIdx]
    (wMin wMax : WIdx → ℝ) (μ : ℝ) (w : WIdx → ℝ) :
    boxLogBarrier wMin wMax μ w =
      -μ * ∑ i : WIdx, (Real.log (w i - wMin i) + Real.log (wMax i - w i)) := rfl

@[simp, grind =] lemma boxLogBarrier_apply {WIdx : Type*} [Fintype WIdx]
    (wMin wMax : WIdx → ℝ) (μ : ℝ) (w : WIdx → ℝ) :
    boxLogBarrier wMin wMax μ w =
      -μ * ∑ i : WIdx, (Real.log (w i - wMin i) + Real.log (wMax i - w i)) := rfl

/-- Lower-bound barrier dual multiplier `μ / (w i - wMin i)`. -/
def barrierLowerDual {WIdx : Type*} (wMin : WIdx → ℝ) (μ : ℝ) (w : WIdx → ℝ) : WIdx → ℝ :=
  fun i ↦ μ / (w i - wMin i)

@[simp, grind =] lemma barrierLowerDual_apply {WIdx : Type*}
    (wMin : WIdx → ℝ) (μ : ℝ) (w : WIdx → ℝ) (i : WIdx) :
    barrierLowerDual wMin μ w i = μ / (w i - wMin i) := rfl

/-- Upper-bound barrier dual multiplier `μ / (wMax i - w i)`. -/
def barrierUpperDual {WIdx : Type*} (wMax : WIdx → ℝ) (μ : ℝ) (w : WIdx → ℝ) : WIdx → ℝ :=
  fun i ↦ μ / (wMax i - w i)

@[simp, grind =] lemma barrierUpperDual_apply {WIdx : Type*}
    (wMax : WIdx → ℝ) (μ : ℝ) (w : WIdx → ℝ) (i : WIdx) :
    barrierUpperDual wMax μ w i = μ / (wMax i - w i) := rfl

/-- Lower barrier duals are strictly positive for `0 < μ` when `∀ i, wMin i < w i`. -/
theorem barrierLowerDual_pos {WIdx : Type*} {wMin wMax : WIdx → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {w : WIdx → ℝ} (hw : ∀ i, wMin i < w i ∧ w i < wMax i) (i : WIdx) :
    0 < barrierLowerDual wMin μ w i := div_pos hμ (sub_pos.mpr (hw i).1)

/-- Upper barrier duals are strictly positive for `0 < μ` when `∀ i, w i < wMax i`. -/
theorem barrierUpperDual_pos {WIdx : Type*} {wMin wMax : WIdx → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {w : WIdx → ℝ} (hw : ∀ i, wMin i < w i ∧ w i < wMax i) (i : WIdx) :
    0 < barrierUpperDual wMax μ w i := div_pos hμ (sub_pos.mpr (hw i).2)

/-- Exact Fréchet derivative of `w ↦ φ w + boxLogBarrier wMin wMax μ w` at any interior point
`∀ i, wMin i < w i ∧ w i < wMax i`. -/
theorem hasFDerivAt_add_boxLogBarrier {WIdx : Type*} [Fintype WIdx]
    {φ : (WIdx → ℝ) → ℝ} {dφ : (WIdx → ℝ) →L[ℝ] ℝ}
    (wMin wMax : WIdx → ℝ) (μ : ℝ) {w : WIdx → ℝ}
    (hφ : HasFDerivAt φ dφ w) (hw : ∀ i, wMin i < w i ∧ w i < wMax i) :
    HasFDerivAt (fun v ↦ φ v + boxLogBarrier wMin wMax μ v)
      (dφ + ∑ i : WIdx, (barrierUpperDual wMax μ w i - barrierLowerDual wMin μ w i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : WIdx ↦ ℝ) i)
      w := by
  let projI (i : WIdx) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : WIdx ↦ ℝ) i
  have hlog : ∀ i : WIdx, HasFDerivAt
      (fun v : WIdx → ℝ ↦ Real.log (v i - wMin i) + Real.log (wMax i - v i))
      (((w i - wMin i)⁻¹ - (wMax i - w i)⁻¹) • projI i) w := fun i ↦ by
    have hi : HasFDerivAt (fun v : WIdx → ℝ ↦ v i) (projI i) w := (projI i).hasFDerivAt
    have hlow := (Real.hasDerivAt_log (sub_pos.mpr (hw i).1).ne').comp_hasFDerivAt w
      (hi.sub_const (wMin i))
    have hup := (Real.hasDerivAt_log (sub_pos.mpr (hw i).2).ne').comp_hasFDerivAt w
      (hi.const_sub (wMax i))
    rw [smul_neg, ← neg_smul] at hup
    have hadd : (w i - wMin i)⁻¹ • projI i + (-(wMax i - w i)⁻¹) • projI i =
        ((w i - wMin i)⁻¹ - (wMax i - w i)⁻¹) • projI i := by rw [← add_smul, ← sub_eq_add_neg]
    exact hadd ▸ hlow.add hup
  have hbar : HasFDerivAt (boxLogBarrier wMin wMax μ)
      (∑ i : WIdx, (barrierUpperDual wMax μ w i - barrierLowerDual wMin μ w i) • projI i) w := by
    have hsum : HasFDerivAt
        (fun v : WIdx → ℝ ↦ ∑ i : WIdx, (Real.log (v i - wMin i) + Real.log (wMax i - v i)))
        (∑ i : WIdx, (((w i - wMin i)⁻¹ - (wMax i - w i)⁻¹) • projI i)) w :=
      HasFDerivAt.fun_sum fun i _ ↦ hlog i
    have heq : (-μ) • ∑ i : WIdx, ((w i - wMin i)⁻¹ - (wMax i - w i)⁻¹) • projI i =
        ∑ i : WIdx, (barrierUpperDual wMax μ w i - barrierLowerDual wMin μ w i) • projI i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]; congr 1
      simp only [barrierUpperDual_apply, barrierLowerDual_apply, div_eq_mul_inv]; ring
    exact heq ▸ hsum.const_smul (-μ)
  exact hφ.add hbar

/-- Diagonal second-derivative entry `μ / (w i - wMin i)^2 + μ / (wMax i - w i)^2` of the
two-sided logarithmic barrier, strictly positive for `0 < μ` when `wMin i < w i < wMax i`. -/
theorem boxLogBarrierHessianEntry_pos {WIdx : Type*} {wMin wMax : WIdx → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {w : WIdx → ℝ} (hw : ∀ i, wMin i < w i ∧ w i < wMax i) (i : WIdx) :
    0 < μ / (w i - wMin i) ^ 2 + μ / (wMax i - w i) ^ 2 :=
  add_pos (div_pos hμ (sq_pos_of_pos (sub_pos.mpr (hw i).1)))
    (div_pos hμ (sq_pos_of_pos (sub_pos.mpr (hw i).2)))

/-- Exact primal-dual box-constrained KKT predicate: `w ∈ Set.Icc wMin wMax`, `0 ≤ zL`, `0 ≤ zU`,
`gradPhi w - zL + zU = 0`, and complementarity `(w i - wMin i) * zL i = 0`,
`(wMax i - w i) * zU i = 0`. -/
def IsBoxKKT {WIdx : Type*} (gradPhi : (WIdx → ℝ) → (WIdx → ℝ))
    (wMin wMax w zL zU : WIdx → ℝ) : Prop :=
  w ∈ Set.Icc wMin wMax ∧ (∀ i, 0 ≤ zL i) ∧ (∀ i, 0 ≤ zU i) ∧
  gradPhi w - zL + zU = 0 ∧ (∀ i, (w i - wMin i) * zL i = 0) ∧
  (∀ i, (wMax i - w i) * zU i = 0)

@[simp, grind =] lemma isBoxKKT_iff {WIdx : Type*} {gradPhi : (WIdx → ℝ) → (WIdx → ℝ)}
    {wMin wMax w zL zU : WIdx → ℝ} :
    IsBoxKKT gradPhi wMin wMax w zL zU ↔
      w ∈ Set.Icc wMin wMax ∧ (∀ i, 0 ≤ zL i) ∧ (∀ i, 0 ≤ zU i) ∧
      gradPhi w - zL + zU = 0 ∧ (∀ i, (w i - wMin i) * zL i = 0) ∧
      (∀ i, (wMax i - w i) * zU i = 0) := Iff.rfl

/-- Perturbed interior-point barrier KKT predicate: `∀ i, wMin i < w i ∧ w i < wMax i`,
`0 < zL`, `0 < zU`, `gradPhi w - zL + zU = 0`, `(w i - wMin i) * zL i = μ`, and
`(wMax i - w i) * zU i = μ`. -/
def IsBarrierKKT {WIdx : Type*} (gradPhi : (WIdx → ℝ) → (WIdx → ℝ))
    (wMin wMax : WIdx → ℝ) (μ : ℝ) (w zL zU : WIdx → ℝ) : Prop :=
  (∀ i, wMin i < w i ∧ w i < wMax i) ∧ (∀ i, 0 < zL i) ∧ (∀ i, 0 < zU i) ∧
  gradPhi w - zL + zU = 0 ∧ (∀ i, (w i - wMin i) * zL i = μ) ∧
  (∀ i, (wMax i - w i) * zU i = μ)

@[simp, grind =] lemma isBarrierKKT_iff {WIdx : Type*} {gradPhi : (WIdx → ℝ) → (WIdx → ℝ)}
    {wMin wMax : WIdx → ℝ} {μ : ℝ} {w zL zU : WIdx → ℝ} :
    IsBarrierKKT gradPhi wMin wMax μ w zL zU ↔
      (∀ i, wMin i < w i ∧ w i < wMax i) ∧ (∀ i, 0 < zL i) ∧ (∀ i, 0 < zU i) ∧
      gradPhi w - zL + zU = 0 ∧ (∀ i, (w i - wMin i) * zL i = μ) ∧
      (∀ i, (wMax i - w i) * zU i = μ) := Iff.rfl

/-- Existence of box KKT multipliers `(zL, zU)` at `w` is equivalent to the box variational
inequality `w ∈ Set.Icc wMin wMax ∧ ∀ v ∈ Set.Icc wMin wMax, 0 ≤ gradPhi w ⬝ᵥ (v - w)`. -/
theorem exists_isBoxKKT_iff {WIdx : Type*} [Fintype WIdx]
    (gradPhi : (WIdx → ℝ) → (WIdx → ℝ)) {wMin wMax : WIdx → ℝ} (hwm : wMin ≤ wMax)
    (w : WIdx → ℝ) :
    (∃ zL zU, IsBoxKKT gradPhi wMin wMax w zL zU) ↔
      w ∈ Set.Icc wMin wMax ∧ ∀ v ∈ Set.Icc wMin wMax, 0 ≤ gradPhi w ⬝ᵥ (v - w) := by
  classical
  constructor
  · rintro ⟨zL, zU, hw, hzL, hzU, hstat, hcompL, hcompU⟩
    refine ⟨hw, fun v hv ↦ Finset.sum_nonneg fun i _ ↦ ?_⟩
    have hgrad : gradPhi w i = zL i - zU i := by
      have hi := congr_fun hstat i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi
      linarith
    have h1 : 0 ≤ zL i * (v i - w i) := by
      have : zL i * (v i - w i) = zL i * (v i - wMin i) - (w i - wMin i) * zL i := by ring
      rw [this, hcompL i, sub_zero]
      exact mul_nonneg (hzL i) (sub_nonneg.mpr (hv.1 i))
    have h2 : zU i * (v i - w i) ≤ 0 := by
      have : zU i * (v i - w i) = (wMax i - w i) * zU i - zU i * (wMax i - v i) := by ring
      rw [this, hcompU i, zero_sub, neg_nonpos]
      exact mul_nonneg (hzU i) (sub_nonneg.mpr (hv.2 i))
    rw [Pi.sub_apply, hgrad, sub_mul]
    linarith
  · rintro ⟨hw, hvar⟩
    let zL : WIdx → ℝ := fun i ↦ max (gradPhi w i) 0
    let zU : WIdx → ℝ := fun i ↦ max (-gradPhi w i) 0
    have hdot : ∀ (i : WIdx) (c : ℝ),
        gradPhi w ⬝ᵥ (Function.update w i c - w) = gradPhi w i * (c - w i) := fun i c ↦ by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hupd : ∀ (i : WIdx) (c : ℝ), wMin i ≤ c → c ≤ wMax i →
        Function.update w i c ∈ Set.Icc wMin wMax := fun i c hc1 hc2 ↦
      ⟨fun j ↦ by rcases eq_or_ne j i with hji | hji <;> simp [hji, hc1, hw.1 j],
       fun j ↦ by rcases eq_or_ne j i with hji | hji <;> simp [hji, hc2, hw.2 j]⟩
    refine ⟨zL, zU, hw, fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _, ?_, ?_, ?_⟩
    · ext i
      simp only [zL, zU, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      rcases le_total (gradPhi w i) 0 with hgi | hgi
      · rw [max_eq_right hgi, max_eq_left (neg_nonneg.mpr hgi)]; ring
      · rw [max_eq_left hgi, max_eq_right (neg_nonpos.mpr hgi)]; ring
    · intro i
      have hmin := hdot i (wMin i) ▸ hvar _ (hupd i (wMin i) le_rfl (hwm i))
      rcases le_total (gradPhi w i) 0 with hgi | hgi
      · simp [zL, hgi]
      · by_cases h0 : gradPhi w i = 0
        · simp [zL, h0]
        · simp [show w i = wMin i by nlinarith [hw.1 i, lt_of_le_of_ne hgi (Ne.symm h0)]]
    · intro i
      have hmax := hdot i (wMax i) ▸ hvar _ (hupd i (wMax i) (hwm i) le_rfl)
      rcases le_total (-gradPhi w i) 0 with hgi | hgi
      · simp [zU, hgi]
      · by_cases h0 : gradPhi w i = 0
        · simp [zU, h0]
        · have hlt : gradPhi w i < 0 := lt_of_le_of_ne (by linarith) h0
          simp [show wMax i = w i by nlinarith [hw.2 i]]

/-- On the strict box interior `∀ i, wMin i < w i ∧ w i < wMax i` with `0 < μ`, existence of
barrier KKT multipliers is equivalent to barrier stationarity
`gradPhi w - barrierLowerDual wMin μ w + barrierUpperDual wMax μ w = 0`. -/
theorem exists_isBarrierKKT_iff {WIdx : Type*}
    (gradPhi : (WIdx → ℝ) → (WIdx → ℝ)) {wMin wMax : WIdx → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {w : WIdx → ℝ} (hw : ∀ i, wMin i < w i ∧ w i < wMax i) :
    (∃ zL zU, IsBarrierKKT gradPhi wMin wMax μ w zL zU) ↔
      gradPhi w - barrierLowerDual wMin μ w + barrierUpperDual wMax μ w = 0 := by
  constructor
  · rintro ⟨zL, zU, hw', _, _, hstat, hcompL, hcompU⟩
    ext i
    have hl : zL i = barrierLowerDual wMin μ w i :=
      (eq_div_iff (sub_pos.mpr (hw' i).1).ne').mpr ((mul_comm _ _).trans (hcompL i))
    have hu : zU i = barrierUpperDual wMax μ w i :=
      (eq_div_iff (sub_pos.mpr (hw' i).2).ne').mpr ((mul_comm _ _).trans (hcompU i))
    have hi := congr_fun hstat i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
  · intro hgrad
    exact ⟨barrierLowerDual wMin μ w, barrierUpperDual wMax μ w, hw,
      fun i ↦ div_pos hμ (sub_pos.mpr (hw i).1), fun i ↦ div_pos hμ (sub_pos.mpr (hw i).2), hgrad,
      fun i ↦ mul_div_cancel₀ μ (sub_pos.mpr (hw i).1).ne',
      fun i ↦ mul_div_cancel₀ μ (sub_pos.mpr (hw i).2).ne'⟩

/-- Central-path `μ → 0⁺` limit theorem: any convergent sequence `(w_k, zL_k, zU_k)` satisfying
`IsBarrierKKT` with `μ_k → 0` and `gradPhi` continuous at `w*` yields a limit satisfying
`IsBoxKKT`. -/
theorem tendsto_isBoxKKT_of_isBarrierKKT {WIdx : Type*}
    {gradPhi : (WIdx → ℝ) → (WIdx → ℝ)} {wMin wMax : WIdx → ℝ}
    {μ : ℕ → ℝ} {w zL zU : ℕ → (WIdx → ℝ)} {wStar zLStar zUStar : WIdx → ℝ}
    (hkkt : ∀ k, IsBarrierKKT gradPhi wMin wMax (μ k) (w k) (zL k) (zU k))
    (hμ : Tendsto μ atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 wStar))
    (hzL : Tendsto zL atTop (𝓝 zLStar)) (hzU : Tendsto zU atTop (𝓝 zUStar))
    (hcont : ContinuousAt gradPhi wStar) :
    IsBoxKKT gradPhi wMin wMax wStar zLStar zUStar := by
  refine ⟨⟨fun i ↦ le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pi_nhds.mp hw i)
      (Eventually.of_forall fun k ↦ ((hkkt k).1 i).1.le),
    fun i ↦ le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hw i) tendsto_const_nhds
      (Eventually.of_forall fun k ↦ ((hkkt k).1 i).2.le)⟩,
    fun i ↦ le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pi_nhds.mp hzL i)
      (Eventually.of_forall fun k ↦ ((hkkt k).2.1 i).le),
    fun i ↦ le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pi_nhds.mp hzU i)
      (Eventually.of_forall fun k ↦ ((hkkt k).2.2.1 i).le), ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlim : Tendsto (fun k ↦ gradPhi (w k) - zL k + zU k) atTop
        (𝓝 (gradPhi wStar - zLStar + zUStar)) := ((hcont.tendsto.comp hw).sub hzL).add hzU
    rw [show (fun k ↦ gradPhi (w k) - zL k + zU k) = fun _ ↦ 0 from
      funext fun k ↦ (hkkt k).2.2.2.1] at hlim
    exact (tendsto_const_nhds_iff.mp hlim).symm
  · have hlim : Tendsto (fun k ↦ (w k i - wMin i) * zL k i) atTop
        (𝓝 ((wStar i - wMin i) * zLStar i)) :=
      ((tendsto_pi_nhds.mp hw i).sub tendsto_const_nhds).mul (tendsto_pi_nhds.mp hzL i)
    rw [show (fun k ↦ (w k i - wMin i) * zL k i) = μ from
      funext fun k ↦ (hkkt k).2.2.2.2.1 i] at hlim
    exact tendsto_nhds_unique hlim hμ
  · have hlim : Tendsto (fun k ↦ (wMax i - w k i) * zU k i) atTop
        (𝓝 ((wMax i - wStar i) * zUStar i)) :=
      (tendsto_const_nhds.sub (tendsto_pi_nhds.mp hw i)).mul (tendsto_pi_nhds.mp hzU i)
    rw [show (fun k ↦ (wMax i - w k i) * zU k i) = μ from
      funext fun k ↦ (hkkt k).2.2.2.2.2 i] at hlim
    exact tendsto_nhds_unique hlim hμ

/-- Positive `[Nontrivial]` witness on `Fin 2` for `IsBoxKKT` with one lower-active and one
upper-active component. -/
theorem exists_isBoxKKT_fin2 :
    ∃ (gradPhi : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (wMin wMax w zL zU : Fin 2 → ℝ),
      zL ≠ 0 ∧ zU ≠ 0 ∧ IsBoxKKT gradPhi wMin wMax w zL zU :=
  ⟨fun _ ↦ ![2, -3], ![0, 0], ![1, 1], ![0, 1], ![2, 0], ![0, 3],
    fun h ↦ by have := congr_fun h 0; norm_num at this,
    fun h ↦ by have := congr_fun h 1; norm_num at this,
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
     fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
     by ext i; fin_cases i <;> norm_num,
     fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩⟩

/-- Negative `[Nontrivial]` witness on `Fin 2` refuting `IsBoxKKT`. -/
theorem exists_not_isBoxKKT_fin2 :
    ∃ (gradPhi : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (wMin wMax w zL zU : Fin 2 → ℝ),
      ¬ IsBoxKKT gradPhi wMin wMax w zL zU :=
  ⟨fun _ ↦ ![1, 1], ![0, 0], ![2, 2], ![1, 1], ![1, 1], ![1, 1], fun h ↦ by
    have h0 := h.2.2.2.2.1 0; norm_num at h0⟩

/-- Positive `[Nontrivial]` witness on `Fin 2` for `IsBarrierKKT` at `μ = 1`. -/
theorem exists_isBarrierKKT_fin2 :
    ∃ (gradPhi : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (wMin wMax : Fin 2 → ℝ) (μ : ℝ)
      (w zL zU : Fin 2 → ℝ), 0 < μ ∧ IsBarrierKKT gradPhi wMin wMax μ w zL zU :=
  ⟨fun _ ↦ ![0, 0], ![0, 0], ![2, 2], 1, ![1, 1], ![1, 1], ![1, 1], zero_lt_one,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, by ext i; fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Negative `[Nontrivial]` witness on `Fin 2` refuting `IsBarrierKKT`. -/
theorem exists_not_isBarrierKKT_fin2 :
    ∃ (gradPhi : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (wMin wMax : Fin 2 → ℝ) (μ : ℝ)
      (w zL zU : Fin 2 → ℝ), ¬ IsBarrierKKT gradPhi wMin wMax μ w zL zU :=
  ⟨fun _ ↦ ![1, 1], ![0, 0], ![2, 2], 1, ![1, 1], ![1, 1], ![1, 1], fun h ↦ by
    have h0 := congr_fun h.2.2.2.1 0; norm_num at h0⟩

end BoxLogBarrier

/-! ### 2. Primal-Dual Newton KKT Condensation and `V = W` Sharpness -/

section PrimalDualCondensation

/-- Diagonal primal-dual barrier scaling `σ_i = z_i / w_i`. -/
def sigmaDiag {WIdx : Type*} (w z : WIdx → ℝ) : WIdx → ℝ := fun i ↦ z i / w i

@[simp, grind =] lemma sigmaDiag_apply {WIdx : Type*} (w z : WIdx → ℝ) (i : WIdx) :
    sigmaDiag w z i = z i / w i := rfl

/-- Strict positivity of `sigmaDiag w z` when `0 < w i` and `0 < z i`. -/
theorem sigmaDiag_pos {WIdx : Type*} {w z : WIdx → ℝ} (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 < z i)
    (i : WIdx) : 0 < sigmaDiag w z i := div_pos (hz i) (hw i)

/-- Two-sided box barrier diagonal scaling `zL i / (w i - wMin i) + zU i / (wMax i - w i)`. -/
def sigmaBox {WIdx : Type*} (wMin wMax zL zU w : WIdx → ℝ) : WIdx → ℝ :=
  fun i ↦ zL i / (w i - wMin i) + zU i / (wMax i - w i)

@[simp, grind =] lemma sigmaBox_apply {WIdx : Type*} (wMin wMax zL zU w : WIdx → ℝ) (i : WIdx) :
    sigmaBox wMin wMax zL zU w i = zL i / (w i - wMin i) + zU i / (wMax i - w i) := rfl

/-- Strict positivity of `sigmaBox` when `∀ i, wMin i < w i ∧ w i < wMax i`, `0 < zL`, and
`0 < zU`. -/
theorem sigmaBox_pos {WIdx : Type*} {wMin wMax zL zU w : WIdx → ℝ}
    (hw : ∀ i, wMin i < w i ∧ w i < wMax i) (hzL : ∀ i, 0 < zL i) (hzU : ∀ i, 0 < zU i)
    (i : WIdx) : 0 < sigmaBox wMin wMax zL zU w i :=
  add_pos (div_pos (hzL i) (sub_pos.mpr (hw i).1)) (div_pos (hzU i) (sub_pos.mpr (hw i).2))

/-- Exact `iff` equivalence between the `2 × 2` primal-dual Newton KKT system (`W = diagonal w`)
and the condensed primal system `(H + diagonal (sigmaDiag w z)) *ᵥ dw = -(rd - μ/w + z)` with
dual step recovery `dz i = μ / w i - z i - sigmaDiag w z i * dw i`. -/
theorem primalDualKKT_iff_condensed {WIdx : Type*} [Fintype WIdx] [DecidableEq WIdx]
    (H : Matrix WIdx WIdx ℝ) (rd : WIdx → ℝ) (μ : ℝ) {w z : WIdx → ℝ}
    (hw : ∀ i, 0 < w i) (dw dz : WIdx → ℝ) :
    (H *ᵥ dw - dz = -rd ∧
      Matrix.diagonal z *ᵥ dw + Matrix.diagonal w *ᵥ dz =
        μ • (fun _ ↦ (1 : ℝ)) - Matrix.diagonal w *ᵥ z) ↔
      ((H + Matrix.diagonal (sigmaDiag w z)) *ᵥ dw = -(rd - (fun i ↦ μ / w i) + z) ∧
        ∀ i, dz i = μ / w i - z i - sigmaDiag w z i * dw i) := by
  have hrow2 :
      (Matrix.diagonal z *ᵥ dw + Matrix.diagonal w *ᵥ dz =
          μ • (fun _ ↦ (1 : ℝ)) - Matrix.diagonal w *ᵥ z) ↔
        (∀ i, dz i = μ / w i - z i - sigmaDiag w z i * dw i) := by
    simp only [funext_iff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      Matrix.mulVec_diagonal]
    refine forall_congr' fun i ↦ ?_
    have hwi : w i ≠ 0 := (hw i).ne'
    constructor <;> intro h
    · rw [sigmaDiag_apply]; field_simp [hwi]; linarith
    · rw [h, sigmaDiag_apply]; field_simp [hwi]; linarith
  constructor <;> rintro ⟨h1, h2⟩
  · have hdz := hrow2.mp h2
    refine ⟨?_, hdz⟩
    ext i; have h1i := congr_fun h1 i
    simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply] at h1i ⊢
    rw [hdz i] at h1i; linarith
  · refine ⟨?_, hrow2.mpr h2⟩
    ext i; have hi := congr_fun h1 i
    simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply] at hi ⊢
    rw [h2 i]; linarith

/-- Replacing `W = Matrix.diagonal w` by an arbitrary block `V` in the primal-dual Newton system
agrees on `(dw, dz)` solving the condensed system iff `(V - Matrix.diagonal w) *ᵥ dz = 0`. -/
theorem primalDualKKT_V_iff_eq_diagonal {WIdx : Type*} [Fintype WIdx] [DecidableEq WIdx]
    (H V : Matrix WIdx WIdx ℝ) (rd : WIdx → ℝ) (μ : ℝ) {w z : WIdx → ℝ}
    (hw : ∀ i, 0 < w i) {dw dz : WIdx → ℝ}
    (hcond : (H + Matrix.diagonal (sigmaDiag w z)) *ᵥ dw = -(rd - (fun i ↦ μ / w i) + z) ∧
      ∀ i, dz i = μ / w i - z i - sigmaDiag w z i * dw i) :
    (H *ᵥ dw - dz = -rd ∧
      Matrix.diagonal z *ᵥ dw + V *ᵥ dz =
        μ • (fun _ ↦ (1 : ℝ)) - Matrix.diagonal w *ᵥ z) ↔
      (V - Matrix.diagonal w) *ᵥ dz = 0 := by
  have hW := (primalDualKKT_iff_condensed H rd μ hw dw dz).mpr hcond
  refine ⟨fun ⟨_, hV⟩ ↦ ?_, fun hdiff ↦ ⟨hW.1, ?_⟩⟩
  · rw [Matrix.sub_mulVec, sub_eq_zero]
    ext i; have h1v := congr_fun hV i; have h1w := congr_fun hW.2 i
    simp only [Pi.add_apply] at h1v h1w; linarith
  · rw [Matrix.sub_mulVec, sub_eq_zero] at hdiff; rw [hdiff]; exact hW.2

/-- Explicit `Fin 2` `PosDef` counterexample showing that replacing `W = Matrix.diagonal w` by
`V ≠ Matrix.diagonal w` falsifies the condensed primal-dual step. -/
theorem exists_counterexample_primalDualKKT_V_ne_diagonal :
    ∃ (H V : Matrix (Fin 2) (Fin 2) ℝ) (rd w z dw dz : Fin 2 → ℝ) (μ : ℝ),
      H.PosDef ∧ V.PosDef ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < z i) ∧ 0 < μ ∧
      V ≠ Matrix.diagonal w ∧
      (H *ᵥ dw - dz = -rd ∧
        Matrix.diagonal z *ᵥ dw + Matrix.diagonal w *ᵥ dz =
          μ • (fun _ ↦ (1 : ℝ)) - Matrix.diagonal w *ᵥ z) ∧
      ¬ (H *ᵥ dw - dz = -rd ∧
        Matrix.diagonal z *ᵥ dw + V *ᵥ dz =
          μ • (fun _ ↦ (1 : ℝ)) - Matrix.diagonal w *ᵥ z) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let w : Fin 2 → ℝ := ![1, 1]
  let z : Fin 2 → ℝ := ![1, 1]
  let μ : ℝ := 2
  let dw : Fin 2 → ℝ := ![0, 0]
  let dz : Fin 2 → ℝ := ![1, 1]
  let rd : Fin 2 → ℝ := ![1, 1]
  have hcond : (H + Matrix.diagonal (sigmaDiag w z)) *ᵥ dw = -(rd - (fun i ↦ μ / w i) + z) ∧
      ∀ i, dz i = μ / w i - z i - sigmaDiag w z i * dw i := by
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i; fin_cases i <;>
        · simp [H, w, z, μ, dw, rd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sigmaDiag]
          norm_num [Matrix.vecHead, Matrix.vecTail]
    · fin_cases i <;> norm_num [dz, μ, w, z, dw, sigmaDiag]
  have hW := (primalDualKKT_iff_condensed H rd μ
    (fun i ↦ by fin_cases i <;> norm_num [w]) dw dz).mpr hcond
  refine ⟨H, V, rd, w, z, dw, dz, μ, Matrix.PosDef.one,
    Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num),
    fun i ↦ by fin_cases i <;> norm_num [w],
    fun i ↦ by fin_cases i <;> norm_num [z], two_pos,
    fun hEq ↦ by have h00 := congr_fun (congr_fun hEq 0) 0; norm_num [V, w] at h00, hW, ?_⟩
  rw [primalDualKKT_V_iff_eq_diagonal H V rd μ
    (fun i ↦ by fin_cases i <;> norm_num [w]) hcond]
  intro h0; have hi := congr_fun h0 0; simp [V, w, dz, Matrix.mulVec_diagonal] at hi; norm_num at hi

end PrimalDualCondensation

/-! ### 3. Schur-Complement Reduction, Sign Sharpness, `PosDef`, and `TauCeti.cholesky` -/

section SchurReductionAndCholesky

/-- Regularized `2 × 2` block KKT matrix with `(1, 1)` block
`H_uu + diagonal sigU + ρ • (J_cᵀ * J_c)`, off-diagonals `-ρ • J_cᵀ`, `-ρ • J_c`,
and `(2, 2)` block `diagonal sigS + ρ • 1`. -/
def regularizedKKTMatrix {UIdx MIdx : Type*} [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    (H_uu : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) (sigS : MIdx → ℝ) (ρ : ℝ) :
    Matrix (UIdx ⊕ MIdx) (UIdx ⊕ MIdx) ℝ :=
  Matrix.fromBlocks (H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c))
    (-(ρ • J_cᵀ)) (-(ρ • J_c)) (Matrix.diagonal sigS + ρ • 1)

lemma regularizedKKTMatrix_def {UIdx MIdx : Type*} [DecidableEq UIdx] [Fintype MIdx]
    [DecidableEq MIdx] (H_uu : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) (sigS : MIdx → ℝ) (ρ : ℝ) :
    regularizedKKTMatrix H_uu J_c sigU sigS ρ =
      Matrix.fromBlocks (H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c))
        (-(ρ • J_cᵀ)) (-(ρ • J_c)) (Matrix.diagonal sigS + ρ • 1) := rfl

/-- Condensed Schur-complement matrix
`H_uu + diagonal sigU + ρ • (J_cᵀ * J_c) - ρ^2 • (J_cᵀ * diagonal ((sigS + ρ)⁻¹) * J_c)`. -/
def schurKKTMatrix {UIdx MIdx : Type*} [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    (H_uu : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) (sigS : MIdx → ℝ) (ρ : ℝ) : Matrix UIdx UIdx ℝ :=
  H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c) -
    (ρ ^ 2) • (J_cᵀ * Matrix.diagonal (fun i ↦ (sigS i + ρ)⁻¹) * J_c)

lemma schurKKTMatrix_def {UIdx MIdx : Type*} [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    (H_uu : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) (sigS : MIdx → ℝ) (ρ : ℝ) :
    schurKKTMatrix H_uu J_c sigU sigS ρ =
      H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c) -
        (ρ ^ 2) • (J_cᵀ * Matrix.diagonal (fun i ↦ (sigS i + ρ)⁻¹) * J_c) := rfl

/-- Algebraic simplification of `schurKKTMatrix` into nonnegative diagonal damping when
`∀ i, sigS i + ρ ≠ 0`. -/
theorem schurKKTMatrix_eq_damping {UIdx MIdx : Type*} [DecidableEq UIdx] [Fintype MIdx]
    [DecidableEq MIdx] (H_uu : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) {sigS : MIdx → ℝ} {ρ : ℝ} (hsig : ∀ i, sigS i + ρ ≠ 0) :
    schurKKTMatrix H_uu J_c sigU sigS ρ =
      H_uu + Matrix.diagonal sigU +
        J_cᵀ * Matrix.diagonal (fun i ↦ ρ * sigS i / (sigS i + ρ)) * J_c := by
  ext i j
  simp only [schurKKTMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply]
  have hterm :
      ρ * (∑ k : MIdx, J_cᵀ i k * J_c k j) -
          ρ ^ 2 * ∑ k : MIdx,
            (∑ l : MIdx, J_cᵀ i l * if l = k then (sigS l + ρ)⁻¹ else 0) * J_c k j =
        ∑ k : MIdx,
          (∑ l : MIdx, J_cᵀ i l * if l = k then ρ * sigS l / (sigS l + ρ) else 0) * J_c k j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hsig k
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp),
      Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]
    simp only [↓reduceIte]; field_simp [hk]; ring
  linarith

private lemma diag_add_smul_one_inv {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {sigS : MIdx → ℝ} {ρ : ℝ} (hsig : ∀ i, sigS i + ρ ≠ 0) :
    (Matrix.diagonal sigS + ρ • (1 : Matrix MIdx MIdx ℝ))⁻¹ =
      Matrix.diagonal (fun i ↦ (sigS i + ρ)⁻¹) := by
  have hdiag : Matrix.diagonal sigS + ρ • (1 : Matrix MIdx MIdx ℝ) =
      Matrix.diagonal (fun i ↦ sigS i + ρ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.inv_diagonal]
  have hu : IsUnit (fun i ↦ sigS i + ρ) := Pi.isUnit_iff.mpr fun i ↦ (hsig i).isUnit
  ext i j; by_cases hij : i = j <;> simp [hij, Ring.inverse, hu]

private lemma isUnit_diag_add_smul_one {MIdx : Type*} [Fintype MIdx] [DecidableEq MIdx]
    {sigS : MIdx → ℝ} {ρ : ℝ} (hsig : ∀ i, sigS i + ρ ≠ 0) :
    IsUnit (Matrix.diagonal sigS + ρ • (1 : Matrix MIdx MIdx ℝ)) := by
  refine ⟨⟨Matrix.diagonal sigS + ρ • 1, Matrix.diagonal (fun i ↦ (sigS i + ρ)⁻¹), ?_, ?_⟩, rfl⟩ <;>
    · ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.mul_apply, Matrix.diagonal_apply, hsig i]
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]

private lemma schur_block_eq {UIdx MIdx : Type*} [DecidableEq UIdx] [Fintype MIdx]
    [DecidableEq MIdx] (H_uu : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) {sigS : MIdx → ℝ} {ρ : ℝ} (hsig : ∀ i, sigS i + ρ ≠ 0) :
    (H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c)) -
        (-(ρ • J_cᵀ)) * (Matrix.diagonal sigS + ρ • 1)⁻¹ * (-(ρ • J_cᵀ))ᴴ =
      schurKKTMatrix H_uu J_c sigU sigS ρ := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [diag_add_smul_one_inv hsig, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_transpose,
    schurKKTMatrix_def, Matrix.mul_assoc]
  ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hs : ∑ x₁ : MIdx, ρ * J_cᵀ a x₁ *
        ∑ x₂ : MIdx, (Matrix.diagonal (fun i ↦ (sigS i + ρ)⁻¹) x₁ x₂ * (ρ * J_c x₂ b)) =
      ρ ^ 2 * ∑ x₁ : MIdx, J_cᵀ a x₁ *
        ∑ x₂ : MIdx, (Matrix.diagonal (fun i ↦ (sigS i + ρ)⁻¹) x₁ x₂ * J_c x₂ b) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
  linarith

/-- Exact Schur-complement KKT equivalence (`algorithm.tex` Proposition 3, with the corrected MINUS
sign on the eliminated slack-gradient term): when `∀ i, sigS i + ρ ≠ 0`, solving
`regularizedKKTMatrix *ᵥ Sum.elim du ds = Sum.elim (-gradPsiU) (-gradPsiS)` is equivalent to
`schurKKTMatrix *ᵥ du = -gradPsiU - ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i)` and
`ds i = (sigS i + ρ)⁻¹ * (-gradPsiS i + ρ * (J_c *ᵥ du) i)`. -/
theorem regularizedKKTMatrix_mulVec_iff_schur {UIdx MIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    (H_uu : Matrix UIdx UIdx ℝ) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) {sigS : MIdx → ℝ} {ρ : ℝ} (hsig : ∀ i, sigS i + ρ ≠ 0)
    (gradPsiU du : UIdx → ℝ) (gradPsiS ds : MIdx → ℝ) :
    regularizedKKTMatrix H_uu J_c sigU sigS ρ *ᵥ Sum.elim du ds =
        Sum.elim (-gradPsiU) (-gradPsiS) ↔
      (schurKKTMatrix H_uu J_c sigU sigS ρ *ᵥ du =
          -gradPsiU - ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i) ∧
        ∀ i, ds i = (sigS i + ρ)⁻¹ * (-gradPsiS i + ρ * (J_c *ᵥ du) i)) := by
  have hrow2 : (-(ρ • J_c) *ᵥ du + (Matrix.diagonal sigS + ρ • 1) *ᵥ ds = -gradPsiS) ↔
      (∀ i, ds i = (sigS i + ρ)⁻¹ * (-gradPsiS i + ρ * (J_c *ᵥ du) i)) := by
    simp only [funext_iff, Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec]
    exact forall_congr' fun i ↦ ⟨fun h ↦ by field_simp [hsig i]; linarith,
      fun h ↦ by rw [h]; field_simp [hsig i]; ring⟩
  have hmul : regularizedKKTMatrix H_uu J_c sigU sigS ρ *ᵥ Sum.elim du ds =
      Sum.elim ((H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c)) *ᵥ du + (-(ρ • J_cᵀ)) *ᵥ ds)
        ((-(ρ • J_c)) *ᵥ du + (Matrix.diagonal sigS + ρ • 1) *ᵥ ds) := by
    ext (i | k) <;> simp [regularizedKKTMatrix_def, Matrix.fromBlocks_mulVec]
  have hsplit : ∀ (a₁ b₁ : UIdx → ℝ) (a₂ b₂ : MIdx → ℝ),
      (Sum.elim a₁ a₂ = Sum.elim b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂) := fun a₁ b₁ a₂ b₂ ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (.inl i), funext fun k ↦ congr_fun h (.inr k)⟩,
     by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [hmul, hsplit, hrow2]
  have hstep : (H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c)) *ᵥ du +
        (-(ρ • J_cᵀ)) *ᵥ (fun k ↦ (sigS k + ρ)⁻¹ * (-gradPsiS k + ρ * (J_c *ᵥ du) k)) =
      schurKKTMatrix H_uu J_c sigU sigS ρ *ᵥ du +
        ρ • (J_cᵀ *ᵥ fun k ↦ (sigS k + ρ)⁻¹ * gradPsiS k) := by
    ext i; simp only [schurKKTMatrix_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    have hs_inner : ∑ x : UIdx, (∑ y : MIdx,
          (∑ z : MIdx, J_c z i * if z = y then (sigS z + ρ)⁻¹ else 0) * J_c y x) * du x =
        ∑ y : MIdx, J_c y i * ((sigS y + ρ)⁻¹ * ∑ x : UIdx, J_c y x * du x) := by
      have hcol : ∀ y : MIdx, ∑ z : MIdx, J_c z i * (if z = y then (sigS z + ρ)⁻¹ else 0) =
          J_c y i * (sigS y + ρ)⁻¹ := fun y ↦ by
        rw [Finset.sum_eq_single y (fun _ _ h ↦ by simp [h]) (by simp)]; simp
      simp_rw [hcol, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hsplit_sum : -(ρ * ∑ x : MIdx, J_c x i *
          ((sigS x + ρ)⁻¹ * (-gradPsiS x + ρ * ∑ j : UIdx, J_c x j * du j))) =
        -(ρ ^ 2 * ∑ y : MIdx, J_c y i * ((sigS y + ρ)⁻¹ * ∑ x : UIdx, J_c y x * du x)) +
          ρ * ∑ y : MIdx, J_c y i * ((sigS y + ρ)⁻¹ * gradPsiS y) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hs_inner]; linarith
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
  · rw [show ds = fun k ↦ (sigS k + ρ)⁻¹ * (-gradPsiS k + ρ * (J_c *ᵥ du) k) from funext h2,
      hstep] at h1
    ext i; have hi := congr_fun h1 i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  · rw [show ds = fun k ↦ (sigS k + ρ)⁻¹ * (-gradPsiS k + ρ * (J_c *ᵥ du) k) from funext h2, hstep]
    ext i; have hi := congr_fun h1 i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

/-- Exact discrepancy characterization for the wrong-sign `+` RHS printed in `algorithm.tex`
Eq. (20): given a true Schur solution `(du, ds)`, the `+` RHS agrees iff
`ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i) = 0`. -/
theorem schurWrongSign_iff_rhs_zero {UIdx MIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {H_uu : Matrix UIdx UIdx ℝ} {J_c : Matrix MIdx UIdx ℝ}
    {sigU : UIdx → ℝ} {sigS : MIdx → ℝ} {ρ : ℝ}
    {gradPsiU du : UIdx → ℝ} {gradPsiS : MIdx → ℝ}
    (hcorr : schurKKTMatrix H_uu J_c sigU sigS ρ *ᵥ du =
      -gradPsiU - ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i)) :
    (schurKKTMatrix H_uu J_c sigU sigS ρ *ᵥ du =
        -gradPsiU + ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i)) ↔
      ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i) = 0 := by
  rw [hcorr]
  refine ⟨fun heq ↦ ?_, fun hv ↦ by rw [hv, sub_zero, add_zero]⟩
  ext i; have hi := congr_fun heq i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith

/-- Explicit `Fin 2` `PosDef` counterexample refuting the wrong `+` sign in the Schur RHS. -/
theorem exists_counterexample_schurWrongSign :
    ∃ (H_uu J_c : Matrix (Fin 2) (Fin 2) ℝ) (sigU sigS du ds gradPsiU gradPsiS : Fin 2 → ℝ)
      (ρ : ℝ),
      0 < ρ ∧ (Matrix.diagonal sigU).PosDef ∧ (Matrix.diagonal sigS).PosDef ∧
      (regularizedKKTMatrix H_uu J_c sigU sigS ρ).PosDef ∧
      regularizedKKTMatrix H_uu J_c sigU sigS ρ *ᵥ Sum.elim du ds =
        Sum.elim (-gradPsiU) (-gradPsiS) ∧
      schurKKTMatrix H_uu J_c sigU sigS ρ *ᵥ du =
        -gradPsiU - ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i) ∧
      schurKKTMatrix H_uu J_c sigU sigS ρ *ᵥ du ≠
        -gradPsiU + ρ • (J_cᵀ *ᵥ fun i ↦ (sigS i + ρ)⁻¹ * gradPsiS i) := by
  let H_uu : Matrix (Fin 2) (Fin 2) ℝ := 1
  let J_c : Matrix (Fin 2) (Fin 2) ℝ := 1
  let sigU : Fin 2 → ℝ := fun _ ↦ 1
  let sigS : Fin 2 → ℝ := fun _ ↦ 1
  let gradPsiU : Fin 2 → ℝ := fun _ ↦ 0
  let gradPsiS : Fin 2 → ℝ := ![2, 0]
  let du : Fin 2 → ℝ := ![-2 / 5, 0]
  let ds : Fin 2 → ℝ := ![-6 / 5, 0]
  have hsig : ∀ i : Fin 2, sigS i + 1 ≠ 0 := fun _ ↦ by norm_num [sigS]
  have hpos_reg : (regularizedKKTMatrix H_uu J_c sigU sigS 1).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext (i | k) (j | l) <;>
        simp [regularizedKKTMatrix_def, H_uu, J_c, sigU, sigS, Matrix.one_apply, eq_comm]
    · have hquad : star x ⬝ᵥ (regularizedKKTMatrix H_uu J_c sigU sigS 1 *ᵥ x) =
          ∑ i : Fin 2, (2 * x (.inl i) ^ 2 + (x (.inl i) - x (.inr i)) ^ 2 + x (.inr i) ^ 2) := by
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fintype.sum_sum_type,
          Matrix.mulVec, regularizedKKTMatrix_def, H_uu, J_c, sigU, sigS, Matrix.one_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
        norm_num; ring
      rw [hquad, Fin.sum_univ_two]
      have hsq := fun a : ℝ ↦ sq_nonneg a
      rcases Function.ne_iff.mp hx with ⟨a | k, ha⟩
      · fin_cases a <;> dsimp at ha
        · linarith [mul_pos two_pos (sq_pos_of_ne_zero ha), hsq (x (.inl 0) - x (.inr 0)),
            hsq (x (.inr 0)), hsq (x (.inl 1)), hsq (x (.inl 1) - x (.inr 1)), hsq (x (.inr 1))]
        · linarith [mul_pos two_pos (sq_pos_of_ne_zero ha), hsq (x (.inl 0)),
            hsq (x (.inl 0) - x (.inr 0)), hsq (x (.inr 0)), hsq (x (.inl 1) - x (.inr 1)),
            hsq (x (.inr 1))]
      · fin_cases k <;> dsimp at ha
        · linarith [sq_pos_of_ne_zero ha, hsq (x (.inl 0)), hsq (x (.inl 0) - x (.inr 0)),
            hsq (x (.inl 1)), hsq (x (.inl 1) - x (.inr 1)), hsq (x (.inr 1))]
        · linarith [sq_pos_of_ne_zero ha, hsq (x (.inl 0)), hsq (x (.inl 0) - x (.inr 0)),
            hsq (x (.inr 0)), hsq (x (.inl 1)), hsq (x (.inl 1) - x (.inr 1))]
  have hsol : regularizedKKTMatrix H_uu J_c sigU sigS 1 *ᵥ Sum.elim du ds =
      Sum.elim (-gradPsiU) (-gradPsiS) := by
    ext (i | k)
    · fin_cases i
      · simp [regularizedKKTMatrix_def, H_uu, J_c, sigU, sigS, gradPsiU, gradPsiS, du, ds,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      · simp [regularizedKKTMatrix_def, H_uu, J_c, sigU, sigS, gradPsiU, gradPsiS, du, ds,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases k
      · simp [regularizedKKTMatrix_def, H_uu, J_c, sigU, sigS, gradPsiU, gradPsiS, du, ds,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      · simp [regularizedKKTMatrix_def, H_uu, J_c, sigU, sigS, gradPsiU, gradPsiS, du, ds,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hschur :=
    ((regularizedKKTMatrix_mulVec_iff_schur H_uu J_c sigU hsig gradPsiU du gradPsiS ds).mp hsol).1
  refine ⟨H_uu, J_c, sigU, sigS, du, ds, gradPsiU, gradPsiS, 1, zero_lt_one,
    Matrix.PosDef.diagonal (fun _ ↦ zero_lt_one), Matrix.PosDef.diagonal (fun _ ↦ zero_lt_one),
    hpos_reg, hsol, hschur, ?_⟩
  rw [ne_eq, schurWrongSign_iff_rhs_zero hschur]
  intro h0; have hi := congr_fun h0 0; simp [J_c, sigS, gradPsiS] at hi

/-- Bidirectional positive-definiteness equivalence for `regularizedKKTMatrix`:
when `H_uuᵀ = H_uu`, `(regularizedKKTMatrix H_uu J_c sigU sigS ρ).PosDef` holds if and only if
`∀ i, 0 < sigS i + ρ` and `(schurKKTMatrix H_uu J_c sigU sigS ρ).PosDef`. -/
theorem posDef_regularizedKKTMatrix_iff {UIdx MIdx : Type*}
    [Finite UIdx] [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {H_uu : Matrix UIdx UIdx ℝ} (hH : H_uuᵀ = H_uu) (J_c : Matrix MIdx UIdx ℝ)
    (sigU : UIdx → ℝ) (sigS : MIdx → ℝ) (ρ : ℝ) :
    (regularizedKKTMatrix H_uu J_c sigU sigS ρ).PosDef ↔
      (∀ i, 0 < sigS i + ρ) ∧ (schurKKTMatrix H_uu J_c sigU sigS ρ).PosDef := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  let B : Matrix UIdx MIdx ℝ := -(ρ • J_cᵀ)
  let D : Matrix MIdx MIdx ℝ := Matrix.diagonal sigS + ρ • 1
  have hD_eq : Matrix.fromBlocks (H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c)) B Bᴴ D =
      regularizedKKTMatrix H_uu J_c sigU sigS ρ := by
    rw [regularizedKKTMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]; simp [B, D]
  have hK_herm : (regularizedKKTMatrix H_uu J_c sigU sigS ρ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext (i | k) (j | l)
    · simp only [Matrix.transpose_apply, regularizedKKTMatrix_def, Matrix.fromBlocks_apply₁₁,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      rw [show H_uu j i = H_uu i j from congr_fun (congr_fun hH i) j,
        show ∑ r : MIdx, J_c r j * J_c r i = ∑ r : MIdx, J_c r i * J_c r j from
          Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    · simp [regularizedKKTMatrix_def]
    · simp [regularizedKKTMatrix_def]
    · simp only [Matrix.transpose_apply, regularizedKKTMatrix_def, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hkl : k = l <;> simp [hkl, Ne.symm]
  have hS_herm : (schurKKTMatrix H_uu J_c sigU sigS ρ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    simp only [Matrix.transpose_apply, schurKKTMatrix_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [show H_uu j i = H_uu i j from congr_fun (congr_fun hH i) j,
      show ∑ r : MIdx, J_c r j * J_c r i = ∑ r : MIdx, J_c r i * J_c r j from
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]
    have hs2 :
        ∑ k : MIdx, (∑ l : MIdx, J_c l j * if l = k then (sigS l + ρ)⁻¹ else 0) * J_c k i =
          ∑ k : MIdx, (∑ l : MIdx, J_c l i * if l = k then (sigS l + ρ)⁻¹ else 0) * J_c k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp),
        Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]; ring
    rw [hs2]; by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hD_herm : D.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  constructor
  · intro hK
    have hD_pos : ∀ i : MIdx, 0 < sigS i + ρ := fun i ↦ by
      have hpos := hK.dotProduct_mulVec_pos (x := Sum.elim 0 (Pi.single i 1)) fun h ↦ by
        have hi := congr_fun h (.inr i); simp at hi
      have hval : star (Sum.elim (0 : UIdx → ℝ) (Pi.single i (1 : ℝ))) ⬝ᵥ
          (regularizedKKTMatrix H_uu J_c sigU sigS ρ *ᵥ Sum.elim 0 (Pi.single i 1)) =
          sigS i + ρ := by
        rw [star_trivial, dotProduct, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          zero_add]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
        simp only [Pi.single_eq_same, one_mul, regularizedKKTMatrix_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]; simp
      rwa [hval] at hpos
    have hsig : ∀ i, sigS i + ρ ≠ 0 := fun i ↦ (hD_pos i).ne'
    let _ := (isUnit_diag_add_smul_one hsig).invertible
    refine ⟨hD_pos, Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_⟩
    let y : MIdx → ℝ := -((D⁻¹ * Bᵀ) *ᵥ x)
    have hquad := Matrix.schur_complement_eq₂₂
      (H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c)) B x y hD_herm
    rw [hD_eq, schur_block_eq H_uu J_c sigU hsig] at hquad
    simp only [star_trivial] at hquad
    rw [show (D⁻¹ * Bᴴ) *ᵥ x + y = 0 by simp [y, Matrix.conjTranspose_eq_transpose_of_trivial],
      show (0 : MIdx → ℝ) ᵥ* D ⬝ᵥ (0 : MIdx → ℝ) = 0 by simp, zero_add] at hquad
    have hpos := hK.dotProduct_mulVec_pos (x := Sum.elim x y)
      (fun h ↦ hx (funext fun i ↦ congr_fun h (.inl i)))
    simp only [star_trivial] at hpos; rw [Matrix.dotProduct_mulVec] at hpos
    simpa [← hquad, Matrix.dotProduct_mulVec] using hpos
  · rintro ⟨hD_pos, hS⟩
    have hsig : ∀ i, sigS i + ρ ≠ 0 := fun i ↦ (hD_pos i).ne'
    have hD_posDef : D.PosDef := by
      rw [show D = Matrix.diagonal (fun i ↦ sigS i + ρ) from by
        ext i j; by_cases hij : i = j <;> simp [D, hij]]
      exact Matrix.PosDef.diagonal hD_pos
    let _ := (isUnit_diag_add_smul_one hsig).invertible
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hK_herm fun z hz ↦ ?_
    let x : UIdx → ℝ := z ∘ Sum.inl
    let y : MIdx → ℝ := z ∘ Sum.inr
    have hz_eq : x ⊕ᵥ y = z := by ext (i | k) <;> rfl
    have hquad := Matrix.schur_complement_eq₂₂
      (H_uu + Matrix.diagonal sigU + ρ • (J_cᵀ * J_c)) B x y hD_herm
    rw [hD_eq, schur_block_eq H_uu J_c sigU hsig, hz_eq] at hquad
    simp only [star_trivial] at hquad
    rw [star_trivial, Matrix.dotProduct_mulVec, hquad]
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun hy ↦ hz (by rw [← hz_eq, hx0, hy]; ext (i | k) <;> rfl)
      have h1 : 0 < ((D⁻¹ * Bᴴ) *ᵥ x + y) ᵥ* D ⬝ᵥ ((D⁻¹ * Bᴴ) *ᵥ x + y) := by
        rw [hx0, Matrix.mulVec_zero, zero_add, ← Matrix.dotProduct_mulVec]
        simpa [star_trivial] using hD_posDef.dotProduct_mulVec_pos hy0
      have h2 : x ᵥ* schurKKTMatrix H_uu J_c sigU sigS ρ ⬝ᵥ x = 0 := by simp [hx0]
      linarith
    · have h1 : 0 ≤ ((D⁻¹ * Bᴴ) *ᵥ x + y) ᵥ* D ⬝ᵥ ((D⁻¹ * Bᴴ) *ᵥ x + y) := by
        rw [← Matrix.dotProduct_mulVec]
        exact Matrix.PosDef.posSemidef hD_posDef |>.dotProduct_mulVec_nonneg _
      have h2 : 0 < x ᵥ* schurKKTMatrix H_uu J_c sigU sigS ρ ⬝ᵥ x := by
        rw [← Matrix.dotProduct_mulVec]
        simpa [star_trivial] using hS.dotProduct_mulVec_pos hx0
      linarith

/-- Sufficient inertia-controlling criterion: when `(H_uu + Matrix.diagonal sigU).PosDef`,
`0 ≤ ρ`, `∀ i, 0 ≤ sigS i`, and `∀ i, 0 < sigS i + ρ`, `schurKKTMatrix` is positive definite. -/
theorem posDef_schurKKTMatrix_of_posDef_primal {UIdx MIdx : Type*}
    [Finite UIdx] [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {H_uu : Matrix UIdx UIdx ℝ} (J_c : Matrix MIdx UIdx ℝ)
    {sigU : UIdx → ℝ} {sigS : MIdx → ℝ} {ρ : ℝ}
    (hH : (H_uu + Matrix.diagonal sigU).PosDef)
    (hρ : 0 ≤ ρ) (hsigS : ∀ i, 0 ≤ sigS i) (hsum : ∀ i, 0 < sigS i + ρ) :
    (schurKKTMatrix H_uu J_c sigU sigS ρ).PosDef := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  rw [schurKKTMatrix_eq_damping H_uu J_c sigU (fun i ↦ (hsum i).ne')]
  have hD : (Matrix.diagonal (fun i ↦ ρ * sigS i / (sigS i + ρ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ div_nonneg (mul_nonneg hρ (hsigS i)) (hsum i).le
  have hquad : (J_cᵀ * Matrix.diagonal (fun i ↦ ρ * sigS i / (sigS i + ρ)) * J_c).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hD.conjTranspose_mul_mul_same J_c
  exact hH.add_posSemidef hquad

/-- Under the same primal inertia hypothesis, `regularizedKKTMatrix` is also positive definite. -/
theorem posDef_regularizedKKTMatrix_of_posDef_primal {UIdx MIdx : Type*}
    [Finite UIdx] [DecidableEq UIdx] [Fintype MIdx] [DecidableEq MIdx]
    {H_uu : Matrix UIdx UIdx ℝ} (J_c : Matrix MIdx UIdx ℝ)
    {sigU : UIdx → ℝ} {sigS : MIdx → ℝ} {ρ : ℝ}
    (hH : (H_uu + Matrix.diagonal sigU).PosDef)
    (hρ : 0 ≤ ρ) (hsigS : ∀ i, 0 ≤ sigS i) (hsum : ∀ i, 0 < sigS i + ρ) :
    (regularizedKKTMatrix H_uu J_c sigU sigS ρ).PosDef := by
  have hH_sym : H_uuᵀ = H_uu := by
    have h1 := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
    ext i j; have hij := congr_fun (congr_fun h1 i) j
    by_cases he : i = j
    · subst he; rfl
    · simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_apply, he, ↓reduceIte,
        Ne.symm he, add_zero] at hij; exact hij
  exact (posDef_regularizedKKTMatrix_iff hH_sym J_c sigU sigS ρ).mpr
    ⟨hsum, posDef_schurKKTMatrix_of_posDef_primal J_c hH hρ hsigS hsum⟩

/-- Unique `TauCeti.cholesky` lower-triangular factorization `L.1 * L.1ᵀ = schurKKTMatrix ...`
on `Fin p` whenever `schurKKTMatrix` is positive definite. -/
theorem existsUnique_cholesky_schurKKTMatrix {p : ℕ} {MIdx : Type*}
    [Fintype MIdx] [DecidableEq MIdx]
    {H_uu : Matrix (Fin p) (Fin p) ℝ} {J_c : Matrix MIdx (Fin p) ℝ}
    {sigU : Fin p → ℝ} {sigS : MIdx → ℝ} {ρ : ℝ}
    (hS : (schurKKTMatrix H_uu J_c sigU sigS ρ).PosDef) :
    ∃! L : TauCeti.PosDiagLowerTriangular p,
      L.val * L.valᵀ = schurKKTMatrix H_uu J_c sigU sigS ρ := by
  let A : TauCeti.PosDefMatrix p :=
    ⟨⟨schurKKTMatrix H_uu J_c sigU sigS ρ, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩,
      hS⟩
  exact ⟨TauCeti.cholesky A, TauCeti.cholesky_mul_transpose A, fun L hL ↦
    TauCeti.eq_cholesky_of_mul_transpose_self_eq A L hL⟩

end SchurReductionAndCholesky

/-! ### 4. Projected-Gradient Residual and Outer Augmented Lagrangian Step -/

section OuterAugLagStep

/-- Projected-gradient KKT residual `w - clampBox wMin wMax (w - g)`. -/
def projGradResidual {WIdx : Type*} (wMin wMax w g : WIdx → ℝ) : WIdx → ℝ :=
  w - clampBox wMin wMax (w - g)

@[simp, grind =] lemma projGradResidual_apply {WIdx : Type*}
    (wMin wMax w g : WIdx → ℝ) (i : WIdx) :
    projGradResidual wMin wMax w g i = w i - max (wMin i) (min (wMax i) (w i - g i)) := rfl

/-- Exact variational equivalence for `projGradResidual`: when `wMin ≤ wMax`,
`projGradResidual wMin wMax w g = 0` iff `w ∈ Set.Icc wMin wMax` and
`∀ v ∈ Set.Icc wMin wMax, 0 ≤ g ⬝ᵥ (v - w)`. -/
theorem projGradResidual_eq_zero_iff {WIdx : Type*} [Fintype WIdx]
    {wMin wMax : WIdx → ℝ} (hwm : wMin ≤ wMax) (w g : WIdx → ℝ) :
    projGradResidual wMin wMax w g = 0 ↔
      w ∈ Set.Icc wMin wMax ∧ ∀ v ∈ Set.Icc wMin wMax, 0 ≤ g ⬝ᵥ (v - w) := by
  rw [projGradResidual, sub_eq_zero]
  have hbox := eq_clampBox_iff hwm (w - g) w
  rwa [show w - (w - g) = g by ext i; simp only [Pi.sub_apply]; ring] at hbox

/-- Conn–Gould–Toint outer Augmented Lagrangian multiplier, penalty, and feasibility-tolerance
update `(y', ρ', η')` from constraint residual `res = c u - s`. -/
def outerAugLagStep {MIdx : Type*} [Fintype MIdx]
    (res y : MIdx → ℝ) (ρ η γ α β : ℝ) : (MIdx → ℝ) × ℝ × ℝ :=
  if Real.sqrt (res ⬝ᵥ res) ≤ η then (y + ρ • res, ρ, η / ρ ^ α)
  else (y, γ * ρ, 1 / (γ * ρ) ^ β)

lemma outerAugLagStep_def {MIdx : Type*} [Fintype MIdx]
    (res y : MIdx → ℝ) (ρ η γ α β : ℝ) :
    outerAugLagStep res y ρ η γ α β =
      if Real.sqrt (res ⬝ᵥ res) ≤ η then (y + ρ • res, ρ, η / ρ ^ α)
      else (y, γ * ρ, 1 / (γ * ρ) ^ β) := rfl

/-- `outerAugLagStep` preserves strict positivity of `ρ` and `η` whenever `0 < ρ`, `0 < η`,
and `0 < γ`. -/
theorem outerAugLagStep_pos {MIdx : Type*} [Fintype MIdx]
    (res y : MIdx → ℝ) {ρ η γ : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hγ : 0 < γ) (α β : ℝ) :
    0 < (outerAugLagStep res y ρ η γ α β).2.1 ∧
      0 < (outerAugLagStep res y ρ η γ α β).2.2 := by
  rw [outerAugLagStep_def]; split_ifs
  · exact ⟨hρ, div_pos hη (Real.rpow_pos_of_pos hρ α)⟩
  · exact ⟨mul_pos hγ hρ, div_pos zero_lt_one (Real.rpow_pos_of_pos (mul_pos hγ hρ) β)⟩

/-- Zero-tolerance stationarity theorem: if `(u, s)` lies in `[uMin, uMax] × [sMin, sMax]` with
`c u - s = 0` and `projGradResidual (Sum.elim uMin sMin) (Sum.elim uMax sMax) (Sum.elim u s) g = 0`,
then `(u, s)` is feasible in `slackFeasibleSet c uMin uMax sMin sMax` and satisfies the joint box
KKT conditions with multipliers `(zL, zU)`. -/
theorem zeroTolStationary_kkt {UIdx MIdx : Type*} [Finite UIdx] [Finite MIdx]
    {c : (UIdx → ℝ) → (MIdx → ℝ)} {uMin uMax : UIdx → ℝ} {sMin sMax : MIdx → ℝ}
    (u : UIdx → ℝ) (s : MIdx → ℝ) (g : UIdx ⊕ MIdx → ℝ)
    (hu : u ∈ Set.Icc uMin uMax) (hs : s ∈ Set.Icc sMin sMax) (hcs : c u - s = 0)
    (hres : projGradResidual (Sum.elim uMin sMin) (Sum.elim uMax sMax) (Sum.elim u s) g = 0) :
    (u, s) ∈ slackFeasibleSet c uMin uMax sMin sMax ∧
      ∃ zL zU : UIdx ⊕ MIdx → ℝ,
        IsBoxKKT (fun _ ↦ g) (Sum.elim uMin sMin) (Sum.elim uMax sMax) (Sum.elim u s) zL zU := by
  let _ : Fintype UIdx := Fintype.ofFinite UIdx
  let _ : Fintype MIdx := Fintype.ofFinite MIdx
  have hbox : Sum.elim uMin sMin ≤ Sum.elim uMax sMax :=
    Sum.rec (fun i ↦ (hu.1 i).trans (hu.2 i)) (fun k ↦ (hs.1 k).trans (hs.2 k))
  refine ⟨⟨hu, hs, hcs⟩, ?_⟩
  rw [exists_isBoxKKT_iff (fun _ ↦ g) hbox (Sum.elim u s)]
  exact (projGradResidual_eq_zero_iff hbox (Sum.elim u s) g).mp hres

end OuterAugLagStep

end AugmentedLagrangian
