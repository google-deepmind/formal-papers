module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.NonSingularOps
public import PaperLib.Analysis.Analytic.IsometricDescent
public import PaperLib.Analysis.Analytic.StarShapedIntegral
public import PaperLib.Analysis.Holder.C1HolderPullback

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-!
# Real Analyticity and Compactness of Non-Singular Layer-Potential Operators

Parametric real analyticity for non-singular surface integral operators on bounded `C^{1,α}`
domains, compactness and boundary traces for off-boundary layer potentials, and real analyticity
and scaling identities for dilated layer-potential operator families under standard Lean axioms.

## Main declarations

* `HolderPotential.isometry_compPostCLM`.
* `HolderPotential.parametricSurfaceKernelOp`,
  `HolderPotential.analyticOnNhd_parametricSurfaceKernelOp`,
  `HolderPotential.parametricSurfaceKernelHarmonicOp`,
  `HolderPotential.analyticOnNhd_parametricSurfaceKernelHarmonicOp`.
* `HolderPotential.offBoundarySingleLayerCLM`, `HolderPotential.offBoundaryDoubleLayerCLM`,
  `HolderPotential.offBoundarySingleLayerBoundaryCLM`,
  `HolderPotential.offBoundaryDoubleLayerBoundaryCLM`.
* `HolderPotential.rescaledDoubleLayerOutHarmonicOp`,
  `HolderPotential.rescaledDoubleLayerOutBoundaryOp`,
  `HolderPotential.rescaledDoubleLayerInHarmonicOp`,
  `HolderPotential.rescaledDoubleLayerInBoundaryOp`,
  `HolderPotential.rescaledDoubleLayerInNormalDerivOp`.

## Source correspondence

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, 1983, Ch. 2 and 4.
* M. Lanza de Cristoforis and P. Musolino, *A real analyticity result for a nonlinear integral
  operator*, J. Integral Equations Appl. 25 (2013), no. 1, 21–46.

## References

* Riccardo Molinarolo, *Existence of solutions for a singularly perturbed nonlinear
  non-autonomous transmission problem*, arXiv:2211.12533 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff Pointwise

section IsometricPostComp

/-- Post-composition by an isometric continuous linear map `ι : H →L[ℝ] C` is an isometry on
`X →L[ℝ] H`. -/
theorem isometry_compPostCLM
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {ι : H →L[ℝ] C} (hι : Isometry ι) : Isometry (fun T : X →L[ℝ] H ↦ ι.comp T) := by
  have hnorm_ι : ∀ y : H, ‖ι y‖ = ‖y‖ := fun y ↦ by
    rw [← dist_zero_right, ← dist_zero_right, ← map_zero ι, hι.dist_eq]
  refine Isometry.of_dist_eq fun T₁ T₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖ι ((T₁ - T₂) x)‖ ≤ ‖T₁ - T₂‖ * ‖x‖; rw [hnorm_ι]; exact (T₁ - T₂).le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [← hnorm_ι ((T₁ - T₂) x)]; exact (ι.comp (T₁ - T₂)).le_opNorm x)

end IsometricPostComp

section ParametricSurfaceKernel

private def prodMidIncl {n : ℕ} (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × P :=
  (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] P))

private lemma norm_prodMidIncl_le {n : ℕ} (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ‖prodMidIncl (n := n) P‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [prodMidIncl, Prod.norm_def]

private def postPreProdMidCLM {n : ℕ} (P Q F : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Q →L[ℝ] F) :
    ((ℝ × EuclideanSpace ℝ (Fin n) × P) →L[ℝ] Q) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) Q F L).comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin n) × P) Q).flip (prodMidIncl P))

private lemma opNorm_postPreProdMidCLM_le {n : ℕ} {P Q F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Q →L[ℝ] F} {c : ℝ} (hc : 0 ≤ c)
    (hL : ‖L‖ ≤ c) (T : (ℝ × EuclideanSpace ℝ (Fin n) × P) →L[ℝ] Q) :
    ‖postPreProdMidCLM P Q F L T‖ ≤ c * ‖T‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul hL
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_prodMidIncl_le P) (norm_nonneg T)))
    (norm_nonneg _) hc).trans_eq (by ring)

private def preProdMidCLM {n : ℕ} (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ((ℝ × EuclideanSpace ℝ (Fin n) × P) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  postPreProdMidCLM P ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)

private lemma hasFDerivAt_prodMid {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (p : P) :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin n) ↦ (ε, t, p)) (prodMidIncl P) x :=
  (hasFDerivAt_const ε x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x))

private lemma fderiv_slice_eq {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} {p : P}
    (hΨ : AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2)
      (ε, x, p)) :
    fderiv ℝ (fun t ↦ Φ ε t p) x = preProdMidCLM P
      (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p)) := by
  change _ = (ContinuousLinearMap.id ℝ ℝ).comp ((fderiv ℝ _ _).comp (prodMidIncl P))
  rw [ContinuousLinearMap.id_comp]
  exact (hΨ.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMid ε x p)).fderiv

private lemma fderiv_fderiv_slice_eq {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} {p : P}
    (hΨ : AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2)
      (ε, x, p)) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ Φ ε t p) z) x = postPreProdMidCLM P _ _ (preProdMidCLM P)
      (fderiv ℝ (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2))
        (ε, x, p)) := by
  let Ψ : ℝ × EuclideanSpace ℝ (Fin n) × P → ℝ := fun q ↦ Φ q.1 q.2.1 q.2.2
  have hev : (fun z ↦ fderiv ℝ (fun t ↦ Φ ε t p) z) =ᶠ[𝓝 x]
      fun z ↦ preProdMidCLM P (fderiv ℝ Ψ (ε, z, p)) :=
    ((continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
      ((isOpen_analyticAt ℝ Ψ).mem_nhds hΨ)).mono fun _ hz ↦ fderiv_slice_eq hz
  exact (((preProdMidCLM P).hasFDerivAt (x := fderiv ℝ Ψ (ε, x, p))).comp x
    (hΨ.fderiv.differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMid ε x p)) |>.congr_of_eventuallyEq hev).fderiv

private lemma parametricKernel_data {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (_hW : IsOpen W)
    {g : EuclideanSpace ℝ (Fin n) → P} (hg : ContinuousOn g (frontier Ω_src)) {U : Set ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ}
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    {ε : ℝ} (hε : ε ∈ U) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Φ ε p.1 (g p.2)) (W ×ˢ frontier Ω_src) ∧
      (∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ Φ ε x (g y)) W) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ Φ ε x (g p.2)) p.1) (W ×ˢ frontier Ω_src) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ Φ ε x (g p.2)) z) p.1) (W ×ˢ frontier Ω_src) := by
  let Ψ : ℝ × EuclideanSpace ℝ (Fin n) × P → ℝ := fun q ↦ Φ q.1 q.2.1 q.2.2
  let ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      ℝ × EuclideanSpace ℝ (Fin n) × P := fun p ↦ (ε, p.1, g p.2)
  have hcw : ContinuousOn ψ (W ×ˢ frontier Ω_src) := continuousOn_const.prodMk
    (continuous_fst.continuousOn.prodMk (hg.comp continuous_snd.continuousOn fun _ hp ↦ hp.2))
  have hΦq : ∀ q ∈ W ×ˢ frontier Ω_src, AnalyticAt ℝ Ψ (ψ q) :=
    fun q hq ↦ hΦ ε hε q.1 hq.1 (g q.2) ⟨q.2, hq.2, rfl⟩
  refine ⟨fun q hq ↦ (hΦq q hq).continuousAt.comp_continuousWithinAt (hcw q hq),
    fun y hy x hx ↦ (((hΦq (x, y) ⟨hx, hy⟩).comp (f := fun t ↦ (ε, t, g y))
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))).contDiffAt).contDiffWithinAt,
    ContinuousOn.congr (fun q hq ↦ ((preProdMidCLM P).continuous.continuousAt.comp
      (hΦq q hq).fderiv.continuousAt).comp_continuousWithinAt (hcw q hq))
      fun q hq ↦ fderiv_slice_eq (hΦq q hq),
    ContinuousOn.congr (fun q hq ↦ ((postPreProdMidCLM P _ _
        (preProdMidCLM P)).continuous.continuousAt.comp
      (hΦq q hq).fderiv.fderiv.continuousAt).comp_continuousWithinAt (hcw q hq))
      fun q hq ↦ fderiv_fderiv_slice_eq (hΦq q hq)⟩

private lemma factorial_add_le_five_mul_pow {m k : ℕ} (hk : k ≤ 2) :
    ((m + k).factorial : ℝ) / (m.factorial : ℝ) ≤ 5 * (2 : ℝ) ^ m := by
  have hpow2 : ∀ s : ℕ, ((s : ℝ) + 2) ^ 2 ≤ 5 * (2 : ℝ) ^ s := fun s ↦ by
    induction s with
    | zero => norm_num
    | succ s ih =>
      rcases s with _ | l
      · norm_num
      · have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
        calc ((l : ℝ) + 1 + 1 + 2) ^ 2 ≤ 2 * ((l : ℝ) + 1 + 2) ^ 2 := by nlinarith
          _ ≤ 2 * (5 * (2 : ℝ) ^ (l + 1)) := by gcongr
          _ = 5 * (2 : ℝ) ^ (l + 1 + 1) := by rw [pow_succ]; ring
  have hm : (0 : ℝ) < m.factorial := by positivity
  refine (div_le_iff₀ hm).mpr ((?_ : ((m + k).factorial : ℝ) ≤
      ((m : ℝ) + 2) ^ 2 * m.factorial).trans (mul_le_mul_of_nonneg_right (hpow2 m) hm.le))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  interval_cases k
  · simp only [add_zero]; exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  · rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

private def unitParamVec (n : ℕ) (P : Type*) [Zero P] :
    ℝ × EuclideanSpace ℝ (Fin n) × P := ((1 : ℝ), 0, 0)

private def seriesCoeffEval (n : ℕ) (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (m : ℕ) : ((ℝ × EuclideanSpace ℝ (Fin n) × P) [×m]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ (m.factorial : ℝ)⁻¹ • S (fun _ ↦ unitParamVec n P)
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun c S ↦ by
        change (m.factorial : ℝ)⁻¹ • (c • S) _ = _; rw [smul_apply, smul_comm]; rfl }
    (m.factorial : ℝ)⁻¹ fun S ↦ by
      change ‖(m.factorial : ℝ)⁻¹ • S (fun _ ↦ unitParamVec n P)‖ ≤ (m.factorial : ℝ)⁻¹ * ‖S‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        ((S.le_opNorm _).trans_eq (by simp [unitParamVec, Prod.norm_def])) (by positivity)

private lemma seriesDeriv_factor_le {m : ℕ} (k : ℕ) (hk : k ≤ 2) {r M N : ℝ} (hr_pos : 0 < r)
    (hM_pos : 0 < M) (hN_nn : 0 ≤ N) (hN : ((m + k).factorial : ℝ)⁻¹ * N ≤ M * r⁻¹ ^ (m + k)) :
    (m.factorial : ℝ)⁻¹ * N ≤ 5 * M * (max 1 r⁻¹) ^ 2 * (2 * r⁻¹) ^ m := by
  have hrpow : r⁻¹ ^ (m + k) ≤ (max 1 r⁻¹) ^ 2 * r⁻¹ ^ m := by
    rw [pow_add, mul_comm (r⁻¹ ^ m)]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
      (le_max_right _ _) k).trans (pow_le_pow_right₀ (le_max_left _ _) hk)) (by positivity)
  rw [show (m.factorial : ℝ)⁻¹ * N = (((m + k).factorial : ℝ) / (m.factorial : ℝ)) *
      (((m + k).factorial : ℝ)⁻¹ * N) by field_simp]
  exact (mul_le_mul (factorial_add_le_five_mul_pow hk)
    (hN.trans (mul_le_mul_of_nonneg_left hrpow hM_pos.le))
    (by positivity) (by positivity)).trans_eq (by rw [mul_pow]; ring)

private def seriesKernelΦ {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ε₀ : ℝ) (Ψ : ℝ × EuclideanSpace ℝ (Fin n) × P → ℝ) (m : ℕ) :
    ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ :=
  fun _ x p ↦ seriesCoeffEval n P m (iteratedFDeriv ℝ m Ψ (ε₀, x, p))

private lemma analyticAt_seriesCoeffKernel {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {W Ω_src : Set (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → P) (ε₀ : ℝ) (Ψ : ℝ × EuclideanSpace ℝ (Fin n) × P → ℝ)
    (hΨ_an : ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src, AnalyticAt ℝ Ψ (ε₀, x, p)) (m : ℕ) :
    ∀ ε ∈ (univ : Set ℝ), ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦
        seriesKernelΦ ε₀ Ψ m q.1 q.2.1 q.2.2) (ε, x, p) := fun _ _ x hx p hp ↦
  ((seriesCoeffEval n P m).analyticAt _).comp <|
    (AnalyticOnNhd.iteratedFDeriv (s := {q | AnalyticAt ℝ Ψ q}) (fun _ h ↦ h) m
      (ε₀, x, p) (hΨ_an x hx p hp)).comp
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ (ε₀, q.2.1, q.2.2))
      (analyticAt_const.prod ((analyticAt_fst.comp analyticAt_snd).prod
        (analyticAt_snd.comp analyticAt_snd)))

private lemma norm_seriesKernel_deriv_bounds {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W W₀ Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hW₀_open : IsOpen W₀) (hW₀W : W₀ ⊆ W)
    (g : EuclideanSpace ℝ (Fin n) → P) (ε₀ : ℝ) (Ψ : ℝ × EuclideanSpace ℝ (Fin n) × P → ℝ)
    (hΨ_an : ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src, AnalyticAt ℝ Ψ (ε₀, x, p))
    {r M : ℝ} (hr_pos : 0 < r) (hM_pos : 0 < M)
    (hKM : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ∀ j : ℕ,
      ‖(j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j Ψ (ε₀, x, g y)‖ ≤ M * r⁻¹ ^ j) (m : ℕ) :
    let k_m := fun x y ↦ seriesKernelΦ ε₀ Ψ m ε₀ x (g y)
    let M_m : ℝ := 5 * M * (max 1 r⁻¹) ^ 2 * (2 * r⁻¹) ^ m
    (∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ‖k_m x y‖ ≤ M_m) ∧
    (∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ‖fderiv ℝ (fun t ↦ k_m t y) x‖ ≤ M_m) ∧
    (∀ x ∈ W₀, ∀ y ∈ frontier Ω_src,
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k_m t y) z) x‖ ≤ M_m) := by
  intro k_m _; let L_eval := seriesCoeffEval n P m
  have hLn : ‖L_eval‖ ≤ (m.factorial : ℝ)⁻¹ := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hit : ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src, AnalyticAt ℝ (iteratedFDeriv ℝ m Ψ) (ε₀, x, p) :=
    fun x hx p hp ↦ AnalyticOnNhd.iteratedFDeriv (s := {q | AnalyticAt ℝ Ψ q}) (fun _ h ↦ h) m
      (ε₀, x, p) (hΨ_an x hx p hp)
  have hKM' : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ∀ j : ℕ,
      (j.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j Ψ (ε₀, x, g y)‖ ≤ M * r⁻¹ ^ j := fun x hx y hy j ↦
    by have h := hKM x hx y hy j; rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at h
  have hfd_eq : ∀ z ∈ W, ∀ y ∈ frontier Ω_src, HasFDerivAt (fun t ↦ k_m t y)
      (postPreProdMidCLM (n := n) P _ ℝ L_eval (fderiv ℝ (iteratedFDeriv ℝ m Ψ) (ε₀, z, g y)))
      z := fun z hz y hy ↦ L_eval.hasFDerivAt.comp z
    ((hit z hz (g y) ⟨y, hy, rfl⟩).differentiableAt.hasFDerivAt.comp z
      (hasFDerivAt_prodMid ε₀ z (g y)))
  refine ⟨fun x hx y hy ↦ ((L_eval.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))).trans
      (seriesDeriv_factor_le 0 (by norm_num) hr_pos hM_pos (norm_nonneg _) (hKM' x hx y hy m)),
    fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hnorm1 : ‖fderiv ℝ (iteratedFDeriv ℝ m Ψ) (ε₀, x, g y)‖ =
        ‖iteratedFDeriv ℝ (m + 1) Ψ (ε₀, x, g y)‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), TauCeti.norm_iteratedFDeriv_iteratedFDeriv, add_comm]
    rw [(hfd_eq x (hW₀W hx) y hy).fderiv]
    exact (opNorm_postPreProdMidCLM_le (by positivity) hLn _).trans <| hnorm1 ▸
      seriesDeriv_factor_le 1 (by norm_num) hr_pos hM_pos (norm_nonneg _) (hKM' x hx y hy (m + 1))
  · let postL := postPreProdMidCLM (n := n) P _ ℝ L_eval
    have hpost_norm : ‖postL‖ ≤ (m.factorial : ℝ)⁻¹ := ContinuousLinearMap.opNorm_le_bound _
      (by positivity) fun T ↦ opNorm_postPreProdMidCLM_le (by positivity) hLn T
    have hev_fd : (fun z ↦ fderiv ℝ (fun t ↦ k_m t y) z) =ᶠ[𝓝 x]
        fun z ↦ postL (fderiv ℝ (iteratedFDeriv ℝ m Ψ) (ε₀, z, g y)) :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hx) fun z hz ↦ (hfd_eq z (hW₀W hz) y hy).fderiv
    have hd2 := postL.hasFDerivAt.comp x ((hit x (hW₀W hx) (g y)
      ⟨y, hy, rfl⟩).fderiv.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMid ε₀ x (g y)))
    have hnorm2 : ‖fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m Ψ)) (ε₀, x, g y)‖ =
        ‖iteratedFDeriv ℝ (m + 2) Ψ (ε₀, x, g y)‖ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two
          (iteratedFDeriv ℝ m Ψ) (ε₀, x, g y),
        LinearIsometryEquiv.norm_map, TauCeti.norm_iteratedFDeriv_iteratedFDeriv, add_comm]
    rw [(hd2.congr_of_eventuallyEq hev_fd).fderiv]
    exact (opNorm_postPreProdMidCLM_le (by positivity) hpost_norm _).trans <| hnorm2 ▸
      seriesDeriv_factor_le 2 (by norm_num) hr_pos hM_pos (norm_nonneg _) (hKM' x hx y hy (m + 2))

section ParametricKernelAPI

variable {n : ℕ} {α₁ α₂ : ℝ≥0} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
  (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W) (hΩ_bdd : Bornology.IsBounded Ω_src)
  (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
  (g : EuclideanSpace ℝ (Fin n) → P) (hg : ContinuousOn g (frontier Ω_src))

/-- Parametric continuous linear surface integral operator
`ε ↦ (μ ↦ (x ↦ ∫_{∂Ω_src} Φ(ε, x, g(y)) μ(y) dσ_y))` into `ClosureC1Holder α₂ V ℝ` on `U`,
extended by `0` outside `U`. -/
def parametricSurfaceKernelOp (U : Set ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    (ε : ℝ) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] ClosureC1Holder α₂ V ℝ := by
  classical
  exact if hε : ε ∈ U then
    have hd := parametricKernel_data hW hg hΦ hε
    surfaceKernelIntegralOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin (fun x y ↦ Φ ε x (g y))
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  else 0

@[simp]
theorem parametricSurfaceKernelOp_apply (U : Set ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    {ε : ℝ} (hε : ε ∈ U) (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    parametricSurfaceKernelOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin g hg U Φ hΦ
        ε μ z = surfaceKernelIntegralFun Ω_src (fun x y ↦ Φ ε x (g y)) μ z.val := by
  classical
  rw [parametricSurfaceKernelOp, dite_eq_left_of_eq_true (eq_true hε),
    surfaceKernelIntegralOp_apply]

theorem gradHolder_parametricSurfaceKernelOp_apply (U : Set ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    {ε : ℝ} (hε : ε ∈ U) (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    (parametricSurfaceKernelOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin g hg U Φ
        hΦ ε μ).gradHolder z =
      ∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ Φ ε t (g y)) z.val
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
  classical
  rw [parametricSurfaceKernelOp, dite_eq_left_of_eq_true (eq_true hε),
    gradHolder_surfaceKernelIntegralOp_apply]

theorem parametricSurfaceKernelOp_of_notMem (U : Set ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    {ε : ℝ} (hε : ε ∉ U) :
    parametricSurfaceKernelOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin g hg U Φ hΦ
        ε = 0 := by
  classical
  rw [parametricSurfaceKernelOp, dite_eq_right_iff.mpr fun h ↦ absurd h hε]

/-- Real analyticity of `parametricSurfaceKernelOp` in the parameter `ε ∈ U` with values in
`TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] ClosureC1Holder α₂ V ℝ`. -/
theorem analyticOnNhd_parametricSurfaceKernelOp {U : Set ℝ} (hU : IsOpen U)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p)) :
    AnalyticOnNhd ℝ
      (parametricSurfaceKernelOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin g hg U Φ
        hΦ) U := by
  intro ε₀ hε₀
  let Ψ : ℝ × EuclideanSpace ℝ (Fin n) × P → ℝ := fun q ↦ Φ q.1 q.2.1 q.2.2
  obtain ⟨δ_th, hδ_th_pos, hthick⟩ :=
    hV_bdd.isCompact_closure.exists_thickening_subset_open hW hVW
  let δr : ℝ≥0 := ⟨δ_th / 3, by positivity⟩
  have hδr_pos : 0 < δr := by change 0 < δ_th / 3; positivity
  let W₀ : Set (EuclideanSpace ℝ (Fin n)) := thickening (δr : ℝ) (closure V)
  have hKV_sub : closure W₀ ⊆ W :=
    (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans
      ((cthickening_subset_thickening' hδ_th_pos (by change δ_th / 3 < δ_th; linarith) _).trans
        hthick)
  have hW₀W : W₀ ⊆ W := subset_closure.trans hKV_sub
  have hK_prod : IsCompact (({ε₀} : Set ℝ) ×ˢ (closure W₀ ×ˢ (g '' frontier Ω_src))) :=
    isCompact_singleton.prod (hV_bdd.closure.thickening.isCompact_closure.prod
      ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
        frontier_subset_closure).image_of_continuousOn hg))
  obtain ⟨r, hr_pos, M, hM_pos, hKM⟩ :=
    AnalyticOnNhd.exists_uniform_iteratedFDeriv_bound_of_isCompact (A := Ψ) hK_prod
      fun ⟨_, x, p⟩ ⟨hε, hx, hp⟩ ↦ by
        dsimp at hε; rw [mem_singleton_iff.mp hε]; exact hΦ ε₀ hε₀ x (hKV_sub hx) p hp
  let hd_m := fun m ↦ parametricKernel_data hW hg
    (analyticAt_seriesCoeffKernel (g := g) ε₀ Ψ (hΦ ε₀ hε₀) m) (mem_univ ε₀)
  let A : ℕ → TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] ClosureC1Holder α₂ V ℝ :=
    fun m ↦ surfaceKernelIntegralOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin
      (fun x y ↦ seriesKernelΦ ε₀ Ψ m ε₀ x (g y))
      (hd_m m).1 (hd_m m).2.1 (hd_m m).2.2.1 (hd_m m).2.2.2
  let C_const : ℝ := surfaceKernelDomainConst Ω_src δr * (5 * M * (max 1 r⁻¹) ^ 2)
  let R_const : ℝ := 2 * r⁻¹
  have hA_norm : ∀ m : ℕ, ‖A m‖ ≤ C_const * R_const ^ m := fun m ↦ by
    have hbd := norm_seriesKernel_deriv_bounds isOpen_thickening hW₀W g ε₀ Ψ (hΦ ε₀ hε₀) hr_pos
      hM_pos (fun x hx y hy j ↦ (hKM (ε₀, x, g y) ⟨rfl, subset_closure hx, ⟨y, hy, rfl⟩⟩).1 j) m
    exact (opNorm_surfaceKernelIntegralOp_le hV hV_bdd hα₂ hW hVW isOpen_thickening hW₀W hδr_pos
      (fun x hx ↦ ball_subset_thickening hx (δr : ℝ)) hΩ_bdd hfin
      (fun x y ↦ seriesKernelΦ ε₀ Ψ m ε₀ x (g y)) _ _ _ _ hbd.1 hbd.2.1 hbd.2.2
      (M := (⟨5 * M * (max 1 r⁻¹) ^ 2 * (2 * r⁻¹) ^ m, by positivity⟩ : ℝ≥0))).trans_eq
      (by
        change surfaceKernelDomainConst Ω_src δr * (5 * M * (max 1 r⁻¹) ^ 2 * (2 * r⁻¹) ^ m) = _
        dsimp only [C_const, R_const]; ring)
  obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.isOpen_iff.mp hU ε₀ hε₀
  let ρ : ℝ := min r_U (r / 4); have hρ_pos : 0 < ρ := lt_min hr_U_pos (by positivity)
  let M_bd : ℝ := C_const + 1
  have hM_bd_pos : 0 < M_bd :=
    by have := surfaceKernelDomainConst_nonneg Ω_src δr; dsimp only [M_bd, C_const]; positivity
  have hC_le : C_const ≤ M_bd := le_add_of_nonneg_right zero_le_one
  have hRM_le : R_const ≤ ρ⁻¹ := by
    rw [← inv_inv R_const]; exact inv_anti₀ hρ_pos ((min_le_right _ _).trans
      (by dsimp only [R_const]; rw [mul_inv, inv_inv]; nlinarith [hr_pos]))
  refine AnalyticAt.iff_exists_multilinear_series_bound.mpr
    ⟨ρ, hρ_pos, M_bd, hM_bd_pos, fun m ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (A m),
      fun m ↦ by
        rw [ContinuousMultilinearMap.norm_mkPiRing]
        exact (hA_norm m).trans <| (mul_le_mul_of_nonneg_right hC_le (by positivity)).trans <|
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRM_le m) hM_bd_pos.le,
      fun ε hε ↦ ?_⟩
  have hε_U : ε ∈ U := hr_U_sub (Metric.ball_subset_ball (min_le_left _ _) hε)
  have hε_r4 : |ε - ε₀| < r / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hε.trans_le (min_le_right _ _)
  have hmul_lt : |ε - ε₀| * R_const < 2⁻¹ :=
    (by gcongr : |ε - ε₀| * (2 * r⁻¹) < (r / 4) * (2 * r⁻¹)).trans_eq
      (by field_simp [hr_pos.ne']; norm_num)
  have hsummable : Summable fun m : ℕ ↦ (ε - ε₀) ^ m • A m :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact (mul_le_mul_of_nonneg_left ((hA_norm m).trans
        (mul_le_mul_of_nonneg_right hC_le (by positivity))) (by positivity)).trans_eq
        (by rw [mul_pow]; ring))
      ((summable_geometric_of_lt_one (by positivity) (hmul_lt.trans (by norm_num))).mul_left
        M_bd)).of_norm
  have hS_eq : ∑' m : ℕ, (ε - ε₀) ^ m • A m = parametricSurfaceKernelOp (α₁ := α₁) (α₂ := α₂)
      hV hV_bdd hα₂ hW hVW hΩ_bdd hfin g hg U Φ hΦ ε := by
    ext μ z
    let ev := (ClosureC1Holder.evalCLM z).comp (ContinuousLinearMap.apply ℝ
      (ClosureC1Holder α₂ V ℝ) μ)
    have hev : HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m • (A m μ z))
        ((∑' m : ℕ, (ε - ε₀) ^ m • A m) μ z) := by
      simpa [ev] using (hsummable.hasSum.map ev.toAddMonoidHom ev.continuous).congr_fun
        fun m ↦ by simp [ev]
    let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω_src
    have : IsFiniteMeasure σ := ⟨by
      dsimp only [σ]; rw [TauCeti.PDE.euclideanSurfaceMeasure_univ, ← inter_self (frontier Ω_src),
        ← TauCeti.PDE.euclideanSurfaceMeasure_apply Ω_src isClosed_frontier.measurableSet]
      exact hfin⟩
    let k_m : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun m x y ↦
      seriesKernelΦ ε₀ Ψ m ε₀ x (g y)
    let bound : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m _ ↦ (M * ‖μ‖) * (2⁻¹ : ℝ) ^ m
    have hdom : HasSum (fun m : ℕ ↦ ∫ y, ((ε - ε₀) ^ m * k_m m z.val y) *
          extFrontierFun Ω_src (fun w ↦ μ w) y ∂σ)
        (∫ y, Φ ε z.val (g y) * extFrontierFun Ω_src (fun w ↦ μ w) y ∂σ) := by
      refine hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
      · intro m; change AEStronglyMeasurable _ (TauCeti.PDE.euclideanSurfaceMeasure Ω_src)
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        exact ((continuousOn_const.mul ((hd_m m).1.comp (continuousOn_const.prodMk
          continuousOn_id) fun y hy ↦ ⟨hVW z.property, hy⟩)).mul
          (continuousOn_iff_continuous_domRestrict.mpr (μ.continuous.congr fun w ↦
            (extFrontierFun_of_mem _ w.property).symm))).aestronglyMeasurable
            isClosed_frontier.measurableSet
      · intro m; change ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω_src, _
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
          ae_restrict_iff' isClosed_frontier.measurableSet]
        refine Filter.Eventually.of_forall fun y hy ↦ ?_
        have h0 := (hKM (ε₀, z.val, g y)
          ⟨rfl, subset_closure (self_subset_thickening hδr_pos _ z.property), ⟨y, hy, rfl⟩⟩).1 m
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h0
        have hk_bd : ‖k_m m z.val y‖ ≤ M * r⁻¹ ^ m :=
          ((seriesCoeffEval n P m).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right
            (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg _))).trans h0
        have hεr_le : |ε - ε₀| * r⁻¹ ≤ 2⁻¹ :=
          (mul_le_mul_of_nonneg_right hε_r4.le (by positivity)).trans (by
            rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hr_pos.ne', one_mul]; norm_num)
        calc ‖(ε - ε₀) ^ m * k_m m z.val y * extFrontierFun Ω_src (fun w ↦ μ w) y‖
          _ = |ε - ε₀| ^ m * ‖k_m m z.val y‖ * ‖μ ⟨y, hy⟩‖ := by
              rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, extFrontierFun_of_mem _ hy]
          _ ≤ |ε - ε₀| ^ m * (M * r⁻¹ ^ m) * ‖μ‖ := by gcongr; exact μ.norm_apply_le ⟨y, hy⟩
          _ = (M * ‖μ‖) * (|ε - ε₀| * r⁻¹) ^ m := by rw [mul_pow]; ring
          _ ≤ bound m y := by dsimp only [bound]; gcongr
      · exact Filter.Eventually.of_forall fun _ ↦
          Summable.mul_left (M * ‖μ‖) (by simpa only [one_div] using summable_geometric_two)
      · simp only [bound, tsum_mul_left, tsum_geometric_inv_two]; exact integrable_const _
      · change ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω_src, _
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
          ae_restrict_iff' isClosed_frontier.measurableSet]
        refine Filter.Eventually.of_forall fun y hy ↦ ?_
        have hsum_Ψ := (hKM (ε₀, z.val, g y)
          ⟨rfl, subset_closure (self_subset_thickening hδr_pos _ z.property), ⟨y, hy, rfl⟩⟩).2
          ((ε - ε₀ : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : P)) (by
            rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_self, max_eq_left
              (norm_nonneg _), Real.norm_eq_abs]; linarith)
        rw [show (ε₀, z.val, g y) + ((ε - ε₀ : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : P)) =
            (ε, z.val, g y) by ext <;> simp] at hsum_Ψ
        exact (hsum_Ψ.congr_fun fun m ↦ by
          have hvec : (fun _ : Fin m ↦ ((ε - ε₀ : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : P))) =
              fun _ : Fin m ↦ (ε - ε₀) • unitParamVec n P := by ext i <;> simp [unitParamVec]
          rw [hvec, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
          dsimp only [k_m, seriesKernelΦ, seriesCoeffEval]
          simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
          ring).mul_right (extFrontierFun Ω_src (fun w ↦ μ w) y)
    have hdom' : HasSum (fun m : ℕ ↦ (ε - ε₀) ^ m • (A m μ z))
        (parametricSurfaceKernelOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin
          g hg U Φ hΦ ε μ z) := by
      rw [show (fun m : ℕ ↦ (ε - ε₀) ^ m • (A m μ z)) = fun m ↦
          ∫ y, ((ε - ε₀) ^ m * k_m m z.val y) * extFrontierFun Ω_src (fun w ↦ μ w) y ∂σ from
        funext fun m ↦ by
          rw [show A m μ z = _ from surfaceKernelIntegralOp_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _,
            surfaceKernelIntegralFun_def, smul_eq_mul, ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)]
      simpa only [parametricSurfaceKernelOp_apply _ _ _ _ _ _ _ _ _ _ _ _ hε_U,
        surfaceKernelIntegralFun_def] using hdom
    exact hev.unique hdom'
  have hs := hsummable.hasSum; rw [hS_eq] at hs
  exact hs.congr_fun fun m ↦ by
    rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin]

/-- Harmonic parametric surface integral operator into `HarmonicClosureC1Holder α₂ V` when
`x ↦ Φ(ε, x, g(y))` is harmonic on `V` for all `ε ∈ U` and `y ∈ frontier Ω_src`. -/
def parametricSurfaceKernelHarmonicOp (U : Set ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    (hk_harm : ∀ ε ∈ U, ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ Φ ε x (g y)) V)
    (ε : ℝ) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V := by
  classical
  exact if hε : ε ∈ U then
    have hd := parametricKernel_data hW hg hΦ hε
    surfaceKernelIntegralHarmonicOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin (fun x y ↦ Φ ε x (g y))
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (hk_harm ε hε)
  else 0

@[simp]
theorem parametricSurfaceKernelHarmonicOp_apply (U : Set ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    (hk_harm : ∀ ε ∈ U, ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ Φ ε x (g y)) V)
    {ε : ℝ} (hε : ε ∈ U) (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    parametricSurfaceKernelHarmonicOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin
        g hg U Φ hΦ hk_harm ε μ z =
      surfaceKernelIntegralFun Ω_src (fun x y ↦ Φ ε x (g y)) μ z.val := by
  classical
  rw [parametricSurfaceKernelHarmonicOp, dite_eq_left_of_eq_true (eq_true hε),
    surfaceKernelIntegralHarmonicOp_apply]

theorem toClosureC1HolderCLM_comp_parametricSurfaceKernelHarmonicOp (U : Set ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    (hk_harm : ∀ ε ∈ U, ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ Φ ε x (g y)) V)
    {ε : ℝ} (hε : ε ∈ U) :
    HarmonicClosureC1Holder.toClosureC1HolderCLM.comp
        (parametricSurfaceKernelHarmonicOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd
          hfin g hg U Φ hΦ hk_harm ε) =
      parametricSurfaceKernelOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin g hg U
        Φ hΦ ε := by
  ext μ z
  simp only [ContinuousLinearMap.comp_apply, HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply,
    parametricSurfaceKernelHarmonicOp_apply _ _ _ _ _ _ _ _ _ _ _ _ _ hε,
    parametricSurfaceKernelOp_apply _ _ _ _ _ _ _ _ _ _ _ _ hε]

/-- Real analyticity of `parametricSurfaceKernelHarmonicOp` on `U` via isometric descent along
`HarmonicClosureC1Holder.toClosureC1HolderCLM`. -/
theorem analyticOnNhd_parametricSurfaceKernelHarmonicOp {U : Set ℝ} (hU : IsOpen U)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → P → ℝ)
    (hΦ : ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × P ↦ Φ q.1 q.2.1 q.2.2) (ε, x, p))
    (hk_harm : ∀ ε ∈ U, ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ Φ ε x (g y)) V) :
    AnalyticOnNhd ℝ
      (parametricSurfaceKernelHarmonicOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin
        g hg U Φ hΦ hk_harm) U := by
  have hι_base : Isometry (HarmonicClosureC1Holder.toClosureC1HolderCLM :
      HarmonicClosureC1Holder α₂ V →L[ℝ] ClosureC1Holder α₂ V ℝ) :=
    Isometry.of_dist_eq fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub,
        HarmonicClosureC1Holder.toClosureC1HolderCLM_apply, HarmonicClosureC1Holder.norm_def]
  exact AnalyticOnNhd.of_isometry_comp
    (ι := ContinuousLinearMap.compL ℝ (TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ)
      (HarmonicClosureC1Holder α₂ V) (ClosureC1Holder α₂ V ℝ)
      HarmonicClosureC1Holder.toClosureC1HolderCLM)
    (Isometry.of_dist_eq fun T₁ T₂ ↦ (isometry_compPostCLM hι_base).dist_eq T₁ T₂) hU
    (fun _ hε ↦ toClosureC1HolderCLM_comp_parametricSurfaceKernelHarmonicOp hV hV_bdd hα₂ hW hVW
      hΩ_bdd hfin g hg U Φ hΦ hk_harm hε)
    (analyticOnNhd_parametricSurfaceKernelOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin g hg hU Φ hΦ)

end ParametricKernelAPI

end ParametricSurfaceKernel

section OffBoundaryOperators

private lemma coe_le_one_of_ck {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 :=
  (MeasureTheory.hasCkHolderBoundary_iff.mp
    (TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ).2.2.2.choose_spec.choose_spec).2.2.2.1

private lemma surfaceMeasure_lt_top_of_ck {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ :=
  TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
    hΩ.isBoundedLipschitzDomain

private lemma isCompact_frontier_of_bdd {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) : IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

private lemma continuousOn_c1OutwardNormal {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ContinuousOn (TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω)
      (frontier Ω) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((c1OutwardNormalHolder (coe_le_one_of_ck hΩ) hΩ).continuous.congr fun z ↦
      c1OutwardNormalHolder_apply (coe_le_one_of_ck hΩ) hΩ z)

private lemma exists_bounded_open_nhd_disjoint {n : ℕ} {K F : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hF : IsClosed F) (hdisj : Disjoint K F) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Bornology.IsBounded V ∧ K ⊆ V ∧
      Disjoint (closure V) F := by
  obtain ⟨δ, hδ, ht⟩ := hK.exists_thickening_subset_open hF.isOpen_compl hdisj.subset_compl_right
  exact ⟨thickening (δ / 2) K, isOpen_thickening, hK.isBounded.thickening,
    self_subset_thickening (half_pos hδ) K, Set.disjoint_left.mpr fun z hz ↦
      ((closure_minimal (thickening_subset_cthickening (δ / 2) K) isClosed_cthickening).trans
        ((cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans ht)) hz⟩

private lemma analyticAt_neg_fderiv_laplace {n : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ξ v : ℝ × EuclideanSpace ℝ (Fin n) × P → EuclideanSpace ℝ (Fin n)}
    {q : ℝ × EuclideanSpace ℝ (Fin n) × P} (hξ : AnalyticAt ℝ ξ q) (hv : AnalyticAt ℝ v q)
    (hne : ξ q ≠ 0) :
    AnalyticAt ℝ (fun r ↦ -fderiv ℝ (laplaceFundamentalSolution n) (ξ r) (v r)) q :=
  (AnalyticAt.comp (f := fun r ↦ (v r, fderiv ℝ (laplaceFundamentalSolution n) (ξ r)))
    ((ContinuousLinearMap.apply ℝ ℝ).analyticAt_bilinear _)
    (hv.prod ((analyticOnNhd_fderiv_laplaceFundamentalSolution n (ξ q) hne).comp hξ))).neg

private lemma harmonicAt_neg_fderiv_laplace_sub {n : ℕ}
    {y v x : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    HarmonicAt (fun t ↦ -fderiv ℝ (laplaceFundamentalSolution n) (t - y) v) x := by
  have hev : (fun t ↦ -fderiv ℝ (laplaceFundamentalSolution n) (t - y) v) =ᶠ[𝓝 x]
      fun t ↦ -fderiv ℝ (fun s ↦ laplaceFundamentalSolution n (s - y)) t v := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hxy] with t ht
    have hc := ((analyticOnNhd_laplaceFundamentalSolution n (t - y)
      (sub_ne_zero.mpr ht)).differentiableAt.hasFDerivAt.comp t
      ((hasFDerivAt_id t).sub_const y)).fderiv
    change fderiv ℝ (fun s ↦ laplaceFundamentalSolution n (s - y)) t = _ at hc
    rw [hc, ContinuousLinearMap.comp_id]
  exact (harmonicAt_congr_nhds hev).mpr
    ((harmonicOnNhd_laplaceFundamentalSolution_sub n y).fderiv_apply v x hxy).neg

private def singleLayerΦ (n : ℕ) :
    ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun _ x p ↦ laplaceFundamentalSolution n (x - p)

private lemma singleLayer_kernel_analytic {n : ℕ} {Ω_src : Set (EuclideanSpace ℝ (Fin n))} :
    ∀ ε ∈ (univ : Set ℝ), ∀ x ∈ (frontier Ω_src)ᶜ, ∀ p ∈ id '' frontier Ω_src,
      AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        singleLayerΦ n q.1 q.2.1 q.2.2) (ε, x, p) := fun _ _ x hx p ⟨y, hy, hp⟩ ↦ by
  rw [← hp]
  exact AnalyticAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ q.2.1 - q.2.2)
    (analyticOnNhd_laplaceFundamentalSolution n (x - y) (sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)))
    ((analyticAt_fst.comp analyticAt_snd).sub (analyticAt_snd.comp analyticAt_snd))

private lemma singleLayer_harmonicOnNhd {n : ℕ} {V Ω_src : Set (EuclideanSpace ℝ (Fin n))}
    (hdisj : Disjoint (closure V) (frontier Ω_src)) :
    ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ singleLayerΦ n 0 x (id y)) V :=
  fun y hy x hx ↦ harmonicAt_laplaceFundamentalSolution_sub n (x := x) (a := y) fun h ↦
    Set.disjoint_left.mp hdisj (subset_closure hx) (h ▸ hy)

/-- Off-boundary single-layer potential operator
`TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V` when
`Disjoint (closure V) (frontier Ω_src)`. -/
def offBoundarySingleLayerCLM {n : ℕ} {α₁ α₂ : ℝ≥0} {V Ω_src : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (hdisj : Disjoint (closure V) (frontier Ω_src)) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V :=
  have hd := parametricKernel_data isClosed_frontier.isOpen_compl continuousOn_id
    (singleLayer_kernel_analytic (Ω_src := Ω_src)) (mem_univ (0 : ℝ))
  surfaceKernelIntegralHarmonicOp hV hV_bdd hα₂ isClosed_frontier.isOpen_compl
    hdisj.subset_compl_right hΩ_bdd hfin (fun x y ↦ singleLayerΦ n 0 x (id y))
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (singleLayer_harmonicOnNhd hdisj)

@[simp]
theorem offBoundarySingleLayerCLM_apply {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (hdisj : Disjoint (closure V) (frontier Ω_src))
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    offBoundarySingleLayerCLM (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hΩ_bdd hfin hdisj μ z =
      singleLayerPotential Ω_src (extFrontierFun Ω_src fun w ↦ μ w) z.val := by
  dsimp only [offBoundarySingleLayerCLM]
  rw [surfaceKernelIntegralHarmonicOp_apply, surfaceKernelIntegralFun_def,
    singleLayerPotential_def]; dsimp only [singleLayerΦ, id_eq]

/-- Compactness of `offBoundarySingleLayerCLM` into `HarmonicClosureC1Holder α₂ V` whenever
`(α₂ : ℝ) < 1`. -/
theorem isCompactOperator_offBoundarySingleLayerCLM {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) < 1) (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (hdisj : Disjoint (closure V) (frontier Ω_src)) : IsCompactOperator
      (offBoundarySingleLayerCLM (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂.le hΩ_bdd hfin hdisj) :=
  isCompactOperator_surfaceKernelIntegralHarmonicOp hV hV_bdd hα₂
    isClosed_frontier.isOpen_compl hdisj.subset_compl_right hΩ_bdd hfin _ _ _ _ _ _

private def dilatedDoubleLayerΦ (n : ℕ) (a b : ℝ → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun ε x p ↦ -fderiv ℝ (laplaceFundamentalSolution n) (a ε • x - b ε • p.1) p.2

private lemma dilatedDoubleLayer_kernel_analytic {n : ℕ} {W Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) {U : Set ℝ} (a b : ℝ → ℝ) (ha : AnalyticOnNhd ℝ a U) (hb : AnalyticOnNhd ℝ b U)
    (hne : ∀ ε ∈ U, ∀ x ∈ W, ∀ y ∈ frontier Ω, a ε • x - b ε • y ≠ 0) :
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun y ↦ (y, TauCeti.PDE.c1OutwardNormal hn Ω y)
    ∀ ε ∈ U, ∀ x ∈ W, ∀ p ∈ g '' frontier Ω, AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      dilatedDoubleLayerΦ n a b q.1 q.2.1 q.2.2) (ε, x, p) := by
  intro g ε hε x hx p ⟨y, hy, hp⟩; rw [← hp]
  let sm := (ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).analyticAt_bilinear
  exact analyticAt_neg_fderiv_laplace
    (((sm _).comp (((ha ε hε).comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))).sub
      ((sm _).comp (((hb ε hε).comp analyticAt_fst).prod
        (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))))
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)) (hne ε hε x hx y hy)

private lemma dilatedDoubleLayer_harmonicOnNhd {n : ℕ} {V Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (a b : ℝ → ℝ) {ε : ℝ}
    (hne : ∀ x ∈ closure V, ∀ y ∈ frontier Ω, a ε • x - b ε • y ≠ 0) :
    ∀ y ∈ frontier Ω, HarmonicOnNhd
      (fun x ↦ dilatedDoubleLayerΦ n a b ε x (y, TauCeti.PDE.c1OutwardNormal hn Ω y)) V := by
  intro y hy x hx; have hxy := hne x (subset_closure hx) y hy
  by_cases ha0 : a ε = 0
  · simpa only [dilatedDoubleLayerΦ, ha0, zero_smul] using harmonicAt_const _
  · exact (TauCeti.harmonicAt_comp_smul_right_iff (a ε) ha0).mpr
      (harmonicAt_neg_fderiv_laplace_sub (sub_ne_zero.mp hxy))

section DilatedKernel

variable {n : ℕ} {α₁ α₂ : ℝ≥0} {V W Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
  (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1)
  (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω) (hW : IsOpen W) (hVW : closure V ⊆ W)
  (a b : ℝ → ℝ) (ε : ℝ) (ha : AnalyticOnNhd ℝ a (univ : Set ℝ))
  (hb : AnalyticOnNhd ℝ b (univ : Set ℝ)) (hneW : ∀ x ∈ W, ∀ y ∈ frontier Ω, a ε • x - b ε • y ≠ 0)

private def dilatedDoubleLayerHarmonicOp :
    TauCeti.HolderSpace α₁ (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V :=
  have hd := parametricKernel_data hW (continuousOn_id.prodMk (continuousOn_c1OutwardNormal hΩ))
    (dilatedDoubleLayer_kernel_analytic hn a b (ha.mono (subset_univ _)) (hb.mono (subset_univ _))
      fun _ hε' x hx y hy ↦ (mem_singleton_iff.mp hε') ▸ hneW x hx y hy) (mem_singleton ε)
  surfaceKernelIntegralHarmonicOp hV hV_bdd hα₂ hW hVW hΩ.isBounded (surfaceMeasure_lt_top_of_ck hΩ)
    (fun x y ↦ dilatedDoubleLayerΦ n a b ε x (y, TauCeti.PDE.c1OutwardNormal hn Ω y))
    hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    (dilatedDoubleLayer_harmonicOnNhd hn a b fun x hx y hy ↦ hneW x (hVW hx) y hy)

private lemma dilatedDoubleLayerHarmonicOp_apply
    (μ : TauCeti.HolderSpace α₁ (frontier Ω) ℝ) (z : closure V) :
    dilatedDoubleLayerHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩ hW hVW a b ε ha hb hneW μ z =
      -∫ y, fderiv ℝ (laplaceFundamentalSolution n) (a ε • z.val - b ε • y)
          (TauCeti.PDE.c1OutwardNormal hn Ω y) * extFrontierFun Ω (fun w ↦ μ w) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  dsimp only [dilatedDoubleLayerHarmonicOp]
  rw [surfaceKernelIntegralHarmonicOp_apply, surfaceKernelIntegralFun_def, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp [dilatedDoubleLayerΦ]; ring)

private lemma gradHolder_dilatedDoubleLayerHarmonicOp_apply
    (μ : TauCeti.HolderSpace α₁ (frontier Ω) ℝ) (z : closure V) :
    (dilatedDoubleLayerHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩ hW hVW a b ε ha hb
        hneW μ).gradHolder z =
      ∫ y, extFrontierFun Ω (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ dilatedDoubleLayerΦ n a b ε t
          (y, TauCeti.PDE.c1OutwardNormal hn Ω y)) z.val
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have hd := parametricKernel_data hW (continuousOn_id.prodMk (continuousOn_c1OutwardNormal hΩ))
    (dilatedDoubleLayer_kernel_analytic hn a b (ha.mono (subset_univ _)) (hb.mono (subset_univ _))
      fun _ hε' x hx y hy ↦ (mem_singleton_iff.mp hε') ▸ hneW x hx y hy) (mem_singleton ε)
  have heq : (dilatedDoubleLayerHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩ hW hVW a b ε ha hb
      hneW μ).toClosureC1Holder =
      surfaceKernelIntegralOp hV hV_bdd hα₂ hW hVW hΩ.isBounded (surfaceMeasure_lt_top_of_ck hΩ)
        (fun x y ↦ dilatedDoubleLayerΦ n a b ε x (y, TauCeti.PDE.c1OutwardNormal hn Ω y))
        hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 μ := ClosureC1Holder.ext fun w ↦ by
    rw [HarmonicClosureC1Holder.toClosureC1Holder_apply, dilatedDoubleLayerHarmonicOp,
      surfaceKernelIntegralHarmonicOp_apply, surfaceKernelIntegralOp_apply]
  rw [HarmonicClosureC1Holder.gradHolder_eq, heq, gradHolder_surfaceKernelIntegralOp_apply]

end DilatedKernel

/-- Off-boundary double-layer potential operator
`TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V` when
`Disjoint (closure V) (frontier Ω_src)`. -/
def offBoundaryDoubleLayerCLM {n : ℕ} {α₁ α₂ : ℝ≥0} {V Ω_src : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1)
    (hΩ_src : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω_src)
    (hdisj : Disjoint (closure V) (frontier Ω_src)) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V :=
  dilatedDoubleLayerHarmonicOp hn hV hV_bdd hα₂ hΩ_src isClosed_frontier.isOpen_compl
    hdisj.subset_compl_right (fun _ ↦ 1) (fun _ ↦ 1) 0 analyticOnNhd_const analyticOnNhd_const
    fun x hx y hy ↦ by simpa only [one_smul] using sub_ne_zero.mpr fun h : x = y ↦ hx (h ▸ hy)

@[simp]
theorem offBoundaryDoubleLayerCLM_apply {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hV : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1)
    (hΩ_src : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω_src)
    (hdisj : Disjoint (closure V) (frontier Ω_src))
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    offBoundaryDoubleLayerCLM (α₁ := α₁) (α₂ := α₂) hn hV hV_bdd hα₂ hΩ_src hdisj μ z =
      doubleLayerPotential hn Ω_src (extFrontierFun Ω_src fun w ↦ μ w) z.val := by
  dsimp only [offBoundaryDoubleLayerCLM]
  rw [dilatedDoubleLayerHarmonicOp_apply, doubleLayerPotential_def]; simp only [one_smul]

/-- Compactness of `offBoundaryDoubleLayerCLM` into `HarmonicClosureC1Holder α₂ V` whenever
`(α₂ : ℝ) < 1`. -/
theorem isCompactOperator_offBoundaryDoubleLayerCLM {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hV : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) < 1)
    (hΩ_src : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω_src)
    (hdisj : Disjoint (closure V) (frontier Ω_src)) : IsCompactOperator
      (offBoundaryDoubleLayerCLM (α₁ := α₁) (α₂ := α₂) hn hV hV_bdd hα₂.le hΩ_src hdisj) :=
  isCompactOperator_surfaceKernelIntegralHarmonicOp hV hV_bdd hα₂
    isClosed_frontier.isOpen_compl hdisj.subset_compl_right hΩ_src.isBounded
    (surfaceMeasure_lt_top_of_ck hΩ_src) _ _ _ _ _ _

section BoundaryRestrict

variable {n : ℕ} {α₁ α₂ : ℝ≥0} {Ω_tgt Ω_src : Set (EuclideanSpace ℝ (Fin n))}
  (hΩ_tgt : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ω_tgt)
  (hdisj : Disjoint (frontier Ω_tgt) (frontier Ω_src))
  (op : ∀ V, IsOpen V → Bornology.IsBounded V → Disjoint (closure V) (frontier Ω_src) →
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V)

private def boundaryRestrictCLM :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] BoundaryC1Holder α₂ Ω_tgt :=
  have hs := (exists_bounded_open_nhd_disjoint (isCompact_frontier_of_bdd hΩ_tgt.isBounded)
    isClosed_frontier hdisj).choose_spec
  ((BoundaryC1Holder.ofOpenNhdCLM hΩ_tgt hs.1 hs.2.2.1).comp
    HarmonicClosureC1Holder.toClosureC1HolderCLM).comp (op _ hs.1 hs.2.1 hs.2.2.2)

private lemma boundaryRestrictCLM_apply
    {μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hop : ∀ V hV hVb hd (w : closure V), op V hV hVb hd μ w = F w.val) (z : frontier Ω_tgt) :
    boundaryRestrictCLM hΩ_tgt hdisj op μ z = F z.val := by
  dsimp only [boundaryRestrictCLM]
  simp only [ContinuousLinearMap.comp_apply, BoundaryC1Holder.ofOpenNhdCLM_apply,
    HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply]
  exact hop _ _ _ _ _

private lemma isCompactOperator_boundaryRestrictCLM
    (hc : ∀ V hV hVb hd, IsCompactOperator (op V hV hVb hd)) :
    IsCompactOperator (boundaryRestrictCLM hΩ_tgt hdisj op) :=
  (hc _ _ _ _).clm_comp
    ((BoundaryC1Holder.ofOpenNhdCLM hΩ_tgt _ _).comp HarmonicClosureC1Holder.toClosureC1HolderCLM)

end BoundaryRestrict

/-- Off-boundary single-layer boundary restriction operator
`TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] BoundaryC1Holder α₂ Ω_tgt` when
`Disjoint (frontier Ω_tgt) (frontier Ω_src)`. -/
def offBoundarySingleLayerBoundaryCLM {n : ℕ} {α₁ α₂ : ℝ≥0}
    {Ω_tgt Ω_src : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_tgt : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ω_tgt)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (hdisj : Disjoint (frontier Ω_tgt) (frontier Ω_src)) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] BoundaryC1Holder α₂ Ω_tgt :=
  boundaryRestrictCLM hΩ_tgt hdisj fun _ hV hVb hd ↦
    offBoundarySingleLayerCLM hV hVb (coe_le_one_of_ck hΩ_tgt) hΩ_bdd hfin hd

@[simp]
theorem offBoundarySingleLayerBoundaryCLM_apply {n : ℕ} {α₁ α₂ : ℝ≥0}
    {Ω_tgt Ω_src : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_tgt : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ω_tgt)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (hdisj : Disjoint (frontier Ω_tgt) (frontier Ω_src))
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : frontier Ω_tgt) :
    offBoundarySingleLayerBoundaryCLM (α₁ := α₁) (α₂ := α₂) hΩ_tgt hΩ_bdd hfin hdisj μ z =
      singleLayerPotential Ω_src (extFrontierFun Ω_src fun w ↦ μ w) z.val :=
  boundaryRestrictCLM_apply hΩ_tgt hdisj _ (fun _ hV hVb hd _ ↦
    offBoundarySingleLayerCLM_apply hV hVb (coe_le_one_of_ck hΩ_tgt) hΩ_bdd hfin hd μ _) z

/-- Compactness of `offBoundarySingleLayerBoundaryCLM` whenever `(α₂ : ℝ) < 1`. -/
theorem isCompactOperator_offBoundarySingleLayerBoundaryCLM {n : ℕ} {α₁ α₂ : ℝ≥0}
    {Ω_tgt Ω_src : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_tgt : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ω_tgt) (hα₂ : (α₂ : ℝ) < 1)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (hdisj : Disjoint (frontier Ω_tgt) (frontier Ω_src)) : IsCompactOperator
      (offBoundarySingleLayerBoundaryCLM (α₁ := α₁) (α₂ := α₂) hΩ_tgt hΩ_bdd hfin hdisj) :=
  isCompactOperator_boundaryRestrictCLM hΩ_tgt hdisj _ fun _ hV hVb hd ↦
    isCompactOperator_offBoundarySingleLayerCLM hV hVb hα₂ hΩ_bdd hfin hd

/-- Off-boundary double-layer boundary restriction operator
`TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] BoundaryC1Holder α₂ Ω_tgt` when
`Disjoint (frontier Ω_tgt) (frontier Ω_src)`. -/
def offBoundaryDoubleLayerBoundaryCLM {n : ℕ} {α₁ α₂ : ℝ≥0}
    {Ω_tgt Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ_tgt : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ω_tgt)
    (hΩ_src : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω_src)
    (hdisj : Disjoint (frontier Ω_tgt) (frontier Ω_src)) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] BoundaryC1Holder α₂ Ω_tgt :=
  boundaryRestrictCLM hΩ_tgt hdisj fun _ hV hVb hd ↦
    offBoundaryDoubleLayerCLM hn hV hVb (coe_le_one_of_ck hΩ_tgt) hΩ_src hd

@[simp]
theorem offBoundaryDoubleLayerBoundaryCLM_apply {n : ℕ} {α₁ α₂ : ℝ≥0}
    {Ω_tgt Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ_tgt : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ω_tgt)
    (hΩ_src : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω_src)
    (hdisj : Disjoint (frontier Ω_tgt) (frontier Ω_src))
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : frontier Ω_tgt) :
    offBoundaryDoubleLayerBoundaryCLM (α₁ := α₁) (α₂ := α₂) hn hΩ_tgt hΩ_src hdisj μ z =
      doubleLayerPotential hn Ω_src (extFrontierFun Ω_src fun w ↦ μ w) z.val :=
  boundaryRestrictCLM_apply hΩ_tgt hdisj _ (fun _ hV hVb hd _ ↦
    offBoundaryDoubleLayerCLM_apply hn hV hVb (coe_le_one_of_ck hΩ_tgt) hΩ_src hd μ _) z

/-- Compactness of `offBoundaryDoubleLayerBoundaryCLM` whenever `(α₂ : ℝ) < 1`. -/
theorem isCompactOperator_offBoundaryDoubleLayerBoundaryCLM {n : ℕ} {α₁ α₂ : ℝ≥0}
    {Ω_tgt Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hΩ_tgt : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ω_tgt) (hα₂ : (α₂ : ℝ) < 1)
    (hΩ_src : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω_src)
    (hdisj : Disjoint (frontier Ω_tgt) (frontier Ω_src)) : IsCompactOperator
      (offBoundaryDoubleLayerBoundaryCLM (α₁ := α₁) (α₂ := α₂) hn hΩ_tgt hΩ_src hdisj) :=
  isCompactOperator_boundaryRestrictCLM hΩ_tgt hdisj _ fun _ hV hVb hd ↦
    isCompactOperator_offBoundaryDoubleLayerCLM hn hV hVb hα₂ hΩ_src hd

end OffBoundaryOperators

section RescaledLayerFamilies

private lemma analyticOnNhd_compPostCLM {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set ℝ} {F : ℝ → X →L[ℝ] Y} (L : Y →L[ℝ] Z) (hF : AnalyticOnNhd ℝ F U) :
    AnalyticOnNhd ℝ (fun ε ↦ L.comp (F ε)) U :=
  fun ε hε ↦ ((ContinuousLinearMap.compL ℝ X Y Z L).analyticAt _).comp (hF ε hε)

private lemma exists_open_nhd_param_ne_zero {n : ℕ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      F q.1 q.2.1 q.2.2) {ε₀ : ℝ} (hne : ∀ x ∈ K₁, ∀ y ∈ K₂, F ε₀ x y ≠ 0) :
    ∃ (r : ℝ) (V W : Set (EuclideanSpace ℝ (Fin n))), 0 < r ∧ IsOpen V ∧
      Bornology.IsBounded V ∧ K₁ ⊆ V ∧ IsOpen W ∧ closure V ⊆ W ∧
      ∀ ε ∈ ball ε₀ r, ∀ x ∈ W, ∀ y ∈ K₂, F ε x y ≠ 0 := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hεU₁, hKU₂, hprod₁⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ε₀)) (hK₁.prod hK₂)
    ((isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))).isOpen_compl.preimage hF)
    fun ⟨_, x, y⟩ ⟨hε, hx, hy⟩ ↦ by dsimp at hε; rw [mem_singleton_iff.mp hε]; exact hne x hx y hy
  obtain ⟨W, _, hW, _, hK₁W, hK₂U, hprod₂⟩ := generalized_tube_lemma hK₁ hK₂ hU₂ hKU₂
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU₁ ε₀ (hεU₁ rfl)
  obtain ⟨δ, hδ_pos, hthick⟩ := hK₁.exists_thickening_subset_open hW hK₁W
  exact ⟨r, thickening (δ / 2) K₁, W, hr_pos, isOpen_thickening, hK₁.isBounded.thickening,
    self_subset_thickening (half_pos hδ_pos) K₁, hW,
    (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans
      ((cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) _).trans hthick),
    fun ε hε x hx y hy ↦ hprod₁ (mk_mem_prod (hr_sub hε) (hprod₂ (mk_mem_prod hx (hK₂U hy))))⟩

private lemma isOpen_paramAffineNeZeroSet {n : ℕ}
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
    IsOpen {ε : ℝ | ∀ x ∈ K₁, ∀ y ∈ K₂, a ε • x - b ε • y ≠ 0} :=
  Metric.isOpen_iff.mpr fun _ hε₀ ↦ by
    obtain ⟨r, _, _, hr_pos, _, _, hVW, _, hclW, hne⟩ := exists_open_nhd_param_ne_zero hK₁ hK₂
      (fun ε x y ↦ a ε • x - b ε • y)
      (((ha.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).sub
        ((hb.comp continuous_fst).smul (continuous_snd.comp continuous_snd))) hε₀
    exact ⟨r, hr_pos, fun ε hε x hx y hy ↦ hne ε hε x (hclW (subset_closure (hVW hx))) y hy⟩

private lemma analyticOnNhd_dilatedDoubleLayerOp {n : ℕ} {α₁ α₂ : ℝ≥0}
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {V Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n) (hV : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ω)
    (pre : D →L[ℝ] TauCeti.HolderSpace α₁ (frontier Ω) ℝ)
    (a b : ℝ → ℝ) (ha : AnalyticOnNhd ℝ a univ) (hb : AnalyticOnNhd ℝ b univ)
    {U : Set ℝ} (hU_open : IsOpen U)
    (hU : ∀ ε ∈ U, ∀ x ∈ closure V, ∀ y ∈ frontier Ω, a ε • x - b ε • y ≠ 0)
    (T : ℝ → D →L[ℝ] HarmonicClosureC1Holder α₂ V)
    (hT : ∀ ε ∈ U, ∀ μ z, T ε μ z =
      -∫ y, fderiv ℝ (laplaceFundamentalSolution n) (a ε • z.val - b ε • y)
          (TauCeti.PDE.c1OutwardNormal hn Ω y) * extFrontierFun Ω (fun w ↦ (pre μ) w) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) : AnalyticOnNhd ℝ T U := by
  intro ε₀ hε₀
  obtain ⟨r, _, W, hr_pos, _, _, hVW_cl, hW, hclW, hne⟩ := exists_open_nhd_param_ne_zero
    hV_bdd.isCompact_closure (isCompact_frontier_of_bdd hΩ.isBounded)
    (fun ε x y ↦ a ε • x - b ε • y)
    (((ha.continuousOn.comp_continuous continuous_fst fun _ ↦ mem_univ _).smul
      (continuous_fst.comp continuous_snd)).sub
      ((hb.continuousOn.comp_continuous continuous_fst fun _ ↦ mem_univ _).smul
        (continuous_snd.comp continuous_snd))) (hU ε₀ hε₀)
  have hVW : closure V ⊆ W := hVW_cl.trans (subset_closure.trans hclW)
  refine ((((ContinuousLinearMap.compL ℝ D _ _).flip pre).analyticAt _).comp
    (analyticOnNhd_parametricSurfaceKernelHarmonicOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW
      hΩ.isBounded (surfaceMeasure_lt_top_of_ck hΩ)
      (fun y ↦ (y, TauCeti.PDE.c1OutwardNormal hn Ω y))
      (continuousOn_id.prodMk (continuousOn_c1OutwardNormal hΩ)) isOpen_ball
      (dilatedDoubleLayerΦ n a b) (dilatedDoubleLayer_kernel_analytic hn a b
        (ha.mono (subset_univ _)) (hb.mono (subset_univ _)) hne)
      (fun _ hε ↦ dilatedDoubleLayer_harmonicOnNhd hn a b fun x hx y hy ↦
        hne _ hε x (hVW hx) y hy) ε₀ (mem_ball_self hr_pos))).congr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos), hU_open.mem_nhds hε₀] with ε hε hεU
  ext μ z; simp only [Function.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  rw [parametricSurfaceKernelHarmonicOp_apply (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW
      hΩ.isBounded (surfaceMeasure_lt_top_of_ck hΩ) _ _ (ball ε₀ r) (dilatedDoubleLayerΦ n a b)
      _ _ hε, hT ε hεU, surfaceKernelIntegralFun_def, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp [dilatedDoubleLayerΦ]; ring)

/-- Open parameter locus `{ε : ℝ | ∀ x ∈ closure V, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0}` for the
dilated exterior double-layer family. -/
def rescaledDoubleLayerOutSet {n : ℕ} (V Ωi : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {ε : ℝ | ∀ x ∈ closure V, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0}

theorem rescaledDoubleLayerOutSet_def {n : ℕ} (V Ωi : Set (EuclideanSpace ℝ (Fin n))) :
    rescaledDoubleLayerOutSet V Ωi =
      {ε : ℝ | ∀ x ∈ closure V, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0} := by
  rw [rescaledDoubleLayerOutSet]

theorem mem_rescaledDoubleLayerOutSet_iff {n : ℕ} {V Ωi : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    ε ∈ rescaledDoubleLayerOutSet V Ωi ↔ ∀ x ∈ closure V, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0 :=
  Iff.rfl

theorem isOpen_rescaledDoubleLayerOutSet {n : ℕ} {V Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hV_bdd : Bornology.IsBounded V) (hΩi_bdd : Bornology.IsBounded Ωi) :
    IsOpen (rescaledDoubleLayerOutSet V Ωi) := by
  simpa only [rescaledDoubleLayerOutSet_def, one_smul, id_eq] using isOpen_paramAffineNeZeroSet
    hV_bdd.isCompact_closure (isCompact_frontier_of_bdd hΩi_bdd) (fun _ ↦ 1) id
    continuous_const continuous_id

section OutHarmonicAPI

variable {n : ℕ} {α₁ α₂ : ℝ≥0} {V Ωi : Set (EuclideanSpace ℝ (Fin n))}
  (hn : 0 < n) (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1)
  (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ωi)

private def rescaledOutCLM {ε : ℝ} (hε : ε ∈ rescaledDoubleLayerOutSet V Ωi) :
    TauCeti.HolderSpace α₁ (frontier Ωi) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V :=
  dilatedDoubleLayerHarmonicOp hn hV hV_bdd hα₂ hΩi
    ((isCompact_frontier_of_bdd hΩi.isBounded).image
      (continuous_const_smul ε)).isClosed.isOpen_compl
    (fun x hx ⟨y, hy, heq⟩ ↦ (mem_rescaledDoubleLayerOutSet_iff.mp hε) x hx y hy
      (sub_eq_zero.mpr heq.symm))
    (fun _ ↦ 1) id ε analyticOnNhd_const analyticOnNhd_id
    fun x hx y hy ↦ by simpa only [one_smul, id_eq] using sub_ne_zero.mpr fun h ↦ hx ⟨y, hy, h.symm⟩

/-- Real-analytic exterior dilated double-layer family
`ε ↦ (φ ↦ (z ↦ -∫_{∂Ωi} (D S_n)(z - ε y)(ν_{Ωi}(y)) φ(y) dσ_y))` into
`HarmonicClosureC1Holder α₂ V`. -/
def rescaledDoubleLayerOutHarmonicOp (ε : ℝ) :
    TauCeti.HolderSpace α₁ (frontier Ωi) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V := by
  classical
  exact if hε : ε ∈ rescaledDoubleLayerOutSet V Ωi then rescaledOutCLM hn hV hV_bdd hα₂ hΩi hε
  else 0

@[simp]
theorem rescaledDoubleLayerOutHarmonicOp_apply {ε : ℝ} (hε : ε ∈ rescaledDoubleLayerOutSet V Ωi)
    (μ : TauCeti.HolderSpace α₁ (frontier Ωi) ℝ) (z : closure V) :
    rescaledDoubleLayerOutHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩi ε μ z =
      -∫ y, fderiv ℝ (laplaceFundamentalSolution n) (z.val - ε • y)
          (TauCeti.PDE.c1OutwardNormal hn Ωi y) * extFrontierFun Ωi (fun w ↦ μ w) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi) := by
  classical
  rw [rescaledDoubleLayerOutHarmonicOp, dite_eq_left_of_eq_true (eq_true hε)]
  change rescaledOutCLM hn hV hV_bdd hα₂ hΩi hε μ z = _
  exact (dilatedDoubleLayerHarmonicOp_apply hn hV hV_bdd hα₂ hΩi _ _ (fun _ ↦ 1) id ε
    analyticOnNhd_const analyticOnNhd_id _ μ z).trans (by simp only [one_smul, id_eq])

/-- Real analyticity of `rescaledDoubleLayerOutHarmonicOp` on `rescaledDoubleLayerOutSet V Ωi`. -/
theorem analyticOnNhd_rescaledDoubleLayerOutHarmonicOp :
    AnalyticOnNhd ℝ (rescaledDoubleLayerOutHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩi)
      (rescaledDoubleLayerOutSet V Ωi) :=
  analyticOnNhd_dilatedDoubleLayerOp hn hV hV_bdd hα₂ hΩi (ContinuousLinearMap.id ℝ _)
    (fun _ ↦ 1) id analyticOnNhd_const analyticOnNhd_id
    (isOpen_rescaledDoubleLayerOutSet hV_bdd hΩi.isBounded)
    (fun _ hε x hx y hy ↦ by
      simpa only [one_smul, id_eq] using mem_rescaledDoubleLayerOutSet_iff.mp hε x hx y hy)
    _ fun _ hε μ z ↦ by
      simp only [ContinuousLinearMap.id_apply,
        rescaledDoubleLayerOutHarmonicOp_apply hn hV hV_bdd hα₂ hΩi hε, one_smul, id_eq]

/-- Algebraic rescaling relation between `rescaledDoubleLayerOutHarmonicOp` and the double-layer
potential on the dilated domain `ε • Ωi` for `0 < ε`. -/
theorem rescaledDoubleLayerOutHarmonicOp_eq_smul_doubleLayerPotential {ε : ℝ} (hε : 0 < ε)
    (hε_set : ε ∈ rescaledDoubleLayerOutSet V Ωi) (φ : BoundaryC1Holder α₁ Ωi) (z : closure V) :
    rescaledDoubleLayerOutHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩi ε φ.valHolder z =
      (ε ^ (n - 1))⁻¹ * doubleLayerPotential hn (ε • Ωi)
        (extFrontierFun (ε • Ωi) fun w ↦ (BoundaryC1Holder.rescalingCLE hΩi hε).symm φ w)
        z.val := by
  rw [rescaledDoubleLayerOutHarmonicOp_apply hn hV hV_bdd hα₂ hΩi hε_set,
    doubleLayerPotential_def, euclideanSurfaceMeasure_smul_integral hε Ωi, smul_eq_mul]
  have h_ae : (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (z.val - ε • y)
        (TauCeti.PDE.c1OutwardNormal hn (ε • Ωi) (ε • y)) * extFrontierFun (ε • Ωi)
          (fun w ↦ (BoundaryC1Holder.rescalingCLE hΩi hε).symm φ w) (ε • y)) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure Ωi] fun y ↦
      fderiv ℝ (laplaceFundamentalSolution n) (z.val - ε • y)
        (TauCeti.PDE.c1OutwardNormal hn Ωi y) * extFrontierFun Ωi (fun w ↦ φ.valHolder w) y := by
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [c1OutwardNormal_smul hn (isC1Domain_of_isBoundedCkHolderDomain hΩi) hε hy,
      extFrontierFun_of_mem _ ((mem_frontier_smul_iff hε).mp hy),
      BoundaryC1Holder.rescalingCLE_symm_apply, extFrontierFun_of_mem _ hy,
      BoundaryC1Holder.valHolder_apply, show (⟨ε⁻¹ • (ε • y), (mem_frontier_inv_smul_iff hε).mp
        ((mem_frontier_smul_iff hε).mp hy)⟩ : frontier Ωi) = ⟨y, hy⟩ from
        Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hε.ne'])]
  rw [integral_congr_ae h_ae, mul_neg, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'),
    one_mul]

end OutHarmonicAPI

/-- Open parameter locus `{ε : ℝ | ∀ x ∈ frontier Ωo, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0}` for
boundary restriction of the exterior dilated double-layer family. -/
def rescaledDoubleLayerOutBoundarySet {n : ℕ} (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {ε : ℝ | ∀ x ∈ frontier Ωo, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0}

theorem rescaledDoubleLayerOutBoundarySet_def {n : ℕ} (Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))) :
    rescaledDoubleLayerOutBoundarySet Ωo Ωi =
      {ε : ℝ | ∀ x ∈ frontier Ωo, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0} := by
  rw [rescaledDoubleLayerOutBoundarySet]

theorem mem_rescaledDoubleLayerOutBoundarySet_iff {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    ε ∈ rescaledDoubleLayerOutBoundarySet Ωo Ωi ↔
      ∀ x ∈ frontier Ωo, ∀ y ∈ frontier Ωi, x - ε • y ≠ 0 := Iff.rfl

theorem isOpen_rescaledDoubleLayerOutBoundarySet {n : ℕ}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hΩo_bdd : Bornology.IsBounded Ωo)
    (hΩi_bdd : Bornology.IsBounded Ωi) : IsOpen (rescaledDoubleLayerOutBoundarySet Ωo Ωi) := by
  simpa only [rescaledDoubleLayerOutBoundarySet_def, one_smul, id_eq] using
    isOpen_paramAffineNeZeroSet (isCompact_frontier_of_bdd hΩo_bdd)
      (isCompact_frontier_of_bdd hΩi_bdd) (fun _ ↦ 1) id continuous_const continuous_id

section OutBoundaryAPI

variable {n : ℕ} {α₁ α₂ : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
  (hn : 0 < n) (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ωo)
  (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ωi)

private lemma rescaledOutBoundary_nhd_spec
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ωo)
    (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ωi) {ε : ℝ}
    (hε : ε ∈ rescaledDoubleLayerOutBoundarySet Ωo Ωi) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Bornology.IsBounded V ∧
      frontier Ωo ⊆ V ∧ Disjoint (closure V) ((fun y ↦ ε • y) '' frontier Ωi) :=
  exists_bounded_open_nhd_disjoint (isCompact_frontier_of_bdd hΩo.isBounded)
    ((isCompact_frontier_of_bdd hΩi.isBounded).image (continuous_const_smul ε)).isClosed
    (Set.disjoint_left.mpr fun x hx ⟨y, hy, heq⟩ ↦
      (mem_rescaledDoubleLayerOutBoundarySet_iff.mp hε) x hx y hy (sub_eq_zero.mpr heq.symm))

/-- Boundary-valued exterior dilated double-layer family
`TauCeti.HolderSpace α₁ (frontier Ωi) ℝ →L[ℝ] BoundaryC1Holder α₂ Ωo`. -/
def rescaledDoubleLayerOutBoundaryOp (ε : ℝ) :
    TauCeti.HolderSpace α₁ (frontier Ωi) ℝ →L[ℝ] BoundaryC1Holder α₂ Ωo := by
  classical
  exact if hε : ε ∈ rescaledDoubleLayerOutBoundarySet Ωo Ωi then
    have hs := (rescaledOutBoundary_nhd_spec hΩo hΩi hε).choose_spec
    ((BoundaryC1Holder.ofOpenNhdCLM hΩo hs.1 hs.2.2.1).comp
        HarmonicClosureC1Holder.toClosureC1HolderCLM).comp
      (rescaledDoubleLayerOutHarmonicOp hn hs.1 hs.2.1 (coe_le_one_of_ck hΩo) hΩi ε)
  else 0

@[simp]
theorem rescaledDoubleLayerOutBoundaryOp_apply {ε : ℝ}
    (hε : ε ∈ rescaledDoubleLayerOutBoundarySet Ωo Ωi)
    (μ : TauCeti.HolderSpace α₁ (frontier Ωi) ℝ) (z : frontier Ωo) :
    rescaledDoubleLayerOutBoundaryOp (α₂ := α₂) hn hΩo hΩi ε μ z =
      -∫ y, fderiv ℝ (laplaceFundamentalSolution n) (z.val - ε • y)
          (TauCeti.PDE.c1OutwardNormal hn Ωi y) * extFrontierFun Ωi (fun w ↦ μ w) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi) := by
  classical
  rw [rescaledDoubleLayerOutBoundaryOp, dite_eq_left_of_eq_true (eq_true hε)]
  simp only [ContinuousLinearMap.comp_apply, BoundaryC1Holder.ofOpenNhdCLM_apply,
    HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply]
  exact rescaledDoubleLayerOutHarmonicOp_apply _ _ _ _ _ (mem_rescaledDoubleLayerOutSet_iff.mpr
    fun x hx y hy heq ↦ Set.disjoint_left.mp
      (rescaledOutBoundary_nhd_spec hΩo hΩi hε).choose_spec.2.2.2 hx
      ⟨y, hy, (sub_eq_zero.mp heq).symm⟩) μ _

/-- Real analyticity of `rescaledDoubleLayerOutBoundaryOp` on
`rescaledDoubleLayerOutBoundarySet Ωo Ωi`. -/
theorem analyticOnNhd_rescaledDoubleLayerOutBoundaryOp :
    AnalyticOnNhd ℝ (rescaledDoubleLayerOutBoundaryOp (α₂ := α₂) hn hΩo hΩi)
      (rescaledDoubleLayerOutBoundarySet Ωo Ωi) := by
  intro ε₀ hε₀
  obtain ⟨r, V, W, hr_pos, hV, hV_bdd, hFV, _, hVW, hne⟩ := exists_open_nhd_param_ne_zero
    (isCompact_frontier_of_bdd hΩo.isBounded) (isCompact_frontier_of_bdd hΩi.isBounded)
    (fun ε x y ↦ x - ε • y) ((continuous_fst.comp continuous_snd).sub
      (continuous_fst.smul (continuous_snd.comp continuous_snd)))
    (mem_rescaledDoubleLayerOutBoundarySet_iff.mp hε₀)
  refine (analyticOnNhd_compPostCLM ((BoundaryC1Holder.ofOpenNhdCLM hΩo hV hFV).comp
      HarmonicClosureC1Holder.toClosureC1HolderCLM)
    (analyticOnNhd_rescaledDoubleLayerOutHarmonicOp (α₁ := α₁) (α₂ := α₂) hn hV hV_bdd
      (coe_le_one_of_ck hΩo) hΩi) ε₀ (mem_rescaledDoubleLayerOutSet_iff.mpr fun x hx y hy ↦
      hne ε₀ (mem_ball_self hr_pos) x (hVW hx) y hy)).congr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with ε hε; ext μ z
  simp only [ContinuousLinearMap.comp_apply, BoundaryC1Holder.ofOpenNhdCLM_apply,
    HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply,
    rescaledDoubleLayerOutHarmonicOp_apply hn hV hV_bdd (coe_le_one_of_ck hΩo) hΩi
      (mem_rescaledDoubleLayerOutSet_iff.mpr fun x hx y hy ↦ hne ε hε x (hVW hx) y hy),
    rescaledDoubleLayerOutBoundaryOp_apply hn hΩo hΩi
      (mem_rescaledDoubleLayerOutBoundarySet_iff.mpr fun x hx y hy ↦
        hne ε hε x (hVW (subset_closure (hFV hx))) y hy)]

end OutBoundaryAPI

/-- Open parameter locus `{ε : ℝ | ∀ t ∈ closure V, ∀ y ∈ frontier Ωo, ε • t - y ≠ 0}` for the
dilated interior double-layer family. -/
def rescaledDoubleLayerInSet {n : ℕ} (V Ωo : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {ε : ℝ | ∀ t ∈ closure V, ∀ y ∈ frontier Ωo, ε • t - y ≠ 0}

theorem rescaledDoubleLayerInSet_def {n : ℕ} (V Ωo : Set (EuclideanSpace ℝ (Fin n))) :
    rescaledDoubleLayerInSet V Ωo =
      {ε : ℝ | ∀ t ∈ closure V, ∀ y ∈ frontier Ωo, ε • t - y ≠ 0} := by
  rw [rescaledDoubleLayerInSet]

theorem mem_rescaledDoubleLayerInSet_iff {n : ℕ} {V Ωo : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    ε ∈ rescaledDoubleLayerInSet V Ωo ↔ ∀ t ∈ closure V, ε • t ∉ frontier Ωo :=
  ⟨fun h t ht hmem ↦ h t ht (ε • t) hmem (sub_self _),
    fun h t ht _ hy heq ↦ h t ht (sub_eq_zero.mp heq ▸ hy)⟩

theorem isOpen_rescaledDoubleLayerInSet {n : ℕ} {V Ωo : Set (EuclideanSpace ℝ (Fin n))}
    (hV_bdd : Bornology.IsBounded V) (hΩo_bdd : Bornology.IsBounded Ωo) :
    IsOpen (rescaledDoubleLayerInSet V Ωo) := by
  simpa only [rescaledDoubleLayerInSet_def, one_smul, id_eq] using isOpen_paramAffineNeZeroSet
    hV_bdd.isCompact_closure (isCompact_frontier_of_bdd hΩo_bdd) id (fun _ ↦ 1)
    continuous_id continuous_const

section InHarmonicAPI

variable {n : ℕ} {α₁ α₂ : ℝ≥0} {V Ωo : Set (EuclideanSpace ℝ (Fin n))}
  (hn : 0 < n) (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1)
  (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ωo)

private def rescaledInCLM {ε : ℝ} (hε : ε ∈ rescaledDoubleLayerInSet V Ωo) :
    BoundaryC1Holder α₁ Ωo →L[ℝ] HarmonicClosureC1Holder α₂ V :=
  (dilatedDoubleLayerHarmonicOp hn hV hV_bdd hα₂ hΩo
    (isClosed_frontier.isOpen_compl.preimage (continuous_const_smul ε))
    (fun t ht hmem ↦ mem_rescaledDoubleLayerInSet_iff.mp hε t ht hmem) id (fun _ ↦ 1) ε
    analyticOnNhd_id analyticOnNhd_const fun t ht y hy ↦ by
      rw [Set.mem_preimage] at ht
      simpa only [one_smul, id_eq] using sub_ne_zero.mpr fun h : ε • t = y ↦ ht (h ▸ hy)).comp
    BoundaryC1Holder.valHolderCLM

/-- Real-analytic interior dilated double-layer family
`ε ↦ (φ ↦ (t ↦ w_{Ωo}[φ](ε • t)))` into `HarmonicClosureC1Holder α₂ V`. -/
def rescaledDoubleLayerInHarmonicOp (ε : ℝ) :
    BoundaryC1Holder α₁ Ωo →L[ℝ] HarmonicClosureC1Holder α₂ V := by
  classical
  exact if hε : ε ∈ rescaledDoubleLayerInSet V Ωo then rescaledInCLM hn hV hV_bdd hα₂ hΩo hε
  else 0

@[simp]
theorem rescaledDoubleLayerInHarmonicOp_apply {ε : ℝ} (hε : ε ∈ rescaledDoubleLayerInSet V Ωo)
    (φ : BoundaryC1Holder α₁ Ωo) (z : closure V) :
    rescaledDoubleLayerInHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩo ε φ z =
      -∫ y, fderiv ℝ (laplaceFundamentalSolution n) (ε • z.val - y)
          (TauCeti.PDE.c1OutwardNormal hn Ωo y) * extFrontierFun Ωo (fun w ↦ φ w) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωo) := by
  classical
  rw [rescaledDoubleLayerInHarmonicOp, dite_eq_left_of_eq_true (eq_true hε)]
  change rescaledInCLM hn hV hV_bdd hα₂ hΩo hε φ z = _
  exact (dilatedDoubleLayerHarmonicOp_apply hn hV hV_bdd hα₂ hΩo _ _ id (fun _ ↦ 1) ε
    analyticOnNhd_id analyticOnNhd_const _ (BoundaryC1Holder.valHolderCLM φ) z).trans (by
      simp only [one_smul, id_eq, BoundaryC1Holder.valHolderCLM_apply,
        BoundaryC1Holder.valHolder_apply])

/-- Real analyticity of `rescaledDoubleLayerInHarmonicOp` on `rescaledDoubleLayerInSet V Ωo`. -/
theorem analyticOnNhd_rescaledDoubleLayerInHarmonicOp :
    AnalyticOnNhd ℝ (rescaledDoubleLayerInHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩo)
      (rescaledDoubleLayerInSet V Ωo) :=
  analyticOnNhd_dilatedDoubleLayerOp hn hV hV_bdd hα₂ hΩo BoundaryC1Holder.valHolderCLM
    id (fun _ ↦ 1) analyticOnNhd_id analyticOnNhd_const
    (isOpen_rescaledDoubleLayerInSet hV_bdd hΩo.isBounded)
    (fun _ hε t ht y hy heq ↦ by
      simp only [id_eq, one_smul] at heq
      exact mem_rescaledDoubleLayerInSet_iff.mp hε t ht (sub_eq_zero.mp heq ▸ hy))
    _ fun _ hε φ z ↦ by
      simp only [BoundaryC1Holder.valHolderCLM_apply, BoundaryC1Holder.valHolder_apply,
        rescaledDoubleLayerInHarmonicOp_apply hn hV hV_bdd hα₂ hΩo hε, id_eq, one_smul]

theorem rescaledDoubleLayerInHarmonicOp_eq_doubleLayerPotential_comp_smul {ε : ℝ}
    (hε : ∀ t ∈ closure V, ε • t ∉ frontier Ωo) (φ : BoundaryC1Holder α₁ Ωo) (z : closure V) :
    rescaledDoubleLayerInHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩo ε φ z =
      doubleLayerPotential hn Ωo (extFrontierFun Ωo fun w ↦ φ w) (ε • z.val) := by
  rw [rescaledDoubleLayerInHarmonicOp_apply hn hV hV_bdd hα₂ hΩo
    (mem_rescaledDoubleLayerInSet_iff.mpr hε), doubleLayerPotential_def]

/-- Gradient identity `(rescaledDoubleLayerInHarmonicOp ... ε φ).gradHolder z =
ε • fderiv ℝ (w_{Ωo}[φ]) (ε • z)` valid for every `ε : ℝ` (including `ε ≤ 0`) whenever
`∀ t ∈ closure V, ε • t ∉ frontier Ωo`. -/
theorem gradHolder_rescaledDoubleLayerInHarmonicOp_eq {ε : ℝ}
    (hε : ∀ t ∈ closure V, ε • t ∉ frontier Ωo) (φ : BoundaryC1Holder α₁ Ωo) (z : closure V) :
    (rescaledDoubleLayerInHarmonicOp (α₂ := α₂) hn hV hV_bdd hα₂ hΩo ε φ).gradHolder z =
      ε • fderiv ℝ (doubleLayerPotential hn Ωo (extFrontierFun Ωo fun w ↦ φ w)) (ε • z.val) := by
  classical
  have hε_set : ε ∈ rescaledDoubleLayerInSet V Ωo := mem_rescaledDoubleLayerInSet_iff.mpr hε
  obtain ⟨B, hB, hB_bdd, hzB, hdisjB⟩ := exists_bounded_open_nhd_disjoint isCompact_singleton
    isClosed_frontier (Set.disjoint_singleton_left.mpr (hε z.val z.property))
  let u_B := offBoundaryDoubleLayerCLM (α₁ := α₁) (α₂ := α₂) hn hB hB_bdd hα₂ hΩo hdisjB
    φ.valHolder
  have hfd_B : fderiv ℝ (doubleLayerPotential hn Ωo (extFrontierFun Ωo fun w ↦ φ w)) (ε • z.val) =
      u_B.gradHolder ⟨ε • z.val, subset_closure (hzB rfl)⟩ := by
    rw [HarmonicClosureC1Holder.gradHolder_eq]
    exact (ClosureC1Holder.hasFDerivAt_interior hB u_B.toClosureC1Holder (hzB rfl) fun x _ ↦ by
      simp only [HarmonicClosureC1Holder.toClosureC1Holder_apply, u_B,
        offBoundaryDoubleLayerCLM_apply, BoundaryC1Holder.valHolder_apply]).fderiv
  rw [rescaledDoubleLayerInHarmonicOp, dite_eq_left_of_eq_true (eq_true hε_set)]
  have hLHS : (rescaledInCLM hn hV hV_bdd hα₂ hΩo hε_set φ).gradHolder z =
      ∫ y, extFrontierFun Ωo (fun w ↦ (BoundaryC1Holder.valHolderCLM φ) w) y • fderiv ℝ (fun t ↦
          dilatedDoubleLayerΦ n id (fun _ ↦ 1) ε t (y, TauCeti.PDE.c1OutwardNormal hn Ωo y))
        z.val ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωo) :=
    gradHolder_dilatedDoubleLayerHarmonicOp_apply hn hV hV_bdd hα₂ hΩo _ _ id (fun _ ↦ 1) ε
      analyticOnNhd_id analyticOnNhd_const _ (BoundaryC1Holder.valHolderCLM φ) z
  simp only [BoundaryC1Holder.valHolderCLM_apply] at hLHS
  have hRHS : u_B.gradHolder ⟨ε • z.val, subset_closure (hzB rfl)⟩ =
      ∫ y, extFrontierFun Ωo (fun w ↦ φ.valHolder w) y • fderiv ℝ (fun t ↦
          dilatedDoubleLayerΦ n (fun _ ↦ 1) (fun _ ↦ 1) 0 t
            (y, TauCeti.PDE.c1OutwardNormal hn Ωo y))
        (ε • z.val) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωo) :=
    gradHolder_dilatedDoubleLayerHarmonicOp_apply hn hB hB_bdd hα₂ hΩo _ _ (fun _ ↦ 1)
      (fun _ ↦ 1) 0 analyticOnNhd_const analyticOnNhd_const _ φ.valHolder
      ⟨ε • z.val, subset_closure (hzB rfl)⟩
  change (rescaledInCLM hn hV hV_bdd hα₂ hΩo hε_set φ).gradHolder z = _
  rw [hLHS, hfd_B, hRHS, ← integral_smul]
  refine integral_congr_ae ?_
  rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
    ae_restrict_iff' isClosed_frontier.measurableSet]
  refine Filter.Eventually.of_forall fun y hy ↦ ?_
  let ν := TauCeti.PDE.c1OutwardNormal hn Ωo y
  let K : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ -fderiv ℝ (laplaceFundamentalSolution n) (x - y) ν
  have hd_ky : DifferentiableAt ℝ K (ε • z.val) :=
    (harmonicAt_neg_fderiv_laplace_sub fun h ↦ hε z.val z.property
        (by rw [h]; exact hy)).1.differentiableAt
      (by simp)
  have hfd_smul : fderiv ℝ (fun t ↦ dilatedDoubleLayerΦ n id (fun _ ↦ 1) ε t (y, ν)) z.val =
      ε • fderiv ℝ (fun x ↦ dilatedDoubleLayerΦ n (fun _ ↦ 1) (fun _ ↦ 1) 0 x (y, ν))
        (ε • z.val) := by
    rw [show (fun t ↦ dilatedDoubleLayerΦ n id (fun _ ↦ 1) ε t (y, ν)) = K ∘ (fun t ↦ ε • t) from
        funext fun t ↦ by simp [K, dilatedDoubleLayerΦ],
      show (fun x ↦ dilatedDoubleLayerΦ n (fun _ ↦ 1) (fun _ ↦ 1) 0 x (y, ν)) = K from
        funext fun t ↦ by simp [K, dilatedDoubleLayerΦ],
      (hd_ky.hasFDerivAt.comp z.val ((hasFDerivAt_id z.val).const_smul ε)).fderiv]
    ext v; simp
  rw [hfd_smul, smul_comm]

end InHarmonicAPI

section InBoundaryAPI

variable {n : ℕ} {α₁ α₂ : ℝ≥0} {Ωi Ωo : Set (EuclideanSpace ℝ (Fin n))}
  (hn : 0 < n) (hΩi : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₂ : ℝ) Ωi)
  (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α₁ : ℝ) Ωo)

/-- Boundary trace of `rescaledDoubleLayerInHarmonicOp` on `Ωi`:
`BoundaryC1Holder α₁ Ωo →L[ℝ] BoundaryC1Holder α₂ Ωi`. -/
def rescaledDoubleLayerInBoundaryOp (ε : ℝ) :
    BoundaryC1Holder α₁ Ωo →L[ℝ] BoundaryC1Holder α₂ Ωi :=
  (HarmonicClosureC1Holder.boundaryTraceCLM hΩi).comp
    (rescaledDoubleLayerInHarmonicOp hn hΩi.isOpen hΩi.isBounded (coe_le_one_of_ck hΩi) hΩo ε)

@[simp]
theorem rescaledDoubleLayerInBoundaryOp_apply {ε : ℝ}
    (hε : ε ∈ rescaledDoubleLayerInSet Ωi Ωo) (φ : BoundaryC1Holder α₁ Ωo) (z : frontier Ωi) :
    rescaledDoubleLayerInBoundaryOp (α₂ := α₂) hn hΩi hΩo ε φ z =
      doubleLayerPotential hn Ωo (extFrontierFun Ωo fun w ↦ φ w) (ε • z.val) := by
  dsimp only [rescaledDoubleLayerInBoundaryOp]
  rw [ContinuousLinearMap.comp_apply, HarmonicClosureC1Holder.boundaryTraceCLM_apply,
    rescaledDoubleLayerInHarmonicOp_eq_doubleLayerPotential_comp_smul hn hΩi.isOpen hΩi.isBounded
      (coe_le_one_of_ck hΩi) hΩo (mem_rescaledDoubleLayerInSet_iff.mp hε)]

theorem analyticOnNhd_rescaledDoubleLayerInBoundaryOp :
    AnalyticOnNhd ℝ (rescaledDoubleLayerInBoundaryOp (α₂ := α₂) hn hΩi hΩo)
      (rescaledDoubleLayerInSet Ωi Ωo) :=
  analyticOnNhd_compPostCLM _ (analyticOnNhd_rescaledDoubleLayerInHarmonicOp hn hΩi.isOpen
    hΩi.isBounded (coe_le_one_of_ck hΩi) hΩo)

theorem rescaledDoubleLayerInBoundaryOp_zero
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ωo) (φ : BoundaryC1Holder α₁ Ωo) :
    rescaledDoubleLayerInBoundaryOp (α₂ := α₂) hn hΩi hΩo 0 φ =
      BoundaryC1Holder.constCLM
        (doubleLayerPotential hn Ωo (extFrontierFun Ωo fun w ↦ φ w) 0) := by
  ext z
  rw [rescaledDoubleLayerInBoundaryOp_apply hn hΩi hΩo (mem_rescaledDoubleLayerInSet_iff.mpr
    fun t _ ↦ by simpa using h0), zero_smul, BoundaryC1Holder.constCLM_apply]

/-- Normal derivative of `rescaledDoubleLayerInHarmonicOp` on `Ωi`:
`BoundaryC1Holder α₁ Ωo →L[ℝ] TauCeti.HolderSpace α₂ (frontier Ωi) ℝ`. -/
def rescaledDoubleLayerInNormalDerivOp (ε : ℝ) :
    BoundaryC1Holder α₁ Ωo →L[ℝ] TauCeti.HolderSpace α₂ (frontier Ωi) ℝ :=
  (HarmonicClosureC1Holder.normalDerivCLM hΩi).comp
    (rescaledDoubleLayerInHarmonicOp hn hΩi.isOpen hΩi.isBounded (coe_le_one_of_ck hΩi) hΩo ε)

@[simp]
theorem rescaledDoubleLayerInNormalDerivOp_apply {ε : ℝ}
    (hε : ε ∈ rescaledDoubleLayerInSet Ωi Ωo) (φ : BoundaryC1Holder α₁ Ωo) (z : frontier Ωi) :
    rescaledDoubleLayerInNormalDerivOp (α₂ := α₂) hn hΩi hΩo ε φ z =
      ε * fderiv ℝ (doubleLayerPotential hn Ωo (extFrontierFun Ωo fun w ↦ φ w)) (ε • z.val)
        (TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩi.two_le_dim) Ωi z.val) := by
  dsimp only [rescaledDoubleLayerInNormalDerivOp]
  rw [ContinuousLinearMap.comp_apply, HarmonicClosureC1Holder.normalDerivCLM_apply,
    gradHolder_rescaledDoubleLayerInHarmonicOp_eq hn hΩi.isOpen hΩi.isBounded
      (coe_le_one_of_ck hΩi) hΩo (mem_rescaledDoubleLayerInSet_iff.mp hε), smul_apply, smul_eq_mul]

theorem analyticOnNhd_rescaledDoubleLayerInNormalDerivOp :
    AnalyticOnNhd ℝ (rescaledDoubleLayerInNormalDerivOp (α₂ := α₂) hn hΩi hΩo)
      (rescaledDoubleLayerInSet Ωi Ωo) :=
  analyticOnNhd_compPostCLM _ (analyticOnNhd_rescaledDoubleLayerInHarmonicOp hn hΩi.isOpen
    hΩi.isBounded (coe_le_one_of_ck hΩi) hΩo)

theorem rescaledDoubleLayerInNormalDerivOp_zero
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ωo) (φ : BoundaryC1Holder α₁ Ωo) :
    rescaledDoubleLayerInNormalDerivOp (α₂ := α₂) hn hΩi hΩo 0 φ = 0 := by
  ext z
  rw [rescaledDoubleLayerInNormalDerivOp_apply hn hΩi hΩo (mem_rescaledDoubleLayerInSet_iff.mpr
    fun t _ ↦ by simpa using h0), zero_mul, TauCeti.HolderSpace.zero_apply]

end InBoundaryAPI

end RescaledLayerFamilies

end HolderPotential

end
