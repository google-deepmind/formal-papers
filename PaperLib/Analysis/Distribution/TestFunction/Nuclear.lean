/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.MeasureTheory.Constructions.SuslinSpace
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Nuclearity, Separability, Polish, and Barrelled Structure of Test-Function Spaces

Reusable locally convex, descriptive-set-theoretic, and duality infrastructure for real Schwartz
spaces `𝓢(E, ℝ)`, fixed-compact test-function spaces `𝓓_{K}(E, ℝ)`, and full test-function
spaces `𝓓(Ω, ℝ)` on open subsets `Ω` of finite-dimensional real normed spaces `E`.

## Main declarations

- `ContinuousLinearMap.tsum_mem_nuclearOperators`,
  `ContinuousLinearMap.restrictScalars_mem_nuclearOperators`,
  `IsNuclearSpace.restrictScalars_real`: norm-convergent nuclear operator sums and
  complex-to-real nuclearity descent.
- `SchwartzMap.isNuclearSpace_real`, `SchwartzMap.isSchwartzSpace_real`,
  `SchwartzMap.separableSpace`, `SchwartzMap.secondCountableTopology`,
  `SchwartzMap.polishSpace`, `SchwartzMap.isSuslinSpace`: nuclearity, separability, Polishness,
  and Suslin structure for Schwartz spaces on finite-dimensional real normed spaces.
- `ContDiffMapSupportedIn.isFrechetSpace`, `ContDiffMapSupportedIn.secondCountableTopology`,
  `ContDiffMapSupportedIn.separableSpace`, `ContDiffMapSupportedIn.polishSpace`,
  `ContDiffMapSupportedIn.isSuslinSpace`, `ContDiffMapSupportedIn.toSchwartzCLM`,
  `ContDiffMapSupportedIn.isInducing_toSchwartzCLM`, `ContDiffMapSupportedIn.isNuclearSpace`,
  `ContDiffMapSupportedIn.isSchwartzSpace`: Fréchet, Polish, Suslin, Schwartz-embedding, and
  nuclear structure of `𝓓_{K}(E, ℝ)`.
- `TestFunction.barrelledSpace`, `TestFunction.bornologicalSpace`, `TestFunction.openExhaustion`,
  `TestFunction.openExhaustion_subset_opens`, `TestFunction.openExhaustion_mono`,
  `TestFunction.exists_subset_openExhaustion_of_isCompact`,
  `TestFunction.separableSpace`, `TestFunction.isSuslinSpace`,
  `TestFunction.isNuclearSpace`, `TestFunction.isSchwartzSpace`: barrelledness, bornologicality,
  compact exhaustion, separability, Suslinness, nuclearity, and Schwartz structure of `𝓓(Ω, ℝ)`.
- `TestFunction.toSchwartzRealCLM`, `TestFunction.toSchwartzRealCLM_injective`: canonical
  continuous inclusion `𝓓(⊤, ℝ) →L[ℝ] 𝓢(E, ℝ)`.
- `TestFunction.nontrivial_euclideanSpace_fin_two`: positive non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Jobst Ziebell, *$\theta$-splitting Densities and Reflection Positivity*, arXiv:2308.01051
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ContDiffMapSupportedIn Distributions ENNReal
  NNReal SchwartzMap TestFunction

/-! ### Nuclear operator series and complex-to-real descent -/

namespace ContinuousLinearMap

section NuclearSumsAndScalars

open TauCeti

/-- Every sequence of nuclear operators whose nuclear gauges are dominated by a summable
nonnegative real sequence sums in operator norm to a nuclear operator. -/
theorem tsum_mem_nuclearOperators {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {L : ℕ → E →L[𝕜] F} (hL : ∀ n, L n ∈ nuclearOperators 𝕜 E F)
    {a : ℕ → ℝ} (ha_nonneg : ∀ n, 0 ≤ a n) (ha : Summable a)
    (hbound : ∀ n, nuclearGauge 𝕜 E F (L n) ≤ ENNReal.ofReal (a n)) :
    Summable L ∧ (∑' n, L n) ∈ nuclearOperators 𝕜 E F := by
  let M : ℕ → NuclearOperator 𝕜 E F := fun n ↦ NuclearOperator.mk' (hL n)
  have hM_norm : ∀ n, ‖M n‖ ≤ a n := fun n ↦ by
    rw [OperatorGauge.Carrier.norm_def, NuclearOperator.toContinuousLinearMap_mk']
    exact ENNReal.toReal_le_of_le_ofReal (ha_nonneg n) (hbound n)
  have hM_sum : Summable M := Summable.of_norm_bounded ha fun n ↦ hM_norm n
  let incl : NuclearOperator 𝕜 E F →L[𝕜] (E →L[𝕜] F) :=
    OperatorGauge.Carrier.toContinuousLinearMapL (nuclearGauge 𝕜 E F)
  have hL_hasSum : HasSum L (∑' n, M n).toContinuousLinearMap := by
    simpa [incl, M] using incl.hasSum hM_sum.hasSum
  exact ⟨hL_hasSum.summable, hL_hasSum.tsum_eq ▸ (∑' n, M n).toContinuousLinearMap_mem⟩

/-- Restricting scalars of a `ℂ`-nuclear operator between complex Banach spaces preserves
nuclearity over `ℝ`. -/
theorem restrictScalars_mem_nuclearOperators {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hT : T ∈ nuclearOperators ℂ E F) :
    T.restrictScalars ℝ ∈ nuclearOperators ℝ E F := by
  obtain ⟨f, y, hfy, hsum⟩ := mem_nuclearOperators_iff_exists_hasSum.mp hT
  let gRe : ℕ → StrongDual ℝ E := fun n ↦ Complex.reCLM.comp ((f n).restrictScalars ℝ)
  let gIm : ℕ → StrongDual ℝ E := fun n ↦ Complex.imCLM.comp ((f n).restrictScalars ℝ)
  have hgRe_le : ∀ n, ‖gRe n‖ ≤ ‖f n‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    simpa [gRe] using (Complex.abs_re_le_norm (f n x)).trans ((f n).le_opNorm x)
  have hgIm_le : ∀ n, ‖gIm n‖ ≤ ‖f n‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    simpa [gIm] using (Complex.abs_im_le_norm (f n x)).trans ((f n).le_opNorm x)
  let opRe : ℕ → E →L[ℝ] F := fun n ↦ (gRe n).smulRight (y n)
  let opIm : ℕ → E →L[ℝ] F := fun n ↦ (gIm n).smulRight ((Complex.I : ℂ) • y n)
  have hopRe_sum : Summable fun n ↦ ‖opRe n‖ :=
    hfy.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hgRe_le n) (norm_nonneg _)
  have hopIm_sum : Summable fun n ↦ ‖opIm n‖ :=
    hfy.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hgIm_le n) (norm_nonneg _)
  have h1_mem : (∑' n, opRe n) ∈ nuclearOperators ℝ E F := by
    rw [mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨gRe, y, hfy.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (hgRe_le n) (norm_nonneg _), fun x ↦ ?_⟩
    simpa [opRe] using (ContinuousLinearMap.apply ℝ F x).hasSum hopRe_sum.of_norm.hasSum
  have h2_mem : (∑' n, opIm n) ∈ nuclearOperators ℝ E F := by
    rw [mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨gIm, fun n ↦ (Complex.I : ℂ) • y n,
      hfy.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact mul_le_mul_of_nonneg_right (hgIm_le n) (norm_nonneg _),
      fun x ↦ ?_⟩
    simpa [opIm] using (ContinuousLinearMap.apply ℝ F x).hasSum hopIm_sum.of_norm.hasSum
  have hT_eq : T.restrictScalars ℝ = (∑' n, opRe n) + (∑' n, opIm n) := by
    ext x
    have h1x : HasSum (fun n ↦ gRe n x • y n) ((∑' n, opRe n) x) := by
      simpa [opRe] using (ContinuousLinearMap.apply ℝ F x).hasSum hopRe_sum.of_norm.hasSum
    have h2x : HasSum (fun n ↦ gIm n x • ((Complex.I : ℂ) • y n)) ((∑' n, opIm n) x) := by
      simpa [opIm] using (ContinuousLinearMap.apply ℝ F x).hasSum hopIm_sum.of_norm.hasSum
    have hsum_add : HasSum (fun n ↦ f n x • y n) ((∑' n, opRe n) x + (∑' n, opIm n) x) := by
      refine (h1x.add h2x).congr_fun fun n ↦ ?_
      have hreim : (gRe n x : ℝ) • y n + (gIm n x : ℝ) • ((Complex.I : ℂ) • y n) =
          f n x • y n := by
        simp only [gRe, gIm, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, Complex.imCLM_apply]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
          smul_smul, ← add_smul]
        congr 1
        simpa [mul_comm] using Complex.re_add_im (f n x)
      exact hreim.symm
    exact (hsum x).unique hsum_add
  rw [hT_eq]
  exact Submodule.add_mem _ h1_mem h2_mem

end NuclearSumsAndScalars

end ContinuousLinearMap

section ComplexToRealNuclear

private theorem complex_smul_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (z : ℂ) (w : V) :
    z • w = z.re • w + z.im • ((Complex.I : ℂ) • w) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, ← add_smul]
  congr 1
  simpa [mul_comm] using (Complex.re_add_im z).symm

private theorem complexify_term_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (p : Seminorm ℝ V) (w : V)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    p (z • w) ≤ p w + p ((Complex.I : ℂ) • w) := by
  have hz_norm : ‖z‖ = 1 := by simpa using hz
  rw [complex_smul_decomp]
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz_norm
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans_eq hz_norm
  nlinarith [apply_nonneg p w, apply_nonneg p ((Complex.I : ℂ) • w)]

private theorem complexify_bddAbove {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (p : Seminorm ℝ V) (w : V) :
    BddAbove (Set.range fun z : Metric.sphere (0 : ℂ) 1 ↦ p ((z : ℂ) • w)) :=
  ⟨p w + p ((Complex.I : ℂ) • w), by
    rintro _ ⟨z, rfl⟩
    exact complexify_term_le p w z.property⟩

private noncomputable def complexifySeminorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (p : Seminorm ℝ V) : Seminorm ℂ V where
  toFun x := ⨆ z : Metric.sphere (0 : ℂ) 1, p ((z : ℂ) • x)
  map_zero' := by simp
  add_le' x y := by
    have : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
    refine ciSup_le fun z ↦ ?_
    rw [smul_add]
    exact (map_add_le_add p _ _).trans
      (add_le_add (le_ciSup (complexify_bddAbove p x) z)
        (le_ciSup (complexify_bddAbove p y) z))
  neg' x := by
    refine iSup_congr fun z ↦ ?_
    rw [smul_neg, map_neg_eq_map]
  smul' c x := by
    by_cases hc : c = 0
    · simp [hc]
    · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let u : ℂ := (‖c‖⁻¹ : ℝ) • c
      have hu : u ∈ Metric.sphere (0 : ℂ) 1 := by
        simp [u, inv_mul_cancel₀ hnorm_pos.ne']
      have hu_norm : ‖u‖ = 1 := by simpa using hu
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
      let e : Metric.sphere (0 : ℂ) 1 ≃ Metric.sphere (0 : ℂ) 1 :=
        { toFun := fun z ↦ ⟨(z : ℂ) * u, by
            have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
            simp [hz1, hu_norm]⟩
          invFun := fun z ↦ ⟨(z : ℂ) * u⁻¹, by
            have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
            simp [hz1, hu_norm]⟩
          left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by simp [mul_assoc, mul_inv_cancel₀ hu_ne]
          right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by simp [mul_assoc, inv_mul_cancel₀ hu_ne] }
      have hterm : ∀ z : Metric.sphere (0 : ℂ) 1,
          p ((z : ℂ) • (c • x)) = ‖c‖ * p ((e z : ℂ) • x) := fun z ↦ by
        have hc_eq : (z : ℂ) • (c • x) = ‖c‖ • ((e z : ℂ) • x) := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul]
          congr 1
          simp only [e, Equiv.coe_fn_mk, u, Complex.real_smul]
          have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
          calc
            (z : ℂ) * c = (‖c‖ : ℂ) * ((z : ℂ) * (((‖c‖ : ℂ)⁻¹) * c)) := by
              field_simp [hne]
            _ = (‖c‖ : ℂ) * ((z : ℂ) * (((‖c‖⁻¹ : ℝ) : ℂ) * c)) := by simp
        rw [hc_eq, map_smul_eq_mul, Real.norm_of_nonneg hnorm_pos.le]
      simp_rw [hterm]
      have : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
      rw [← Real.mul_iSup_of_nonneg hnorm_pos.le]
      congr 1
      exact e.iSup_congr fun _ ↦ rfl

private theorem le_complexifySeminorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] (p : Seminorm ℝ V) :
    p ≤ (complexifySeminorm p).restrictScalars ℝ := fun x ↦ by
  let z1 : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  change p x ≤ ⨆ z : Metric.sphere (0 : ℂ) 1, p ((z : ℂ) • x)
  simpa [z1] using le_ciSup (complexify_bddAbove p x) z1

private theorem continuous_complexifySeminorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul ℂ V] {p : Seminorm ℝ V} (hp : Continuous p) :
    Continuous (complexifySeminorm p) := by
  let mulI : V →ₗ[ℝ] V :=
    { toFun := fun x ↦ (Complex.I : ℂ) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
          RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul, mul_comm] }
  let r : Seminorm ℝ V := p + p.comp mulI
  have hr_cont : Continuous r :=
    hp.add (hp.comp (continuous_const_smul (Complex.I : ℂ)))
  have hle : (complexifySeminorm p).restrictScalars ℝ ≤ r := fun x ↦ by
    have : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨⟨1, by simp⟩⟩
    exact ciSup_le fun z ↦ complexify_term_le p x z.property
  exact Seminorm.continuous_of_le (p := (complexifySeminorm p).restrictScalars ℝ) hr_cont hle

private noncomputable def localCompletionRestrictScalarsEquiv {V : Type*} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] (q : Seminorm ℂ V) :
    (q.restrictScalars ℝ).LocalCompletion ≃L[ℝ] q.LocalCompletion :=
  let qR := q.restrictScalars ℝ
  let fR : V →ₗ[ℝ] q.LocalCompletion := q.toLocalCompletion.restrictScalars ℝ
  let fC : V →ₗ[ℝ] qR.LocalCompletion := qR.toLocalCompletion
  let fwd : qR.LocalCompletion →L[ℝ] q.LocalCompletion :=
    qR.localCompletionLift fR 1 fun x ↦ by simp [fR, qR]
  let invPre : q.Pre →L[ℝ] qR.LocalCompletion :=
    (fC.comp (q.ofPre.toLinearMap.restrictScalars ℝ)).mkContinuous 1 fun x ↦ by
      simp [fC, qR, Seminorm.Pre.norm_def]
  let invC : UniformSpace.Completion q.Pre →L[ℝ] qR.LocalCompletion := invPre.fromCompletion
  let inv : q.LocalCompletion →L[ℝ] qR.LocalCompletion := invC
  have hinv_coe : ∀ a : V, inv (q.toLocalCompletion a) = qR.toLocalCompletion a := fun a ↦ by
    have h2 : invC ((q.toPre a : q.Pre) : UniformSpace.Completion q.Pre) = invPre (q.toPre a) :=
      ContinuousLinearMap.fromCompletion_apply_coe invPre (q.toPre a)
    change invC ((q.toPre a : q.Pre) : UniformSpace.Completion q.Pre) = qR.toLocalCompletion a
    rw [h2]
    simp [invPre, fC]
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (ContinuousLinearMap.ext fun y ↦ by
      change fwd (inv y) = y
      induction y using q.localCompletionInduction with
      | hclosed => exact isClosed_eq (fwd.continuous.comp inv.continuous) continuous_id
      | ih a =>
        rw [hinv_coe]
        exact Seminorm.localCompletionLift_apply_toLocalCompletion qR fR 1
          (fun x ↦ by simp [fR, qR]) a)
    (ContinuousLinearMap.ext fun x ↦ by
      change inv (fwd x) = x
      induction x using qR.localCompletionInduction with
      | hclosed => exact isClosed_eq (inv.continuous.comp fwd.continuous) continuous_id
      | ih a =>
        have hfwd : fwd (qR.toLocalCompletion a) = q.toLocalCompletion a :=
          Seminorm.localCompletionLift_apply_toLocalCompletion qR fR 1
            (fun x ↦ by simp [fR, qR]) a
        rw [hfwd, hinv_coe])

private theorem localCompletionRestrictScalarsEquiv_apply {V : Type*} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] (q : Seminorm ℂ V) (a : V) :
    localCompletionRestrictScalarsEquiv q ((q.restrictScalars ℝ).toLocalCompletion a) =
      q.toLocalCompletion a :=
  Seminorm.localCompletionLift_apply_toLocalCompletion (q.restrictScalars ℝ)
    (q.toLocalCompletion.restrictScalars ℝ) 1 (fun x ↦ by simp) a

private theorem localCompletionRestrictScalarsEquiv_symm_apply {V : Type*} [AddCommGroup V]
    [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V] (q : Seminorm ℂ V) (a : V) :
    (localCompletionRestrictScalarsEquiv q).symm (q.toLocalCompletion a) =
      (q.restrictScalars ℝ).toLocalCompletion a := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  exact (localCompletionRestrictScalarsEquiv_apply q a).symm

/-- Every complex nuclear space is also a real nuclear space under scalar restriction. -/
theorem IsNuclearSpace.restrictScalars_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul ℂ V] [hV : IsNuclearSpace ℂ V] : IsNuclearSpace ℝ V := by
  refine ⟨fun p hp ↦ ?_⟩
  let pC := complexifySeminorm p
  have hp_le_pC : p ≤ pC.restrictScalars ℝ := le_complexifySeminorm p
  have hpC_cont : Continuous pC := continuous_complexifySeminorm hp
  obtain ⟨qC, hqC_cont, hpqC, hnucC⟩ := hV.exists_le_mem_nuclearOperators pC hpC_cont
  let q := qC.restrictScalars ℝ
  have hpq : p ≤ q := hp_le_pC.trans hpqC
  refine ⟨q, hqC_cont, hpq, ?_⟩
  let eP := localCompletionRestrictScalarsEquiv pC
  let eQ := localCompletionRestrictScalarsEquiv qC
  let jP : (pC.restrictScalars ℝ).LocalCompletion →L[ℝ] p.LocalCompletion :=
    Seminorm.localLinkingOfLe hp_le_pC
  have hnucR : (Seminorm.localLinkingOfLe hpqC).restrictScalars ℝ ∈
      TauCeti.nuclearOperators ℝ qC.LocalCompletion pC.LocalCompletion :=
    ContinuousLinearMap.restrictScalars_mem_nuclearOperators hnucC
  have hfac : Seminorm.localLinkingOfLe hpq =
      jP.comp (eP.symm.toContinuousLinearMap.comp
        (((Seminorm.localLinkingOfLe hpqC).restrictScalars ℝ).comp eQ.toContinuousLinearMap)) := by
    ext x
    induction x using q.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      have heQ : eQ (q.toLocalCompletion a) = qC.toLocalCompletion a :=
        localCompletionRestrictScalarsEquiv_apply qC a
      have heP : eP.symm (pC.toLocalCompletion a) = (pC.restrictScalars ℝ).toLocalCompletion a :=
        localCompletionRestrictScalarsEquiv_symm_apply pC a
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, heQ]
      change p.toLocalCompletion a =
        jP (eP.symm ((Seminorm.localLinkingOfLe hpqC) (qC.toLocalCompletion a)))
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, heP]
      simp [jP]
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _
    (TauCeti.comp_left_mem_nuclearOperators _
      (TauCeti.comp_right_mem_nuclearOperators hnucR _))

end ComplexToRealNuclear

/-! ### Real Schwartz space nuclearity, separability, Polishness, and Suslinness -/

namespace SchwartzMap

section FiniteDimensional

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def euclideanSpaceEquiv :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm

private noncomputable def schwartzComplexEuclidCLE (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] :
    𝓢(E, F) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (compCLMOfContinuousLinearEquiv ℂ (euclideanSpaceEquiv E).symm)
    (compCLMOfContinuousLinearEquiv ℂ (euclideanSpaceEquiv E))
    (ContinuousLinearMap.ext fun g ↦ by ext y; simp)
    (ContinuousLinearMap.ext fun f ↦ by ext x; simp)

/-- Every complex Schwartz space `𝓢(E, ℂ)` on a finite-dimensional real normed space `E` is
nuclear over `ℂ`. -/
theorem isNuclearSpace_complex : IsNuclearSpace ℂ 𝓢(E, ℂ) :=
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) :=
    SchwartzMap.isNuclearSpace (Module.finrank ℝ E)
  IsNuclearSpace.of_continuousLinearEquiv (schwartzComplexEuclidCLE E ℂ)

/-- Every real Schwartz space `𝓢(E, ℝ)` on a finite-dimensional real normed space `E` is
nuclear over `ℝ`. -/
theorem isNuclearSpace_real : IsNuclearSpace ℝ 𝓢(E, ℝ) := by
  have _ : IsNuclearSpace ℂ 𝓢(E, ℂ) := isNuclearSpace_complex E
  have _ : IsNuclearSpace ℝ 𝓢(E, ℂ) := IsNuclearSpace.restrictScalars_real
  have _ : PolynormableSpace ℝ 𝓢(E, ℂ) := (schwartz_withSeminorms ℝ E ℂ).toPolynormableSpace
  let f : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ) := postcompCLM Complex.ofRealCLM
  let g : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℝ) := postcompCLM Complex.reCLM
  have hgf : ∀ φ : 𝓢(E, ℝ), g (f φ) = φ := fun φ ↦ by ext x; simp [f, g]
  let S : Submodule ℝ 𝓢(E, ℂ) := LinearMap.range f.toLinearMap
  let fwd : 𝓢(E, ℝ) →L[ℝ] S := f.codRestrict S fun φ ↦ ⟨φ, rfl⟩
  let inv : S →L[ℝ] 𝓢(E, ℝ) := g.comp S.subtypeL
  let e : 𝓢(E, ℝ) ≃L[ℝ] S := ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (ContinuousLinearMap.ext fun ⟨_, φ, rfl⟩ ↦ Subtype.ext (congrArg f (hgf φ)))
    (ContinuousLinearMap.ext fun φ ↦ hgf φ)
  have _ : IsNuclearSpace ℝ S := IsNuclearSpace.submodule S
  exact IsNuclearSpace.of_continuousLinearEquiv e

/-- Every real Schwartz space `𝓢(E, ℝ)` on a finite-dimensional real normed space `E` is a
Schwartz locally convex space (`IsSchwartzSpace ℝ 𝓢(E, ℝ)`). -/
theorem isSchwartzSpace_real : IsSchwartzSpace ℝ 𝓢(E, ℝ) :=
  let _ : IsNuclearSpace ℝ 𝓢(E, ℝ) := isNuclearSpace_real E
  IsNuclearSpace.toIsSchwartzSpace

end FiniteDimensional

section PolishAndSuslin

private theorem denseRange_rat_complex :
    DenseRange fun p : ℚ × ℚ ↦ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  have hq : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hprod : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hq.prodMap hq
  have he : DenseRange Complex.equivRealProdCLM.symm :=
    Complex.equivRealProdCLM.symm.surjective.denseRange
  have heq : (fun p : ℚ × ℚ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
      Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) := by
    funext ⟨a, b⟩
    change (a : ℂ) + (b : ℂ) * Complex.I = Complex.equivRealProdCLM.symm ((a : ℝ), (b : ℝ))
    rw [Complex.equivRealProdCLM_symm_apply]
    simp
  rw [heq]
  exact he.comp hprod Complex.equivRealProdCLM.symm.continuous

private theorem separableSpace_euclideanSpace_complex (d : ℕ) :
    SeparableSpace 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := by
  let term : (Fin d → ℕ) × ℚ × ℚ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun p ↦ ((p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.I) • hermitePiSchwartz d p.1
  let Φ : Finset ((Fin d → ℕ) × ℚ × ℚ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun s ↦ ∑ p ∈ s, term p
  refine ⟨⟨Set.range Φ, Set.countable_range Φ, fun f ↦ ?_⟩⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  have hsum : Tendsto (fun s : Finset (Fin d → ℕ) ↦
      ∑ α ∈ s, hermiteCoeffCLM d α f • hermitePiSchwartz d α) atTop (𝓝 f) :=
    SchwartzMap.hasSum_hermite_expansion f
  obtain ⟨s, hs⟩ := (hsum.eventually (interior_mem_nhds.mpr hU)).exists
  let coeffMap : (s → ℂ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun c ↦ ∑ α : s, c α • hermitePiSchwartz d α.val
  have hcont : Continuous coeffMap := by fun_prop
  have hcoeff0 : coeffMap (fun α : s ↦ hermiteCoeffCLM d α.val f) ∈ interior U := by
    rw [show coeffMap (fun α : s ↦ hermiteCoeffCLM d α.val f) =
        ∑ α ∈ s, hermiteCoeffCLM d α f • hermitePiSchwartz d α from
      Finset.sum_coe_sort s fun α ↦ hermiteCoeffCLM d α f • hermitePiSchwartz d α]
    exact hs
  have hdense_pi : DenseRange
      (fun q : s → ℚ × ℚ ↦ fun α : s ↦ ((q α).1 : ℂ) + ((q α).2 : ℂ) * Complex.I) :=
    DenseRange.piMap fun _ ↦ denseRange_rat_complex
  obtain ⟨q, hq⟩ := hdense_pi.exists_mem_open (isOpen_interior.preimage hcont) ⟨_, hcoeff0⟩
  let t : Finset ((Fin d → ℕ) × ℚ × ℚ) := s.attach.image fun α ↦ (α.val, q α)
  refine ⟨Φ t, ?_, ⟨t, rfl⟩⟩
  have hinj : Function.Injective (fun α : s ↦ (α.val, q α)) :=
    fun α₁ α₂ h ↦ Subtype.ext (Prod.ext_iff.mp h).1
  have hsum_eq : Φ t = coeffMap (fun α : s ↦ ((q α).1 : ℂ) + ((q α).2 : ℂ) * Complex.I) := by
    simp [Φ, t, Finset.sum_image (fun α₁ _ α₂ _ h ↦ hinj h), coeffMap, term, Finset.univ_eq_attach]
  rw [hsum_eq]
  exact interior_subset hq

/-- Every Schwartz space `𝓢(E, F)` between finite-dimensional real normed spaces is separable. -/
scoped instance separableSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    SeparableSpace 𝓢(E, F) := by
  have _ : SeparableSpace 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) :=
    separableSpace_euclideanSpace_complex (Module.finrank ℝ E)
  have hsepC : SeparableSpace 𝓢(E, ℂ) :=
    (schwartzComplexEuclidCLE E ℂ).symm.surjective.denseRange.separableSpace
      (schwartzComplexEuclidCLE E ℂ).symm.continuous
  have hre_surj : Function.Surjective (postcompCLM (E := E) (𝕜 := ℝ) Complex.reCLM) := fun φ ↦
    ⟨postcompCLM Complex.ofRealCLM φ, by ext x; simp⟩
  have hsepR : SeparableSpace 𝓢(E, ℝ) :=
    hre_surj.denseRange.separableSpace (postcompCLM (𝕜 := ℝ) Complex.reCLM).continuous
  let b := Module.finBasis ℝ F
  let reconstruct : (Fin (Module.finrank ℝ F) → 𝓢(E, ℝ)) → 𝓢(E, F) := fun g ↦
    ∑ i, postcompCLM (𝕜 := ℝ) (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (g i)
  have hrec_cont : Continuous reconstruct := by fun_prop
  have hrec_surj : Function.Surjective reconstruct := fun φ ↦ by
    refine ⟨fun i ↦ postcompCLM (𝕜 := ℝ) (b.coord i).toContinuousLinearMap φ, ?_⟩
    ext x
    simp [reconstruct, sum_apply, b.sum_repr (φ x)]
  exact hrec_surj.denseRange.separableSpace hrec_cont

/-- Every Schwartz space `𝓢(E, F)` with complete target `F` is completely metrizable. -/
scoped instance isCompletelyMetrizableSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    IsCompletelyMetrizableSpace 𝓢(E, F) :=
  (SchwartzMap.isFrechetSpace (𝕜 := ℝ) (E := E) (F := F)).isCompletelyMetrizableSpace

/-- Every Schwartz space `𝓢(E, F)` between finite-dimensional real normed spaces is Polish. -/
scoped instance polishSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    PolishSpace 𝓢(E, F) :=
  inferInstance

/-- Every Schwartz space `𝓢(E, F)` between finite-dimensional real normed spaces is
second-countable. -/
theorem secondCountableTopology {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    SecondCountableTopology 𝓢(E, F) :=
  inferInstance

/-- Every Schwartz space `𝓢(E, F)` between finite-dimensional real normed spaces is a Suslin
space. -/
instance isSuslinSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsSuslinSpace 𝓢(E, F) :=
  inferInstance

end PolishAndSuslin

end SchwartzMap

/-! ### Fixed-compact test-function spaces `𝓓^{n}_{K}(E, F)` and `𝓓_{K}(E, ℝ)` -/

section InducingHelper

private theorem isInducing_of_nhds_zero {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (Φ : G →+ H) (hcont : Continuous Φ) (h0 : (𝓝 (0 : H)).comap Φ ≤ 𝓝 (0 : G)) :
    IsInducing Φ := by
  rw [isInducing_iff_nhds]
  intro x
  refine le_antisymm hcont.continuousAt.tendsto.le_comap ?_
  rw [← map_add_left_nhds_zero x, ← map_add_left_nhds_zero (Φ x)]
  intro U hU
  have hU0 : (x + ·) ⁻¹' U ∈ 𝓝 (0 : G) := Filter.mem_map.mp hU
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp (h0 hU0)
  rw [Filter.mem_comap]
  refine ⟨(-Φ x + ·) ⁻¹' W, ?_, fun y hy ↦ ?_⟩
  · rw [Filter.mem_map]
    convert hW using 1
    ext z
    simp
  · have hyW : Φ (y - x) ∈ W := by
      simpa [sub_eq_add_neg, map_add, map_neg, add_comm] using hy
    have hyU : x + (y - x) ∈ U := hWU hyW
    simpa [add_sub_cancel] using hyU

end InducingHelper

namespace ContDiffMapSupportedIn

section FrechetAndPolish

/-- Every fixed-compact test-function space `𝓓^{n}_{K}(E, F)` with complete target `F` is a
Fréchet space over `𝕜`. -/
theorem isFrechetSpace {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [CompleteSpace F] {n : ℕ∞} {K : Compacts E} :
    IsFrechetSpace 𝕜 𝓓^{n}_{K}(E, F) :=
  IsFrechetSpace.of_withSeminorms (ContDiffMapSupportedIn.withSeminorms 𝕜 E F n K)

private lemma secondCountableTopology_continuousMultilinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (i : ℕ) :
    SecondCountableTopology (E [×i]→L[ℝ] F) := by
  induction i with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).toHomeomorph.secondCountableTopology
  | succ i ih =>
    have _ : SecondCountableTopology (E [×i]→L[ℝ] F) := ih
    have _ : SecondCountableTopology (E →L[ℝ] (E [×i]→L[ℝ] F)) := inferInstance
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) F
      ).toHomeomorph.secondCountableTopology

private noncomputable def restrictStructurePiLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (K : Compacts E) :
    𝓓^{n}_{K}(E, F) →ₗ[ℝ] ∀ i : ℕ, C((K : Set E), E [×i]→L[ℝ] F) where
  toFun f i := (structureMapCLM ℝ n i f).toContinuousMap.restrict (K : Set E)
  map_add' f g := funext fun i ↦ by
    ext ⟨x, _⟩ v
    change (structureMapCLM ℝ n i (f + g) x) v =
      (structureMapCLM ℝ n i f x) v + (structureMapCLM ℝ n i g x) v
    simp [map_add]
  map_smul' c f := funext fun i ↦ by
    ext ⟨x, _⟩ v
    change (structureMapCLM ℝ n i (c • f) x) v = c • (structureMapCLM ℝ n i f x) v
    simp [map_smul]

private theorem norm_restrictStructurePiLM_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {K : Compacts E} (f : 𝓓^{n}_{K}(E, F)) (i : ℕ) :
    ‖restrictStructurePiLM n K f i‖ = N[ℝ]_{K, n, i} f := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (apply_nonneg _ _)]
    rintro ⟨x, _⟩
    exact (structureMapCLM ℝ n i f).norm_coe_le_norm x
  · rw [ContDiffMapSupportedIn.seminorm_le_iff ℝ (norm_nonneg _)]
    intro hi x hx
    have hcoe : ‖(restrictStructurePiLM n K f i) ⟨x, hx⟩‖ ≤ ‖restrictStructurePiLM n K f i‖ :=
      (restrictStructurePiLM n K f i).norm_coe_le_norm ⟨x, hx⟩
    change ‖structureMapCLM ℝ n i f x‖ ≤ _ at hcoe
    simpa [structureMapCLM_apply, hi] using hcoe

private theorem isEmbedding_restrictStructurePiLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) (K : Compacts E) :
    IsEmbedding (restrictStructurePiLM n K : 𝓓^{n}_{K}(E, F) → _) := by
  let Φ := restrictStructurePiLM (E := E) (F := F) n K
  have hpi : WithSeminorms (fun i : ℕ ↦
      (normSeminorm ℝ C((K : Set E), E [×i]→L[ℝ] F)).comp (LinearMap.proj i)) :=
    (withSeminorms_pi (𝕜 := ℝ)
      (E := fun i : ℕ ↦ C((K : Set E), E [×i]→L[ℝ] F))
      fun i ↦ norm_withSeminorms ℝ _).congr_equiv (Equiv.sigmaPUnit ℕ).symm
  have hcont : Continuous Φ := by
    refine WithSeminorms.continuous_of_isBounded
      (ContDiffMapSupportedIn.withSeminorms ℝ E F n K) hpi Φ fun i ↦ ⟨{i}, 1, fun g ↦ ?_⟩
    simpa [Φ] using (norm_restrictStructurePiLM_eq g i).le
  have h0 : (𝓝 (0 : ∀ i : ℕ, C((K : Set E), E [×i]→L[ℝ] F))).comap Φ ≤
      𝓝 (0 : 𝓓^{n}_{K}(E, F)) := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1
        (ContDiffMapSupportedIn.withSeminorms ℝ E F n K),
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine le_of_eq (iInf_congr fun i ↦ ?_).symm
    rw [Filter.comap_comap]
    congr 1
    ext f
    exact (norm_restrictStructurePiLM_eq f i).symm
  refine ⟨isInducing_of_nhds_zero Φ.toAddMonoidHom hcont h0, fun f g hfg ↦ ?_⟩
  refine ContDiffMapSupportedIn.ext fun x ↦ ?_
  by_cases hx : x ∈ (K : Set E)
  · have h0 := congrArg (fun h : ∀ i : ℕ, C((K : Set E), E [×i]→L[ℝ] F) ↦
      (h 0 ⟨x, hx⟩) ![]) hfg
    change (structureMapCLM ℝ n 0 f x) ![] = (structureMapCLM ℝ n 0 g x) ![] at h0
    simpa [structureMapCLM_zero_apply] using h0
  · rw [f.zero_on_compl hx, g.zero_on_compl hx]

/-- Every fixed-compact test-function space `𝓓^{n}_{K}(E, F)` between finite-dimensional real
normed spaces has a second-countable topology. -/
scoped instance secondCountableTopology {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ∞} {K : Compacts E} :
    SecondCountableTopology 𝓓^{n}_{K}(E, F) := by
  have _ : ∀ i : ℕ, SecondCountableTopology (E [×i]→L[ℝ] F) :=
    secondCountableTopology_continuousMultilinearMap
  have _ : ∀ i : ℕ, SecondCountableTopology C((K : Set E), E [×i]→L[ℝ] F) := fun _ ↦ inferInstance
  exact (isEmbedding_restrictStructurePiLM n K).secondCountableTopology

/-- Every fixed-compact test-function space `𝓓^{n}_{K}(E, F)` between finite-dimensional real
normed spaces is separable. -/
scoped instance separableSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ∞} {K : Compacts E} :
    SeparableSpace 𝓓^{n}_{K}(E, F) :=
  inferInstance

/-- Every fixed-compact test-function space `𝓓^{n}_{K}(E, F)` between finite-dimensional real
normed spaces is completely metrizable. -/
scoped instance isCompletelyMetrizableSpace {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ∞} {K : Compacts E} :
    IsCompletelyMetrizableSpace 𝓓^{n}_{K}(E, F) :=
  (ContDiffMapSupportedIn.isFrechetSpace (𝕜 := ℝ)).isCompletelyMetrizableSpace

/-- Every fixed-compact test-function space `𝓓^{n}_{K}(E, F)` between finite-dimensional real
normed spaces is Polish. -/
scoped instance polishSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ∞} {K : Compacts E} :
    PolishSpace 𝓓^{n}_{K}(E, F) :=
  inferInstance

/-- Every fixed-compact test-function space `𝓓^{n}_{K}(E, F)` between finite-dimensional real
normed spaces is a Suslin space. -/
instance isSuslinSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {n : ℕ∞} {K : Compacts E} :
    IsSuslinSpace 𝓓^{n}_{K}(E, F) :=
  inferInstance

end FrechetAndPolish

section ToSchwartz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Compacts E}

/-- Canonical continuous `ℝ`-linear embedding `𝓓_{K}(E, F) →L[ℝ] 𝓢(E, F)` extending each
compactly supported smooth function to a Schwartz function. -/
def toSchwartzCLM : 𝓓_{K}(E, F) →L[ℝ] 𝓢(E, F) :=
  let P : 𝓓_{K}(E, F) →ₗ[ℝ] 𝓢(E, F) :=
    { toFun := fun f ↦ f.hasCompactSupport.toSchwartzMap f.contDiff
      map_add' := fun _ _ ↦ by ext x; simp [HasCompactSupport.toSchwartzMap_toFun]
      map_smul' := fun _ _ ↦ by ext x; simp [HasCompactSupport.toSchwartzMap_toFun] }
  { toLinearMap := P
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        (ContDiffMapSupportedIn.withSeminorms ℝ E F ⊤ K)
        (schwartz_withSeminorms ℝ E F) P (.of_real fun ⟨k, m⟩ ↦ ?_)
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
      let R' : ℝ := max 0 R
      refine ⟨{m}, R' ^ k, fun f ↦ ?_⟩
      rw [Finset.sup_singleton]
      refine SchwartzMap.seminorm_le_bound ℝ k m (P f) (by positivity) fun x ↦ ?_
      have hcoe : (P f : E → F) = (f : E → F) := funext fun y ↦
        HasCompactSupport.toSchwartzMap_toFun f.hasCompactSupport f.contDiff y
      rw [hcoe]
      by_cases hx : x ∈ (K : Set E)
      · have hxR : ‖x‖ ≤ R' :=
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
            (le_max_right _ _)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hxR k)
          (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp))
          (norm_nonneg _) (by positivity)
      · have hzero : iteratedFDeriv ℝ m (f : E → F) x = 0 := f.iteratedFDeriv_zero_on_compl hx
        rw [hzero, norm_zero, mul_zero]
        positivity }

/-- Pointwise evaluation of `ContDiffMapSupportedIn.toSchwartzCLM`. -/
@[simp, grind =]
theorem toSchwartzCLM_apply (f : 𝓓_{K}(E, F)) (x : E) :
    (toSchwartzCLM f : 𝓢(E, F)) x = f x :=
  HasCompactSupport.toSchwartzMap_toFun f.hasCompactSupport f.contDiff x

/-- `ContDiffMapSupportedIn.toSchwartzCLM` is injective. -/
theorem toSchwartzCLM_injective :
    Function.Injective (toSchwartzCLM (E := E) (F := F) (K := K)) := fun f g h ↦
  ContDiffMapSupportedIn.ext fun x ↦ by
    simpa only [toSchwartzCLM_apply] using DFunLike.congr_fun h x

/-- The weight-`0` Schwartz seminorms recover the defining `𝓓_{K}` seminorms along
`toSchwartzCLM`. -/
@[simp, grind =]
theorem seminorm_zero_toSchwartzCLM (m : ℕ) (f : 𝓓_{K}(E, F)) :
    SchwartzMap.seminorm ℝ 0 m (toSchwartzCLM f) = N[ℝ]_{K, m} f := by
  have hcoe : ((toSchwartzCLM f : 𝓢(E, F)) : E → F) = (f : E → F) :=
    funext (toSchwartzCLM_apply f)
  apply le_antisymm
  · refine SchwartzMap.seminorm_le_bound ℝ 0 m _ (apply_nonneg _ _) fun x ↦ ?_
    rw [pow_zero, one_mul, hcoe]
    exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
  · rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (apply_nonneg _ _)]
    intro x _
    have hle := (toSchwartzCLM f).le_seminorm ℝ 0 m x
    simpa [pow_zero, one_mul, hcoe] using hle

/-- `ContDiffMapSupportedIn.toSchwartzCLM` is a topological embedding (`IsInducing`). -/
theorem isInducing_toSchwartzCLM :
    IsInducing (toSchwartzCLM : 𝓓_{K}(E, F) → 𝓢(E, F)) := by
  have h0 : (𝓝 (0 : 𝓢(E, F))).comap toSchwartzCLM ≤ 𝓝 (0 : 𝓓_{K}(E, F)) := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1
        (ContDiffMapSupportedIn.withSeminorms ℝ E F ⊤ K),
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 (schwartz_withSeminorms ℝ E F),
      Filter.comap_iInf]
    refine le_iInf fun m ↦ ?_
    refine iInf_le_of_le (0, m) ?_
    rw [Filter.comap_comap]
    refine le_of_eq ?_
    congr 1
    ext f
    simpa only [Function.comp_apply, SchwartzMap.schwartzSeminormFamily_apply] using
      seminorm_zero_toSchwartzCLM m f
  exact isInducing_of_nhds_zero toSchwartzCLM.toAddMonoidHom toSchwartzCLM.continuous h0

/-- Every fixed-compact smooth test-function space `𝓓_{K}(E, ℝ)` on a finite-dimensional real
normed space `E` is nuclear over `ℝ`. -/
theorem isNuclearSpace [FiniteDimensional ℝ E] {K : Compacts E} :
    IsNuclearSpace ℝ 𝓓_{K}(E, ℝ) := by
  have _ : IsNuclearSpace ℝ 𝓢(E, ℝ) := SchwartzMap.isNuclearSpace_real E
  have _ : PolynormableSpace ℝ 𝓢(E, ℝ) := (schwartz_withSeminorms ℝ E ℝ).toPolynormableSpace
  let S : Submodule ℝ 𝓢(E, ℝ) :=
    LinearMap.range (toSchwartzCLM (E := E) (F := ℝ) (K := K)).toLinearMap
  let leqv := LinearEquiv.ofInjective _ (toSchwartzCLM_injective (E := E) (F := ℝ) (K := K))
  have hcomp : (toSchwartzCLM (E := E) (F := ℝ) (K := K)) ∘ leqv.symm = Subtype.val :=
    funext fun y ↦ congrArg Subtype.val (leqv.apply_symm_apply y)
  let e : 𝓓_{K}(E, ℝ) ≃L[ℝ] S :=
    { toLinearEquiv := leqv
      continuous_toFun := toSchwartzCLM.continuous.subtype_mk _
      continuous_invFun := (isInducing_toSchwartzCLM (E := E) (F := ℝ) (K := K)).continuous_iff.2
        (hcomp ▸ continuous_subtypeVal) }
  have _ : IsNuclearSpace ℝ S := IsNuclearSpace.submodule S
  exact IsNuclearSpace.of_continuousLinearEquiv e

/-- Every fixed-compact smooth test-function space `𝓓_{K}(E, ℝ)` on a finite-dimensional real
normed space `E` is a Schwartz locally convex space (`IsSchwartzSpace`). -/
theorem isSchwartzSpace [FiniteDimensional ℝ E] {K : Compacts E} :
    IsSchwartzSpace ℝ 𝓓_{K}(E, ℝ) :=
  let _ : IsNuclearSpace ℝ 𝓓_{K}(E, ℝ) := isNuclearSpace
  IsNuclearSpace.toIsSchwartzSpace

end ToSchwartz

end ContDiffMapSupportedIn

/-! ### Full test-function space `𝓓(Ω, ℝ)`: barrelledness, separability, Suslinness, nuclearity -/

namespace TestFunction

section BarrelledAndBornological

private theorem finalLocallyConvexTopology_eq_topologicalSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens E) (n : ℕ∞) :
    TauCeti.finalLocallyConvexTopology
      (fun K : {K : Compacts E // (K : Set E) ⊆ Ω} ↦
        (ofSupportedInCLM ℝ K.property : 𝓓^{n}_{K.val}(E, F) →L[ℝ] 𝓓^{n}(Ω, F)).toLinearMap) =
      topologicalSpace Ω F n := by
  let f := fun K : {K : Compacts E // (K : Set E) ⊆ Ω} ↦
    (ofSupportedInCLM ℝ K.property : 𝓓^{n}_{K.val}(E, F) →L[ℝ] 𝓓^{n}(Ω, F)).toLinearMap
  apply le_antisymm ((TauCeti.FinalLocallyConvexTopology.le_iff f _).2 fun K ↦
    (ofSupportedInCLM ℝ K.property).continuous)
  have hid : @Continuous 𝓓^{n}(Ω, F) 𝓓^{n}(Ω, F) (topologicalSpace Ω F n)
      (TauCeti.finalLocallyConvexTopology f) id := by
    let := TauCeti.finalLocallyConvexTopology f
    apply (TestFunction.continuous_iff_continuous_comp
      (LinearMap.id : 𝓓^{n}(Ω, F) →ₗ[ℝ] 𝓓^{n}(Ω, F))).2
    intro K hK
    exact TauCeti.FinalLocallyConvexTopology.continuous f ⟨K, hK⟩
  exact (@continuous_id_iff_le _ (topologicalSpace Ω F n)
    (TauCeti.finalLocallyConvexTopology f)).1 hid

/-- Every test-function space `𝓓^{n}(Ω, F)` with complete target `F` is barrelled over `ℝ`. -/
scoped instance barrelledSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Opens E} {n : ℕ∞} : BarrelledSpace ℝ 𝓓^{n}(Ω, F) := by
  let f := fun K : {K : Compacts E // (K : Set E) ⊆ Ω} ↦
    (ofSupportedInCLM ℝ K.property : 𝓓^{n}_{K.val}(E, F) →L[ℝ] 𝓓^{n}(Ω, F)).toLinearMap
  have hbar : @BarrelledSpace ℝ 𝓓^{n}(Ω, F) _ _ _ (TauCeti.finalLocallyConvexTopology f) :=
    TauCeti.FinalLocallyConvexTopology.barrelledSpace f
  rwa [finalLocallyConvexTopology_eq_topologicalSpace Ω n] at hbar

/-- Every test-function space `𝓓^{n}(Ω, F)` is bornological over `ℝ`. -/
instance bornologicalSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {n : ℕ∞} : BornologicalSpace ℝ 𝓓^{n}(Ω, F) := by
  let f := fun K : {K : Compacts E // (K : Set E) ⊆ Ω} ↦
    (ofSupportedInCLM ℝ K.property : 𝓓^{n}_{K.val}(E, F) →L[ℝ] 𝓓^{n}(Ω, F)).toLinearMap
  have hborn : @BornologicalSpace ℝ 𝓓^{n}(Ω, F) _ _ _ (TauCeti.finalLocallyConvexTopology f) :=
    TauCeti.FinalLocallyConvexTopology.bornologicalSpace f
  rwa [finalLocallyConvexTopology_eq_topologicalSpace Ω n] at hborn

end BarrelledAndBornological

section Exhaustion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Canonical increasing compact exhaustion `(K_m)` of an open subset `Ω` of a
finite-dimensional real normed space `E`, with `K_0 = ⊥` and `K_m ⊆ interior (K_{m+1})`. -/
noncomputable def openExhaustion (Ω : Opens E) : ℕ → Compacts E
  | 0 => ⊥
  | n + 1 => by
    classical
    exact if ((Ω : Set E)ᶜ).Nonempty then
      ⟨Metric.closedBall (0 : E) ((n : ℝ) + 1) ∩
        {x : E | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist x (Ω : Set E)ᶜ},
        (isCompact_closedBall (0 : E) ((n : ℝ) + 1)).inter_right
          (isClosed_le continuous_const (Metric.continuous_infDist_pt _))⟩
    else
      ⟨Metric.closedBall (0 : E) ((n : ℝ) + 1), isCompact_closedBall (0 : E) ((n : ℝ) + 1)⟩

/-- Every stage of `TestFunction.openExhaustion Ω` is contained in `Ω`. -/
theorem openExhaustion_subset_opens (Ω : Opens E) :
    ∀ m : ℕ, (openExhaustion Ω m : Set E) ⊆ Ω
  | 0 => empty_subset _
  | n + 1 => by
    classical
    by_cases hne : ((Ω : Set E)ᶜ).Nonempty
    · simp only [openExhaustion, hne, ↓reduceIte, Compacts.coe_mk]
      intro x hx
      have hx_pos : 0 < Metric.infDist x (Ω : Set E)ᶜ :=
        lt_of_lt_of_le (inv_pos.mpr (by positivity)) hx.2
      simpa using (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).mpr hx_pos
    · simp only [openExhaustion, hne, ↓reduceIte, Compacts.coe_mk]
      intro x _
      by_contra hx
      exact hne ⟨x, hx⟩

/-- Each stage `openExhaustion Ω m` lies in the interior of the next stage
`openExhaustion Ω (m + 1)`. -/
theorem openExhaustion_subset_interior_succ (Ω : Opens E) :
    ∀ m : ℕ, (openExhaustion Ω m : Set E) ⊆ interior (openExhaustion Ω (m + 1) : Set E)
  | 0 => empty_subset _
  | n + 1 => by
    classical
    have hsucc : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    by_cases hne : ((Ω : Set E)ᶜ).Nonempty
    · simp only [openExhaustion, hne, ↓reduceIte, Compacts.coe_mk, hsucc]
      let U : Set E := Metric.ball (0 : E) ((n : ℝ) + 2) ∩
        {x : E | ((n : ℝ) + 2)⁻¹ < Metric.infDist x (Ω : Set E)ᶜ}
      have hU_open : IsOpen U :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))
      have hU_sub : U ⊆ Metric.closedBall (0 : E) ((n : ℝ) + 2) ∩
          {x : E | ((n : ℝ) + 2)⁻¹ ≤ Metric.infDist x (Ω : Set E)ᶜ} := fun x hx ↦
        ⟨Metric.ball_subset_closedBall hx.1,
          le_of_lt (show ((n : ℝ) + 2)⁻¹ < Metric.infDist x (Ω : Set E)ᶜ from hx.2)⟩
      have hsub_U : Metric.closedBall (0 : E) ((n : ℝ) + 1) ∩
          {x : E | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist x (Ω : Set E)ᶜ} ⊆ U := fun x hx ↦ by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          have hx1 : ‖x‖ ≤ (n : ℝ) + 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
          linarith
        · have hlt : ((n : ℝ) + 2)⁻¹ < ((n : ℝ) + 1)⁻¹ :=
            (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
          exact hlt.trans_le hx.2
      exact hsub_U.trans (interior_maximal hU_sub hU_open)
    · simp only [openExhaustion, hne, ↓reduceIte, Compacts.coe_mk, hsucc]
      have hsub : Metric.closedBall (0 : E) ((n : ℝ) + 1) ⊆
          Metric.ball (0 : E) ((n : ℝ) + 2) := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have hx1 : ‖x‖ ≤ (n : ℝ) + 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        linarith
      exact hsub.trans (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)

/-- `TestFunction.openExhaustion Ω` is monotone in the stage index. -/
theorem openExhaustion_mono (Ω : Opens E) :
    Monotone (fun m ↦ (openExhaustion Ω m : Set E)) :=
  monotone_nat_of_le_succ fun m ↦ (openExhaustion_subset_interior_succ Ω m).trans interior_subset

/-- Every compact subset `C ⊆ Ω` is contained in some stage `openExhaustion Ω m`. -/
theorem exists_subset_openExhaustion_of_isCompact (Ω : Opens E) {C : Set E}
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) : ∃ m : ℕ, C ⊆ openExhaustion Ω m := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
  by_cases hne : ((Ω : Set E)ᶜ).Nonempty
  · obtain ⟨x₀, hx₀C, hx₀min⟩ := hC.exists_isMinOn hCne
      (Metric.continuous_infDist_pt (Ω : Set E)ᶜ).continuousOn
    have hx₀_pos : 0 < Metric.infDist x₀ (Ω : Set E)ᶜ :=
      (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).mp fun hx ↦ hx (hCΩ hx₀C)
    let k : ℕ := max ⌈R⌉₊ ⌈(Metric.infDist x₀ (Ω : Set E)ᶜ)⁻¹⌉₊
    refine ⟨k + 1, fun x hx ↦ ?_⟩
    simp only [openExhaustion, hne, ↓reduceIte, Compacts.coe_mk]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      have hRk : R ≤ (k : ℝ) + 1 :=
        (Nat.le_ceil R).trans (by
          have : ⌈R⌉₊ ≤ k + 1 := (le_max_left _ _).trans k.le_succ
          exact_mod_cast this)
      exact hxR.trans hRk
    · have hinv : (Metric.infDist x₀ (Ω : Set E)ᶜ)⁻¹ ≤ (k : ℝ) + 1 :=
        (Nat.le_ceil _).trans (by
          have : ⌈(Metric.infDist x₀ (Ω : Set E)ᶜ)⁻¹⌉₊ ≤ k + 1 := (le_max_right _ _).trans k.le_succ
          exact_mod_cast this)
      exact (inv_le_of_inv_le₀ hx₀_pos hinv).trans (hx₀min hx)
  · let k : ℕ := ⌈R⌉₊
    refine ⟨k + 1, fun x hx ↦ ?_⟩
    simp only [openExhaustion, hne, ↓reduceIte, Compacts.coe_mk, Metric.mem_closedBall,
      dist_zero_right]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hRk : R ≤ (k : ℝ) + 1 :=
      (Nat.le_ceil R).trans (by exact_mod_cast (Nat.le_succ k : k ≤ k + 1))
    exact hxR.trans hRk

end Exhaustion

section SeparableAndSuslin

private theorem iUnion_range_openExhaustion {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens E) (n : ℕ∞) :
    (⋃ m : ℕ, Set.range
      (ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω m) :
        𝓓^{n}_{openExhaustion Ω m}(E, F) →L[ℝ] 𝓓^{n}(Ω, F))) = Set.univ := by
  ext φ
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_subset_openExhaustion_of_isCompact Ω φ.hasCompactSupport
    φ.tsupport_subset
  let f : 𝓓^{n}_{openExhaustion Ω m}(E, F) :=
    ContDiffMapSupportedIn.of_support_subset φ.contDiff ((subset_tsupport _).trans hm)
  refine Set.mem_iUnion.mpr ⟨m, f, ?_⟩
  ext x
  simp [f]

/-- Every test-function space `𝓓^{n}(Ω, F)` between finite-dimensional real normed spaces is
separable. -/
scoped instance separableSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Opens E} {n : ℕ∞} : SeparableSpace 𝓓^{n}(Ω, F) := by
  have hsep : IsSeparable (Set.univ : Set 𝓓^{n}(Ω, F)) := by
    rw [← iUnion_range_openExhaustion Ω n]
    exact isSeparable_iUnion.mpr fun m ↦
      isSeparable_range (ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω m)).continuous
  exact isSeparable_univ_iff.mp hsep

/-- Every test-function space `𝓓^{n}(Ω, F)` between finite-dimensional real normed spaces is a
Suslin space. -/
instance isSuslinSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Opens E} {n : ℕ∞} : IsSuslinSpace 𝓓^{n}(Ω, F) where
  analyticSet_univ := by
    rw [← iUnion_range_openExhaustion Ω n]
    exact AnalyticSet.iUnion fun m ↦
      analyticSet_range_of_polishSpace
        (ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω m)).continuous

end SeparableAndSuslin

section Nuclearity

private lemma exists_scaled_nuclear_seminorm {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [hX : IsNuclearSpace ℝ X] (pm : Seminorm ℝ X) (hpm : Continuous pm)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (qm : Seminorm ℝ X) (_ : Continuous qm) (hpqm : pm ≤ qm),
      TauCeti.nuclearGauge ℝ qm.LocalCompletion pm.LocalCompletion
        (Seminorm.localLinkingOfLe hpqm) ≤ ENNReal.ofReal ε := by
  obtain ⟨rm, hrm_cont, hprm, hnuc⟩ := hX.exists_le_mem_nuclearOperators pm hpm
  obtain ⟨Cm, hCm, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (TauCeti.nuclearGauge_lt_top_iff.2 hnuc)
  let c : ℝ≥0 := max 1 ((Cm + 1) * (ε⁻¹).toNNReal)
  have hc_one : (1 : ℝ≥0) ≤ c := le_max_left _ _
  have hc_pos : (0 : ℝ≥0) < c := lt_of_lt_of_le zero_lt_one hc_one
  let qm : Seminorm ℝ X := c • rm
  have hpqm : pm ≤ qm := fun x ↦
    (hprm x).trans ((one_mul (rm x)).symm.trans_le
      (mul_le_mul_of_nonneg_right hc_one (apply_nonneg _ _)))
  have hrm_le : rm ≤ c⁻¹ • qm := fun x ↦ by
    change rm x ≤ ((c⁻¹ : ℝ) * ((c : ℝ) * rm x))
    rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hc_pos.ne'), one_mul]
  refine ⟨qm, hrm_cont.const_smul (c : ℝ), hpqm, ?_⟩
  let S := Seminorm.localLinking hrm_le
  have hfac : Seminorm.localLinkingOfLe hpqm = (Seminorm.localLinkingOfLe hprm).comp S :=
    (Seminorm.localLinking_comp (by simpa only [one_smul] using hprm) hrm_le
      (by simpa only [one_smul] using hpqm)).symm
  rw [hfac]
  have hS_enorm : ‖S‖ₑ ≤ ENNReal.ofReal ((c⁻¹ : ℝ)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Seminorm.norm_localLinking_le hrm_le)
  have hideal := TauCeti.nuclearGauge_comp_comp_le (ContinuousLinearMap.id ℝ pm.LocalCompletion)
    (Seminorm.localLinkingOfLe hprm) S
  have hid_enorm : ‖ContinuousLinearMap.id ℝ pm.LocalCompletion‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
  refine hideal.trans ?_
  calc
    ‖ContinuousLinearMap.id ℝ pm.LocalCompletion‖ₑ *
        TauCeti.nuclearGauge ℝ rm.LocalCompletion pm.LocalCompletion
          (Seminorm.localLinkingOfLe hprm) * ‖S‖ₑ
      ≤ 1 * (Cm : ℝ≥0∞) * ENNReal.ofReal (c⁻¹ : ℝ) :=
        mul_le_mul' (mul_le_mul' hid_enorm hCm.le) hS_enorm
    _ = ENNReal.ofReal ((Cm : ℝ) * (c⁻¹ : ℝ)) := by
        rw [one_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cm.coe_nonneg]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hc_ge : ((Cm : ℝ) + 1) * ε⁻¹ ≤ (c : ℝ) := by
          have := le_max_right (1 : ℝ≥0) ((Cm + 1) * (ε⁻¹).toNNReal)
          have hcoe : (((Cm + 1) * (ε⁻¹).toNNReal : ℝ≥0) : ℝ) = ((Cm : ℝ) + 1) * ε⁻¹ := by
            simp [Real.coe_toNNReal _ (inv_pos.mpr hε).le]
          exact hcoe ▸ (NNReal.coe_le_coe.mpr this)
        rw [← div_eq_mul_inv, div_le_iff₀ (show (0 : ℝ) < (c : ℝ) from hc_pos)]
        calc
          (Cm : ℝ) ≤ (Cm : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
          _ = ε * (((Cm : ℝ) + 1) * ε⁻¹) := by field_simp [hε.ne']
          _ ≤ ε * (c : ℝ) := mul_le_mul_of_nonneg_left hc_ge hε.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def exhaustionCutoff {Ω : Opens E} (η : ℕ → 𝓓(Ω, ℝ)) : ℕ → 𝓓(Ω, ℝ)
  | 0 => η 0
  | m + 1 => η (m + 1) - η m

private theorem tsupport_exhaustionCutoff_subset {Ω : Opens E} {η : ℕ → 𝓓(Ω, ℝ)}
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2)) (m : ℕ) :
    tsupport (exhaustionCutoff η m : E → ℝ) ⊆ openExhaustion Ω (m + 2) := by
  cases m with
  | zero => exact hη_supp 0
  | succ k =>
    refine (tsupport_sub _ _).trans (Set.union_subset (hη_supp (k + 1)) ?_)
    exact (hη_supp k).trans (openExhaustion_mono Ω (by omega))

private theorem exhaustionCutoff_eq_zero_of_le {Ω : Opens E} {η : ℕ → 𝓓(Ω, ℝ)}
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    {N m : ℕ} (hNm : N ≤ m) {x : E} (hx : x ∈ (openExhaustion Ω N : Set E)) :
    exhaustionCutoff η m x = 0 := by
  cases N with
  | zero =>
    change x ∈ ((⊥ : Compacts E) : Set E) at hx
    simp at hx
  | succ k =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h1 : η (j + 1) x = 1 :=
      (hη_one (j + 1)).self_of_nhdsSet x (openExhaustion_mono Ω (by omega) hx)
    have h2 : η j x = 1 :=
      (hη_one j).self_of_nhdsSet x (openExhaustion_mono Ω (by omega) hx)
    change η (j + 1) x - η j x = 0
    rw [h1, h2, sub_self]

private theorem sum_exhaustionCutoff_eq_one {Ω : Opens E} {η : ℕ → 𝓓(Ω, ℝ)}
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    {N : ℕ} (hN : 1 ≤ N) {x : E} (hx : x ∈ (openExhaustion Ω N : Set E)) :
    ∑ m ∈ Finset.range N, exhaustionCutoff η m x = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have htel : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), exhaustionCutoff η m x = η n x := fun n ↦ by
    induction n with
    | zero => simp [exhaustionCutoff]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      change η r x + (η (r + 1) x - η r x) = η (r + 1) x
      ring
  rw [htel k]
  exact (hη_one k).self_of_nhdsSet x hx

private noncomputable def cutoffSupportedIn (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2)) (m : ℕ) :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ) :=
  let χ := exhaustionCutoff η m
  let hχ_supp : tsupport (χ : E → ℝ) ⊆ openExhaustion Ω (m + 2) :=
    tsupport_exhaustionCutoff_subset hη_supp m
  let stage (C : Compacts E) (_ : (C : Set E) ⊆ Ω) :
      𝓓_{C}(E, ℝ) →L[ℝ] 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ) :=
    ContDiffMapSupportedIn.mkCLM ℝ
      (fun f x ↦ χ x * f x) (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)
      (fun f ↦ χ.contDiff.mul f.contDiff)
      (fun f x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_supp hmem)])
      (fun i _ ↦ by
        have hcont : Continuous fun x ↦ (Finset.range (i + 1)).sup' Finset.nonempty_range_add_one
            (fun j ↦ ‖iteratedFDeriv ℝ j (χ : E → ℝ) x‖) :=
          Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun j _ ↦
            ((χ.contDiff.continuous_iteratedFDeriv (mod_cast le_top))).norm
        obtain ⟨B, hB⟩ := (openExhaustion Ω (m + 2)).isCompact.exists_bound_of_continuousOn
          hcont.continuousOn
        have hχB : ∀ j ≤ i, ∀ x ∈ (openExhaustion Ω (m + 2) : Set E),
            ‖iteratedFDeriv ℝ j (χ : E → ℝ) x‖ ≤ ‖B‖ := fun j hj x hx ↦
          (Finset.le_sup' _ (Finset.mem_range_succ_iff.2 hj)).trans
            ((Real.le_norm_self _).trans ((hB x hx).trans (Real.le_norm_self B)))
        refine ⟨Finset.Iic i, ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ i * ‖B‖, by positivity,
          fun f x hx ↦ ?_⟩
        calc
          ‖iteratedFDeriv ℝ i (fun y ↦ χ y * f y) x‖
            ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (χ : E → ℝ) x‖ *
                  ‖iteratedFDeriv ℝ (i - j) f x‖ := by
              simpa using (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear
                χ.contDiff f.contDiff x (mod_cast le_top)
          _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ∑ j ∈ Finset.range (i + 1),
                (i.choose j : ℝ) * ‖B‖ * ((Finset.Iic i).sup fun r ↦ N[ℝ]_{C, r}) f := by
              gcongr with j hj
              · exact hχB j (Finset.mem_range_succ_iff.mp hj) x hx
              · exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
                  (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 (Nat.sub_le i j)))
          _ = ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2 ^ i * ‖B‖ *
                ((Finset.Iic i).sup fun r ↦ N[ℝ]_{C, r}) f := by
              simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
              push_cast
              ring)
  TestFunction.limitCLM ℝ
    (fun φ ↦ ⟨fun x ↦ χ x * φ x, χ.contDiff.mul φ.contDiff, fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_supp hmem)]⟩)
    stage (fun _ _ _ ↦ rfl)

@[simp]
private theorem cutoffSupportedIn_apply (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2)) (m : ℕ)
    (φ : 𝓓(Ω, ℝ)) (x : E) :
    cutoffSupportedIn Ω η hη_supp m φ x = exhaustionCutoff η m x * φ x :=
  rfl

private theorem cutoffSupportedIn_eq_zero (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2))
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    (φ : 𝓓(Ω, ℝ)) {N m : ℕ} (hφN : tsupport (φ : E → ℝ) ⊆ openExhaustion Ω N)
    (hNm : N ≤ m) : cutoffSupportedIn Ω η hη_supp m φ = 0 := by
  ext x
  rw [cutoffSupportedIn_apply, FunLike.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ (openExhaustion Ω N : Set E)
  · rw [exhaustionCutoff_eq_zero_of_le hη_one hNm hx, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφN h), mul_zero]

private noncomputable def exhaustionSumSeminorm (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2))
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    (qm : ∀ m : ℕ, Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) :
    Seminorm ℝ 𝓓(Ω, ℝ) :=
  let M (m : ℕ) := cutoffSupportedIn Ω η hη_supp m
  have hsum : ∀ φ : 𝓓(Ω, ℝ), Summable fun m ↦ qm m (M m φ) := fun φ ↦ by
    obtain ⟨N, hN⟩ := exists_subset_openExhaustion_of_isCompact Ω φ.hasCompactSupport
      φ.tsupport_subset
    exact summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ by
      rw [cutoffSupportedIn_eq_zero Ω η hη_supp hη_one φ hN
        (not_lt.mp (Finset.mem_range.not.mp hm)), map_zero]
  { toFun := fun φ ↦ ∑' m, qm m (M m φ)
    map_zero' := by simp [map_zero, tsum_zero]
    add_le' := fun φ ψ ↦ calc
      ∑' m, qm m (M m (φ + ψ))
        ≤ ∑' m, (qm m (M m φ) + qm m (M m ψ)) :=
          Summable.tsum_le_tsum (fun m ↦ by rw [map_add]; exact map_add_le_add (qm m) _ _)
            (hsum (φ + ψ)) ((hsum φ).add (hsum ψ))
      _ = ∑' m, qm m (M m φ) + ∑' m, qm m (M m ψ) := Summable.tsum_add (hsum φ) (hsum ψ)
    neg' := fun φ ↦ by simp_rw [map_neg, map_neg_eq_map]
    smul' := fun a φ ↦ by simp_rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs, tsum_mul_left] }

private theorem continuous_exhaustionSumSeminorm (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2))
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    {qm : ∀ m : ℕ, Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)}
    (hqm : ∀ m, Continuous (qm m)) :
    Continuous (exhaustionSumSeminorm Ω η hη_supp hη_one qm) := by
  let q := exhaustionSumSeminorm Ω η hη_supp hη_one qm
  have hL_cont : Continuous q.toLocalCompletion := by
    rw [TestFunction.continuous_iff_continuous_comp]
    intro C hC
    obtain ⟨N, hN⟩ := exists_subset_openExhaustion_of_isCompact Ω C.isCompact hC
    let qC_fun : 𝓓_{C}(E, ℝ) → ℝ := fun f ↦
      ∑ m ∈ Finset.range N, qm m (cutoffSupportedIn Ω η hη_supp m (ofSupportedIn hC f))
    have hqC_cont : Continuous qC_fun := by
      dsimp only [qC_fun]
      have hterm : ∀ m, Continuous fun f : 𝓓_{C}(E, ℝ) ↦
          qm m (cutoffSupportedIn Ω η hη_supp m (ofSupportedIn hC f)) := fun m ↦
        (hqm m).comp ((cutoffSupportedIn Ω η hη_supp m).continuous.comp
          (continuous_ofSupportedIn hC))
      fun_prop
    have hqC_zero : qC_fun 0 = 0 := by
      dsimp only [qC_fun]
      have hz : ofSupportedIn hC (0 : 𝓓_{C}(E, ℝ)) = 0 := by ext; simp
      simp [hz]
    refine continuous_of_continuousAt_zero
      (q.toLocalCompletion.comp (ofSupportedInCLM ℝ hC).toLinearMap) ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(hqC_cont.tendsto' 0 0 hqC_zero) (Iio_mem_nhds hε)] with f hf
    rw [dist_zero_right, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Seminorm.norm_toLocalCompletion]
    have hq_eq : q (ofSupportedIn hC f) = qC_fun f := by
      refine tsum_eq_sum fun m hm ↦ ?_
      have hsupp : tsupport ((ofSupportedIn hC f : 𝓓(Ω, ℝ)) : E → ℝ) ⊆ openExhaustion Ω N :=
        f.tsupport_subset.trans hN
      rw [cutoffSupportedIn_eq_zero Ω η hη_supp hη_one _ hsupp
        (not_lt.mp (Finset.mem_range.not.mp hm)), map_zero]
    change q (ofSupportedIn hC f) < ε
    rw [hq_eq]
    exact hf
  simpa only [Function.comp_def, Seminorm.norm_toLocalCompletion] using continuous_norm.comp hL_cont

private theorem exhaustionAlpha_bound (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2))
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    (qm : ∀ m : ℕ, Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) (m : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ‖((qm m).toLocalCompletion.comp (cutoffSupportedIn Ω η hη_supp m).toLinearMap) φ‖ ≤
      1 * exhaustionSumSeminorm Ω η hη_supp hη_one qm φ := by
  rw [one_mul, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Seminorm.norm_toLocalCompletion]
  obtain ⟨N, hN⟩ := exists_subset_openExhaustion_of_isCompact Ω φ.hasCompactSupport
    φ.tsupport_subset
  have hsum : Summable fun k ↦ qm k (cutoffSupportedIn Ω η hη_supp k φ) :=
    summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
      rw [cutoffSupportedIn_eq_zero Ω η hη_supp hη_one φ hN
        (not_lt.mp (Finset.mem_range.not.mp hk)), map_zero]
  exact hsum.le_tsum m fun k _ ↦ apply_nonneg (qm k) _

private noncomputable def exhaustionAlpha (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2))
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    (qm : ∀ m : ℕ, Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) (m : ℕ) :
    (exhaustionSumSeminorm Ω η hη_supp hη_one qm).LocalCompletion →L[ℝ] (qm m).LocalCompletion :=
  (exhaustionSumSeminorm Ω η hη_supp hη_one qm).localCompletionLift
    ((qm m).toLocalCompletion.comp (cutoffSupportedIn Ω η hη_supp m).toLinearMap) 1
    (exhaustionAlpha_bound Ω η hη_supp hη_one qm m)

private theorem exhaustionAlpha_apply (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2))
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    (qm : ∀ m : ℕ, Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) (m : ℕ) (φ : 𝓓(Ω, ℝ)) :
    exhaustionAlpha Ω η hη_supp hη_one qm m
        ((exhaustionSumSeminorm Ω η hη_supp hη_one qm).toLocalCompletion φ) =
      (qm m).toLocalCompletion (cutoffSupportedIn Ω η hη_supp m φ) :=
  Seminorm.localCompletionLift_apply_toLocalCompletion _ _ 1 _ φ

private theorem norm_exhaustionAlpha_le (Ω : Opens E) (η : ℕ → 𝓓(Ω, ℝ))
    (hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2))
    (hη_one : ∀ m, ∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), η m x = 1)
    (qm : ∀ m : ℕ, Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) (m : ℕ) :
    ‖exhaustionAlpha Ω η hη_supp hη_one qm m‖ ≤ 1 :=
  Seminorm.norm_localCompletionLift_le _ _ 1 zero_le_one _

private theorem exhaustionBeta_bound (Ω : Opens E) (p : Seminorm ℝ 𝓓(Ω, ℝ)) (m : ℕ)
    (f : 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) :
    ‖(p.toLocalCompletion.comp (ofSupportedInCLM (F := ℝ) ℝ
        (openExhaustion_subset_opens Ω (m + 2))).toLinearMap) f‖ ≤
      1 * (p.comp (ofSupportedInCLM (F := ℝ) ℝ
        (openExhaustion_subset_opens Ω (m + 2))).toLinearMap) f := by
  rw [one_mul, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Seminorm.norm_toLocalCompletion]
  rfl

private noncomputable def exhaustionBeta (Ω : Opens E) (p : Seminorm ℝ 𝓓(Ω, ℝ)) (m : ℕ) :
    (p.comp (ofSupportedInCLM (F := ℝ) ℝ
        (openExhaustion_subset_opens Ω (m + 2))).toLinearMap).LocalCompletion →L[ℝ]
      p.LocalCompletion :=
  (p.comp (ofSupportedInCLM (F := ℝ) ℝ
      (openExhaustion_subset_opens Ω (m + 2))).toLinearMap).localCompletionLift
    (p.toLocalCompletion.comp (ofSupportedInCLM (F := ℝ) ℝ
        (openExhaustion_subset_opens Ω (m + 2))).toLinearMap)
    1 (exhaustionBeta_bound Ω p m)

private theorem exhaustionBeta_apply (Ω : Opens E) (p : Seminorm ℝ 𝓓(Ω, ℝ)) (m : ℕ)
    (f : 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) :
    exhaustionBeta Ω p m
        ((p.comp (ofSupportedInCLM (F := ℝ) ℝ
          (openExhaustion_subset_opens Ω (m + 2))).toLinearMap).toLocalCompletion f) =
      p.toLocalCompletion (ofSupportedInCLM (F := ℝ) ℝ
        (openExhaustion_subset_opens Ω (m + 2)) f) :=
  Seminorm.localCompletionLift_apply_toLocalCompletion _ _ 1 _ f

private theorem norm_exhaustionBeta_le (Ω : Opens E) (p : Seminorm ℝ 𝓓(Ω, ℝ)) (m : ℕ) :
    ‖exhaustionBeta Ω p m‖ ≤ 1 :=
  Seminorm.norm_localCompletionLift_le _ _ 1 zero_le_one _

private lemma hasSum_eval_clm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {L : ℕ → A →L[ℝ] B}
    (hsum : Summable L) (x : A) : HasSum (fun m ↦ L m x) ((∑' m, L m) x) :=
  (ContinuousLinearMap.apply ℝ B x).hasSum hsum.hasSum

/-- Every smooth test-function space `𝓓(Ω, ℝ)` on an open subset `Ω` of a finite-dimensional real
normed space `E` is nuclear over `ℝ`. -/
theorem isNuclearSpace (Ω : Opens E) : IsNuclearSpace ℝ 𝓓(Ω, ℝ) := by
  have hex : ∀ m : ℕ, ∃ ηm : 𝓓(Ω, ℝ),
      (∀ x, ηm x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ (openExhaustion Ω (m + 1) : Set E), ηm x = 1) ∧
      tsupport (ηm : E → ℝ) ⊆ interior (openExhaustion Ω (m + 2) : Set E) := fun m ↦
    TestFunction.exists_cutoff_tsupport_subset (openExhaustion Ω (m + 1)).isCompact
      (isOpen_interior.mem_nhdsSet.mpr (openExhaustion_subset_interior_succ Ω (m + 1)))
      (openExhaustion_subset_opens Ω (m + 1))
  choose η _ hη_one hη_int using hex
  have hη_supp : ∀ m, tsupport (η m : E → ℝ) ⊆ openExhaustion Ω (m + 2) := fun m ↦
    (hη_int m).trans interior_subset
  let M (m : ℕ) := cutoffSupportedIn Ω η hη_supp m
  let incl (m : ℕ) : 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
    ofSupportedInCLM ℝ (openExhaustion_subset_opens Ω (m + 2))
  have hM_sum : ∀ (φ : 𝓓(Ω, ℝ)) {N : ℕ},
      tsupport (φ : E → ℝ) ⊆ openExhaustion Ω N →
      ∑ m ∈ Finset.range N, incl m (M m φ) = φ := by
    intro φ N hφN
    ext x
    simp only [sum_apply, incl, M, coe_ofSupportedInCLM, coe_ofSupportedIn,
      cutoffSupportedIn_apply, ← Finset.sum_mul]
    by_cases hx : x ∈ (openExhaustion Ω N : Set E)
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · change x ∈ ((⊥ : Compacts E) : Set E) at hx
        simp at hx
      · rw [sum_exhaustionCutoff_eq_one hη_one hN hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφN h), mul_zero]
  refine ⟨fun p hp ↦ ?_⟩
  let pm (m : ℕ) : Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ) :=
    p.comp (incl m).toLinearMap
  have hnuc_stage : ∀ m : ℕ,
      ∃ (qm : Seminorm ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ)) (_ : Continuous qm)
        (hpqm : pm m ≤ qm),
        TauCeti.nuclearGauge ℝ qm.LocalCompletion (pm m).LocalCompletion
          (Seminorm.localLinkingOfLe hpqm) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := fun m ↦
    let _ : IsNuclearSpace ℝ 𝓓_{openExhaustion Ω (m + 2)}(E, ℝ) :=
      ContDiffMapSupportedIn.isNuclearSpace
    exists_scaled_nuclear_seminorm (pm m) (hp.comp (incl m).continuous) (by positivity)
  choose qm hqm_cont hpqm hgauge_qm using hnuc_stage
  let q := exhaustionSumSeminorm Ω η hη_supp hη_one qm
  have hpq : p ≤ q := fun φ ↦ by
    obtain ⟨N, hN⟩ := exists_subset_openExhaustion_of_isCompact Ω φ.hasCompactSupport
      φ.tsupport_subset
    have hq_eq : q φ = ∑ m ∈ Finset.range N, qm m (M m φ) :=
      tsum_eq_sum fun m hm ↦ by
        rw [cutoffSupportedIn_eq_zero Ω η hη_supp hη_one φ hN
          (not_lt.mp (Finset.mem_range.not.mp hm)), map_zero]
    rw [hq_eq]
    calc
      p φ = p (∑ m ∈ Finset.range N, incl m (M m φ)) := by rw [hM_sum φ hN]
      _ ≤ ∑ m ∈ Finset.range N, p (incl m (M m φ)) :=
          Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ ≤ ∑ m ∈ Finset.range N, qm m (M m φ) :=
          Finset.sum_le_sum fun m _ ↦ hpqm m (M m φ)
  refine ⟨q, continuous_exhaustionSumSeminorm Ω η hη_supp hη_one hqm_cont, hpq, ?_⟩
  let α (m : ℕ) := exhaustionAlpha Ω η hη_supp hη_one qm m
  let β (m : ℕ) := exhaustionBeta Ω p m
  let L : ℕ → q.LocalCompletion →L[ℝ] p.LocalCompletion := fun m ↦
    (β m).comp ((Seminorm.localLinkingOfLe (hpqm m)).comp (α m))
  have hL_mem : ∀ m, L m ∈ TauCeti.nuclearOperators ℝ q.LocalCompletion p.LocalCompletion := fun m ↦
    TauCeti.comp_left_mem_nuclearOperators _
      (TauCeti.comp_right_mem_nuclearOperators
        (TauCeti.nuclearGauge_lt_top_iff.1 ((hgauge_qm m).trans_lt ENNReal.ofReal_lt_top)) _)
  have hL_bound : ∀ m,
      TauCeti.nuclearGauge ℝ q.LocalCompletion p.LocalCompletion (L m) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
    have hα_enorm : ‖α m‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (norm_exhaustionAlpha_le Ω η hη_supp hη_one qm m)
    have hβ_enorm : ‖β m‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (norm_exhaustionBeta_le Ω p m)
    refine (TauCeti.nuclearGauge_comp_comp_le (β m)
      (Seminorm.localLinkingOfLe (hpqm m)) (α m)).trans ?_
    calc
      ‖β m‖ₑ * TauCeti.nuclearGauge ℝ (qm m).LocalCompletion (pm m).LocalCompletion
          (Seminorm.localLinkingOfLe (hpqm m)) * ‖α m‖ₑ
        ≤ 1 * ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) * 1 :=
          mul_le_mul' (mul_le_mul' hβ_enorm (hgauge_qm m)) hα_enorm
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by simp
  obtain ⟨hL_sum, htsum_mem⟩ := ContinuousLinearMap.tsum_mem_nuclearOperators hL_mem
    (a := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)) (fun m ↦ pow_nonneg (by norm_num) _)
    (summable_geometric_two.comp_injective Nat.succ_injective) hL_bound
  have htsum_eq : ∑' m, L m = Seminorm.localLinkingOfLe hpq := by
    ext x
    induction x using q.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (∑' m, L m).continuous (Seminorm.localLinkingOfLe hpq).continuous
    | ih φ =>
      have heval := hasSum_eval_clm hL_sum (q.toLocalCompletion φ)
      have hterm : ∀ m, L m (q.toLocalCompletion φ) = p.toLocalCompletion (incl m (M m φ)) :=
        fun m ↦ by
          change exhaustionBeta Ω p m (Seminorm.localLinkingOfLe (hpqm m)
            (exhaustionAlpha Ω η hη_supp hη_one qm m (q.toLocalCompletion φ))) = _
          rw [exhaustionAlpha_apply Ω η hη_supp hη_one qm m φ,
            Seminorm.localLinkingOfLe_apply_toLocalCompletion,
            exhaustionBeta_apply Ω p m (M m φ)]
      obtain ⟨N, hN⟩ := exists_subset_openExhaustion_of_isCompact Ω φ.hasCompactSupport
        φ.tsupport_subset
      have hfin_eq : (∑ m ∈ Finset.range N, L m (q.toLocalCompletion φ)) =
          p.toLocalCompletion φ := by
        have h1 : (∑ m ∈ Finset.range N, L m (q.toLocalCompletion φ)) =
            ∑ m ∈ Finset.range N, p.toLocalCompletion (incl m (M m φ)) :=
          Finset.sum_congr rfl fun m _ ↦ hterm m
        rw [h1, ← map_sum p.toLocalCompletion, hM_sum φ hN]
      have hzero : ∀ m ∉ Finset.range N, L m (q.toLocalCompletion φ) = 0 := fun m hm ↦ by
        rw [hterm m, cutoffSupportedIn_eq_zero Ω η hη_supp hη_one φ hN
          (not_lt.mp (Finset.mem_range.not.mp hm)), map_zero, map_zero]
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      exact heval.unique (hfin_eq ▸ hasSum_sum_of_ne_finset_zero hzero)
  rwa [← htsum_eq]

/-- Every smooth test-function space `𝓓(Ω, ℝ)` on an open subset `Ω` of a finite-dimensional real
normed space `E` is a Schwartz locally convex space (`IsSchwartzSpace`). -/
theorem isSchwartzSpace (Ω : Opens E) : IsSchwartzSpace ℝ 𝓓(Ω, ℝ) :=
  let _ : IsNuclearSpace ℝ 𝓓(Ω, ℝ) := isNuclearSpace Ω
  IsNuclearSpace.toIsSchwartzSpace

end Nuclearity

end TestFunction

/-! ### Canonical embeddings into `StrongDual ℝ 𝓓(⊤, ℝ)` -/

namespace TestFunction

section ToSchwartzReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical continuous `ℝ`-linear inclusion `𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓢(E, ℝ)`. -/
def toSchwartzRealCLM : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓢(E, ℝ) :=
  TestFunction.limitCLM ℝ
    (fun φ ↦ φ.hasCompactSupport.toSchwartzMap φ.contDiff)
    (fun _ _ ↦ ContDiffMapSupportedIn.toSchwartzCLM)
    (fun _ _ _ ↦ by ext x; simp [HasCompactSupport.toSchwartzMap_toFun])

/-- Pointwise evaluation of `TestFunction.toSchwartzRealCLM`. -/
@[simp, grind =]
theorem toSchwartzRealCLM_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    toSchwartzRealCLM φ x = φ x :=
  HasCompactSupport.toSchwartzMap_toFun φ.hasCompactSupport φ.contDiff x

/-- `TestFunction.toSchwartzRealCLM` is injective. -/
theorem toSchwartzRealCLM_injective :
    Function.Injective (toSchwartzRealCLM (E := E)) := fun φ ψ h ↦
  TestFunction.ext fun x ↦ by
    simpa only [toSchwartzRealCLM_apply] using DFunLike.congr_fun h x

end ToSchwartzReal

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Positive nontrivial witness: on `EuclideanSpace ℝ (Fin 2)`, the test-function space `𝓓(⊤, ℝ)`
is nontrivial, nuclear, separable, and barrelled over `ℝ`. -/
theorem nontrivial_euclideanSpace_fin_two :
    Nontrivial 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) ∧
      IsNuclearSpace ℝ 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) ∧
      SeparableSpace 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) ∧
      BarrelledSpace ℝ 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) := by
  obtain ⟨φ, -, hφ0⟩ := TestFunction.exists_tsupport_subset_apply_eq
    (E := EuclideanSpace ℝ (Fin 2)) (Ω := ⊤) (n := ⊤) (x := 0)
    (s := Set.univ) Filter.univ_mem trivial (1 : ℝ)
  have hne : φ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) ↦ ψ 0) h
    simp [hφ0] at h0
  exact ⟨⟨⟨φ, 0, hne⟩⟩, TestFunction.isNuclearSpace ⊤, inferInstance, inferInstance⟩

end Witness

end TestFunction
