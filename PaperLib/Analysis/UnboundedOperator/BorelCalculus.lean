/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MatrixElement

/-!
# Unbounded Borel Functional Calculus and Normal Unbounded Operators

This module develops two foundational components of spectral theory for unbounded operators on
complex Hilbert spaces:

1. **Unbounded normal operators (`LinearPMap.IsNormal`)**: defines `N.IsNormal` as
   `N.IsClosed ∧ Dense (N.domain : Set E) ∧ N†.pcomp N = N.pcomp N†` using the maximal partial
   composition `LinearPMap.pcomp`, proves that every self-adjoint operator is normal, and bridges
   `IsNormal` with bounded `IsStarNormal` operators on `⊤`.
2. **Unbounded measurable Borel functional calculus (`TauCeti.ProjValMeasure.borelCalculus`)**:
   given a projection-valued measure `P : ProjValMeasure X H` on a measurable space `X` and an
   arbitrary measurable symbol `φ : X → ℂ`, constructs the closed, densely defined, normal operator
   `P.borelCalculus φ hφ : H →ₗ.[ℂ] H` on its maximal domain
   `P.borelCalculusDomain φ = {h : H | Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h)}` as the strong
   limit of bounded truncations `φ_n = φ · 1_{|φ| ≤ n}`:
   * Domain characterization (`mem_borelCalculus_domain_iff`,
     `mem_borelCalculus_domain_iff_lintegral_lt_top`) and density (`dense_borelCalculus_domain`);
   * Norm and matrix-element identities (`norm_sq_borelCalculus_apply`,
     `inner_borelCalculus_eq_integral`, `borelCalculus_ofBoundedBorel`);
   * Spectral adjoint, closedness, normality, and self-adjointness (`borelCalculus_adjoint`,
     `isClosed_borelCalculus`, `adjoint_pcomp_borelCalculus`, `isNormal_borelCalculus`,
     `isSelfAdjoint_borelCalculus_of_im_eq_zero`);
   * Intertwining (`intertwines_borelCalculus_of_forall_commute_proj`);
   * **Spectral representation of unbounded self-adjoint operators** (`LinearPMap.realSpectralPVM`):
     `realSpectralPVM_borelCalculus_ofReal_eq_self` ($A = \int_{\mathbb{R}} x\,dP_A(x)$),
     `eq_realSpectralPVM_of_borelCalculus_ofReal` (uniqueness of $P_A$), and
     `intertwines_borelCalculus_realSpectralPVM` ($B A \subseteq A B \implies B \varphi(A) \subseteq
     \varphi(A) B$ for every Borel $\varphi : \mathbb{R} \to \mathbb{C}$).

## Main declarations

* `LinearPMap.IsNormal`, `LinearPMap.isNormal_def`, `IsSelfAdjoint.isNormal`,
  `LinearPMap.isNormal_toPMap_top_iff`
* `TauCeti.ProjValMeasure.borelCalculusDomain`, `TauCeti.ProjValMeasure.borelCalculus`,
  `TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff`,
  `TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff_lintegral_lt_top`,
  `TauCeti.ProjValMeasure.dense_borelCalculus_domain`,
  `TauCeti.ProjValMeasure.norm_sq_borelCalculus_apply`,
  `TauCeti.ProjValMeasure.inner_borelCalculus_eq_integral`,
  `TauCeti.ProjValMeasure.borelCalculus_ofBoundedBorel`,
  `TauCeti.ProjValMeasure.borelCalculus_adjoint`,
  `TauCeti.ProjValMeasure.isClosed_borelCalculus`,
  `TauCeti.ProjValMeasure.isNormal_borelCalculus`,
  `TauCeti.ProjValMeasure.isSelfAdjoint_borelCalculus_of_im_eq_zero`,
  `TauCeti.ProjValMeasure.intertwines_borelCalculus_of_forall_commute_proj`
* `LinearPMap.realSpectralPVM_borelCalculus_ofReal_eq_self`,
  `LinearPMap.eq_realSpectralPVM_of_borelCalculus_ofReal`,
  `LinearPMap.intertwines_borelCalculus_realSpectralPVM`
* `LinearPMap.exists_isNormal_not_isSelfAdjoint_euclideanSpace`,
  `LinearPMap.exists_not_isNormal_euclideanSpace`

## References

* Dorin Ervin Dutkay, Palle E. T. Jorgensen, *The momentum operator on a union of intervals and
  the Fuglede conjecture*, arXiv:2301.11377 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

/-! ### 1. Unbounded Normal Operators -/

namespace LinearPMap

section Normal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- An unbounded operator `N : E →ₗ.[𝕜] E` on a Hilbert space is **normal** if it is closed,
densely defined, and satisfies `N† ∘ N = N ∘ N†` under maximal partial composition
(`LinearPMap.pcomp`). -/
def IsNormal (N : E →ₗ.[𝕜] E) : Prop :=
  N.IsClosed ∧ Dense (N.domain : Set E) ∧
    PaperLib.LinearPMap.pcomp N† N = PaperLib.LinearPMap.pcomp N N†

/-- Definitional unfolding of `LinearPMap.IsNormal`. -/
theorem isNormal_def (N : E →ₗ.[𝕜] E) :
    N.IsNormal ↔ N.IsClosed ∧ Dense (N.domain : Set E) ∧
      PaperLib.LinearPMap.pcomp N† N = PaperLib.LinearPMap.pcomp N N† :=
  Iff.rfl

theorem IsNormal.isClosed {N : E →ₗ.[𝕜] E} (hN : N.IsNormal) : N.IsClosed := hN.1

theorem IsNormal.dense_domain {N : E →ₗ.[𝕜] E} (hN : N.IsNormal) : Dense (N.domain : Set E) :=
  hN.2.1

theorem IsNormal.adjoint_pcomp_eq {N : E →ₗ.[𝕜] E} (hN : N.IsNormal) :
    PaperLib.LinearPMap.pcomp N† N = PaperLib.LinearPMap.pcomp N N† := hN.2.2

/-- Every self-adjoint unbounded operator is normal. -/
theorem _root_.IsSelfAdjoint.isNormal {A : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A) : A.IsNormal := by
  refine ⟨hA.isClosed, hA.dense_domain, ?_⟩
  rw [LinearPMap.isSelfAdjoint_def.mp hA]

/-- A bounded operator `T : E →L[𝕜] E` viewed as an everywhere-defined `LinearPMap` on `⊤` is
normal (`LinearPMap.IsNormal`) if and only if it is bounded normal (`IsStarNormal T`). -/
theorem isNormal_toPMap_top_iff (T : E →L[𝕜] E) :
    ((T : E →ₗ[𝕜] E).toPMap ⊤).IsNormal ↔ IsStarNormal T := by
  have hdn : Dense ((⊤ : Submodule 𝕜 E) : Set E) := by simp [dense_univ]
  have hadj : ((T : E →ₗ[𝕜] E).toPMap ⊤)† = ((T.adjoint : E →ₗ[𝕜] E).toPMap ⊤) :=
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense T hdn
  have hcl : ((T : E →ₗ[𝕜] E).toPMap ⊤).IsClosed := by
    have heq : ((T.adjoint : E →ₗ[𝕜] E).toPMap ⊤)† = ((T : E →ₗ[𝕜] E).toPMap ⊤) := by
      rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense T.adjoint hdn,
        ContinuousLinearMap.adjoint_adjoint]
    exact heq ▸ LinearPMap.adjoint_isClosed (T := (T.adjoint : E →ₗ[𝕜] E).toPMap ⊤) hdn
  rw [isNormal_def, hadj]
  constructor
  · rintro ⟨_, _, hcomm⟩
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint]
    ext x
    have h1 := (LinearPMap.ext_iff.mp hcomm).2 (x := x) (hf := by simp) (hg := by simp)
    simpa [PaperLib.LinearPMap.pcomp_apply_mk, mul_apply_eq_comp] using h1
  · intro hstar
    refine ⟨hcl, hdn,
      LinearPMap.ext (by ext x; simp [PaperLib.LinearPMap.mem_pcomp_domain]) fun x hx1 hx2 ↦ ?_⟩
    have hc : T.adjoint * T = T * T.adjoint := by
      have h := hstar.star_comm_self.eq
      rwa [ContinuousLinearMap.star_eq_adjoint] at h
    simpa [PaperLib.LinearPMap.pcomp_apply_mk, mul_apply_eq_comp] using
      congrArg (fun M : E →L[𝕜] E ↦ M x) hc

end Normal

end LinearPMap

/-! ### 2. Unbounded Measurable Borel Functional Calculus -/

namespace TauCeti.ProjValMeasure

section UnboundedBorelCalculus

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Cutoff set `{x : X | ‖φ x‖ ≤ n}` for a measurable symbol `φ : X → ℂ`. -/
private def cutSet (φ : X → ℂ) (n : ℕ) : Set X := {x | ‖φ x‖ ≤ (n : ℝ)}

private lemma measurableSet_cutSet {φ : X → ℂ} (hφ : Measurable φ) (n : ℕ) :
    MeasurableSet (cutSet φ n) :=
  measurableSet_le hφ.norm measurable_const

omit [MeasurableSpace X] in
private lemma cutSet_mono (φ : X → ℂ) {m n : ℕ} (hmn : m ≤ n) : cutSet φ m ⊆ cutSet φ n := by
  intro x hx
  change ‖φ x‖ ≤ (n : ℝ)
  exact le_trans hx (by exact_mod_cast hmn)

omit [MeasurableSpace X] in
private lemma mem_cutSet_eventually (φ : X → ℂ) (x : X) : ∀ᶠ n : ℕ in atTop, x ∈ cutSet φ n := by
  filter_upwards [eventually_ge_atTop (Nat.ceil ‖φ x‖)] with n hn
  exact (Nat.le_ceil ‖φ x‖).trans (by exact_mod_cast hn)

private lemma tendsto_truncate_nat {φ : X → ℂ} (hφ : Measurable φ) (x : X) :
    Tendsto (fun n : ℕ ↦ BoundedBorelFunction.truncate φ hφ (n : ℝ) x) atTop (𝓝 (φ x)) :=
  (BoundedBorelFunction.tendsto_truncate_apply hφ x).comp tendsto_natCast_atTop_atTop

private def cutIndicator (φ : X → ℂ) (hφ : Measurable φ) (n : ℕ) : BoundedBorelFunction X :=
  BoundedBorelFunction.indicator (cutSet φ n) (measurableSet_cutSet hφ n) 1

private lemma cutIndicator_apply {φ : X → ℂ} (hφ : Measurable φ) (n : ℕ) (x : X) :
    cutIndicator φ hφ n x = (cutSet φ n).indicator (fun _ ↦ (1 : ℂ)) x := by
  simp only [cutIndicator, BoundedBorelFunction.indicator_apply, FunLike.coe_one, Pi.one_def]

private lemma integral_cutIndicator (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    (n : ℕ) :
    P.integral (cutIndicator φ hφ n) = P.proj (cutSet φ n) (measurableSet_cutSet hφ n) :=
  P.integral_indicator (measurableSet_cutSet hφ n)

private lemma cutIndicator_mul_truncate {φ : X → ℂ} (hφ : Measurable φ) {m n : ℕ} (hmn : m ≤ n) :
    cutIndicator φ hφ m * BoundedBorelFunction.truncate φ hφ (n : ℝ) =
      BoundedBorelFunction.truncate φ hφ (m : ℝ) := by
  ext x
  simp only [_root_.mul_apply, cutIndicator_apply, BoundedBorelFunction.truncate_apply]
  change (cutSet φ m).indicator (fun _ ↦ (1 : ℂ)) x * (cutSet φ n).indicator φ x =
    (cutSet φ m).indicator φ x
  by_cases hxm : x ∈ cutSet φ m
  · rw [indicator_of_mem hxm, indicator_of_mem (cutSet_mono φ hmn hxm), indicator_of_mem hxm,
      one_mul]
  · rw [indicator_of_notMem hxm, indicator_of_notMem hxm, zero_mul]

private lemma truncate_mul_cutIndicator {φ : X → ℂ} (hφ : Measurable φ) {m n : ℕ} (hmn : m ≤ n) :
    BoundedBorelFunction.truncate φ hφ (n : ℝ) * cutIndicator φ hφ m =
      BoundedBorelFunction.truncate φ hφ (m : ℝ) := by
  rw [mul_comm, cutIndicator_mul_truncate hφ hmn]

/-- Bounded symbol `x ↦ ((1 + ‖φ x‖)⁻¹ : ℂ)` dominating `φ` and `1` simultaneously. -/
private def weightSymbol (φ : X → ℂ) (hφ : Measurable φ) : BoundedBorelFunction X :=
  BoundedBorelFunction.ofFunction (fun x ↦ (((1 + ‖φ x‖)⁻¹ : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_const.add hφ.norm).inv)
    ⟨1, zero_le_one, fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg (φ x)])⟩

private lemma weightSymbol_apply {φ : X → ℂ} (hφ : Measurable φ) (x : X) :
    weightSymbol φ hφ x = (((1 + ‖φ x‖)⁻¹ : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ x

/-- Bounded symbol `x ↦ φ x * ((1 + ‖φ x‖)⁻¹ : ℂ)` with modulus strictly `< 1`. -/
private def weightedPhiSymbol (φ : X → ℂ) (hφ : Measurable φ) : BoundedBorelFunction X :=
  BoundedBorelFunction.ofFunction (fun x ↦ φ x * (((1 + ‖φ x‖)⁻¹ : ℝ) : ℂ))
    (hφ.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.add hφ.norm).inv))
    ⟨1, zero_le_one, fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← div_eq_mul_inv, div_le_one (by positivity)]
      linarith [norm_nonneg (φ x)]⟩

private lemma weightedPhiSymbol_apply {φ : X → ℂ} (hφ : Measurable φ) (x : X) :
    weightedPhiSymbol φ hφ x = φ x * (((1 + ‖φ x‖)⁻¹ : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ x

private lemma diag_real_apply (P : ProjValMeasure X H) (s : Set X) (hs : MeasurableSet s)
    (u : H) : (P.diag u).real s = ‖P.proj s hs u‖ ^ 2 := by
  rw [measureReal_def, ← P.norm_sq_proj_apply s hs u]

/-- The maximal domain `{h : H | Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h)}` of the unbounded
measurable Borel functional calculus `P.borelCalculus φ hφ`. -/
def borelCalculusDomain (P : ProjValMeasure X H) (φ : X → ℂ) : Submodule ℂ H where
  carrier := {h : H | Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h)}
  zero_mem' := by simp [P.diag_zero]
  add_mem' {u v} hu hv :=
    ((hu.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ⊤)).add_measure
      (hv.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ⊤))).mono_measure (P.diag_add_le u v)
  smul_mem' c {u} hu := by
    change Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag (c • u))
    rw [P.diag_smul c u]
    exact hu.smul_measure (ENNReal.pow_lt_top eNorm_lt_top).ne

@[simp]
theorem mem_borelCalculusDomain_iff (P : ProjValMeasure X H) (φ : X → ℂ) (h : H) :
    h ∈ P.borelCalculusDomain φ ↔ Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h) :=
  Iff.rfl

private lemma cauchySeq_truncate_apply (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    {h : H} (hh : h ∈ P.borelCalculusDomain φ) :
    CauchySeq (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) h) := by
  have hint : Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h) := hh
  rw [Metric.cauchySeq_iff]; intro ε hε
  have htail : Tendsto (fun n : ℕ ↦
      ∫ x, (cutSet φ n)ᶜ.indicator (fun y ↦ ‖φ y‖ ^ 2) x ∂(P.diag h)) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ : X ↦ (0 : ℝ))
      (fun y ↦ ‖φ y‖ ^ 2)
      (fun n ↦ hint.aestronglyMeasurable.indicator (measurableSet_cutSet hφ n).compl) hint
      (fun n ↦ Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ (cutSet φ n)ᶜ
        · rw [indicator_of_mem hy, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem hy, norm_zero]; positivity)
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [mem_cutSet_eventually φ y] with n hn
        exact (indicator_of_notMem (not_not.2 hn) _).symm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htail (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
  rw [← _root_.sub_apply, ← _root_.map_sub, P.norm_sq_integral_apply]
  have hle : ∫ x, ‖(BoundedBorelFunction.truncate φ hφ (m : ℝ) -
        BoundedBorelFunction.truncate φ hφ (n : ℝ)) x‖ ^ 2 ∂(P.diag h) ≤
      ∫ x, (cutSet φ N)ᶜ.indicator (fun y ↦ ‖φ y‖ ^ 2) x ∂(P.diag h) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hint.indicator (measurableSet_cutSet hφ N).compl) (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [_root_.sub_apply, BoundedBorelFunction.truncate_apply, BoundedBorelFunction.truncate_apply]
    change ‖(cutSet φ m).indicator φ x - (cutSet φ n).indicator φ x‖ ^ 2 ≤
      (cutSet φ N)ᶜ.indicator (fun y ↦ ‖φ y‖ ^ 2) x
    by_cases hxN : x ∈ cutSet φ N
    · simp only [indicator_of_mem (cutSet_mono φ hm hxN),
        indicator_of_mem (cutSet_mono φ hn hxN), sub_self, norm_zero, zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
    · rw [indicator_of_mem (Set.mem_compl hxN)]
      by_cases hxm : x ∈ cutSet φ m <;> by_cases hxn : x ∈ cutSet φ n
      · rw [indicator_of_mem hxm, indicator_of_mem hxn]; simp
      · rw [indicator_of_mem hxm, indicator_of_notMem hxn]; simp
      · rw [indicator_of_notMem hxm, indicator_of_mem hxn]; simp
      · rw [indicator_of_notMem hxm, indicator_of_notMem hxn]; simp
  have hNlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)] at hNlt
  exact hle.trans_lt hNlt

private lemma tendsto_truncate_apply (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    {h : H} (hh : h ∈ P.borelCalculusDomain φ) :
    Tendsto (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) h) atTop
      (𝓝 (limUnder atTop fun n : ℕ ↦
        P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) h)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (P.cauchySeq_truncate_apply hφ hh))

/-- **Unbounded measurable Borel functional calculus**: given a projection-valued measure `P` on
`X` and a measurable function `φ : X → ℂ`, `P.borelCalculus φ hφ : H →ₗ.[ℂ] H` is the closed,
densely defined normal operator `∫ φ dP` on `P.borelCalculusDomain φ` obtained as the strong limit
of the bounded truncations `∫ (φ · 1_{|φ| ≤ n}) dP`. -/
def borelCalculus (P : ProjValMeasure X H) (φ : X → ℂ) (hφ : Measurable φ) : H →ₗ.[ℂ] H where
  domain := P.borelCalculusDomain φ
  toFun :=
    { toFun := fun h ↦ limUnder atTop fun n : ℕ ↦
        P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H)
      map_add' := fun u v ↦ by
        have hu := P.tendsto_truncate_apply hφ u.property
        have hv := P.tendsto_truncate_apply hφ v.property
        have huv := P.tendsto_truncate_apply hφ (u + v).property
        have hsum : Tendsto
            (fun n : ℕ ↦
              P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) ((u : H) + (v : H)))
            atTop (𝓝 ((limUnder atTop fun n : ℕ ↦
              P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (u : H)) +
              (limUnder atTop fun n : ℕ ↦
                P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (v : H)))) := by
          simpa only [map_add] using hu.add hv
        exact tendsto_nhds_unique huv hsum
      map_smul' := fun c u ↦ by
        have hu := P.tendsto_truncate_apply hφ u.property
        have hcu := P.tendsto_truncate_apply hφ (c • u).property
        have hsm : Tendsto
            (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (c • (u : H)))
            atTop (𝓝 (c • limUnder atTop fun n : ℕ ↦
              P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (u : H))) := by
          simpa only [map_smul] using hu.const_smul c
        exact tendsto_nhds_unique hcu hsm }

private lemma tendsto_borelCalculus_apply (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    (h : (P.borelCalculus φ hφ).domain) :
    Tendsto (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H)) atTop
      (𝓝 (P.borelCalculus φ hφ h)) :=
  P.tendsto_truncate_apply hφ h.property

/-- **Domain characterization** of the unbounded Borel functional calculus:
`h ∈ D(φ(A)) ↔ Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h)`. -/
@[simp]
theorem mem_borelCalculus_domain_iff (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    (h : H) :
    h ∈ (P.borelCalculus φ hφ).domain ↔ Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h) :=
  Iff.rfl

/-- Equivalent `lintegral`-finiteness characterization of `D(φ(A))`:
`h ∈ D(φ(A)) ↔ ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(P.diag h) < ⊤`. -/
theorem mem_borelCalculus_domain_iff_lintegral_lt_top (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (h : H) :
    h ∈ (P.borelCalculus φ hφ).domain ↔ ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂(P.diag h) < ⊤ := by
  rw [mem_borelCalculus_domain_iff]
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖φ x‖ ^ 2) (P.diag h) :=
    (hφ.norm.pow_const 2).aestronglyMeasurable
  have heq : (fun x ↦ ‖‖φ x‖ ^ 2‖ₑ) = fun x ↦ ‖φ x‖ₑ ^ 2 := by
    ext x; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  exact ⟨fun hi ↦ by rw [← heq]; exact hi.2,
    fun hlt ↦ ⟨hmeas, by rw [HasFiniteIntegral, heq]; exact hlt⟩⟩

private lemma cutProj_mem_borelCalculus_domain (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (n : ℕ) (h : H) :
    P.proj (cutSet φ n) (measurableSet_cutSet hφ n) h ∈ (P.borelCalculus φ hφ).domain := by
  rw [mem_borelCalculus_domain_iff, P.diag_proj (cutSet φ n) (measurableSet_cutSet hφ n) h]
  refine Integrable.mono' (g := fun _ ↦ ((n : ℝ) ^ 2)) (integrableOn_const (measure_ne_top _ _))
    (hφ.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_cutSet hφ n)] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private lemma borelCalculus_apply_cutProj (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (n : ℕ) (h : H) :
    P.borelCalculus φ hφ ⟨P.proj (cutSet φ n) (measurableSet_cutSet hφ n) h,
      P.cutProj_mem_borelCalculus_domain hφ n h⟩ =
      P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) h := by
  have ht := P.tendsto_borelCalculus_apply hφ
    ⟨P.proj (cutSet φ n) (measurableSet_cutSet hφ n) h, P.cutProj_mem_borelCalculus_domain hφ n h⟩
  have hev : ∀ᶠ m : ℕ in atTop, P.integral (BoundedBorelFunction.truncate φ hφ (m : ℝ))
      (P.proj (cutSet φ n) (measurableSet_cutSet hφ n) h) =
      P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) h := by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← P.integral_cutIndicator hφ n, ← mul_apply_eq_comp,
      ← map_mul, truncate_mul_cutIndicator hφ hm]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' <| hev.mono fun _ h ↦ h.symm)

private lemma cutProj_borelCalculus_apply (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (n : ℕ) (h : (P.borelCalculus φ hφ).domain) :
    P.proj (cutSet φ n) (measurableSet_cutSet hφ n) (P.borelCalculus φ hφ h) =
      P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H) := by
  have ht := ((P.proj (cutSet φ n) (measurableSet_cutSet hφ n)).continuous.tendsto _).comp
    (P.tendsto_borelCalculus_apply hφ h)
  have hev : ∀ᶠ m : ℕ in atTop, P.proj (cutSet φ n) (measurableSet_cutSet hφ n)
      (P.integral (BoundedBorelFunction.truncate φ hφ (m : ℝ)) (h : H)) =
      P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← P.integral_cutIndicator hφ n, ← mul_apply_eq_comp,
      ← map_mul, cutIndicator_mul_truncate hφ hm]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' <| hev.mono fun _ h ↦ h.symm)

/-- **Density of the domain**: for every measurable `φ : X → ℂ`, `D(φ(A))` is dense in `H`. -/
theorem dense_borelCalculus_domain (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ) :
    Dense ((P.borelCalculus φ hφ).domain : Set H) := fun h ↦
  mem_closure_of_tendsto ((P.tendsto_proj_norm_le_apply hφ h).comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n ↦ P.cutProj_mem_borelCalculus_domain hφ n h)

/-- **Norm identity**: for every `h ∈ D(φ(A))`, `‖φ(A) h‖² = ∫ ‖φ x‖² dE_{h, h}(x)`. -/
theorem norm_sq_borelCalculus_apply (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    (h : (P.borelCalculus φ hφ).domain) :
    ‖P.borelCalculus φ hφ h‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂(P.diag (h : H)) := by
  have ht1 : Tendsto (fun n : ℕ ↦
        ‖P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H)‖ ^ 2)
      atTop (𝓝 (‖P.borelCalculus φ hφ h‖ ^ 2)) :=
    ((P.tendsto_borelCalculus_apply hφ h).norm).pow 2
  have ht2 : Tendsto (fun n : ℕ ↦
        ∫ x, ‖BoundedBorelFunction.truncate φ hφ (n : ℝ) x‖ ^ 2 ∂(P.diag (h : H)))
      atTop (𝓝 (∫ x, ‖φ x‖ ^ 2 ∂(P.diag (h : H)))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖ ^ 2)
      (fun n ↦ ((BoundedBorelFunction.truncate φ hφ (n : ℝ)).measurable.norm.pow_const
        2).aestronglyMeasurable) h.property
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (BoundedBorelFunction.norm_truncate_apply_le φ hφ (n : ℝ) x) 2)
      (Eventually.of_forall fun x ↦ ((tendsto_truncate_nat hφ x).norm).pow 2)
  have heq : (fun n : ℕ ↦ ‖P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H)‖ ^ 2) =
      fun n : ℕ ↦ ∫ x, ‖BoundedBorelFunction.truncate φ hφ (n : ℝ) x‖ ^ 2 ∂(P.diag (h : H)) :=
    funext fun n ↦ P.norm_sq_integral_apply (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H)
  rw [heq] at ht1; exact tendsto_nhds_unique ht1 ht2

/-- Diagonal measure of `φ(A) h`: `P.diag (φ(A) h) = (P.diag h).withDensity (‖φ x‖ₑ ^ 2)`. -/
theorem diag_borelCalculus_apply (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    (h : (P.borelCalculus φ hφ).domain) :
    P.diag (P.borelCalculus φ hφ h) = (P.diag (h : H)).withDensity fun x ↦ ‖φ x‖ₑ ^ 2 := by
  refine Measure.ext fun s hs ↦ ?_
  have hproj_int (n : ℕ) :
      P.proj s hs (P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H)) =
        P.integral (BoundedBorelFunction.indicator s hs 1 *
          BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H) := by
    rw [← P.integral_indicator hs, ← mul_apply_eq_comp, ← map_mul]
  have ht1 : Tendsto (fun n : ℕ ↦
        ‖P.proj s hs (P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H))‖ ^ 2)
      atTop (𝓝 (‖P.proj s hs (P.borelCalculus φ hφ h)‖ ^ 2)) :=
    (((P.proj s hs).continuous.tendsto _).comp (P.tendsto_borelCalculus_apply hφ h)).norm.pow 2
  have ht2 : Tendsto (fun n : ℕ ↦
        ∫ x, s.indicator (fun y ↦ ‖BoundedBorelFunction.truncate φ hφ (n : ℝ) y‖ ^ 2) x
          ∂(P.diag (h : H)))
      atTop (𝓝 (∫ x, s.indicator (fun y ↦ ‖φ y‖ ^ 2) x ∂(P.diag (h : H)))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖ ^ 2)
      (fun n ↦ ((BoundedBorelFunction.truncate φ hφ (n : ℝ)).measurable.norm.pow_const
        2).aestronglyMeasurable.indicator hs)
      h.property
      (fun n ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ s
        · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (BoundedBorelFunction.norm_truncate_apply_le φ hφ (n : ℝ) x) 2
        · rw [indicator_of_notMem hx, norm_zero]; positivity)
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ s
        · simpa only [indicator_of_mem hx] using ((tendsto_truncate_nat hφ x).norm).pow 2
        · simp [indicator_of_notMem hx])
  have heq : (fun n : ℕ ↦
        ‖P.proj s hs (P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H))‖ ^ 2) =
      fun n : ℕ ↦ ∫ x, s.indicator (fun y ↦ ‖BoundedBorelFunction.truncate φ hφ (n : ℝ) y‖ ^ 2) x
        ∂(P.diag (h : H)) := by
    funext n; rw [hproj_int, P.norm_sq_integral_apply]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [_root_.mul_apply, BoundedBorelFunction.indicator_apply, FunLike.coe_one]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, norm_zero, zero_pow two_ne_zero]
  rw [heq] at ht1
  have hreal : (P.diag (P.borelCalculus φ hφ h)).real s =
      ∫ x, s.indicator (fun y ↦ ‖φ y‖ ^ 2) x ∂(P.diag (h : H)) := by
    rw [P.diag_real_apply s hs]; exact tendsto_nhds_unique ht1 ht2
  rw [← ofReal_measureReal, hreal, withDensity_apply _ hs, ← lintegral_indicator hs]
  have hint_s : Integrable (s.indicator fun y ↦ ‖φ y‖ ^ 2) (P.diag (h : H)) :=
      h.property.indicator hs
  have hlt : ∫⁻ a, ENNReal.ofReal (s.indicator (fun y ↦ ‖φ y‖ ^ 2) a) ∂(P.diag (h : H)) ≠ ⊤ := by
    have hfin : ∫⁻ a, ‖s.indicator (fun y ↦ ‖φ y‖ ^ 2) a‖ₑ ∂(P.diag (h : H)) < ⊤ := hint_s.2
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun a ↦ ?_) hfin)
    rw [← ofReal_norm, Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) a)]
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      hint_s.aestronglyMeasurable,
    ENNReal.ofReal_toReal hlt]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]

/-- Factoring any `h ∈ D(φ(A))` as `h = P.integral (weightSymbol φ hφ) z` where
`z = (1 + |φ|)(A) h`. -/
private lemma exists_weight_factor (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    (h : (P.borelCalculus φ hφ).domain) :
    ∃ z : H, (h : H) = P.integral (weightSymbol φ hφ) z ∧
      P.borelCalculus φ hφ h = P.integral (weightedPhiSymbol φ hφ) z := by
  let ψ : X → ℂ := fun x ↦ (((1 + ‖φ x‖ : ℝ)) : ℂ)
  have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp (measurable_const.add hφ.norm)
  have hmem : (h : H) ∈ (P.borelCalculus ψ hψ).domain := by
    rw [mem_borelCalculus_domain_iff]
    refine Integrable.mono' ((integrable_const (2 : ℝ)).add (h.property.const_mul 2))
      (hψ.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖φ x‖)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖φ x‖ - 1)]
  let z : H := P.borelCalculus ψ hψ ⟨(h : H), hmem⟩
  have hw_mul (n : ℕ) :
      weightSymbol φ hφ * BoundedBorelFunction.truncate ψ hψ (n : ℝ) = cutIndicator ψ hψ n := by
    ext x
    simp only [_root_.mul_apply, weightSymbol_apply, BoundedBorelFunction.truncate_apply,
      cutIndicator_apply]
    change (((1 + ‖φ x‖)⁻¹ : ℝ) : ℂ) * (cutSet ψ n).indicator ψ x =
      (cutSet ψ n).indicator (fun _ ↦ (1 : ℂ)) x
    by_cases hx : x ∈ cutSet ψ n
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      dsimp only [ψ]
      have hpos : (1 + ‖φ x‖ : ℝ) ≠ 0 := by positivity
      exact_mod_cast inv_mul_cancel₀ hpos
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have hz_eq : (h : H) = P.integral (weightSymbol φ hφ) z := by
    have ht1 : Tendsto (fun n : ℕ ↦ P.integral (weightSymbol φ hφ)
        (P.integral (BoundedBorelFunction.truncate ψ hψ (n : ℝ)) (h : H)))
        atTop (𝓝 (P.integral (weightSymbol φ hφ) z)) :=
      ((P.integral (weightSymbol φ hφ)).continuous.tendsto z).comp
        (P.tendsto_borelCalculus_apply hψ ⟨(h : H), hmem⟩)
    have ht2 : Tendsto (fun n : ℕ ↦ P.integral (cutIndicator ψ hψ n) (h : H))
        atTop (𝓝 (h : H)) :=
      ((P.tendsto_proj_norm_le_apply hψ (h : H)).comp tendsto_natCast_atTop_atTop).congr fun n ↦
        (congrArg (fun M : H →L[ℂ] H ↦ M (h : H)) (P.integral_cutIndicator hψ n)).symm
    have heq : (fun n : ℕ ↦ P.integral (weightSymbol φ hφ)
          (P.integral (BoundedBorelFunction.truncate ψ hψ (n : ℝ)) (h : H))) =
        fun n : ℕ ↦ P.integral (cutIndicator ψ hψ n) (h : H) :=
      funext fun n ↦ by rw [← mul_apply_eq_comp, ← map_mul, hw_mul]
    rw [heq] at ht1; exact tendsto_nhds_unique ht2 ht1
  refine ⟨z, hz_eq, ?_⟩
  have h1 : Tendsto (fun n : ℕ ↦
        P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (P.integral (weightSymbol φ hφ) z))
      atTop (𝓝 (P.borelCalculus φ hφ h)) := by
    simpa only [← hz_eq] using P.tendsto_borelCalculus_apply hφ h
  have h2 : Tendsto (fun n : ℕ ↦
        P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ) * weightSymbol φ hφ) z)
      atTop (𝓝 (P.integral (weightedPhiSymbol φ hφ) z)) := by
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) z
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
        rw [_root_.mul_apply, norm_mul, weightSymbol_apply, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith [BoundedBorelFunction.norm_truncate_apply_le φ hφ (n : ℝ) x, norm_nonneg (φ x)])
      (Eventually.of_forall fun x ↦ by
        simpa only [_root_.mul_apply, weightedPhiSymbol_apply, weightSymbol_apply]
          using (tendsto_truncate_nat hφ x).mul_const ((((1 + ‖φ x‖)⁻¹ : ℝ) : ℂ)))
  have heq : (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ))
        (P.integral (weightSymbol φ hφ) z)) =
      fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ) * weightSymbol φ hφ) z :=
    funext fun n ↦ by rw [← mul_apply_eq_comp, ← map_mul]
  rw [heq] at h1; exact tendsto_nhds_unique h1 h2

/-- **Matrix-element identity**: for every `g : H` and `h ∈ D(φ(A))`,
`⟪g, φ(A) h⟫ = ∫ᵛ x, φ x ∂[mul ℝ ℂ; P.polarizedComplexMeasure g h]`. -/
theorem inner_borelCalculus_eq_integral (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ)
    (g : H) (h : (P.borelCalculus φ hφ).domain) :
    ⟪g, P.borelCalculus φ hφ h⟫_ℂ =
      ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℂ; P.polarizedComplexMeasure g (h : H)] := by
  obtain ⟨z, hz, hφz⟩ := P.exists_weight_factor hφ h
  have hfun : (fun x ↦ φ x * weightSymbol φ hφ x) = ⇑(weightedPhiSymbol φ hφ) :=
    funext fun x ↦ by rw [weightSymbol_apply, weightedPhiSymbol_apply]
  rw [hz, hφz, P.polarizedComplexMeasure_integral_right (weightSymbol φ hφ) g z,
    VectorMeasure.integral_withDensity_mul ((weightSymbol φ hφ).integrable _),
    hfun, P.integral_polarizedComplexMeasure_eq_inner_integral]

/-- **Compatibility with bounded Borel functional calculus**: when `f : BoundedBorelFunction X`,
`P.borelCalculus f f.measurable` agrees with `(P.integral f : H →ₗ[ℂ] H).toPMap ⊤`. -/
theorem borelCalculus_ofBoundedBorel (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.borelCalculus f f.measurable = (P.integral f : H →ₗ[ℂ] H).toPMap ⊤ := by
  have hdom : (P.borelCalculus f f.measurable).domain = ⊤ := by
    refine eq_top_iff.mpr fun h _ ↦ ?_
    rw [mem_borelCalculus_domain_iff]
    exact Integrable.mono' (integrable_const (‖f‖ ^ 2))
      (f.measurable.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2)
  refine LinearPMap.ext hdom fun h hh _ ↦ ?_
  have ht1 := P.tendsto_borelCalculus_apply f.measurable ⟨h, hh⟩
  have ht2 : Tendsto
      (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate f f.measurable (n : ℝ)) h)
      atTop (𝓝 (P.integral f h)) :=
    P.tendsto_integral_apply_filter_of_dominated_convergence (M := ‖f‖) h
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦
        (BoundedBorelFunction.norm_truncate_apply_le f f.measurable (n : ℝ) x).trans
          (f.norm_coe_le_norm x))
      (Eventually.of_forall fun x ↦ tendsto_truncate_nat f.measurable x)
  exact tendsto_nhds_unique ht1 ht2

/-- **Adjoint of the unbounded Borel functional calculus**: `(∫ φ dP)† = ∫ (conj ∘ φ) dP`. -/
theorem borelCalculus_adjoint (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ) :
    (P.borelCalculus φ hφ)† =
      P.borelCalculus (fun x ↦ star (φ x)) (continuous_star.measurable.comp hφ) := by
  have hφs : Measurable (fun x ↦ star (φ x)) := continuous_star.measurable.comp hφ
  have hst (n : ℕ) :
      BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ) =
        star (BoundedBorelFunction.truncate φ hφ (n : ℝ)) :=
    (BoundedBorelFunction.star_truncate φ hφ (n : ℝ)).symm
  have hinner (g : H) (hg : g ∈ (P.borelCalculus (fun x ↦ star (φ x)) hφs).domain)
      (u : (P.borelCalculus φ hφ).domain) :
      ⟪P.borelCalculus (fun x ↦ star (φ x)) hφs ⟨g, hg⟩, (u : H)⟫_ℂ =
        ⟪g, P.borelCalculus φ hφ u⟫_ℂ := by
    have ht1 : Tendsto
        (fun n : ℕ ↦ ⟪P.integral (BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ)) g,
          (u : H)⟫_ℂ)
        atTop (𝓝 ⟪P.borelCalculus (fun x ↦ star (φ x)) hφs ⟨g, hg⟩, (u : H)⟫_ℂ) :=
      (P.tendsto_borelCalculus_apply hφs ⟨g, hg⟩).inner tendsto_const_nhds
    have ht2 : Tendsto (fun n : ℕ ↦
          ⟪g, P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (u : H)⟫_ℂ)
        atTop (𝓝 ⟪g, P.borelCalculus φ hφ u⟫_ℂ) :=
      tendsto_const_nhds.inner (P.tendsto_borelCalculus_apply hφ u)
    have heq : (fun n : ℕ ↦
          ⟪P.integral (BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ)) g,
            (u : H)⟫_ℂ) =
        fun n : ℕ ↦ ⟪g, P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (u : H)⟫_ℂ :=
      funext fun n ↦ by
        rw [hst n, map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
    rw [heq] at ht1; exact tendsto_nhds_unique ht1 ht2
  have hdom_eq : (P.borelCalculus φ hφ)†.domain =
      (P.borelCalculus (fun x ↦ star (φ x)) hφs).domain := by
    ext g; constructor
    · intro hg
      let y : H := (P.borelCalculus φ hφ)† ⟨g, hg⟩
      have hy_trunc (n : ℕ) :
          P.integral (BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ)) g =
            P.proj (cutSet φ n) (measurableSet_cutSet hφ n) y := by
        refine ext_inner_left ℂ fun u ↦ ?_
        have h1 : ⟪u, P.integral (BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ))
              g⟫_ℂ =
            ⟪P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) u, g⟫_ℂ := by
          rw [hst n, map_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
        have h2 : ⟪u, P.proj (cutSet φ n) (measurableSet_cutSet hφ n) y⟫_ℂ =
            ⟪P.proj (cutSet φ n) (measurableSet_cutSet hφ n) u, y⟫_ℂ := by
          have hp := P.isStarProjection_proj (cutSet φ n) (measurableSet_cutSet hφ n)
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hp.isSelfAdjoint.star_eq]
        rw [h1, h2, ← P.borelCalculus_apply_cutProj hφ n u]
        exact (LinearPMap.adjoint_isFormalAdjoint (P.dense_borelCalculus_domain hφ)).symm
          ⟨P.proj (cutSet φ n) (measurableSet_cutSet hφ n) u,
            P.cutProj_mem_borelCalculus_domain hφ n u⟩ ⟨g, hg⟩
      rw [mem_borelCalculus_domain_iff_lintegral_lt_top,
        ← BoundedBorelFunction.iSup_lintegral_enorm_pow_truncate hφs 2 (P.diag g)]
      refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
        (ENNReal.pow_lt_top (n := 2) (eNorm_lt_top (x := y)))
      rw [← P.enorm_sq_integral_apply (BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs n) g,
        hy_trunc n]
      exact pow_le_pow_left (eNorm_le_iff_norm_le.2
        (P.norm_proj_apply_le (cutSet φ n) (measurableSet_cutSet hφ n) y)) 2
    · intro hg
      exact LinearPMap.mem_adjoint_domain_of_exists g
        ⟨P.borelCalculus (fun x ↦ star (φ x)) hφs ⟨g, hg⟩, hinner g hg⟩
  refine LinearPMap.ext hdom_eq fun g hg1 hg2 ↦ ?_
  exact LinearPMap.adjoint_apply_eq (P.dense_borelCalculus_domain hφ) ⟨g, hg1⟩ (hinner g hg2)

/-- **Closedness**: `P.borelCalculus φ hφ` is always a closed operator. -/
theorem isClosed_borelCalculus (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ) :
    (P.borelCalculus φ hφ).IsClosed := by
  have hφs : Measurable (fun x ↦ star (φ x)) := continuous_star.measurable.comp hφ
  have heq : P.borelCalculus φ hφ = (P.borelCalculus (fun x ↦ star (φ x)) hφs)† := by
    rw [P.borelCalculus_adjoint hφs]
    congr 1; funext x; exact (star_star (φ x)).symm
  rw [heq]; exact LinearPMap.adjoint_isClosed (P.dense_borelCalculus_domain hφs)

/-- Composition identity `(∫ φ dP)† ∘ (∫ φ dP) = ∫ (|φ|²) dP`. -/
theorem adjoint_pcomp_borelCalculus (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ) :
    PaperLib.LinearPMap.pcomp (P.borelCalculus φ hφ)† (P.borelCalculus φ hφ) =
      P.borelCalculus (fun x ↦ ((‖φ x‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp (hφ.norm.pow_const 2)) := by
  have hφs : Measurable (fun x ↦ star (φ x)) := continuous_star.measurable.comp hφ
  let ψ : X → ℂ := fun x ↦ ((‖φ x‖ ^ 2 : ℝ) : ℂ)
  have hψ : Measurable ψ := Complex.continuous_ofReal.measurable.comp (hφ.norm.pow_const 2)
  rw [P.borelCalculus_adjoint hφ]
  have hdom : (PaperLib.LinearPMap.pcomp (P.borelCalculus (fun x ↦ star (φ x)) hφs)
      (P.borelCalculus φ hφ)).domain =
      (P.borelCalculus ψ hψ).domain := by
    ext h; rw [PaperLib.LinearPMap.mem_pcomp_domain]
    have hen (x : X) : ‖ψ x‖ₑ ^ 2 = ‖φ x‖ₑ ^ 2 * ‖star (φ x)‖ₑ ^ 2 := by
      simp only [ψ, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        norm_star, ENNReal.ofReal_pow (norm_nonneg _)]
      ring
    constructor
    · rintro ⟨hh, hφh⟩
      rw [mem_borelCalculus_domain_iff_lintegral_lt_top] at hφh ⊢
      rw [P.diag_borelCalculus_apply hφ ⟨h, hh⟩, lintegral_withDensity_eq_lintegral_mul _
        (hφ.eNorm.pow_const 2) (hφs.eNorm.pow_const 2)] at hφh
      exact lt_of_eq_of_lt (lintegral_congr fun x ↦ hen x) hφh
    · intro hψh
      have hh : h ∈ (P.borelCalculus φ hφ).domain := by
        rw [mem_borelCalculus_domain_iff]
        refine Integrable.mono' ((integrable_const (1 : ℝ)).add hψh)
          (hφ.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simp only [ψ, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [sq_nonneg (‖φ x‖ ^ 2 - 1)]
      refine ⟨hh, ?_⟩
      rw [mem_borelCalculus_domain_iff_lintegral_lt_top] at hψh ⊢
      rw [P.diag_borelCalculus_apply hφ ⟨h, hh⟩, lintegral_withDensity_eq_lintegral_mul _
        (hφ.eNorm.pow_const 2) (hφs.eNorm.pow_const 2)]
      exact lt_of_eq_of_lt (lintegral_congr fun x ↦ (hen x).symm) hψh
  refine LinearPMap.ext hdom fun h hh1 hh2 ↦ ?_
  have hh_dom : h ∈ (P.borelCalculus φ hφ).domain :=
    (PaperLib.LinearPMap.mem_pcomp_domain.mp hh1).1
  have hφh_dom : P.borelCalculus φ hφ ⟨h, hh_dom⟩ ∈
      (P.borelCalculus (fun x ↦ star (φ x)) hφs).domain :=
    (PaperLib.LinearPMap.mem_pcomp_domain.mp hh1).2
  rw [PaperLib.LinearPMap.pcomp_apply_mk hh_dom hφh_dom]
  have ht1 := P.tendsto_borelCalculus_apply hφs ⟨P.borelCalculus φ hφ ⟨h, hh_dom⟩, hφh_dom⟩
  have ht2 := P.tendsto_borelCalculus_apply hψ ⟨h, hh2⟩
  -- Compare along the subsequence `n ↦ n^2` where `{|φ| ≤ n}` coincides with `{|ψ| ≤ n^2}`.
  have hsub2 : Tendsto
      (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate ψ hψ ((n ^ 2 : ℕ) : ℝ)) h)
      atTop (𝓝 (P.borelCalculus ψ hψ ⟨h, hh2⟩)) :=
    ht2.comp (tendsto_pow_atTop two_ne_zero)
  have heq : (fun n : ℕ ↦
        P.integral (BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ))
          (P.borelCalculus φ hφ ⟨h, hh_dom⟩)) =
      fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate ψ hψ ((n ^ 2 : ℕ) : ℝ)) h := by
    funext n
    have hmul1 : BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ) =
        BoundedBorelFunction.truncate (fun x ↦ star (φ x)) hφs (n : ℝ) * cutIndicator φ hφ n := by
      ext x
      have hcut : cutSet (fun y ↦ star (φ y)) n = cutSet φ n := by ext y; simp [cutSet]
      simp only [_root_.mul_apply, BoundedBorelFunction.truncate_apply, cutIndicator_apply]
      change (cutSet (fun y ↦ star (φ y)) n).indicator (fun x ↦ star (φ x)) x =
        (cutSet (fun y ↦ star (φ y)) n).indicator (fun x ↦ star (φ x)) x *
          (cutSet φ n).indicator (fun _ ↦ (1 : ℂ)) x
      rw [hcut]
      by_cases hx : x ∈ cutSet φ n
      · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    rw [hmul1, map_mul, mul_apply_eq_comp,
      P.integral_cutIndicator hφ n,
      P.cutProj_borelCalculus_apply hφ n ⟨h, hh_dom⟩,
      ← mul_apply_eq_comp, ← map_mul]
    refine congrArg (fun f ↦ P.integral f h) ?_
    ext x
    have hcut_star : cutSet (fun y ↦ star (φ y)) n = cutSet φ n := by ext y; simp [cutSet]
    have hcut_sq : cutSet ψ (n ^ 2) = cutSet φ n := by
      ext y; simp only [cutSet, ψ, Set.mem_ofPred_eq, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Nat.cast_pow]
      exact sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg n)
    simp only [_root_.mul_apply, BoundedBorelFunction.truncate_apply]
    change (cutSet (fun y ↦ star (φ y)) n).indicator (fun x ↦ star (φ x)) x *
        (cutSet φ n).indicator φ x =
      (cutSet ψ (n ^ 2)).indicator ψ x
    rw [hcut_star, hcut_sq]
    by_cases hx : x ∈ cutSet φ n
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
      simp only [ψ, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [heq] at ht1; exact tendsto_nhds_unique ht1 hsub2

/-- **Normality**: for every measurable `φ : X → ℂ`, `P.borelCalculus φ hφ` is a normal unbounded
operator (`LinearPMap.IsNormal`). -/
theorem isNormal_borelCalculus (P : ProjValMeasure X H) {φ : X → ℂ} (hφ : Measurable φ) :
    (P.borelCalculus φ hφ).IsNormal := by
  have hφs : Measurable (fun x ↦ star (φ x)) := continuous_star.measurable.comp hφ
  refine ⟨P.isClosed_borelCalculus hφ, P.dense_borelCalculus_domain hφ, ?_⟩
  rw [P.adjoint_pcomp_borelCalculus hφ]
  have h1 := P.adjoint_pcomp_borelCalculus hφs
  have h2 : (P.borelCalculus (fun x ↦ star (φ x)) hφs)† = P.borelCalculus φ hφ := by
    rw [P.borelCalculus_adjoint hφs]; congr 1; funext x; exact star_star (φ x)
  rw [h2, ← P.borelCalculus_adjoint hφ] at h1
  rw [h1]; congr 1; funext x; simp

/-- **Self-adjointness**: if `φ : X → ℂ` is real-valued (`∀ x, (φ x).im = 0`), then
`P.borelCalculus φ hφ` is self-adjoint. -/
theorem isSelfAdjoint_borelCalculus_of_im_eq_zero (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (hreal : ∀ x : X, (φ x).im = 0) :
    IsSelfAdjoint (P.borelCalculus φ hφ) := by
  rw [LinearPMap.isSelfAdjoint_def, P.borelCalculus_adjoint hφ]
  congr 1; funext x; simpa using Complex.conj_eq_iff_im.2 (hreal x)

/-- **Intertwining**: if a bounded operator `B : H →L[ℂ] H` commutes with every spectral
projection `P(s)`, then `B` intertwines `P.borelCalculus φ hφ` (`B φ(A) ⊆ φ(A) B`) for every
measurable `φ : X → ℂ`. -/
theorem intertwines_borelCalculus_of_forall_commute_proj (P : ProjValMeasure X H)
    {B : H →L[ℂ] H} (hB : ∀ (s : Set X) (hs : MeasurableSet s), Commute B (P.proj s hs))
    {φ : X → ℂ} (hφ : Measurable φ) :
    (P.borelCalculus φ hφ).Intertwines (P.borelCalculus φ hφ) B := by
  have hB_int : ∀ f : BoundedBorelFunction X, Commute B (P.integral f) :=
    (P.forall_commute_integral_iff B).mpr hB
  have hdiag_le (h : H) : P.diag (B h) ≤ (‖B‖₊ ^ 2 : ℝ≥0) • P.diag h := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hcomm : P.proj s hs (B h) = B (P.proj s hs h) :=
      (congrArg (fun M : H →L[ℂ] H ↦ M h) (hB s hs).eq).symm
    have hreal : (P.diag (B h)).real s ≤ ‖B‖ ^ 2 * (P.diag h).real s := by
      rw [P.diag_real_apply s hs, P.diag_real_apply s hs, hcomm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm B _) 2
    have hcoe : ((‖B‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖B‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_eq_nnNorm, ENNReal.coe_pow]
    rw [← ofReal_measureReal, smul_apply, ENNReal.smul_def, smul_eq_mul, hcoe,
      ← ofReal_measureReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change Integrable (fun x ↦ ‖φ x‖ ^ 2) (P.diag (B (h : H)))
    exact (h.property.smul_measure ENNReal.coe_ne_top).mono_measure (hdiag_le (h : H))
  · have ht1 : Tendsto (fun n : ℕ ↦
          B (P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H))) atTop
        (𝓝 (B (P.borelCalculus φ hφ h))) :=
      (B.continuous.tendsto _).comp (P.tendsto_borelCalculus_apply hφ h)
    have ht2 : Tendsto (fun n : ℕ ↦
          P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (B (h : H))) atTop
        (𝓝 (P.borelCalculus φ hφ ⟨B (h : H),
          (h.property.smul_measure ENNReal.coe_ne_top).mono_measure (hdiag_le (h : H))⟩)) :=
      P.tendsto_borelCalculus_apply hφ ⟨B (h : H), _⟩
    have heq : (fun n : ℕ ↦ B (P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (h : H))) =
        fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate φ hφ (n : ℝ)) (B (h : H)) :=
      funext fun n ↦
        congrArg (fun M : H →L[ℂ] H ↦ M (h : H))
          (hB_int (BoundedBorelFunction.truncate φ hφ (n : ℝ))).eq
    rw [heq] at ht1; exact tendsto_nhds_unique ht1 ht2

end UnboundedBorelCalculus

end TauCeti.ProjValMeasure

/-! ### 3. Spectral Representation via Unbounded Borel Functional Calculus -/

namespace LinearPMap

section SpectralBorelBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectral representation `A = ∫ x dP_A(x)`**: for any self-adjoint operator `A : H →ₗ.[ℂ] H`,
the unbounded Borel functional calculus of `A.realSpectralPVM hA` applied to `x ↦ (x : ℂ)`
recovers `A` identically (both domain and values). -/
theorem realSpectralPVM_borelCalculus_ofReal_eq_self {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (A.realSpectralPVM hA).borelCalculus (fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal.measurable = A := by
  have hdom : ((A.realSpectralPVM hA).borelCalculus (fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal.measurable).domain = A.domain := by
    ext x
    rw [TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff,
      mem_domain_iff_integrable_sq_realSpectralPVM hA]
    simp [Complex.norm_real]
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [TauCeti.ProjValMeasure.inner_borelCalculus_eq_integral _ _ ψ ⟨x, hx1⟩,
    inner_apply_eq_integral_realSpectralPVM hA ⟨x, hx2⟩ ψ]

/-- **Uniqueness of the spectral PVM via `A = ∫ x dP(x)`**: if a Borel PVM `Q` on `ℝ` satisfies
`Q.borelCalculus (fun t ↦ (t : ℂ)) _ = A`, then `Q = A.realSpectralPVM hA`. -/
theorem eq_realSpectralPVM_of_borelCalculus_ofReal {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {Q : TauCeti.ProjValMeasure ℝ H}
    (hQ : Q.borelCalculus (fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable = A) :
    Q = A.realSpectralPVM hA := by
  refine eq_realSpectralPVM_of_inner_apply hA fun x ψ ↦ ?_
  have hxQ : (x : H) ∈ (Q.borelCalculus (fun t : ℝ ↦ (t : ℂ))
      Complex.continuous_ofReal.measurable).domain := by
    rw [hQ]; exact x.property
  have hval : Q.borelCalculus (fun t : ℝ ↦ (t : ℂ)) Complex.continuous_ofReal.measurable
      ⟨(x : H), hxQ⟩ = A x :=
    (LinearPMap.ext_iff.mp hQ).2 (x := (x : H)) (hf := hxQ) (hg := x.property)
  rw [← hval]
  exact Q.inner_borelCalculus_eq_integral Complex.continuous_ofReal.measurable ψ ⟨(x : H), hxQ⟩

/-- **Commutant intertwining for arbitrary Borel functions**: if `B : H →L[ℂ] H` satisfies
`B A ⊆ A B` (`A.Intertwines A B`), then `B φ(A) ⊆ φ(A) B` for every Borel measurable
`φ : ℝ → ℂ`. -/
theorem intertwines_borelCalculus_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B : H →L[ℂ] H} (hB : A.Intertwines A B) {φ : ℝ → ℂ} (hφ : Measurable φ) :
    ((A.realSpectralPVM hA).borelCalculus φ hφ).Intertwines
      ((A.realSpectralPVM hA).borelCalculus φ hφ) B :=
  (A.realSpectralPVM hA).intertwines_borelCalculus_of_forall_commute_proj
    ((intertwines_iff_forall_commute_realSpectralPVM_proj hA B).mp hB) hφ

end SpectralBorelBridge

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private def shiftNilpotentCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 1, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

/-- Non-vacuity witness separating `IsNormal` from `IsSelfAdjoint`: on `EuclideanSpace ℂ (Fin 2)`,
`i • id` is a normal operator that is not self-adjoint. -/
theorem exists_isNormal_not_isSelfAdjoint_euclideanSpace :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ N : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
        N.IsNormal ∧ ¬ IsSelfAdjoint N := by
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := Complex.I • 1
  have hT_star : IsStarNormal T := by
    refine ⟨?_⟩
    simp only [T, Commute, SemiconjBy, star_smul, star_one, mul_smul_comm, mul_one]
    exact smul_comm Complex.I (star Complex.I) _
  refine ⟨inferInstance, (T : _ →ₗ[ℂ] _).toPMap ⊤,
    (isNormal_toPMap_top_iff T).mpr hT_star, fun hsa ↦ ?_⟩
  have hsym := hsa.isFormalAdjoint ⟨WithLp.toLp 2 ![1, 0], trivial⟩ ⟨WithLp.toLp 2 ![1, 0], trivial⟩
  have him := congrArg Complex.im hsym
  simp [T, PiLp.inner_apply, Fin.sum_univ_two] at him
  norm_num at him

/-- Non-tautology witness: on `EuclideanSpace ℂ (Fin 2)`, the nilpotent shift `![v 1, 0]` is closed
and densely defined yet not normal (`¬ N.IsNormal`). -/
theorem exists_not_isNormal_euclideanSpace :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ N : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
        N.IsClosed ∧ Dense (N.domain : Set (EuclideanSpace ℂ (Fin 2))) ∧ ¬ N.IsNormal := by
  let N := shiftNilpotentCLM.toLinearMap.toPMap ⊤
  have hdn_top :
      Dense ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) : Set (EuclideanSpace ℂ (Fin 2))) := by
    simp [dense_univ]
  have hdn : Dense (N.domain : Set (EuclideanSpace ℂ (Fin 2))) := hdn_top
  have hcl : N.IsClosed := by
    have heq : (shiftNilpotentCLM.adjoint.toLinearMap.toPMap ⊤)† = N := by
      rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense
        shiftNilpotentCLM.adjoint hdn_top, ContinuousLinearMap.adjoint_adjoint]
    exact heq ▸ LinearPMap.adjoint_isClosed
      (T := shiftNilpotentCLM.adjoint.toLinearMap.toPMap ⊤) hdn_top
  refine ⟨inferInstance, N, hcl, hdn, fun hnorm ↦ ?_⟩
  have hstar : IsStarNormal shiftNilpotentCLM :=
    (isNormal_toPMap_top_iff shiftNilpotentCLM).mp hnorm
  have hcomm := hstar.star_comm_self.eq
  rw [ContinuousLinearMap.star_eq_adjoint] at hcomm
  let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heq := congrArg (fun M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    ⟪e0, M e0⟫_ℂ) hcomm
  simp only [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right] at heq
  have h1 : shiftNilpotentCLM e0 = 0 := by ext i; fin_cases i <;> simp [shiftNilpotentCLM, e0]
  have h2 : shiftNilpotentCLM.adjoint e0 = WithLp.toLp 2 ![0, 1] := by
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [shiftNilpotentCLM, e0, PiLp.inner_apply, Fin.sum_univ_two]
  rw [h1, inner_zero_right, h2] at heq
  have hshift : shiftNilpotentCLM (WithLp.toLp 2 ![0, 1]) = e0 := by
    ext i; fin_cases i <;> simp [shiftNilpotentCLM, e0]
  rw [hshift] at heq
  have h0 : e0 = 0 := inner_self_eq_zero.mp heq.symm
  simpa [e0] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0

end Witnesses

end LinearPMap
