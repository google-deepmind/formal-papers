/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Curl--$\varepsilon$-Div Hilbert Graph Space, Compactness Extraction, and Sharpness

This module constructs the closed complex Hilbert curl--$\varepsilon$-div graph space
$\mathbf{X}_N(\Omega, \varepsilon)$ on bounded subsets $\Omega \subset \mathbb{R}^3$ with
bounded real permittivity $\varepsilon \in L^\infty(\Omega)$, together with its compactly
supported test-field formulation `curlEpsDivH0CompactSubmodule` valid on arbitrary (possibly
unbounded) subsets $\Omega \subseteq \mathbb{R}^3$. It establishes the continuous
$L^2$-multiplication and field-projection operators, sequential $L^2(\Omega)$ compactness
extraction from `IsCompactOperator (curlEpsDivToL2CLM hbdd hε)`, the gradient zero-curl identity
and divergence-free Maxwell gauge consequence, and genuine sharpness counterexamples for both
unbounded domains ($\mathbb{R}^3_+$ with $\varepsilon \equiv c$) and degenerate permittivity
($\varepsilon \equiv 0$ on nonempty open bounded domains).

## Main definitions

* `CurlEpsDivAmbient`: ambient $\ell^2$ graph triple space
  $(L^2(\Omega; \mathbb{C}^3)^2) \oplus_2 L^2(\Omega; \mathbb{C})$.
* `epsMulL2CLM`: continuous $\mathbb{C}$-linear multiplication operator $u \mapsto \varepsilon u$ on
  $L^2(\Omega; \mathbb{C}^3)$.
* `curlEpsDivH0Submodule`, `curlEpsDivToL2CLM`: norm-closed complete Hilbert curl--$\varepsilon$-div
  graph submodule on bounded $\Omega$ and its continuous field projection.
* `MemH0CurlCompactOn`, `curlEpsDivH0CompactSubmodule`, `curlEpsDivCompactToL2CLM`:
  arbitrary-domain curl--$\varepsilon$-div graph submodule using compactly supported smooth vector
  test fields $\Phi \in C_c^\infty(\mathbb{R}^3; \mathbb{C}^3)$ and its continuous field
  projection.

## Main results

* `isClosed_curlEpsDivH0Submodule`, `isClosed_curlEpsDivH0CompactSubmodule`: norm-closedness and
  Hilbert completeness of both graph submodules.
* `memH0CurlOn_iff_memH0CurlCompactOn`: equivalence of `MemH0CurlOn` and `MemH0CurlCompactOn` on
  bounded subsets $\Omega \subset \mathbb{R}^3$.
* `exists_subseq_l2_tendsto`: sequential $L^2(\Omega; \mathbb{C}^3)$ compactness extraction from
  compactness of `curlEpsDivToL2CLM`.
* `not_isCompactOperator_curlEpsDivCompactToL2CLM_upperHalfSpace_const` and
  `not_isCompactOperator_curlEpsDivCompactToL2CLM_upperHalfSpace`: sharpness counterexamples under
  standard Lean axioms showing failure of compactness on the unbounded upper half-space
  $\mathbb{R}^3_+$ for constant permittivity (including $\varepsilon \equiv 1$), via translated
  smooth compactly supported gradient bumps.
* `memH0CurlOn_classicalGradScalar3C`, `hasWeakEpsDivOn_zero_of_curl_curl_eq`: gradient zero-curl
  identity and weak $\mathrm{div}(\varepsilon E) = 0$ gauge consequence.
* `not_isCompactOperator_curlEpsDivToL2CLM_zero_eps` and
  `not_isCompactOperator_curlEpsDivToL2CLM_zero_eps_ball`: sharpness counterexamples under standard
  Lean axioms for degenerate permittivity $\varepsilon \equiv 0$ on nonempty open bounded domains.

## References

* C. Weber, *A local compactness theorem for Maxwell's equations*, Math. Methods Appl. Sci.
  **2** (1980), no. 1, 12--25 (DOI: `10.1002/mma.1670020103`).
* R. Picard, *An elementary proof for a compact imbedding result in generalized electromagnetic
  theory*, Math. Z. **187** (1984), no. 2, 151--164 (DOI: `10.1007/bf01161700`).
* M. Sh. Birman and M. Z. Solomyak, *$L^2$-theory of the Maxwell operator in arbitrary domains*,
  Russian Math. Surveys **42** (1987), no. 6, 75--96 (DOI: `10.1070/rm1987v042n06abeh001505`).
* R. Leis, *Initial Boundary Value Problems in Mathematical Physics*, Vieweg+Teubner, 1986
  (DOI: `10.1007/978-3-663-10649-4`).
* J.-C. Nédélec, *Acoustic and Electromagnetic Equations*, Springer, 2001
  (DOI: `10.1007/978-1-4757-4393-7`).
-/

public section

namespace PaperLib.Analysis.LipschitzMaxwellRegularity

open _root_.MeasureTheory

section CurlEpsDivOperatorsAndSubmodule

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

/-- Ambient $\ell^2$ graph triple space
$L^2(\Omega; \mathbb{C}^3)^2 \oplus_2 L^2(\Omega; \mathbb{C})$ carrying
$(u, \nabla \times u, \mathrm{div}(\varepsilon u))$. -/
abbrev CurlEpsDivAmbient (Ω : Set Euclid3) : Type :=
  WithLp 2 (HCurlGraphAmbient Ω × Lp ℂ 2 (volume.restrict Ω))

/-- Pointwise multiplication by $\varepsilon \in L^\infty(\Omega)$ preserves $L^2(\Omega;
\mathbb{C}^3)$ membership. -/
lemma memLp_eps_smul {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict Ω)) :
    MemLp ((fun x ↦ (ε x : ℂ)) • u) 2 (volume.restrict Ω) :=
  hε.smul hu (p := ∞) (q := 2) (r := 2)

private lemma memLp_contDiff_on_bounded {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) :
    MemLp Φ 2 (volume.restrict Ω) ∧ MemLp (classicalCurlVec3C Φ) 2 (volume.restrict Ω) :=
  ⟨memLp_two_of_continuous_on_bounded hbdd hΦ.continuous,
    memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous⟩

private lemma hasCompactSupport_classicalCurlVec3C {Φ : Euclid3 → Vec3C}
    (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (classicalCurlVec3C Φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hΦ.isCompact fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  apply hx
  have hΦ0 : Φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hcz (i j : Fin 3) : partialDerivComplex i (fun y ↦ Φ y j) x = 0 := by
    have hj0 : (fun y ↦ Φ y j) =ᶠ[𝓝 x] 0 := hΦ0.mono fun y hy ↦ by simp [hy]
    change fderiv ℝ (fun y ↦ Φ y j) x (EuclideanSpace.single i 1) = 0
    rw [hj0.fderiv_eq]; simp
  ext j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
    classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two, hcz, sub_self]

private lemma memLp_contDiff_of_hasCompactSupport {Ω : Set Euclid3} {Φ : Euclid3 → Vec3C}
    (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    MemLp Φ 2 (volume.restrict Ω) ∧ MemLp (classicalCurlVec3C Φ) 2 (volume.restrict Ω) :=
  ⟨(hΦ_cd.continuous.memLp_of_hasCompactSupport hΦ_cs).restrict Ω,
    ((contDiff_classicalCurlVec3C hΦ_cd).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_classicalCurlVec3C hΦ_cs)).restrict Ω⟩

private lemma l2_inner_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure Euclid3} (f : Lp E 2 μ) {g : Euclid3 → E} (hg : MemLp g 2 μ) :
    ⟪f, hg.toLp g⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private lemma integral_conj_mul_eq_L2_inner {Ω : Set Euclid3} (w : Lp ℂ 2 (volume.restrict Ω))
    {ψ : Euclid3 → ℂ} (hmψ : MemLp ψ 2 (volume.restrict Ω)) :
    ∫ x in Ω, star (w x) * ψ x = ⟪w, hmψ.toLp ψ⟫_ℂ := by
  rw [l2_inner_toLp w hmψ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Continuous $\mathbb{C}$-linear multiplication operator $u \mapsto \varepsilon u$ on
$L^2(\Omega; \mathbb{C}^3)$ for $\varepsilon \in L^\infty(\Omega; \mathbb{R})$. -/
@[expose] noncomputable def epsMulL2CLM {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    Lp Vec3C 2 (volume.restrict Ω) →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_eps_smul hε (Lp.memLp u)).toLp _
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(memLp_eps_smul hε (Lp.memLp (u + v))).coeFn_toLp,
          Lp.coeFn_add ((memLp_eps_smul hε (Lp.memLp u)).toLp _)
            ((memLp_eps_smul hε (Lp.memLp v)).toLp _),
          (memLp_eps_smul hε (Lp.memLp u)).coeFn_toLp,
          (memLp_eps_smul hε (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        change (ε x : ℂ) • (u + v) x = (ε x : ℂ) • u x + (ε x : ℂ) • v x
        rw [h5, Pi.add_apply, smul_add]
      map_smul' := fun c u ↦ by
        ext1
        filter_upwards [(memLp_eps_smul hε (Lp.memLp (c • u))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_eps_smul hε (Lp.memLp u)).toLp _),
          (memLp_eps_smul hε (Lp.memLp u)).coeFn_toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        change (ε x : ℂ) • (c • u) x = c • ((ε x : ℂ) • u x)
        rw [h4, Pi.smul_apply, smul_comm] }
    (eLpNorm (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)).toReal
    (fun u ↦ by
      change ‖(memLp_eps_smul hε (Lp.memLp u)).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top hε.eLpNorm_lt_top.ne (Lp.memLp u).eLpNorm_lt_top.ne)
        (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hε.aestronglyMeasurable))

/-- Function-level unfolding of `epsMulL2CLM`. -/
lemma epsMulL2CLM_def {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (epsMulL2CLM hε : Lp Vec3C 2 (volume.restrict Ω) → Lp Vec3C 2 (volume.restrict Ω)) =
      fun u ↦ (memLp_eps_smul hε (Lp.memLp u)).toLp _ := rfl

/-- Pointwise evaluation of `epsMulL2CLM`. -/
@[simp, grind =] lemma epsMulL2CLM_apply {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (u : Lp Vec3C 2 (volume.restrict Ω)) :
    epsMulL2CLM hε u = (memLp_eps_smul hε (Lp.memLp u)).toLp _ := rfl

/-- Operator norm bound $\|M_\varepsilon\| \le \|\varepsilon\|_{L^\infty(\Omega)}$ for
`epsMulL2CLM`. -/
theorem norm_epsMulL2CLM_le {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    ‖epsMulL2CLM hε‖ ≤ (eLpNorm (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

private lemma eq_L2_inner_eps_smul {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (u : Lp Vec3C 2 (volume.restrict Ω)) {Ψ : Euclid3 → Vec3C}
    (hΨ : MemLp Ψ 2 (volume.restrict Ω)) :
    ∫ x in Ω, ⟪(ε x : ℂ) • u x, Ψ x⟫_ℂ = ⟪epsMulL2CLM hε u, hΨ.toLp Ψ⟫_ℂ := by
  rw [epsMulL2CLM_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_eps_smul hε (Lp.memLp u)).coeFn_toLp, hΨ.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  rfl

/-- The $\mathbb{C}$-linear curl--$\varepsilon$-div Hilbert graph submodule
$\mathbf{X}_N(\Omega, \varepsilon) \subseteq \mathrm{CurlEpsDivAmbient}\,\Omega$ consisting of
triples $(u, w, g)$ satisfying `MemH0CurlOn Ω u w` and `HasWeakEpsDivOn Ω ε u g` on a bounded
subset $\Omega \subset \mathbb{R}^3$. -/
@[expose] noncomputable def curlEpsDivH0Submodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    Submodule ℂ (CurlEpsDivAmbient Ω) where
  carrier := {T | MemH0CurlOn Ω (T.ofLp.1 0) (T.ofLp.1 1) ∧
    HasWeakEpsDivOn Ω ε (T.ofLp.1 0) T.ofLp.2}
  zero_mem' := by
    have h0_u : MemLp ((0 : CurlEpsDivAmbient Ω).ofLp.1 0) 2 (volume.restrict Ω) := Lp.memLp _
    have h0_w : MemLp ((0 : CurlEpsDivAmbient Ω).ofLp.1 1) 2 (volume.restrict Ω) := Lp.memLp _
    refine ⟨⟨h0_u, h0_w, fun Φ hΦ ↦ ?_⟩,
      ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_eps_smul hε h0_u).locallyIntegrable one_le_two),
       locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ ?_⟩⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded hbdd hΦ
      rw [← l2_inner_toLp _ hmc, ← l2_inner_toLp _ hmΦ]; simp
    · have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
      have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
      rw [eq_L2_inner_eps_smul hε _ hmg, integral_conj_mul_eq_L2_inner _ hmψ]
      change ⟪epsMulL2CLM hε 0, _⟫_ℂ = -⟪(0 : Lp ℂ 2 (volume.restrict Ω)), _⟫_ℂ
      rw [(epsMulL2CLM hε).map_zero, inner_zero_left, inner_zero_left, neg_zero]
  add_mem' {P Q} hP hQ := by
    have hPQ_u : MemLp (((P + Q).ofLp.1) 0) 2 (volume.restrict Ω) := Lp.memLp _
    have hPQ_w : MemLp (((P + Q).ofLp.1) 1) 2 (volume.restrict Ω) := Lp.memLp _
    refine ⟨⟨hPQ_u, hPQ_w, fun Φ hΦ ↦ ?_⟩,
      ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_eps_smul hε hPQ_u).locallyIntegrable one_le_two),
       locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ ?_⟩⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded hbdd hΦ
      have h1 := hP.1.2.2 Φ hΦ
      have h2 := hQ.1.2.2 Φ hΦ
      rw [← l2_inner_toLp _ hmc, ← l2_inner_toLp _ hmΦ] at h1 h2 ⊢
      change ⟪P.ofLp.1 0 + Q.ofLp.1 0, _⟫_ℂ = ⟪P.ofLp.1 1 + Q.ofLp.1 1, _⟫_ℂ
      rw [inner_add_left, inner_add_left, h1, h2]
    · have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
      have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
      have h1 := hP.2.2.2 ψ hψ
      have h2 := hQ.2.2.2 ψ hψ
      rw [eq_L2_inner_eps_smul hε _ hmg, integral_conj_mul_eq_L2_inner _ hmψ] at h1 h2 ⊢
      change ⟪epsMulL2CLM hε (P.ofLp.1 0 + Q.ofLp.1 0), _⟫_ℂ = -⟪P.ofLp.2 + Q.ofLp.2, _⟫_ℂ
      rw [map_add, inner_add_left, inner_add_left, h1, h2, neg_add]
  smul_mem' c {P} hP := by
    have hcP_u : MemLp (((c • P).ofLp.1) 0) 2 (volume.restrict Ω) := Lp.memLp _
    have hcP_w : MemLp (((c • P).ofLp.1) 1) 2 (volume.restrict Ω) := Lp.memLp _
    refine ⟨⟨hcP_u, hcP_w, fun Φ hΦ ↦ ?_⟩,
      ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_eps_smul hε hcP_u).locallyIntegrable one_le_two),
       locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ ?_⟩⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded hbdd hΦ
      have h1 := hP.1.2.2 Φ hΦ
      rw [← l2_inner_toLp _ hmc, ← l2_inner_toLp _ hmΦ] at h1 ⊢
      change ⟪c • P.ofLp.1 0, _⟫_ℂ = ⟪c • P.ofLp.1 1, _⟫_ℂ
      rw [inner_smul_left, inner_smul_left, h1]
    · have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
      have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
      have h1 := hP.2.2.2 ψ hψ
      rw [eq_L2_inner_eps_smul hε _ hmg, integral_conj_mul_eq_L2_inner _ hmψ] at h1 ⊢
      change ⟪epsMulL2CLM hε (c • P.ofLp.1 0), _⟫_ℂ = -⟪c • P.ofLp.2, _⟫_ℂ
      rw [map_smul, inner_smul_left, inner_smul_left, h1, mul_neg]

/-- Underlying carrier set of `curlEpsDivH0Submodule`. -/
lemma curlEpsDivH0Submodule_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (curlEpsDivH0Submodule hbdd hε : Set (CurlEpsDivAmbient Ω)) =
      {T | MemH0CurlOn Ω (T.ofLp.1 0) (T.ofLp.1 1) ∧
        HasWeakEpsDivOn Ω ε (T.ofLp.1 0) T.ofLp.2} := rfl

/-- Membership characterization for `curlEpsDivH0Submodule`. -/
@[grind =] lemma mem_curlEpsDivH0Submodule_iff {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {ε : Euclid3 → ℝ}
    {hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)} {T : CurlEpsDivAmbient Ω} :
    T ∈ curlEpsDivH0Submodule hbdd hε ↔
      MemH0CurlOn Ω (T.ofLp.1 0) (T.ofLp.1 1) ∧
        HasWeakEpsDivOn Ω ε (T.ofLp.1 0) T.ofLp.2 := Iff.rfl

/-- Homogeneous tangential-trace weak curl condition $\mathbf{H}_0(\mathrm{curl}, \Omega)$
tested against compactly supported smooth global vector fields
$\Phi \in C_c^\infty(\mathbb{R}^3; \mathbb{C}^3)$, well-defined on arbitrary (possibly unbounded)
subsets $\Omega \subseteq \mathbb{R}^3$. -/
@[expose] def MemH0CurlCompactOn (Ω : Set Euclid3) (u w : Euclid3 → Vec3C) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  MemLp w 2 (volume.restrict Ω) ∧
  ∀ Φ : Euclid3 → Vec3C, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ

/-- Unfolding characterization of `MemH0CurlCompactOn`. -/
lemma memH0CurlCompactOn_iff {Ω : Set Euclid3} {u w : Euclid3 → Vec3C} :
    MemH0CurlCompactOn Ω u w ↔
      MemLp u 2 (volume.restrict Ω) ∧
      MemLp w 2 (volume.restrict Ω) ∧
      ∀ Φ : Euclid3 → Vec3C, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ := Iff.rfl

/-- `MemH0CurlOn` implies `MemH0CurlCompactOn` on any subset $\Omega \subseteq \mathbb{R}^3$. -/
lemma memH0CurlCompactOn_of_memH0CurlOn {Ω : Set Euclid3} {u w : Euclid3 → Vec3C}
    (h : MemH0CurlOn Ω u w) : MemH0CurlCompactOn Ω u w :=
  ⟨h.1, h.2.1, fun Φ hΦ _ ↦ h.2.2 Φ hΦ⟩

/-- On any bounded subset $\Omega \subset \mathbb{R}^3$, `MemH0CurlOn Ω u w` is equivalent to the
compactly supported test-field formulation `MemH0CurlCompactOn Ω u w`. -/
theorem memH0CurlOn_iff_memH0CurlCompactOn {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {u w : Euclid3 → Vec3C} :
    MemH0CurlOn Ω u w ↔ MemH0CurlCompactOn Ω u w := by
  refine ⟨memH0CurlCompactOn_of_memH0CurlOn, fun ⟨hu, hw, hcomp⟩ ↦ ⟨hu, hw, fun Φ hΦ ↦ ?_⟩⟩
  obtain ⟨R, hΩ_sub⟩ := hbdd.subset_closedBall (0 : Euclid3)
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by positivity
  let b : ContDiffBump (0 : Euclid3) := ⟨r, r + 1, hr, by linarith⟩
  let Φ_c : Euclid3 → Vec3C := fun x ↦ b x • Φ x
  have hΦ_cd : ContDiff ℝ ∞ Φ_c := b.contDiff.smul hΦ
  have hΦ_cs : HasCompactSupport Φ_c := by
    refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact
      fun x hx ↦ subset_closure ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [Φ_c, h0])
  have hΩ_ball : Ω ⊆ ball (0 : Euclid3) r := fun x hx ↦
    closedBall_subset_ball (by dsimp [r]; linarith [le_max_left R 0]) (hΩ_sub hx)
  have hae_ball : ∀ᵐ x ∂volume.restrict Ω, x ∈ ball (0 : Euclid3) r :=
    ae_restrict_of_ae_restrict_of_subset hΩ_ball (ae_restrict_mem isOpen_ball.measurableSet)
  have h_eq : ∀ x ∈ ball (0 : Euclid3) r,
      Φ_c x = Φ x ∧ classicalCurlVec3C Φ_c x = classicalCurlVec3C Φ x := by
    intro x hx_ball
    have h_ev : Φ_c =ᶠ[𝓝 x] Φ := by
      filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy
      have hy_cb : y ∈ closedBall (0 : Euclid3) b.rIn := ball_subset_closedBall hy
      simp [Φ_c, b.one_of_mem_closedBall hy_cb]
    refine ⟨h_ev.eq_of_nhds, ?_⟩
    have hpd (i j : Fin 3) :
        partialDerivComplex i (fun y ↦ Φ_c y j) x = partialDerivComplex i (fun y ↦ Φ y j) x := by
      have hj : (fun y ↦ Φ_c y j) =ᶠ[𝓝 x] fun y ↦ Φ y j := h_ev.mono fun y hy ↦ by simp [hy]
      change fderiv ℝ (fun y ↦ Φ_c y j) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ Φ y j) x (EuclideanSpace.single i 1)
      rw [hj.fderiv_eq]
    ext j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hpd]
  have hl : ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ =
      ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ_c x⟫_ℂ :=
    integral_congr_ae (hae_ball.mono fun x hx ↦ congrArg (⟪u x, ·⟫_ℂ) (h_eq x hx).2.symm)
  have hr_int : ∫ x in Ω, ⟪w x, Φ x⟫_ℂ = ∫ x in Ω, ⟪w x, Φ_c x⟫_ℂ :=
    integral_congr_ae (hae_ball.mono fun x hx ↦ congrArg (⟪w x, ·⟫_ℂ) (h_eq x hx).1.symm)
  rw [hl, hr_int]
  exact hcomp Φ_c hΦ_cd hΦ_cs

/-- The $\mathbb{C}$-linear curl--$\varepsilon$-div Hilbert graph submodule
$\mathbf{X}_{N,c}(\Omega, \varepsilon) \subseteq \mathrm{CurlEpsDivAmbient}\,\Omega$ on an
arbitrary (possibly unbounded) subset $\Omega \subseteq \mathbb{R}^3$, using compactly
supported smooth test fields $\Phi \in C_c^\infty(\mathbb{R}^3; \mathbb{C}^3)$. -/
@[expose] noncomputable def curlEpsDivH0CompactSubmodule {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    Submodule ℂ (CurlEpsDivAmbient Ω) where
  carrier := {T | MemH0CurlCompactOn Ω (T.ofLp.1 0) (T.ofLp.1 1) ∧
    HasWeakEpsDivOn Ω ε (T.ofLp.1 0) T.ofLp.2}
  zero_mem' := by
    have h0_u : MemLp ((0 : CurlEpsDivAmbient Ω).ofLp.1 0) 2 (volume.restrict Ω) := Lp.memLp _
    have h0_w : MemLp ((0 : CurlEpsDivAmbient Ω).ofLp.1 1) 2 (volume.restrict Ω) := Lp.memLp _
    refine ⟨⟨h0_u, h0_w, fun Φ hΦ hΦ_cs ↦ ?_⟩,
      ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_eps_smul hε h0_u).locallyIntegrable one_le_two),
       locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ ?_⟩⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_of_hasCompactSupport hΦ hΦ_cs
      rw [← l2_inner_toLp _ hmc, ← l2_inner_toLp _ hmΦ]; simp
    · have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
      have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
      rw [eq_L2_inner_eps_smul hε _ hmg, integral_conj_mul_eq_L2_inner _ hmψ]
      change ⟪epsMulL2CLM hε 0, _⟫_ℂ = -⟪(0 : Lp ℂ 2 (volume.restrict Ω)), _⟫_ℂ
      rw [(epsMulL2CLM hε).map_zero, inner_zero_left, inner_zero_left, neg_zero]
  add_mem' {P Q} hP hQ := by
    have hPQ_u : MemLp (((P + Q).ofLp.1) 0) 2 (volume.restrict Ω) := Lp.memLp _
    have hPQ_w : MemLp (((P + Q).ofLp.1) 1) 2 (volume.restrict Ω) := Lp.memLp _
    refine ⟨⟨hPQ_u, hPQ_w, fun Φ hΦ hΦ_cs ↦ ?_⟩,
      ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_eps_smul hε hPQ_u).locallyIntegrable one_le_two),
       locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ ?_⟩⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_of_hasCompactSupport hΦ hΦ_cs
      have h1 := hP.1.2.2 Φ hΦ hΦ_cs
      have h2 := hQ.1.2.2 Φ hΦ hΦ_cs
      rw [← l2_inner_toLp _ hmc, ← l2_inner_toLp _ hmΦ] at h1 h2 ⊢
      change ⟪P.ofLp.1 0 + Q.ofLp.1 0, _⟫_ℂ = ⟪P.ofLp.1 1 + Q.ofLp.1 1, _⟫_ℂ
      rw [inner_add_left, inner_add_left, h1, h2]
    · have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
      have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
      have h1 := hP.2.2.2 ψ hψ
      have h2 := hQ.2.2.2 ψ hψ
      rw [eq_L2_inner_eps_smul hε _ hmg, integral_conj_mul_eq_L2_inner _ hmψ] at h1 h2 ⊢
      change ⟪epsMulL2CLM hε (P.ofLp.1 0 + Q.ofLp.1 0), _⟫_ℂ = -⟪P.ofLp.2 + Q.ofLp.2, _⟫_ℂ
      rw [map_add, inner_add_left, inner_add_left, h1, h2, neg_add]
  smul_mem' c {P} hP := by
    have hcP_u : MemLp (((c • P).ofLp.1) 0) 2 (volume.restrict Ω) := Lp.memLp _
    have hcP_w : MemLp (((c • P).ofLp.1) 1) 2 (volume.restrict Ω) := Lp.memLp _
    refine ⟨⟨hcP_u, hcP_w, fun Φ hΦ hΦ_cs ↦ ?_⟩,
      ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_eps_smul hε hcP_u).locallyIntegrable one_le_two),
       locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ ?_⟩⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_of_hasCompactSupport hΦ hΦ_cs
      have h1 := hP.1.2.2 Φ hΦ hΦ_cs
      rw [← l2_inner_toLp _ hmc, ← l2_inner_toLp _ hmΦ] at h1 ⊢
      change ⟪c • P.ofLp.1 0, _⟫_ℂ = ⟪c • P.ofLp.1 1, _⟫_ℂ
      rw [inner_smul_left, inner_smul_left, h1]
    · have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
      have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
      have h1 := hP.2.2.2 ψ hψ
      rw [eq_L2_inner_eps_smul hε _ hmg, integral_conj_mul_eq_L2_inner _ hmψ] at h1 ⊢
      change ⟪epsMulL2CLM hε (c • P.ofLp.1 0), _⟫_ℂ = -⟪c • P.ofLp.2, _⟫_ℂ
      rw [map_smul, inner_smul_left, inner_smul_left, h1, mul_neg]

/-- Underlying carrier set of `curlEpsDivH0CompactSubmodule`. -/
lemma curlEpsDivH0CompactSubmodule_def {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (curlEpsDivH0CompactSubmodule hε : Set (CurlEpsDivAmbient Ω)) =
      {T | MemH0CurlCompactOn Ω (T.ofLp.1 0) (T.ofLp.1 1) ∧
        HasWeakEpsDivOn Ω ε (T.ofLp.1 0) T.ofLp.2} := rfl

/-- Membership characterization for `curlEpsDivH0CompactSubmodule`. -/
lemma mem_curlEpsDivH0CompactSubmodule_iff {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    {hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)} {T : CurlEpsDivAmbient Ω} :
    T ∈ curlEpsDivH0CompactSubmodule hε ↔
      MemH0CurlCompactOn Ω (T.ofLp.1 0) (T.ofLp.1 1) ∧
        HasWeakEpsDivOn Ω ε (T.ofLp.1 0) T.ofLp.2 := Iff.rfl

/-- On any bounded subset $\Omega \subset \mathbb{R}^3$, `curlEpsDivH0Submodule` coincides with
`curlEpsDivH0CompactSubmodule`. -/
theorem curlEpsDivH0Submodule_eq_compact {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    curlEpsDivH0Submodule hbdd hε = curlEpsDivH0CompactSubmodule hε := by
  ext T
  simp only [mem_curlEpsDivH0Submodule_iff, mem_curlEpsDivH0CompactSubmodule_iff,
    memH0CurlOn_iff_memH0CurlCompactOn hbdd]

end CurlEpsDivOperatorsAndSubmodule

section CurlEpsDivClosednessAndWeberPicard

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace

/-- Norm-closedness of `curlEpsDivH0Submodule` in `CurlEpsDivAmbient Ω`. -/
theorem isClosed_curlEpsDivH0Submodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    IsClosed (curlEpsDivH0Submodule hbdd hε : Set (CurlEpsDivAmbient Ω)) := by
  have heq : (curlEpsDivH0Submodule hbdd hε : Set (CurlEpsDivAmbient Ω)) =
      (⋂ Φ : {Φ : Euclid3 → Vec3C // ContDiff ℝ ∞ Φ},
        {T : CurlEpsDivAmbient Ω |
          ∫ x in Ω, ⟪(T.ofLp.1 0) x, classicalCurlVec3C Φ.val x⟫_ℂ =
            ∫ x in Ω, ⟪(T.ofLp.1 1) x, Φ.val x⟫_ℂ}) ∩
      (⋂ ψ : {ψ : Euclid3 → ℂ // IsSmoothCompactComplexTestOn Ω ψ},
        {T : CurlEpsDivAmbient Ω |
          ∫ x in Ω, ⟪(ε x : ℂ) • (T.ofLp.1 0) x, classicalGradScalar3C ψ.val x⟫_ℂ =
            -∫ x in Ω, star (T.ofLp.2 x) * ψ.val x}) := by
    ext T
    simp only [SetLike.mem_coe, mem_curlEpsDivH0Submodule_iff, mem_inter_iff, mem_iInter,
      mem_ofPred_eq, memH0CurlOn_iff, hasWeakEpsDivOn_iff]
    exact ⟨fun ⟨hc, hd⟩ ↦ ⟨fun Φ ↦ hc.2.2 Φ.val Φ.property, fun ψ ↦ hd.2.2 ψ.val ψ.property⟩,
      fun ⟨hc, hd⟩ ↦ ⟨⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ hc ⟨Φ, hΦ⟩⟩,
        ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
          ((memLp_eps_smul hε (Lp.memLp (T.ofLp.1 0))).locallyIntegrable one_le_two),
         locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ hd ⟨ψ, hψ⟩⟩⟩⟩
  rw [heq]
  have hc_fst : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
      (Lp ℂ 2 (volume.restrict Ω))).continuous.fst
  have hc_snd : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
      (Lp ℂ 2 (volume.restrict Ω))).continuous.snd
  have hc_u : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp hc_fst
  have hc_w : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.1 1) :=
    (PiLp.continuous_apply 2 _ 1).comp hc_fst
  refine IsClosed.inter (isClosed_iInter fun Φ ↦ ?_) (isClosed_iInter fun ψ ↦ ?_)
  · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded hbdd Φ.property
    have h1 : (fun T : CurlEpsDivAmbient Ω ↦
        ∫ x in Ω, ⟪(T.ofLp.1 0) x, classicalCurlVec3C Φ.val x⟫_ℂ) =
        fun T ↦ ⟪T.ofLp.1 0, hmc.toLp _⟫_ℂ := funext fun T ↦ (l2_inner_toLp (T.ofLp.1 0) hmc).symm
    have h2 : (fun T : CurlEpsDivAmbient Ω ↦ ∫ x in Ω, ⟪(T.ofLp.1 1) x, Φ.val x⟫_ℂ) =
        fun T ↦ ⟪T.ofLp.1 1, hmΦ.toLp _⟫_ℂ := funext fun T ↦ (l2_inner_toLp (T.ofLp.1 1) hmΦ).symm
    change IsClosed {T : CurlEpsDivAmbient Ω |
      (fun T : CurlEpsDivAmbient Ω ↦ ∫ x in Ω, ⟪(T.ofLp.1 0) x, classicalCurlVec3C Φ.val x⟫_ℂ) T =
      (fun T : CurlEpsDivAmbient Ω ↦ ∫ x in Ω, ⟪(T.ofLp.1 1) x, Φ.val x⟫_ℂ) T}
    rw [h1, h2]
    exact isClosed_eq (hc_u.inner continuous_const) (hc_w.inner continuous_const)
  · have hmψ := memLp_of_isSmoothCompactComplexTestOn ψ.property
    have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn ψ.property
    have h1 : (fun T : CurlEpsDivAmbient Ω ↦
        ∫ x in Ω, ⟪(ε x : ℂ) • (T.ofLp.1 0) x, classicalGradScalar3C ψ.val x⟫_ℂ) =
        fun T ↦ ⟪epsMulL2CLM hε (T.ofLp.1 0), hmg.toLp _⟫_ℂ :=
      funext fun T ↦ eq_L2_inner_eps_smul hε (T.ofLp.1 0) hmg
    have h2 : (fun T : CurlEpsDivAmbient Ω ↦ -∫ x in Ω, star (T.ofLp.2 x) * ψ.val x) =
        fun T ↦ -⟪T.ofLp.2, hmψ.toLp ψ.val⟫_ℂ :=
      funext fun T ↦ congrArg Neg.neg (integral_conj_mul_eq_L2_inner T.ofLp.2 hmψ)
    change IsClosed {T : CurlEpsDivAmbient Ω |
      (fun T : CurlEpsDivAmbient Ω ↦
        ∫ x in Ω, ⟪(ε x : ℂ) • (T.ofLp.1 0) x, classicalGradScalar3C ψ.val x⟫_ℂ) T =
      (fun T : CurlEpsDivAmbient Ω ↦ -∫ x in Ω, star (T.ofLp.2 x) * ψ.val x) T}
    rw [h1, h2]
    exact isClosed_eq (((epsMulL2CLM hε).continuous.comp hc_u).inner continuous_const)
      ((hc_snd.inner continuous_const).neg)

/-- Hilbert completeness of the curl--$\varepsilon$-div graph space `curlEpsDivH0Submodule`. -/
instance instCompleteSpaceCurlEpsDivH0Submodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    CompleteSpace (curlEpsDivH0Submodule hbdd hε) :=
  (isClosed_curlEpsDivH0Submodule hbdd hε).completeSpace_coe

/-- Continuous $\mathbb{C}$-linear field projection mapping
$(u, w, g) \in \mathbf{X}_N(\Omega, \varepsilon)$ to $u \in L^2(\Omega; \mathbb{C}^3)$. -/
@[expose] noncomputable def curlEpsDivToL2CLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    curlEpsDivH0Submodule hbdd hε →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  ((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ Lp Vec3C 2 (volume.restrict Ω)) 0).comp
    ((ContinuousLinearMap.fst ℂ (HCurlGraphAmbient Ω) (Lp ℂ 2 (volume.restrict Ω))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
        (Lp ℂ 2 (volume.restrict Ω))).toContinuousLinearMap)).comp
    (curlEpsDivH0Submodule hbdd hε).subtypeL

/-- Function-level unfolding of `curlEpsDivToL2CLM`. -/
lemma curlEpsDivToL2CLM_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (curlEpsDivToL2CLM hbdd hε :
        curlEpsDivH0Submodule hbdd hε → Lp Vec3C 2 (volume.restrict Ω)) =
      fun T ↦ T.val.ofLp.1 0 := rfl

/-- Pointwise evaluation of `curlEpsDivToL2CLM`. -/
@[simp, grind =] lemma curlEpsDivToL2CLM_apply {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (T : curlEpsDivH0Submodule hbdd hε) :
    curlEpsDivToL2CLM hbdd hε T = T.val.ofLp.1 0 := rfl

/-- Norm-closedness of `curlEpsDivH0CompactSubmodule` in `CurlEpsDivAmbient Ω` on any subset
$\Omega \subseteq \mathbb{R}^3$. -/
theorem isClosed_curlEpsDivH0CompactSubmodule {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    IsClosed (curlEpsDivH0CompactSubmodule hε : Set (CurlEpsDivAmbient Ω)) := by
  have heq : (curlEpsDivH0CompactSubmodule hε : Set (CurlEpsDivAmbient Ω)) =
      (⋂ Φ : {Φ : Euclid3 → Vec3C // ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ},
        {T : CurlEpsDivAmbient Ω |
          ∫ x in Ω, ⟪(T.ofLp.1 0) x, classicalCurlVec3C Φ.val x⟫_ℂ =
            ∫ x in Ω, ⟪(T.ofLp.1 1) x, Φ.val x⟫_ℂ}) ∩
      (⋂ ψ : {ψ : Euclid3 → ℂ // IsSmoothCompactComplexTestOn Ω ψ},
        {T : CurlEpsDivAmbient Ω |
          ∫ x in Ω, ⟪(ε x : ℂ) • (T.ofLp.1 0) x, classicalGradScalar3C ψ.val x⟫_ℂ =
            -∫ x in Ω, star (T.ofLp.2 x) * ψ.val x}) := by
    ext T
    simp only [SetLike.mem_coe, mem_curlEpsDivH0CompactSubmodule_iff, mem_inter_iff, mem_iInter,
      mem_ofPred_eq, memH0CurlCompactOn_iff, hasWeakEpsDivOn_iff]
    exact ⟨fun ⟨hc, hd⟩ ↦ ⟨fun Φ ↦ hc.2.2 Φ.val Φ.property.1 Φ.property.2, fun ψ ↦ hd.2.2 ψ.val
        ψ.property⟩,
      fun ⟨hc, hd⟩ ↦ ⟨⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ hΦ_cs ↦ hc ⟨Φ, hΦ, hΦ_cs⟩⟩,
        ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
          ((memLp_eps_smul hε (Lp.memLp (T.ofLp.1 0))).locallyIntegrable one_le_two),
         locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ hd ⟨ψ, hψ⟩⟩⟩⟩
  rw [heq]
  have hc_fst : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
      (Lp ℂ 2 (volume.restrict Ω))).continuous.fst
  have hc_snd : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
      (Lp ℂ 2 (volume.restrict Ω))).continuous.snd
  have hc_u : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp hc_fst
  have hc_w : Continuous (fun T : CurlEpsDivAmbient Ω ↦ T.ofLp.1 1) :=
    (PiLp.continuous_apply 2 _ 1).comp hc_fst
  refine IsClosed.inter (isClosed_iInter fun Φ ↦ ?_) (isClosed_iInter fun ψ ↦ ?_)
  · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_of_hasCompactSupport Φ.property.1 Φ.property.2
    have h1 : (fun T : CurlEpsDivAmbient Ω ↦
        ∫ x in Ω, ⟪(T.ofLp.1 0) x, classicalCurlVec3C Φ.val x⟫_ℂ) =
        fun T ↦ ⟪T.ofLp.1 0, hmc.toLp _⟫_ℂ := funext fun T ↦ (l2_inner_toLp (T.ofLp.1 0) hmc).symm
    have h2 : (fun T : CurlEpsDivAmbient Ω ↦ ∫ x in Ω, ⟪(T.ofLp.1 1) x, Φ.val x⟫_ℂ) =
        fun T ↦ ⟪T.ofLp.1 1, hmΦ.toLp _⟫_ℂ := funext fun T ↦ (l2_inner_toLp (T.ofLp.1 1) hmΦ).symm
    change IsClosed {T : CurlEpsDivAmbient Ω |
      (fun T : CurlEpsDivAmbient Ω ↦ ∫ x in Ω, ⟪(T.ofLp.1 0) x, classicalCurlVec3C Φ.val x⟫_ℂ) T =
      (fun T : CurlEpsDivAmbient Ω ↦ ∫ x in Ω, ⟪(T.ofLp.1 1) x, Φ.val x⟫_ℂ) T}
    rw [h1, h2]
    exact isClosed_eq (hc_u.inner continuous_const) (hc_w.inner continuous_const)
  · have hmψ := memLp_of_isSmoothCompactComplexTestOn ψ.property
    have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn ψ.property
    have h1 : (fun T : CurlEpsDivAmbient Ω ↦
        ∫ x in Ω, ⟪(ε x : ℂ) • (T.ofLp.1 0) x, classicalGradScalar3C ψ.val x⟫_ℂ) =
        fun T ↦ ⟪epsMulL2CLM hε (T.ofLp.1 0), hmg.toLp _⟫_ℂ :=
      funext fun T ↦ eq_L2_inner_eps_smul hε (T.ofLp.1 0) hmg
    have h2 : (fun T : CurlEpsDivAmbient Ω ↦ -∫ x in Ω, star (T.ofLp.2 x) * ψ.val x) =
        fun T ↦ -⟪T.ofLp.2, hmψ.toLp ψ.val⟫_ℂ :=
      funext fun T ↦ congrArg Neg.neg (integral_conj_mul_eq_L2_inner T.ofLp.2 hmψ)
    change IsClosed {T : CurlEpsDivAmbient Ω |
      (fun T : CurlEpsDivAmbient Ω ↦
        ∫ x in Ω, ⟪(ε x : ℂ) • (T.ofLp.1 0) x, classicalGradScalar3C ψ.val x⟫_ℂ) T =
      (fun T : CurlEpsDivAmbient Ω ↦ -∫ x in Ω, star (T.ofLp.2 x) * ψ.val x) T}
    rw [h1, h2]
    exact isClosed_eq (((epsMulL2CLM hε).continuous.comp hc_u).inner continuous_const)
      ((hc_snd.inner continuous_const).neg)

/-- Hilbert completeness of `curlEpsDivH0CompactSubmodule`. -/
instance instCompleteSpaceCurlEpsDivH0CompactSubmodule {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    CompleteSpace (curlEpsDivH0CompactSubmodule hε) :=
  (isClosed_curlEpsDivH0CompactSubmodule hε).completeSpace_coe

/-- Continuous $\mathbb{C}$-linear field projection mapping
$(u, w, g) \in \mathbf{X}_{N,c}(\Omega, \varepsilon)$ to $u \in L^2(\Omega; \mathbb{C}^3)$ on
arbitrary (possibly unbounded) $\Omega \subseteq \mathbb{R}^3$. -/
@[expose] noncomputable def curlEpsDivCompactToL2CLM {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    curlEpsDivH0CompactSubmodule hε →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  ((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ Lp Vec3C 2 (volume.restrict Ω)) 0).comp
    ((ContinuousLinearMap.fst ℂ (HCurlGraphAmbient Ω) (Lp ℂ 2 (volume.restrict Ω))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
        (Lp ℂ 2 (volume.restrict Ω))).toContinuousLinearMap)).comp
    (curlEpsDivH0CompactSubmodule hε).subtypeL

/-- Function-level unfolding of `curlEpsDivCompactToL2CLM`. -/
lemma curlEpsDivCompactToL2CLM_def {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω)) :
    (curlEpsDivCompactToL2CLM hε :
        curlEpsDivH0CompactSubmodule hε → Lp Vec3C 2 (volume.restrict Ω)) =
      fun T ↦ T.val.ofLp.1 0 := rfl

/-- Pointwise evaluation of `curlEpsDivCompactToL2CLM`. -/
@[simp, grind =] lemma curlEpsDivCompactToL2CLM_apply {Ω : Set Euclid3} {ε : Euclid3 → ℝ}
    (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (T : curlEpsDivH0CompactSubmodule hε) :
    curlEpsDivCompactToL2CLM hε T = T.val.ofLp.1 0 := rfl

/-- Sequential compactness consequence of `IsCompactOperator (curlEpsDivToL2CLM hbdd hε)`: every
sequence $(u_n, w_n, g_n)$ with `MemH0CurlOn Ω (u n) (w n)`, `MemLp (g n) 2 (volume.restrict Ω)`,
`HasWeakEpsDivOn Ω ε (u n) (g n)`, and uniformly bounded graph norms admits a subsequence along
which $u_{\varphi(n)}$ converges strongly in $L^2(\Omega; \mathbb{C}^3)$. -/
theorem exists_subseq_l2_tendsto {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {ε : Euclid3 → ℝ} (hε : MemLp (fun x ↦ (ε x : ℂ)) ∞ (volume.restrict Ω))
    (hcomp : IsCompactOperator (curlEpsDivToL2CLM hbdd hε))
    {u w : ℕ → Euclid3 → Vec3C} {g : ℕ → Euclid3 → ℂ}
    (hc : ∀ n, MemH0CurlOn Ω (u n) (w n))
    (hg_lp : ∀ n, MemLp (g n) 2 (volume.restrict Ω))
    (hd : ∀ n, HasWeakEpsDivOn Ω ε (u n) (g n))
    {B : ℝ} (hB : ∀ n, lpNorm (u n) 2 (volume.restrict Ω) +
      lpNorm (w n) 2 (volume.restrict Ω) + lpNorm (g n) 2 (volume.restrict Ω) ≤ B) :
    ∃ (u_lim : Lp Vec3C 2 (volume.restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun n ↦ ((hc (φ n)).1.toLp (u (φ n)))) atTop (nhds u_lim) := by
  let seq : ℕ → curlEpsDivH0Submodule hbdd hε := fun n ↦
    let u_lp := (hc n).1.toLp (u n)
    let w_lp := (hc n).2.1.toLp (w n)
    let g_lp := (hg_lp n).toLp (g n)
    ⟨WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u_lp else w_lp, g_lp), by
      have hu_ae : (u_lp : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] u n := (hc n).1.coeFn_toLp
      have hw_ae : (w_lp : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] w n := (hc n).2.1.coeFn_toLp
      have hg_ae : (g_lp : Euclid3 → ℂ) =ᵐ[volume.restrict Ω] g n := (hg_lp n).coeFn_toLp
      refine ⟨⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ ?_⟩,
        ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
          ((memLp_eps_smul hε (Lp.memLp _)).locallyIntegrable one_le_two),
         locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp _).locallyIntegrable one_le_two), fun ψ hψ ↦ ?_⟩⟩
      · have heq := (hc n).2.2 Φ hΦ
        have hl : ∫ x in Ω, ⟪u_lp x, classicalCurlVec3C Φ x⟫_ℂ =
            ∫ x in Ω, ⟪u n x, classicalCurlVec3C Φ x⟫_ℂ :=
          integral_congr_ae (hu_ae.mono fun x hx ↦ congrArg (⟪·, _⟫_ℂ) hx)
        have hr : ∫ x in Ω, ⟪w_lp x, Φ x⟫_ℂ = ∫ x in Ω, ⟪w n x, Φ x⟫_ℂ :=
          integral_congr_ae (hw_ae.mono fun x hx ↦ congrArg (⟪·, _⟫_ℂ) hx)
        change ∫ x in Ω, ⟪u_lp x, classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w_lp x, Φ x⟫_ℂ
        rw [hl, hr, heq]
      · have heq := (hd n).2.2 ψ hψ
        have hl : ∫ x in Ω, ⟪(ε x : ℂ) • u_lp x, classicalGradScalar3C ψ x⟫_ℂ =
            ∫ x in Ω, ⟪(ε x : ℂ) • u n x, classicalGradScalar3C ψ x⟫_ℂ :=
          integral_congr_ae (hu_ae.mono fun x hx ↦ congrArg (fun v ↦ ⟪(ε x : ℂ) • v, _⟫_ℂ) hx)
        have hr : ∫ x in Ω, star (g_lp x) * ψ x = ∫ x in Ω, star (g n x) * ψ x :=
          integral_congr_ae (hg_ae.mono fun x hx ↦ congrArg (fun z ↦ star z * ψ x) hx)
        change ∫ x in Ω, ⟪(ε x : ℂ) • u_lp x, classicalGradScalar3C ψ x⟫_ℂ =
          -∫ x in Ω, star (g_lp x) * ψ x
        rw [hl, hr, heq]⟩
  have hnorm_le : ∀ n, ‖seq n‖ ≤ max B 0 := fun n ↦ by
    have h1 : ‖(seq n).val.ofLp.1 0‖ = lpNorm (u n) 2 (volume.restrict Ω) := by
      change ‖(hc n).1.toLp (u n)‖ = _; rw [Lp.norm_toLp, toReal_eLpNorm]
    have h2 : ‖(seq n).val.ofLp.1 1‖ = lpNorm (w n) 2 (volume.restrict Ω) := by
      change ‖(hc n).2.1.toLp (w n)‖ = _; rw [Lp.norm_toLp, toReal_eLpNorm]
    have h3 : ‖(seq n).val.ofLp.2‖ = lpNorm (g n) 2 (volume.restrict Ω) := by
      change ‖(hg_lp n).toLp (g n)‖ = _; rw [Lp.norm_toLp, toReal_eLpNorm]
    have hsq_amb : ‖seq n‖ ^ 2 = ‖(seq n).val.ofLp.1 0‖ ^ 2 +
        ‖(seq n).val.ofLp.1 1‖ ^ 2 + ‖(seq n).val.ofLp.2‖ ^ 2 := by
      change ‖(seq n).val‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; rfl
    rw [h1, h2, h3] at hsq_amb
    have hnn1 : 0 ≤ lpNorm (u n) 2 (volume.restrict Ω) := lpNorm_nonneg
    have hnn2 : 0 ≤ lpNorm (w n) 2 (volume.restrict Ω) := lpNorm_nonneg
    have hnn3 : 0 ≤ lpNorm (g n) 2 (volume.restrict Ω) := lpNorm_nonneg
    have hsum_le : lpNorm (u n) 2 (volume.restrict Ω) +
        lpNorm (w n) 2 (volume.restrict Ω) + lpNorm (g n) 2 (volume.restrict Ω) ≤ max B 0 :=
      (hB n).trans (le_max_left B 0)
    rw [← sq_le_sq₀ (norm_nonneg _) (le_max_right B 0), hsq_amb]
    nlinarith
  have hK : IsCompact (closure (curlEpsDivToL2CLM hbdd hε '' closedBall 0 (max B 0))) :=
    hcomp.isCompact_closure_image_closedBall (max B 0)
  have hmem : ∀ n, curlEpsDivToL2CLM hbdd hε (seq n) ∈
      closure (curlEpsDivToL2CLM hbdd hε '' closedBall 0 (max B 0)) := fun n ↦
    subset_closure
      ⟨seq n, mem_closedBall.mpr (by rw [dist_zero_right]; exact hnorm_le n), rfl⟩
  obtain ⟨u_lim, _, φ, hφ_mono, htend⟩ := hK.tendsto_subseq hmem
  exact ⟨u_lim, φ, hφ_mono, htend⟩

end CurlEpsDivClosednessAndWeberPicard

section GradZeroCurlAndDivFreeGauge

open Filter Set
open scoped ContDiff ENNReal InnerProductSpace

private lemma partialDeriv_re_im_eq {f : Euclid3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) (x : Euclid3) :
    partialDerivReal j (fun y ↦ (f y).re) x = (partialDerivComplex j f x).re ∧
      partialDerivReal j (fun y ↦ (f y).im) x = (partialDerivComplex j f x).im := by
  have h := partialDerivComplex_eq_re_add_I_im hf j x
  exact ⟨by simpa using (congrArg Complex.re h).symm, by simpa using (congrArg Complex.im h).symm⟩

private lemma integrableOn_star_mul_of_compact {Ω : Set Euclid3} {u v : Euclid3 → ℂ}
    (hu_c : Continuous u) (hu_s : HasCompactSupport u) (hv_c : Continuous v) :
    IntegrableOn (fun x ↦ star (u x) * v x) Ω volume :=
  (((continuous_star.comp hu_c).mul hv_c).integrable_of_hasCompactSupport
    (hu_s.comp_left (star_zero ℂ)).mul_right).integrableOn

private lemma setIntegral_conj_partialDerivComplex_mul_eq_neg {Ω : Set Euclid3}
    {ψ : Euclid3 → ℂ} (hψ : IsSmoothCompactComplexTestOn Ω ψ)
    {W : Euclid3 → Vec3C} (hW_cd : ContDiff ℝ ∞ W) (j : Fin 3) :
    ∫ x in Ω, star (partialDerivComplex j ψ x) * W x j =
      -∫ x in Ω, star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x := by
  have hdiff_ψ : ContDiff ℝ ∞ ψ := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hsupp_ψ : HasCompactSupport ψ := hasCompactSupport_of_isSmoothCompactComplexTestOn hψ
  have hWj : ContDiff ℝ ∞ (fun y ↦ W y j) :=
    (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hW_cd
  have hW_re : ContDiff ℝ ∞ (fun y ↦ (W y j).re) := Complex.reCLM.contDiff.comp hWj
  have hW_im : ContDiff ℝ ∞ (fun y ↦ (W y j).im) := Complex.imCLM.contDiff.comp hWj
  have hibp {f g : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : IsSmoothCompactSupportedOn Ω g) :
      ∫ x in Ω, f x * partialDerivReal j g x = -∫ x in Ω, partialDerivReal j f x * g x :=
    eq_neg_of_add_eq_zero_right
      (setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero j (hf.of_le (by simp)) hg)
  have hint_prod {a b : Euclid3 → ℝ} (ha : ContDiff ℝ ∞ a)
      (hb : IsSmoothCompactSupportedOn Ω b) : IntegrableOn (fun x ↦ a x * b x) Ω volume :=
    ((ha.continuous.mul hb.2.1.continuous).integrable_of_hasCompactSupport
      hb.1.mul_left).integrableOn
  have hint_lhs := integrableOn_star_mul_of_compact (Ω := Ω)
    (continuous_partialDerivComplex hdiff_ψ j) (hasCompactSupport_partialDerivComplex hsupp_ψ j)
    hWj.continuous
  have hint_rhs := integrableOn_star_mul_of_compact (Ω := Ω)
    hdiff_ψ.continuous hsupp_ψ (continuous_partialDerivComplex hWj j)
  apply Complex.ext
  · change Complex.reCLM (∫ x in Ω, star (partialDerivComplex j ψ x) * W x j) =
      -Complex.reCLM (∫ x in Ω, star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x)
    rw [← Complex.reCLM.integral_comp_comm hint_lhs, ← Complex.reCLM.integral_comp_comm hint_rhs]
    have hre_l : (fun x ↦ Complex.reCLM (star (partialDerivComplex j ψ x) * W x j)) =
        fun x ↦ (W x j).re * partialDerivReal j (fun y ↦ (ψ y).re) x +
          (W x j).im * partialDerivReal j (fun y ↦ (ψ y).im) x := by
      ext x
      obtain ⟨hpr, hpi⟩ := partialDeriv_re_im_eq hdiff_ψ j x
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, ← hpr, ← hpi]
      ring
    have hre_r : (fun x ↦ Complex.reCLM (star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x)) =
        fun x ↦ partialDerivReal j (fun y ↦ (W y j).re) x * (ψ x).re +
          partialDerivReal j (fun y ↦ (W y j).im) x * (ψ x).im := by
      ext x
      obtain ⟨hpr, hpi⟩ := partialDeriv_re_im_eq hWj j x
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, ← hpr, ← hpi]
      ring
    change (∫ x in Ω, Complex.reCLM (star (partialDerivComplex j ψ x) * W x j)) =
      -(∫ x in Ω, Complex.reCLM (star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x))
    rw [hre_l, hre_r,
      integral_add (hint_prod hW_re (hψ.1.partialDerivReal j))
        (hint_prod hW_im (hψ.2.partialDerivReal j)),
      integral_add (hint_prod (contDiff_partialDerivReal j hW_re) hψ.1)
        (hint_prod (contDiff_partialDerivReal j hW_im) hψ.2),
      hibp hW_re hψ.1, hibp hW_im hψ.2]
    ring
  · change Complex.imCLM (∫ x in Ω, star (partialDerivComplex j ψ x) * W x j) =
      -Complex.imCLM (∫ x in Ω, star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x)
    rw [← Complex.imCLM.integral_comp_comm hint_lhs, ← Complex.imCLM.integral_comp_comm hint_rhs]
    have him_l : (fun x ↦ Complex.imCLM (star (partialDerivComplex j ψ x) * W x j)) =
        fun x ↦ (W x j).im * partialDerivReal j (fun y ↦ (ψ y).re) x -
          (W x j).re * partialDerivReal j (fun y ↦ (ψ y).im) x := by
      ext x
      obtain ⟨hpr, hpi⟩ := partialDeriv_re_im_eq hdiff_ψ j x
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, ← hpr, ← hpi]
      ring
    have him_r : (fun x ↦ Complex.imCLM (star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x)) =
        fun x ↦ partialDerivReal j (fun y ↦ (W y j).im) x * (ψ x).re -
          partialDerivReal j (fun y ↦ (W y j).re) x * (ψ x).im := by
      ext x
      obtain ⟨hpr, hpi⟩ := partialDeriv_re_im_eq hWj j x
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, ← hpr, ← hpi]
      ring
    change (∫ x in Ω, Complex.imCLM (star (partialDerivComplex j ψ x) * W x j)) =
      -(∫ x in Ω, Complex.imCLM (star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x))
    rw [him_l, him_r,
      integral_sub (hint_prod hW_im (hψ.1.partialDerivReal j))
        (hint_prod hW_re (hψ.2.partialDerivReal j)),
      integral_sub (hint_prod (contDiff_partialDerivReal j hW_im) hψ.1)
        (hint_prod (contDiff_partialDerivReal j hW_re) hψ.2),
      hibp hW_im hψ.1, hibp hW_re hψ.2]
    ring

/-- On any subset $\Omega \subseteq \mathbb{R}^3$, the classical gradient $\nabla\psi$ of a
compactly supported smooth scalar test function $\psi \in C_c^\infty(\Omega; \mathbb{C})$ belongs
to $\mathbf{H}_0(\mathrm{curl}, \Omega)$ with zero weak curl. -/
theorem memH0CurlOn_classicalGradScalar3C {Ω : Set Euclid3} {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn Ω ψ) :
    MemH0CurlOn Ω (classicalGradScalar3C ψ) 0 := by
  have hdiff_ψ : ContDiff ℝ ∞ ψ := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hsupp_ψ : HasCompactSupport ψ := hasCompactSupport_of_isSmoothCompactComplexTestOn hψ
  refine ⟨memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ, MemLp.zero,
    fun Φ hΦ ↦ ?_⟩
  simp only [Pi.zero_apply, inner_zero_left, integral_zero]
  let W := classicalCurlVec3C Φ
  have hW_cd : ContDiff ℝ ∞ W := contDiff_classicalCurlVec3C hΦ
  have hWj (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ W y j) :=
    (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hW_cd
  have hsum_int : (fun x ↦ ⟪classicalGradScalar3C ψ x, W x⟫_ℂ) =
      ∑ j : Fin 3, fun x ↦ star (partialDerivComplex j ψ x) * W x j := by
    ext x; simp [PiLp.inner_apply, classicalGradScalar3C_apply, mul_comm]
  have hint_term (j : Fin 3) := integrableOn_star_mul_of_compact (Ω := Ω)
    (continuous_partialDerivComplex hdiff_ψ j) (hasCompactSupport_partialDerivComplex hsupp_ψ j)
    (hWj j).continuous
  have hint_rhs (j : Fin 3) := integrableOn_star_mul_of_compact (Ω := Ω)
    hdiff_ψ.continuous hsupp_ψ (continuous_partialDerivComplex (hWj j) j)
  rw [hsum_int, Finset.sum_fn, integral_finsetSum _ fun j _ ↦ hint_term j]
  calc (∑ j : Fin 3, ∫ x in Ω, star (partialDerivComplex j ψ x) * W x j)
    _ = ∑ j : Fin 3, -∫ x in Ω, star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x :=
        Finset.sum_congr rfl fun j _ ↦ setIntegral_conj_partialDerivComplex_mul_eq_neg hψ hW_cd j
    _ = -∫ x in Ω, ∑ j : Fin 3, star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ ↦ hint_rhs j]
    _ = -∫ x in Ω, star (ψ x) * classicalDivVec3C (classicalCurlVec3C Φ) x := by
        congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change (∑ j : Fin 3, star (ψ x) * partialDerivComplex j (fun y ↦ W y j) x) =
          star (ψ x) * classicalDivVec3C (classicalCurlVec3C Φ) x
        rw [← Finset.mul_sum, classicalDivVec3C_apply]
    _ = 0 := by
        have hdiv0 := classicalDivVec3C_classicalCurlVec3C (hΦ.of_le (by simp))
        have hz : (∫ x in Ω, star (ψ x) * classicalDivVec3C (classicalCurlVec3C Φ) x) = 0 :=
          integral_eq_zero_of_ae (.of_forall fun x ↦ by
            change star (ψ x) * classicalDivVec3C (classicalCurlVec3C Φ) x = 0
            rw [hdiv0 x, mul_zero])
        rw [hz, neg_zero]

/-- Divergence-free gauge consequence of the weak time-harmonic Maxwell equation: on any subset
$\Omega \subseteq \mathbb{R}^3$, if $\varepsilon E \in L^1_{\mathrm{loc}}(\Omega; \mathbb{C}^3)$,
$J$ satisfies `HasWeakDivOn Ω J 0`, $k \ne 0$, and $(E, W)$ satisfies
$\int_\Omega \langle \mu_{\mathrm{inv}} W, w \rangle_{\mathbb{C}^3} - k^2 \int_\Omega
\langle \varepsilon E, v \rangle_{\mathbb{C}^3} = \int_\Omega \langle J, v \rangle_{\mathbb{C}^3}$
against all $(v, w)$ with `MemH0CurlOn Ω v w`, then `HasWeakEpsDivOn Ω ε E 0`. -/
theorem hasWeakEpsDivOn_zero_of_curl_curl_eq {Ω : Set Euclid3} {μ_inv ε : Euclid3 → ℝ}
    {k : ℝ} (hk : k ≠ 0) {E W J : Euclid3 → Vec3C}
    (hεE_loc : LocallyIntegrableOn (fun x ↦ (ε x : ℂ) • E x) Ω volume)
    (hJ_div : HasWeakDivOn Ω J 0)
    (heq : ∀ v w : Euclid3 → Vec3C, MemH0CurlOn Ω v w →
      (∫ x in Ω, ⟪(μ_inv x : ℂ) • W x, w x⟫_ℂ) -
        ((k : ℂ) ^ 2) * (∫ x in Ω, ⟪(ε x : ℂ) • E x, v x⟫_ℂ) =
        ∫ x in Ω, ⟪J x, v x⟫_ℂ) :
    HasWeakEpsDivOn Ω ε E 0 := by
  refine ⟨hεE_loc, locallyIntegrableOn_const 0, fun ψ hψ ↦ ?_⟩
  have htest := heq (classicalGradScalar3C ψ) 0 (memH0CurlOn_classicalGradScalar3C hψ)
  have hJ0 : ∫ x in Ω, ⟪J x, classicalGradScalar3C ψ x⟫_ℂ = 0 := by
    simpa using hJ_div.2.2 ψ hψ
  simp only [Pi.zero_apply, inner_zero_right, integral_zero, zero_sub, hJ0, neg_eq_zero,
    mul_eq_zero, sq_eq_zero_iff, Complex.ofReal_eq_zero] at htest
  rw [htest.resolve_left hk]; simp

end GradZeroCurlAndDivFreeGauge

section DegeneratePermittivityAndUnboundedSharpness

open Filter Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

private lemma exists_disjoint_balls_subset {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ (c : ℕ → Euclid3) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧
      (∀ n, ball (c n) (r n) ⊆ Ω) ∧
      Pairwise (fun m n ↦ Disjoint (ball (c m) (r m)) (ball (c n) (r n))) := by
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let e₀ : Euclid3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let c : ℕ → Euclid3 := fun n ↦ x₀ + ((3 / 4 : ℝ) * R * (1 / 2 : ℝ) ^ n) • e₀
  let r : ℕ → ℝ := fun n ↦ (1 / 8 : ℝ) * R * (1 / 2 : ℝ) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  have hsub : ∀ n, ball (c n) (r n) ⊆ Ω := fun n y hy ↦ by
    apply hball
    rw [mem_ball] at hy ⊢
    have hcx : dist (c n) x₀ = (3 / 4 : ℝ) * R * (1 / 2 : ℝ) ^ n := by
      rw [dist_eq_norm, show c n - x₀ = ((3 / 4 : ℝ) * R * (1 / 2 : ℝ) ^ n) • e₀ by simp [c],
        norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have htri : dist y x₀ ≤ dist y (c n) + dist (c n) x₀ := dist_triangle y (c n) x₀
    dsimp only [r] at hy
    nlinarith
  have hdisj_lt : ∀ {m n : ℕ}, m < n → Disjoint (ball (c m) (r m)) (ball (c n) (r n)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro y hym hyn
    rw [mem_ball] at hym hyn
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [pow_succ']
    have hdiff_nn : 0 ≤ (3 / 4 : ℝ) * R * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n) := by
      have hm_pos : 0 < (1 / 2 : ℝ) ^ m := by positivity
      nlinarith
    have hdist : dist (c m) (c n) = (3 / 4 : ℝ) * R * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n) := by
      have hsub_c : c m - c n =
          ((3 / 4 : ℝ) * R * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n)) • e₀ := by
        simp only [c, add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
      rw [dist_eq_norm, hsub_c, norm_smul, Real.norm_of_nonneg hdiff_nn, he₀, mul_one]
    have htri : dist (c m) (c n) ≤ dist (c m) y + dist y (c n) := dist_triangle _ _ _
    rw [dist_comm (c m) y] at htri
    have hm_pos : 0 < R * (1 / 2 : ℝ) ^ m := by positivity
    dsimp only [r] at hym hyn
    nlinarith
  refine ⟨c, r, hr_pos, hsub, fun m n hmn ↦ ?_⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hdisj_lt hlt
  · exact (hdisj_lt hgt).symm

/-- Degenerate-permittivity sharpness witness on any nonempty open bounded domain
$\Omega \subset \mathbb{R}^3$: when $\varepsilon \equiv 0$, the field projection
`curlEpsDivToL2CLM` fails to be compact because $\mathbf{X}_N(\Omega, 0)$ contains an infinite
orthonormal sequence of normalized gradients of disjointly supported smooth bumps. -/
theorem not_isCompactOperator_curlEpsDivToL2CLM_zero_eps {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hε : MemLp (fun _ : Euclid3 ↦ ((0 : ℝ) : ℂ)) ∞ (volume.restrict Ω)) :
    ¬ IsCompactOperator (curlEpsDivToL2CLM hbdd (ε := fun _ ↦ 0) hε) := by
  obtain ⟨c, r, hr_pos, hB_sub, hB_disj⟩ := exists_disjoint_balls_subset hΩ hne
  have hbump : ∀ n, ∃ χ : Euclid3 → ℝ,
      IsSmoothCompactSupportedOn (ball (c n) (r n)) χ ∧
      ¬ (χ =ᵐ[volume.restrict (ball (c n) (r n))] 0) ∧
      ∀ k : Fin 3, ¬ (partialDerivReal k χ =ᵐ[volume.restrict (ball (c n) (r n))] 0) :=
    fun n ↦ exists_smoothBump_partialDeriv_not_ae_zero isOpen_ball ⟨c n, mem_ball_self (hr_pos n)⟩
  choose χ hχ _ hd_ne using hbump
  let ψ : ℕ → Euclid3 → ℂ := fun n x ↦ (χ n x : ℂ)
  have hψ : ∀ n, IsSmoothCompactComplexTestOn Ω (ψ n) := fun n ↦
    ⟨by simpa [ψ] using
        (⟨(hχ n).1, (hχ n).2.1, (hχ n).2.2.trans (hB_sub n)⟩ : IsSmoothCompactSupportedOn Ω (χ n)),
     by simpa [ψ] using (⟨HasCompactSupport.zero, contDiff_const, by simp⟩ :
        IsSmoothCompactSupportedOn Ω (fun _ : Euclid3 ↦ (0 : ℝ)))⟩
  let g : ℕ → Euclid3 → Vec3C := fun n ↦ classicalGradScalar3C (ψ n)
  have hg_mem : ∀ n, MemLp (g n) 2 (volume.restrict Ω) := fun n ↦
    memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn (hψ n)
  have hg_h0 : ∀ n, MemH0CurlOn Ω (g n) 0 := fun n ↦ memH0CurlOn_classicalGradScalar3C (hψ n)
  have hg_zero_outside : ∀ n x, x ∉ ball (c n) (r n) → g n x = 0 := fun n x hx ↦ by
    have hnot : x ∉ tsupport (ψ n) := by
      have hts : tsupport (ψ n) ⊆ tsupport (χ n) :=
        closure_mono fun y hy ↦ by
          rw [Function.mem_support] at hy ⊢
          exact fun h0 ↦ hy (by simp [ψ, h0])
      exact fun hm ↦ hx ((hχ n).2.2 (hts hm))
    ext j
    simp [g, classicalGradScalar3C_apply, partialDerivComplex_apply,
      fderiv_of_notMem_tsupport ℝ hnot]
  let u : ℕ → Lp Vec3C 2 (volume.restrict Ω) := fun n ↦ (hg_mem n).toLp (g n)
  have hu_ne : ∀ n, u n ≠ 0 := fun n hu0 ↦ by
    have hae_Ω : g n =ᵐ[volume.restrict Ω] 0 :=
      (hg_mem n).coeFn_toLp.symm.trans
        (by rw [show (hg_mem n).toLp (g n) = 0 from hu0]; exact Lp.coeFn_zero _ _ _)
    have hae_B : g n =ᵐ[volume.restrict (ball (c n) (r n))] 0 :=
      ae_restrict_of_ae_restrict_of_subset (hB_sub n) hae_Ω
    refine hd_ne n 0 (hae_B.mono fun x hx ↦ ?_)
    have hre := (partialDeriv_re_im_eq (contDiff_of_isSmoothCompactComplexTestOn (hψ n)) 0 x).1
    have h0 : (g n x 0).re = 0 := by simpa using congrArg (fun v : Vec3C ↦ (v 0).re) hx
    have hχ_re : (fun y ↦ (ψ n y).re) = χ n := funext fun y ↦ Complex.ofReal_re (χ n y)
    rw [hχ_re] at hre
    exact hre.trans h0
  have hu_ortho : ∀ {m n}, m ≠ n → ⟪u m, u n⟫_ℂ = 0 := fun {m n} hmn ↦ by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hg_mem m).coeFn_toLp, (hg_mem n).coeFn_toLp] with x hm hn
    rw [hm, hn]
    by_cases hxm : x ∈ ball (c m) (r m)
    · have hxn : x ∉ ball (c n) (r n) := Set.disjoint_left.mp (hB_disj hmn) hxm
      simp [hg_zero_outside n x hxn]
    · simp [hg_zero_outside m x hxm]
  let S : ℕ → curlEpsDivH0Submodule hbdd hε := fun n ↦
    ⟨WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u n else 0, 0), by
      have hu_ae : (u n : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] g n := (hg_mem n).coeFn_toLp
      have h0_vec : ((0 : Lp Vec3C 2 (volume.restrict Ω)) : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω]
          0 := Lp.coeFn_zero Vec3C 2 (volume.restrict Ω)
      have h0_sc : ((0 : Lp ℂ 2 (volume.restrict Ω)) : Euclid3 → ℂ) =ᵐ[volume.restrict Ω] 0 :=
        Lp.coeFn_zero ℂ 2 (volume.restrict Ω)
      refine ⟨⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ ?_⟩,
        ⟨by simpa using (locallyIntegrableOn_const (0 : Vec3C) :
            LocallyIntegrableOn (fun _ : Euclid3 ↦ (0 : Vec3C)) Ω volume),
         locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp _).locallyIntegrable one_le_two), fun φ _ ↦ ?_⟩⟩
      · have hl : ∫ x in Ω, ⟪u n x, classicalCurlVec3C Φ x⟫_ℂ =
            ∫ x in Ω, ⟪g n x, classicalCurlVec3C Φ x⟫_ℂ :=
          integral_congr_ae (hu_ae.mono fun x hx ↦ congrArg (⟪·, _⟫_ℂ) hx)
        have hr : ∫ x in Ω, ⟪(0 : Lp Vec3C 2 (volume.restrict Ω)) x, Φ x⟫_ℂ =
            ∫ x in Ω, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ :=
          integral_congr_ae (h0_vec.mono fun x hx ↦ congrArg (⟪·, _⟫_ℂ) hx)
        change ∫ x in Ω, ⟪u n x, classicalCurlVec3C Φ x⟫_ℂ =
          ∫ x in Ω, ⟪(0 : Lp Vec3C 2 (volume.restrict Ω)) x, Φ x⟫_ℂ
        rw [hl, hr]
        exact (hg_h0 n).2.2 Φ hΦ
      · have hr : ∫ x in Ω, star ((0 : Lp ℂ 2 (volume.restrict Ω)) x) * φ x = 0 :=
          integral_eq_zero_of_ae (h0_sc.mono fun x hx ↦ by
            change star ((0 : Lp ℂ 2 (volume.restrict Ω)) x) * φ x = 0
            rw [hx, Pi.zero_apply, star_zero, zero_mul])
        change ∫ x in Ω, ⟪((0 : ℝ) : ℂ) • u n x, classicalGradScalar3C φ x⟫_ℂ =
          -∫ x in Ω, star ((0 : Lp ℂ 2 (volume.restrict Ω)) x) * φ x
        rw [hr]; simp⟩
  let T : ℕ → curlEpsDivH0Submodule hbdd hε := fun n ↦ ((‖u n‖⁻¹ : ℝ) : ℂ) • S n
  let e : ℕ → Lp Vec3C 2 (volume.restrict Ω) := fun n ↦ curlEpsDivToL2CLM hbdd hε (T n)
  have he_eq : ∀ n, e n = ((‖u n‖⁻¹ : ℝ) : ℂ) • u n := fun n ↦ by
    simp only [e, T, map_smul, curlEpsDivToL2CLM_apply]; rfl
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    have hpos : 0 < ‖u n‖ := norm_pos_iff.mpr (hu_ne n)
    rw [he_eq n, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hT_norm : ∀ n, ‖T n‖ = 1 := fun n ↦ by
    have hsq : ‖T n‖ ^ 2 = ‖e n‖ ^ 2 := by
      change ‖(T n).val‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0_0 : (WithLp.fst (T n).val).ofLp 0 = e n := rfl
      have h0_1 : (WithLp.fst (T n).val).ofLp 1 = 0 := by
        change ((‖u n‖⁻¹ : ℝ) : ℂ) • (0 : Lp Vec3C 2 (volume.restrict Ω)) = 0
        exact smul_zero _
      have h0_2 : WithLp.snd (T n).val = 0 := by
        change ((‖u n‖⁻¹ : ℝ) : ℂ) • (0 : Lp ℂ 2 (volume.restrict Ω)) = 0
        exact smul_zero _
      rw [h0_0, h0_1, h0_2]; simp
    rw [he_norm n, one_pow] at hsq
    nlinarith [norm_nonneg (T n)]
  have he_dist : ∀ {m n}, m ≠ n → 1 ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
    have hortho : ⟪e m, e n⟫_ℂ = 0 := by
      rw [he_eq m, he_eq n, inner_smul_left, inner_smul_right, hu_ortho hmn, mul_zero, mul_zero]
    have hsq : dist (e m) (e n) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), he_norm m, he_norm n, hortho]
      simp; norm_num
    nlinarith [dist_nonneg (x := e m) (y := e n)]
  intro hcomp
  have hK : IsCompact (closure (curlEpsDivToL2CLM hbdd hε '' closedBall 0 1)) :=
    hcomp.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, e n ∈ closure (curlEpsDivToL2CLM hbdd hε '' closedBall 0 1) := fun n ↦
    subset_closure ⟨T n, mem_closedBall.mpr (by rw [dist_zero_right, hT_norm n]), rfl⟩
  obtain ⟨v, -, φ, hφ_mono, htend⟩ := hK.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq 1 zero_lt_one
  have hlt : dist (e (φ N)) (e (φ (N + 1))) < 1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge : 1 ≤ dist (e (φ N)) (e (φ (N + 1))) := he_dist (hφ_mono (Nat.lt_succ_self N)).ne
  linarith

/-- Degenerate-permittivity sharpness witness on the open unit ball $B(0, 1) \subset \mathbb{R}^3$:
`curlEpsDivToL2CLM` fails to be compact when $\varepsilon \equiv 0$. -/
theorem not_isCompactOperator_curlEpsDivToL2CLM_zero_eps_ball
    (hbdd : Bornology.IsBounded (ball (0 : Euclid3) 1))
    (hε : MemLp (fun _ : Euclid3 ↦ ((0 : ℝ) : ℂ)) ∞
      (volume.restrict (ball (0 : Euclid3) 1))) :
    ¬ IsCompactOperator (curlEpsDivToL2CLM hbdd (ε := fun _ ↦ 0) hε) :=
  not_isCompactOperator_curlEpsDivToL2CLM_zero_eps isOpen_ball
    ⟨0, mem_ball_self zero_lt_one⟩ hbdd hε

/-- Unbounded-domain sharpness counterexample on the open upper half-space
$\mathbb{R}^3_+ = \{x \in \mathbb{R}^3 : x_3 > 0\}$: for every constant permittivity
$\varepsilon \equiv c$ ($c \in \mathbb{R}$), the field projection `curlEpsDivCompactToL2CLM`
from $\mathbf{X}_{N,c}(\mathbb{R}^3_+, c)$ into $L^2(\mathbb{R}^3_+; \mathbb{C}^3)$ fails to be
compact, as witnessed by translates of a compactly supported smooth gradient bump along $e_0$. -/
theorem not_isCompactOperator_curlEpsDivCompactToL2CLM_upperHalfSpace_const (c : ℝ)
    (hε : MemLp (fun _ : Euclid3 ↦ (c : ℂ)) ∞
      (volume.restrict (euclideanUpperHalfSpace 3))) :
    ¬ IsCompactOperator (curlEpsDivCompactToL2CLM (ε := fun _ ↦ c) hε) := by
  let H : Set Euclid3 := euclideanUpperHalfSpace 3
  let e₀ : Euclid3 := EuclideanSpace.single 0 (1 : ℝ)
  let e₂ : Euclid3 := EuclideanSpace.single 2 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero isOpen_ball
    ⟨e₂, mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)⟩
  let t : ℕ → Euclid3 := fun n ↦ (n : ℝ) • e₀
  let center : ℕ → Euclid3 := fun n ↦ e₂ + t n
  have hB_sub : ∀ n, ball (center n) (1 / 4) ⊆ H := fun n y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    have hc2 : center n 2 = 1 := by simp [center, t, e₂, e₀]
    have hy2_abs : |y 2 - 1| ≤ ‖y - center n‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, hc2] using PiLp.norm_apply_le (y - center n) 2
    have hy2_pos : 0 < y 2 := by linarith [(abs_sub_lt_iff.mp (hy2_abs.trans_lt hy)).2]
    dsimp only [H]
    rw [mem_euclideanUpperHalfSpace, verticalCoord_apply_of_pos (n := 3) (by omega)]
    exact hy2_pos
  have hB_disj : Pairwise fun m n ↦
      Disjoint (ball (center m) (1 / 4)) (ball (center n) (1 / 4)) := by
    have hdisj_lt : ∀ {m n : ℕ}, m < n →
        Disjoint (ball (center m) (1 / 4)) (ball (center n) (1 / 4)) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro y hym hyn
      rw [mem_ball] at hym hyn
      have hmn_real : (1 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
        have hsucc : m + 1 ≤ n := hmn
        have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hsucc
        linarith
      have hdist : dist (center m) (center n) = (n : ℝ) - (m : ℝ) := by
        have hsub : center m - center n = (-((n : ℝ) - (m : ℝ))) • e₀ := by
          simp only [center, t, add_sub_add_left_eq_sub, ← sub_smul, neg_sub]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonpos (by linarith), he₀, mul_one,
          neg_neg]
      have htri : dist (center m) (center n) ≤ dist y (center m) + dist y (center n) := by
        simpa [dist_comm] using dist_triangle (center m) y (center n)
      linarith
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  let χ_n : ℕ → Euclid3 → ℝ := fun n x ↦ χ (x - t n)
  have hχ_n_ball : ∀ n, IsSmoothCompactSupportedOn (ball (center n) (1 / 4)) (χ_n n) := by
    intro n
    have hts_sub : tsupport (χ_n n) ⊆ (fun y ↦ y + t n) '' tsupport χ := by
      refine closure_minimal (fun x hx ↦ ?_)
        ((hχ.1.isCompact.image (continuous_id.add continuous_const)).isClosed)
      refine ⟨x - t n, subset_closure ?_, sub_add_cancel x (t n)⟩
      simpa [χ_n, Function.mem_support] using hx
    refine ⟨HasCompactSupport.of_support_subset_isCompact
        (hχ.1.isCompact.image (continuous_id.add continuous_const)) (subset_closure.trans hts_sub),
      hχ.2.1.comp (contDiff_id.sub contDiff_const), fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := hts_sub hx
    have hyB : y ∈ ball e₂ (1 / 4) := hχ.2.2 hy
    simpa [mem_ball, dist_eq_norm, center, add_sub_add_right_eq_sub] using hyB
  let ψ : ℕ → Euclid3 → ℂ := fun n x ↦ (χ_n n x : ℂ)
  have hψ : ∀ n, IsSmoothCompactComplexTestOn H (ψ n) := fun n ↦
    ⟨by simpa [ψ] using (⟨(hχ_n_ball n).1, (hχ_n_ball n).2.1,
        (hχ_n_ball n).2.2.trans (hB_sub n)⟩ : IsSmoothCompactSupportedOn H (χ_n n)),
     by simpa [ψ] using (⟨HasCompactSupport.zero, contDiff_const, by simp⟩ :
        IsSmoothCompactSupportedOn H (fun _ : Euclid3 ↦ (0 : ℝ)))⟩
  let g : ℕ → Euclid3 → Vec3C := fun n ↦ classicalGradScalar3C (ψ n)
  have hg_cd : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦ by
    have hψ_cd := contDiff_of_isSmoothCompactComplexTestOn (hψ n)
    refine contDiff_piLp' 2 fun j ↦ ?_
    rw [funext (classicalGradScalar3C_apply (ψ n) · j), funext (partialDerivComplex_apply j (ψ n))]
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.comp
      (hψ_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))
  have hg_mem : ∀ n, MemLp (g n) 2 (volume.restrict H) := fun n ↦
    memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn (hψ n)
  have hg_h0 : ∀ n, MemH0CurlOn H (g n) 0 := fun n ↦ memH0CurlOn_classicalGradScalar3C (hψ n)
  have hg_zero_outside : ∀ n x, x ∉ ball (center n) (1 / 4) → g n x = 0 := fun n x hx ↦ by
    have hnot : x ∉ tsupport (ψ n) := by
      have hts : tsupport (ψ n) ⊆ tsupport (χ_n n) :=
        closure_mono fun y hy ↦ by
          rw [Function.mem_support] at hy ⊢
          exact fun h0 ↦ hy (by simp [ψ, h0])
      exact fun hm ↦ hx ((hχ_n_ball n).2.2 (hts hm))
    ext j
    simp [g, classicalGradScalar3C_apply, partialDerivComplex_apply,
      fderiv_of_notMem_tsupport ℝ hnot]
  have hg_trans : ∀ n x, g n x = g 0 (x - t n) := fun n x ↦ by
    have hψ0 : ψ n = fun y ↦ ψ 0 (y - t n) := by
      ext y; simp [ψ, χ_n, t]
    have hdiff := (contDiff_of_isSmoothCompactComplexTestOn (hψ 0)).differentiable
      (by simp) (x - t n)
    have hfderiv : fderiv ℝ (ψ n) x = fderiv ℝ (ψ 0) (x - t n) := by
      have hψ0' : ψ n = ψ 0 ∘ fun y ↦ id y - t n := by ext y; simp [ψ, χ_n, t]
      have hhas := hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (t n))
      rw [hψ0', hhas.fderiv]
      simp
    ext j
    simp [g, classicalGradScalar3C_apply, partialDerivComplex_apply, hfderiv]
  let div_g : ℕ → Euclid3 → ℂ := fun n x ↦ (c : ℂ) * classicalDivVec3C (g n) x
  have hdiv_g_zero_outside : ∀ n x, x ∉ ball (center n) (1 / 4) → div_g n x = 0 :=
    fun n x hx ↦ by
    have hnot : x ∉ tsupport (χ_n n) := fun hm ↦ hx ((hχ_n_ball n).2.2 hm)
    have h_ev : g n =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_closure (s := Function.support (χ_n n))).isOpen_compl.mem_nhds
        hnot] with y hy
      have hy_ψ : y ∉ tsupport (ψ n) := fun hm ↦ hy (closure_mono (fun z hz ↦ by
        rw [Function.mem_support] at hz ⊢
        exact fun h0 ↦ hz (by simp [ψ, h0])) hm)
      ext j
      simp [g, classicalGradScalar3C_apply, partialDerivComplex_apply,
        fderiv_of_notMem_tsupport ℝ hy_ψ]
    have hcz (j : Fin 3) : partialDerivComplex j (fun y ↦ g n y j) x = 0 := by
      have hj : (fun y ↦ g n y j) =ᶠ[𝓝 x] 0 := h_ev.mono fun y hy ↦ by simp [hy]
      change fderiv ℝ (fun y ↦ g n y j) x (EuclideanSpace.single j 1) = 0
      rw [hj.fderiv_eq]; simp
    simp only [div_g, classicalDivVec3C_apply, hcz, Finset.sum_const_zero, mul_zero]
  have hdiv_g_mem : ∀ n, MemLp (div_g n) 2 (volume.restrict H) := fun n ↦ by
    have hcs : HasCompactSupport (div_g n) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (center n) (1 / 4))
        fun x hx ↦ ball_subset_closedBall (by
          by_contra hxB
          exact hx (hdiv_g_zero_outside n x hxB))
    have hcont : Continuous (div_g n) :=
      continuous_const.mul (contDiff_classicalDivVec3C (hg_cd n)).continuous
    exact (hcont.memLp_of_hasCompactSupport hcs).restrict H
  have hdiv_g_trans : ∀ n x, div_g n x = div_g 0 (x - t n) := fun n x ↦ by
    have hfderiv (j : Fin 3) :
        fderiv ℝ (fun y ↦ g n y j) x = fderiv ℝ (fun y ↦ g 0 y j) (x - t n) := by
      have heq : (fun y ↦ g n y j) = (fun y ↦ g 0 y j) ∘ fun y ↦ id y - t n :=
        funext fun y ↦ by simp [hg_trans n y]
      have hj0 : DifferentiableAt ℝ (fun y ↦ g 0 y j) (x - t n) :=
        ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp
          (hg_cd 0)).differentiable (by simp) (x - t n)
      have hhas := hj0.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (t n))
      rw [heq, hhas.fderiv]
      simp
    simp [div_g, classicalDivVec3C_apply, partialDerivComplex_apply, hfderiv]
  have hdiv_weak : ∀ n, HasWeakEpsDivOn H (fun _ ↦ c) (g n) (div_g n) := fun n ↦ by
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
        ((memLp_eps_smul hε (hg_mem n)).locallyIntegrable one_le_two),
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hdiv_g_mem n).locallyIntegrable one_le_two), fun φ hφ ↦ ?_⟩
    have hdiff_φ := contDiff_of_isSmoothCompactComplexTestOn hφ
    have hgj_cd (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ g n y j) :=
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp (hg_cd n)
    have hsum_int : (fun x ↦ ⟪(c : ℂ) • g n x, classicalGradScalar3C φ x⟫_ℂ) =
        ∑ j : Fin 3, fun x ↦ (c : ℂ) * (star (g n x j) * partialDerivComplex j φ x) := by
      ext x
      rw [inner_smul_left, PiLp.inner_apply]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.star_def,
        classicalGradScalar3C_apply, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsupp_gj (j : Fin 3) : HasCompactSupport (fun x ↦ g n x j) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (center n) (1 / 4))
        fun x hx ↦ ball_subset_closedBall (by
          by_contra hxB
          simp [hg_zero_outside n x hxB] at hx)
    have hint_l (j : Fin 3) :
        IntegrableOn (fun x ↦ (c : ℂ) * (star (g n x j) * partialDerivComplex j φ x)) H volume :=
      ((integrableOn_star_mul_of_compact (Ω := H) (hgj_cd j).continuous (hsupp_gj j)
        (continuous_partialDerivComplex hdiff_φ j)).const_mul (c : ℂ))
    have hint_r (j : Fin 3) :
        IntegrableOn (fun x ↦ (c : ℂ) *
          (star (partialDerivComplex j (fun y ↦ g n y j) x) * φ x)) H volume :=
      ((integrableOn_star_mul_of_compact (Ω := H) (continuous_partialDerivComplex (hgj_cd j) j)
        (hasCompactSupport_partialDerivComplex (hsupp_gj j) j)
        hdiff_φ.continuous).const_mul (c : ℂ))
    have hibp (j : Fin 3) :
        ∫ x in H, star (g n x j) * partialDerivComplex j φ x =
          -∫ x in H, star (partialDerivComplex j (fun y ↦ g n y j) x) * φ x := by
      have h0 := congrArg (starRingEnd ℂ)
        (setIntegral_conj_partialDerivComplex_mul_eq_neg hφ (hg_cd n) j)
      rw [map_neg, ← integral_conj, ← integral_conj] at h0
      simp only [← Complex.star_def, star_mul', star_star] at h0
      simpa only [mul_comm] using h0
    rw [hsum_int, Finset.sum_fn, integral_finsetSum _ fun j _ ↦ hint_l j]
    calc ∑ j : Fin 3, ∫ x in H, (c : ℂ) * (star (g n x j) * partialDerivComplex j φ x)
      _ = ∑ j : Fin 3, (c : ℂ) * ∫ x in H, star (g n x j) * partialDerivComplex j φ x :=
          Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∑ j : Fin 3, -((c : ℂ) *
            ∫ x in H, star (partialDerivComplex j (fun y ↦ g n y j) x) * φ x) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hibp j, mul_neg]
      _ = -∑ j : Fin 3,
            ∫ x in H, (c : ℂ) * (star (partialDerivComplex j (fun y ↦ g n y j) x) * φ x) := by
          rw [Finset.sum_neg_distrib]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm)
      _ = -∫ x in H, ∑ j : Fin 3,
            (c : ℂ) * (star (partialDerivComplex j (fun y ↦ g n y j) x) * φ x) := by
          rw [← integral_finsetSum _ fun j _ ↦ hint_r j]
      _ = -∫ x in H, star (div_g n x) * φ x := by
          congr 1
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          change (∑ j : Fin 3,
              (c : ℂ) * (star (partialDerivComplex j (fun y ↦ g n y j) x) * φ x)) =
            star ((c : ℂ) * classicalDivVec3C (g n) x) * φ x
          simp only [classicalDivVec3C_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
            map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  let u : ℕ → Lp Vec3C 2 (volume.restrict H) := fun n ↦ (hg_mem n).toLp (g n)
  let d : ℕ → Lp ℂ 2 (volume.restrict H) := fun n ↦ (hdiv_g_mem n).toLp (div_g n)
  have hu0_ne : u 0 ≠ 0 := fun hu0 ↦ by
    have hae_H : g 0 =ᵐ[volume.restrict H] 0 :=
      (hg_mem 0).coeFn_toLp.symm.trans
        (by rw [show (hg_mem 0).toLp (g 0) = 0 from hu0]; exact Lp.coeFn_zero _ _ _)
    have hae_B : g 0 =ᵐ[volume.restrict (ball e₂ (1 / 4))] 0 := by
      have hc0 : center 0 = e₂ := by simp [center, t]
      rw [← hc0]
      exact ae_restrict_of_ae_restrict_of_subset (hB_sub 0) hae_H
    refine hd_ne 0 (hae_B.mono fun x hx ↦ ?_)
    have hre := (partialDeriv_re_im_eq (contDiff_of_isSmoothCompactComplexTestOn (hψ 0)) 0 x).1
    have h0 : (g 0 x 0).re = 0 := by simpa using congrArg (fun v : Vec3C ↦ (v 0).re) hx
    have hχ_re : (fun y ↦ (ψ 0 y).re) = χ := funext fun y ↦ by
      simp [ψ, χ_n, t]
    rw [hχ_re] at hre
    exact hre.trans h0
  have hu_norm_eq : ∀ n, ‖u n‖ = ‖u 0‖ := fun n ↦ by
    have hin : ⟪u n, u n⟫_ℂ = ⟪u 0, u 0⟫_ℂ := by
      have hl : ⟪u n, u n⟫_ℂ = ∫ x in H, ⟪g n x, g n x⟫_ℂ := by
        rw [l2_inner_toLp (u n) (hg_mem n)]
        refine integral_congr_ae ((hg_mem n).coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only [u]; rw [hx]
      have hr : ⟪u 0, u 0⟫_ℂ = ∫ x in H, ⟪g 0 x, g 0 x⟫_ℂ := by
        rw [l2_inner_toLp (u 0) (hg_mem 0)]
        refine integral_congr_ae ((hg_mem 0).coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only [u]; rw [hx]
      rw [hl, hr,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [hg_zero_outside n x fun hxb ↦ hx (hB_sub n hxb)],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [hg_zero_outside 0 x fun hxb ↦ hx (hB_sub 0 hxb)]]
      simp_rw [hg_trans n]
      exact integral_sub_right_eq_self (fun x ↦ ⟪g 0 x, g 0 x⟫_ℂ) (t n)
    have hsq : ‖u n‖ ^ 2 = ‖u 0‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      simpa [inner_self_eq_norm_sq_to_K] using hin
    nlinarith [norm_nonneg (u n), norm_nonneg (u 0)]
  have hd_norm_eq : ∀ n, ‖d n‖ = ‖d 0‖ := fun n ↦ by
    have hin : ⟪d n, d n⟫_ℂ = ⟪d 0, d 0⟫_ℂ := by
      have hl : ⟪d n, d n⟫_ℂ = ∫ x in H, ⟪div_g n x, div_g n x⟫_ℂ := by
        rw [l2_inner_toLp (d n) (hdiv_g_mem n)]
        refine integral_congr_ae ((hdiv_g_mem n).coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only [d]; rw [hx]
      have hr : ⟪d 0, d 0⟫_ℂ = ∫ x in H, ⟪div_g 0 x, div_g 0 x⟫_ℂ := by
        rw [l2_inner_toLp (d 0) (hdiv_g_mem 0)]
        refine integral_congr_ae ((hdiv_g_mem 0).coeFn_toLp.mono fun x hx ↦ ?_)
        dsimp only [d]; rw [hx]
      rw [hl, hr,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [hdiv_g_zero_outside n x fun hxb ↦ hx (hB_sub n hxb)],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [hdiv_g_zero_outside 0 x fun hxb ↦ hx (hB_sub 0 hxb)]]
      simp_rw [hdiv_g_trans n]
      exact integral_sub_right_eq_self (fun x ↦ ⟪div_g 0 x, div_g 0 x⟫_ℂ) (t n)
    have hsq : ‖d n‖ ^ 2 = ‖d 0‖ ^ 2 := by
      rw [← Complex.ofReal_inj]
      simpa [inner_self_eq_norm_sq_to_K] using hin
    nlinarith [norm_nonneg (d n), norm_nonneg (d 0)]
  have hu_ortho : ∀ {m n}, m ≠ n → ⟪u m, u n⟫_ℂ = 0 := fun {m n} hmn ↦ by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hg_mem m).coeFn_toLp, (hg_mem n).coeFn_toLp] with x hm hn
    rw [hm, hn]
    by_cases hxm : x ∈ ball (center m) (1 / 4)
    · have hxn : x ∉ ball (center n) (1 / 4) := Set.disjoint_left.mp (hB_disj hmn) hxm
      simp [hg_zero_outside n x hxn]
    · simp [hg_zero_outside m x hxm]
  let S : ℕ → curlEpsDivH0CompactSubmodule (Ω := H) (ε := fun _ ↦ c) hε := fun n ↦
    ⟨WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u n else 0, d n), by
      have hu_ae : (u n : Euclid3 → Vec3C) =ᵐ[volume.restrict H] g n := (hg_mem n).coeFn_toLp
      have hd_ae : (d n : Euclid3 → ℂ) =ᵐ[volume.restrict H] div_g n := (hdiv_g_mem n).coeFn_toLp
      have h0_vec : ((0 : Lp Vec3C 2 (volume.restrict H)) : Euclid3 → Vec3C) =ᵐ[volume.restrict H]
          0 := Lp.coeFn_zero Vec3C 2 (volume.restrict H)
      refine ⟨⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ _ ↦ ?_⟩,
        ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
          ((memLp_eps_smul hε (Lp.memLp _)).locallyIntegrable one_le_two),
         locallyIntegrableOn_of_locallyIntegrable_restrict
          ((Lp.memLp _).locallyIntegrable one_le_two), fun φ hφ ↦ ?_⟩⟩
      · have hl : ∫ x in H, ⟪u n x, classicalCurlVec3C Φ x⟫_ℂ =
            ∫ x in H, ⟪g n x, classicalCurlVec3C Φ x⟫_ℂ :=
          integral_congr_ae (hu_ae.mono fun x hx ↦ congrArg (⟪·, _⟫_ℂ) hx)
        have hr : ∫ x in H, ⟪(0 : Lp Vec3C 2 (volume.restrict H)) x, Φ x⟫_ℂ =
            ∫ x in H, ⟪(0 : Euclid3 → Vec3C) x, Φ x⟫_ℂ :=
          integral_congr_ae (h0_vec.mono fun x hx ↦ congrArg (⟪·, _⟫_ℂ) hx)
        change ∫ x in H, ⟪u n x, classicalCurlVec3C Φ x⟫_ℂ =
          ∫ x in H, ⟪(0 : Lp Vec3C 2 (volume.restrict H)) x, Φ x⟫_ℂ
        rw [hl, hr]
        exact (hg_h0 n).2.2 Φ hΦ
      · have hl : ∫ x in H, ⟪(c : ℂ) • u n x, classicalGradScalar3C φ x⟫_ℂ =
            ∫ x in H, ⟪(c : ℂ) • g n x, classicalGradScalar3C φ x⟫_ℂ :=
          integral_congr_ae (hu_ae.mono fun x hx ↦ congrArg (fun v ↦ ⟪(c : ℂ) • v, _⟫_ℂ) hx)
        have hr : ∫ x in H, star (d n x) * φ x = ∫ x in H, star (div_g n x) * φ x :=
          integral_congr_ae (hd_ae.mono fun x hx ↦ congrArg (fun z ↦ star z * φ x) hx)
        change ∫ x in H, ⟪(c : ℂ) • u n x, classicalGradScalar3C φ x⟫_ℂ =
          -∫ x in H, star (d n x) * φ x
        rw [hl, hr]
        exact (hdiv_weak n).2.2 φ hφ⟩
  have hS_norm : ∀ n, ‖S n‖ = ‖S 0‖ := fun n ↦ by
    have hsq_n (k : ℕ) : ‖S k‖ ^ 2 = ‖u k‖ ^ 2 + ‖d k‖ ^ 2 := by
      change ‖(S k).val‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0_0 : (WithLp.fst (S k).val).ofLp 0 = u k := rfl
      have h0_1 : (WithLp.fst (S k).val).ofLp 1 = 0 := rfl
      have h0_2 : WithLp.snd (S k).val = d k := rfl
      rw [h0_0, h0_1, h0_2]
      simp
    have hsq : ‖S n‖ ^ 2 = ‖S 0‖ ^ 2 := by rw [hsq_n n, hsq_n 0, hu_norm_eq n, hd_norm_eq n]
    nlinarith [norm_nonneg (S n), norm_nonneg (S 0)]
  have hu_dist : ∀ {m n}, m ≠ n → ‖u 0‖ ≤ dist (u m) (u n) := fun {m n} hmn ↦ by
    have hsq : dist (u m) (u n) ^ 2 = 2 * ‖u 0‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hu_norm_eq m, hu_norm_eq n, hu_ortho hmn]
      simp; ring
    nlinarith [dist_nonneg (x := u m) (y := u n), norm_nonneg (u 0)]
  intro hcomp
  have hK : IsCompact (closure (curlEpsDivCompactToL2CLM (ε := fun _ ↦ c) hε ''
      closedBall 0 ‖S 0‖)) :=
    hcomp.isCompact_closure_image_closedBall ‖S 0‖
  have hmem : ∀ n, u n ∈ closure (curlEpsDivCompactToL2CLM (ε := fun _ ↦ c) hε ''
      closedBall 0 ‖S 0‖) := fun n ↦
    subset_closure ⟨S n, mem_closedBall.mpr (by rw [dist_zero_right, hS_norm n]),
      by simp [S, curlEpsDivCompactToL2CLM_apply]⟩
  obtain ⟨v, -, φ, hφ_mono, htend⟩ := hK.tendsto_subseq hmem
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0_ne
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ‖u 0‖ hpos
  have hlt : dist (u (φ N)) (u (φ (N + 1))) < ‖u 0‖ := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hge : ‖u 0‖ ≤ dist (u (φ N)) (u (φ (N + 1))) :=
    hu_dist (hφ_mono (Nat.lt_succ_self N)).ne
  linarith

/-- Unbounded-domain sharpness counterexample on the open upper half-space
$\mathbb{R}^3_+ = \{x \in \mathbb{R}^3 : x_3 > 0\}$ with unit permittivity $\varepsilon \equiv 1$:
`curlEpsDivCompactToL2CLM` fails to be a compact operator. -/
theorem not_isCompactOperator_curlEpsDivCompactToL2CLM_upperHalfSpace
    (hε : MemLp (fun _ : Euclid3 ↦ ((1 : ℝ) : ℂ)) ∞
      (volume.restrict (euclideanUpperHalfSpace 3))) :
    ¬ IsCompactOperator (curlEpsDivCompactToL2CLM (ε := fun _ ↦ 1) hε) :=
  not_isCompactOperator_curlEpsDivCompactToL2CLM_upperHalfSpace_const 1 hε

end DegeneratePermittivityAndUnboundedSharpness

end PaperLib.Analysis.LipschitzMaxwellRegularity
