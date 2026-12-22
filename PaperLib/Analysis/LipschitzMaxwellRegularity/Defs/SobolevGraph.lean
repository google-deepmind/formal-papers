module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional Curl and Divergence, Sobolev Jet Spaces, and Closed Graph Submodules

This module defines complex scalar and vector compactly supported smooth test spaces
(`IsSmoothCompactComplexTestOn`, `IsSmoothCompactVec3TestOn`), distributional curl, weighted and
unweighted divergence, and weak gradient relations (`HasWeakCurlOn`, `HasWeakEpsDivOn`,
`HasWeakDivOn`, `HasWeakGradScalarOn`), higher-order scalar and vector Sobolev $H^m$ jet spaces and
norms (`HasComplexSobolevJetScalarOn`, `HasComplexSobolevJetVecOn`, `sobolevHmNormSqOn`,
`sobolevHmNormOn`), homogeneous Dirichlet membership `MemComplexSobolevH01On` bridged directly to
`TauCeti.W1p0`, norm-closed Hilbert curl and divergence graph submodules (`hcurlGraphSubmodule`,
`hdivGraphSubmodule`), and explicit non-degenerate positive and negative witnesses for every
predicate.

## Main declarations

* `MeasureTheory.IsSmoothCompactComplexTestOn`, `MeasureTheory.IsSmoothCompactVec3TestOn`,
  `MeasureTheory.HasWeakCurlOn`, `MeasureTheory.HasWeakEpsDivOn`, `MeasureTheory.HasWeakDivOn`,
  `MeasureTheory.HasWeakGradScalarOn`.
* `MeasureTheory.HasComplexSobolevJetScalarOn`, `MeasureTheory.HasComplexSobolevJetVecOn`,
  `MeasureTheory.sobolevHmNormSqOn`, `MeasureTheory.sobolevHmNormOn`,
  `MeasureTheory.MemComplexSobolevH01On`,
  `MeasureTheory.memComplexSobolevH01On_of_isSmoothCompactSupportedOn`.
* `MeasureTheory.HCurlGraphAmbient`, `MeasureTheory.HDivGraphAmbient`,
  `MeasureTheory.hcurlGraphSubmodule`, `MeasureTheory.isClosed_hcurlGraphSubmodule`,
  `MeasureTheory.instCompleteSpaceHCurlGraphSubmodule`,
  `MeasureTheory.nontrivial_hcurlGraphSubmodule`, `MeasureTheory.hdivGraphSubmodule`,
  `MeasureTheory.isClosed_hdivGraphSubmodule`,
  `MeasureTheory.instCompleteSpaceHDivGraphSubmodule`,
  `MeasureTheory.nontrivial_hdivGraphSubmodule`.
* `MeasureTheory.exists_not_ae_zero_isSmoothCompactComplexTestOn`,
  `MeasureTheory.not_isSmoothCompactComplexTestOn_const_one_ball`,
  `MeasureTheory.exists_not_ae_zero_isSmoothCompactVec3TestOn`,
  `MeasureTheory.not_isSmoothCompactVec3TestOn_const_e0_ball`,
  `MeasureTheory.exists_not_ae_zero_hasWeakCurlOn`,
  `MeasureTheory.not_hasWeakCurlOn_zero_const_e0`,
  `MeasureTheory.exists_not_ae_zero_hasWeakEpsDivOn`,
  `MeasureTheory.not_hasWeakEpsDivOn_zero_const_one`,
  `MeasureTheory.exists_not_ae_zero_hasWeakDivOn`,
  `MeasureTheory.not_hasWeakDivOn_zero_const_one`,
  `MeasureTheory.exists_not_ae_zero_hasWeakGradScalarOn`,
  `MeasureTheory.not_hasWeakGradScalarOn_zero_const_e0`,
  `MeasureTheory.exists_not_ae_zero_hasComplexSobolevJetScalarOn`,
  `MeasureTheory.not_hasComplexSobolevJetScalarOn_const_one_univ`,
  `MeasureTheory.exists_not_ae_zero_memComplexSobolevH01On`,
  `MeasureTheory.not_memComplexSobolevH01On_const_one_univ`,
  `MeasureTheory.exists_not_ae_zero_hasComplexSobolevJetVecOn`,
  `MeasureTheory.not_hasComplexSobolevJetVecOn_const_e0_univ`.
-/

@[expose] public section

namespace MeasureTheory

section DistributionalCurlDivAndSobolevJets

open Filter Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace
variable {Ω : Set Euclid3}
/-- Smooth compactly supported complex scalar test predicate $C_c^\infty(\Omega; \mathbb{C})$. -/
def IsSmoothCompactComplexTestOn (Ω : Set Euclid3) (ψ : Euclid3 → ℂ) : Prop :=
  IsSmoothCompactSupportedOn Ω (fun x ↦ (ψ x).re) ∧ IsSmoothCompactSupportedOn Ω (fun x ↦ (ψ x).im)

/-- Real-and-imaginary characterization of `IsSmoothCompactComplexTestOn`. -/
@[simp, grind =] lemma isSmoothCompactComplexTestOn_iff {ψ : Euclid3 → ℂ} :
    IsSmoothCompactComplexTestOn Ω ψ ↔ IsSmoothCompactSupportedOn Ω (fun x ↦ (ψ x).re) ∧
        IsSmoothCompactSupportedOn Ω (fun x ↦ (ψ x).im) := Iff.rfl

/-- Smooth compactly supported complex vector test predicate $C_c^\infty(\Omega; \mathbb{C}^3)$. -/
def IsSmoothCompactVec3TestOn (Ω : Set Euclid3) (Φ : Euclid3 → Vec3C) : Prop :=
  ∀ j : Fin 3, IsSmoothCompactComplexTestOn Ω (fun x ↦ Φ x j)

/-- Coordinatewise characterization of `IsSmoothCompactVec3TestOn`. -/
@[simp, grind =] lemma isSmoothCompactVec3TestOn_iff {Φ : Euclid3 → Vec3C} :
    IsSmoothCompactVec3TestOn Ω Φ ↔
      ∀ j : Fin 3, IsSmoothCompactComplexTestOn Ω (fun x ↦ Φ x j) := Iff.rfl

/-- Smoothness $C^\infty(\mathbb{R}^3; \mathbb{C})$ of `IsSmoothCompactComplexTestOn` elements. -/
lemma contDiff_of_isSmoothCompactComplexTestOn {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn Ω ψ) : ContDiff ℝ ∞ ψ := by
  have heq : ψ = fun x ↦ ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [heq]; exact (Complex.ofRealCLM.contDiff.comp hψ.1.2.1).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ.2.2.1))

/-- Compact support of any scalar test function satisfying `IsSmoothCompactComplexTestOn`. -/
lemma hasCompactSupport_of_isSmoothCompactComplexTestOn {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn Ω ψ) : HasCompactSupport ψ := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hψ.1.1.isCompact.union hψ.2.1.isCompact) fun x hx ↦ ?_
  rw [Function.mem_support] at hx; by_contra hnot; exact hx (Complex.ext
    (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (ψ y).re) fun hm ↦ hnot (Or.inl hm))
    (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (ψ y).im) fun hm ↦ hnot (Or.inr hm)))

/-- $L^2(\Omega)$ integrability of any scalar test function in `IsSmoothCompactComplexTestOn`. -/
lemma memLp_of_isSmoothCompactComplexTestOn {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn Ω ψ) : MemLp ψ 2 (volume.restrict Ω) :=
  ((contDiff_of_isSmoothCompactComplexTestOn hψ).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_of_isSmoothCompactComplexTestOn hψ)).restrict Ω

/-- $L^2(\Omega)$ integrability of `classicalGradScalar3C ψ` for scalar test functions $\psi$. -/
lemma memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn Ω ψ) :
    MemLp (classicalGradScalar3C ψ) 2 (volume.restrict Ω) := by
  have hdiff := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hψ_supp := hasCompactSupport_of_isSmoothCompactComplexTestOn hψ
  have hgrad_cont : Continuous (classicalGradScalar3C ψ) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_partialDerivComplex hdiff))
  have hgrad_supp : HasCompactSupport (classicalGradScalar3C ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun j : Fin 3 ↦
        (hasCompactSupport_partialDerivComplex hψ_supp j).isCompact) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext j
    rw [classicalGradScalar3C_apply]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨j, hm⟩)
  exact (hgrad_cont.memLp_of_hasCompactSupport hgrad_supp).restrict Ω

/-- $L^2(\Omega)$ integrability of any vector test field satisfying `IsSmoothCompactVec3TestOn`. -/
lemma memLp_of_isSmoothCompactVec3TestOn {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn Ω Φ) : MemLp Φ 2 (volume.restrict Ω) := by
  have hΦ_cont : Continuous Φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    (contDiff_of_isSmoothCompactComplexTestOn (hΦ j)).continuous)
  have hΦ_supp : HasCompactSupport Φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun j : Fin 3 ↦
        (hasCompactSupport_of_isSmoothCompactComplexTestOn (hΦ j)).isCompact) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext j
    exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ Φ y j) fun hm ↦
      hnot (mem_iUnion.mpr ⟨j, hm⟩)
  exact (hΦ_cont.memLp_of_hasCompactSupport hΦ_supp).restrict Ω

/-- $L^2(\Omega)$ integrability of `classicalCurlVec3C Φ` for vector test fields $\Phi$. -/
lemma memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn Ω Φ) : MemLp (classicalCurlVec3C Φ) 2 (volume.restrict Ω) := by
  have hcurl_cont : Continuous (classicalCurlVec3C Φ) :=
    (contDiff_classicalCurlVec3C (contDiff_piLp' 2 fun j ↦
      contDiff_of_isSmoothCompactComplexTestOn (hΦ j))).continuous
  have hcurl_supp : HasCompactSupport (classicalCurlVec3C Φ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun p : Fin 3 × Fin 3 ↦
        (hasCompactSupport_partialDerivComplex
          (hasCompactSupport_of_isSmoothCompactComplexTestOn (hΦ p.2)) p.1).isCompact)
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx; by_contra hnot; apply hx
    have hcz (i j : Fin 3) : partialDerivComplex i (fun y ↦ Φ y j) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨(i, j), hm⟩)
    ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
      classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, hcz, sub_self]
  exact (hcurl_cont.memLp_of_hasCompactSupport hcurl_supp).restrict Ω

/-- Distributional weak curl $\nabla \times u = w$ on a subset $\Omega \subseteq \mathbb{R}^3$. -/
def HasWeakCurlOn (Ω : Set Euclid3) (u w : Euclid3 → Vec3C) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn w Ω volume ∧
  ∀ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn Ω Φ →
    ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ

/-- Distributional pairing characterization of `HasWeakCurlOn`. -/
@[simp, grind =] lemma hasWeakCurlOn_iff {u w : Euclid3 → Vec3C} : HasWeakCurlOn Ω u w ↔
      LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn w Ω volume ∧
      ∀ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn Ω Φ →
        ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ := Iff.rfl

/-- Distributional $\varepsilon$-weighted weak divergence $\mathrm{div}(\varepsilon u) = g$. -/
def HasWeakEpsDivOn (Ω : Set Euclid3) (ε : Euclid3 → ℝ)
    (u : Euclid3 → Vec3C) (g : Euclid3 → ℂ) : Prop :=
  LocallyIntegrableOn (fun x ↦ (ε x : ℂ) • u x) Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
  ∀ ψ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn Ω ψ →
    ∫ x in Ω, ⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ = -∫ x in Ω, star (g x) * ψ x

/-- Distributional pairing characterization of `HasWeakEpsDivOn`. -/
@[simp, grind =] lemma hasWeakEpsDivOn_iff {ε : Euclid3 → ℝ} {u : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ} : HasWeakEpsDivOn Ω ε u g ↔
      LocallyIntegrableOn (fun x ↦ (ε x : ℂ) • u x) Ω volume ∧ LocallyIntegrableOn g Ω volume ∧
      ∀ ψ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn Ω ψ →
        ∫ x in Ω, ⟪(ε x : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ =
          -∫ x in Ω, star (g x) * ψ x := Iff.rfl

/-- Unweighted distributional weak divergence $\mathrm{div}\,u = g$ on $\Omega$. -/
def HasWeakDivOn (Ω : Set Euclid3) (u : Euclid3 → Vec3C) (g : Euclid3 → ℂ) : Prop :=
  HasWeakEpsDivOn Ω (fun _ ↦ 1) u g

/-- Reduction of `HasWeakDivOn` to `HasWeakEpsDivOn` with unit weight $\varepsilon \equiv 1$. -/
@[simp, grind =] lemma hasWeakDivOn_iff {u : Euclid3 → Vec3C} {g : Euclid3 → ℂ} :
    HasWeakDivOn Ω u g ↔ HasWeakEpsDivOn Ω (fun _ ↦ 1) u g := Iff.rfl

/-- Weak spatial gradient $Dp : \mathbb{R}^3 \to \mathbb{C}^3$ of a scalar potential $p$. -/
def HasWeakGradScalarOn (Ω : Set Euclid3) (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C) : Prop :=
  ∀ k : Fin 3, HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) p (fun x ↦ Dp x k)

/-- Coordinatewise weak partial derivative characterization of `HasWeakGradScalarOn`. -/
@[simp, grind =] lemma hasWeakGradScalarOn_iff {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C} :
    HasWeakGradScalarOn Ω p Dp ↔
      ∀ k : Fin 3, HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) p (fun x ↦ Dp x k) := Iff.rfl

/-- Higher-order complex scalar Sobolev $H^m(\Omega; \mathbb{C})$ jet predicate. -/
def HasComplexSobolevJetScalarOn (Ω : Set Euclid3) (m : ℕ) (u : Euclid3 → ℂ)
    (U : multiIndicesLe 3 m → Euclid3 → ℂ) : Prop :=
  (∀ α : multiIndicesLe 3 m,
    HasComplexMultiIndexWeakDeriv Ω α.val u (U α) ∧ MemLp (U α) 2 (volume.restrict Ω)) ∧
  U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u

/-- Unfolding characterization of `HasComplexSobolevJetScalarOn`. -/
@[simp, grind =] lemma hasComplexSobolevJetScalarOn_iff {m : ℕ} {u : Euclid3 → ℂ}
    {U : multiIndicesLe 3 m → Euclid3 → ℂ} :
    HasComplexSobolevJetScalarOn Ω m u U ↔ (∀ α : multiIndicesLe 3 m,
        HasComplexMultiIndexWeakDeriv Ω α.val u (U α) ∧ MemLp (U α) 2 (volume.restrict Ω)) ∧
      U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u := Iff.rfl

/-- Higher-order complex vector Sobolev $\mathbf{H}^m(\Omega; \mathbb{C}^3)$ jet predicate. -/
def HasComplexSobolevJetVecOn (Ω : Set Euclid3) (m : ℕ) (u : Euclid3 → Vec3C)
    (U : multiIndicesLe 3 m → Euclid3 → Vec3C) : Prop :=
  (∀ (α : multiIndicesLe 3 m) (j : Fin 3),
    HasComplexMultiIndexWeakDeriv Ω α.val (fun x ↦ u x j) (fun x ↦ U α x j)) ∧
  (∀ α : multiIndicesLe 3 m, MemLp (U α) 2 (volume.restrict Ω)) ∧
  U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u

/-- Unfolding characterization of `HasComplexSobolevJetVecOn`. -/
@[simp, grind =] lemma hasComplexSobolevJetVecOn_iff {m : ℕ} {u : Euclid3 → Vec3C}
    {U : multiIndicesLe 3 m → Euclid3 → Vec3C} :
    HasComplexSobolevJetVecOn Ω m u U ↔ (∀ (α : multiIndicesLe 3 m) (j : Fin 3),
        HasComplexMultiIndexWeakDeriv Ω α.val (fun x ↦ u x j) (fun x ↦ U α x j)) ∧
      (∀ α : multiIndicesLe 3 m, MemLp (U α) 2 (volume.restrict Ω)) ∧
      U ⟨0, by simp⟩ =ᵐ[volume.restrict Ω] u := Iff.rfl

/-- Squared $H^m(\Omega)$ Sobolev jet norm $\sum_{|\alpha| \le m} \|U_\alpha\|_{L^2(\Omega)}^2$. -/
noncomputable def sobolevHmNormSqOn {V : Type*} [NormedAddCommGroup V]
    (Ω : Set Euclid3) (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) : ℝ :=
  ∑ α : multiIndicesLe 3 m, lpNorm (U α) 2 (volume.restrict Ω) ^ 2

/-- Evaluation of `sobolevHmNormSqOn` as a finite sum of squared $L^2(\Omega)$ norms. -/
@[simp, grind =] lemma sobolevHmNormSqOn_apply {V : Type*} [NormedAddCommGroup V]
    (Ω : Set Euclid3) (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    sobolevHmNormSqOn Ω m U = ∑ α : multiIndicesLe 3 m, lpNorm (U α) 2 (volume.restrict Ω) ^ 2 :=
  rfl

/-- Nonnegativity of `sobolevHmNormSqOn`. -/
lemma sobolevHmNormSqOn_nonneg {V : Type*} [NormedAddCommGroup V]
    (Ω : Set Euclid3) (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    0 ≤ sobolevHmNormSqOn Ω m U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- $H^m(\Omega)$ Sobolev jet norm $(\sum_{|\alpha| \le m} \|U_\alpha\|_{L^2(\Omega)}^2)^{1/2}$. -/
noncomputable def sobolevHmNormOn {V : Type*} [NormedAddCommGroup V]
    (Ω : Set Euclid3) (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) : ℝ :=
  Real.sqrt (sobolevHmNormSqOn Ω m U)

/-- Evaluation of `sobolevHmNormOn` as the square root of `sobolevHmNormSqOn`. -/
@[simp, grind =] lemma sobolevHmNormOn_apply {V : Type*} [NormedAddCommGroup V]
    (Ω : Set Euclid3) (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    sobolevHmNormOn Ω m U = Real.sqrt (sobolevHmNormSqOn Ω m U) := rfl

/-- Nonnegativity of `sobolevHmNormOn`. -/
lemma sobolevHmNormOn_nonneg {V : Type*} [NormedAddCommGroup V]
    (Ω : Set Euclid3) (m : ℕ) (U : multiIndicesLe 3 m → Euclid3 → V) :
    0 ≤ sobolevHmNormOn Ω m U := Real.sqrt_nonneg _

/-- Homogeneous Dirichlet complex Sobolev membership $u \in H_0^1(\Omega; \mathbb{C})$ bridged
directly to `TauCeti.W1p0` on an open set $\Omega \subseteq \mathbb{R}^3$. -/
def MemComplexSobolevH01On (Ω : Set Euclid3) (u : Euclid3 → ℂ) : Prop :=
  ∃ (hΩ : IsOpen Ω) (u_re u_im : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2),
    (fun x ↦ (u x).re) =ᵐ[volume.restrict Ω] TauCeti.W1p0.valueL u_re ∧
    (fun x ↦ (u x).im) =ᵐ[volume.restrict Ω] TauCeti.W1p0.valueL u_im

/-- Unfolding characterization of `MemComplexSobolevH01On`. -/
@[simp, grind =] lemma memComplexSobolevH01On_iff {u : Euclid3 → ℂ} : MemComplexSobolevH01On Ω u ↔
      ∃ (hΩ : IsOpen Ω) (u_re u_im : TauCeti.W1p0 volume ⟨Ω, hΩ⟩ 2),
        (fun x ↦ (u x).re) =ᵐ[volume.restrict Ω] TauCeti.W1p0.valueL u_re ∧
        (fun x ↦ (u x).im) =ᵐ[volume.restrict Ω] TauCeti.W1p0.valueL u_im := Iff.rfl

/-- Every real test function $\chi \in C_c^\infty(\Omega; \mathbb{R})$ on open $\Omega$ belongs to
`MemComplexSobolevH01On` via `TauCeti.W1p.ofTestFunctionₗ`. -/
theorem memComplexSobolevH01On_of_isSmoothCompactSupportedOn (hΩ : IsOpen Ω) {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn Ω χ) : MemComplexSobolevH01On Ω (fun x ↦ (χ x : ℂ)) := by
  let U : Opens Euclid3 := ⟨Ω, hΩ⟩
  let phi : 𝓓(U, ℝ) := ⟨χ, hχ.2.1, hχ.1, hχ.2.2⟩
  let u_re : TauCeti.W1p0 volume U 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume U 2 phi, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  refine ⟨hΩ, u_re, 0, ?_, ?_⟩
  · refine (EventuallyEq.of_eq (funext fun x ↦ Complex.ofReal_re (χ x))).trans ?_
    rw [TauCeti.W1p0.valueL_apply]; exact (TauCeti.W1p.value_ofTestFunctionₗ_ae phi).symm
  · refine (EventuallyEq.of_eq (funext fun x ↦ Complex.ofReal_im (χ x))).trans ?_
    rw [map_zero]; exact (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm

end DistributionalCurlDivAndSobolevJets

section CurlAndDivGraphCompleteness

open Set
open scoped ENNReal InnerProductSpace
/-- Ambient $\ell^2$-product Hilbert space for the curl graph submodule. -/
abbrev HCurlGraphAmbient (Ω : Set Euclid3) : Type :=
  PiLp 2 fun _ : Fin 2 ↦ Lp Vec3C 2 (volume.restrict Ω)

/-- Ambient $\ell^2$-product Hilbert space for the divergence graph submodule. -/
abbrev HDivGraphAmbient (Ω : Set Euclid3) : Type :=
  WithLp 2 (Lp Vec3C 2 (volume.restrict Ω) × Lp ℂ 2 (volume.restrict Ω))

private lemma integral_conj_mul_eq_L2_inner {Ω : Set Euclid3} (w : Lp ℂ 2 (volume.restrict Ω))
    {ψ : Euclid3 → ℂ} (hmψ : MemLp ψ 2 (volume.restrict Ω)) :
    ∫ x in Ω, star (w x) * ψ x = ⟪w, hmψ.toLp ψ⟫_ℂ := by
  simpa [RCLike.inner_apply, mul_comm] using (L2.inner_toLp (𝕜 := ℂ) w hmψ).symm

/-- Complex-linear curl graph submodule $\mathcal{G}_{\mathrm{curl}}(\Omega)$ inside
`HCurlGraphAmbient Ω`. -/
noncomputable def hcurlGraphSubmodule (Ω : Set Euclid3) : Submodule ℂ (HCurlGraphAmbient Ω) where
  carrier := {P | HasWeakCurlOn Ω (P 0) (P 1)}
  zero_mem' := by
    refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ hΦ ↦ ?_⟩
    rw [(L2.inner_toLp _ (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ)).symm,
      (L2.inner_toLp _ (memLp_of_isSmoothCompactVec3TestOn hΦ)).symm]; simp
  add_mem' {P Q} hP hQ := by
    refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ hΦ ↦ ?_⟩
    have hmΦ := memLp_of_isSmoothCompactVec3TestOn hΦ
    have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ
    have hP_eq := hP.2.2 Φ hΦ; have hQ_eq := hQ.2.2 Φ hΦ
    rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ] at hP_eq hQ_eq ⊢
    simp only [PiLp.add_apply, inner_add_left, hP_eq, hQ_eq]
  smul_mem' c {P} hP := by
    refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ hΦ ↦ ?_⟩
    have hmΦ := memLp_of_isSmoothCompactVec3TestOn hΦ
    have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn hΦ
    have hP_eq := hP.2.2 Φ hΦ
    rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ] at hP_eq ⊢
    simp only [PiLp.smul_apply, inner_smul_left, hP_eq]

/-- Underlying carrier set of `hcurlGraphSubmodule`. -/
lemma hcurlGraphSubmodule_def (Ω : Set Euclid3) :
    (hcurlGraphSubmodule Ω : Set (HCurlGraphAmbient Ω)) = {P | HasWeakCurlOn Ω (P 0) (P 1)} := rfl

/-- Membership characterization for `hcurlGraphSubmodule`. -/
@[simp, grind =] lemma mem_hcurlGraphSubmodule_iff {Ω : Set Euclid3} {P : HCurlGraphAmbient Ω} :
    P ∈ hcurlGraphSubmodule Ω ↔ HasWeakCurlOn Ω (P 0) (P 1) := Iff.rfl

/-- Norm-closedness of `hcurlGraphSubmodule Ω` inside `HCurlGraphAmbient Ω`. -/
theorem isClosed_hcurlGraphSubmodule (Ω : Set Euclid3) :
    IsClosed (hcurlGraphSubmodule Ω : Set (HCurlGraphAmbient Ω)) := by
  have heq : (hcurlGraphSubmodule Ω : Set (HCurlGraphAmbient Ω)) =
      ⋂ Φ : {Φ : Euclid3 → Vec3C // IsSmoothCompactVec3TestOn Ω Φ}, {P : HCurlGraphAmbient Ω |
          ∫ x in Ω, ⟪(P 0) x, classicalCurlVec3C Φ.val x⟫_ℂ = ∫ x in Ω, ⟪(P 1) x, Φ.val x⟫_ℂ} := by
    ext P; simp only [SetLike.mem_coe, mem_hcurlGraphSubmodule_iff, mem_ofPred_eq, mem_iInter,
      hasWeakCurlOn_iff]
    exact ⟨fun h Φ ↦ h.2.2 Φ.val Φ.property, fun h ↦
      ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two,
        fun Φ hΦ ↦ h ⟨Φ, hΦ⟩⟩⟩
  rw [heq]; refine isClosed_iInter fun Φ ↦ ?_
  have hmΦ := memLp_of_isSmoothCompactVec3TestOn Φ.property
  have hmc := memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn Φ.property
  have h1 : (fun P : HCurlGraphAmbient Ω ↦ ∫ x in Ω, ⟪(P 0) x, classicalCurlVec3C Φ.val x⟫_ℂ) =
      fun P ↦ ⟪P 0, hmc.toLp _⟫_ℂ := funext fun P ↦ (L2.inner_toLp (P 0) hmc).symm
  have h2 : (fun P : HCurlGraphAmbient Ω ↦ ∫ x in Ω, ⟪(P 1) x, Φ.val x⟫_ℂ) =
      fun P ↦ ⟪P 1, hmΦ.toLp _⟫_ℂ := funext fun P ↦ (L2.inner_toLp (P 1) hmΦ).symm
  refine isClosed_eq ?_ ?_
  · rw [h1]; exact (PiLp.continuous_apply 2 _ 0).inner continuous_const
  · rw [h2]; exact (PiLp.continuous_apply 2 _ 1).inner continuous_const

/-- Hilbert completeness of the curl graph space `hcurlGraphSubmodule Ω`. -/
instance instCompleteSpaceHCurlGraphSubmodule (Ω : Set Euclid3) :
    CompleteSpace (hcurlGraphSubmodule Ω) := (isClosed_hcurlGraphSubmodule Ω).completeSpace_coe

/-- Complex-linear divergence graph submodule $\mathcal{G}_{\mathrm{div}}(\Omega)$ inside
`HDivGraphAmbient Ω`. -/
noncomputable def hdivGraphSubmodule (Ω : Set Euclid3) : Submodule ℂ (HDivGraphAmbient Ω) where
  carrier := {P | HasWeakDivOn Ω P.ofLp.1 P.ofLp.2}
  zero_mem' := by
    refine ⟨by simpa using Lp.locallyIntegrableOn (0 : HDivGraphAmbient Ω).ofLp.1 one_le_two,
      Lp.locallyIntegrableOn _ one_le_two, fun ψ hψ ↦ ?_⟩
    simp only [Complex.ofReal_one, one_smul]
    rw [← L2.inner_toLp _ (memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ),
      integral_conj_mul_eq_L2_inner _ (memLp_of_isSmoothCompactComplexTestOn hψ)]; simp
  add_mem' {P Q} hP hQ := by
    refine ⟨by simpa using Lp.locallyIntegrableOn (P + Q).ofLp.1 one_le_two,
      Lp.locallyIntegrableOn _ one_le_two, fun ψ hψ ↦ ?_⟩
    have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
    have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
    have hP_eq := hP.2.2 ψ hψ; have hQ_eq := hQ.2.2 ψ hψ
    simp only [Complex.ofReal_one, one_smul] at hP_eq hQ_eq ⊢
    rw [← L2.inner_toLp _ hmg, integral_conj_mul_eq_L2_inner _ hmψ] at hP_eq hQ_eq ⊢
    change ⟪P.ofLp.1 + Q.ofLp.1, hmg.toLp _⟫_ℂ = -⟪P.ofLp.2 + Q.ofLp.2, hmψ.toLp ψ⟫_ℂ
    rw [inner_add_left, inner_add_left, hP_eq, hQ_eq, neg_add]
  smul_mem' c {P} hP := by
    refine ⟨by simpa using Lp.locallyIntegrableOn (c • P).ofLp.1 one_le_two,
      Lp.locallyIntegrableOn _ one_le_two, fun ψ hψ ↦ ?_⟩
    have hmψ := memLp_of_isSmoothCompactComplexTestOn hψ
    have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn hψ
    have hP_eq := hP.2.2 ψ hψ
    simp only [Complex.ofReal_one, one_smul] at hP_eq ⊢
    rw [← L2.inner_toLp _ hmg, integral_conj_mul_eq_L2_inner _ hmψ] at hP_eq ⊢
    change ⟪c • P.ofLp.1, hmg.toLp _⟫_ℂ = -⟪c • P.ofLp.2, hmψ.toLp ψ⟫_ℂ
    rw [inner_smul_left, inner_smul_left, hP_eq, mul_neg]

/-- Underlying carrier set of `hdivGraphSubmodule`. -/
lemma hdivGraphSubmodule_def (Ω : Set Euclid3) : (hdivGraphSubmodule Ω : Set (HDivGraphAmbient Ω)) =
      {P | HasWeakDivOn Ω P.ofLp.1 P.ofLp.2} := rfl

/-- Membership characterization for `hdivGraphSubmodule`. -/
@[simp, grind =] lemma mem_hdivGraphSubmodule_iff {Ω : Set Euclid3} {P : HDivGraphAmbient Ω} :
    P ∈ hdivGraphSubmodule Ω ↔ HasWeakDivOn Ω P.ofLp.1 P.ofLp.2 := Iff.rfl

/-- Norm-closedness of `hdivGraphSubmodule Ω` inside `HDivGraphAmbient Ω`. -/
theorem isClosed_hdivGraphSubmodule (Ω : Set Euclid3) :
    IsClosed (hdivGraphSubmodule Ω : Set (HDivGraphAmbient Ω)) := by
  have heq : (hdivGraphSubmodule Ω : Set (HDivGraphAmbient Ω)) =
      ⋂ ψ : {ψ : Euclid3 → ℂ // IsSmoothCompactComplexTestOn Ω ψ}, {P : HDivGraphAmbient Ω |
          ∫ x in Ω, ⟪P.ofLp.1 x, classicalGradScalar3C ψ.val x⟫_ℂ =
            -∫ x in Ω, star (P.ofLp.2 x) * ψ.val x} := by
    ext P; simp only [SetLike.mem_coe, mem_hdivGraphSubmodule_iff, mem_ofPred_eq, mem_iInter,
      hasWeakDivOn_iff, hasWeakEpsDivOn_iff, Complex.ofReal_one, one_smul]
    exact ⟨fun h ψ ↦ h.2.2 ψ.val ψ.property, fun h ↦
      ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two,
        fun ψ hψ ↦ h ⟨ψ, hψ⟩⟩⟩
  rw [heq]; refine isClosed_iInter fun ψ ↦ ?_
  have hmψ := memLp_of_isSmoothCompactComplexTestOn ψ.property
  have hmg := memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn ψ.property
  have h1 : (fun P : HDivGraphAmbient Ω ↦ ∫ x in Ω, ⟪P.ofLp.1 x, classicalGradScalar3C ψ.val x⟫_ℂ) =
      fun P ↦ ⟪P.ofLp.1, hmg.toLp _⟫_ℂ := funext fun P ↦ (L2.inner_toLp P.ofLp.1 hmg).symm
  have h2 : (fun P : HDivGraphAmbient Ω ↦ -∫ x in Ω, star (P.ofLp.2 x) * ψ.val x) =
      fun P ↦ -⟪P.ofLp.2, hmψ.toLp ψ.val⟫_ℂ := funext fun P ↦
    congrArg Neg.neg (integral_conj_mul_eq_L2_inner P.ofLp.2 hmψ)
  refine isClosed_eq ?_ ?_
  · rw [h1]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℂ (Lp Vec3C 2 (volume.restrict Ω))
      (Lp ℂ 2 (volume.restrict Ω))).continuous.fst).inner continuous_const
  · rw [h2]
    exact (((WithLp.prodContinuousLinearEquiv 2 ℂ (Lp Vec3C 2 (volume.restrict Ω))
      (Lp ℂ 2 (volume.restrict Ω))).continuous.snd).inner continuous_const).neg

/-- Hilbert completeness of the divergence graph space `hdivGraphSubmodule Ω`. -/
instance instCompleteSpaceHDivGraphSubmodule (Ω : Set Euclid3) :
    CompleteSpace (hdivGraphSubmodule Ω) := (isClosed_hdivGraphSubmodule Ω).completeSpace_coe

end CurlAndDivGraphCompleteness

section WeakAndSobolevWitnesses

open Filter Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix
variable {Ω : Set Euclid3}
private lemma isSmoothCompactSupportedOn_zero (Ω : Set Euclid3) :
    IsSmoothCompactSupportedOn Ω (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp⟩

/-- Scalar multiplication of $e_0$ by a real smooth cutoff $\chi$ yields a vector test field. -/
lemma isSmoothCompactVec3TestOn_smul_single_zero {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn Ω χ) :
    IsSmoothCompactVec3TestOn Ω (fun x ↦ (χ x : ℂ) • EuclideanSpace.single 0 1) := fun j ↦ by
  fin_cases j <;> refine ⟨?_, by simpa [PiLp.single_apply] using isSmoothCompactSupportedOn_zero Ω⟩
  · simpa [PiLp.single_apply] using hχ
  all_goals simpa [PiLp.single_apply] using isSmoothCompactSupportedOn_zero Ω

/-- Positive non-degenerate witness for `IsSmoothCompactComplexTestOn` on nonempty open $\Omega$. -/
theorem exists_not_ae_zero_isSmoothCompactComplexTestOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ ψ : Euclid3 → ℂ, ¬ (ψ =ᵐ[volume.restrict Ω] 0) ∧ IsSmoothCompactComplexTestOn Ω ψ := by
  obtain ⟨χ, hχ, hχ_ne, _⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  exact ⟨fun x ↦ (χ x : ℂ),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ by simpa using congrArg Complex.re hx),
    by simpa using hχ, by simpa using isSmoothCompactSupportedOn_zero Ω⟩

/-- Negative non-tautology witness for `IsSmoothCompactComplexTestOn` on $B(0, 1)$. -/
theorem not_isSmoothCompactComplexTestOn_const_one_ball :
    ¬ IsSmoothCompactComplexTestOn (Metric.ball (0 : Euclid3) 1) (fun _ ↦ 1) := by
  rintro ⟨⟨_, _, hsub⟩, -⟩
  let p : Euclid3 := (2 : ℝ) • EuclideanSpace.single 0 1
  have hp : p ∈ Function.support (fun _ : Euclid3 ↦ ((1 : ℂ)).re) := by simp
  have hmem := hsub (subset_tsupport _ hp)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two,
    PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one, mul_one] at hmem; linarith

/-- Positive non-degenerate witness for `IsSmoothCompactVec3TestOn` on nonempty open $\Omega$. -/
theorem exists_not_ae_zero_isSmoothCompactVec3TestOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ Φ : Euclid3 → Vec3C, ¬ (Φ =ᵐ[volume.restrict Ω] 0) ∧ IsSmoothCompactVec3TestOn Ω Φ := by
  obtain ⟨χ, hχ, hχ_ne, _⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  exact ⟨fun x ↦ (χ x : ℂ) • EuclideanSpace.single 0 1,
    fun hae ↦ hχ_ne (hae.mono fun x hx ↦ by
      simpa [PiLp.single_apply] using congrArg (fun v : Vec3C ↦ (v 0).re) hx),
    isSmoothCompactVec3TestOn_smul_single_zero hχ⟩

/-- Negative non-tautology witness for `IsSmoothCompactVec3TestOn` on $B(0, 1)$. -/
theorem not_isSmoothCompactVec3TestOn_const_e0_ball :
    ¬ IsSmoothCompactVec3TestOn (Metric.ball (0 : Euclid3) 1) (fun _ ↦ EuclideanSpace.single 0 1) :=
  fun h ↦ not_isSmoothCompactComplexTestOn_const_one_ball (by simpa [PiLp.single_apply] using h 0)

private lemma setIntegral_ofReal_mul_partialDerivComplex {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {ψ : Euclid3 → ℂ} (hψ : IsSmoothCompactComplexTestOn Ω ψ) (j : Fin 3) :
    ∫ x in Ω, (χ x : ℂ) * partialDerivComplex j ψ x =
      -∫ x in Ω, (partialDerivReal j χ x : ℂ) * ψ x := by
  have hdiff := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hint_prod {a b : Euclid3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : IsSmoothCompactSupportedOn Ω b) :
      IntegrableOn (fun x ↦ ((a x * b x : ℝ) : ℂ)) Ω volume :=
    ((Complex.continuous_ofReal.comp (ha.continuous.mul hb.2.1.continuous)
      ).integrable_of_hasCompactSupport (hb.1.mul_left.comp_left Complex.ofReal_zero)).integrableOn
  have hibp_r := eq_neg_of_add_eq_zero_right
    (setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero j hχ1 hψ.1)
  have hibp_i := eq_neg_of_add_eq_zero_right
    (setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero j hχ1 hψ.2)
  have hlhs : (fun x ↦ (χ x : ℂ) * partialDerivComplex j ψ x) = fun x ↦
      ((χ x * partialDerivReal j (fun y ↦ (ψ y).re) x : ℝ) : ℂ) +
        Complex.I * ((χ x * partialDerivReal j (fun y ↦ (ψ y).im) x : ℝ) : ℂ) := by
    ext x; rw [partialDerivComplex_eq_re_add_I_im hdiff j x]; push_cast; ring
  have hrhs : (fun x ↦ (partialDerivReal j χ x : ℂ) * ψ x) = fun x ↦
      ((partialDerivReal j χ x * (ψ x).re : ℝ) : ℂ) +
        Complex.I * ((partialDerivReal j χ x * (ψ x).im : ℝ) : ℂ) := by
    ext x; nth_rw 1 [← Complex.re_add_im (ψ x)]; push_cast; ring
  have hcast (f : Euclid3 → ℝ) : (∫ x in Ω, (f x : ℂ)) = ((∫ x in Ω, f x : ℝ) : ℂ) :=
    integral_ofReal
  rw [hlhs, hrhs, integral_add (hint_prod hχ (hψ.1.partialDerivReal j))
      ((hint_prod hχ (hψ.2.partialDerivReal j)).const_mul Complex.I),
    integral_add (hint_prod (contDiff_partialDerivReal j hχ) hψ.1)
      ((hint_prod (contDiff_partialDerivReal j hχ) hψ.2).const_mul Complex.I),
    integral_const_mul, integral_const_mul, hcast, hcast, hcast, hcast, hibp_r, hibp_i]
  push_cast; ring

private lemma exists_memLp_not_ae_zero_hasWeakCurlOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u w : Euclid3 → Vec3C, MemLp u 2 (volume.restrict Ω) ∧ MemLp w 2 (volume.restrict Ω) ∧
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ ¬ (w =ᵐ[volume.restrict Ω] 0) ∧
      HasWeakCurlOn Ω u w := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  let u : Euclid3 → Vec3C := fun x ↦ (χ x : ℂ) • EuclideanSpace.single 0 1
  let w : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2
    ![0, (partialDerivReal 2 χ x : ℂ), -(partialDerivReal 1 χ x : ℂ)]
  have hu_cont : Continuous u :=
    (Complex.continuous_ofReal.comp hχ.2.1.continuous).smul continuous_const
  have hw_cont : Continuous w := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
    fin_cases j
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (contDiff_partialDerivReal 2 hχ.2.1).continuous
    · exact (Complex.continuous_ofReal.comp (contDiff_partialDerivReal 1 hχ.2.1).continuous).neg)
  have hu_lp : MemLp u 2 (volume.restrict Ω) :=
    memLp_of_isSmoothCompactVec3TestOn (isSmoothCompactVec3TestOn_smul_single_zero hχ)
  have hw_supp : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hasCompactSupport_partialDerivReal 2 hχ.1).isCompact.union
        (hasCompactSupport_partialDerivReal 1 hχ.1).isCompact) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext j
    fin_cases j
    · simp [w]
    · simp only [w, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply,
        Complex.ofReal_eq_zero]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inl hm)
    · simp only [w, Fin.reduceFinMk, Matrix.cons_val, PiLp.zero_apply, neg_eq_zero,
        Complex.ofReal_eq_zero]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr hm)
  refine ⟨u, w, hu_lp, (hw_cont.memLp_of_hasCompactSupport hw_supp).restrict Ω,
    fun hae ↦ hχ_ne (hae.mono fun x hx ↦ by
      simpa [u, PiLp.single_apply] using congrArg (fun v : Vec3C ↦ (v 0).re) hx),
    fun hae ↦ hd_ne 2 (hae.mono fun x hx ↦ by
      simpa [w] using congrArg (fun v : Vec3C ↦ (v 1).re) hx),
    hu_cont.locallyIntegrable.locallyIntegrableOn Ω,
    hw_cont.locallyIntegrable.locallyIntegrableOn Ω, fun Φ hΦ ↦ ?_⟩
  have hlhs : (fun x ↦ ⟪u x, classicalCurlVec3C Φ x⟫_ℂ) = fun x ↦
      (χ x : ℂ) * partialDerivComplex 1 (fun y ↦ Φ y 2) x -
        (χ x : ℂ) * partialDerivComplex 2 (fun y ↦ Φ y 1) x := by
    ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u, RCLike.inner_apply]; ring
  have hrhs : (fun x ↦ ⟪w x, Φ x⟫_ℂ) = fun x ↦
      (partialDerivReal 2 χ x : ℂ) * Φ x 1 - (partialDerivReal 1 χ x : ℂ) * Φ x 2 := by
    ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [w, RCLike.inner_apply]; ring
  have hint_l (i j : Fin 3) :
      IntegrableOn (fun x ↦ (χ x : ℂ) * partialDerivComplex i (fun y ↦ Φ y j) x) Ω volume :=
    (((Complex.continuous_ofReal.comp hχ.2.1.continuous).mul
      (continuous_partialDerivComplex (contDiff_of_isSmoothCompactComplexTestOn (hΦ j)) i)
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_partialDerivComplex
        (hasCompactSupport_of_isSmoothCompactComplexTestOn (hΦ j)) i).mul_left)).integrableOn
  have hint_r (i j : Fin 3) :
      IntegrableOn (fun x ↦ (partialDerivReal i χ x : ℂ) * Φ x j) Ω volume :=
    (((Complex.continuous_ofReal.comp (contDiff_partialDerivReal i hχ.2.1).continuous).mul
      (contDiff_of_isSmoothCompactComplexTestOn (hΦ j)).continuous
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_of_isSmoothCompactComplexTestOn (hΦ j)).mul_left)).integrableOn
  rw [hlhs, hrhs, integral_sub (hint_l 1 2) (hint_l 2 1), integral_sub (hint_r 2 1) (hint_r 1 2),
    setIntegral_ofReal_mul_partialDerivComplex hχ.2.1 (hΦ 2) 1,
    setIntegral_ofReal_mul_partialDerivComplex hχ.2.1 (hΦ 1) 2]; ring

/-- Positive non-degenerate witness for `HasWeakCurlOn` on any nonempty open $\Omega$. -/
theorem exists_not_ae_zero_hasWeakCurlOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u w : Euclid3 → Vec3C, ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ ¬ (w =ᵐ[volume.restrict Ω] 0) ∧
      HasWeakCurlOn Ω u w :=
  let ⟨u, w, _, _, hu, hw, hcurl⟩ := exists_memLp_not_ae_zero_hasWeakCurlOn hΩ hne
  ⟨u, w, hu, hw, hcurl⟩

/-- Non-vacuity witness: `hcurlGraphSubmodule Ω` is nontrivial on every nonempty open $\Omega$. -/
theorem nontrivial_hcurlGraphSubmodule (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    Nontrivial (hcurlGraphSubmodule Ω) := by
  obtain ⟨u, w, hu_lp, hw_lp, hu_ne, _, hcurl⟩ := exists_memLp_not_ae_zero_hasWeakCurlOn hΩ hne
  let P : HCurlGraphAmbient Ω := WithLp.toLp 2 ![hu_lp.toLp u, hw_lp.toLp w]
  have hP_mem : P ∈ hcurlGraphSubmodule Ω := by
    refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ hΦ ↦ ?_⟩
    have h0 : (P 0 : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] u := hu_lp.coeFn_toLp
    have h1 : (P 1 : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] w := hw_lp.coeFn_toLp
    calc ∫ x in Ω, ⟪(P 0) x, classicalCurlVec3C Φ x⟫_ℂ
      _ = ∫ x in Ω, ⟪u x, classicalCurlVec3C Φ x⟫_ℂ :=
        integral_congr_ae (h0.mono fun _ hx ↦ by dsimp only; rw [hx])
      _ = ∫ x in Ω, ⟪w x, Φ x⟫_ℂ := hcurl.2.2 Φ hΦ
      _ = ∫ x in Ω, ⟪(P 1) x, Φ x⟫_ℂ :=
        integral_congr_ae (h1.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  refine ⟨⟨0, (hcurlGraphSubmodule Ω).zero_mem⟩, ⟨P, hP_mem⟩, fun h ↦ hu_ne ?_⟩
  have h0 : hu_lp.toLp u = 0 := by
    simpa [P] using congrArg (fun z : hcurlGraphSubmodule Ω ↦
        (z.val : HCurlGraphAmbient Ω) 0) h.symm
  exact hu_lp.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero Vec3C 2 (volume.restrict Ω))

/-- Negative non-tautology witness for `HasWeakCurlOn`: $0$ does not have weak curl $e_0$. -/
theorem not_hasWeakCurlOn_zero_const_e0 (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ HasWeakCurlOn Ω 0 (fun _ ↦ EuclideanSpace.single 0 1) := by
  rintro ⟨_, _, htest⟩
  obtain ⟨χ, hχ, hpos⟩ := exists_cutoff_pos_integral hΩ hne
  let Φ : Euclid3 → Vec3C := fun x ↦ (χ x : ℂ) • EuclideanSpace.single 0 1
  have heq := htest Φ (isSmoothCompactVec3TestOn_smul_single_zero hχ)
  have hrhs : (∫ x in Ω, ⟪(EuclideanSpace.single 0 (1 : ℂ) : Vec3C), Φ x⟫_ℂ) =
      ((∫ x in Ω, χ x : ℝ) : ℂ) := by
    rw [show (fun x ↦ ⟪(EuclideanSpace.single 0 (1 : ℂ) : Vec3C), Φ x⟫_ℂ) =
        fun x ↦ Complex.ofReal (χ x) by ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [Φ]]
    exact integral_ofReal
  simp only [Pi.zero_apply, inner_zero_left, integral_zero] at heq
  rw [hrhs] at heq; exact (Complex.ofReal_eq_zero.mp heq.symm).not_gt hpos

private lemma exists_memLp_not_ae_zero_hasWeakEpsDivOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (u : Euclid3 → Vec3C) (g : Euclid3 → ℂ), MemLp u 2 (volume.restrict Ω) ∧
      MemLp g 2 (volume.restrict Ω) ∧ ¬ (u =ᵐ[volume.restrict Ω] 0) ∧
      ¬ (g =ᵐ[volume.restrict Ω] 0) ∧ HasWeakEpsDivOn Ω (fun _ ↦ κ) u g := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  let u : Euclid3 → Vec3C := fun x ↦ (χ x : ℂ) • EuclideanSpace.single 0 1
  let g : Euclid3 → ℂ := fun x ↦ ((κ * partialDerivReal 0 χ x : ℝ) : ℂ)
  have hu_c : Continuous u :=
    (Complex.continuous_ofReal.comp hχ.2.1.continuous).smul continuous_const
  have hu_cont : Continuous (fun x : Euclid3 ↦ (κ : ℂ) • u x) := hu_c.const_smul (κ : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp
    (continuous_const.mul (contDiff_partialDerivReal 0 hχ.2.1).continuous)
  have hu_lp : MemLp u 2 (volume.restrict Ω) :=
    memLp_of_isSmoothCompactVec3TestOn (isSmoothCompactVec3TestOn_smul_single_zero hχ)
  have hg_lp : MemLp g 2 (volume.restrict Ω) :=
    (hg_cont.memLp_of_hasCompactSupport
      (((hasCompactSupport_partialDerivReal 0 hχ.1).mul_left).comp_left
        Complex.ofReal_zero)).restrict Ω
  refine ⟨u, g, hu_lp, hg_lp,
    fun hae ↦ hχ_ne (hae.mono fun x hx ↦ by
      simpa [u, PiLp.single_apply] using congrArg (fun v : Vec3C ↦ (v 0).re) hx),
    fun hae ↦ hd_ne 0 (hae.mono fun x hx ↦ by
      have hre : κ * partialDerivReal 0 χ x = 0 := by simpa [g] using congrArg Complex.re hx
      exact (mul_eq_zero.mp hre).resolve_left hκ.ne'),
    hu_cont.locallyIntegrable.locallyIntegrableOn Ω,
    hg_cont.locallyIntegrable.locallyIntegrableOn Ω, fun ψ hψ ↦ ?_⟩
  have hlhs : (fun x ↦ ⟪(κ : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ) =
      fun x ↦ (κ : ℂ) * ((χ x : ℂ) * partialDerivComplex 0 ψ x) := by
    ext x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u, RCLike.inner_apply]; ring
  have hrhs : (fun x ↦ star (g x) * ψ x) =
      fun x ↦ (κ : ℂ) * ((partialDerivReal 0 χ x : ℂ) * ψ x) := by ext x; simp [g, mul_assoc]
  rw [hlhs, hrhs, integral_const_mul, integral_const_mul,
    setIntegral_ofReal_mul_partialDerivComplex hχ.2.1 hψ 0, mul_neg]

/-- Positive witness for `HasWeakEpsDivOn` on nonempty open $\Omega$ for $\kappa > 0$. -/
theorem exists_not_ae_zero_hasWeakEpsDivOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {κ : ℝ}
    (hκ : 0 < κ) : ∃ (u : Euclid3 → Vec3C) (g : Euclid3 → ℂ),
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ ¬ (g =ᵐ[volume.restrict Ω] 0) ∧
      HasWeakEpsDivOn Ω (fun _ ↦ κ) u g :=
  let ⟨u, g, _, _, hu, hg, hdiv⟩ := exists_memLp_not_ae_zero_hasWeakEpsDivOn hΩ hne hκ
  ⟨u, g, hu, hg, hdiv⟩

/-- Negative witness for `HasWeakEpsDivOn`: $0$ does not have $\varepsilon$-divergence $1$. -/
theorem not_hasWeakEpsDivOn_zero_const_one (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (ε : Euclid3 → ℝ) :
    ¬ HasWeakEpsDivOn Ω ε 0 (fun _ ↦ 1) := by
  rintro ⟨_, _, htest⟩
  obtain ⟨χ, hχ, hpos⟩ := exists_cutoff_pos_integral hΩ hne
  have hχ_c : IsSmoothCompactComplexTestOn Ω (fun x ↦ (χ x : ℂ)) :=
    ⟨by simpa using hχ, by simpa using isSmoothCompactSupportedOn_zero Ω⟩
  have heq := htest (fun x ↦ (χ x : ℂ)) hχ_c
  simp only [Pi.zero_apply, smul_zero, inner_zero_left, integral_zero, star_one, one_mul,
    eq_neg_iff_add_eq_zero, zero_add] at heq
  have hio : (∫ x in Ω, (χ x : ℂ)) = ((∫ x in Ω, χ x : ℝ) : ℂ) := integral_ofReal
  rw [hio] at heq; exact (Complex.ofReal_eq_zero.mp heq).not_gt hpos

/-- Positive non-degenerate witness for `HasWeakDivOn` on any nonempty open $\Omega$. -/
theorem exists_not_ae_zero_hasWeakDivOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ (u : Euclid3 → Vec3C) (g : Euclid3 → ℂ),
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ ¬ (g =ᵐ[volume.restrict Ω] 0) ∧ HasWeakDivOn Ω u g :=
  exists_not_ae_zero_hasWeakEpsDivOn hΩ hne zero_lt_one

/-- Non-vacuity witness: `hdivGraphSubmodule Ω` is nontrivial on every nonempty open $\Omega$. -/
theorem nontrivial_hdivGraphSubmodule (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    Nontrivial (hdivGraphSubmodule Ω) := by
  obtain ⟨u, g, hu_lp, hg_lp, hu_ne, _, hdiv⟩ :=
    exists_memLp_not_ae_zero_hasWeakEpsDivOn hΩ hne zero_lt_one
  let P : HDivGraphAmbient Ω := WithLp.toLp 2 (hu_lp.toLp u, hg_lp.toLp g)
  have hP_mem : P ∈ hdivGraphSubmodule Ω := by
    refine ⟨by simpa using Lp.locallyIntegrableOn P.ofLp.1 one_le_two,
      Lp.locallyIntegrableOn _ one_le_two, fun ψ hψ ↦ ?_⟩
    have h0 : (P.ofLp.1 : Euclid3 → Vec3C) =ᵐ[volume.restrict Ω] u := hu_lp.coeFn_toLp
    have h1 : (P.ofLp.2 : Euclid3 → ℂ) =ᵐ[volume.restrict Ω] g := hg_lp.coeFn_toLp
    calc ∫ x in Ω, ⟪((1 : ℝ) : ℂ) • P.ofLp.1 x, classicalGradScalar3C ψ x⟫_ℂ
      _ = ∫ x in Ω, ⟪((1 : ℝ) : ℂ) • u x, classicalGradScalar3C ψ x⟫_ℂ :=
        integral_congr_ae (h0.mono fun _ hx ↦ by dsimp only; rw [hx])
      _ = -∫ x in Ω, star (g x) * ψ x := hdiv.2.2 ψ hψ
      _ = -∫ x in Ω, star (P.ofLp.2 x) * ψ x :=
        congrArg Neg.neg (integral_congr_ae (h1.symm.mono fun _ hx ↦ by dsimp only; rw [hx]))
  refine ⟨⟨0, (hdivGraphSubmodule Ω).zero_mem⟩, ⟨P, hP_mem⟩, fun h ↦ hu_ne ?_⟩
  have h0 : hu_lp.toLp u = 0 := by
    simpa [P] using
      congrArg (fun z : hdivGraphSubmodule Ω ↦ (z.val : HDivGraphAmbient Ω).ofLp.1) h.symm
  exact hu_lp.coeFn_toLp.symm.trans (h0 ▸ Lp.coeFn_zero Vec3C 2 (volume.restrict Ω))

/-- Negative non-tautology witness for `HasWeakDivOn` on any nonempty open $\Omega$. -/
theorem not_hasWeakDivOn_zero_const_one (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ HasWeakDivOn Ω 0 (fun _ ↦ 1) := not_hasWeakEpsDivOn_zero_const_one hΩ hne (fun _ ↦ 1)

/-- Positive non-degenerate witness for `HasWeakGradScalarOn` on any nonempty open $\Omega$. -/
theorem exists_not_ae_zero_hasWeakGradScalarOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C), ¬ (p =ᵐ[volume.restrict Ω] 0) ∧
      ¬ (Dp =ᵐ[volume.restrict Ω] 0) ∧ HasWeakGradScalarOn Ω p Dp := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  refine ⟨fun x ↦ (χ x : ℂ), fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ by simpa using congrArg Complex.re hx),
    fun hae ↦ hd_ne 0 (hae.mono fun x hx ↦ by simpa using congrArg (fun v : Vec3C ↦ (v 0).re) hx),
    fun k ↦ ⟨?_, hasMultiIndexWeakDeriv_zero_fun Ω (unitMultiIndex k)⟩⟩
  have hwd := hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) (unitMultiIndex k) hχ.2.1
  rw [multiIndexPartialDeriv_unitMultiIndex] at hwd
  exact hwd.congr_ae (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_re _).symm))
    (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_re _).symm))

/-- Negative non-tautology witness for `HasWeakGradScalarOn` on any nonempty open $\Omega$. -/
theorem not_hasWeakGradScalarOn_zero_const_e0 (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ HasWeakGradScalarOn Ω 0 (fun _ ↦ EuclideanSpace.single 0 1) :=
  fun h ↦ not_hasComplexMultiIndexWeakDeriv_zero_one hΩ hne 0
    (by simpa [PiLp.single_apply] using h 0)

/-- Positive non-degenerate witness for `HasComplexSobolevJetScalarOn` at every order $m$. -/
theorem exists_not_ae_zero_hasComplexSobolevJetScalarOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (m : ℕ) : ∃ (u : Euclid3 → ℂ) (U : multiIndicesLe 3 m → Euclid3 → ℂ),
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ HasComplexSobolevJetScalarOn Ω m u U := by
  obtain ⟨χ, hχ, hχ_ne, _⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  let U : multiIndicesLe 3 m → Euclid3 → ℂ := fun α x ↦ (multiIndexPartialDeriv α.val χ x : ℂ)
  refine ⟨fun x ↦ (χ x : ℂ), U,
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ by simpa using congrArg Complex.re hx),
    ⟨fun α ↦ ⟨⟨?_, hasMultiIndexWeakDeriv_zero_fun Ω α.val⟩, ?_⟩,
      EventuallyEq.of_eq (funext fun x ↦ by simp [U])⟩⟩
  · exact (hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) α.val hχ.2.1).congr_ae
      (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_re _).symm))
      (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_re _).symm))
  · have hd_sc := hχ.multiIndexPartialDeriv α.val
    exact ((Complex.continuous_ofReal.comp hd_sc.2.1.continuous).memLp_of_hasCompactSupport
      (hd_sc.1.comp_left Complex.ofReal_zero)).restrict Ω

/-- Negative non-tautology witness for `HasComplexSobolevJetScalarOn` on $\mathbb{R}^3$. -/
theorem not_hasComplexSobolevJetScalarOn_const_one_univ (m : ℕ)
    (U : multiIndicesLe 3 m → Euclid3 → ℂ) :
    ¬ HasComplexSobolevJetScalarOn univ m (fun _ ↦ 1) U := by
  rintro ⟨hα, hae⟩
  have hm1 : MemLp (fun _ : Euclid3 ↦ (1 : ℂ)) 2 volume := by
    have hm0 := (hα ⟨0, by simp⟩).2; rw [Measure.restrict_univ] at hm0 hae; exact hm0.ae_eq hae
  rw [memLp_const_iff (by simp)] at hm1
  rcases hm1 with hzero | hlt
  · exact one_ne_zero hzero
  · exact absurd hlt (by simp)

/-- Positive non-degenerate witness for `MemComplexSobolevH01On` on nonempty open $\Omega$. -/
theorem exists_not_ae_zero_memComplexSobolevH01On (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : Euclid3 → ℂ, ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ MemComplexSobolevH01On Ω u := by
  obtain ⟨χ, hχ, hχ_ne, _⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  exact ⟨fun x ↦ (χ x : ℂ),
    fun hae ↦ hχ_ne (hae.mono fun _ hx ↦ by simpa using congrArg Complex.re hx),
    memComplexSobolevH01On_of_isSmoothCompactSupportedOn hΩ hχ⟩

/-- Negative witness for `MemComplexSobolevH01On`: $1 \notin H_0^1(\mathbb{R}^3; \mathbb{C})$. -/
theorem not_memComplexSobolevH01On_const_one_univ : ¬ MemComplexSobolevH01On univ (fun _ ↦ 1) := by
  rintro ⟨hΩ, u_re, -, hre_ae, -⟩
  have hm_val : MemLp (TauCeti.W1p0.valueL u_re) 2 (volume.restrict (⟨univ, hΩ⟩ : Opens Euclid3)) :=
    Lp.memLp (TauCeti.W1p0.valueL u_re)
  have hm_res : MemLp (fun _ : Euclid3 ↦ (1 : ℝ)) 2 (volume.restrict univ) :=
    hm_val.ae_eq hre_ae.symm
  rw [Measure.restrict_univ, memLp_const_iff (by simp)] at hm_res
  rcases hm_res with hzero | hlt
  · exact one_ne_zero hzero
  · exact absurd hlt (by simp)

/-- Positive non-degenerate witness for `HasComplexSobolevJetVecOn` at every order $m$. -/
theorem exists_not_ae_zero_hasComplexSobolevJetVecOn (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (m : ℕ) :
    ∃ (u : Euclid3 → Vec3C) (U : multiIndicesLe 3 m → Euclid3 → Vec3C),
      ¬ (u =ᵐ[volume.restrict Ω] 0) ∧ HasComplexSobolevJetVecOn Ω m u U := by
  obtain ⟨u₀, U₀, hu₀_ne, hjet⟩ := exists_not_ae_zero_hasComplexSobolevJetScalarOn hΩ hne m
  let u : Euclid3 → Vec3C := fun x ↦ u₀ x • EuclideanSpace.single 0 1
  let U : multiIndicesLe 3 m → Euclid3 → Vec3C := fun α x ↦ U₀ α x • EuclideanSpace.single 0 1
  have hzero_wd (α : multiIndicesLe 3 m) :
      HasComplexMultiIndexWeakDeriv Ω α.val (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨hasMultiIndexWeakDeriv_zero_fun Ω α.val, hasMultiIndexWeakDeriv_zero_fun Ω α.val⟩
  refine ⟨u, U, fun hae ↦ hu₀_ne (hae.mono fun x hx ↦ by
      simpa [u, PiLp.single_apply] using congrArg (fun v : Vec3C ↦ v 0) hx),
    ⟨fun α j ↦ ?_, fun α ↦ ?_, hjet.2.mono fun x hx ↦ by dsimp only [U, u]; rw [hx]⟩⟩
  · fin_cases j
    · simpa [u, U, PiLp.single_apply] using (hjet.1 α).1
    all_goals simpa [u, U, PiLp.single_apply] using hzero_wd α
  · exact ((ContinuousLinearMap.id ℂ ℂ).smulRight
      (EuclideanSpace.single 0 (1 : ℂ) : Vec3C)).comp_memLp' (hjet.1 α).2

/-- Negative non-tautology witness for `HasComplexSobolevJetVecOn` on $\mathbb{R}^3$. -/
theorem not_hasComplexSobolevJetVecOn_const_e0_univ (m : ℕ)
    (U : multiIndicesLe 3 m → Euclid3 → Vec3C) :
    ¬ HasComplexSobolevJetVecOn univ m (fun _ ↦ EuclideanSpace.single 0 1) U := by
  rintro ⟨hwd, hlp, hae⟩
  refine not_hasComplexSobolevJetScalarOn_const_one_univ m
    (fun α x ↦ U α x 0) ⟨fun α ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa [PiLp.single_apply] using hwd α 0
  · exact (EuclideanSpace.proj 0 : Vec3C →L[ℂ] ℂ).comp_memLp' (hlp α)
  · exact hae.mono fun x hx ↦ by
      simpa [PiLp.single_apply] using congrArg (fun v : Vec3C ↦ v 0) hx

end WeakAndSobolevWitnesses

end MeasureTheory
