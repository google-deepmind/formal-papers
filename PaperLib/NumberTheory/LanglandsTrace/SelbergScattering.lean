/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.ModularForms.Cusps
public import PaperLib.NumberTheory.ModularForms.UniformizerDescent

import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Cofinite One-Cusp Fuchsian Groups, Eisenstein Scattering, and Selberg Spectral Counting

Cusp-orbit, spectral, and meromorphic scattering theory on $\Gamma \le \mathrm{GL}_2(\mathbb{R})$:
single-cusp orbits at $\infty$, cofinite one-cusp Fuchsian groups, normalizer inclusions inside
$\mathrm{SL}_2(\mathbb{R})$, bottom-row totients $\mathcal{A}_{\mathcal{S}\mathcal{L}}(n) =
\varphi(n)$, general Gauss–Bonnet orbifold areas, rectangular contour boundaries and trace-kernel
continuity away from all real poles, Laplace spectral counting, and scattering zeros.

## Main declarations

- `PaperLib.AutomorphicForm.IsSingleCuspAtInfty`,
  `PaperLib.AutomorphicForm.isSingleCuspAtInfty_iff_card_cuspOrbits`,
  `PaperLib.AutomorphicForm.IsCofiniteOneCuspGroup`,
  `PaperLib.AutomorphicForm.IsBetweenGamma0AndNormalizer`,
  `PaperLib.AutomorphicForm.bottomRowCount`, `PaperLib.AutomorphicForm.bottomRowCount_SL2Z_natCast`,
  `PaperLib.AutomorphicForm.bottomRowDirichletTerm`,
  `PaperLib.AutomorphicForm.bottomRowDirichletSeries`.
- `PaperLib.AutomorphicForm.gaussBonnetVolume`,
  `PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume`,
  `PaperLib.AutomorphicForm.IsHyperbolicSignature`,
  `PaperLib.AutomorphicForm.IsOneCuspSignature`,
  `PaperLib.AutomorphicForm.rectBoundary`, `PaperLib.AutomorphicForm.halfRectBoundary`,
  `PaperLib.AutomorphicForm.symmRectBoundary`, `PaperLib.AutomorphicForm.rectContourIntegral`,
  `PaperLib.AutomorphicForm.polygonalContourIntegral`,
  `PaperLib.AutomorphicForm.IsRegularNonvanishingOn`,
  `PaperLib.AutomorphicForm.ellipticCKernelTerm`, `PaperLib.AutomorphicForm.selbergCFunction`,
  `PaperLib.AutomorphicForm.continuousAt_selbergCFunction`,
  `PaperLib.AutomorphicForm.continuousAt_rectContourIntegral_selbergCFunction`,
  `PaperLib.AutomorphicForm.continuousAt_polygonalContourIntegral_selbergCFunction`.
- `PaperLib.AutomorphicForm.smallEigenvalueCount`, `PaperLib.AutomorphicForm.quarterMultiplicity`,
  `PaperLib.AutomorphicForm.spectralCount`, `PaperLib.AutomorphicForm.IsLaplaceEigenvalueSeq`,
  `PaperLib.AutomorphicForm.IsEisensteinScatteringDet`,
  `PaperLib.AutomorphicForm.scatteringZeroCountInStrip`,
  `PaperLib.AutomorphicForm.scatteringZeroCount`,
  `PaperLib.AutomorphicForm.realScatteringDivisor`.

## References

- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. **20** (1956), 47–87,
  DOI `10.18311/jims/1956/16985`.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, American Mathematical Society, 2002, DOI `10.1090/gsm/053`.
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511609572`.
- Y. Motohashi, *Spectral Theory of the Riemann Zeta-Function*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511983399`.
-/

public section

namespace PaperLib.AutomorphicForm

section CuspGeometryAndBottomRowSeries
open Filter Matrix Matrix.SpecialLinearGroup MeasureTheory OnePoint Set Subgroup UpperHalfPlane
open scoped MatrixGroups Pointwise Topology

/-- Predicate that $\infty$ is a cusp of $\Gamma$ transitive on all cusps of $\Gamma$. -/
def IsSingleCuspAtInfty (Γ : Subgroup (GL (Fin 2) ℝ)) : Prop :=
  IsCusp (∞ : OnePoint ℝ) Γ ∧ ∀ c : OnePoint ℝ, IsCusp c Γ → ∃ g ∈ Γ, g • c = (∞ : OnePoint ℝ)

/-- Characterization of `PaperLib.AutomorphicForm.IsSingleCuspAtInfty`. -/
theorem isSingleCuspAtInfty_iff (Γ : Subgroup (GL (Fin 2) ℝ)) :
    IsSingleCuspAtInfty Γ ↔
      IsCusp (∞ : OnePoint ℝ) Γ ∧ ∀ c, IsCusp c Γ → ∃ g ∈ Γ, g • c = (∞ : OnePoint ℝ) :=
  Iff.rfl

/-- Under `IsSingleCuspAtInfty Γ`, $\infty$ is a cusp of $\Gamma$. -/
theorem IsSingleCuspAtInfty.isCusp_infty {Γ} (h : IsSingleCuspAtInfty Γ) :
    IsCusp (∞ : OnePoint ℝ) Γ := h.1

/-- Under `IsSingleCuspAtInfty Γ`, every cusp of $\Gamma$ lies in the $\Gamma$-orbit of $\infty$. -/
theorem IsSingleCuspAtInfty.exists_smul_eq_infty {Γ} (h : IsSingleCuspAtInfty Γ) {c : OnePoint ℝ}
    (hc : IsCusp c Γ) : ∃ g ∈ Γ, g • c = (∞ : OnePoint ℝ) := h.2 c hc

/-- `IsSingleCuspAtInfty Γ` holds iff $\infty$ is a cusp and `Nat.card (CuspOrbits Γ) = 1`. -/
theorem isSingleCuspAtInfty_iff_card_cuspOrbits (Γ : Subgroup (GL (Fin 2) ℝ)) :
    IsSingleCuspAtInfty Γ ↔ IsCusp (∞ : OnePoint ℝ) Γ ∧ Nat.card (CuspOrbits Γ) = 1 := by
  refine ⟨fun ⟨h_inf, htr⟩ ↦ ⟨h_inf, Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y ↦ ?_⟩,
    ⟨⟦⟨∞, h_inf⟩⟧⟩⟩⟩, fun ⟨h_inf, hcard⟩ ↦ ⟨h_inf, fun c hc ↦ ?_⟩⟩
  · rcases Quotient.exists_rep x with ⟨⟨cx, hcx⟩, rfl⟩
    rcases Quotient.exists_rep y with ⟨⟨cy, hcy⟩, rfl⟩
    obtain ⟨gx, hgx, hgx_eq⟩ := htr cx hcx; obtain ⟨gy, hgy, hgy_eq⟩ := htr cy hcy
    refine Quotient.sound ⟨⟨gx⁻¹ * gy, Γ.mul_mem (Γ.inv_mem hgx) hgy⟩, Subtype.ext ?_⟩
    change (gx⁻¹ * gy) • cy = cx; rw [mul_smul, hgy_eq, ← hgx_eq, inv_smul_smul]
  · obtain ⟨_, -⟩ := Nat.card_eq_one_iff_unique.mp hcard
    obtain ⟨⟨g, hg⟩, hg_eq⟩ := Quotient.exact
      (Subsingleton.elim (⟦⟨∞, h_inf⟩⟧ : CuspOrbits Γ) ⟦⟨c, hc⟩⟧)
    exact ⟨g, hg, congrArg Subtype.val hg_eq⟩

/-- The modular group $\mathcal{S}\mathcal{L}$ has a single cusp orbit represented by $\infty$. -/
theorem isSingleCuspAtInfty_SL2Z : IsSingleCuspAtInfty 𝒮ℒ :=
  ⟨isCusp_SL2Z_iff'.mpr ⟨1, by simp⟩, fun _ hc ↦ by
    obtain ⟨g, rfl⟩ := isCusp_SL2Z_iff'.mp hc
    exact ⟨(mapGL ℝ g)⁻¹, Subgroup.inv_mem _ ⟨g, rfl⟩, inv_smul_smul (mapGL ℝ g) ∞⟩⟩

/-- Discrete cofinite determinant-one Fuchsian group with a unit-width single cusp at $\infty$. -/
def IsCofiniteOneCuspGroup (Γ : Subgroup (GL (Fin 2) ℝ)) : Prop :=
  DiscreteTopology Γ ∧
    (∃ h : Γ.HasDetOne, @Subgroup.IsCofinite (@Subgroup.detOnePSLImage Γ h)) ∧
    IsSingleCuspAtInfty Γ ∧ Γ.strictWidthInfty = 1 ∧ Γ.widthInfty = 1

/-- Characterization of `PaperLib.AutomorphicForm.IsCofiniteOneCuspGroup`. -/
theorem isCofiniteOneCuspGroup_iff (Γ : Subgroup (GL (Fin 2) ℝ)) :
    IsCofiniteOneCuspGroup Γ ↔
      DiscreteTopology Γ ∧
        (∃ h : Γ.HasDetOne, @Subgroup.IsCofinite (@Subgroup.detOnePSLImage Γ h)) ∧
        IsSingleCuspAtInfty Γ ∧ Γ.strictWidthInfty = 1 ∧ Γ.widthInfty = 1 :=
  Iff.rfl

/-- A cofinite one-cusp Fuchsian group $\Gamma$ carries the discrete topology. -/
theorem IsCofiniteOneCuspGroup.discreteTopology {Γ} (h : IsCofiniteOneCuspGroup Γ) :
    DiscreteTopology Γ := h.1

/-- Every element of a cofinite one-cusp Fuchsian group $\Gamma$ has determinant $1$. -/
theorem IsCofiniteOneCuspGroup.hasDetOne {Γ} (h : IsCofiniteOneCuspGroup Γ) : Γ.HasDetOne :=
  h.2.1.1

/-- The projective image of a cofinite one-cusp Fuchsian group $\Gamma$ in
$\mathrm{PSL}_2(\mathbb{R})$ is cofinite (finite hyperbolic covolume). -/
theorem IsCofiniteOneCuspGroup.isCofinite {Γ} (h : IsCofiniteOneCuspGroup Γ) :
    @Subgroup.IsCofinite (@Subgroup.detOnePSLImage Γ h.hasDetOne) :=
  h.2.1.2

/-- A cofinite one-cusp Fuchsian group $\Gamma$ has a single cusp orbit at $\infty$. -/
theorem IsCofiniteOneCuspGroup.isSingleCuspAtInfty {Γ} (h : IsCofiniteOneCuspGroup Γ) :
    IsSingleCuspAtInfty Γ := h.2.2.1

/-- A cofinite one-cusp Fuchsian group $\Gamma$ has strict cusp width $1$ at $\infty$. -/
theorem IsCofiniteOneCuspGroup.strictWidthInfty_eq_one {Γ} (h : IsCofiniteOneCuspGroup Γ) :
    Γ.strictWidthInfty = 1 := h.2.2.2.1

/-- A cofinite one-cusp Fuchsian group $\Gamma$ has cusp width $1$ at $\infty$. -/
theorem IsCofiniteOneCuspGroup.widthInfty_eq_one {Γ} (h : IsCofiniteOneCuspGroup Γ) :
    Γ.widthInfty = 1 := h.2.2.2.2

/-- The modular group $\mathcal{S}\mathcal{L}$ is a cofinite one-cusp Fuchsian group. -/
theorem isCofiniteOneCuspGroup_SL2Z : IsCofiniteOneCuspGroup 𝒮ℒ := by
  refine ⟨Matrix.SpecialLinearGroup.discreteSpecialLinearGroupIntRange,
    ⟨inferInstance, Subgroup.isCofinite_detOnePSLImage 𝒮ℒ⟩,
    isSingleCuspAtInfty_SL2Z, Subgroup.strictWidthInfty_SL2Z, ?_⟩
  have hneg1 : (-1 : GL (Fin 2) ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rw [Subgroup.widthInfty, Subgroup.adjoinNegOne_eq_self_iff.mpr hneg1,
    Subgroup.strictWidthInfty_SL2Z]

-- Sharpness check: the infinite-covolume parabolic subgroup `⟨±T⟩` has discrete topology,
-- `HasDetOne`, `IsSingleCuspAtInfty`, and unit widths, yet fails `IsCofiniteOneCuspGroup`.
example :
    let Γ : Subgroup (GL (Fin 2) ℝ) :=
      (Subgroup.zpowers (mapGL ℝ ModularGroup.T)).adjoinNegOne
    DiscreteTopology Γ ∧ Γ.HasDetOne ∧ IsSingleCuspAtInfty Γ ∧
      Γ.strictWidthInfty = 1 ∧ Γ.widthInfty = 1 ∧ ¬ IsCofiniteOneCuspGroup Γ := by
  let Γ₀ : Subgroup (GL (Fin 2) ℝ) := Subgroup.zpowers (mapGL ℝ ModularGroup.T)
  let Γ : Subgroup (GL (Fin 2) ℝ) := Γ₀.adjoinNegOne
  have hT_eq : mapGL ℝ ModularGroup.T = Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T]
  have hΓ_el : ∀ g ∈ Γ, ∃ n : ℤ,
      g = Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) ∨
        g = -Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) := by
    intro g hg
    rcases Subgroup.mem_adjoinNegOne_iff.mp hg with hg0 | hg0
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg0
      refine ⟨n, Or.inl ?_⟩
      rw [hT_eq, ← AddChar.map_zsmul_eq_zpow]; simp
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg0
      refine ⟨n, Or.inr ?_⟩
      rw [← neg_neg g, ← hn, hT_eq, ← AddChar.map_zsmul_eq_zpow]; simp
  have hΓ_le : Γ ≤ 𝒮ℒ := fun g hg ↦ by
    rcases Subgroup.mem_adjoinNegOne_iff.mp hg with hg0 | hg0
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg0
      exact Subgroup.zpow_mem _ (MonoidHom.mem_range.mpr ⟨ModularGroup.T, rfl⟩) n
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg0
      have hneg1 : (-1 : GL (Fin 2) ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) :=
        ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      have hg_eq : g = -1 * (mapGL ℝ ModularGroup.T) ^ n := by
        calc g = -(-g) := (neg_neg g).symm
          _ = -((mapGL ℝ ModularGroup.T) ^ n) := by rw [hn]
          _ = -1 * _ := by simp
      rw [hg_eq]
      exact (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).mul_mem hneg1
        ((𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).zpow_mem (MonoidHom.mem_range.mpr ⟨ModularGroup.T, rfl⟩) n)
  have hdisc : DiscreteTopology Γ :=
    let _ : DiscreteTopology 𝒮ℒ := Matrix.SpecialLinearGroup.discreteSpecialLinearGroupIntRange
    Topology.IsEmbedding.discreteTopology
      ⟨Topology.IsInducing.of_comp (f := Subgroup.inclusion hΓ_le) (g := Subtype.val)
        (Continuous.subtype_mk continuous_subtypeVal _) continuous_subtypeVal
        Topology.IsInducing.subtypeVal, Subgroup.inclusion_injective hΓ_le⟩
  have hdet : Γ.HasDetOne :=
    { det_eq := fun hg ↦ (inferInstance : Subgroup.HasDetOne 𝒮ℒ).det_eq (hΓ_le hg) }
  have hsp : Γ.strictPeriods = AddSubgroup.zmultiples (1 : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [← Subgroup.strictPeriods_SL2Z]
      intro x hx
      rw [Subgroup.mem_strictPeriods_iff] at hx ⊢
      exact hΓ_le hx
    · rw [AddSubgroup.zmultiples_le, Subgroup.mem_strictPeriods_iff, ← hT_eq]
      exact Subgroup.le_adjoinNegOne _ (Subgroup.mem_zpowers _)
  have hdisc_sp : DiscreteTopology Γ.strictPeriods := by rw [hsp]; infer_instance
  have hsw : Γ.strictWidthInfty = 1 := by
    have hmul : AddSubgroup.zmultiples Γ.strictWidthInfty = AddSubgroup.zmultiples (1 : ℝ) := by
      rw [← @Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty Γ hdisc_sp, hsp]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmul ▸ AddSubgroup.mem_zmultiples _)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmul.symm ▸ AddSubgroup.mem_zmultiples _)
    simp only [zsmul_eq_mul, mul_one] at hk hm
    have hnn := Γ.strictWidthInfty_nonneg
    rcases Int.eq_one_or_neg_one_of_mul_eq_one'
        (by exact_mod_cast (show (m : ℝ) * (k : ℝ) = 1 by rw [hk, hm]) : m * k = 1) with
      ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simpa using hk.symm
    · linarith [show Γ.strictWidthInfty = -1 by simpa using hk.symm]
  have hw : Γ.widthInfty = 1 := by
    have hneg1 : (-1 : GL (Fin 2) ℝ) ∈ Γ := by
      rw [Subgroup.mem_adjoinNegOne_iff]; right; simp only [neg_neg]; exact Γ₀.one_mem
    rw [Subgroup.widthInfty, Subgroup.adjoinNegOne_eq_self_iff.mpr hneg1, hsw]
  have hpar_T : (mapGL ℝ ModularGroup.T).IsParabolic := by
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr⟩
      have h01 := congr_fun (congr_fun hr 0) 1
      simp [ModularGroup.coe_T] at h01
    · rw [Matrix.discr_fin_two]
      simp [Matrix.trace, ModularGroup.coe_T, Matrix.det_fin_two]
      norm_num
  have hsingle : IsSingleCuspAtInfty Γ := by
    have hinf : IsCusp (∞ : OnePoint ℝ) Γ :=
      ⟨mapGL ℝ ModularGroup.T, Subgroup.le_adjoinNegOne _ (Subgroup.mem_zpowers _), hpar_T, by
        rw [OnePoint.smul_infty_eq_self_iff]; simp [ModularGroup.coe_T]⟩
    refine ⟨hinf, fun c hc ↦ ?_⟩
    by_cases hc_inf : c = ∞
    · exact ⟨1, Γ.one_mem, by rw [hc_inf, one_smul]⟩
    · exfalso
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, c = (x : OnePoint ℝ) := by
        rcases c with _ | x
        · exact False.elim (hc_inf rfl)
        · exact ⟨x, rfl⟩
      obtain ⟨g, hg, hpar, hfix⟩ := hc
      obtain ⟨n, hn | hn⟩ := hΓ_el g hg
      · have hn0 : n ≠ 0 := by
          rintro rfl
          apply hpar.1
          refine ⟨1, ?_⟩
          ext i j; simp [hn]
        rw [hn, OnePoint.smul_some_eq_ite] at hfix
        simp only [Matrix.GeneralLinearGroup.upperRightHom_apply, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
          zero_mul, zero_add, one_ne_zero, ↓reduceIte, one_mul, div_one,
          OnePoint.some_eq_iff, add_eq_left, Int.cast_eq_zero] at hfix
        exact hn0 hfix
      · have hn0 : n ≠ 0 := by
          rintro rfl
          apply hpar.1
          refine ⟨-1, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [hn]
        have hneg_smul : (-Matrix.GeneralLinearGroup.upperRightHom (n : ℝ)) • (x : OnePoint ℝ) =
            (Matrix.GeneralLinearGroup.upperRightHom (n : ℝ)) • (x : OnePoint ℝ) := by simp
        rw [hn, hneg_smul, OnePoint.smul_some_eq_ite] at hfix
        simp only [Matrix.GeneralLinearGroup.upperRightHom_apply, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
          zero_mul, zero_add, one_ne_zero, ↓reduceIte, one_mul, div_one,
          OnePoint.some_eq_iff, add_eq_left, Int.cast_eq_zero] at hfix
        exact hn0 hfix
  have hncof : ¬ IsCofiniteOneCuspGroup Γ := fun hΓ ↦ by
    have hcof : @Subgroup.IsCofinite (@Subgroup.detOnePSLImage Γ hdet) := by
      simpa using hΓ.isCofinite
    have hUR_smul (n : ℤ) (z : UpperHalfPlane) :
        Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) • z = (n : ℝ) +ᵥ z := by
      have hTn : Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) =
          mapGL ℝ (ModularGroup.T ^ n) := by
        rw [map_zpow, hT_eq, ← AddChar.map_zsmul_eq_zpow]; simp
      rw [hTn]
      change (ModularGroup.T ^ n : SL(2, ℤ)) • z = (n : ℝ) +ᵥ z
      exact UpperHalfPlane.modular_T_zpow_smul z n
    have hp_eq : ∀ p : @Subgroup.detOnePSLImage Γ hdet, ∃ n : ℤ,
        (p : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) =
          Matrix.ProjectiveSpecialLinearGroup.upperRightHom (n : ℝ) := by
      intro p
      obtain ⟨g, hg, hp⟩ := @Subgroup.mem_detOnePSLImage_iff Γ hdet p |>.mp p.property
      obtain ⟨n, hn | hn⟩ := hΓ_el g hg
      · refine ⟨n, ?_⟩
        rw [← hp]
        apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
        intro z
        rw [Matrix.GLPos.toPSL_smul, TauCeti.UpperHalfPlane.upperRightHom_smul]
        have h1 : (⟨g, @Subgroup.HasDetOne.le_glPos Γ hdet g hg⟩ : GL(2, ℝ)⁺) • z = g • z := rfl
        rw [h1, hn, hUR_smul]
      · refine ⟨n, ?_⟩
        rw [← hp]
        apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
        intro z
        rw [Matrix.GLPos.toPSL_smul, TauCeti.UpperHalfPlane.upperRightHom_smul]
        have h1 : (⟨g, @Subgroup.HasDetOne.le_glPos Γ hdet g hg⟩ : GL(2, ℝ)⁺) • z = g • z := rfl
        rw [h1, hn]
        have hneg : (-Matrix.GeneralLinearGroup.upperRightHom (n : ℝ)) • z =
            (Matrix.GeneralLinearGroup.upperRightHom (n : ℝ)) • z := by simp
        rw [hneg, hUR_smul]
    have : Countable (@Subgroup.detOnePSLImage Γ hdet) :=
      Function.Injective.countable (f := fun p ↦ (hp_eq p).choose) fun p₁ p₂ h ↦
        Subtype.ext ((hp_eq p₁).choose_spec.trans
          ((congrArg (fun n : ℤ ↦ Matrix.ProjectiveSpecialLinearGroup.upperRightHom (n : ℝ))
            h).trans (hp_eq p₂).choose_spec.symm))
    let S : Set UpperHalfPlane := {z : UpperHalfPlane | 0 ≤ z.re ∧ z.re < 1}
    have hS_meas : NullMeasurableSet S volume :=
      (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).nullMeasurableSet
    have hS_disj : Pairwise fun p₁ p₂ : @Subgroup.detOnePSLImage Γ hdet ↦
        AEDisjoint volume (p₁ • S) (p₂ • S) := by
      intro p₁ p₂ hne
      refine Disjoint.aedisjoint (Set.disjoint_iff.mpr fun w ⟨hw₁, hw₂⟩ ↦ ?_)
      rcases hw₁ with ⟨z₁, hz₁, hw₁⟩
      rcases hw₂ with ⟨z₂, hz₂, hw₂⟩
      change p₁ • z₁ = w at hw₁
      change p₂ • z₂ = w at hw₂
      obtain ⟨n₁, hn₁⟩ := hp_eq p₁
      obtain ⟨n₂, hn₂⟩ := hp_eq p₂
      have hw1' : w = (n₁ : ℝ) +ᵥ z₁ := by
        rw [← hw₁, Subgroup.smul_def, hn₁, TauCeti.UpperHalfPlane.upperRightHom_smul]
      have hw2' : w = (n₂ : ℝ) +ᵥ z₂ := by
        rw [← hw₂, Subgroup.smul_def, hn₂, TauCeti.UpperHalfPlane.upperRightHom_smul]
      have hre := congrArg UpperHalfPlane.re (hw1'.symm.trans hw2')
      simp only [UpperHalfPlane.vadd_re] at hre
      have hn_eq : n₁ = n₂ := by
        have hd : ((n₁ - n₂ : ℤ) : ℝ) = z₂.re - z₁.re := by push_cast; linarith
        have h1 : (-1 : ℝ) < (n₁ - n₂ : ℤ) := by linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
        have h2 : ((n₁ - n₂ : ℤ) : ℝ) < 1 := by linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
        have h1Z : (-1 : ℤ) < n₁ - n₂ := by exact_mod_cast h1
        have h2Z : n₁ - n₂ < 1 := by exact_mod_cast h2
        omega
      exact hne (Subtype.ext (hn₁.trans (by rw [hn_eq, ← hn₂])))
    have hper : Γ.periods = AddSubgroup.zmultiples (1 : ℝ) :=
      @Subgroup.periods_eq_zmultiples_one_of_strictPeriods_of_le Γ hΓ_le hsp
    have hS_cov : ∀ᵐ z : UpperHalfPlane ∂volume,
        ∃ p : @Subgroup.detOnePSLImage Γ hdet, p • z ∈ S := by
      refine Filter.Eventually.of_forall fun z ↦ ?_
      let n : ℤ := -⌊z.re⌋
      have hn_per : (n : ℝ) ∈ Γ.periods :=
        hper ▸ AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩
      let p : @Subgroup.detOnePSLImage Γ hdet :=
        ⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom (n : ℝ),
          @Subgroup.mem_detOnePSLImage_upperRightHom_iff Γ hdet (n : ℝ) |>.mpr hn_per⟩
      refine ⟨p, ?_⟩
      change Matrix.ProjectiveSpecialLinearGroup.upperRightHom (n : ℝ) • z ∈ S
      rw [TauCeti.UpperHalfPlane.upperRightHom_smul]
      refine ⟨?_, ?_⟩
      · simp only [n, Int.cast_neg, UpperHalfPlane.vadd_re, neg_add_eq_sub, sub_nonneg]
        exact Int.floor_le z.re
      · simp only [n, Int.cast_neg, UpperHalfPlane.vadd_re, neg_add_eq_sub, sub_lt_iff_lt_add]
        simpa [add_comm] using Int.lt_floor_add_one z.re
    have hfd : IsFundamentalDomain (@Subgroup.detOnePSLImage Γ hdet) S volume :=
      ⟨hS_meas, hS_cov, hS_disj⟩
    have hcov := hfd.covolume_eq_volume volume
    have hne_top : volume S ≠ ⊤ := hcov ▸ hcof.covolume_ne_top
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne_top
    have hsub :
        {z : UpperHalfPlane | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ (1 / ((N : ℝ) + 1) : ℝ) < z.im} ⊆ S :=
      fun z hz ↦ hz.1
    have hvol := UpperHalfPlane.volume_setOf_re_mem_and_lt_im (Set.Ico (0 : ℝ) 1)
      (A := 1 / ((N : ℝ) + 1)) (by positivity)
    have hle : volume
        {z : UpperHalfPlane | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ (1 / ((N : ℝ) + 1) : ℝ) < z.im} ≤
        volume S := measure_mono hsub
    rw [hvol] at hle
    have hIco : volume (Set.Ico (0 : ℝ) 1) = 1 := by simp
    rw [hIco, one_mul, inv_div, div_one] at hle
    have hN1 : ((N + 1 : ℕ) : ENNReal) ≤ volume S := by
      rw [← ENNReal.ofReal_natCast (N + 1), Nat.cast_add, Nat.cast_one]
      exact hle
    have : (N : ENNReal) < volume S :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self N)) hN1
    exact not_lt_of_ge this.le hN
  exact ⟨hdisc, hdet, hsingle, hsw, hw, hncof⟩

/-- Predicate that $\Gamma \le \mathrm{GL}_2(\mathbb{R})$ lies between $\Gamma_0(N)$ ($N \ge 1$)
and the normalizer of $\Gamma_0(N)$ inside $\mathrm{SL}_2(\mathbb{R}) \hookrightarrow
\mathrm{GL}_2(\mathbb{R})$. -/
def IsBetweenGamma0AndNormalizer (N : ℕ) (Γ : Subgroup (GL (Fin 2) ℝ)) : Prop :=
  1 ≤ N ∧
    (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ ∧
    Γ ≤ (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ℝ)).range ⊓
      Subgroup.normalizer
        ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ))

/-- Characterization of `PaperLib.AutomorphicForm.IsBetweenGamma0AndNormalizer`. -/
theorem isBetweenGamma0AndNormalizer_iff (N : ℕ) (Γ : Subgroup (GL (Fin 2) ℝ)) :
    IsBetweenGamma0AndNormalizer N Γ ↔
      1 ≤ N ∧
        (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ ∧
        Γ ≤ (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ℝ)).range ⊓
          Subgroup.normalizer
            ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) :=
  Iff.rfl

/-- Under `IsBetweenGamma0AndNormalizer N Γ`, the level satisfies $1 \le N$. -/
theorem IsBetweenGamma0AndNormalizer.one_le {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (h : IsBetweenGamma0AndNormalizer N Γ) : 1 ≤ N := h.1

/-- Under `IsBetweenGamma0AndNormalizer N Γ`, $\Gamma_0(N) \le \Gamma$. -/
theorem IsBetweenGamma0AndNormalizer.gamma0_le {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (h : IsBetweenGamma0AndNormalizer N Γ) :
    (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ := h.2.1

/-- Under `IsBetweenGamma0AndNormalizer N Γ`, every element of $\Gamma$ has determinant $1$. -/
theorem IsBetweenGamma0AndNormalizer.hasDetOne {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (h : IsBetweenGamma0AndNormalizer N Γ) : Γ.HasDetOne where
  det_eq {_} hg := by
    obtain ⟨A, rfl⟩ := (h.2.2 hg).1
    simp

/-- Under `IsBetweenGamma0AndNormalizer N Γ`, $\Gamma$ normalizes $\Gamma_0(N)$. -/
theorem IsBetweenGamma0AndNormalizer.le_normalizer {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (h : IsBetweenGamma0AndNormalizer N Γ) :
    Γ ≤ Subgroup.normalizer
      ((↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) :=
  h.2.2.trans inf_le_right

/-- Any real scalar matrix $r I_2$ belonging to a group satisfying
`IsBetweenGamma0AndNormalizer N Γ` has $r \in \{-1, 1\}$. -/
theorem IsBetweenGamma0AndNormalizer.scalar_eq_pm_one {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (h : IsBetweenGamma0AndNormalizer N Γ) {r : ℝˣ}
    (hr : r • (1 : GL (Fin 2) ℝ) ∈ Γ) : r = 1 ∨ r = -1 := by
  have hdet := h.hasDetOne.det_eq hr
  have h1 : ((r • (1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 := by
    simpa using congrArg (fun u : ℝˣ ↦ (u : ℝ)) hdet
  rw [Matrix.det_fin_two] at h1
  have hdetR : (r : ℝ) ^ 2 = 1 := by simpa [Units.smul_def, sq] using h1
  rcases sq_eq_one_iff.mp hdetR with hr1 | hr1
  · exact Or.inl (Units.ext hr1)
  · exact Or.inr (Units.ext hr1)

/-- At level $N = 1$, $\mathcal{S}\mathcal{L}$ lies between $\Gamma_0(1)$ and its normalizer in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem isBetweenGamma0AndNormalizer_one_SL2Z : IsBetweenGamma0AndNormalizer 1 𝒮ℒ := by
  have hcoe : (↑(CongruenceSubgroup.Gamma0 1) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    change Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 1) = (mapGL ℝ).range
    rw [show CongruenceSubgroup.Gamma0 1 = ⊤ by ext g; simp [Subsingleton.elim (g 1 0 : ZMod 1) 0],
      MonoidHom.range_eq_map]
  refine ⟨le_rfl, by rw [hcoe], le_inf ?_ (by rw [hcoe]; exact Subgroup.le_normalizer)⟩
  rintro g ⟨γ, rfl⟩
  exact ⟨γ.map (algebraMap ℤ ℝ), by ext i j; simp [mapGL_coe_matrix]⟩

-- Sharpness check: adjoining `2 • 1` to `𝒮ℒ` preserves `Γ₀(1) ≤ Γ` and membership in the
-- `GL₂(ℝ)`-normalizer of `Γ₀(1)`, yet fails `IsBetweenGamma0AndNormalizer`.
example :
    let s : GL (Fin 2) ℝ := (Units.mk0 (2 : ℝ) two_ne_zero) • (1 : GL (Fin 2) ℝ)
    let Γ : Subgroup (GL (Fin 2) ℝ) := 𝒮ℒ ⊔ Subgroup.zpowers s
    (↑(CongruenceSubgroup.Gamma0 1) : Subgroup (GL (Fin 2) ℝ)) ≤ Γ ∧
      Γ ≤ Subgroup.normalizer
        ((↑(CongruenceSubgroup.Gamma0 1) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) ∧
      ¬ IsBetweenGamma0AndNormalizer 1 Γ := by
  let s : GL (Fin 2) ℝ := (Units.mk0 (2 : ℝ) two_ne_zero) • (1 : GL (Fin 2) ℝ)
  let Γ : Subgroup (GL (Fin 2) ℝ) := 𝒮ℒ ⊔ Subgroup.zpowers s
  have hs_cent : ∀ x : GL (Fin 2) ℝ, s * x = x * s := fun x ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s, Units.smul_def, Matrix.mul_apply] <;> ring
  have hs_norm : s ∈ Subgroup.normalizer
      ((↑(CongruenceSubgroup.Gamma0 1) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hconj : s * x * s⁻¹ = x := by rw [hs_cent x, mul_inv_cancel_right]
    rw [hconj]
  refine ⟨le_trans isBetweenGamma0AndNormalizer_one_SL2Z.gamma0_le le_sup_left,
    sup_le isBetweenGamma0AndNormalizer_one_SL2Z.le_normalizer (Subgroup.zpowers_le.mpr hs_norm),
    fun h ↦ ?_⟩
  have hs_mem : s ∈ Γ := (@le_sup_right (Subgroup (GL (Fin 2) ℝ)) _ _ _) (Subgroup.mem_zpowers s)
  rcases h.scalar_eq_pm_one hs_mem with h1 | hm1
  · have hval := congrArg (fun u : ℝˣ ↦ (u : ℝ)) h1
    norm_num at hval
  · have hval := congrArg (fun u : ℝˣ ↦ (u : ℝ)) hm1
    norm_num at hval

/-- Bottom-row multiplicity $\mathcal{A}_\Gamma(c) \in \mathbb{N}$ at $c \in \mathbb{R}$. -/
noncomputable def bottomRowCount (Γ : Subgroup (GL (Fin 2) ℝ)) (c : ℝ) : ℕ :=
  Nat.card {d : ℝ // 0 ≤ d ∧ d < c ∧
    ∃ g ∈ Γ, (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d}

/-- Defining formula for `PaperLib.AutomorphicForm.bottomRowCount`. -/
lemma bottomRowCount_def (Γ : Subgroup (GL (Fin 2) ℝ)) (c : ℝ) : bottomRowCount Γ c =
    Nat.card {d : ℝ // 0 ≤ d ∧ d < c ∧
      ∃ g ∈ Γ, (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c ∧
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d} := by
  rw [bottomRowCount]

/-- For $c \le 0$, the bottom-row multiplicity $\mathcal{A}_\Gamma(c)$ vanishes. -/
theorem bottomRowCount_of_nonpos (Γ : Subgroup (GL (Fin 2) ℝ)) {c : ℝ} (hc : c ≤ 0) :
    bottomRowCount Γ c = 0 := by
  rw [bottomRowCount_def, Nat.card_eq_zero]; exact Or.inl ⟨fun ⟨_, hd0, hdc, _⟩ ↦ by linarith⟩

/-- Vanishing of the bottom-row multiplicity $\mathcal{A}_\Gamma(0) = 0$. -/
@[simp, grind =] theorem bottomRowCount_zero (Γ : Subgroup (GL (Fin 2) ℝ)) :
    bottomRowCount Γ 0 = 0 := bottomRowCount_of_nonpos Γ le_rfl

/-- Vanishing of the bottom-row multiplicity for the trivial subgroup $\bot$. -/
@[simp, grind =] theorem bottomRowCount_bot (c : ℝ) : bottomRowCount ⊥ c = 0 := by
  rw [bottomRowCount_def, Nat.card_eq_zero]; refine Or.inl ⟨fun ⟨d, hd0, hdc, g, hg, hc_eq, _⟩ ↦ ?_⟩
  rw [Subgroup.mem_bot.mp hg] at hc_eq
  linarith [show ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 by simp]

/-- For every $n \in \mathbb{N}$, $\mathcal{A}_{\mathcal{S}\mathcal{L}}(n) = \varphi(n)$. -/
theorem bottomRowCount_SL2Z_natCast (n : ℕ) : bottomRowCount 𝒮ℒ (n : ℝ) = n.totient := by
  rw [bottomRowCount_def, Nat.totient_eq_card_coprime]
  have hmem (d : ℝ) : (0 ≤ d ∧ d < (n : ℝ) ∧ ∃ g ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)),
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (n : ℝ) ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d) ↔
      ∃ k ∈ Finset.filter n.Coprime (Finset.range n), (k : ℝ) = d := by
    constructor
    · rintro ⟨hd0, hdn, g, ⟨γ, rfl⟩, hc_eq, hd_eq⟩
      simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe,
        Int.coe_castRingHom, map_apply] at hc_eq hd_eq
      have hc_int : γ 1 0 = (n : ℤ) := by exact_mod_cast hc_eq
      have hd_nonneg : 0 ≤ γ 1 1 := by exact_mod_cast (hd_eq ▸ hd0)
      have hlt_z : γ 1 1 < (n : ℤ) := by exact_mod_cast (hd_eq ▸ hdn)
      have hdet := γ.prop; rw [Matrix.det_fin_two] at hdet
      change γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 at hdet; rw [hc_int] at hdet
      have hcop_z : IsCoprime (n : ℤ) (γ 1 1) := ⟨-γ 0 1, γ 0 0, by linear_combination hdet⟩
      have h1 : (γ 1 1 : ℤ) = ((γ 1 1).toNat : ℤ) := (Int.toNat_of_nonneg hd_nonneg).symm
      rw [h1] at hcop_z; refine ⟨(γ 1 1).toNat, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Nat.isCoprime_iff_coprime.mp hcop_z⟩, ?_⟩
      exact_mod_cast (show (((γ 1 1).toNat : ℤ) : ℝ) = d by rw [← h1, hd_eq])
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hk_r, hcop⟩ := Finset.mem_filter.mp hk
      refine ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr (Finset.mem_range.mp hk_r), ?_⟩
      obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop.symm
      let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![a, -b], ![(n : ℤ), (k : ℤ)]]
      let γ : SL(2, ℤ) := ⟨M, by
        rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination hab⟩
      refine ⟨mapGL ℝ γ, ⟨γ, rfl⟩, ?_, ?_⟩ <;>
        · simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe,
            Int.coe_castRingHom, map_apply]; simp [γ, M]
  let S : Finset ℝ := (Finset.filter n.Coprime (Finset.range n)).image Nat.cast
  have heq (d : ℝ) : (0 ≤ d ∧ d < (n : ℝ) ∧ ∃ g ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)),
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (n : ℝ) ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d) ↔
      d ∈ S := (hmem d).trans Finset.mem_image.symm
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_image_of_injective _ Nat.cast_injective]

/-- Summand $\mathcal{A}_\Gamma(c) c^{-2s}$ of the bottom-row Eisenstein Dirichlet series. -/
noncomputable def bottomRowDirichletTerm (Γ : Subgroup (GL (Fin 2) ℝ)) (s : ℂ)
    (c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0}) : ℂ :=
  (bottomRowCount Γ c.val : ℂ) * ((c.val : ℂ) ^ (-2 * s))

/-- Defining formula for `PaperLib.AutomorphicForm.bottomRowDirichletTerm`. -/
lemma bottomRowDirichletTerm_def (Γ : Subgroup (GL (Fin 2) ℝ)) (s : ℂ)
    (c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0}) :
    bottomRowDirichletTerm Γ s c = (bottomRowCount Γ c.val : ℂ) * ((c.val : ℂ) ^ (-2 * s)) := by
  rw [bottomRowDirichletTerm]

/-- At $s = 0$, the bottom-row Dirichlet term reduces to $\mathcal{A}_\Gamma(c)$. -/
@[simp, grind =] theorem bottomRowDirichletTerm_zero (Γ : Subgroup (GL (Fin 2) ℝ))
    (c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0}) :
    bottomRowDirichletTerm Γ 0 c = (bottomRowCount Γ c.val : ℂ) := by
  simp [bottomRowDirichletTerm_def]

/-- For $n > 0$, the modular bottom-row Dirichlet term evaluates to $\varphi(n) n^{-2s}$. -/
theorem bottomRowDirichletTerm_SL2Z_natCast (s : ℂ) {n : ℕ} (hn : 0 < n) :
    bottomRowDirichletTerm 𝒮ℒ s ⟨(n : ℝ), Nat.cast_pos.mpr hn, by
      rw [bottomRowCount_SL2Z_natCast]; exact (Nat.totient_pos.mpr hn).ne'⟩ =
      (n.totient : ℂ) * ((n : ℂ) ^ (-2 * s)) := by
  simp [bottomRowDirichletTerm_def, bottomRowCount_SL2Z_natCast]

/-- Bottom-row Dirichlet series $H_\Gamma(s) = \sum_{c > 0} \mathcal{A}_\Gamma(c) c^{-2s}$. -/
noncomputable def bottomRowDirichletSeries (Γ : Subgroup (GL (Fin 2) ℝ)) (s : ℂ) : ℂ :=
  ∑' c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0}, bottomRowDirichletTerm Γ s c

/-- Defining formula for `PaperLib.AutomorphicForm.bottomRowDirichletSeries`. -/
lemma bottomRowDirichletSeries_def (Γ : Subgroup (GL (Fin 2) ℝ)) (s : ℂ) :
    bottomRowDirichletSeries Γ s =
      ∑' c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0}, bottomRowDirichletTerm Γ s c := by
  rw [bottomRowDirichletSeries]

/-- Vanishing of the bottom-row Dirichlet series for the trivial subgroup $\bot$. -/
@[simp, grind =] theorem bottomRowDirichletSeries_bot (s : ℂ) :
    bottomRowDirichletSeries ⊥ s = 0 := by
  have : IsEmpty {x : ℝ // 0 < x ∧ bottomRowCount ⊥ x ≠ 0} :=
    ⟨fun c ↦ c.property.2 (bottomRowCount_bot c.val)⟩
  simp [bottomRowDirichletSeries_def]

end CuspGeometryAndBottomRowSeries

section HyperbolicSignatureAndTraceKernel
open Complex Filter MeasureTheory Metric OnePoint Set Subgroup
open scoped MatrixGroups Topology

/-- Gauss–Bonnet hyperbolic area
$2\pi\bigl(2g - 2 + k + \sum_{i} (1 - 1 / m_i)\bigr)$ for genus $g$, $k$ cusps, and elliptic
cone orders `ellipticOrders`. -/
noncomputable def gaussBonnetVolume (g k : ℕ) (ellipticOrders : List ℕ) : ℝ :=
  2 * Real.pi *
    (2 * (g : ℝ) - 2 + (k : ℝ) + (ellipticOrders.map fun m : ℕ ↦ 1 - 1 / (m : ℝ)).sum)

/-- Defining formula for `PaperLib.AutomorphicForm.gaussBonnetVolume`. -/
lemma gaussBonnetVolume_def (g k : ℕ) (ellipticOrders : List ℕ) :
    gaussBonnetVolume g k ellipticOrders =
      2 * Real.pi *
        (2 * ↑g - 2 + ↑k + (ellipticOrders.map fun m : ℕ ↦ 1 - 1 / (↑m : ℝ)).sum) := by
  rw [gaussBonnetVolume]

/-- Gauss–Bonnet area for a torsion-free surface of genus $g$ with $k$ cusps. -/
@[simp, grind =] theorem gaussBonnetVolume_nil (g k : ℕ) :
    gaussBonnetVolume g k [] = 2 * Real.pi * (2 * ↑g - 2 + ↑k) := by
  simp [gaussBonnetVolume_def]

/-- One-cusp Gauss–Bonnet hyperbolic area $2\pi\bigl(2g - 1 + \sum_{i} (1 - 1 / m_i)\bigr)$. -/
noncomputable abbrev oneCuspGaussBonnetVolume (g : ℕ) (ellipticOrders : List ℕ) : ℝ :=
  gaussBonnetVolume g 1 ellipticOrders

/-- Defining formula for `PaperLib.AutomorphicForm.oneCuspGaussBonnetVolume`. -/
lemma oneCuspGaussBonnetVolume_def (g : ℕ) (ellipticOrders : List ℕ) :
    oneCuspGaussBonnetVolume g ellipticOrders =
      2 * Real.pi * (2 * ↑g - 1 + (ellipticOrders.map fun m : ℕ ↦ 1 - 1 / (↑m : ℝ)).sum) := by
  rw [oneCuspGaussBonnetVolume, gaussBonnetVolume_def]; push_cast; ring_nf

/-- Gauss–Bonnet area for a torsion-free one-cusp surface of genus $g$. -/
theorem oneCuspGaussBonnetVolume_nil (g : ℕ) :
    oneCuspGaussBonnetVolume g [] = 2 * Real.pi * (2 * ↑g - 1) := by
  rw [oneCuspGaussBonnetVolume_def]; simp

/-- For the modular signature $(0; 2, 3)$, the Gauss–Bonnet hyperbolic area equals $\pi / 3$. -/
theorem oneCuspGaussBonnetVolume_modular :
    oneCuspGaussBonnetVolume 0 [2, 3] = Real.pi / 3 := by
  rw [oneCuspGaussBonnetVolume_def]; norm_num; ring

/-- Predicate that $(g, k; m_1, \dots, m_\ell)$ is a hyperbolic signature ($m_i \ge 2$ and
strictly positive Gauss–Bonnet area). -/
def IsHyperbolicSignature (g k : ℕ) (ellipticOrders : List ℕ) : Prop :=
  (∀ m ∈ ellipticOrders, 2 ≤ m) ∧ 0 < gaussBonnetVolume g k ellipticOrders

/-- Characterization of `PaperLib.AutomorphicForm.IsHyperbolicSignature`. -/
theorem isHyperbolicSignature_iff (g k : ℕ) (ellipticOrders : List ℕ) :
    IsHyperbolicSignature g k ellipticOrders ↔
      (∀ m ∈ ellipticOrders, 2 ≤ m) ∧ 0 < gaussBonnetVolume g k ellipticOrders :=
  Iff.rfl

/-- Every elliptic cone order in a valid hyperbolic signature is at least $2$. -/
theorem IsHyperbolicSignature.two_le_ellipticOrder {g k ellipticOrders}
    (h : IsHyperbolicSignature g k ellipticOrders) {m : ℕ} (hm : m ∈ ellipticOrders) :
    2 ≤ m := h.1 m hm

/-- A valid hyperbolic signature has strictly positive Gauss–Bonnet area. -/
theorem IsHyperbolicSignature.vol_pos {g k ellipticOrders}
    (h : IsHyperbolicSignature g k ellipticOrders) :
    0 < gaussBonnetVolume g k ellipticOrders := h.2

/-- Predicate that $(g; m_1, \dots, m_\ell)$ is a hyperbolic one-cusp signature. -/
abbrev IsOneCuspSignature (g : ℕ) (ellipticOrders : List ℕ) : Prop :=
  IsHyperbolicSignature g 1 ellipticOrders

/-- Characterization of `PaperLib.AutomorphicForm.IsOneCuspSignature`. -/
theorem isOneCuspSignature_iff (g : ℕ) (ellipticOrders : List ℕ) :
    IsOneCuspSignature g ellipticOrders ↔
      (∀ m ∈ ellipticOrders, 2 ≤ m) ∧ 0 < oneCuspGaussBonnetVolume g ellipticOrders :=
  Iff.rfl

/-- The modular signature $(0; 2, 3)$ satisfies `PaperLib.AutomorphicForm.IsOneCuspSignature`. -/
theorem isOneCuspSignature_modular : IsOneCuspSignature 0 [2, 3] := by
  change (∀ m ∈ [2, 3], 2 ≤ m) ∧ 0 < oneCuspGaussBonnetVolume 0 [2, 3]
  refine ⟨fun m hm ↦ ?_, by rw [oneCuspGaussBonnetVolume_modular]; positivity⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> omega

/-- The punctured sphere signature $(0, [])$ fails
`PaperLib.AutomorphicForm.IsOneCuspSignature`. -/
theorem not_isOneCuspSignature_nil : ¬ IsOneCuspSignature 0 [] := fun h ↦ by
  have hpos : 0 < oneCuspGaussBonnetVolume 0 [] := h.vol_pos
  rw [oneCuspGaussBonnetVolume_nil, Nat.cast_zero] at hpos
  linarith [Real.pi_pos]

/-- Polygonal contour integral along $a - iT \to b - iT \to b + iT \to a + iT$. -/
noncomputable def rectContourIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ σ : ℝ in a..b, f ((σ : ℂ) - (T : ℂ) * I)) +
    I * (∫ t : ℝ in (-T)..T, f ((b : ℂ) + (t : ℂ) * I)) -
    (∫ σ : ℝ in a..b, f ((σ : ℂ) + (T : ℂ) * I))

/-- Defining formula for `PaperLib.AutomorphicForm.rectContourIntegral`. -/
lemma rectContourIntegral_def (f : ℂ → ℂ) (a b T : ℝ) : rectContourIntegral f a b T =
    (∫ σ : ℝ in a..b, f (↑σ - ↑T * I)) + I * (∫ t : ℝ in (-T)..T, f (↑b + ↑t * I)) -
      (∫ σ : ℝ in a..b, f (↑σ + ↑T * I)) := by
  rw [rectContourIntegral]

/-- Vanishing of `PaperLib.AutomorphicForm.rectContourIntegral` for the zero integrand. -/
@[simp, grind =] theorem rectContourIntegral_zero_left (a b T : ℝ) :
    rectContourIntegral 0 a b T = 0 := by simp [rectContourIntegral_def]

/-- Vanishing of `PaperLib.AutomorphicForm.rectContourIntegral` at height $T = 0$. -/
@[simp, grind =] theorem rectContourIntegral_zero_height (f : ℂ → ℂ) (a b : ℝ) :
    rectContourIntegral f a b 0 = 0 := by simp [rectContourIntegral_def]

/-- Polygonal contour integral along $1/2 - iT \to A - iT \to A + iT \to 1/2 + iT$. -/
noncomputable abbrev polygonalContourIntegral (f : ℂ → ℂ) (A T : ℝ) : ℂ :=
  rectContourIntegral f (1 / 2) A T

/-- Defining formula for `PaperLib.AutomorphicForm.polygonalContourIntegral`. -/
lemma polygonalContourIntegral_def (f : ℂ → ℂ) (A T : ℝ) : polygonalContourIntegral f A T =
    (∫ σ : ℝ in (1 / 2 : ℝ)..A, f (↑σ - ↑T * I)) + I * (∫ t : ℝ in (-T)..T, f (↑A + ↑t * I)) -
      (∫ σ : ℝ in (1 / 2 : ℝ)..A, f (↑σ + ↑T * I)) := by
  rw [polygonalContourIntegral, rectContourIntegral_def]

/-- Vanishing of `PaperLib.AutomorphicForm.polygonalContourIntegral` for the zero integrand. -/
theorem polygonalContourIntegral_zero_left (A T : ℝ) :
    polygonalContourIntegral 0 A T = 0 := rectContourIntegral_zero_left (1 / 2) A T

/-- Vanishing of `PaperLib.AutomorphicForm.polygonalContourIntegral` at height $T = 0$. -/
theorem polygonalContourIntegral_zero_height (f : ℂ → ℂ) (A : ℝ) :
    polygonalContourIntegral f A 0 = 0 := rectContourIntegral_zero_height f (1 / 2) A

/-- Boundary $\partial R(a, b, T)$ of $[a, b] \times [-T, T]$ in $\mathbb{C}$. -/
def rectBoundary (a b T : ℝ) : Set ℂ :=
  {s : ℂ | (s.re ∈ Icc a b ∧ (s.im = -T ∨ s.im = T)) ∨
    ((s.re = a ∨ s.re = b) ∧ s.im ∈ Icc (-T) T)}

/-- Membership characterization for `PaperLib.AutomorphicForm.rectBoundary`. -/
theorem mem_rectBoundary_iff {a b T : ℝ} {s : ℂ} : s ∈ rectBoundary a b T ↔
    (s.re ∈ Icc a b ∧ (s.im = -T ∨ s.im = T)) ∨
      ((s.re = a ∨ s.re = b) ∧ s.im ∈ Icc (-T) T) := Iff.rfl

/-- Boundary $\partial R_{1/2}(A, T)$ of $[1/2, A] \times [-T, T]$ in $\mathbb{C}$. -/
noncomputable abbrev halfRectBoundary (A T : ℝ) : Set ℂ := rectBoundary (1 / 2) A T

/-- Membership characterization for `PaperLib.AutomorphicForm.halfRectBoundary`. -/
theorem mem_halfRectBoundary_iff {A T : ℝ} {s : ℂ} : s ∈ halfRectBoundary A T ↔
    (s.re ∈ Icc (1 / 2) A ∧ (s.im = -T ∨ s.im = T)) ∨
      ((s.re = 1 / 2 ∨ s.re = A) ∧ s.im ∈ Icc (-T) T) := Iff.rfl

/-- Boundary $\partial R(A, T)$ of $[1 - A, A] \times [-T, T]$ in $\mathbb{C}$. -/
noncomputable abbrev symmRectBoundary (A T : ℝ) : Set ℂ := rectBoundary (1 - A) A T

/-- Membership characterization for `PaperLib.AutomorphicForm.symmRectBoundary`. -/
theorem mem_symmRectBoundary_iff {A T : ℝ} {s : ℂ} : s ∈ symmRectBoundary A T ↔
    (s.re ∈ Icc (1 - A) A ∧ (s.im = -T ∨ s.im = T)) ∨
      ((s.re = 1 - A ∨ s.re = A) ∧ s.im ∈ Icc (-T) T) := Iff.rfl

/-- Predicate that $f : \mathbb{C} \to \mathbb{C}$ is complex-analytic and nonvanishing on $S$. -/
def IsRegularNonvanishingOn (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ s ∈ S, AnalyticAt ℂ f s ∧ f s ≠ 0

/-- Characterization of `PaperLib.AutomorphicForm.IsRegularNonvanishingOn`. -/
theorem isRegularNonvanishingOn_iff (f : ℂ → ℂ) (S : Set ℂ) :
    IsRegularNonvanishingOn f S ↔ ∀ s ∈ S, AnalyticAt ℂ f s ∧ f s ≠ 0 := Iff.rfl

/-- Nonzero constants are regular and nonvanishing on any `rectBoundary`. -/
theorem isRegularNonvanishingOn_const_rectBoundary {c : ℂ} (hc : c ≠ 0) (a b T : ℝ) :
    IsRegularNonvanishingOn (Function.const ℂ c) (rectBoundary a b T) :=
  fun _ _ ↦ ⟨analyticAt_const, hc⟩

/-- Nonzero constants are regular and nonvanishing on `halfRectBoundary` and `symmRectBoundary`. -/
theorem isRegularNonvanishingOn_const_rectBoundaries {c : ℂ} (hc : c ≠ 0) (A T : ℝ) :
    IsRegularNonvanishingOn (Function.const ℂ c) (halfRectBoundary A T ∪ symmRectBoundary A T) :=
  fun _ _ ↦ ⟨analyticAt_const, hc⟩

/-- Elliptic-cone summand in the Selberg geometric-parabolic kernel $\mathcal{C}(s)$. -/
noncomputable def ellipticCKernelTerm (m : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico 1 m,
    ((Real.pi : ℂ) / ((m : ℂ) * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ))) *
      (Complex.cos ((Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (s - 1 / 2)) /
        Complex.cos ((Real.pi : ℂ) * (s - 1 / 2)))

/-- Defining formula for `PaperLib.AutomorphicForm.ellipticCKernelTerm`. -/
lemma ellipticCKernelTerm_def (m : ℕ) (s : ℂ) : ellipticCKernelTerm m s = ∑ j ∈ Finset.Ico 1 m,
    ((Real.pi : ℂ) / (↑m * (Real.sin (Real.pi * ↑j / ↑m) : ℂ))) *
      (Complex.cos (↑Real.pi * (2 * ↑j / ↑m - 1) * (s - 1 / 2)) /
        Complex.cos (↑Real.pi * (s - 1 / 2))) := by
  rw [ellipticCKernelTerm]

/-- Vanishing of `PaperLib.AutomorphicForm.ellipticCKernelTerm` for order $m = 0$. -/
@[simp, grind =] theorem ellipticCKernelTerm_zero (s : ℂ) : ellipticCKernelTerm 0 s = 0 := by
  simp [ellipticCKernelTerm_def]

/-- Vanishing of `PaperLib.AutomorphicForm.ellipticCKernelTerm` for trivial order $m = 1$. -/
@[simp, grind =] theorem ellipticCKernelTerm_one (s : ℂ) : ellipticCKernelTerm 1 s = 0 := by
  simp [ellipticCKernelTerm_def]

/-- Selberg geometric-parabolic trace kernel $\mathcal{C}_{g, m}(s)$. -/
noncomputable def selbergCFunction (g : ℕ) (ellipticOrders : List ℕ) (s : ℂ) : ℂ :=
  (oneCuspGaussBonnetVolume g ellipticOrders : ℂ) * (s - 1 / 2) *
      Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) -
    (ellipticOrders.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum +
    2 * Complex.log 2 + Complex.digamma (1 / 2 + s) + Complex.digamma (3 / 2 - s)

/-- Pointwise evaluation of `PaperLib.AutomorphicForm.selbergCFunction` at $s \in \mathbb{C}$. -/
theorem selbergCFunction_apply (g : ℕ) (ellipticOrders : List ℕ) (s : ℂ) :
    selbergCFunction g ellipticOrders s =
      (oneCuspGaussBonnetVolume g ellipticOrders : ℂ) * (s - 1 / 2) *
        Complex.tan ((Real.pi : ℂ) * (s - 1 / 2)) -
        (ellipticOrders.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum +
        2 * Complex.log 2 + Complex.digamma (1 / 2 + s) + Complex.digamma (3 / 2 - s) := by
  rw [selbergCFunction]

private lemma continuousAt_digamma_of_ne_neg_nat {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    ContinuousAt Complex.digamma z := by
  have hG : AnalyticAt ℂ Complex.Gamma z :=
    (((analyticOnNhd_univ_iff_differentiable.mpr Complex.differentiable_one_div_Gamma) z
      trivial).inv (inv_ne_zero (Complex.Gamma_ne_zero hz))).congr
      (Filter.Eventually.of_forall fun w ↦ inv_inv (Complex.Gamma w))
  rw [Complex.digamma_def]
  exact hG.deriv.continuousAt.div hG.continuousAt (Complex.Gamma_ne_zero hz)

/-- The Selberg trace kernel $\mathcal{C}_{g, m}(s)$ is continuous at every $s \in \mathbb{C}$
outside its real poles $2s \in \mathbb{Z} \setminus \{1\}$ (i.e., $s \notin \mathbb{Z} \cup
\{k + 1 / 2 \mid k \in \mathbb{Z} \setminus \{0\}\}$). -/
theorem continuousAt_selbergCFunction (g : ℕ) (ellipticOrders : List ℕ) {s : ℂ}
    (hs : ∀ k : ℤ, k ≠ 1 → (2 : ℂ) * s ≠ (k : ℂ)) :
    ContinuousAt (selbergCFunction g ellipticOrders) s := by
  have hcos : Complex.cos ((Real.pi : ℂ) * (s - 1 / 2)) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
    have hs_eq : s = (1 + k : ℤ) := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by push_cast; linear_combination hk)
    exact hs (2 * (1 + k)) (by omega) (by rw [hs_eq]; push_cast; ring)
  have hd1 (m : ℕ) : 1 / 2 + s ≠ -(m : ℂ) := fun hm ↦
    hs (-(2 * (m : ℤ) + 1)) (by omega) (by push_cast; linear_combination 2 * hm)
  have hd2 (m : ℕ) : 3 / 2 - s ≠ -(m : ℂ) := fun hm ↦
    hs (2 * (m : ℤ) + 3) (by omega) (by push_cast; linear_combination -2 * hm)
  have htan : ContinuousAt (fun z : ℂ ↦ Complex.tan ((Real.pi : ℂ) * (z - 1 / 2))) s := by
    rw [show (fun z : ℂ ↦ Complex.tan ((Real.pi : ℂ) * (z - 1 / 2))) = fun z : ℂ ↦
      Complex.sin ((Real.pi : ℂ) * (z - 1 / 2)) / Complex.cos ((Real.pi : ℂ) * (z - 1 / 2)) from
      funext fun _ ↦ Complex.tan_eq_sin_div_cos _]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hcos
  have hell : ContinuousAt
      (fun z : ℂ ↦ (ellipticOrders.map fun m : ℕ ↦ ellipticCKernelTerm m z).sum) s := by
    rw [show (fun z : ℂ ↦ (ellipticOrders.map fun m : ℕ ↦ ellipticCKernelTerm m z).sum) =
      fun z : ℂ ↦ ∑ i : Fin ellipticOrders.length, ellipticCKernelTerm (ellipticOrders.get i) z by
      ext z; rw [← List.sum_ofFn]; congr 1; exact List.ext_get (by simp) (by simp)]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_; simp_rw [ellipticCKernelTerm_def]
    exact tendsto_finsetSum _ fun j _ ↦
      continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hcos)
  rw [show selbergCFunction g ellipticOrders = fun z : ℂ ↦
      (oneCuspGaussBonnetVolume g ellipticOrders : ℂ) * (z - 1 / 2) *
        Complex.tan ((Real.pi : ℂ) * (z - 1 / 2)) -
        (ellipticOrders.map fun m : ℕ ↦ ellipticCKernelTerm m z).sum +
        2 * Complex.log 2 + Complex.digamma (1 / 2 + z) + Complex.digamma (3 / 2 - z) from
      funext (selbergCFunction_apply g ellipticOrders)]
  exact ((((continuousAt_const.mul (by fun_prop)).mul htan).sub hell).add continuousAt_const).add
    (ContinuousAt.comp (g := Complex.digamma) (f := fun z : ℂ ↦ 1 / 2 + z)
      (continuousAt_digamma_of_ne_neg_nat hd1) (by fun_prop)) |>.add
    (ContinuousAt.comp (g := Complex.digamma) (f := fun z : ℂ ↦ 3 / 2 - z)
      (continuousAt_digamma_of_ne_neg_nat hd2) (by fun_prop))

/-- The Selberg trace kernel $\mathcal{C}_{g, m}(s)$ is continuous off the real axis. -/
theorem continuousAt_selbergCFunction_of_im_ne_zero (g : ℕ) (ellipticOrders : List ℕ)
    {s : ℂ} (hs : s.im ≠ 0) :
    ContinuousAt (selbergCFunction g ellipticOrders) s :=
  continuousAt_selbergCFunction g ellipticOrders fun k _ hk ↦
    hs (by simpa using congrArg Complex.im hk)

private lemma continuous_symm_intervalIntegral {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous fun u : ℝ ↦ ∫ t : ℝ in (-u)..u, g t := by
  have hprim : Continuous fun x : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..x, g t :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
  rw [show (fun u : ℝ ↦ ∫ t : ℝ in (-u)..u, g t) =
      fun u : ℝ ↦ (∫ t : ℝ in (0 : ℝ)..u, g t) - (∫ t : ℝ in (0 : ℝ)..(-u), g t) by
    ext u; have hadj := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable (-u) 0) (hg.intervalIntegrable 0 u)).symm
    rw [intervalIntegral.integral_symm 0 (-u)] at hadj; linear_combination hadj]
  exact hprim.sub (hprim.comp continuous_neg)

/-- For any real endpoints $a, b$ with $2b \notin \mathbb{Z} \setminus \{1\}$,
`t ↦ rectContourIntegral (selbergCFunction g ellipticOrders) a b t` is continuous at every
$T > 0$. -/
theorem continuousAt_rectContourIntegral_selbergCFunction
    (g : ℕ) (ellipticOrders : List ℕ) (a : ℝ) {b T : ℝ}
    (hb : ∀ k : ℤ, k ≠ 1 → (2 : ℝ) * b ≠ (k : ℝ)) (hT : 0 < T) :
    ContinuousAt (fun t : ℝ ↦ rectContourIntegral (selbergCFunction g ellipticOrders) a b t)
      T := by
  let δ := T / 2; have hδ : 0 < δ := by positivity
  have hContNeg : Continuous fun p : {t : ℝ // δ ≤ t} × ℝ ↦
      selbergCFunction g ellipticOrders ((p.2 : ℂ) - (p.1.val : ℂ) * I) :=
    continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.comp
      (g := selbergCFunction g ellipticOrders)
      (f := fun q : {t : ℝ // δ ≤ t} × ℝ ↦ (q.2 : ℂ) - (q.1.val : ℂ) * I)
      (continuousAt_selbergCFunction_of_im_ne_zero g ellipticOrders (by
        simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_sub, ne_eq, neg_eq_zero]; linarith [p.1.property, hδ])) (by fun_prop)
  have hContPos : Continuous fun p : {t : ℝ // δ ≤ t} × ℝ ↦
      selbergCFunction g ellipticOrders ((p.2 : ℂ) + (p.1.val : ℂ) * I) :=
    continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.comp
      (g := selbergCFunction g ellipticOrders)
      (f := fun q : {t : ℝ // δ ≤ t} × ℝ ↦ (q.2 : ℂ) + (q.1.val : ℂ) * I)
      (continuousAt_selbergCFunction_of_im_ne_zero g ellipticOrders (by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, ne_eq]; linarith [p.1.property, hδ])) (by fun_prop)
  have hContVert : Continuous fun u : ℝ ↦
      selbergCFunction g ellipticOrders ((b : ℂ) + (u : ℂ) * I) :=
    continuous_iff_continuousAt.mpr fun u ↦ ContinuousAt.comp
      (g := selbergCFunction g ellipticOrders) (f := fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * I)
      (continuousAt_selbergCFunction g ellipticOrders fun k hk hEq ↦
        hb k hk (by simpa using congrArg Complex.re hEq))
      (by fun_prop)
  have hSubNeg : Continuous fun q : {t : ℝ // δ ≤ t} ↦
      ∫ σ : ℝ in a..b, selbergCFunction g ellipticOrders ((σ : ℂ) - (q.val : ℂ) * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContNeg a b
  have hSubPos : Continuous fun q : {t : ℝ // δ ≤ t} ↦
      ∫ σ : ℝ in a..b, selbergCFunction g ellipticOrders ((σ : ℂ) + (q.val : ℂ) * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContPos a b
  let proj : ℝ → {t : ℝ // δ ≤ t} := fun t ↦ ⟨max δ t, le_max_left δ t⟩
  have hproj : Continuous proj := Continuous.subtype_mk (continuous_const.max continuous_id) _
  have hev : (fun t : ℝ ↦ rectContourIntegral (selbergCFunction g ellipticOrders) a b t) =ᶠ[𝓝 T]
      fun t : ℝ ↦
        (∫ σ : ℝ in a..b,
            selbergCFunction g ellipticOrders ((σ : ℂ) - ((proj t).val : ℂ) * I)) +
          I * (∫ u : ℝ in (-t)..t, selbergCFunction g ellipticOrders ((b : ℂ) + (u : ℂ) * I)) -
          (∫ σ : ℝ in a..b,
            selbergCFunction g ellipticOrders ((σ : ℂ) + ((proj t).val : ℂ) * I)) := by
    filter_upwards [Ioi_mem_nhds (by dsimp [δ]; linarith : δ < T)] with t (ht : δ < t)
    simp [rectContourIntegral_def, proj, max_eq_right ht.le]
  refine ContinuousAt.congr ?_ hev.symm; exact (((hSubNeg.comp hproj).continuousAt.add
    (continuousAt_const.mul (continuous_symm_intervalIntegral hContVert).continuousAt)).sub
    (hSubPos.comp hproj).continuousAt)

/-- For $1 < A < 3 / 2$, `t ↦ polygonalContourIntegral (selbergCFunction g ellipticOrders) A t` is
continuous at every $T > 0$. -/
theorem continuousAt_polygonalContourIntegral_selbergCFunction
    (g : ℕ) (ellipticOrders : List ℕ) {A T : ℝ} (hA1 : 1 < A) (hA32 : A < 3 / 2) (hT : 0 < T) :
    ContinuousAt (fun t : ℝ ↦ polygonalContourIntegral (selbergCFunction g ellipticOrders) A t)
      T :=
  continuousAt_rectContourIntegral_selbergCFunction g ellipticOrders (1 / 2)
    (fun k _ hk ↦ by
      have h2 : (2 : ℝ) < (k : ℝ) := by linarith
      have h3 : (k : ℝ) < (3 : ℝ) := by linarith
      have h2Z : (2 : ℤ) < k := by exact_mod_cast h2
      have h3Z : k < (3 : ℤ) := by exact_mod_cast h3
      omega)
    hT

end HyperbolicSignatureAndTraceKernel

section LaplaceEigenvalueCounting
open Complex Filter MeasureTheory Set
open scoped Topology

/-- Small-eigenvalue count $n(\lambda) = |\{k \in \mathbb{N} \mid \lambda_k < 1/4\}|$. -/
noncomputable def smallEigenvalueCount (lam : ℕ → ℝ) : ℕ := Nat.card {k : ℕ // lam k < 1 / 4}

/-- Defining formula for `PaperLib.AutomorphicForm.smallEigenvalueCount`. -/
lemma smallEigenvalueCount_def (lam : ℕ → ℝ) :
    smallEigenvalueCount lam = Nat.card {k : ℕ // lam k < 1 / 4} := by
  rw [smallEigenvalueCount]

/-- The constant sequence $1$ has no small eigenvalues ($n(1) = 0$). -/
@[simp, grind =] theorem smallEigenvalueCount_const_one :
    smallEigenvalueCount (1 : ℕ → ℝ) = 0 := by
  rw [smallEigenvalueCount_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨_, hk⟩ ↦ by rw [Pi.one_apply] at hk; norm_num at hk⟩

/-- Multiplicity $m_{1/4}(\lambda) = |\{k \in \mathbb{N} \mid \lambda_k = 1/4\}|$. -/
noncomputable def quarterMultiplicity (lam : ℕ → ℝ) : ℕ := Nat.card {k : ℕ // lam k = 1 / 4}

/-- Defining formula for `PaperLib.AutomorphicForm.quarterMultiplicity`. -/
lemma quarterMultiplicity_def (lam : ℕ → ℝ) :
    quarterMultiplicity lam = Nat.card {k : ℕ // lam k = 1 / 4} := by
  rw [quarterMultiplicity]

/-- The zero sequence has zero multiplicity at $1 / 4$. -/
@[simp, grind =] theorem quarterMultiplicity_zero : quarterMultiplicity (0 : ℕ → ℝ) = 0 := by
  rw [quarterMultiplicity_def, Nat.card_eq_zero]; exact Or.inl ⟨fun ⟨_, hk⟩ ↦ by simp at hk⟩

/-- Cuspidal spectral count $\mathcal{N}(\lambda, T) = |\{k \mid 1/4 < \lambda_k \wedge
\sqrt{\lambda_k - 1/4} \le T\}|$. -/
noncomputable def spectralCount (lam : ℕ → ℝ) (T : ℝ) : ℕ :=
  Nat.card {k : ℕ // 1 / 4 < lam k ∧ Real.sqrt (lam k - 1 / 4) ≤ T}

/-- Defining formula for `PaperLib.AutomorphicForm.spectralCount`. -/
lemma spectralCount_def (lam : ℕ → ℝ) (T : ℝ) :
    spectralCount lam T = Nat.card {k : ℕ // 1 / 4 < lam k ∧ Real.sqrt (lam k - 1 / 4) ≤ T} := by
  rw [spectralCount]

/-- For nonpositive height $T \le 0$, the cuspidal spectral count vanishes. -/
theorem spectralCount_of_nonpos (lam : ℕ → ℝ) {T : ℝ} (hT : T ≤ 0) : spectralCount lam T = 0 := by
  rw [spectralCount_def, Nat.card_eq_zero]; exact Or.inl ⟨fun ⟨k, hk_gt, hk_le⟩ ↦ by
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < lam k - 1 / 4)]⟩

/-- Vanishing of the cuspidal spectral count at height $T = 0$. -/
@[simp, grind =] theorem spectralCount_zero (lam : ℕ → ℝ) : spectralCount lam 0 = 0 :=
  spectralCount_of_nonpos lam le_rfl

/-- For $T > 0$, $\mathcal{N}(\lambda, T) = |\{k \in \mathbb{N} \mid 1/4 < \lambda_k \le
1/4 + T^2\}|$. -/
theorem spectralCount_eq_card_Ioc (lam : ℕ → ℝ) {T : ℝ} (hT : 0 < T) :
    spectralCount lam T = Nat.card {k : ℕ // 1 / 4 < lam k ∧ lam k ≤ 1 / 4 + T ^ 2} := by
  rw [spectralCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ and_congr_right fun _ ↦ ?_)
  rw [Real.sqrt_le_iff]; exact ⟨fun ⟨_, hle⟩ ↦ by linarith, fun hle ↦ ⟨hT.le, by linarith⟩⟩

/-- Predicate that $\lambda : \mathbb{N} \to \mathbb{R}$ is an ordered discrete Laplace eigenvalue
sequence: $\lambda_0 = 0$, $\lambda_1 > 0$, monotone, and $\lambda_k \to +\infty$. -/
def IsLaplaceEigenvalueSeq (lam : ℕ → ℝ) : Prop :=
  lam 0 = 0 ∧ 0 < lam 1 ∧ Monotone lam ∧ Tendsto lam atTop atTop

/-- Characterization of `PaperLib.AutomorphicForm.IsLaplaceEigenvalueSeq`. -/
theorem isLaplaceEigenvalueSeq_iff (lam : ℕ → ℝ) : IsLaplaceEigenvalueSeq lam ↔
    lam 0 = 0 ∧ 0 < lam 1 ∧ Monotone lam ∧ Tendsto lam atTop atTop := Iff.rfl

/-- An ordered discrete Laplace eigenvalue sequence starts at $\lambda_0 = 0$. -/
theorem IsLaplaceEigenvalueSeq.apply_zero {lam} (h : IsLaplaceEigenvalueSeq lam) : lam 0 = 0 := h.1

/-- An ordered discrete Laplace eigenvalue sequence has $\lambda_1 > 0$. -/
theorem IsLaplaceEigenvalueSeq.apply_one_pos {lam} (h : IsLaplaceEigenvalueSeq lam) :
    0 < lam 1 := h.2.1

/-- An ordered discrete Laplace eigenvalue sequence is monotone nondecreasing. -/
theorem IsLaplaceEigenvalueSeq.monotone {lam} (h : IsLaplaceEigenvalueSeq lam) :
    Monotone lam := h.2.2.1

/-- An ordered discrete Laplace eigenvalue sequence diverges to $+\infty$. -/
theorem IsLaplaceEigenvalueSeq.tendsto_atTop {lam} (h : IsLaplaceEigenvalueSeq lam) :
    Tendsto lam atTop atTop := h.2.2.2

/-- `Nat.cast` (`ℕ → ℝ`) satisfies `PaperLib.AutomorphicForm.IsLaplaceEigenvalueSeq`. -/
theorem isLaplaceEigenvalueSeq_natCast : IsLaplaceEigenvalueSeq (fun k : ℕ ↦ (k : ℝ)) :=
  ⟨Nat.cast_zero, by norm_num, fun _ _ hab ↦ Nat.cast_le.mpr hab, tendsto_natCast_atTop_atTop⟩

/-- Every sublevel set $\{k \in \mathbb{N} \mid \lambda_k \le B\}$ is finite. -/
theorem IsLaplaceEigenvalueSeq.finite_le {lam : ℕ → ℝ} (hlam : IsLaplaceEigenvalueSeq lam)
    (B : ℝ) : {k : ℕ | lam k ≤ B}.Finite := by
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop.mp hlam.tendsto_atTop (B + 1)).exists_forall_of_atTop
  exact (finite_Iio K).subset fun k (hk : lam k ≤ B) ↦
    by_contra fun hk_ge ↦ by linarith [hK k (not_lt.mp hk_ge)]

/-- Every discrete Laplace eigenvalue sequence satisfies $1 \le n(\lambda)$. -/
theorem IsLaplaceEigenvalueSeq.one_le_smallEigenvalueCount {lam : ℕ → ℝ}
    (hlam : IsLaplaceEigenvalueSeq lam) : 1 ≤ smallEigenvalueCount lam := by
  have hS_fin : {k : ℕ | lam k < 1 / 4}.Finite :=
    (hlam.finite_le (1 / 4)).subset fun _ (hk : lam _ < 1 / 4) ↦ le_of_lt hk
  have : Finite {k : ℕ // lam k < 1 / 4} := hS_fin.to_subtype
  have : Nonempty {k : ℕ // lam k < 1 / 4} := ⟨⟨0, by rw [hlam.apply_zero]; norm_num⟩⟩
  rw [smallEigenvalueCount_def]; exact Nat.card_pos

/-- Monotonicity and divergence identify $\{k \mid \lambda_k < 1/4\}$ with $\{k < n(\lambda)\}$. -/
theorem IsLaplaceEigenvalueSeq.lt_quarter_iff {lam : ℕ → ℝ}
    (hlam : IsLaplaceEigenvalueSeq lam) (k : ℕ) :
    lam k < 1 / 4 ↔ k < smallEigenvalueCount lam := by
  have hS_fin : {j : ℕ | lam j < 1 / 4}.Finite :=
    (hlam.finite_le (1 / 4)).subset fun _ (hj : lam _ < 1 / 4) ↦ le_of_lt hj
  let F := hS_fin.toFinset
  let e : {j : ℕ // lam j < 1 / 4} ≃ {j : ℕ // j ∈ F} :=
    Equiv.subtypeEquivRight fun j ↦ hS_fin.mem_toFinset.symm
  have hcard : smallEigenvalueCount lam = F.card := by
    rw [smallEigenvalueCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hdown {x i : ℕ} (hx : x ∈ F) (hi : i < x + 1) : i ∈ F := hS_fin.mem_toFinset.mpr <|
    (hlam.monotone (Nat.lt_succ_iff.mp hi)).trans_lt (hS_fin.mem_toFinset.mp hx)
  have hsub : F = Finset.range F.card := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_range.mpr <| Nat.lt_of_succ_le <|
      (Finset.card_range (x + 1)).symm.le.trans <|
        Finset.card_le_card fun i hi ↦ hdown hx (Finset.mem_range.mp hi))
    (Finset.card_range F.card).le
  rw [hcard, ← Finset.mem_range, ← hsub, hS_fin.mem_toFinset]; rfl

/-- For a discrete Laplace eigenvalue sequence, $n(\lambda) = 1 \iff 1/4 \le \lambda_1$. -/
theorem IsLaplaceEigenvalueSeq.smallEigenvalueCount_eq_one_iff {lam : ℕ → ℝ}
    (hlam : IsLaplaceEigenvalueSeq lam) : smallEigenvalueCount lam = 1 ↔ 1 / 4 ≤ lam 1 := by
  have hge := hlam.one_le_smallEigenvalueCount; have h1 := hlam.lt_quarter_iff 1
  refine ⟨fun heq ↦ not_lt.mp fun hlt ↦ (lt_irrefl 1) (heq ▸ h1.mp hlt), fun hle ↦ ?_⟩
  have hnlt : ¬ 1 < smallEigenvalueCount lam := fun hlt ↦ not_lt.mpr hle (h1.mpr hlt); omega

/-- For a discrete Laplace eigenvalue sequence, $n(\lambda) = 1 \wedge m_{1/4}(\lambda) = 0 \iff
1/4 < \lambda_1$. -/
theorem IsLaplaceEigenvalueSeq.smallEigenvalueCount_eq_one_and_quarter_eq_zero_iff
    {lam : ℕ → ℝ} (hlam : IsLaplaceEigenvalueSeq lam) :
    (smallEigenvalueCount lam = 1 ∧ quarterMultiplicity lam = 0) ↔ 1 / 4 < lam 1 := by
  rw [hlam.smallEigenvalueCount_eq_one_iff]; refine ⟨?_, fun hlt ↦ ⟨le_of_lt hlt, ?_⟩⟩
  · rintro ⟨hle, hq0⟩
    have hset_fin : {k : ℕ | lam k = 1 / 4}.Finite :=
      (hlam.finite_le (1 / 4)).subset fun _ (hk : lam _ = 1 / 4) ↦ le_of_eq hk
    have hfin : Finite {k : ℕ // lam k = 1 / 4} := hset_fin.to_subtype
    rw [quarterMultiplicity_def, Nat.card_eq_zero] at hq0
    exact hq0.elim (fun hempty ↦ lt_of_le_of_ne hle fun heq ↦ hempty.false ⟨1, heq.symm⟩)
      fun hinf ↦ False.elim (not_infinite_iff_finite.mpr hfin hinf)
  · rw [quarterMultiplicity_def, Nat.card_eq_zero]; refine Or.inl ⟨fun ⟨k, hk⟩ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [hlam.apply_zero] at hk; norm_num at hk
    · linarith [hlam.monotone hk_pos]

/-- Right-continuity of $t \mapsto (\mathcal{N}(\lambda, t) : \mathbb{C})$ at every $T > 0$. -/
theorem IsLaplaceEigenvalueSeq.tendsto_spectralCount_nhdsGT {lam : ℕ → ℝ}
    (hlam : IsLaplaceEigenvalueSeq lam) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t : ℝ ↦ (spectralCount lam t : ℂ)) (𝓝[>] T) (𝓝 (spectralCount lam T : ℂ)) := by
  have hBand_fin : {k : ℕ | 1 / 4 + T ^ 2 < lam k ∧ lam k ≤ 1 / 4 + (T + 1) ^ 2}.Finite :=
    (hlam.finite_le (1 / 4 + (T + 1) ^ 2)).subset fun _ hk ↦ hk.2
  let F := hBand_fin.toFinset
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_sep⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k ∈ F, 1 / 4 + (T + δ) ^ 2 < lam k := by
    by_cases hF : F.Nonempty
    · set m : ℝ := F.inf' hF lam
      obtain ⟨k₀, hk₀F, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hF lam
      have hgap_pos : 0 < m - (1 / 4 + T ^ 2) :=
        sub_pos.mpr (by linarith [(hBand_fin.mem_toFinset.mp hk₀F).1])
      set δ : ℝ := min 1 ((m - (1 / 4 + T ^ 2)) / (2 * T + 2))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hgap_pos (by positivity))
      refine ⟨δ, hδ_pos, min_le_left _ _, fun k hk ↦ ?_⟩
      have hm_le : m ≤ lam k := Finset.inf'_le lam hk
      have hδ_bound : δ * (2 * T + 2) ≤ m - (1 / 4 + T ^ 2) :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hsq : (T + δ) ^ 2 - T ^ 2 < m - (1 / 4 + T ^ 2) :=
        calc (T + δ) ^ 2 - T ^ 2 = δ * (2 * T + δ) := by ring
          _ < δ * (2 * T + 2) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
          _ ≤ m - (1 / 4 + T ^ 2) := hδ_bound
      linarith
    · exact ⟨1, zero_lt_one, le_rfl, fun k hk ↦ False.elim (hF ⟨k, hk⟩)⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : T < T + δ)] with t ht
  congr 1; rw [spectralCount_eq_card_Ioc lam hT, spectralCount_eq_card_Ioc lam (by linarith [ht.1])]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ ⟨fun ⟨hk1, hk2⟩ ↦
    ⟨hk1, le_trans hk2 (by nlinarith [ht.1])⟩, fun ⟨hk1, hk2⟩ ↦ ⟨hk1, ?_⟩⟩)
  by_contra hnot; push Not at hnot
  have ht1 : t ≤ T + 1 := by linarith [ht.2, hδ_le1]
  have hk_le_T1 : lam k ≤ 1 / 4 + (T + 1) ^ 2 := by nlinarith [ht.1]
  have hlt := hδ_sep k (hBand_fin.mem_toFinset.mpr ⟨hnot, hk_le_T1⟩)
  nlinarith [ht.1, ht.2]

end LaplaceEigenvalueCounting

section EisensteinScattering
open Complex Filter Metric Set
open scoped Topology

/-- Strip scattering zero count $Q_A(\varphi, T)$ on $\{1/2 < \mathrm{Re}(\rho) < A,
0 < \mathrm{Im}(\rho) \le T\}$. -/
noncomputable def scatteringZeroCountInStrip (φ : ℂ → ℂ) (A T : ℝ) : ℕ :=
  ∑ᶠ ρ : ℂ, if 1 / 2 < ρ.re ∧ ρ.re < A ∧ 0 < ρ.im ∧ ρ.im ≤ T then
    Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) else 0

/-- Defining formula for `PaperLib.AutomorphicForm.scatteringZeroCountInStrip`. -/
lemma scatteringZeroCountInStrip_def (φ : ℂ → ℂ) (A T : ℝ) : scatteringZeroCountInStrip φ A T =
    ∑ᶠ ρ : ℂ, if 1 / 2 < ρ.re ∧ ρ.re < A ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) else 0 := by
  rw [scatteringZeroCountInStrip]

/-- For nonpositive height $T \le 0$, the strip scattering zero count vanishes. -/
theorem scatteringZeroCountInStrip_of_nonpos (φ : ℂ → ℂ) (A : ℝ) {T : ℝ} (hT : T ≤ 0) :
    scatteringZeroCountInStrip φ A T = 0 := by
  rw [scatteringZeroCountInStrip_def, finsum_eq_zero_of_forall_eq_zero]
  intro ρ; split_ifs with h <;> [linarith [h.2.2.1, h.2.2.2]; rfl]

/-- Vanishing of the strip scattering zero count at height $T = 0$. -/
@[simp, grind =] theorem scatteringZeroCountInStrip_zero (φ : ℂ → ℂ) (A : ℝ) :
    scatteringZeroCountInStrip φ A 0 = 0 := scatteringZeroCountInStrip_of_nonpos φ A le_rfl

/-- Upper-half-plane scattering zero count $Q(\varphi, T)$ on $\{0 < \mathrm{Im}(\rho) \le T\}$. -/
noncomputable def scatteringZeroCount (φ : ℂ → ℂ) (T : ℝ) : ℕ :=
  ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) else 0

/-- Defining formula for `PaperLib.AutomorphicForm.scatteringZeroCount`. -/
lemma scatteringZeroCount_def (φ : ℂ → ℂ) (T : ℝ) : scatteringZeroCount φ T = ∑ᶠ ρ : ℂ,
    if 0 < ρ.im ∧ ρ.im ≤ T then Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) else 0 := by
  rw [scatteringZeroCount]

/-- For nonpositive height $T \le 0$, the upper-half-plane scattering zero count vanishes. -/
theorem scatteringZeroCount_of_nonpos (φ : ℂ → ℂ) {T : ℝ} (hT : T ≤ 0) :
    scatteringZeroCount φ T = 0 := by
  rw [scatteringZeroCount_def, finsum_eq_zero_of_forall_eq_zero]
  intro ρ; split_ifs with h <;> [linarith [h.1, h.2]; rfl]

/-- Vanishing of the upper-half-plane scattering zero count at height $T = 0$. -/
@[simp, grind =] theorem scatteringZeroCount_zero (φ : ℂ → ℂ) : scatteringZeroCount φ 0 = 0 :=
  scatteringZeroCount_of_nonpos φ le_rfl

/-- Real scattering divisor $d_{\mathrm{real}}(\varphi, A)$ on $(1/2, A) \setminus \{1\}$. -/
noncomputable def realScatteringDivisor (φ : ℂ → ℂ) (A : ℝ) : ℤ :=
  ∑ᶠ x : ℝ, if 1 / 2 < x ∧ x < A ∧ x ≠ 1 then (meromorphicOrderAt φ (x : ℂ)).untop₀ else 0

/-- Defining formula for `PaperLib.AutomorphicForm.realScatteringDivisor`. -/
lemma realScatteringDivisor_def (φ : ℂ → ℂ) (A : ℝ) : realScatteringDivisor φ A =
    ∑ᶠ x : ℝ, if 1 / 2 < x ∧ x < A ∧ x ≠ 1 then (meromorphicOrderAt φ ↑x).untop₀ else 0 := by
  rw [realScatteringDivisor]

/-- For $A \le 1 / 2$, the real scattering divisor on $(1 / 2, A) \setminus \{1\}$ vanishes. -/
theorem realScatteringDivisor_of_le_half (φ : ℂ → ℂ) {A : ℝ} (hA : A ≤ 1 / 2) :
    realScatteringDivisor φ A = 0 := by
  rw [realScatteringDivisor_def, finsum_eq_zero_of_forall_eq_zero]
  intro x; split_ifs with h <;> [linarith [h.1, h.2.1]; rfl]

/-- Vanishing of the real scattering divisor at $A = 0$. -/
@[simp, grind =] theorem realScatteringDivisor_zero (φ : ℂ → ℂ) : realScatteringDivisor φ 0 = 0 :=
  realScatteringDivisor_of_le_half φ (by norm_num)

/-- If $\mathrm{ord}_x(\varphi) = 0$ on $(1 / 2, A) \setminus \{1\}$, then
`realScatteringDivisor φ A = 0`. -/
theorem realScatteringDivisor_eq_zero (φ : ℂ → ℂ) {A : ℝ}
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < A → x ≠ 1 → meromorphicOrderAt φ (x : ℂ) = 0) :
    realScatteringDivisor φ A = 0 := by
  rw [realScatteringDivisor_def, finsum_eq_zero_of_forall_eq_zero]
  intro x; split_ifs with hx <;> [simp [hreal x hx.1 hx.2.1 hx.2.2]; rfl]

/-- Predicate that $\varphi : \mathbb{C} \to \mathbb{C}$ is an Eisenstein scattering determinant. -/
def IsEisensteinScatteringDet (φ : ℂ → ℂ) : Prop :=
  Meromorphic φ ∧ (∀ s : ℂ, meromorphicOrderAt φ s ≠ ⊤) ∧
    (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ φ s) ∧ meromorphicOrderAt φ 1 = (-1 : ℤ) ∧
    (∀ s : ℂ, 1 / 2 < s.re → s.im ≠ 0 → AnalyticAt ℂ φ s) ∧
    (φ (1 / 2) = -1 ∨ φ (1 / 2) = 1) ∧
    ∀ t : ℝ, AnalyticAt ℂ φ ((1 / 2 : ℂ) + ↑t * I) ∧ ‖φ ((1 / 2 : ℂ) + ↑t * I)‖ = 1

/-- Characterization of `PaperLib.AutomorphicForm.IsEisensteinScatteringDet`. -/
theorem isEisensteinScatteringDet_iff (φ : ℂ → ℂ) :
    IsEisensteinScatteringDet φ ↔ Meromorphic φ ∧ (∀ s : ℂ, meromorphicOrderAt φ s ≠ ⊤) ∧
      (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ φ s) ∧ meromorphicOrderAt φ 1 = (-1 : ℤ) ∧
      (∀ s : ℂ, 1 / 2 < s.re → s.im ≠ 0 → AnalyticAt ℂ φ s) ∧ (φ (1 / 2) = -1 ∨ φ (1 / 2) = 1) ∧
      ∀ t : ℝ, AnalyticAt ℂ φ ((1 / 2 : ℂ) + ↑t * I) ∧ ‖φ ((1 / 2 : ℂ) + ↑t * I)‖ = 1 := Iff.rfl

/-- An Eisenstein scattering determinant $\varphi$ is meromorphic on $\mathbb{C}$. -/
theorem IsEisensteinScatteringDet.meromorphic {φ} (hφ : IsEisensteinScatteringDet φ) :
    Meromorphic φ := hφ.1

/-- An Eisenstein scattering determinant $\varphi$ has finite meromorphic order at every point. -/
theorem IsEisensteinScatteringDet.meromorphicOrderAt_ne_top {φ} (hφ : IsEisensteinScatteringDet φ)
    (s : ℂ) : meromorphicOrderAt φ s ≠ ⊤ := hφ.2.1 s

/-- An Eisenstein scattering determinant $\varphi$ is analytic on $\{\mathrm{Re}(s) > 1\}$. -/
theorem IsEisensteinScatteringDet.analyticAt_of_one_lt_re {φ} (hφ : IsEisensteinScatteringDet φ)
    {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ φ s := hφ.2.2.1 s hs

/-- An Eisenstein scattering determinant $\varphi$ has a simple pole at $s = 1$. -/
theorem IsEisensteinScatteringDet.meromorphicOrderAt_one {φ} (hφ : IsEisensteinScatteringDet φ) :
    meromorphicOrderAt φ 1 = (-1 : ℤ) := hφ.2.2.2.1

/-- An Eisenstein scattering determinant $\varphi$ is analytic off $\mathbb{R}$ for
$\mathrm{Re}(s) > 1 / 2$. -/
theorem IsEisensteinScatteringDet.analyticAt_of_half_lt_re {φ} (hφ : IsEisensteinScatteringDet φ)
    {s : ℂ} (hre : 1 / 2 < s.re) (him : s.im ≠ 0) : AnalyticAt ℂ φ s := hφ.2.2.2.2.1 s hre him

/-- At $s = 1 / 2$, an Eisenstein scattering determinant $\varphi$ takes the value $-1$ or $1$. -/
theorem IsEisensteinScatteringDet.apply_one_half_eq {φ} (hφ : IsEisensteinScatteringDet φ) :
    φ (1 / 2) = -1 ∨ φ (1 / 2) = 1 := hφ.2.2.2.2.2.1

/-- Along the critical line $\mathrm{Re}(s) = 1 / 2$, $\varphi$ is analytic of unit modulus. -/
theorem IsEisensteinScatteringDet.criticalLine {φ} (hφ : IsEisensteinScatteringDet φ) (t : ℝ) :
    AnalyticAt ℂ φ ((1 / 2 : ℂ) + ↑t * I) ∧ ‖φ ((1 / 2 : ℂ) + ↑t * I)‖ = 1 := hφ.2.2.2.2.2.2 t

/-- Off the real axis in $\{\mathrm{Re}(s) > 1/2\}$, $\mathrm{ord}_s(\varphi) \ge 0$. -/
theorem IsEisensteinScatteringDet.nonneg_meromorphicOrderAt {φ : ℂ → ℂ}
    (hφ : IsEisensteinScatteringDet φ) {s : ℂ} (hre : 1 / 2 < s.re) (him : s.im ≠ 0) :
    0 ≤ meromorphicOrderAt φ s := (hφ.analyticAt_of_half_lt_re hre him).meromorphicOrderAt_nonneg

/-- Along $\mathrm{Re}(s) = 1/2$, any Eisenstein scattering determinant is nonvanishing. -/
theorem IsEisensteinScatteringDet.criticalLine_ne_zero {φ : ℂ → ℂ}
    (hφ : IsEisensteinScatteringDet φ) (t : ℝ) : φ ((1 / 2 : ℂ) + ↑t * I) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [(hφ.criticalLine t).2]; exact one_ne_zero)

private lemma eventually_nhdsNE_meromorphicOrderAt_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnt : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, meromorphicOrderAt f z = 0 := by
  have hdisj := mem_codiscreteWithin.mp
    (meromorphicOn_univ.mpr hf).codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top
    z₀ trivial
  rw [disjoint_principal_right, ← Set.compl_eq_univ_sdiff, compl_compl] at hdisj
  filter_upwards [hdisj] with z hz
  exact hz.2.resolve_right (hnt z)

/-- Analytic continuation of $\varphi(s) = h(s)$ from $\{\mathrm{Re}(s) > 1\}$ to a neighborhood
of $\frac{1}{2} + it$ ($t \in \mathbb{R}$). -/
theorem IsEisensteinScatteringDet.eventuallyEq_on_criticalLine
    {φ h : ℂ → ℂ} (hφ : IsEisensteinScatteringDet φ) {t : ℝ}
    (hh_quad : ∀ s : ℂ, 1 / 2 < s.re → s.im ≠ 0 → AnalyticAt ℂ h s)
    (hh_crit : AnalyticAt ℂ h ((1 / 2 : ℂ) + ↑t * I))
    (heq : ∀ s : ℂ, 1 < s.re → φ s = h s) :
    φ =ᶠ[𝓝 ((1 / 2 : ℂ) + ↑t * I)] h := by
  have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hQ (sgn : ℝ) (hsgn : sgn = -1 ∨ sgn = 1) :
      EqOn φ h ({z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | 0 < sgn * z.im}) := by
    have hconv : Convex ℝ {z : ℂ | 0 < sgn * z.im} := by
      rcases hsgn with rfl | rfl <;>
        [simpa [neg_one_mul] using convex_halfSpace_im_lt 0; simpa using convex_halfSpace_im_gt 0]
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz ↦ hφ.analyticAt_of_half_lt_re hz.1 fun him0 ↦ by simp [him0] at hz)
      (fun z hz ↦ hh_quad z hz.1 fun him0 ↦ by simp [him0] at hz)
      ((convex_halfSpace_re_gt (1 / 2)).inter hconv).isPreconnected
      (z₀ := (2 : ℂ) + (sgn : ℂ) * I) ⟨by simp; norm_num, by rcases hsgn with rfl | rfl <;> simp⟩ ?_
    filter_upwards [hopen1.mem_nhds (by simp : (2 : ℂ) + (sgn : ℂ) * I ∈ {z : ℂ | 1 < z.re})]
      with z hz; exact heq z hz
  let z₀ : ℂ := (1 / 2 : ℂ) + ↑t * I
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hφ.criticalLine t).1).eventually_analyticAt.and hh_crit.eventually_analyticAt)
  have hfinish {w : ℂ} (hw_ball : w ∈ ball z₀ r) (hw_ev : φ =ᶠ[𝓝 w] h) : φ =ᶠ[𝓝 z₀] h :=
    Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun z hz ↦
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun u hu ↦ (hball u hu).1) (fun u hu ↦ (hball u hu).2)
        (convex_ball z₀ r).isPreconnected hw_ball hw_ev hz⟩
  have hopenQ (sgn : ℝ) : IsOpen ({z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | 0 < sgn * z.im}) :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  rcases le_or_gt 0 t with ht | ht
  · let w : ℂ := z₀ + ((r / 3 : ℝ) : ℂ) + ((r / 3 : ℝ) : ℂ) * I
    refine hfinish (by
      rw [mem_ball_iff_norm, show w - z₀ = ((r / 3 : ℝ) : ℂ) + ((r / 3 : ℝ) : ℂ) * I by ring]
      calc ‖((r / 3 : ℝ) : ℂ) + ((r / 3 : ℝ) : ℂ) * I‖
          ≤ ‖((r / 3 : ℝ) : ℂ)‖ + ‖((r / 3 : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = r / 3 + r / 3 := by simp [abs_of_pos hr]
        _ < r := by linarith) ?_
    filter_upwards [(hopenQ 1).mem_nhds ⟨by simp [w, z₀]; linarith, by simp [w, z₀]; linarith⟩]
      with z hz; exact hQ 1 (Or.inr rfl) hz
  · let w : ℂ := z₀ + ((r / 3 : ℝ) : ℂ)
    refine hfinish (by
      rw [mem_ball_iff_norm, show w - z₀ = ((r / 3 : ℝ) : ℂ) by ring]
      simp only [norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr (by norm_num : (0 : ℝ) < 3))]
      linarith) ?_
    filter_upwards [(hopenQ (-1)).mem_nhds ⟨by simp [w, z₀]; linarith, by simp [w, z₀]; linarith⟩]
      with z hz; exact hQ (-1) (Or.inl rfl) hz

/-- Pointwise evaluation at $\frac{1}{2} + it$ by continuation from $\{\mathrm{Re}(s) > 1\}$. -/
theorem IsEisensteinScatteringDet.eq_on_criticalLine
    {φ h : ℂ → ℂ} (hφ : IsEisensteinScatteringDet φ) {t : ℝ}
    (hh_quad : ∀ s : ℂ, 1 / 2 < s.re → s.im ≠ 0 → AnalyticAt ℂ h s)
    (hh_crit : AnalyticAt ℂ h ((1 / 2 : ℂ) + ↑t * I))
    (heq : ∀ s : ℂ, 1 < s.re → φ s = h s) :
    φ ((1 / 2 : ℂ) + ↑t * I) = h ((1 / 2 : ℂ) + ↑t * I) :=
  (hφ.eventuallyEq_on_criticalLine hh_quad hh_crit heq).eq_of_nhds

/-- Logarithmic-derivative identity at $\frac{1}{2} + it$ by continuation from
$\{\mathrm{Re}(s) > 1\}$. -/
theorem IsEisensteinScatteringDet.logDeriv_eq_on_criticalLine
    {φ h : ℂ → ℂ} (hφ : IsEisensteinScatteringDet φ) {t : ℝ}
    (hh_quad : ∀ s : ℂ, 1 / 2 < s.re → s.im ≠ 0 → AnalyticAt ℂ h s)
    (hh_crit : AnalyticAt ℂ h ((1 / 2 : ℂ) + ↑t * I))
    (heq : ∀ s : ℂ, 1 < s.re → φ s = h s) :
    logDeriv φ ((1 / 2 : ℂ) + ↑t * I) = logDeriv h ((1 / 2 : ℂ) + ↑t * I) := by
  have hev := hφ.eventuallyEq_on_criticalLine hh_quad hh_crit heq
  simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]

/-- Under $\varphi(z)\varphi(1 - z) = 1$ and nonvanishing on $\{\mathrm{Re}(s) > 1\}$,
$Q_A(\varphi, T) = Q(\varphi, T)$ for all $A > 1$ and $T \in \mathbb{R}$. -/
theorem IsEisensteinScatteringDet.scatteringZeroCountInStrip_eq
    {φ : ℂ → ℂ} (hφ : IsEisensteinScatteringDet φ)
    (hfe : ∀ z : ℂ, meromorphicOrderAt φ z = 0 → meromorphicOrderAt φ (1 - z) = 0 →
      φ z * φ (1 - z) = 1)
    (hnz : ∀ s : ℂ, 1 < s.re → φ s ≠ 0) {A : ℝ} (hA : 1 < A) (T : ℝ) :
    scatteringZeroCountInStrip φ A T = scatteringZeroCount φ T := by
  rw [scatteringZeroCountInStrip_def, scatteringZeroCount_def]; refine finsum_congr fun ρ ↦ ?_
  by_cases him : 0 < ρ.im ∧ ρ.im ≤ T
  · by_cases hstrip : 1 / 2 < ρ.re ∧ ρ.re < A
    · have h1 : 1 / 2 < ρ.re ∧ ρ.re < A ∧ 0 < ρ.im ∧ ρ.im ≤ T := ⟨hstrip.1, hstrip.2, him⟩
      have hi1 : (if 1 / 2 < ρ.re ∧ ρ.re < A ∧ 0 < ρ.im ∧ ρ.im ≤ T then
          Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) else 0) =
          Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) := by split_ifs; rfl
      have hi2 : (if 0 < ρ.im ∧ ρ.im ≤ T then
          Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) else 0) =
          Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) := by split_ifs; rfl
      rw [hi1, hi2]
    · suffices hord : Int.natAbs (max ((meromorphicOrderAt φ ρ).untop₀) 0) = 0 by
        rw [hord, ite_self, ite_self]
      rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
      · have hnonneg := hφ.nonneg_meromorphicOrderAt
          (s := 1 - ρ) (by simp only [sub_re, one_re]; linarith)
          (by simp only [sub_im, one_im, zero_sub, ne_eq, neg_eq_zero]; exact him.1.ne')
        obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, meromorphicOrderAt φ ρ = k₁ :=
          ⟨_, (WithTop.coe_untop₀_of_ne_top (hφ.meromorphicOrderAt_ne_top ρ)).symm⟩
        obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℤ, meromorphicOrderAt φ (1 - ρ) = k₂ :=
          ⟨_, (WithTop.coe_untop₀_of_ne_top (hφ.meromorphicOrderAt_ne_top (1 - ρ))).symm⟩
        have hmap : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝[≠] ρ) (𝓝[≠] (1 - ρ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨(Continuous.tendsto (by fun_prop) ρ).mono_left
            nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z (hz : z ≠ ρ) hsub ↦ hz
              (by rw [mem_singleton_iff] at hsub; linear_combination -hsub)⟩
        have hprod_ev : (φ * fun z : ℂ ↦ φ (1 - z)) =ᶠ[𝓝[≠] ρ] fun _ : ℂ ↦ (1 : ℂ) := by
          filter_upwards [eventually_nhdsNE_meromorphicOrderAt_eq_zero
              hφ.meromorphic hφ.meromorphicOrderAt_ne_top ρ,
            hmap.eventually (eventually_nhdsNE_meromorphicOrderAt_eq_zero
              hφ.meromorphic hφ.meromorphicOrderAt_ne_top (1 - ρ))] with z hz1 hz2
          exact hfe z hz1 hz2
        have hd : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) ρ := by
          simpa using (hasDerivAt_id ρ).const_sub 1
        have hord_symm : meromorphicOrderAt (fun z : ℂ ↦ φ (1 - z)) ρ = k₂ :=
          (meromorphicOrderAt_comp_of_deriv_ne_zero (f := φ) (g := fun z : ℂ ↦ 1 - z)
            (by fun_prop) (by rw [hd.deriv]; norm_num)).trans hk₂
        have hm2 : MeromorphicAt (fun z : ℂ ↦ φ (1 - z)) ρ :=
          MeromorphicAt.comp_analyticAt (f := φ) (g := fun z : ℂ ↦ 1 - z)
            (hφ.meromorphic (1 - ρ)) (by fun_prop)
        have hord_sum : meromorphicOrderAt φ ρ +
            meromorphicOrderAt (fun z : ℂ ↦ φ (1 - z)) ρ = 0 := by
          rw [← meromorphicOrderAt_mul (hφ.meromorphic ρ) hm2, meromorphicOrderAt_congr hprod_ev]
          exact analyticAt_const.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr one_ne_zero
        rw [hk₁, hord_symm] at hord_sum; rw [hk₂] at hnonneg
        have hk₂_nn : 0 ≤ k₂ := by exact_mod_cast hnonneg
        have hk₁_add : k₁ + k₂ = 0 := by exact_mod_cast hord_sum
        rw [hk₁, WithTop.untop₀_coe]; omega
      · have hρ : (1 / 2 : ℂ) + ↑ρ.im * I = ρ := by apply Complex.ext <;> simp [heq]
        rw [← hρ,
          (hφ.criticalLine ρ.im).1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
            (hφ.criticalLine_ne_zero ρ.im)]
        simp
      · have hgt1 : 1 < ρ.re := lt_of_lt_of_le hA (not_lt.mp fun hltA ↦ hstrip ⟨hgt, hltA⟩)
        simp [(hφ.analyticAt_of_one_lt_re hgt1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
          (hnz ρ hgt1)]
  · simp [him]

private lemma meromorphicOrderAt_div_sub_one_at_one :
    meromorphicOrderAt (fun s : ℂ ↦ s / (s - 1)) 1 = (-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
  refine ⟨fun z ↦ z, analyticAt_id, one_ne_zero, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z _; simp [zpow_neg, div_eq_mul_inv, mul_comm]

private lemma meromorphicOrderAt_div_sub_one_at_zero :
    meromorphicOrderAt (fun s : ℂ ↦ s / (s - 1)) 0 = (1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
  exact ⟨fun z ↦ (z - 1)⁻¹, (analyticAt_id.sub analyticAt_const).inv (by norm_num),
    by norm_num, Filter.Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv]⟩

private lemma meromorphicOrderAt_div_sub_one_eq_zero {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    meromorphicOrderAt (fun z : ℂ ↦ z / (z - 1)) s = 0 :=
  (analyticAt_id.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr hs1)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    (div_ne_zero hs0 (sub_ne_zero.mpr hs1))

/-- The rational model $s / (s - 1)$ is an Eisenstein scattering determinant with value $-1$ at
$1 / 2$. -/
theorem isEisensteinScatteringDet_div_sub_one :
    IsEisensteinScatteringDet (fun s : ℂ ↦ s / (s - 1)) ∧
      ((1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1)) = -1 := by
  refine ⟨⟨by fun_prop, fun s ↦ ?_, fun s hs ↦ ?_, meromorphicOrderAt_div_sub_one_at_one,
    fun s _ him ↦ ?_, Or.inl (by norm_num), fun t ↦ ?_⟩, by norm_num⟩
  · by_cases hs1 : s = 1
    · subst hs1; simp [meromorphicOrderAt_div_sub_one_at_one]
    · by_cases hs0 : s = 0
      · subst hs0; simp [meromorphicOrderAt_div_sub_one_at_zero]
      · simp [meromorphicOrderAt_div_sub_one_eq_zero hs0 hs1]
  · exact analyticAt_id.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr fun h ↦ by subst h; simp at hs)
  · exact analyticAt_id.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr fun h ↦ him (by rw [h]; simp))
  · have hne : ((1 / 2 : ℂ) + (t : ℂ) * I) - 1 ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; norm_num at hre
    refine ⟨analyticAt_id.div (analyticAt_id.sub analyticAt_const) hne, ?_⟩
    have hc : starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * I) = -(((1 / 2 : ℂ) + (t : ℂ) * I) - 1) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [norm_div, show ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ = ‖((1 / 2 : ℂ) + (t : ℂ) * I) - 1‖ by
      rw [← Complex.norm_conj, hc, norm_neg], div_self (norm_ne_zero_iff.mpr hne)]

/-- The constant function $1$ is not an Eisenstein scattering determinant. -/
theorem not_isEisensteinScatteringDet_const_one :
    ¬ IsEisensteinScatteringDet (Function.const ℂ (1 : ℂ)) := fun h ↦ by
  have h1 : meromorphicOrderAt (fun _ : ℂ ↦ (1 : ℂ)) 1 = (-1 : ℤ) := h.meromorphicOrderAt_one
  rw [(analyticAt_const (v := (1 : ℂ))).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    one_ne_zero] at h1
  norm_num at h1

/-- For $\varphi_0(s) = s / (s - 1)$, $Q(\varphi_0, T) = 0$ for every $T \in \mathbb{R}$. -/
@[simp, grind =] theorem scatteringZeroCount_div_sub_one (T : ℝ) :
    scatteringZeroCount (fun s : ℂ ↦ s / (s - 1)) T = 0 := by
  rw [scatteringZeroCount_def, finsum_eq_zero_of_forall_eq_zero]; intro ρ; split_ifs with him
  · have hρ0 : ρ ≠ 0 := fun h ↦ him.1.ne' (by rw [h]; simp)
    have hρ1 : ρ ≠ 1 := fun h ↦ him.1.ne' (by rw [h]; simp)
    simp [meromorphicOrderAt_div_sub_one_eq_zero hρ0 hρ1]
  · rfl

/-- For $\varphi_0(s) = s / (s - 1)$, $Q_A(\varphi_0, T) = 0$ for all $A, T \in \mathbb{R}$. -/
@[simp, grind =] theorem scatteringZeroCountInStrip_div_sub_one (A T : ℝ) :
    scatteringZeroCountInStrip (fun s : ℂ ↦ s / (s - 1)) A T = 0 := by
  rcases lt_or_ge 1 A with hA | hA
  · rw [isEisensteinScatteringDet_div_sub_one.1.scatteringZeroCountInStrip_eq
      (fun z hz1 _ ↦ ?_) (fun s hs ↦ ?_) hA T, scatteringZeroCount_div_sub_one]
    · have hz0 : z ≠ 0 := fun h ↦ by
        subst h; rw [meromorphicOrderAt_div_sub_one_at_zero] at hz1; norm_num at hz1
      have hz1_ne : z ≠ 1 := fun h ↦ by
        subst h; rw [meromorphicOrderAt_div_sub_one_at_one] at hz1; norm_num at hz1
      have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1_ne
      have hsub0 : 1 - z - 1 ≠ 0 := by ring_nf; exact neg_ne_zero.mpr hz0
      field_simp [hsub1, hsub0]; ring
    · exact div_ne_zero (fun h ↦ by subst h; simp at hs; linarith)
        (sub_ne_zero.mpr fun h ↦ by subst h; simp at hs)
  · rw [scatteringZeroCountInStrip_def, finsum_eq_zero_of_forall_eq_zero]; intro ρ; split_ifs with h
    · have hρ0 : ρ ≠ 0 := fun h0 ↦ h.2.2.1.ne' (by rw [h0]; simp)
      have hρ1 : ρ ≠ 1 := fun h1 ↦ h.2.2.1.ne' (by rw [h1]; simp)
      simp [meromorphicOrderAt_div_sub_one_eq_zero hρ0 hρ1]
    · rfl

end EisensteinScattering

end PaperLib.AutomorphicForm
