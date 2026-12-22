module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceSeeley
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainAtlas

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Multiplication

/-!
# Global Seeley Extension Operator and Quantitative `C^j(closure Ω)` Sobolev Bounds

On any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), this module patches the half-space Seeley
extension (`HalfSpaceSeeley.lean`) across a finite smooth boundary atlas (`SmoothDomainAtlas.lean`)
to construct:

1. **Global simultaneous Seeley extension** (`exists_smoothDomainSeeleyExtension`): a compatible
   family of bounded linear operators `E m : W^{m,2}(Ω) →L[ℝ] W^{m,2}(ℝⁿ)` (`m : ℕ`) satisfying
   `restrictL (E m u) = u` and `lowerOrder m (E (m + 1) u) = E m (lowerOrder m u)`.
2. **Global `C^∞(ℝⁿ)` representatives** (`exists_globalSmoothRepresentative_of_forall_wkp`): any
   function agreeing a.e. on `Ω` with an element of `W^{m,2}(Ω)` for every `m : ℕ` admits a
   globally smooth representative `g ∈ C^∞(ℝⁿ)` agreeing with it a.e. on `Ω`.
3. **Quantitative `C^j(closure Ω)` Sobolev bounds** (`exists_smoothDomain_sobolev_contDiff_bound`):
   for every `j : ℕ`, there is `C ≥ 0` such that `‖D^j g(x)‖ ≤ C ‖u‖_{W^{n/2 + 1 + j, 2}(Ω)}` for
   all `x ∈ closure Ω`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace TauCeti.PDE

private theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hfs (hfa.trans hga)

private def atlasPullback {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : SmoothBoundaryAtlas hn Ω)
    (i : Fin A.numCharts) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  let Φ := flattenFwd hn (A.coord i) (A.graph i)
  let Ψ := flattenInv hn (A.coord i) (A.graph i)
  let hΦ_cd : ContDiff ℝ ∞ Φ :=
    contDiff_flattenFwd hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  have hΨ_cont : Continuous Ψ :=
    (contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)).continuous
  TestFunction.mk
    (fun x ↦ A.ζ i (Φ x) * φ (Φ x))
    (((A.ζ_contDiff i).comp hΦ_cd).mul (φ.contDiff.comp hΦ_cd))
    (HasCompactSupport.of_support_subset_isCompact ((A.ζ_compactSupport i).image hΨ_cont)
      fun x hx ↦ by
        have hζ0 : A.ζ i (Φ x) ≠ 0 := left_ne_zero_of_mul hx
        exact ⟨Φ x, subset_tsupport _ hζ0, flattenInv_flattenFwd hn _ _ x⟩)
    (subset_univ _)

private def atlasExtendTest {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : SmoothBoundaryAtlas hn Ω) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) →ₗ[ℝ]
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) where
  toFun φ :=
    TestFunction.mk
      (fun x ↦ A.ζ₀ x * φ x + ∑ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
          (flattenInv hn (A.coord i) (A.graph i) x))
      ((A.ζ₀_contDiff.mul φ.contDiff).add (ContDiff.sum fun i _ ↦
        (A.χ_contDiff i).mul ((seeleySmooth hn (atlasPullback hn A i φ)).contDiff.comp
          (contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)))))
      (HasCompactSupport.add (A.ζ₀_compactSupport.mul_right) (by
        have hsum : (fun x ↦ ∑ i : Fin A.numCharts,
            A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
              (flattenInv hn (A.coord i) (A.graph i) x)) =
            ∑ i : Fin A.numCharts, (fun x ↦
              A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
                (flattenInv hn (A.coord i) (A.graph i) x)) := by
          funext x
          exact (Finset.sum_apply x Finset.univ fun i x ↦
            A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
              (flattenInv hn (A.coord i) (A.graph i) x)).symm
        rw [hsum]
        exact HasCompactSupport.finset_sum fun i _ ↦ (A.χ_compactSupport i).mul_right))
      (subset_univ _)
  map_add' φ ψ := by
    ext x
    have hpb : ∀ i, atlasPullback hn A i (φ + ψ) =
        atlasPullback hn A i φ + atlasPullback hn A i ψ := fun i ↦ by
      ext y; simp [atlasPullback, mul_add]
    change A.ζ₀ x * (φ x + ψ x) + ∑ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i (φ + ψ))
          (flattenInv hn (A.coord i) (A.graph i) x) =
      (A.ζ₀ x * φ x + ∑ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
          (flattenInv hn (A.coord i) (A.graph i) x)) +
      (A.ζ₀ x * ψ x + ∑ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i ψ)
          (flattenInv hn (A.coord i) (A.graph i) x))
    have hterm : ∀ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i (φ + ψ))
          (flattenInv hn (A.coord i) (A.graph i) x) =
        A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
          (flattenInv hn (A.coord i) (A.graph i) x) +
        A.χ i x * seeleySmooth hn (atlasPullback hn A i ψ)
          (flattenInv hn (A.coord i) (A.graph i) x) := fun i ↦ by
      rw [hpb i, map_add]
      change A.χ i x * (_ + _) = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    ring
  map_smul' c φ := by
    ext x
    have hpb : ∀ i, atlasPullback hn A i (c • φ) = c • atlasPullback hn A i φ := fun i ↦ by
      ext y; simp [atlasPullback, smul_eq_mul]; ring
    change A.ζ₀ x * (c * φ x) + ∑ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i (c • φ))
          (flattenInv hn (A.coord i) (A.graph i) x) =
      c * (A.ζ₀ x * φ x + ∑ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
          (flattenInv hn (A.coord i) (A.graph i) x))
    have hterm : ∀ i : Fin A.numCharts,
        A.χ i x * seeleySmooth hn (atlasPullback hn A i (c • φ))
          (flattenInv hn (A.coord i) (A.graph i) x) =
        c * (A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
          (flattenInv hn (A.coord i) (A.graph i) x)) := fun i ↦ by
      rw [hpb i, map_smul]
      change A.χ i x * (c * _) = _
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring

private theorem atlasExtendTest_eqOn_domain {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : SmoothBoundaryAtlas hn Ω)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    EqOn (atlasExtendTest hn A φ : EuclideanSpace ℝ (Fin n) → ℝ) φ Ω := by
  intro x hxΩ
  simp only [atlasExtendTest, LinearMap.coe_mk, AddHom.coe_mk, TestFunction.coe_mk]
  have hterm : ∀ i : Fin A.numCharts,
      A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
        (flattenInv hn (A.coord i) (A.graph i) x) = A.ζ i x * φ x := by
    intro i
    by_cases hxU : x ∈ (A.coord i).symm '' normalCylinder (A.a i) (A.b i)
    · have hcyl : A.coord i x ∈ normalCylinder (A.a i) (A.b i) := by
        rcases hxU with ⟨z, hz, rfl⟩
        simpa [(A.coord i).apply_symm_apply] using hz
      have hgt : A.graph i (WithLp.ofLp (A.coord i x)).2 < (WithLp.ofLp (A.coord i x)).1 := by
        have hxΩ' : (A.coord i).symm (A.coord i x) ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
          simpa [(A.coord i).symm_apply_apply] using hxΩ
        exact (A.mem_domain_iff i (A.coord i x) hcyl).mp hxΩ'
      have hc0 : 0 ≤ coord0 hn (flattenInv hn (A.coord i) (A.graph i) x) := by
        rw [coord0_apply hn, flattenInv_coord_zero hn]
        linarith
      rw [seeleySmooth_eq_of_mem_halfSpaceN hn _ hc0]
      simp only [atlasPullback, TestFunction.coe_mk, flattenFwd_flattenInv]
      by_cases hxz : x ∈ tsupport (A.ζ i)
      · rw [A.χ_eq_one i x hxz, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hxz, zero_mul, mul_zero]
    · have hχ0 : A.χ i x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hx ↦ hxU (A.χ_tsupport i hx)
      have hζ0 : A.ζ i x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hx ↦ hxU (A.ζ_tsupport i hx)
      rw [hχ0, hζ0, zero_mul, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← add_mul, A.sum_eq_one x (subset_closure hxΩ), one_mul]

private theorem ae_of_ae_restrict_top {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {P : E → Prop}
    (h : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), P x) : ∀ᵐ x ∂μ, P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem lpNorm_restrict_eq_of_eqOn_zero {E F : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    {μ : Measure E} {U V : Opens E} (hVU : V ≤ U) {g : E → F} (hg_cont : Continuous g)
    (hg : ∀ x ∈ (U : Set E), x ∉ (V : Set E) → g x = 0) :
    lpNorm g 2 (μ.restrict U) = lpNorm g 2 (μ.restrict V) := by
  simp only [lpNorm]
  congr 1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg_cont.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg_cont.aestronglyMeasurable]
  congr 1
  rw [← lintegral_indicator U.isOpen.measurableSet, ← lintegral_indicator V.isOpen.measurableSet]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxV : x ∈ (V : Set E)
  · simp [hxV, hVU hxV]
  · by_cases hxU : x ∈ (U : Set E)
    · simp [hxV, hxU, hg x hxU hxV]
    · simp [hxV, hxU]

private theorem norm_atlasExtendTest_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A : SmoothBoundaryAtlas hn Ω) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
          (atlasExtendTest hn A φ)‖ ≤
        C * ‖Wkp.restrictL (le_top : Ω ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
            φ)‖ := by
  obtain ⟨Chalf, hChalf_nn, hChalf⟩ := norm_ofTestFunctionₗ_seeleySmooth_le hn m
  have hM0_ex : ∃ M0 : ℝ, 0 ≤ M0 ∧
      ∀ j ≤ m, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j A.ζ₀ x‖ ≤ M0 := by
    have hb : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j A.ζ₀ x‖ ≤ B := fun j ↦ by
      obtain ⟨B, hB⟩ := (A.ζ₀_contDiff.continuous_iteratedFDeriv
        (by simp)).bounded_above_of_compact_support
          (A.ζ₀_compactSupport.iteratedFDeriv j)
      exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩
    choose B hB_nn hB using hb
    exact ⟨∑ j ∈ Finset.range (m + 1), B j, Finset.sum_nonneg fun j _ ↦ hB_nn j,
      fun j hj x ↦ (hB j x).trans
        (Finset.single_le_sum (fun r _ ↦ hB_nn r) (Finset.mem_range.mpr (by omega)))⟩
  obtain ⟨M0, hM0_nn, hM0⟩ := hM0_ex
  have hterm_bound : ∀ i : Fin A.numCharts, ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
          (TestFunction.mk
            (fun x ↦ A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
              (flattenInv hn (A.coord i) (A.graph i) x))
            ((A.χ_contDiff i).mul ((seeleySmooth hn (atlasPullback hn A i φ)).contDiff.comp
              (contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i))))
            ((A.χ_compactSupport i).mul_right) (subset_univ _) :
            𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))‖ ≤
          Ci * ‖Wkp.restrictL (le_top : Ω ≤ ⊤) m
            (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
              φ)‖ := by
    intro i
    let Φ := flattenFwd hn (A.coord i) (A.graph i)
    let Ψ := flattenInv hn (A.coord i) (A.graph i)
    have hΦ_cd : ContDiff ℝ ∞ Φ :=
      contDiff_flattenFwd hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
    have hΨ_cd : ContDiff ℝ ∞ Ψ :=
      contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
    obtain ⟨LΦ, hLΦ⟩ := isChangeOfVariables_flattenFwd hn (A.coord i) (A.graph_contDiff i)
      (A.graph_compactSupport i) m
    obtain ⟨LΨ, hLΨ⟩ := isChangeOfVariables_flattenInv hn (A.coord i) (A.graph_contDiff i)
      (A.graph_compactSupport i) m
    have hMχ_ex : ∃ Mχ : ℝ, 0 ≤ Mχ ∧
        ∀ j ≤ m, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j (A.χ i) x‖ ≤ Mχ := by
      have hb : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ j (A.χ i) x‖ ≤ B := fun j ↦ by
        obtain ⟨B, hB⟩ := ((A.χ_contDiff i).continuous_iteratedFDeriv
          (by simp)).bounded_above_of_compact_support
            ((A.χ_compactSupport i).iteratedFDeriv j)
        exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩
      choose B hB_nn hB using hb
      exact ⟨∑ j ∈ Finset.range (m + 1), B j, Finset.sum_nonneg fun j _ ↦ hB_nn j,
        fun j hj x ↦ (hB j x).trans
          (Finset.single_le_sum (fun r _ ↦ hB_nn r) (Finset.mem_range.mpr (by omega)))⟩
    obtain ⟨Mχ, hMχ_nn, hMχ⟩ := hMχ_ex
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      (A.coord i).symm '' normalCylinder (A.a i) (A.b i)
    have hU_open : IsOpen U :=
      (A.coord i).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder (A.a i) (A.b i))
    let Vi : Opens (EuclideanSpace ℝ (Fin n)) := ⟨U ∩ Ω, hU_open.inter Ω.isOpen⟩
    have hVi_le : Vi ≤ Ω := Set.inter_subset_right
    have hΦ_cont : Continuous Φ := hΦ_cd.continuous
    let Wi : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Φ ⁻¹' (Vi : Set (EuclideanSpace ℝ (Fin n))), Vi.isOpen.preimage hΦ_cont⟩
    have hWi_le_H : Wi ≤ halfSpaceN hn := by
      intro x hx
      rcases hx with ⟨hxU, hxΩ⟩
      have hcyl : A.coord i (Φ x) ∈ normalCylinder (A.a i) (A.b i) := by
        rcases hxU with ⟨z, hz, hzx⟩
        rw [← hzx, (A.coord i).apply_symm_apply]
        exact hz
      have hgt : A.graph i (WithLp.ofLp (A.coord i (Φ x))).2 <
          (WithLp.ofLp (A.coord i (Φ x))).1 := by
        have hxΩ' : (A.coord i).symm (A.coord i (Φ x)) ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
          simpa [(A.coord i).symm_apply_apply] using hxΩ
        exact (A.mem_domain_iff i (A.coord i (Φ x)) hcyl).mp hxΩ'
      have heq : x ⟨0, by omega⟩ =
          (WithLp.ofLp (A.coord i (Φ x))).1 - A.graph i (WithLp.ofLp (A.coord i (Φ x))).2 := by
        have hinv := flattenInv_coord_zero hn (A.coord i) (A.graph i) (Φ x)
        rwa [flattenInv_flattenFwd hn (A.coord i) (A.graph i) x] at hinv
      exact (mem_halfSpaceN_iff hn).mpr (by rw [coord0_apply hn]; linarith)
    have hΦ_cov : Wkp.IsChangeOfVariables m Wi Vi Φ LΦ 1 := hLΦ Wi Vi (mapsTo_preimage Φ _)
    have hΨ_cov : Wkp.IsChangeOfVariables m ⊤ ⊤ Ψ LΨ 1 := hLΨ ⊤ ⊤ (mapsTo_univ Ψ _)
    let smOp := Wkp.contDiffOnSMulL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
      uniqueDiffOn_univ hΩ.isBounded.isCompact_closure (subset_univ _) m (A.ζ_contDiff i).contDiffOn
    let compΦ := Wkp.compL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) hΦ_cov
    let compΨ := Wkp.compL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) hΨ_cov
    let Ci : ℝ := 2 ^ (m + 1) * Mχ * ‖compΨ‖ * Chalf * ((m + 1 : ℝ) * ‖compΦ‖ * ‖smOp‖)
    refine ⟨Ci, by positivity, fun φ ↦ ?_⟩
    let u := Wkp.restrictL (le_top : Ω ≤ ⊤) m
      (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m φ)
    let pb := atlasPullback hn A i φ
    let spb := seeleySmooth hn pb
    let w3 := compΨ (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m spb)
    have hspb_ae : (Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m spb) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
        (spb : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ]
      exact testFunctionLp_apply_ae 2 spb
    have hw3_ae : (Wkp.value m w3 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ spb (Ψ x) := by
      filter_upwards [Wkp.value_compL_ae hΨ_cov
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m spb),
        hΨ_cov.ae_comp hspb_ae] with x h1 h2
      exact h1.trans h2
    let termTest : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      TestFunction.mk
        (fun x ↦ A.χ i x * spb (Ψ x))
        ((A.χ_contDiff i).mul (spb.contDiff.comp hΨ_cd))
        ((A.χ_compactSupport i).mul_right) (subset_univ _)
    have hstepA := Wkp.norm_ofTestFunctionₗ_le_of_eqOn_mul (mu := volume) (p := 2) m
      (A.χ_contDiff i) (fun j hj x _ ↦ hMχ j hj x) w3
      ((spb.contDiff.comp hΨ_cd).of_le (by simp)).contDiffOn hw3_ae termTest (fun _ _ ↦ rfl)
    have hstepB : ‖w3‖ ≤ ‖compΨ‖ * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m spb‖ :=
      compΨ.le_opNorm _
    have hstepC : ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m spb‖ ≤
        Chalf * ‖Wkp.restrictL (le_top : halfSpaceN hn ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m pb)‖ := hChalf pb
    let wpb_H := Wkp.restrictL (le_top : halfSpaceN hn ≤ ⊤) m
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m pb)
    have hpb_top_ae : (Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m pb) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (pb : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ]
      exact ae_of_ae_restrict_top
        (testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 pb)
    have hpb_H_ae : (Wkp.value m wpb_H : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))]
        (pb : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [Wkp.value_restrictL_ae (le_top : halfSpaceN hn ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m pb),
        ae_restrict_of_ae hpb_top_ae] with x h1 h2
      exact h1.trans h2
    let w1 := compΦ (Wkp.restrictL hVi_le m (smOp u))
    have hφ_top_ae : (Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ]
      exact ae_of_ae_restrict_top
        (testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 φ)
    have hw1_ae : (Wkp.value m w1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (Wi : Set (EuclideanSpace ℝ (Fin n)))] (pb : EuclideanSpace ℝ (Fin n) → ℝ) := by
      have hsm_ae : (Wkp.value m (Wkp.restrictL hVi_le m (smOp u)) : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict (Vi : Set (EuclideanSpace ℝ (Fin n)))] fun y ↦ A.ζ i y * φ y := by
        filter_upwards [Wkp.value_restrictL_ae hVi_le m (smOp u),
          ae_restrict_of_ae_restrict_of_subset hVi_le
            (Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
              (subset_univ _) m (A.ζ_contDiff i).contDiffOn u),
          ae_restrict_of_ae_restrict_of_subset hVi_le
            (Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) m
              (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m φ)),
          ae_restrict_of_ae hφ_top_ae] with y h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      filter_upwards [Wkp.value_compL_ae hΦ_cov
          (Wkp.restrictL hVi_le m (smOp u)),
        hΦ_cov.ae_comp hsm_ae] with x h1 h2
      exact h1.trans h2
    have hpb_zero_off : ∀ j : ℕ, ∀ x ∈ (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))),
        x ∉ (Wi : Set (EuclideanSpace ℝ (Fin n))) →
        iteratedFDeriv ℝ j (pb : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
      intro j x hxH hxWi
      have hxK : x ∉ Φ ⁻¹' tsupport (A.ζ i) := by
        intro hmem
        apply hxWi
        have hxU : Φ x ∈ U := A.ζ_tsupport i hmem
        refine ⟨hxU, ?_⟩
        have hcyl : A.coord i (Φ x) ∈ normalCylinder (A.a i) (A.b i) := by
          rcases hxU with ⟨z, hz, hzx⟩
          rw [← hzx, (A.coord i).apply_symm_apply]
          exact hz
        have heq : x ⟨0, by omega⟩ =
            (WithLp.ofLp (A.coord i (Φ x))).1 - A.graph i (WithLp.ofLp (A.coord i (Φ x))).2 := by
          have hinv := flattenInv_coord_zero hn (A.coord i) (A.graph i) (Φ x)
          rwa [flattenInv_flattenFwd hn (A.coord i) (A.graph i) x] at hinv
        have hx0 : 0 < x ⟨0, by omega⟩ := by
          rw [← coord0_apply hn x]
          exact (mem_halfSpaceN_iff hn).mp hxH
        have hgt : A.graph i (WithLp.ofLp (A.coord i (Φ x))).2 <
            (WithLp.ofLp (A.coord i (Φ x))).1 := by linarith
        have hdom := (A.mem_domain_iff i (A.coord i (Φ x)) hcyl).mpr hgt
        simpa [(A.coord i).symm_apply_apply] using hdom
      have hopen : IsOpen (Φ ⁻¹' tsupport (A.ζ i))ᶜ :=
        ((isClosed_tsupport _).preimage hΦ_cont).isOpen_compl
      have hev : (pb : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hxK] with y hy
        simp only [pb, atlasPullback, TestFunction.coe_mk]
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => ext v; simp
      | succ j => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : ℝ)) x
    have hstepD : ‖wpb_H‖ ≤ (m + 1 : ℝ) * ‖compΦ‖ * ‖smOp‖ * ‖u‖ := by
      have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m wpb_H
        (pb.contDiff.of_le (by simp)).contDiffOn hpb_H_ae
      have hle_w1 : ∑ j ∈ Finset.range (m + 1),
          lpNorm (iteratedFDeriv ℝ j (pb : EuclideanSpace ℝ (Fin n) → ℝ)) 2
            (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))) ≤
          (m + 1 : ℝ) * ‖w1‖ := by
        calc
          ∑ j ∈ Finset.range (m + 1),
              lpNorm (iteratedFDeriv ℝ j (pb : EuclideanSpace ℝ (Fin n) → ℝ)) 2
                (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))))
              = ∑ j ∈ Finset.range (m + 1),
                  lpNorm (iteratedFDeriv ℝ j (pb : EuclideanSpace ℝ (Fin n) → ℝ)) 2
                    (volume.restrict (Wi : Set (EuclideanSpace ℝ (Fin n)))) :=
                Finset.sum_congr rfl fun j _ ↦
                  lpNorm_restrict_eq_of_eqOn_zero hWi_le_H
                    (pb.contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
                    (hpb_zero_off j)
          _ ≤ ∑ _ ∈ Finset.range (m + 1), ‖w1‖ :=
                Finset.sum_le_sum fun j hj ↦
                  Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m w1
                    (pb.contDiff.of_le (by simp)).contDiffOn hw1_ae j
                    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          _ = (m + 1 : ℝ) * ‖w1‖ := by simp
      have hw1_le : ‖w1‖ ≤ ‖compΦ‖ * ‖smOp‖ * ‖u‖ := by
        have h1 : ‖w1‖ ≤ ‖compΦ‖ * (‖smOp‖ * ‖u‖) :=
          (compΦ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((Wkp.norm_restrictL_le hVi_le m (smOp u)).trans (smOp.le_opNorm u))
            (norm_nonneg compΦ))
        linarith [mul_assoc ‖compΦ‖ ‖smOp‖ ‖u‖]
      exact hsum.trans (hle_w1.trans (by
        calc
          (m + 1 : ℝ) * ‖w1‖ ≤ (m + 1 : ℝ) * (‖compΦ‖ * ‖smOp‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hw1_le (by positivity)
          _ = (m + 1 : ℝ) * ‖compΦ‖ * ‖smOp‖ * ‖u‖ := by ring))
    calc
      _ ≤ 2 ^ (m + 1) * Mχ * ‖w3‖ := hstepA
      _ ≤ 2 ^ (m + 1) * Mχ * (‖compΨ‖ * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m spb‖) :=
          mul_le_mul_of_nonneg_left hstepB (by positivity)
      _ ≤ 2 ^ (m + 1) * Mχ * (‖compΨ‖ * (Chalf * ‖wpb_H‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstepC (norm_nonneg _))
            (by positivity)
      _ ≤ 2 ^ (m + 1) * Mχ * (‖compΨ‖ * (Chalf * ((m + 1 : ℝ) * ‖compΦ‖ * ‖smOp‖ * ‖u‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hstepD hChalf_nn) (norm_nonneg _)) (by positivity)
      _ = Ci * ‖u‖ := by simp [Ci]; ring
  choose Ci hCi_nn hCi using hterm_bound
  refine ⟨2 ^ (m + 1) * M0 + ∑ i : Fin A.numCharts, Ci i,
    add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hCi_nn i), fun φ ↦ ?_⟩
  let u := Wkp.restrictL (le_top : Ω ≤ ⊤) m
    (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m φ)
  let t0_Ω : 𝓓(Ω, ℝ) :=
    TestFunction.mk (fun x ↦ A.ζ₀ x * φ x) (A.ζ₀_contDiff.mul φ.contDiff)
      A.ζ₀_compactSupport.mul_right ((tsupport_mul_subset_left).trans A.ζ₀_tsupport)
  let t0_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    TestFunction.monoCLM ℝ t0_Ω
  let ti : Fin A.numCharts → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := fun i ↦
    TestFunction.mk
      (fun x ↦ A.χ i x * seeleySmooth hn (atlasPullback hn A i φ)
        (flattenInv hn (A.coord i) (A.graph i) x))
      ((A.χ_contDiff i).mul ((seeleySmooth hn (atlasPullback hn A i φ)).contDiff.comp
        (contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i))))
      ((A.χ_compactSupport i).mul_right) (subset_univ _)
  have hdecomp : atlasExtendTest hn A φ = t0_top + ∑ i : Fin A.numCharts, ti i := by
    ext x
    simp [atlasExtendTest, t0_top, t0_Ω, ti, TestFunction.monoCLM_apply]
  rw [hdecomp, map_add, map_sum]
  have h0_bound : ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m t0_top‖ ≤
      2 ^ (m + 1) * M0 * ‖u‖ := by
    have hext : Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m t0_top =
        (Wkp0.extendByZeroₗᵢ (le_top : Ω ≤ ⊤) m
          (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) m t0_Ω) :
            Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 m) := by
      rw [Wkp0.extendByZeroₗᵢ_ofTestFunctionₗ, Wkp0.coe_ofTestFunctionₗ]
    rw [hext]
    change ‖Wkp0.extendByZeroₗᵢ (le_top : Ω ≤ ⊤) m
      (Wkp0.ofTestFunctionₗ (mu := volume) (p := 2) m t0_Ω)‖ ≤ _
    rw [(Wkp0.extendByZeroₗᵢ (le_top : Ω ≤ ⊤) m).norm_map]
    rw [← Submodule.norm_coe, Wkp0.coe_ofTestFunctionₗ]
    have hφ_top_ae : (Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ]
      exact ae_of_ae_restrict_top
        (testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 φ)
    have hu_ae : (Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin n)))] (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m φ),
        ae_restrict_of_ae hφ_top_ae] with x h1 h2
      exact h1.trans h2
    exact Wkp.norm_ofTestFunctionₗ_le_of_eqOn_mul m A.ζ₀_contDiff
      (fun j hj x _ ↦ hM0 j hj x) u (φ.contDiff.of_le (by simp)).contDiffOn hu_ae t0_Ω
      (fun _ _ ↦ rfl)
  calc
    ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m t0_top +
        ∑ i : Fin A.numCharts, Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m (ti i)‖
        ≤ ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m t0_top‖ +
            ∑ i : Fin A.numCharts, ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m (ti i)‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ 2 ^ (m + 1) * M0 * ‖u‖ + ∑ i : Fin A.numCharts, Ci i * ‖u‖ :=
          add_le_add h0_bound (Finset.sum_le_sum fun i _ ↦ hCi i φ)
    _ = (2 ^ (m + 1) * M0 + ∑ i : Fin A.numCharts, Ci i) * ‖u‖ := by
          rw [← Finset.sum_mul, add_mul]

/-- **Global Seeley extension on smooth bounded domains.** On any smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), there exists a simultaneous compatible family of bounded linear extension
operators `E m : W^{m,2}(Ω) →L[ℝ] W^{m,2}(ℝⁿ)` (`m : ℕ`) with `restrictL (E m u) = u` and
`lowerOrder m (E (m + 1) u) = E m (lowerOrder m u)`. -/
theorem exists_smoothDomainSeeleyExtension {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ E : (m : ℕ) → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m →L[ℝ]
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 m,
      (∀ m u, Wkp.restrictL (le_top : Ω ≤ ⊤) m (E m u) = u) ∧
      (∀ m u, Wkp.lowerOrder m (E (m + 1) u) = E m (Wkp.lowerOrder m u)) := by
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ
  let res : (m : ℕ) → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) →ₗ[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m := fun m ↦
    (Wkp.restrictL (le_top : Ω ≤ ⊤) m).toLinearMap.comp
      (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m)
  let extLin : (m : ℕ) → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) →ₗ[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 m := fun m ↦
    (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m).comp
      (atlasExtendTest hn A)
  let E : (m : ℕ) → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 m := fun m ↦
    (extLin m).extendOfNorm (res m)
  have hE_test : ∀ m φ, E m (res m φ) = extLin m φ := fun m φ ↦ by
    obtain ⟨C, _, hC⟩ := norm_atlasExtendTest_le hn hΩ A m
    exact LinearMap.extendOfNorm_eq (denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hn hΩ m)
      ⟨C, hC⟩ φ
  refine ⟨E, fun m u ↦ ?_, fun m u ↦ ?_⟩
  · have hfn : (fun v ↦ Wkp.restrictL (le_top : Ω ≤ ⊤) m (E m v)) = id := by
      refine Continuous.ext_on (denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hn hΩ m)
        ((Wkp.restrictL (le_top : Ω ≤ ⊤) m).continuous.comp (E m).continuous) continuous_id ?_
      rintro _ ⟨φ, rfl⟩
      change Wkp.restrictL (le_top : Ω ≤ ⊤) m (E m (res m φ)) = res m φ
      rw [hE_test m φ]
      refine Wkp.ext m (Lp.ext ?_)
      have hext_ae : (Wkp.value m (extLin m φ) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
          (atlasExtendTest hn A φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
        change (Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m
          (atlasExtendTest hn A φ)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] _
        rw [Wkp.value_ofTestFunctionₗ]
        exact ae_of_ae_restrict_top (testFunctionLp_apply_ae
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 (atlasExtendTest hn A φ))
      have hφ_ae : (Wkp.value m (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m φ) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [Wkp.value_ofTestFunctionₗ]
        exact ae_of_ae_restrict_top (testFunctionLp_apply_ae
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 φ)
      filter_upwards [Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) m (extLin m φ),
        Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m φ),
        ae_restrict_of_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hext_ae,
        ae_restrict_of_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hφ_ae,
        ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 h4 hxΩ
      dsimp only [res, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [h1, h2, h3, h4, atlasExtendTest_eqOn_domain hn A φ hxΩ]
    exact congrFun hfn u
  · have hfn : (fun v ↦ Wkp.lowerOrder m (E (m + 1) v)) =
        (fun v ↦ E m (Wkp.lowerOrder m v)) := by
      have hcont1 : Continuous (fun v ↦ Wkp.lowerOrder m (E (m + 1) v)) := by
        have : (fun v ↦ Wkp.lowerOrder m (E (m + 1) v)) =
            (Wkp.lowerOrderL m).comp (E (m + 1)) := funext fun v ↦ (Wkp.lowerOrderL_apply m _).symm
        rw [this]
        exact ((Wkp.lowerOrderL m).comp (E (m + 1))).continuous
      have hcont2 : Continuous (fun v ↦ E m (Wkp.lowerOrder m v)) := by
        have : (fun v ↦ E m (Wkp.lowerOrder m v)) =
            (E m).comp (Wkp.lowerOrderL m) := funext fun v ↦ by
          rw [ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
        rw [this]
        exact ((E m).comp (Wkp.lowerOrderL m)).continuous
      refine Continuous.ext_on (denseRange_restrictL_ofTestFunctionₗ_smoothDomain_wkp hn hΩ (m + 1))
        hcont1 hcont2 ?_
      rintro _ ⟨φ, rfl⟩
      change Wkp.lowerOrder m (E (m + 1) (res (m + 1) φ)) = E m (Wkp.lowerOrder m (res (m + 1) φ))
      have hres_low : Wkp.lowerOrder m (res (m + 1) φ) = res m φ := by
        dsimp only [res, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        rw [Wkp.lowerOrder_restrictL, Wkp.lowerOrder_ofTestFunctionₗ]
      rw [hE_test (m + 1) φ, hres_low, hE_test m φ]
      dsimp only [extLin, LinearMap.comp_apply]
      rw [Wkp.lowerOrder_ofTestFunctionₗ]
    exact congrFun hfn u

/-- **Global `C^∞(ℝⁿ)` representative from all `W^{m,2}(Ω)` orders.** On a smooth bounded domain
`Ω ⊆ ℝⁿ` (`n ≥ 2`), any function agreeing a.e. on `Ω` with an element of `W^{m,2}(Ω)` for every
`m : ℕ` admits a globally smooth representative `g ∈ C^∞(ℝⁿ)` agreeing with it a.e. on `Ω`. -/
theorem exists_globalSmoothRepresentative_of_forall_wkp {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ m : ℕ, ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 m,
      (Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin n)))] u) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ g ∧ u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] g := by
  obtain ⟨E, hres, hlow⟩ := exists_smoothDomainSeeleyExtension hn hΩ
  choose w hw using h
  have hw_low : ∀ m, Wkp.lowerOrder m (w (m + 1)) = w m := fun m ↦ by
    refine Wkp.ext m (Lp.ext ?_)
    rw [← Wkp.value_succ]
    exact (hw (m + 1)).trans (hw m).symm
  have hE_val : ∀ m, Wkp.value m (E m (w m)) = Wkp.value 0 (E 0 (w 0)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Wkp.value_succ, hlow m (w (m + 1)), hw_low m, ih]
  obtain ⟨g, hg_on, hvg⟩ := TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp
    (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (u := (Wkp.value 0 (E 0 (w 0)) : EuclideanSpace ℝ (Fin n) → ℝ))
    fun m ↦ ⟨E m (w m), by rw [hE_val m]⟩
  refine ⟨g, contDiffOn_univ.mp hg_on, ?_⟩
  have hres0 : Wkp.restrictL (le_top : Ω ≤ ⊤) 0 (E 0 (w 0)) = w 0 := hres 0 (w 0)
  have hval_res := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) 0 (E 0 (w 0))
  rw [hres0] at hval_res
  have hvg_top : (Wkp.value 0 (E 0 (w 0)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g :=
    ae_of_ae_restrict_top hvg
  filter_upwards [hw 0, hval_res,
    ae_restrict_of_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hvg_top]
    with x hx1 hx2 hx3
  exact hx1.symm.trans (hx2.trans hx3)

private theorem norm_multilinear_le_sum_basis {n j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ‖M‖ ≤ ∑ I : Fin j → Fin n,
      |M (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  have hv : ∀ r : Fin j, v r = ∑ k : Fin n, (v r k) • EuclideanSpace.single k (1 : ℝ) := by
    intro r
    ext i
    simp [Pi.single_apply]
  have hexp : M v = ∑ I : Fin j → Fin n,
      (∏ r : Fin j, v r (I r)) * M (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ)) := by
    have hv_eq : v = fun r ↦ ∑ k ∈ (Finset.univ : Finset (Fin n)),
        (v r k) • EuclideanSpace.single k (1 : ℝ) := funext hv
    conv_lhs => rw [hv_eq]
    rw [M.map_sum_finset]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simpa only [smul_eq_mul] using
      M.map_smul_univ (fun r ↦ v r (I r)) (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
  rw [Real.norm_eq_abs, hexp, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
  rw [abs_mul, Finset.abs_prod, mul_comm |M _|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine prod_le_prod_nonneg (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (I r)

private def partialTest {n j : ℕ} (I : Fin j → Fin n)
    (f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ
      (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
  TestFunction.mk
    (fun x ↦ ev (iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x))
    (ev.contDiff.comp (f.contDiff.iteratedFDeriv_right (by simp)))
    (HasCompactSupport.comp_left (f.hasCompactSupport.iteratedFDeriv j) (map_zero ev))
    (subset_univ _)

private theorem norm_iteratedFDeriv_iteratedFDeriv_eq {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ∀ (j r : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E → F) (x : E),
      ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (r + j) f x‖
  | 0, r, F, _, _, f, x => by
    have heq : iteratedFDeriv ℝ 0 f = (continuousMultilinearCurryFin0 ℝ E F).symm ∘ f := by
      ext y v; simp [iteratedFDeriv_zero_apply]
    rw [heq, (continuousMultilinearCurryFin0 ℝ E F).symm.norm_iteratedFDeriv_comp_left, add_zero]
  | j + 1, r, F, _, _, f, x => by
    have heq : iteratedFDeriv ℝ (j + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ j E F).symm ∘ iteratedFDeriv ℝ j (fderiv ℝ f) :=
      funext fun y ↦ iteratedFDeriv_succ_eq_comp_right
    rw [heq, (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_iteratedFDeriv_eq j r (fderiv ℝ f) x, norm_iteratedFDeriv_fderiv,
      Nat.add_assoc]

private theorem norm_ofTestFunctionₗ_partialTest_le {n k j : ℕ} (I : Fin j → Fin n)
    (f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) k
        (partialTest I f)‖ ≤
      (k + 1 : ℝ) *
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) (k + j)
          f‖ := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ
      (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
  have hev_norm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ ?_
    have h1 := M.le_opNorm (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))
    have hprod : ∏ r : Fin j, ‖EuclideanSpace.single (I r) (1 : ℝ)‖ = 1 :=
      Finset.prod_eq_one fun r _ ↦ by
        rw [EuclideanSpace.norm_eq]
        simp [PiLp.single_apply]
    simpa [ev, hprod] using h1
  let topO : Opens (EuclideanSpace ℝ (Fin n)) := ⊤
  let wf := Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
    (k + j) f
  let wp := Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
    k (partialTest I f)
  have hwf_ae : (Wkp.value (k + j) wf : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (topO : Set (EuclideanSpace ℝ (Fin n)))] (f : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 f
  have hwp_ae : (Wkp.value k wp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
      (topO : Set (EuclideanSpace ℝ (Fin n)))]
      (partialTest I f : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]; exact testFunctionLp_apply_ae 2 (partialTest I f)
  have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k wp
    ((partialTest I f).contDiff.of_le (by simp)).contDiffOn hwp_ae
  refine hsum.trans ?_
  calc
    ∑ r ∈ Finset.range (k + 1),
        lpNorm (iteratedFDeriv ℝ r (partialTest I f : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n))))
        ≤ ∑ r ∈ Finset.range (k + 1),
            lpNorm (iteratedFDeriv ℝ (r + j) (f : EuclideanSpace ℝ (Fin n) → ℝ)) 2
              (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfin : eLpNorm (iteratedFDeriv ℝ (r + j) (f : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n)))) ≠ (⊤ : ℝ≥0∞) :=
        (Wkp.memLp_iteratedFDeriv_of_contDiffOn (k + j) wf (f.contDiff.of_le (by simp)).contDiffOn
          hwf_ae (r + j) (by omega)).eLpNorm_ne_top
      have hmeas_r : AEStronglyMeasurable
          (iteratedFDeriv ℝ r (partialTest I f : EuclideanSpace ℝ (Fin n) → ℝ))
          (volume.restrict (topO : Set (EuclideanSpace ℝ (Fin n)))) :=
        ((partialTest I f).contDiff.continuous_iteratedFDeriv
          (WithTop.coe_le_coe.mpr le_top)).aestronglyMeasurable
      refine ENNReal.toReal_mono hfin (eLpNorm_mono_ae hmeas_r (Eventually.of_forall fun x ↦ ?_))
      have h1 : ‖iteratedFDeriv ℝ r (partialTest I f : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
          ‖ev‖ *
            ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ)) x‖ :=
        ev.norm_iteratedFDeriv_comp_left (n := r)
          ((f.contDiff.iteratedFDeriv_right (by simp)).contDiffAt) (WithTop.coe_le_coe.mpr le_top)
      have h2 : ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ)) x‖ =
          ‖iteratedFDeriv ℝ (r + j) (f : EuclideanSpace ℝ (Fin n) → ℝ) x‖ :=
        norm_iteratedFDeriv_iteratedFDeriv_eq j r (f : EuclideanSpace ℝ (Fin n) → ℝ) x
      exact h1.trans (by rw [h2]; exact mul_le_of_le_one_left (norm_nonneg _) hev_norm)
    _ ≤ ∑ _ ∈ Finset.range (k + 1), ‖wf‖ :=
      Finset.sum_le_sum fun r hr ↦
        Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn (k + j) wf
          (f.contDiff.of_le (by simp)).contDiffOn hwf_ae (r + j)
          (by have := Finset.mem_range.mp hr; omega)
    _ = (k + 1 : ℝ) * ‖wf‖ := by simp

private theorem norm_iteratedFDeriv_testFunction_le {n j : ℕ}
    (hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * (n / 2 + 1))
    (f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
      (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
        ((n / 2 + 1 : ℕ) + 1 : ℝ) *
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
          ((n / 2 + 1) + j) f‖ := by
  let k : ℕ := n / 2 + 1
  refine (norm_multilinear_le_sum_basis _).trans ?_
  have hI : ∀ I : Fin j → Fin n,
      |iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x
        (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))| ≤
      ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * (k + 1 : ℝ) *
        ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖ := by
    intro I
    let wI := Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
      k (partialTest I f)
    have hcont_eq : (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI :
        EuclideanSpace ℝ (Fin n) → ℝ) = partialTest I f := by
      have hae : (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] partialTest I f := by
        refine (Wkp.value_ae_eq_toZeroAtInfty hk wI).symm.trans ?_
        rw [Wkp.value_ofTestFunctionₗ]
        exact ae_of_ae_restrict_top (testFunctionLp_apply_ae
          (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 (partialTest I f))
      exact Measure.eq_of_ae_eq hae (Wkp.toZeroAtInfty hk wI).continuous
        (partialTest I f).continuous
    have hpt : |partialTest I f x| ≤ ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI‖ := by
      rw [← hcont_eq, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (Wkp.toZeroAtInfty hk wI).toBCF.norm_coe_le_norm x
    have hop := (Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk).le_opNorm wI
    have hpart := norm_ofTestFunctionₗ_partialTest_le (k := k) I f
    calc
      |iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x
          (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))|
          = |partialTest I f x| := rfl
      _ ≤ ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk wI‖ := hpt
      _ ≤ ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ‖wI‖ := hop
      _ ≤ ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
            ((k + 1 : ℝ) * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖) :=
          mul_le_mul_of_nonneg_left hpart (norm_nonneg _)
      _ = ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * (k + 1 : ℝ) *
            ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖ := by ring
  calc
    ∑ I : Fin j → Fin n,
        |iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℝ) x
          (fun r ↦ EuclideanSpace.single (I r) (1 : ℝ))|
        ≤ ∑ _ : Fin j → Fin n,
            (‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * (k + 1 : ℝ) *
              ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖) :=
          Finset.sum_le_sum fun I _ ↦ hI I
    _ = (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
          ((k : ℝ) + 1) * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) f‖ := by
          simp [Fintype.card_fin, mul_assoc]

private theorem norm_wkp_le_of_le_order {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {r m : ℕ} (_ : r ≤ m) (f : 𝓓(Ω, ℝ)),
      ‖Wkp.ofTestFunctionₗ (mu := mu) (p := p) r f‖ ≤
        ‖Wkp.ofTestFunctionₗ (mu := mu) (p := p) m f‖
  | r, m, hrm, f => by
    induction hrm with
    | refl => exact le_rfl
    | @step m' hrm' ih =>
      refine ih.trans ?_
      rw [← Wkp.lowerOrder_ofTestFunctionₗ (mu := mu) (p := p) m' f]
      exact Wkp.norm_lowerOrder_le m' (Wkp.ofTestFunctionₗ (mu := mu) (p := p) (m' + 1) f)

private theorem tendstoUniformly_iteratedFDeriv_of_tendsto_wkp {n j : ℕ}
    (hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * (n / 2 + 1))
    {f : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)}
    {w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 ((n / 2 + 1) + j)}
    (hf : Tendsto (fun m ↦
      Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
        ((n / 2 + 1) + j) (f m)) atTop (𝓝 w)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ j g ∧
      (Wkp.value ((n / 2 + 1) + j) w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] g ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ j g x‖ ≤
          (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
            ((n / 2 + 1 : ℕ) + 1 : ℝ) * ‖w‖ := by
  let k : ℕ := n / 2 + 1
  let K : ℕ → ℝ := fun r ↦
    (n : ℝ) ^ r * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ((k : ℝ) + 1)
  have hK_nn : ∀ r, 0 ≤ K r := fun r ↦ by positivity
  have hcauchy_w : CauchySeq (fun m ↦
      Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
        (k + j) (f m)) := hf.cauchySeq
  have hbound_r : ∀ r ≤ j, ∀ (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
      (x : EuclideanSpace ℝ (Fin n)),
      ‖iteratedFDeriv ℝ r (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
        K r * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) φ‖ := by
    intro r hr φ x
    exact (norm_iteratedFDeriv_testFunction_le hk φ x).trans
      (mul_le_mul_of_nonneg_left (norm_wkp_le_of_le_order (by omega) φ) (hK_nn r))
  have hex_lim : ∀ r ≤ j,
      ∃ F : EuclideanSpace ℝ (Fin n) →
        ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n)) ℝ,
      Continuous F ∧
      TendstoUniformly (fun m x ↦ iteratedFDeriv ℝ r (f m : EuclideanSpace ℝ (Fin n) → ℝ) x)
        F atTop := by
    intro r hr
    have huc : UniformCauchySeqOn
        (fun m x ↦ iteratedFDeriv ℝ r (f m : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop Set.univ := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_w (ε / (K r + 1)) (by positivity)
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ x _ ↦ ?_⟩
      rw [dist_eq_norm]
      have hsub : iteratedFDeriv ℝ r (f m₁ : EuclideanSpace ℝ (Fin n) → ℝ) x -
          iteratedFDeriv ℝ r (f m₂ : EuclideanSpace ℝ (Fin n) → ℝ) x =
          iteratedFDeriv ℝ r ((f m₁ - f m₂ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
            EuclideanSpace ℝ (Fin n) → ℝ) x := by
        have hcoe : ((f m₁ - f m₂ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
            EuclideanSpace ℝ (Fin n) → ℝ) =
            (f m₁ : EuclideanSpace ℝ (Fin n) → ℝ) - (f m₂ : EuclideanSpace ℝ (Fin n) → ℝ) := rfl
        rw [hcoe, iteratedFDeriv_sub_apply ((f m₁).contDiff.contDiffAt.of_le (by simp))
          ((f m₂).contDiff.contDiffAt.of_le (by simp))]
      rw [hsub]
      have hle := hbound_r r hr (f m₁ - f m₂) x
      rw [map_sub] at hle
      have hdist := hN m₁ hm₁ m₂ hm₂
      rw [dist_eq_norm] at hdist
      calc
        ‖iteratedFDeriv ℝ r ((f m₁ - f m₂ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
            EuclideanSpace ℝ (Fin n) → ℝ) x‖
            ≤ K r * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) (f m₁) -
                Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) (f m₂)‖ := hle
        _ ≤ K r * (ε / (K r + 1)) := mul_le_mul_of_nonneg_left hdist.le (hK_nn r)
        _ < ε := by
          have hpos : 0 < K r + 1 := by linarith [hK_nn r]
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
    have hpt : ∀ x, ∃ y, Tendsto
        (fun m ↦ iteratedFDeriv ℝ r (f m : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop (𝓝 y) := by
      intro x
      exact cauchySeq_tendsto_of_complete (huc.cauchySeq (mem_univ x))
    choose F hF using hpt
    have htu : TendstoUniformly
        (fun m x ↦ iteratedFDeriv ℝ r (f m : EuclideanSpace ℝ (Fin n) → ℝ) x) F atTop := by
      rw [← tendstoUniformlyOn_univ]
      exact huc.tendstoUniformlyOn_of_tendsto fun x _ ↦ hF x
    exact ⟨F, htu.continuous (Eventually.of_forall fun m ↦
      (f m).contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).frequently, htu⟩
  choose F hF_cont hF_tu using hex_lim
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ F 0 (Nat.zero_le j) x 0
  have hF_deriv : ∀ r (hr : r + 1 ≤ j) (x : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (F r (by omega))
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ (F (r + 1) hr x)) x := by
    intro r hr x
    let e := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ
    have htu' : TendstoUniformly
        (fun m y ↦ e (iteratedFDeriv ℝ (r + 1) (f m : EuclideanSpace ℝ (Fin n) → ℝ) y))
        (fun y ↦ e (F (r + 1) hr y)) atTop :=
      e.isometry.uniformContinuous.comp_tendstoUniformly (hF_tu (r + 1) hr)
    refine hasFDerivAt_of_tendstoUniformly htu' (fun m y ↦ ?_)
      (fun y ↦ (hF_tu r (by omega)).tendsto_at y) x
    have hfd := ((f m).contDiff.differentiable_iteratedFDeriv (m := r)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r)) y).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at hfd
  have hF_it : ∀ r (hr : r ≤ j), iteratedFDeriv ℝ r g = F r hr := by
    intro r hr
    induction r with
    | zero =>
      ext x v
      have hv : v = 0 := Subsingleton.elim _ _
      simp [g, hv, iteratedFDeriv_zero_apply]
    | succ r ih =>
      let e := continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ext x v
      have h1 : fderiv ℝ (iteratedFDeriv ℝ r g) x = e (F (r + 1) hr x) := by
        rw [ih (by omega)]
        exact (hF_deriv r hr x).fderiv
      rw [fderiv_iteratedFDeriv] at h1
      exact congrArg (fun M ↦ M v) (e.injective h1)
  have hg_cd : ContDiff ℝ j g := by
    rw [contDiff_nat_iff_continuous_differentiable]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hF_it r hr]
      exact hF_cont r hr
    · rw [hF_it r (Nat.le_of_lt hr)]
      exact fun x ↦ (hF_deriv r hr x).differentiableAt
  refine ⟨g, hg_cd, ?_, fun x ↦ ?_⟩
  · have hL2 : Tendsto (fun m ↦ Wkp.value (k + j)
        (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
          (k + j) (f m))) atTop (𝓝 (Wkp.value (k + j) w)) := by
      simpa only [Function.comp_def, Wkp.valueL_apply] using
        ((Wkp.valueL (k + j)).continuous.tendsto w).comp hf
    obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
    have hfn_ae : ∀ m, (Wkp.value (k + j)
        (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
          (k + j) (f m)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f m := fun m ↦ by
      rw [Wkp.value_ofTestFunctionₗ]
      exact ae_of_ae_restrict_top (testFunctionLp_apply_ae
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 (f m))
    have hns_ae' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        Tendsto (fun m ↦ Wkp.value (k + j)
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) (f (ns m))) x)
          atTop (𝓝 (Wkp.value (k + j) w x)) :=
      ae_of_ae_restrict_top hns_ae
    filter_upwards [hns_ae', ae_all_iff.mpr hfn_ae] with x hx hfx
    have hpt : Tendsto (fun m ↦ (f (ns m) : EuclideanSpace ℝ (Fin n) → ℝ) x) atTop (𝓝 (g x)) := by
      have h0 := ((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n)) ℝ 0).continuous.tendsto _).comp
        (((hF_tu 0 (Nat.zero_le j)).tendsto_at x).comp hns_mono.tendsto_atTop)
      simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
        iteratedFDeriv_zero_apply, g] using h0
    exact tendsto_nhds_unique (hx.congr fun m ↦ hfx (ns m)) hpt
  · rw [hF_it j le_rfl]
    have h1 : Tendsto (fun m ↦ ‖iteratedFDeriv ℝ j (f m : EuclideanSpace ℝ (Fin n) → ℝ) x‖)
        atTop (𝓝 ‖F j le_rfl x‖) := ((hF_tu j le_rfl).tendsto_at x).norm
    have h2 : Tendsto (fun m ↦ K j * ‖Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + j) (f m)‖)
        atTop (𝓝 (K j * ‖w‖)) := (hf.norm).const_mul (K j)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m ↦ hbound_r j le_rfl (f m) x)

/-- **Quantitative `C^j(closure Ω)` Sobolev bound on smooth bounded domains.** On any smooth
bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), for every `j : ℕ`, there exists `C ≥ 0` such that for
`k = n / 2 + 1`, every `u ∈ W^{k+j,2}(Ω)` and every `g ∈ C^j(ℝⁿ)` agreeing with `u` a.e. on `Ω`
satisfies `‖D^j g(x)‖ ≤ C ‖u‖_{W^{k+j,2}(Ω)}` for all `x ∈ closure Ω`. -/
theorem exists_smoothDomain_sobolev_contDiff_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 ((n / 2 + 1) + j))
        (g : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ j g →
        (Wkp.value ((n / 2 + 1) + j) u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin n)))] g →
        ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖iteratedFDeriv ℝ j g x‖ ≤ C * ‖u‖ := by
  obtain ⟨E, hres, _⟩ := exists_smoothDomainSeeleyExtension hn hΩ
  let k : ℕ := n / 2 + 1
  have hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * k := by
    rw [finrank_euclideanSpace_fin]
    omega
  let C : ℝ := (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ *
    ((k : ℝ) + 1) * ‖E (k + j)‖
  refine ⟨C, by positivity, fun u g hg hug x hxcl ↦ ?_⟩
  have hdense := Wkp.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) (by norm_num) (k + j)
  obtain ⟨f, hf⟩ := mem_closure_iff_seq_limit.mp (hdense (E (k + j) u))
  choose φ hφ using hf.1
  have hf' : Tendsto (fun m ↦
      Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2)
        (k + j) (φ m)) atTop (𝓝 (E (k + j) u)) :=
    hf.2.congr fun m ↦ (hφ m).symm
  obtain ⟨gt, hgt_cd, hgt_ae, hgt_bound⟩ := tendstoUniformly_iteratedFDeriv_of_tendsto_wkp hk hf'
  have hae_Ω : g =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] gt := by
    have hval := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) (k + j) (E (k + j) u)
    rw [hres (k + j) u] at hval
    filter_upwards [hug, hval,
      ae_restrict_of_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hgt_ae]
      with y h1 h2 h3
    exact h1.symm.trans (h2.trans h3)
  have heq_Ω : EqOn g gt (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Measure.eqOn_open_of_ae_eq hae_Ω Ω.isOpen hg.continuous.continuousOn
      hgt_cd.continuous.continuousOn
  have hit_eq_Ω : EqOn (iteratedFDeriv ℝ j g) (iteratedFDeriv ℝ j gt)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun y hy ↦
    ((heq_Ω.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hy)).iteratedFDeriv ℝ j).eq_of_nhds
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) |
      iteratedFDeriv ℝ j g y = iteratedFDeriv ℝ j gt y} :=
    isClosed_eq (hg.continuous_iteratedFDeriv le_rfl) (hgt_cd.continuous_iteratedFDeriv le_rfl)
  have hit_eq_x : iteratedFDeriv ℝ j g x = iteratedFDeriv ℝ j gt x :=
    closure_minimal hit_eq_Ω hclosed hxcl
  rw [hit_eq_x]
  refine (hgt_bound x).trans ?_
  calc
    (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ((k : ℝ) + 1) *
        ‖E (k + j) u‖
        ≤ (n : ℝ) ^ j * ‖Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hk‖ * ((k : ℝ) + 1) *
            (‖E (k + j)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((E (k + j)).le_opNorm u) (by positivity)
    _ = C * ‖u‖ := by simp [C]; ring

end TauCeti.PDE
