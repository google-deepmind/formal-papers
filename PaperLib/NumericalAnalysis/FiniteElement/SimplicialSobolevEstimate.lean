module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate.Projection
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Simplicial Sobolev Bramble–Hilbert and `L^∞` Approximation Estimates

Develops higher-order Sobolev approximation estimates on shape-regular `d`-simplices
`T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d` (`[NeZero d]`):

1. **Simplicial Sobolev Bramble–Hilbert approximation**: `H^m` (`0 ≤ m ≤ k + 1`) approximation
   for `W^{k+1,2}(Ω_T)` and `ContDiffOn ℝ (k + 1)` functions via reference-simplex Deny–Lions
   compactness and affine pullback.
2. **Low-dimensional `L^∞` approximation**: for `1 ≤ d ≤ 3` and `k ≥ 1`, `L^∞` approximation
   by degree-`k` polynomials in terms of `(diam T)^{k + 1 - d/2} |u|_{H^{k+1}(T)}`.
3. **Non-vacuity and sharpness witnesses**: concrete bounds on `refTriangle2D` and counterexamples
   on `thinTriangle2D` (`ε → 0⁺`).
-/

@[expose] public section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient Pointwise RealInnerProductSpace Topology

/-! ### 1. Simplicial Sobolev Bramble–Hilbert Approximation -/

section SimplicialSobolevBrambleHilbert

variable {d : ℕ}
private lemma exists_refSimplex_poly_approx_const_smooth (d : ℕ) [NeZero d] :
    ∀ m : ℕ, ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ m f (simplexOpens (refSimplex d)) →
      (∀ i ≤ m, MemLp (iteratedFDeriv ℝ i f) 2
        (volume.restrict (simplexOpens (refSimplex d) : Set _))) →
      ∃ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (m - 1),
        ∀ j ≤ m,
          lpNorm (iteratedFDeriv ℝ j (fun x ↦ f x - q.val x)) 2
              (volume.restrict (simplexOpens (refSimplex d) : Set _)) ≤
            C * lpNorm (iteratedFDeriv ℝ m f) 2
              (volume.restrict (simplexOpens (refSimplex d) : Set _))
  | 0 => ⟨1, zero_lt_one, fun _ _ _ ↦ ⟨0, fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simp⟩⟩
  | m + 1 => by
    obtain ⟨Cm, hCm, hIH⟩ := exists_refSimplex_poly_approx_const_smooth d m
    let Ω := simplexOpens (refSimplex d)
    let Cpw : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) ^
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) /
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hCpw_nn : 0 ≤ Cpw := by positivity
    let C : ℝ := max 1 (max (Cm * (Cpw + 1)) (Cpw + 1))
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f hf hmem ↦ ?_⟩
    have hΩ_open : IsOpen (Ω : Set (EuclideanSpace ℝ (Fin d))) := Ω.isOpen
    have hΩ_conv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      convex_simplexOpens (refSimplex d)
    have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      isBounded_simplexOpens (refSimplex d)
    have hΩ_pos : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
      volume_simplexOpens_ne_zero (refSimplex d)
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
    let Af : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ :=
      ⨍ x in (Ω : Set _), iteratedFDeriv ℝ m f x ∂volume
    have hf_m : ContDiffOn ℝ m f Ω := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have hAf_int : Integrable (iteratedFDeriv ℝ m f) (volume.restrict (Ω : Set _)) :=
      (hmem m (Nat.le_succ m)).integrable one_le_two
    have hAf_symm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin d)),
        Af (v ∘ σ) = Af v := fun σ v ↦ by
      simp only [Af, setAverage_eq, smul_apply, ContinuousMultilinearMap.integral_apply hAf_int]
      congr 1
      exact setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦
        iteratedFDeriv_comp_perm_of_contDiffOn hΩ_open hf_m hx σ v
    let qm_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (m.factorial : ℝ)⁻¹ * Af (fun _ ↦ y)
    have hqm_mem : qm_fun ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
      Submodule.smul_mem _ _ (by
        simpa using
          continuousMultilinearMap_sub_diag_mem_polyFunSubmodule (d := d) (i := m) (k := m)
          le_rfl Af 0)
    have hqm_cd : ContDiff ℝ (⊤ : ℕ∞) qm_fun :=
      (analyticOnNhd_of_mem_polyFunSubmodule hqm_mem).contDiff
    obtain ⟨hqm_dm, _⟩ := iteratedFDeriv_homog_poly Af hAf_symm
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f x - qm_fun x
    have hg_cd_m : ContDiffOn ℝ m g Ω := hf_m.sub (hqm_cd.of_le (by simp)).contDiffOn
    have hg_mem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i g) 2 (volume.restrict (Ω : Set _)) := by
      intro i hi
      have hqm_mem_i : MemLp (iteratedFDeriv ℝ i qm_fun) 2 (volume.restrict (Ω : Set _)) :=
        ContinuousOn.memLp_restrict_of_subset_isCompact
          (hqm_cd.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
          hΩ_bdd.isCompact_closure hΩ_open.measurableSet subset_closure 2
      have hae : iteratedFDeriv ℝ i g =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i qm_fun x) := by
        filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
        exact iteratedFDeriv_sub_apply
          ((hf_m.of_le (by exact_mod_cast hi)).contDiffAt (hΩ_open.mem_nhds hx))
          ((hqm_cd.of_le (by simp)).contDiffAt)
      exact ((hmem i (hi.trans (Nat.le_succ m))).sub hqm_mem_i).ae_eq hae.symm
    have hDm_cd1 : ContDiffOn ℝ 1 (iteratedFDeriv ℝ m f) Ω := fun x hx ↦
      ((hf.contDiffAt (hΩ_open.mem_nhds hx)).iteratedFDeriv_right
        (by norm_cast; omega)).contDiffWithinAt
    have hPW := TauCeti.eLpNorm_sub_setAverage_le_of_convex (μ := volume) hΩ_conv
      hΩ_bdd hDm_cd1 subset_rfl hΩ_pos one_le_two (by norm_num)
    have hg_dm_ae : iteratedFDeriv ℝ m g =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ iteratedFDeriv ℝ m f x - Af) := by
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
      change iteratedFDeriv ℝ m (f - qm_fun) x = iteratedFDeriv ℝ m f x - Af
      rw [iteratedFDeriv_sub_apply (hf_m.contDiffAt (hΩ_open.mem_nhds hx))
        (hqm_cd.of_le (by simp)).contDiffAt, hqm_dm x]
    have hPW_norm : eLpNorm (fderiv ℝ (iteratedFDeriv ℝ m f)) 2 (volume.restrict (Ω : Set _)) =
        eLpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Ω : Set _)) := by
      refine eLpNorm_congr_norm_ae
        ((hDm_cd1.continuousOn_fderiv_of_isOpen hΩ_open le_rfl).aestronglyMeasurable
          hΩ_open.measurableSet)
        ((ContinuousOn.continuousOn_iteratedFDeriv hf hΩ_open le_rfl).aestronglyMeasurable
          hΩ_open.measurableSet)
        (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_iteratedFDeriv)
    have hlp_nn : 0 ≤ lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Ω : Set _)) :=
      ENNReal.toReal_nonneg
    have hgm_lp : lpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (Ω : Set _)) ≤
        (Cpw + 1) * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Ω : Set _)) := by
      have he : eLpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (Ω : Set _)) ≤
          ENNReal.ofReal Cpw *
            eLpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Ω : Set _)) := by
        rw [eLpNorm_congr_ae hg_dm_ae, ← hPW_norm]; exact hPW
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmem (m + 1) le_rfl).eLpNorm_ne_top) he
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpw_nn] at htr
      exact htr.trans (mul_le_mul_of_nonneg_right (by linarith) hlp_nn)
    obtain ⟨qlow, hqlow⟩ := hIH g hg_cd_m hg_mem
    let q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
      ⟨fun x ↦ qm_fun x + qlow.val x,
        Submodule.add_mem _ hqm_mem (Module.polyFunSubmodule_mono (Nat.sub_le m 1) qlow.property)⟩
    refine ⟨q, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q.val :=
        (analyticOnNhd_of_mem_polyFunSubmodule q.property).contDiff
      have hae : iteratedFDeriv ℝ (m + 1) (fun x ↦ f x - q.val x) =ᵐ[volume.restrict (Ω : Set _)]
          iteratedFDeriv ℝ (m + 1) f := by
        filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
        change iteratedFDeriv ℝ (m + 1) (f - q.val) x = iteratedFDeriv ℝ (m + 1) f x
        rw [iteratedFDeriv_sub_apply (hf.contDiffAt (hΩ_open.mem_nhds hx))
            (hq_cd.of_le (by simp)).contDiffAt,
          iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule q.property x, sub_zero]
      have hl : lpNorm (iteratedFDeriv ℝ (m + 1) (fun x ↦ f x - q.val x)) 2
            (volume.restrict (Ω : Set _)) =
          lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Ω : Set _)) := by
        simp only [lpNorm]; rw [eLpNorm_congr_ae hae]
      rw [hl]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) _) hlp_nn
    · have heq_sub : (fun x ↦ f x - q.val x) = (fun x ↦ g x - qlow.val x) := by
        ext x; simp [q, g]; ring
      rw [heq_sub]
      calc lpNorm (iteratedFDeriv ℝ j (fun x ↦ g x - qlow.val x)) 2 (volume.restrict (Ω : Set _))
          ≤ Cm * lpNorm (iteratedFDeriv ℝ m g) 2 (volume.restrict (Ω : Set _)) :=
            hqlow j (Nat.le_of_lt_succ hlt)
        _ ≤ Cm * ((Cpw + 1) * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2
              (volume.restrict (Ω : Set _))) :=
            mul_le_mul_of_nonneg_left hgm_lp hCm.le
        _ = (Cm * (Cpw + 1)) * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2
              (volume.restrict (Ω : Set _)) := by ring
        _ ≤ C * lpNorm (iteratedFDeriv ℝ (m + 1) f) 2 (volume.restrict (Ω : Set _)) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hlp_nn

private noncomputable def polyToSimplexWkp [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m k : ℕ)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    TauCeti.Wkp volume (simplexOpens T) 2 m :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    ((analyticOnNhd_of_mem_polyFunSubmodule q.property).contDiff.of_le le_top).contDiffOn
    (isBounded_simplexOpens T).isCompact_closure subset_closure (subset_univ _)).choose

private lemma value_polyToSimplexWkp_ae [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m k : ℕ)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (TauCeti.Wkp.value m (polyToSimplexWkp T m k q) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (simplexOpens T)] q.val :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    ((analyticOnNhd_of_mem_polyFunSubmodule q.property).contDiff.of_le le_top).contDiffOn
    (isBounded_simplexOpens T).isCompact_closure subset_closure (subset_univ _)).choose_spec

private lemma polyToSimplexWkp_add [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m k : ℕ)
    (q₁ q₂ : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    polyToSimplexWkp T m k (q₁ + q₂) = polyToSimplexWkp T m k q₁ + polyToSimplexWkp T m k q₂ := by
  apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_add]
  filter_upwards [value_polyToSimplexWkp_ae T m k (q₁ + q₂), value_polyToSimplexWkp_ae T m k q₁,
    value_polyToSimplexWkp_ae T m k q₂,
    Lp.coeFn_add (TauCeti.Wkp.value m (polyToSimplexWkp T m k q₁))
      (TauCeti.Wkp.value m (polyToSimplexWkp T m k q₂))] with x h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2]; rfl

private lemma polyToSimplexWkp_smul [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m k : ℕ) (c : ℝ)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    polyToSimplexWkp T m k (c • q) = c • polyToSimplexWkp T m k q := by
  apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_smul]
  filter_upwards [value_polyToSimplexWkp_ae T m k (c • q), value_polyToSimplexWkp_ae T m k q,
    Lp.coeFn_smul c (TauCeti.Wkp.value m (polyToSimplexWkp T m k q))] with x hcq hq hsmul
  rw [hcq, hsmul, Pi.smul_apply, hq]; rfl

private noncomputable def polyToSimplexWkpLM [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m k : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ]
      TauCeti.Wkp volume (simplexOpens T) 2 m where
  toFun := polyToSimplexWkp T m k
  map_add' := polyToSimplexWkp_add T m k
  map_smul' := polyToSimplexWkp_smul T m k

private lemma polyToSimplexWkp_injective [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (m k : ℕ) :
    Function.Injective (fun q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ↦
      TauCeti.Wkp.value m (polyToSimplexWkp T m k q)) := by
  intro q₁ q₂ h
  have hae : (q₁.val - q₂.val : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (simplexOpens T)] 0 := by
    have h0 : TauCeti.Wkp.value m (polyToSimplexWkp T m k q₁) -
        TauCeti.Wkp.value m (polyToSimplexWkp T m k q₂) = 0 := sub_eq_zero.mpr h
    filter_upwards [value_polyToSimplexWkp_ae T m k q₁, value_polyToSimplexWkp_ae T m k q₂,
      Lp.coeFn_sub (TauCeti.Wkp.value m (polyToSimplexWkp T m k q₁))
        (TauCeti.Wkp.value m (polyToSimplexWkp T m k q₂)),
      Lp.coeFn_zero ℝ 2 (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))))]
      with x h1 h2 hsub hz
    rw [Pi.sub_apply, ← h1, ← h2]
    change (TauCeti.Wkp.value m (polyToSimplexWkp T m k q₁) x -
      TauCeti.Wkp.value m (polyToSimplexWkp T m k q₂) x) = 0
    rw [← Pi.sub_apply, ← hsub, h0, hz]; rfl
  have hcont : Continuous (q₁.val - q₂.val) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (Submodule.sub_mem _ q₁.property q₂.property)).1.continuous
  have hzero : ∀ x ∈ (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))), q₁.val x = q₂.val x := by
    intro x hx; by_contra hne
    have hne' : (q₁.val - q₂.val) x ≠ 0 := sub_ne_zero.mpr hne
    let U := (q₁.val - q₂.val) ⁻¹' ({(0 : ℝ)}ᶜ) ∩
      (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))
    have hUopen : IsOpen U :=
      (isOpen_compl_singleton.preimage hcont).inter (simplexOpens T).isOpen
    have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨x, hne', hx⟩
    have hUzero : volume U = 0 := by
      have h_ae_zero : volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))
          {y | (q₁.val - q₂.val) y ≠ 0} = 0 := ae_iff.mp hae
      rw [Measure.restrict_apply₀' (simplexOpens T).isOpen.nullMeasurableSet] at h_ae_zero
      exact measure_mono_null
        (Set.inter_subset_inter_left _ fun y (hy : (q₁.val - q₂.val) y ≠ 0) ↦ by
          simpa [Pi.sub_apply] using hy)
        h_ae_zero
    exact hUpos.ne' hUzero
  obtain ⟨x₀, hx₀⟩ := nonempty_simplexOpens T
  have han : AnalyticOnNhd ℝ (q₁.val - q₂.val) Set.univ :=
    analyticOnNhd_of_mem_polyFunSubmodule (Submodule.sub_mem _ q₁.property q₂.property)
  have hev : (q₁.val - q₂.val) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [(simplexOpens T).isOpen.mem_nhds hx₀] with y hy
    exact sub_eq_zero.mpr (hzero y hy)
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x₀) hev
  exact Subtype.ext (funext fun y ↦ sub_eq_zero.mp (hall (Set.mem_univ y)))

private lemma exists_refSimplex_poly_approx_const [NeZero d] (k : ℕ) :
    ∃ C > 0, ∀ u : TauCeti.Wkp volume (simplexOpens (refSimplex d)) 2 (k + 1),
      ∃ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        ∀ m (hm : m ≤ k + 1),
          sobolevSeminorm (simplexOpens (refSimplex d)) m (k + 1) hm
              (u - polyToSimplexWkp (refSimplex d) (k + 1) k q) ≤
            C * sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1) le_rfl u := by
  let Ω := simplexOpens (refSimplex d)
  obtain ⟨C, hC, hsmooth⟩ := exists_refSimplex_poly_approx_const_smooth d (k + 1)
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨v, f, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := Ω) (p := 2) (by norm_num) (k + 1) u
  have hq_step : ∀ j, ∃ q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
      ∀ m (hm : m ≤ k + 1),
        sobolevSeminorm Ω m (k + 1) hm (v j - polyToSimplexWkp (refSimplex d) (k + 1) k q) ≤
          C * sobolevSeminorm Ω (k + 1) (k + 1) le_rfl (v j) := by
    intro j
    have hfj : ContDiffOn ℝ (k + 1) (f j) Ω := (hf j).of_le (by simp)
    have hmemj : ∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i (f j)) 2 (volume.restrict (Ω : Set _)) :=
      fun i hi ↦ TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn (k + 1) (v j) hfj (hvf j) i hi
    obtain ⟨qj, hqj⟩ := hsmooth (f j) hfj hmemj
    refine ⟨qj, fun m hm ↦ ?_⟩
    let qj_wkp := polyToSimplexWkp (refSimplex d) (k + 1) k qj
    have hqj_cd : ContDiff ℝ (⊤ : ℕ∞) qj.val :=
      (analyticOnNhd_of_mem_polyFunSubmodule qj.property).contDiff
    have hsub_cd : ContDiffOn ℝ (k + 1) (fun x ↦ f j x - qj.val x) Ω :=
      hfj.sub (hqj_cd.of_le (by simp)).contDiffOn
    have hsub_ae : (TauCeti.Wkp.value (k + 1) (v j - qj_wkp) : _ → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)]
        (fun x ↦ f j x - qj.val x) := by
      have hs : TauCeti.Wkp.value (k + 1) (v j - qj_wkp) =
          TauCeti.Wkp.value (k + 1) (v j) - TauCeti.Wkp.value (k + 1) qj_wkp := by
        simpa only [← TauCeti.Wkp.valueL_apply] using
          map_sub (TauCeti.Wkp.valueL (k + 1)) (v j) qj_wkp
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (k + 1) (v j))
          (TauCeti.Wkp.value (k + 1) qj_wkp), hvf j,
        value_polyToSimplexWkp_ae (refSimplex d) (k + 1) k qj] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]
    rw [sobolevSeminorm_of_contDiffOn Ω m (k + 1) hm (v j - qj_wkp) hsub_cd hsub_ae,
      sobolevSeminorm_of_contDiffOn Ω (k + 1) (k + 1) le_rfl (v j) hfj (hvf j)]
    exact hqj m hm
  choose qseq hqseq using hq_step
  let emb := polyToSimplexWkpLM (refSimplex d) (k + 1) k
  let valMap : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) (k + 1)).toLinearMap.comp emb
  have hval_inj : Function.Injective valMap := by
    intro q₁ q₂ h
    simp only [valMap, emb, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      polyToSimplexWkpLM, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h
    exact polyToSimplexWkp_injective (refSimplex d) (k + 1) k h
  let eVal : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ≃ₗ[ℝ] LinearMap.range valMap :=
    LinearEquiv.ofInjective valMap hval_inj
  have : FiniteDimensional ℝ (LinearMap.range valMap) := LinearMap.finiteDimensional_range valMap
  let L : LinearMap.range valMap →L[ℝ] TauCeti.Wkp volume Ω 2 (k + 1) :=
    (emb.comp eVal.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto v hvlim).subset_closedBall 0
  have hM : ∀ j, ‖v j‖ ≤ R := fun j ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨j, rfl⟩
  let B : ℝ := (1 + C) * max R 0
  have hy_mem : ∀ j, eVal (qseq j) ∈ Metric.closedBall (0 : LinearMap.range valMap) B := by
    intro j; rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_y : ‖eVal (qseq j)‖ =
        sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (emb (qseq j)) := by
      simp only [← Submodule.norm_coe, sobolevSeminorm_zero_order]
      change ‖TauCeti.Wkp.valueL (k + 1) (emb (qseq j))‖ =
        ‖TauCeti.Wkp.value (k + 1) (emb (qseq j))‖
      rw [TauCeti.Wkp.valueL_apply]
    have htri : sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (emb (qseq j)) ≤
        sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j) +
        sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j - emb (qseq j)) := by
      have heq : emb (qseq j) = v j + -(v j - emb (qseq j)) := by abel
      calc sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (emb (qseq j))
          = sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j + -(v j - emb (qseq j))) :=
            congrArg _ heq
        _ ≤ sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j) +
              sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (-(v j - emb (qseq j))) :=
            sobolevSeminorm_add_le _ _ _ _ _ _
        _ = sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j) +
              sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j - emb (qseq j)) := by
            rw [sobolevSeminorm_neg]
    have hv_le : ‖v j‖ ≤ max R 0 := (hM j).trans (le_max_left _ _)
    rw [hnorm_y]
    calc sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (emb (qseq j))
        ≤ sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j) +
            sobolevSeminorm Ω 0 (k + 1) (Nat.zero_le _) (v j - emb (qseq j)) := htri
      _ ≤ ‖v j‖ + C * sobolevSeminorm Ω (k + 1) (k + 1) le_rfl (v j) :=
          add_le_add (sobolevSeminorm_le_norm Ω 0 (k + 1) (Nat.zero_le _) (v j))
            (hqseq j 0 (Nat.zero_le _))
      _ ≤ ‖v j‖ + C * ‖v j‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (sobolevSeminorm_le_norm Ω (k + 1) (k + 1) le_rfl (v j)) hC.le) _
      _ = (1 + C) * ‖v j‖ := by ring
      _ ≤ (1 + C) * max R 0 := by gcongr
  obtain ⟨y₀, _, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : LinearMap.range valMap) B).tendsto_subseq hy_mem
  let q₀ : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := eVal.symm y₀
  have hLq_lim : Filter.Tendsto (fun j ↦ emb (qseq (φ j))) Filter.atTop (nhds (emb q₀)) := by
    have hL : Filter.Tendsto (fun j ↦ L (eVal (qseq (φ j)))) Filter.atTop (nhds (L y₀)) :=
      (L.continuous.tendsto y₀).comp hy_lim
    simpa [L, q₀] using hL
  have hsub_lim : Filter.Tendsto (fun j ↦ v (φ j) - emb (qseq (φ j))) Filter.atTop
      (nhds (u - emb q₀)) :=
    (hvlim.comp hφ_mono.tendsto_atTop).sub hLq_lim
  refine ⟨q₀, fun m hm ↦ ?_⟩
  have hLHS : Filter.Tendsto
      (fun j ↦ sobolevSeminorm Ω m (k + 1) hm (v (φ j) - emb (qseq (φ j))))
      Filter.atTop (nhds (sobolevSeminorm Ω m (k + 1) hm (u - emb q₀))) :=
    ((continuous_sobolevSeminorm Ω m (k + 1) hm).tendsto _).comp hsub_lim
  have hRHS : Filter.Tendsto
      (fun j ↦ C * sobolevSeminorm Ω (k + 1) (k + 1) le_rfl (v (φ j)))
      Filter.atTop (nhds (C * sobolevSeminorm Ω (k + 1) (k + 1) le_rfl u)) :=
    (continuous_const.mul ((continuous_sobolevSeminorm Ω (k + 1) (k + 1) le_rfl).comp
      continuous_id)).continuousAt.tendsto.comp (hvlim.comp hφ_mono.tendsto_atTop)
  exact le_of_tendsto_of_tendsto hLHS hRHS
    (Filter.Eventually.of_forall fun j ↦ hqseq (φ j) m hm)

private lemma eLpNorm_iteratedFDeriv_comp_affine_le_simplex
    (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (hm : AEStronglyMeasurable (iteratedFDeriv ℝ k (fun x ↦ f (e x + c)))
      (volume.restrict ((fun x ↦ e x + c) ⁻¹' s))) :
    eLpNorm (iteratedFDeriv ℝ k (fun x ↦ f (e x + c))) 2
        (volume.restrict ((fun x ↦ e x + c) ⁻¹' s)) ≤
      ENNReal.ofReal (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ k) *
        (ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal *
          eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict s)) := by
  have hfun : (fun x ↦ f (e x + c)) = (fun y ↦ f (y + c)) ∘ e := rfl
  have hpre : (fun x ↦ e x + c) ⁻¹' s = e ⁻¹' ((fun y ↦ y + c) ⁻¹' s) := rfl
  have hstep := e.eLpNorm_iteratedFDeriv_comp_right_restrict_preimage_le volume
    (fun y ↦ f (y + c)) (s := (fun y ↦ y + c) ⁻¹' s) k 2 (hfun ▸ hpre ▸ hm)
  have hshift : eLpNorm (iteratedFDeriv ℝ k (fun y ↦ f (y + c))) 2
      (volume.restrict ((fun y ↦ y + c) ⁻¹' s)) =
      eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict s) := by
    have hEq : iteratedFDeriv ℝ k (fun y ↦ f (y + c)) =
        (iteratedFDeriv ℝ k f) ∘ (fun y ↦ y + c) := by
      ext y m; simp [iteratedFDeriv_comp_add_right]
    rw [hEq]
    exact (measurePreserving_add_right volume c).eLpNorm_comp_restrict_preimage
      (measurableEmbedding_addRight c) (iteratedFDeriv ℝ k f) 2 s
  simpa only [hfun, hpre, hshift] using hstep

private lemma exists_pullback_affine_simplex {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ e x + c) ⁻¹' (V : Set (EuclideanSpace ℝ (Fin d))))
    (m : ℕ) (u : TauCeti.Wkp volume V 2 m) :
    ∃ w : TauCeti.Wkp volume U 2 m,
      (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U]
        (fun x ↦ TauCeti.Wkp.value m u (e x + c)) ∧
      ∀ k (hkm : k ≤ m),
        sobolevSeminorm U k m hkm w ≤
          ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ k *
            |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
            sobolevSeminorm V k m hkm u := by
  have hmaps : MapsTo (fun x ↦ e x + c) (U : Set _) (V : Set _) := fun x hx ↦ by
    rw [hUV] at hx; exact hx
  have hqmp := qmp_affine_restrict e c hUV
  have hfac_ne_top : ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  let D : ℝ := |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2)
  have hD_nn : 0 ≤ D := Real.rpow_nonneg (abs_nonneg _) _
  have hdet_rpow : (ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal).toReal = D := by
    have htwo : ((1 : ℝ≥0∞) / 2).toReal = (1 : ℝ) / 2 := by simp
    rw [htwo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hsmooth : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ m g V)
      (u' : TauCeti.Wkp volume V 2 m)
      (hu' : (TauCeti.Wkp.value m u' : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict V] g),
      ∃ w' : TauCeti.Wkp volume U 2 m,
        (TauCeti.Wkp.value m w' : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U]
          (fun x ↦ g (e x + c)) ∧
        ∀ i (him : i ≤ m), sobolevSeminorm U i m him w' ≤
          ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ i * D *
            sobolevSeminorm V i m him u' := by
    intro g hg u' hu'
    have hgcomp : ContDiffOn ℝ m (fun x ↦ g (e x + c)) U :=
      hg.comp (e.contDiff.add contDiff_const).contDiffOn hmaps
    have hmem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i (fun x ↦ g (e x + c))) 2
        (volume.restrict (U : Set _)) := by
      intro i hi
      have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i (fun x ↦ g (e x + c)))
          (volume.restrict (U : Set _)) :=
        (ContinuousOn.continuousOn_iteratedFDeriv hgcomp U.isOpen
          (by exact_mod_cast hi)).aestronglyMeasurable U.isOpen.measurableSet
      have hmemV := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u' hg hu' i hi
      have hle := eLpNorm_iteratedFDeriv_comp_affine_le_simplex e c g V i (hUV ▸ hmeas)
      rw [← hUV] at hle
      exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr <|
        lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hfac_ne_top.lt_top hmemV.eLpNorm_lt_top))
    obtain ⟨w', hw'⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn
      (mu := volume) (Omega := U) (p := 2) m hgcomp hmem
    refine ⟨w', hw', fun i him ↦ ?_⟩
    rw [sobolevSeminorm_of_contDiffOn U i m him w' hgcomp hw',
      sobolevSeminorm_of_contDiffOn V i m him u' hg hu']
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i (fun x ↦ g (e x + c)))
        (volume.restrict (U : Set _)) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hgcomp U.isOpen
        (by exact_mod_cast him)).aestronglyMeasurable U.isOpen.measurableSet
    have hmemV := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u' hg hu' i him
    have hle := eLpNorm_iteratedFDeriv_comp_affine_le_simplex e c g V i (hUV ▸ hmeas)
    rw [← hUV] at hle
    have hrhs_ne_top : ENNReal.ofReal (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d))‖ ^ i) *
        (ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ≥0∞) / 2).toReal *
          eLpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (V : Set _))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hfac_ne_top hmemV.eLpNorm_ne_top)
    have htr := ENNReal.toReal_mono hrhs_ne_top hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) i), hdet_rpow] at htr
    simpa only [lpNorm, mul_assoc] using htr
  obtain ⟨v, f, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := V) (p := 2) (by norm_num) m u
  choose w hw hwnorm using fun j ↦ hsmooth ((hf j).of_le (by simp)) (v j) (hvf j)
  let K : ℝ := ∑ i : Fin (m + 1),
    (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ i.val * D) ^ 2
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff : ∀ j l, ‖w j - w l‖ ≤ √K * ‖v j - v l‖ := by
    intro j l
    have hfg : ContDiffOn ℝ m (fun x ↦ f j x - f l x) V := ((hf j).sub (hf l)).of_le (by simp)
    have hval_sub : (TauCeti.Wkp.value m (v j - v l) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict V] (fun x ↦ f j x - f l x) := by
      have hs : TauCeti.Wkp.value m (v j - v l) =
          TauCeti.Wkp.value m (v j) - TauCeti.Wkp.value m (v l) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (v j) (v l)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (v j)) (TauCeti.Wkp.value m (v l)),
        hvf j, hvf l] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]
    obtain ⟨wsub, hwsub, hsub_bound⟩ := hsmooth hfg (v j - v l) hval_sub
    have hw_eq : w j - w l = wsub := by
      apply TauCeti.Wkp.ext m; apply Lp.ext
      have hs : TauCeti.Wkp.value m (w j - w l) =
          TauCeti.Wkp.value m (w j) - TauCeti.Wkp.value m (w l) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (w j) (w l)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (w j)) (TauCeti.Wkp.value m (w l)),
        hw j, hw l, hwsub] with x hx h1 h2 h3
      rw [hx, Pi.sub_apply, h1, h2, h3]
    rw [hw_eq]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    rw [norm_sq_eq_sum_sobolevSeminorm_sq U m wsub, mul_pow, Real.sq_sqrt hK0, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hsub_bound i.val (Nat.le_of_lt_succ i.isLt)).trans
      (mul_le_mul_of_nonneg_left (sobolevSeminorm_le_norm V i.val m (Nat.le_of_lt_succ i.isLt) _)
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) hD_nn))
    simpa [mul_pow] using pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hi 2
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hvlim.cauchySeq (ε / (√K + 1)) (by positivity)
    refine ⟨N, fun j hj l hl ↦ ?_⟩
    have hvl := hN j hj l hl; rw [dist_eq_norm] at hvl ⊢
    calc ‖w j - w l‖ ≤ √K * ‖v j - v l‖ := hdiff j l
      _ ≤ (√K + 1) * ‖v j - v l‖ := by gcongr; linarith
      _ < (√K + 1) * (ε / (√K + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨w0, hw0⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hval_lim : Filter.Tendsto (fun j ↦ TauCeti.Wkp.value m (w j)) Filter.atTop
      (nhds (TauCeti.Wkp.value m w0)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := 2) m).continuous.tendsto w0).comp hw0
  have hv_lim : Filter.Tendsto (fun j ↦ TauCeti.Wkp.value m (v j)) Filter.atTop
      (nhds (TauCeti.Wkp.value m u)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL (mu := volume) (Omega := V) (p := 2) m).continuous.tendsto u).comp
        hvlim
  obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hv_lim).exists_seq_tendsto_ae
  obtain ⟨ms, hms, h2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hval_lim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hval_ae : (TauCeti.Wkp.value m w0 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U]
      (fun x ↦ TauCeti.Wkp.value m u (e x + c)) := by
    filter_upwards [h2, hqmp.ae h1, ae_all_iff.mpr hw,
      ae_all_iff.mpr fun j ↦ hqmp.ae (hvf j)] with x hx2 hx1 hwx hfx
    exact tendsto_nhds_unique (hx2.congr fun j ↦ hwx (ns (ms j)))
      ((hx1.comp hms.tendsto_atTop).congr fun j ↦ hfx (ns (ms j)))
  refine ⟨w0, hval_ae, fun k hkm ↦ ?_⟩
  have htL := ((continuous_sobolevSeminorm U k m hkm).tendsto w0).comp hw0
  have htR : Filter.Tendsto
      (fun j ↦ ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ k * D *
        sobolevSeminorm V k m hkm (v j)) Filter.atTop
      (nhds (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ k * D *
        sobolevSeminorm V k m hkm u)) :=
    tendsto_const_nhds.mul (((continuous_sobolevSeminorm V k m hkm).tendsto u).comp hvlim)
  exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall fun j ↦ hwnorm j k hkm)

private lemma preimage_simplexChart [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexOpens (refSimplex d) : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ affineLinearCLE (simplexChart T) x + simplexChart T 0) ⁻¹'
        (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) := by
  have hA : ∀ x : EuclideanSpace ℝ (Fin d),
      affineLinearCLE (simplexChart T) x + simplexChart T 0 = simplexChart T x := fun x ↦ by
    have hv := (simplexChart T).map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hv
    change (simplexChart T).linear x + simplexChart T 0 = simplexChart T x
    rw [hv, add_comm]
  simp only [coe_simplexOpens, Set.ext_iff, Set.mem_preimage, hA]
  intro u
  let hhomeo := (simplexChart T).toContinuousAffineEquiv.toHomeomorph
  have himg : (hhomeo '' (refSimplex d).closedInterior) =
      (⇑(simplexChart T) '' (refSimplex d).closedInterior) := rfl
  rw [← image_closedInterior_simplexChart T, ← himg, ← hhomeo.image_interior]
  exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, heq⟩ ↦ hhomeo.injective heq ▸ hv⟩

private lemma preimage_simplexChart_symm [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexOpens T : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ affineLinearCLE (simplexChart T).symm x + (simplexChart T).symm 0) ⁻¹'
        (simplexOpens (refSimplex d) : Set (EuclideanSpace ℝ (Fin d))) := by
  have hA : ∀ x : EuclideanSpace ℝ (Fin d),
      affineLinearCLE (simplexChart T).symm x + (simplexChart T).symm 0 =
        (simplexChart T).symm x := fun x ↦ by
    have hv := (simplexChart T).symm.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hv
    change (simplexChart T).symm.linear x + (simplexChart T).symm 0 = (simplexChart T).symm x
    rw [hv, add_comm]
  simp only [Set.ext_iff, Set.mem_preimage, hA]
  intro x
  have hpre := preimage_simplexChart T
  rw [Set.ext_iff] at hpre
  have h1 := hpre ((simplexChart T).symm x)
  have hA2 : affineLinearCLE (simplexChart T) ((simplexChart T).symm x) +
      simplexChart T 0 = x := by
    have hv := (simplexChart T).map_vadd 0 ((simplexChart T).symm x)
    simp only [vadd_eq_add, add_zero, AffineEquiv.apply_symm_apply] at hv
    change (simplexChart T).linear ((simplexChart T).symm x) + simplexChart T 0 = x
    exact hv.symm
  rw [Set.mem_preimage, hA2] at h1
  exact h1.symm

/-- **Simplicial Bramble–Hilbert polynomial approximation in `H^m(T)`** (`0 ≤ m ≤ k + 1`) on
shape-regular `d`-simplices. -/
theorem exists_sobolev_approx_simplex [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ (u : TauCeti.Wkp volume (simplexOpens T) 2 (k + 1)),
        ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
          ∃ qWkp : TauCeti.Wkp volume (simplexOpens T) 2 (k + 1),
            (TauCeti.Wkp.value (k + 1) qWkp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
              volume.restrict (simplexOpens T)] q ∧
            ∀ m (hm : m ≤ k + 1),
              sobolevSeminorm (simplexOpens T) m (k + 1) hm (u - qWkp) ≤
                C * (Metric.diam T.closedInterior) ^ (k + 1 - m) *
                  sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
  obtain ⟨C_ref, hCref_pos, href⟩ := exists_refSimplex_poly_approx_const (d := d) k
  let σ₀ : ℝ := max σ 2
  let e_fac : ℝ := (2 * σ₀) ^ (k + 1) * (Real.sqrt d) ^ (k + 1) * σ₀ ^ ((d : ℝ) / 2)
  refine ⟨C_ref * max e_fac 1, by positivity, fun T hσ u ↦ ?_⟩
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hσ₀_pos : 0 < σ₀ := by positivity
  have hσ₀_ge2 : 2 ≤ σ₀ := le_max_right σ 2
  have hσ₀_reg : IsShapeRegularSimplex T σ₀ :=
    le_trans hσ (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T).le)
  let e := affineLinearCLE (simplexChart T)
  let e_inv := affineLinearCLE (simplexChart T).symm
  obtain ⟨w, hw_ae, hw_est⟩ := exists_pullback_affine_simplex e (simplexChart T 0)
    (preimage_simplexChart T) (k + 1) u
  obtain ⟨qhat, hqhat⟩ := href w
  let q : EuclideanSpace ℝ (Fin d) → ℝ := qhat.val ∘ (simplexChart T).symm
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
    comp_affineEquiv_mem_polyFunSubmodule (simplexChart T).symm qhat.property
  let qhat_wkp := polyToSimplexWkp (refSimplex d) (k + 1) k qhat
  obtain ⟨qWkp, hqWkp_ae, hqWkp_est⟩ := exists_pullback_affine_simplex e_inv
    ((simplexChart T).symm 0) (preimage_simplexChart_symm T) (k + 1) qhat_wkp
  obtain ⟨errWkp, herr_ae, herr_est⟩ := exists_pullback_affine_simplex e_inv
    ((simplexChart T).symm 0) (preimage_simplexChart_symm T) (k + 1) (w - qhat_wkp)
  have hqmp_inv := qmp_affine_restrict e_inv ((simplexChart T).symm 0)
    (preimage_simplexChart_symm T)
  have hqWkp_q_ae : (TauCeti.Wkp.value (k + 1) qWkp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (simplexOpens T)] q := by
    have hA : ∀ x : EuclideanSpace ℝ (Fin d),
        e_inv x + (simplexChart T).symm 0 = (simplexChart T).symm x := fun x ↦ by
      have hv := (simplexChart T).symm.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at hv
      change (simplexChart T).symm.linear x + (simplexChart T).symm 0 = (simplexChart T).symm x
      rw [hv, add_comm]
    filter_upwards [hqWkp_ae,
      hqmp_inv.ae (value_polyToSimplexWkp_ae (refSimplex d) (k + 1) k qhat)] with x hx1 hx2
    rw [hx1]
    change TauCeti.Wkp.value (k + 1) (polyToSimplexWkp (refSimplex d) (k + 1) k qhat)
      (e_inv x + (simplexChart T).symm 0) = q x
    rw [hx2]; simp [q, hA x]
  have herr_eq : errWkp = u - qWkp := by
    apply TauCeti.Wkp.ext (k + 1); apply Lp.ext
    have hsub_val : TauCeti.Wkp.value (k + 1) (u - qWkp) =
        TauCeti.Wkp.value (k + 1) u - TauCeti.Wkp.value (k + 1) qWkp := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL (k + 1)) u qWkp
    have hsub_w : TauCeti.Wkp.value (k + 1) (w - qhat_wkp) =
        TauCeti.Wkp.value (k + 1) w - TauCeti.Wkp.value (k + 1) qhat_wkp := by
      simpa only [← TauCeti.Wkp.valueL_apply] using
        map_sub (TauCeti.Wkp.valueL (k + 1)) w qhat_wkp
    have hA1 : ∀ x : EuclideanSpace ℝ (Fin d),
        e_inv x + (simplexChart T).symm 0 = (simplexChart T).symm x := fun x ↦ by
      have hv := (simplexChart T).symm.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at hv
      change (simplexChart T).symm.linear x + (simplexChart T).symm 0 = (simplexChart T).symm x
      rw [hv, add_comm]
    have hA2 : ∀ y : EuclideanSpace ℝ (Fin d),
        e y + simplexChart T 0 = simplexChart T y := fun y ↦ by
      have hv := (simplexChart T).map_vadd 0 y
      simp only [vadd_eq_add, add_zero] at hv
      change (simplexChart T).linear y + simplexChart T 0 = simplexChart T y
      rw [hv, add_comm]
    have hA_inv : ∀ x : EuclideanSpace ℝ (Fin d),
        e (e_inv x + (simplexChart T).symm 0) + simplexChart T 0 = x := fun x ↦ by
      rw [hA1 x, hA2 ((simplexChart T).symm x), AffineEquiv.apply_symm_apply]
    have h_pull_sub : (TauCeti.Wkp.value (k + 1) (w - qhat_wkp) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (simplexOpens (refSimplex d))]
        fun z ↦ (TauCeti.Wkp.value (k + 1) u) (e z + simplexChart T 0) -
          (TauCeti.Wkp.value (k + 1) qhat_wkp) z := by
      rw [hsub_w]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (k + 1) w)
          (TauCeti.Wkp.value (k + 1) qhat_wkp), hw_ae] with z hz1 hz2
      rw [hz1, Pi.sub_apply, hz2]
    rw [hsub_val]
    filter_upwards [herr_ae, hqWkp_ae,
      Lp.coeFn_sub (TauCeti.Wkp.value (k + 1) u) (TauCeti.Wkp.value (k + 1) qWkp),
      hqmp_inv.ae h_pull_sub] with x hx1 hx2 hxsub hx3
    have hx3' : (TauCeti.Wkp.value (k + 1) (w - qhat_wkp)) (e_inv x + (simplexChart T).symm 0) =
        (TauCeti.Wkp.value (k + 1) u) (e (e_inv x + (simplexChart T).symm 0) + simplexChart T 0) -
          (TauCeti.Wkp.value (k + 1) qhat_wkp) (e_inv x + (simplexChart T).symm 0) := hx3
    rw [hA_inv x] at hx3'
    rw [hx1, hx3', hxsub, Pi.sub_apply, hx2]
  refine ⟨q, hq_mem, qWkp, hqWkp_q_ae, fun m hm ↦ ?_⟩
  have he_norm : ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤
      Real.sqrt d * Metric.diam T.closedInterior := norm_simplexChart_linear_le T
  have he_inv_norm : ‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤
      2 * σ₀ * (Metric.diam T.closedInterior)⁻¹ := norm_simplexChart_symm_linear_le hσ₀_reg
  have hdet_e : |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
      |(LinearMap.det (e_inv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) = 1 := by
    have hdet_inv : LinearMap.det (e_inv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)) =
        (LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹ := by
      change LinearMap.det ((simplexChart T).linear.symm :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (LinearMap.det ((simplexChart T).linear :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹
      exact (LinearEquiv.coe_inv_det (simplexChart T).linear).symm.trans (by simp)
    have hdet_ne : LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)) ≠ 0 :=
      (LinearEquiv.isUnit_det' (simplexChart T).linear).ne_zero
    rw [hdet_inv, inv_inv, abs_inv, Real.inv_rpow (abs_nonneg _),
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (abs_pos.mpr hdet_ne) _).ne']
  have he_pow : ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ (k + 1) ≤
      (Real.sqrt d) ^ (k + 1) * (Metric.diam T.closedInterior) ^ (k + 1) := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) he_norm (k + 1)
  have he_inv_pow : ‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m ≤
      (2 * σ₀) ^ m * (Metric.diam T.closedInterior)⁻¹ ^ m := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) he_inv_norm m
  rw [← herr_eq]
  have hsem_nn : 0 ≤ sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u :=
    sobolevSeminorm_nonneg _ _ _ _ _
  calc sobolevSeminorm (simplexOpens T) m (k + 1) hm errWkp
      ≤ ‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
          |(LinearMap.det (e_inv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
          sobolevSeminorm (simplexOpens (refSimplex d)) m (k + 1) hm (w - qhat_wkp) :=
        herr_est m hm
    _ ≤ ‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
          |(LinearMap.det (e_inv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
          (C_ref * sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1) le_rfl w) := by
        gcongr; exact hqhat m hm
    _ ≤ ‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
          |(LinearMap.det (e_inv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
          (C_ref * (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ (k + 1) *
            |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
            sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u)) := by
        gcongr; exact hw_est (k + 1) le_rfl
    _ = C_ref * (‖(e_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ m *
          ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ (k + 1)) *
          (|(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
          |(LinearMap.det (e_inv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2)) *
          sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by ring
    _ ≤ C_ref * (((2 * σ₀) ^ m * (Metric.diam T.closedInterior)⁻¹ ^ m) *
          ((Real.sqrt d) ^ (k + 1) * (Metric.diam T.closedInterior) ^ (k + 1))) *
          1 * sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
        rw [hdet_e]; gcongr
    _ = C_ref * ((2 * σ₀) ^ m * (Real.sqrt d) ^ (k + 1)) *
          (Metric.diam T.closedInterior) ^ (k + 1 - m) *
          sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
        have hpow_sub : (Metric.diam T.closedInterior)⁻¹ ^ m *
            (Metric.diam T.closedInterior) ^ (k + 1) =
            (Metric.diam T.closedInterior) ^ (k + 1 - m) := by
          have hpow : (Metric.diam T.closedInterior) ^ (k + 1) =
              (Metric.diam T.closedInterior) ^ m *
                (Metric.diam T.closedInterior) ^ (k + 1 - m) := by
            rw [← pow_add, Nat.add_sub_cancel' hm]
          rw [inv_pow, hpow, inv_mul_cancel_left₀ (pow_ne_zero m hdiam_pos.ne')]
        calc C_ref * (((2 * σ₀) ^ m * (Metric.diam T.closedInterior)⁻¹ ^ m) *
                ((Real.sqrt d) ^ (k + 1) * (Metric.diam T.closedInterior) ^ (k + 1))) *
              1 * sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u
            = C_ref * ((2 * σ₀) ^ m * (Real.sqrt d) ^ (k + 1)) *
                ((Metric.diam T.closedInterior)⁻¹ ^ m *
                  (Metric.diam T.closedInterior) ^ (k + 1)) *
                sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by ring
          _ = _ := by rw [hpow_sub]
    _ ≤ C_ref * max e_fac 1 * (Metric.diam T.closedInterior) ^ (k + 1 - m) *
          sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
        have h2σ : (2 * σ₀) ^ m ≤ (2 * σ₀) ^ (k + 1) :=
          pow_le_pow_right₀ (by linarith) hm
        have he_le : (2 * σ₀) ^ m * (Real.sqrt d) ^ (k + 1) ≤ e_fac := by
          calc (2 * σ₀) ^ m * (Real.sqrt d) ^ (k + 1)
              ≤ (2 * σ₀) ^ (k + 1) * (Real.sqrt d) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right h2σ (by positivity)
            _ ≤ (2 * σ₀) ^ (k + 1) * (Real.sqrt d) ^ (k + 1) * σ₀ ^ ((d : ℝ) / 2) :=
                le_mul_of_one_le_right (by positivity)
                  (Real.one_le_rpow (by linarith) (by positivity))
        have hmax_le : (2 * σ₀) ^ m * (Real.sqrt d) ^ (k + 1) ≤ max e_fac 1 :=
          he_le.trans (le_max_left _ _)
        gcongr

/-- **Simplicial Bramble–Hilbert polynomial approximation** for
`ContDiffOn ℝ (k + 1) f T.closedInterior`. -/
theorem exists_sobolev_approx_contDiffOn_simplex [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ (k + 1) f T.closedInterior →
        ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
          ∀ m ≤ k + 1,
            lpNorm (iteratedFDeriv ℝ m (fun x ↦ f x - q x)) 2
                (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) ≤
              C * (Metric.diam T.closedInterior) ^ (k + 1 - m) *
                lpNorm (iteratedFDeriv ℝ (k + 1) f) 2
                  (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨C, hC, hWkp⟩ := exists_sobolev_approx_simplex (d := d) k σ
  refine ⟨C, hC, fun T hσ {f} hf ↦ ?_⟩
  have hf_open : ContDiffOn ℝ (k + 1) f (simplexOpens T) :=
    hf.mono (by rw [coe_simplexOpens]; exact interior_subset)
  have hconv_T : Convex ℝ T.closedInterior :=
    (closedInterior_eq_closedPolyhedron T).symm ▸ TauCeti.convex_closedPolyhedron _ _
  have hud : UniqueDiffOn ℝ T.closedInterior :=
    uniqueDiffOn_convex hconv_T (nonempty_interior_closedInterior T)
  have hmem : ∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i f) 2
      (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro i hi
    have hmem_w : MemLp (iteratedFDerivWithin ℝ i f T.closedInterior) 2
        (volume.restrict (simplexOpens T : Set (EuclideanSpace ℝ (Fin d)))) :=
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
        hud).memLp_restrict_of_subset_isCompact
        (isCompact_closedInterior T) (simplexOpens T).isOpen.measurableSet
        (by rw [coe_simplexOpens]; exact interior_subset) 2
    refine hmem_w.ae_eq ?_
    filter_upwards [ae_restrict_mem (simplexOpens T).isOpen.measurableSet] with x hx
    have hx_int : x ∈ interior T.closedInterior := (coe_simplexOpens T) ▸ hx
    exact iteratedFDerivWithin_eq_iteratedFDeriv hud
      ((hf_open.contDiffAt ((simplexOpens T).isOpen.mem_nhds hx)).of_le (by exact_mod_cast hi))
      (interior_subset hx_int)
  obtain ⟨u, hu_ae⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn
    (mu := volume) (Omega := simplexOpens T) (p := 2) (k + 1) hf_open hmem
  obtain ⟨q, hq_mem, qWkp, hqWkp_ae, hq_est⟩ := hWkp T hσ u
  refine ⟨q, hq_mem, fun m hm ↦ ?_⟩
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := (analyticOnNhd_of_mem_polyFunSubmodule hq_mem).contDiff
  have hsub_cd : ContDiffOn ℝ (k + 1) (fun x ↦ f x - q x) (simplexOpens T) :=
    hf_open.sub (hq_cd.of_le (by simp)).contDiffOn
  have hsub_ae : (TauCeti.Wkp.value (k + 1) (u - qWkp) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (simplexOpens T)] (fun x ↦ f x - q x) := by
    have hs : TauCeti.Wkp.value (k + 1) (u - qWkp) =
        TauCeti.Wkp.value (k + 1) u - TauCeti.Wkp.value (k + 1) qWkp := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL (k + 1)) u qWkp
    rw [hs]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (k + 1) u) (TauCeti.Wkp.value (k + 1) qWkp),
      hu_ae, hqWkp_ae] with x hx h1 h2
    rw [hx, Pi.sub_apply, h1, h2]
  rw [← sobolevSeminorm_of_contDiffOn (simplexOpens T) m (k + 1) hm (u - qWkp) hsub_cd hsub_ae,
    ← sobolevSeminorm_of_contDiffOn (simplexOpens T) (k + 1) (k + 1) le_rfl u hf_open hu_ae]
  exact hq_est m hm

/-- **Low-dimensional $L^\infty$ Bramble–Hilbert estimate** (`1 ≤ d ≤ 3`, `1 ≤ k`):
for `u ∈ H^{k+1}(T)`, `u` admits a continuous representative on `T.closedInterior` and a
degree-`k`
polynomial `q` with
`‖u - q‖_{L^\infty(T)} ≤ C(d, k, σ) * (diam T)^{k + 1 - d/2} * |u|_{H^{k+1}(T)}`. -/
theorem exists_linfty_sobolev_approx_simplex [NeZero d] (hd : d ≤ 3) {k : ℕ} (hk : 1 ≤ k)
    (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
      IsShapeRegularSimplex T σ →
      ∀ (u : TauCeti.Wkp volume (simplexOpens T) 2 (k + 1)),
        ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
          ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
            ContinuousOn w T.closedInterior ∧
            (TauCeti.Wkp.value (k + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
              volume.restrict (simplexOpens T)] w ∧
            supNormOn T.closedInterior (fun x ↦ w x - q x) ≤
              C * (Metric.diam T.closedInterior) ^ ((k + 1 : ℝ) - (d : ℝ) / 2) *
                sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
  let Ω := TauCeti.openPolyhedronOpens (simplexOutwardNormal (refSimplex d))
    (simplexFacetThreshold (refSimplex d))
  have hΩ_eq : Ω = simplexOpens (refSimplex d) := by
    ext x; simp [Ω, simplexOpens_def]
  let σ₀ : ℝ := max σ 2
  obtain ⟨C_ref, hCref_pos, href⟩ := exists_refSimplex_poly_approx_const (d := d) k
  have h4_1 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hpq : (2 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    have hinv : (3 : ℝ≥0∞)⁻¹ ≤ (d : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by exact_mod_cast hd)
    have hnum : (2 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ := by
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [h2, h4, h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact lt_of_lt_of_le hnum (add_le_add le_rfl hinv)
  obtain ⟨S_ref, hS_ref⟩ := TauCeti.W1p.exists_isCompactOperator_openPolyhedron
    (F := EuclideanSpace ℝ (Fin d)) (p := 2) (q := 4) ENNReal.ofNat_ne_top hpq
    (ν := simplexOutwardNormal (refSimplex d)) (c := simplexFacetThreshold (refSimplex d))
    (isBounded_openPolyhedron_simplex (refSimplex d))
  have hmorr_q : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : NNReal) < 4 := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_of_le_of_lt hd (by decide)
  have h4_nn : Fact (1 ≤ ((4 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨M_ref, hM_ref⟩ := TauCeti.W1p.exists_morreyEmbeddingL_openPolyhedron
    (F := EuclideanSpace ℝ (Fin d)) (q := (4 : NNReal)) hmorr_q
    (ν := simplexOutwardNormal (refSimplex d)) (c := simplexFacetThreshold (refSimplex d))
    (isBounded_openPolyhedron_simplex (refSimplex d))
  obtain ⟨E_ref, hE_ref⟩ := TauCeti.Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S_ref hS_ref.2 1
  have hmain : ∀ (Ω' : Opens (EuclideanSpace ℝ (Fin d))),
      Ω' = simplexOpens (refSimplex d) →
      ∀ (M_op : TauCeti.W1p volume Ω' 4 →L[ℝ]
          TauCeti.HolderSpace (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : NNReal) / 4)
            (closure (Ω' : Set (EuclideanSpace ℝ (Fin d)))) ℝ),
        (∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ (Ω' : Set (EuclideanSpace ℝ (Fin d))),
          M_op u ⟨x, subset_closure hx⟩ = TauCeti.W1p.value u x) →
      ∀ (E_op : TauCeti.Wkp volume Ω' 2 (1 + 1) →L[ℝ] TauCeti.Wkp volume Ω' 4 1),
        (∀ u, (TauCeti.Wkp.value 1 (E_op u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin d)))] TauCeti.Wkp.value (1 + 1) u) →
      ∃ C > 0, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d),
        IsShapeRegularSimplex T σ →
        ∀ (u : TauCeti.Wkp volume (simplexOpens T) 2 (k + 1)),
          ∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
            ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
              ContinuousOn w T.closedInterior ∧
              (TauCeti.Wkp.value (k + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
                volume.restrict (simplexOpens T)] w ∧
              supNormOn T.closedInterior (fun x ↦ w x - q x) ≤
                C * (Metric.diam T.closedInterior) ^ ((k + 1 : ℝ) - (d : ℝ) / 2) *
                  sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
    rintro Ω' rfl M_op hM_op E_op hE_op
    let C_emb : ℝ := ‖M_op‖ * ‖E_op‖ * Real.sqrt 3 * C_ref
    let det_fac : ℝ := (volume.real (refSimplex d).closedInterior /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((1 : ℝ) / 2)
    let C : ℝ := max (C_emb * (Real.sqrt d) ^ (k + 1) * det_fac * σ₀ ^ ((d : ℝ) / 2)) 1
    refine ⟨C, by positivity, fun T hσ u ↦ ?_⟩
    have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
    have hσ₀_pos : 0 < σ₀ := by positivity
    have hσ₀_reg : IsShapeRegularSimplex T σ₀ :=
      le_trans hσ (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T).le)
    let e := affineLinearCLE (simplexChart T)
    let e_inv := affineLinearCLE (simplexChart T).symm
    obtain ⟨w_pull, hw_pull_ae, hw_pull_est⟩ :=
      exists_pullback_affine_simplex e (simplexChart T 0)
      (preimage_simplexChart T) (k + 1) u
    obtain ⟨qhat, hqhat⟩ := href w_pull
    let qhat_wkp : TauCeti.Wkp volume (simplexOpens (refSimplex d)) 2 (k + 1) :=
      polyToSimplexWkp (refSimplex d) (k + 1) k qhat
    have h2le : 2 ≤ k + 1 := by omega
    let diff2 : TauCeti.Wkp volume (simplexOpens (refSimplex d)) 2 2 :=
      lowerOrderN (simplexOpens (refSimplex d)) h2le (w_pull - qhat_wkp)
    let holder_diff := M_op (E_op diff2)
    let q : EuclideanSpace ℝ (Fin d) → ℝ := qhat.val ∘ (simplexChart T).symm
    have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k :=
      comp_affineEquiv_mem_polyFunSubmodule (simplexChart T).symm qhat.property
    have hpre_inv : ∀ x ∈ T.closedInterior,
        (simplexChart T).symm x ∈ closure (simplexOpens (refSimplex d) : Set _) := by
      intro x hx
      rw [coe_simplexOpens, closure_interior_closedInterior (refSimplex d)]
      rw [← image_closedInterior_simplexChart T] at hx
      rcases hx with ⟨y, hy, rfl⟩; simpa using hy
    classical
    let w_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      if hx : x ∈ T.closedInterior then
        holder_diff ⟨(simplexChart T).symm x, hpre_inv x hx⟩ + q x
      else 0
    have hw_cont : ContinuousOn w_fun T.closedInterior := by
      have h_eq : T.closedInterior.domRestrict w_fun = fun x : T.closedInterior ↦
          holder_diff ⟨(simplexChart T).symm x.val, hpre_inv x.val x.property⟩ + q x.val := by
        ext x
        simp only [Set.domRestrict_apply, w_fun]
        split_ifs with hx'
        · rfl
        · exact absurd x.property hx'
      rw [continuousOn_iff_continuous_domRestrict, h_eq]
      have h1 : Continuous (fun x : T.closedInterior ↦
          holder_diff ⟨(simplexChart T).symm x.val, hpre_inv x.val x.property⟩) :=
        holder_diff.continuous.comp (Continuous.subtype_mk
          ((simplexChart T).symm.toContinuousAffineEquiv.continuous.comp continuous_subtypeVal)
          (fun x ↦ hpre_inv x.val x.property))
      have h2 : Continuous (fun x : T.closedInterior ↦ q x.val) :=
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          hq_mem).1.continuous.comp continuous_subtypeVal
      exact h1.add h2
    have hqmp_inv :=
      qmp_affine_restrict e_inv ((simplexChart T).symm 0) (preimage_simplexChart_symm T)
    have hA_inv : ∀ x : EuclideanSpace ℝ (Fin d),
        e_inv x + (simplexChart T).symm 0 = (simplexChart T).symm x := fun x ↦ by
      have hv := (simplexChart T).symm.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at hv
      change (simplexChart T).symm.linear x + (simplexChart T).symm 0 = (simplexChart T).symm x
      rw [hv, add_comm]
    have hA_fwd : ∀ y : EuclideanSpace ℝ (Fin d),
        e y + simplexChart T 0 = simplexChart T y := fun y ↦ by
      have hv := (simplexChart T).map_vadd 0 y
      simp only [vadd_eq_add, add_zero] at hv
      change (simplexChart T).linear y + simplexChart T 0 = simplexChart T y
      rw [hv, add_comm]
    have hw_ae : (TauCeti.Wkp.value (k + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (simplexOpens T)] w_fun := by
      have hM_ae : ∀ᵐ y ∂volume.restrict (simplexOpens (refSimplex d) : Set _),
          ∀ hy : y ∈ (simplexOpens (refSimplex d) : Set _),
            holder_diff ⟨y, subset_closure hy⟩ = TauCeti.Wkp.value 1 (E_op diff2) y := by
        filter_upwards [ae_restrict_of_ae (hM_op (E_op diff2))] with y hy hyΩ
        exact (hy hyΩ).trans (TauCeti.Wkp.value_one (E_op diff2) ▸ rfl)
      have hqhat_ae := value_polyToSimplexWkp_ae (refSimplex d) (k + 1) k qhat
      have hsub_val : TauCeti.Wkp.value (k + 1) (w_pull - qhat_wkp) =
          TauCeti.Wkp.value (k + 1) w_pull - TauCeti.Wkp.value (k + 1) qhat_wkp := by
        simpa only [← TauCeti.Wkp.valueL_apply] using
          map_sub (TauCeti.Wkp.valueL (k + 1)) w_pull qhat_wkp
      have hΩ_pull : ∀ᵐ y ∂volume.restrict (simplexOpens (refSimplex d) : Set _),
          ∀ hy : y ∈ (simplexOpens (refSimplex d) : Set _),
            TauCeti.Wkp.value (k + 1) u (simplexChart T y) =
              holder_diff ⟨y, subset_closure hy⟩ + qhat.val y := by
        filter_upwards [hM_ae, hE_op diff2, hw_pull_ae, hqhat_ae,
          Lp.coeFn_sub (TauCeti.Wkp.value (k + 1) w_pull) (TauCeti.Wkp.value (k + 1) qhat_wkp)]
          with y hm_y he_y hwp_y hq_y hsub_y hyΩ
        have hval2 : TauCeti.Wkp.value 2 diff2 y =
            TauCeti.Wkp.value (k + 1) (w_pull - qhat_wkp) y := by
          simp [diff2, value_lowerOrderN]
        have h1 : holder_diff ⟨y, subset_closure hyΩ⟩ =
            TauCeti.Wkp.value (k + 1) w_pull y - qhat.val y := by
          rw [hm_y hyΩ, he_y, hval2, hsub_val, hsub_y, Pi.sub_apply, hq_y]
        have h2 : TauCeti.Wkp.value (k + 1) w_pull y =
            TauCeti.Wkp.value (k + 1) u (simplexChart T y) := by
          rw [hwp_y, hA_fwd y]
        linarith
      filter_upwards [ae_restrict_mem (simplexOpens T).isOpen.measurableSet,
        hqmp_inv.ae hΩ_pull] with x hxT hxy
      have hx_cl : x ∈ T.closedInterior := by
        rw [coe_simplexOpens] at hxT; exact interior_subset hxT
      have hsymm_Ω : (simplexChart T).symm x ∈ (simplexOpens (refSimplex d) : Set _) := by
        have hx_pre : x ∈ (fun z ↦ e_inv z + (simplexChart T).symm 0) ⁻¹'
            (simplexOpens (refSimplex d) : Set _) :=
          (preimage_simplexChart_symm T) ▸ hxT
        simpa only [Set.mem_preimage, hA_inv x] using hx_pre
      have hxy' : ∀ hy : e_inv x + (simplexChart T).symm 0 ∈
            (simplexOpens (refSimplex d) : Set _),
          TauCeti.Wkp.value (k + 1) u (simplexChart T (e_inv x + (simplexChart T).symm 0)) =
            holder_diff ⟨e_inv x + (simplexChart T).symm 0, subset_closure hy⟩ +
              qhat.val (e_inv x + (simplexChart T).symm 0) := hxy
      rw [hA_inv x] at hxy'
      have hmain_eq := hxy' hsymm_Ω
      rw [AffineEquiv.apply_symm_apply] at hmain_eq
      rw [hmain_eq]
      dsimp only [w_fun, q]
      split_ifs
      rfl
    refine ⟨q, hq_mem, w_fun, hw_cont, hw_ae, ?_⟩
    have hsem_pull_nn : 0 ≤ sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1)
        le_rfl w_pull := sobolevSeminorm_nonneg _ _ _ _ _
    have hnorm_diff2 : ‖diff2‖ ≤ Real.sqrt 3 * C_ref *
        sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1) le_rfl w_pull := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCref_pos.le) hsem_pull_nn) ?_
      rw [norm_sq_eq_sum_sobolevSeminorm_sq (simplexOpens (refSimplex d)) 2 diff2]
      have hsum : ∑ i : Fin 3, sobolevSeminorm (simplexOpens (refSimplex d)) i.val 2
            (Nat.le_of_lt_succ i.isLt) diff2 ^ 2 ≤
          ∑ _i : Fin 3, (C_ref * sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1)
            le_rfl w_pull) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi_le : i.val ≤ 2 := Nat.le_of_lt_succ i.isLt
        have h_eq_sem : sobolevSeminorm (simplexOpens (refSimplex d)) i.val 2 hi_le diff2 =
            sobolevSeminorm (simplexOpens (refSimplex d)) i.val (k + 1) (hi_le.trans h2le)
              (w_pull - qhat_wkp) := by
          rcases i with ⟨j, hj⟩
          cases j with
          | zero => simp [diff2, sobolevSeminorm_zero_order, value_lowerOrderN]
          | succ m =>
            have hcomp : lowerOrderN (simplexOpens (refSimplex d)) hi_le diff2 =
                lowerOrderN (simplexOpens (refSimplex d)) (hi_le.trans h2le)
                  (w_pull - qhat_wkp) :=
              TauCeti.Wkp.ext _ (by simp [diff2, value_lowerOrderN])
            simp only [sobolevSeminorm_succ_order, hcomp]
        have hi : sobolevSeminorm (simplexOpens (refSimplex d)) i.val 2 hi_le diff2 ≤
            C_ref * sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1)
              le_rfl w_pull := by
          rw [h_eq_sem]
          exact hqhat i.val (hi_le.trans h2le)
        exact pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) hi 2
      refine hsum.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hsup_ref : ∀ (y : EuclideanSpace ℝ (Fin d))
        (hy : y ∈ closure (simplexOpens (refSimplex d) : Set _)),
        |holder_diff ⟨y, hy⟩| ≤ ‖M_op‖ * ‖E_op‖ * ‖diff2‖ := fun y hy ↦ by
      calc |holder_diff ⟨y, hy⟩|
          = ‖holder_diff ⟨y, hy⟩‖ := (Real.norm_eq_abs _).symm
        _ = ‖holder_diff.toBoundedContinuousFunction ⟨y, hy⟩‖ := by
            rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
        _ ≤ ‖holder_diff.toBoundedContinuousFunction‖ :=
            holder_diff.toBoundedContinuousFunction.norm_coe_le_norm _
        _ ≤ ‖holder_diff‖ := holder_diff.norm_toBoundedContinuousFunction_le
        _ ≤ ‖M_op‖ * ‖E_op diff2‖ := M_op.le_opNorm _
        _ ≤ ‖M_op‖ * (‖E_op‖ * ‖diff2‖) :=
            mul_le_mul_of_nonneg_left (E_op.le_opNorm diff2) (norm_nonneg M_op)
        _ = ‖M_op‖ * ‖E_op‖ * ‖diff2‖ := by ring
    have he_norm : ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ (k + 1) ≤
        (Real.sqrt d) ^ (k + 1) * (Metric.diam T.closedInterior) ^ (k + 1) := by
      have h1 : ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤
          Real.sqrt d * Metric.diam T.closedInterior := norm_simplexChart_linear_le T
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 (k + 1)
    have hdet_le : |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) ≤
        det_fac * σ₀ ^ ((d : ℝ) / 2) * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) := by
      have hdet_lb := le_abs_det_simplexChart hσ₀_reg
      have hball_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        ENNReal.toReal_pos
          (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
          measure_closedBall_lt_top.ne
      have hvol_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
          (σ₀ ^ d * volume.real (refSimplex d).closedInterior) :=
        div_pos hball_pos
          (mul_pos (pow_pos hσ₀_pos d) (volume_closedInterior_pos (refSimplex d)))
      have hinv_le : |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin d)))⁻¹| ≤
          (volume.real (refSimplex d).closedInterior /
            volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) *
            σ₀ ^ d * (Metric.diam T.closedInterior) ^ (-(d : ℝ)) := by
        rw [abs_inv]
        refine (inv_anti₀ (mul_pos hvol_pos (pow_pos hdiam_pos d)) hdet_lb).trans_eq ?_
        rw [mul_inv, inv_div, Real.rpow_neg hdiam_pos.le, Real.rpow_natCast]
        ring
      calc |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹| ^
              ((1 : ℝ) / 2)
          ≤ ((volume.real (refSimplex d).closedInterior /
              volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) *
              σ₀ ^ d * (Metric.diam T.closedInterior) ^ (-(d : ℝ))) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (abs_nonneg _) hinv_le (by norm_num)
        _ = det_fac * (σ₀ ^ (d : ℝ)) ^ ((1 : ℝ) / 2) *
              ((Metric.diam T.closedInterior) ^ (-(d : ℝ))) ^ ((1 : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast]
        _ = det_fac * σ₀ ^ ((d : ℝ) / 2) * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) := by
            rw [← Real.rpow_mul hσ₀_pos.le, ← Real.rpow_mul hdiam_pos.le]
            ring_nf
    refine supNormOn_le_of_forall ((nonempty_interior_closedInterior T).mono interior_subset)
      fun x hx ↦ ?_
    have hsub_val : w_fun x - q x =
        holder_diff ⟨(simplexChart T).symm x, hpre_inv x hx⟩ := by
      dsimp only [w_fun]; split_ifs; ring
    rw [hsub_val]
    have hsem_u_nn : 0 ≤ sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u :=
      sobolevSeminorm_nonneg _ _ _ _ _
    calc |holder_diff ⟨(simplexChart T).symm x, hpre_inv x hx⟩|
        ≤ ‖M_op‖ * ‖E_op‖ * ‖diff2‖ := hsup_ref _ (hpre_inv x hx)
      _ ≤ ‖M_op‖ * ‖E_op‖ * (Real.sqrt 3 * C_ref *
            sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1) le_rfl w_pull) :=
          mul_le_mul_of_nonneg_left hnorm_diff2 (by positivity)
      _ = C_emb * sobolevSeminorm (simplexOpens (refSimplex d)) (k + 1) (k + 1)
            le_rfl w_pull := by
          dsimp only [C_emb]; ring
      _ ≤ C_emb * (‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ (k + 1) *
            |(LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin d)))⁻¹| ^ ((1 : ℝ) / 2) *
            sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u) :=
          mul_le_mul_of_nonneg_left (hw_pull_est (k + 1) le_rfl) (by positivity)
      _ ≤ C_emb * (((Real.sqrt d) ^ (k + 1) * (Metric.diam T.closedInterior) ^ (k + 1)) *
            (det_fac * σ₀ ^ ((d : ℝ) / 2) * (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2)) *
            sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u) := by
          gcongr
      _ = (C_emb * (Real.sqrt d) ^ (k + 1) * det_fac * σ₀ ^ ((d : ℝ) / 2)) *
            (Metric.diam T.closedInterior) ^ ((k + 1 : ℝ) - (d : ℝ) / 2) *
            sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
          have hpow_comb : (Metric.diam T.closedInterior) ^ (k + 1) *
              (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2) =
              (Metric.diam T.closedInterior) ^ ((k + 1 : ℝ) - (d : ℝ) / 2) := by
            rw [← Real.rpow_natCast (Metric.diam T.closedInterior) (k + 1),
              ← Real.rpow_add hdiam_pos]
            congr 1; push_cast; ring
          calc C_emb * (((Real.sqrt d) ^ (k + 1) * (Metric.diam T.closedInterior) ^ (k + 1)) *
                  (det_fac * σ₀ ^ ((d : ℝ) / 2) *
                    (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2)) *
                  sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u)
              = (C_emb * (Real.sqrt d) ^ (k + 1) * det_fac * σ₀ ^ ((d : ℝ) / 2)) *
                  ((Metric.diam T.closedInterior) ^ (k + 1) *
                    (Metric.diam T.closedInterior) ^ (-(d : ℝ) / 2)) *
                  sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by ring
            _ = _ := by rw [hpow_comb]
      _ ≤ C * (Metric.diam T.closedInterior) ^ ((k + 1 : ℝ) - (d : ℝ) / 2) *
            sobolevSeminorm (simplexOpens T) (k + 1) (k + 1) le_rfl u := by
          gcongr; exact le_max_left _ _
  exact hmain Ω hΩ_eq M_ref hM_ref E_ref hE_ref

end SimplicialSobolevBrambleHilbert

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section SimplicialEstimateWitnesses

/-- Concrete shape-regularity witness on `refTriangle2D`. -/
theorem isShapeRegularSimplex_refTriangle2D_witness :
    IsShapeRegularSimplex refTriangle2D (2 + 2 * Real.sqrt 2) :=
  isShapeRegularSimplex_refTriangle2D

/-- Degenerating family `thinTriangle2D hε` shows no shape-regularity-independent discrete trace
constant exists on planar triangles. -/
theorem not_exists_uniform_discreteTrace_witness (k : ℕ) :
    ¬ ∃ C : ℝ, ∀ (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (i : Fin 3),
      ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k,
        Metric.diam T.closedInterior * ∫ x in simplexFace T i, (p x) ^ 2 ∂μHE[2 - 1] ≤
          C * ∫ x in T.closedInterior, (p x) ^ 2 :=
  not_exists_uniform_discreteTrace_fin_two k

end SimplicialEstimateWitnesses

end FiniteElement
