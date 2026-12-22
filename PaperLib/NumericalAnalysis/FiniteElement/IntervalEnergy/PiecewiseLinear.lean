/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuous Piecewise Linear (`P₁`) Finite Elements on Interval Energy Spaces

For a real Hilbert space `H`, endpoints `a < b`, and a strict finite subdivision
`P : IntervalSubdivision a b` (`hP : StrictMono P.pts`), this module develops the vector-valued
continuous piecewise linear (`P₁`) finite element subspace `p1Submodule P hP` of
`FiniteElement.IntervalEnergySpace H a b`, its nodal interpolation operator `p1Interp P hP`,
its energy-orthogonal projection `(p1Submodule P hP).starProjection`, optimal `H²` interpolation
and Aubin–Nitsche `L²` error estimates, and strong energy-norm convergence as `P.mesh → 0`.

## Main declarations

* Nodal parametrization, basis & subspace: `evalNodesCLM`, `p1DerivLp`, `p1OfNodes`, `p1Submodule`,
  `p1NodesCLE`, `isClosed_p1Submodule`, `instCompleteSpace_p1Submodule`,
  `instHasOrthogonalProjection_p1Submodule`, `hatBasisEnergy`, `p1OfNodes_eq_sum_hatBasisEnergy`,
  `span_hatBasisEnergy_eq_p1Submodule`.
* Nodal `P₁` interpolant: `p1Interp`, `p1Interp_mem_p1Submodule`, `evalAtL_p1Interp_pts`,
  `evalLeftL_p1Interp`, `evalRightL_p1Interp`, `toContinuousMapL_p1Interp_apply`,
  `p1Interp_eq_self_of_mem`, `isIdempotentElem_p1Interp`, `norm_weakDerivL_p1Interp_le`,
  `norm_sub_p1Interp_eq`.
* `H²` interpolation & projection estimates: `norm_weakDerivL_sub_p1Interp_le`,
  `norm_sub_p1Interp_le`, `norm_sub_starProjection_p1Submodule_le`,
  `norm_toL2L_sub_p1Interp_le_div_sqrt_two`, `norm_toL2L_sub_p1Interp_le`.
* Aubin–Nitsche duality & `L²` projection estimate: `backwardVolterra`, `aubinNitscheDual`,
  `aubinNitscheDual_mem_intervalH2Submodule`, `secondWeakDeriv_aubinNitscheDual`,
  `norm_secondWeakDeriv_aubinNitscheDual`, `inner_aubinNitscheDual_left`,
  `norm_toL2L_sub_starProjection_p1Submodule_le`.
* Strong convergence as mesh size vanishes: `tendsto_sub_p1Interp`,
  `tendsto_sub_starProjection_p1Submodule`, `tendsto_sub_starProjection_p1Submodule_uniform`.
* Unit-interval witness: `unitQuadraticEnergyWitness`,
  `unitQuadraticEnergyWitness_mem_intervalH2Submodule`,
  `unitQuadraticEnergyWitness_notMem_p1Submodule_two`,
  `unitQuadraticEnergyWitness_p1_error_bounds`.

## References

* Matthias Chung, Justin Krueger, Honghu Liu, *Least-Squares Finite Element Method for Ordinary
  Differential Equations*, arXiv:2109.15133 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal Topology

namespace FiniteElement.IntervalEnergySpace

section SubdivisionHelpers
variable {a b : ℝ}

private lemma measure_restrict_Ioo_ne_top (s : Set ℝ) :
    (volume.restrict (Ioo a b)) s ≠ ∞ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact measure_ne_top _ s

private lemma cellLen_pos (P : IntervalSubdivision a b) (hP : StrictMono P.pts) (i : Fin P.n) :
    0 < P.pts i.succ - P.pts i.castSucc :=
  sub_pos.mpr (hP (Fin.castSucc_lt_succ (i := i)))

private lemma cellIoo_subset_Ioo (P : IntervalSubdivision a b) (i : Fin P.n) :
    Ioo (P.pts i.castSucc) (P.pts i.succ) ⊆ Ioo a b :=
  Ioo_subset_Ioo (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2

private lemma pairwiseDisjoint_cellIoc (P : IntervalSubdivision a b) :
    (↑(Finset.univ : Finset (Fin P.n)) : Set (Fin P.n)).Pairwise
      (Function.onFun Disjoint fun i : Fin P.n ↦ Ioc (P.pts i.castSucc) (P.pts i.succ)) :=
  fun i _ j _ hij ↦ Order.pairwiseDisjoint_Ioc_castSucc_succ P.monotone
    (Set.mem_univ i) (Set.mem_univ j) hij

private lemma setIntegral_Ioo_eq_sum_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : IntervalSubdivision a b) {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    ∫ t in Ioo a b, f t = ∑ i : Fin P.n, ∫ t in Ioo (P.pts i.castSucc) (P.pts i.succ), f t := by
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin P.n)),
      Ioc (P.pts i.castSucc) (P.pts i.succ)) = Ioc a b := by
    simpa using P.isIntervalSubdivision.iUnion_Ioc_castSucc_succ
  rw [← integral_Ioc_eq_integral_Ioo, ← hunion]
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin P.n)),
      IntegrableOn f (Ioc (P.pts i.castSucc) (P.pts i.succ)) := fun i _ ↦
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hf).mono_set
      (Ioc_subset_Ioc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2)
  rw [MeasureTheory.integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc)
    (pairwiseDisjoint_cellIoc P) hmem]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_Ioc_eq_integral_Ioo

private lemma coeFn_finset_sum_lp {E : Type*} [NormedAddCommGroup E] {ι : Type*} (s : Finset ι)
    (g : ι → Lp E 2 (volume.restrict (Ioo a b))) :
    ((∑ i ∈ s, g i : Lp E 2 (volume.restrict (Ioo a b))) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E 2 (volume.restrict (Ioo a b))] with t ht
    simpa [Finset.sum_empty] using ht
  | insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with t ht1 ht2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ht1, Pi.add_apply, ht2]

private lemma memLp_restrict_Ioo_subset {E : Type*} [NormedAddCommGroup E] {c d : ℝ}
    (hsub : Ioo c d ⊆ Ioo a b) (f : Lp E 2 (volume.restrict (Ioo a b))) :
    MemLp (f : ℝ → E) 2 (volume.restrict (Ioo c d)) := by
  have h := (Lp.memLp f).restrict (Ioo c d)
  rwa [Measure.restrict_restrict_of_subset hsub] at h

private lemma setIntegral_sub_cellAvg_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c d M : ℝ} (hcd : c < d) {w : ℝ → E}
    (hw : ContinuousOn w (Icc c d)) (hosc : ∀ t ∈ Ioo c d, ∀ s ∈ Ioo c d, ‖w t - w s‖ ≤ M) :
    ∫ t in Ioo c d, ‖w t - (d - c)⁻¹ • ∫ s in Ioo c d, w s‖ ^ 2 ≤ (d - c) * M ^ 2 := by
  have hpos : 0 < d - c := sub_pos.mpr hcd
  let avg : E := (d - c)⁻¹ • ∫ s in Ioo c d, w s
  have hw_int : IntegrableOn w (Ioo c d) :=
    (hw.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hpt : ∀ t ∈ Ioo c d, ‖w t - avg‖ ^ 2 ≤ M ^ 2 := fun t ht ↦ by
    have hdiff : w t - avg = (d - c)⁻¹ • ∫ s in Ioo c d, (w t - w s) := by
      rw [MeasureTheory.integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hw_int,
        setIntegral_const, Real.volume_real_Ioo_of_le hcd.le, smul_sub, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    have hle : ‖w t - avg‖ ≤ M := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      have hint_le : ‖∫ s in Ioo c d, (w t - w s)‖ ≤ (d - c) * M := by
        calc ‖∫ s in Ioo c d, (w t - w s)‖
            ≤ ∫ s in Ioo c d, ‖w t - w s‖ := MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioo c d, M :=
              setIntegral_mono_on ((integrableOn_const measure_Ioo_lt_top.ne).sub hw_int).norm
                (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo (hosc t ht)
          _ = (d - c) * M := by
              rw [setIntegral_const, Real.volume_real_Ioo_of_le hcd.le, smul_eq_mul]
      calc (d - c)⁻¹ * ‖∫ s in Ioo c d, (w t - w s)‖
          ≤ (d - c)⁻¹ * ((d - c) * M) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)
        _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsq_int : IntegrableOn (fun t ↦ ‖w t - avg‖ ^ 2) (Ioo c d) :=
    (((hw.sub continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  calc ∫ t in Ioo c d, ‖w t - avg‖ ^ 2
      ≤ ∫ _ in Ioo c d, M ^ 2 :=
        setIntegral_mono_on hsq_int (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo hpt
    _ = (d - c) * M ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hcd.le, smul_eq_mul]

private lemma indicatorConstLp_cell_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : IntervalSubdivision a b) (i : Fin P.n) :
    ∃ L : H →L[ℝ] Lp H 2 (volume.restrict (Ioo a b)),
      ∀ v : H, L v = indicatorConstLp (μ := volume.restrict (Ioo a b))
        (s := Ioc (P.pts i.castSucc) (P.pts i.succ)) 2 measurableSet_Ioc
        (measure_restrict_Ioo_ne_top (a := a) (b := b) _) v := by
  let s : Set ℝ := Ioc (P.pts i.castSucc) (P.pts i.succ)
  have hμs : (volume.restrict (Ioo a b)) s ≠ ∞ := measure_restrict_Ioo_ne_top s
  let lin : H →ₗ[ℝ] Lp H 2 (volume.restrict (Ioo a b)) :=
    { toFun := fun v ↦ indicatorConstLp 2 measurableSet_Ioc hμs v
      map_add' := fun v w ↦ (indicatorConstLp_add (p := 2) (hs := measurableSet_Ioc)
        (hμs := hμs) (c := v) (c' := w)).symm
      map_smul' := fun c v ↦ TauCeti.indicatorConstLp_smul measurableSet_Ioc hμs c v }
  refine ⟨lin.mkContinuous ((volume.restrict (Ioo a b)).real s ^ (1 / (2 : ℝ≥0∞).toReal))
    fun v ↦ ?_, fun _ ↦ rfl⟩
  simpa [lin, mul_comm] using
    norm_indicatorConstLp_le (p := 2) (hs := measurableSet_Ioc) (hμs := hμs) (c := v)

private lemma setIntegral_indicatorConstLp_Ioc_Ioo {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (P : IntervalSubdivision a b) (i : Fin P.n) (t : ℝ)
    (ht : t ∈ Icc a b) (v : H) :
    ∫ s in a..t,
        (indicatorConstLp (μ := volume.restrict (Ioo a b))
          (s := Ioc (P.pts i.castSucc) (P.pts i.succ)) 2 measurableSet_Ioc
          (measure_restrict_Ioo_ne_top _) v) s =
      (max (min t (P.pts i.succ) - P.pts i.castSucc) 0) • v := by
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
    (indicatorConstLp_coeFn (μ := volume.restrict (Ioo a b)) (p := 2)
      (s := Ioc (P.pts i.castSucc) (P.pts i.succ))
      (hs := measurableSet_Ioc) (hμs := measure_restrict_Ioo_ne_top _) (c := v))
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    setIntegral_const]
  congr 1
  have hsub1 : Ioo (P.pts i.castSucc) (min t (P.pts i.succ)) ⊆
      Ioo a t ∩ Ioc (P.pts i.castSucc) (P.pts i.succ) := fun x hx ↦
    ⟨⟨(P.pts_mem_Icc i.castSucc).1.trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩,
      hx.1, hx.2.le.trans (min_le_right _ _)⟩
  have hsub2 : Ioo a t ∩ Ioc (P.pts i.castSucc) (P.pts i.succ) ⊆
      Ioo (P.pts i.castSucc) (min t (P.pts i.succ)) ∪ {P.pts i.succ} := by
    rintro x ⟨⟨_, hxt⟩, h1, h2⟩
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨h1, lt_min hxt hlt⟩
  have hmeas_eq : volume (Ioo a t ∩ Ioc (P.pts i.castSucc) (P.pts i.succ)) =
      volume (Ioo (P.pts i.castSucc) (min t (P.pts i.succ))) :=
    le_antisymm ((measure_mono hsub2).trans ((measure_union_le _ _).trans
      (by rw [measure_singleton, add_zero]))) (measure_mono hsub1)
  rw [Measure.real, hmeas_eq, Real.volume_Ioo]
  rcases le_total (min t (P.pts i.succ) - P.pts i.castSucc) 0 with hle | hge
  · rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.toReal_zero, max_eq_right hle]
  · rw [ENNReal.toReal_ofReal hge, max_eq_left hge]

private lemma sum_filter_lt_sub {E : Type*} [AddCommGroup E] {n : ℕ} (vals : Fin (n + 1) → E)
    (i : Fin n) :
    ∑ k ∈ Finset.univ.filter (· < i), (vals k.succ - vals k.castSucc) =
      vals i.castSucc - vals 0 := by
  let f : ℕ → E := fun m ↦ if h : m < n + 1 then vals ⟨m, h⟩ else 0
  have hbij : ∑ k ∈ Finset.univ.filter (· < i), (vals k.succ - vals k.castSucc) =
      ∑ m ∈ Finset.range i.val, (f (m + 1) - f m) := by
    refine Finset.sum_nbij (fun k : Fin n ↦ k.val) (fun k hk ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun k _ ↦ ?_)
    · exact ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    · have h1 : k.val + 1 < n + 1 := Nat.succ_lt_succ k.isLt
      have h0 : k.val < n + 1 := k.isLt.trans (Nat.lt_succ_self n)
      simp only [f, h1, h0, ↓reduceDIte]; rfl
  rw [hbij, Finset.sum_range_sub f i.val]
  have hi0 : i.val < n + 1 := i.isLt.trans (Nat.lt_succ_self n)
  have hz : 0 < n + 1 := Nat.succ_pos n
  simp only [f, hi0, hz, ↓reduceDIte]; rfl

private lemma sum_max_min_sub_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : IntervalSubdivision a b} (hP : StrictMono P.pts) (vals : Fin (P.n + 1) → H)
    {i : Fin P.n} {t : ℝ} (ht : t ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    vals 0 + ∑ k : Fin P.n,
        (max (min t (P.pts k.succ) - P.pts k.castSucc) 0) •
          ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)) =
      vals i.castSucc + ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
        (vals i.succ - vals i.castSucc) := by
  have hterm (k : Fin P.n) :
      (max (min t (P.pts k.succ) - P.pts k.castSucc) 0) •
        ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)) =
      if k < i then vals k.succ - vals k.castSucc
      else if k = i then
        ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
          (vals i.succ - vals i.castSucc)
      else 0 := by
    have hpos : 0 < P.pts k.succ - P.pts k.castSucc := cellLen_pos P hP k
    split_ifs with hlt heq
    · have hk_le : P.pts k.succ ≤ t :=
        (P.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans ht.1
      rw [min_eq_right hk_le, max_eq_left hpos.le, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · subst heq
      rw [min_eq_left ht.2, max_eq_left (sub_nonneg.mpr ht.1), smul_smul, div_eq_mul_inv]
    · have hgt : i < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hmin_le : min t (P.pts k.succ) ≤ P.pts k.castSucc :=
        (min_le_left _ _).trans (ht.2.trans (P.monotone (Fin.succ_le_castSucc_iff.mpr hgt)))
      rw [max_eq_right (sub_nonpos.mpr hmin_le), zero_smul]
  simp_rw [hterm]
  rw [← Finset.sum_add_sum_compl (Finset.univ.filter (· < i))]
  have h1 : (∑ k ∈ Finset.univ.filter (· < i), if k < i then vals k.succ - vals k.castSucc
      else if k = i then ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
        (vals i.succ - vals i.castSucc) else 0) =
      ∑ k ∈ Finset.univ.filter (· < i), (vals k.succ - vals k.castSucc) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
  have h2 : (∑ k ∈ (Finset.univ.filter (· < i))ᶜ, if k < i then vals k.succ - vals k.castSucc
      else if k = i then ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
        (vals i.succ - vals i.castSucc) else 0) =
      ((t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
        (vals i.succ - vals i.castSucc) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k hk hki
      have hnotlt : ¬ k < i := by simpa [Finset.mem_filter] using hk
      simp [hnotlt, hki]
    · intro hi_not; exact (hi_not (by simp [Finset.mem_filter])).elim
  rw [h1, h2, sum_filter_lt_sub vals i]; abel

end SubdivisionHelpers

/-! ### 1. Nodal Parametrization, `P₁` Finite Element Subspace, and Hat Basis -/

section P1Space
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ} [Fact (a < b)]

/-- Continuous linear map evaluating `u : IntervalEnergySpace H a b` at all nodes `P.pts j`. -/
def evalNodesCLM (P : IntervalSubdivision a b) :
    IntervalEnergySpace H a b →L[ℝ] (Fin (P.n + 1) → H) :=
  ContinuousLinearMap.pi fun j ↦ evalAtL ⟨P.pts j, P.pts_mem_Icc j⟩

/-- Unfolding identity for `evalNodesCLM`. -/
theorem evalNodesCLM_def (P : IntervalSubdivision a b) :
    evalNodesCLM (H := H) P =
      ContinuousLinearMap.pi fun j ↦ evalAtL ⟨P.pts j, P.pts_mem_Icc j⟩ := by rfl

/-- Nodal evaluation formula `(evalNodesCLM P u) j = evalAtL ⟨P.pts j, P.pts_mem_Icc j⟩ u`. -/
@[simp, grind =]
theorem evalNodesCLM_apply (P : IntervalSubdivision a b) (u : IntervalEnergySpace H a b)
    (j : Fin (P.n + 1)) :
    evalNodesCLM P u j = evalAtL ⟨P.pts j, P.pts_mem_Icc j⟩ u := by rfl

omit [CompleteSpace H] [Fact (a < b)] in
/-- Continuous linear map assigning to nodal values `vals : Fin (P.n + 1) → H` the piecewise
constant cell-slope derivative in `L²(a, b; H)` over a strict subdivision `P`. -/
def p1DerivLp (P : IntervalSubdivision a b) (_hP : StrictMono P.pts) :
    (Fin (P.n + 1) → H) →L[ℝ] Lp H 2 (volume.restrict (Ioo a b)) :=
  ∑ i : Fin P.n,
    (indicatorConstLp_cell_clm (H := H) P i).choose.comp
      ((P.pts i.succ - P.pts i.castSucc)⁻¹ •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P.n + 1) ↦ H) i.succ -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P.n + 1) ↦ H) i.castSucc))

omit [CompleteSpace H] [Fact (a < b)] in
private lemma p1DerivLp_eq_sum_indicatorConstLp (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) (vals : Fin (P.n + 1) → H) :
    p1DerivLp P hP vals =
      ∑ k : Fin P.n, indicatorConstLp (μ := volume.restrict (Ioo a b))
        (s := Ioc (P.pts k.castSucc) (P.pts k.succ)) 2 measurableSet_Ioc
        (measure_restrict_Ioo_ne_top (a := a) (b := b) _)
        ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)) := by
  rw [p1DerivLp, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, (indicatorConstLp_cell_clm (H := H) P k).choose_spec]; rfl

omit [CompleteSpace H] [Fact (a < b)] in
/-- Almost-everywhere characterization of `p1DerivLp P hP vals` on each open cell
`Ioo (P.pts i.castSucc) (P.pts i.succ)`. -/
theorem p1DerivLp_ae_eq_on_cell (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) (i : Fin P.n) :
    (p1DerivLp P hP vals : ℝ → H) =ᵐ[volume.restrict (Ioo (P.pts i.castSucc) (P.pts i.succ))]
      fun _ ↦ (P.pts i.succ - P.pts i.castSucc)⁻¹ • (vals i.succ - vals i.castSucc) := by
  rw [p1DerivLp_eq_sum_indicatorConstLp]
  have hsum := coeFn_finset_sum_lp Finset.univ fun k : Fin P.n ↦
    indicatorConstLp (μ := volume.restrict (Ioo a b))
      (s := Ioc (P.pts k.castSucc) (P.pts k.succ)) 2 measurableSet_Ioc
      (measure_restrict_Ioo_ne_top (a := a) (b := b) _)
      ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc))
  have hall : ∀ᵐ t ∂(volume.restrict (Ioo a b)), ∀ k : Fin P.n,
      indicatorConstLp (μ := volume.restrict (Ioo a b))
        (s := Ioc (P.pts k.castSucc) (P.pts k.succ)) 2 measurableSet_Ioc
        (measure_restrict_Ioo_ne_top (a := a) (b := b) _)
        ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)) t =
      (Ioc (P.pts k.castSucc) (P.pts k.succ)).indicator
        (fun _ ↦ (P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)) t :=
    ae_all_iff.mpr fun _ ↦ indicatorConstLp_coeFn
  have hsub := cellIoo_subset_Ioo P i
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsum,
    ae_restrict_of_ae_restrict_of_subset hsub hall,
    ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 hti
  rw [ht1]
  trans ∑ k : Fin P.n, (Ioc (P.pts k.castSucc) (P.pts k.succ)).indicator
    (fun _ ↦ (P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc)) t
  · exact Finset.sum_congr rfl fun k _ ↦ ht2 k
  · rw [Finset.sum_eq_single i]
    · exact indicator_of_mem (Ioo_subset_Ioc_self hti) _
    · intro k _ hki
      have hdisj := pairwiseDisjoint_cellIoc P (Finset.mem_univ k) (Finset.mem_univ i) hki
      exact indicator_of_notMem (Set.disjoint_right.mp hdisj (Ioo_subset_Ioc_self hti)) _
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Continuous linear map lifting nodal values `vals : Fin (P.n + 1) → H` to the continuous
piecewise linear trajectory in `IntervalEnergySpace H a b` interpolating `vals` at `P.pts`. -/
def p1OfNodes (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    (Fin (P.n + 1) → H) →L[ℝ] IntervalEnergySpace H a b :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp H 2 (volume.restrict (Ioo a b))) H).symm.toContinuousLinearMap
  volterraPrimitiveCLM.comp (e.comp
    ((p1DerivLp P hP).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P.n + 1) ↦ H) 0)))

/-- Unfolding identity for `p1OfNodes`. -/
theorem p1OfNodes_def (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    p1OfNodes (H := H) P hP =
      volterraPrimitiveCLM.comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ
          (Lp H 2 (volume.restrict (Ioo a b))) H).symm.toContinuousLinearMap).comp
          ((p1DerivLp P hP).prod
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P.n + 1) ↦ H) 0))) := by rfl

/-- Volterra-primitive evaluation formula for `p1OfNodes`. -/
theorem p1OfNodes_apply (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) :
    p1OfNodes P hP vals = volterraPrimitiveLIE (WithLp.toLp 2 (p1DerivLp P hP vals, vals 0)) := by
  rw [p1OfNodes_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    volterraPrimitiveCLM_apply]

/-- The weak derivative of `p1OfNodes P hP vals` is `p1DerivLp P hP vals`. -/
@[simp, grind =]
theorem weakDerivL_p1OfNodes (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) :
    weakDerivL (p1OfNodes P hP vals) = p1DerivLp P hP vals := by
  rw [p1OfNodes_apply, weakDerivL_volterraPrimitiveLIE]; rfl

/-- The left endpoint value of `p1OfNodes P hP vals` is `vals 0`. -/
@[simp, grind =]
theorem evalLeftL_p1OfNodes (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) :
    evalLeftL (p1OfNodes P hP vals) = vals 0 := by
  rw [p1OfNodes_apply, evalLeftL_volterraPrimitiveLIE]; rfl

/-- On each closed cell `[P.pts i.castSucc, P.pts i.succ]`, `toContinuousMapL (p1OfNodes P hP vals)`
is the affine `AffineMap.lineMap` between `vals i.castSucc` and `vals i.succ`. -/
theorem toContinuousMapL_p1OfNodes_eq_lineMap (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) (i : Fin P.n) {t : Icc a b}
    (ht : (t : ℝ) ∈ Icc (P.pts i.castSucc) (P.pts i.succ)) :
    toContinuousMapL (p1OfNodes P hP vals) t =
      AffineMap.lineMap (vals i.castSucc) (vals i.succ)
        (((t : ℝ) - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) := by
  rw [p1OfNodes_apply, toContinuousMapL_volterraPrimitiveLIE_apply]
  change vals 0 + ∫ s in a..(t : ℝ), (p1DerivLp P hP vals) s = _
  rw [p1DerivLp_eq_sum_indicatorConstLp]
  let g : Fin P.n → Lp H 2 (volume.restrict (Ioo a b)) := fun k ↦
    indicatorConstLp (μ := volume.restrict (Ioo a b))
      (s := Ioc (P.pts k.castSucc) (P.pts k.succ)) 2 measurableSet_Ioc
      (measure_restrict_Ioo_ne_top (a := a) (b := b) _)
      ((P.pts k.succ - P.pts k.castSucc)⁻¹ • (vals k.succ - vals k.castSucc))
  have hsum_ae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.property.2)
    (coeFn_finset_sum_lp Finset.univ g)
  have hint_sum : ∫ s in a..(t : ℝ), (∑ k : Fin P.n, g k) s =
      ∑ k : Fin P.n, ∫ s in a..(t : ℝ), (g k) s := by
    have : IsFiniteMeasure (volume.restrict (Ioo a (t : ℝ))) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hsub_int : ∀ k ∈ (Finset.univ : Finset (Fin P.n)),
        IntegrableOn (fun s ↦ (g k) s) (Ioo a (t : ℝ)) := fun k _ ↦
      (memLp_restrict_Ioo_subset (Ioo_subset_Ioo_right t.property.2) (g k)).integrable one_le_two
    rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_congr_ae hsum_ae, integral_finsetSum Finset.univ hsub_int]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo]
  change vals 0 + ∫ s in a..(t : ℝ), (∑ k : Fin P.n, g k) s = _
  rw [hint_sum]
  simp_rw [g, setIntegral_indicatorConstLp_Ioc_Ioo P _ (t : ℝ) t.property]
  rw [sum_max_min_sub_eq hP vals ht, AffineMap.lineMap_apply_module', add_comm]

/-- `p1OfNodes P hP vals` interpolates `vals` at every node `P.pts j`. -/
@[simp, grind =]
theorem evalAtL_p1OfNodes_pts (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) (j : Fin (P.n + 1)) :
    evalAtL ⟨P.pts j, P.pts_mem_Icc j⟩ (p1OfNodes P hP vals) = vals j := by
  induction j using Fin.cases with
  | zero =>
    have h0 : (⟨P.pts 0, P.pts_mem_Icc 0⟩ : Icc a b) = leftEndpoint a b :=
      Subtype.ext (by rw [coe_leftEndpoint]; exact P.pts_zero)
    rw [h0, evalAtL_leftEndpoint, evalLeftL_p1OfNodes]
  | succ i =>
    rw [evalAtL_eq_toContinuousMapL_apply,
      toContinuousMapL_p1OfNodes_eq_lineMap P hP vals i ⟨P.pts_castSucc_le_succ i, le_rfl⟩,
      div_self (cellLen_pos P hP i).ne', AffineMap.lineMap_apply_one]

/-- Left-inverse identity `evalNodesCLM P (p1OfNodes P hP vals) = vals`. -/
@[simp, grind =]
theorem evalNodesCLM_p1OfNodes (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) :
    evalNodesCLM P (p1OfNodes P hP vals) = vals := by
  funext j; exact evalAtL_p1OfNodes_pts P hP vals j

/-- Composition identity `(evalNodesCLM P).comp (p1OfNodes P hP) = id`. -/
@[simp]
theorem evalNodesCLM_comp_p1OfNodes (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    (evalNodesCLM (H := H) P).comp (p1OfNodes P hP) = ContinuousLinearMap.id ℝ _ := by
  ext vals j; exact evalAtL_p1OfNodes_pts P hP vals j

/-- Right-endpoint evaluation `evalRightL (p1OfNodes P hP vals) = vals (Fin.last P.n)`. -/
@[simp, grind =]
theorem evalRightL_p1OfNodes (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) :
    evalRightL (p1OfNodes P hP vals) = vals (Fin.last P.n) := by
  have hlast : rightEndpoint a b = ⟨P.pts (Fin.last P.n), P.pts_mem_Icc (Fin.last P.n)⟩ :=
    Subtype.ext (by rw [coe_rightEndpoint]; exact P.pts_last.symm)
  rw [← evalAtL_rightEndpoint, hlast, evalAtL_p1OfNodes_pts]

/-- The continuous representative of `p1OfNodes P hP vals` coincides on `Icc a b` with
`P.piecewiseLinear` for any curve `γ : ℝ → H` matching `vals` at `P.pts`. -/
theorem toContinuousMapL_p1OfNodes_eq_piecewiseLinear (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) (vals : Fin (P.n + 1) → H) {γ : ℝ → H}
    (hγ : ∀ j : Fin (P.n + 1), γ (P.pts j) = vals j) (t : Icc a b) :
    toContinuousMapL (p1OfNodes P hP vals) t = P.piecewiseLinear γ t := by
  obtain ⟨i, hi⟩ := P.exists_mem_Icc t.property
  rw [toContinuousMapL_p1OfNodes_eq_lineMap P hP vals i hi, P.piecewiseLinear_eq_lineMap γ i hi,
    hγ i.castSucc, hγ i.succ]

/-- The continuous piecewise linear (`P₁`) finite element subspace of `IntervalEnergySpace H a b`
associated with a strict subdivision `P`. -/
def p1Submodule (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    Submodule ℝ (IntervalEnergySpace H a b) :=
  LinearMap.range (p1OfNodes (H := H) P hP).toLinearMap

/-- Unfolding identity for `p1Submodule`. -/
theorem p1Submodule_def (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    p1Submodule (H := H) P hP = LinearMap.range (p1OfNodes (H := H) P hP).toLinearMap := by rfl

/-- Membership characterization for `p1Submodule P hP`. -/
@[simp, grind =]
theorem mem_p1Submodule_iff (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    {u : IntervalEnergySpace H a b} :
    u ∈ p1Submodule P hP ↔ ∃ vals : Fin (P.n + 1) → H, p1OfNodes P hP vals = u := by rfl

/-- Continuous linear equivalence between nodal value vectors `Fin (P.n + 1) → H` and the `P₁`
finite element subspace `p1Submodule P hP`. -/
def p1NodesCLE (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    (Fin (P.n + 1) → H) ≃L[ℝ] p1Submodule (H := H) P hP :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((p1OfNodes (H := H) P hP).codRestrict (p1Submodule P hP) fun vals ↦ ⟨vals, rfl⟩)
    ((evalNodesCLM (H := H) P).comp (p1Submodule (H := H) P hP).subtypeL)
    (ContinuousLinearMap.ext fun ⟨u, hu⟩ ↦ Subtype.ext <| by
      rcases (mem_p1Submodule_iff P hP).mp hu with ⟨vals, rfl⟩
      exact congrArg (p1OfNodes P hP) (evalNodesCLM_p1OfNodes P hP vals))
    (ContinuousLinearMap.ext fun vals ↦ evalNodesCLM_p1OfNodes P hP vals)

/-- Evaluation formula for `p1NodesCLE`. -/
@[simp, grind =]
theorem coe_p1NodesCLE_apply (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) :
    ((p1NodesCLE P hP vals : p1Submodule P hP) : IntervalEnergySpace H a b) =
      p1OfNodes P hP vals := by rfl

/-- Inverse evaluation formula for `p1NodesCLE`. -/
@[simp, grind =]
theorem p1NodesCLE_symm_apply (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (v : p1Submodule (H := H) P hP) :
    (p1NodesCLE P hP).symm v = evalNodesCLM P v.val := by rfl

/-- The `P₁` finite element subspace `p1Submodule P hP` is closed in `IntervalEnergySpace H a b`. -/
theorem isClosed_p1Submodule (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    IsClosed (p1Submodule (H := H) P hP : Set (IntervalEnergySpace H a b)) := by
  have hrange : (p1Submodule (H := H) P hP : Set (IntervalEnergySpace H a b)) =
      Set.range (p1OfNodes (H := H) P hP) := by ext u; simp
  rw [hrange]
  exact Function.LeftInverse.isClosed_range (evalNodesCLM_p1OfNodes P hP)
    (evalNodesCLM (H := H) P).continuous (p1OfNodes (H := H) P hP).continuous

/-- Completeness of the `P₁` finite element subspace `p1Submodule P hP`. -/
instance instCompleteSpace_p1Submodule (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    CompleteSpace (p1Submodule (H := H) P hP) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_p1Submodule P hP).isComplete

/-- Orthogonal-projection instance on `p1Submodule P hP`. -/
instance instHasOrthogonalProjection_p1Submodule (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) : (p1Submodule (H := H) P hP).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (p1Submodule (H := H) P hP)

/-- When `H` is finite-dimensional, `p1Submodule P hP` is finite-dimensional. -/
instance instFiniteDimensional_p1Submodule [FiniteDimensional ℝ H] (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) : FiniteDimensional ℝ (p1Submodule (H := H) P hP) :=
  (p1NodesCLE (H := H) P hP).toLinearEquiv.finiteDimensional

/-- Scalar nodal hat basis function `φ_j ∈ IntervalEnergySpace ℝ a b` with
`φ_j(P.pts k) = δ_{j k}`. -/
def hatBasisEnergy (P : IntervalSubdivision a b) (hP : StrictMono P.pts) (j : Fin (P.n + 1)) :
    IntervalEnergySpace ℝ a b :=
  p1OfNodes (H := ℝ) P hP (Pi.single j 1)

/-- Unfolding identity for `hatBasisEnergy`. -/
theorem hatBasisEnergy_def (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (j : Fin (P.n + 1)) :
    hatBasisEnergy P hP j = p1OfNodes (H := ℝ) P hP (Pi.single j 1) := by rfl

/-- Kronecker-delta nodal property `hatBasisEnergy P hP j (P.pts k) = if k = j then 1 else 0`. -/
@[simp, grind =]
theorem evalAtL_hatBasisEnergy_pts (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (j k : Fin (P.n + 1)) :
    evalAtL ⟨P.pts k, P.pts_mem_Icc k⟩ (hatBasisEnergy P hP j) =
      (Pi.single j (1 : ℝ) : Fin (P.n + 1) → ℝ) k :=
  evalAtL_p1OfNodes_pts P hP (Pi.single j 1) k

/-- Nodal expansion of `p1OfNodes` in terms of single-node trajectories. -/
theorem p1OfNodes_eq_sum_single (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → H) :
    p1OfNodes P hP vals = ∑ j : Fin (P.n + 1), p1OfNodes P hP (Pi.single j (vals j)) := by
  rw [← map_sum]; congr 1; funext k; simp

/-- Nodal expansion of scalar `P₁` elements in the hat basis `hatBasisEnergy P hP`. -/
theorem p1OfNodes_eq_sum_hatBasisEnergy (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (vals : Fin (P.n + 1) → ℝ) :
    p1OfNodes (H := ℝ) P hP vals = ∑ j : Fin (P.n + 1), vals j • hatBasisEnergy P hP j := by
  rw [p1OfNodes_eq_sum_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hatBasisEnergy_def, ← map_smul]; congr 1; funext k
  by_cases hkj : k = j <;> simp [hkj]

/-- In the scalar case `H = ℝ`, `p1Submodule P hP` is the linear span of `hatBasisEnergy P hP`. -/
theorem span_hatBasisEnergy_eq_p1Submodule (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    Submodule.span ℝ (Set.range (hatBasisEnergy P hP)) = p1Submodule (H := ℝ) P hP := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, rfl⟩
  · intro u hu
    rcases (mem_p1Submodule_iff P hP).mp hu with ⟨vals, rfl⟩
    rw [p1OfNodes_eq_sum_hatBasisEnergy]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The nodal `P₁` interpolation operator on `IntervalEnergySpace H a b`. -/
def p1Interp (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    IntervalEnergySpace H a b →L[ℝ] IntervalEnergySpace H a b :=
  (p1OfNodes (H := H) P hP).comp (evalNodesCLM (H := H) P)

/-- Unfolding identity for `p1Interp`. -/
theorem p1Interp_def (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    p1Interp (H := H) P hP = (p1OfNodes (H := H) P hP).comp (evalNodesCLM (H := H) P) := by rfl

/-- Evaluation identity `p1Interp P hP u = p1OfNodes P hP (evalNodesCLM P u)`. -/
theorem p1Interp_apply (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) :
    p1Interp P hP u = p1OfNodes P hP (evalNodesCLM P u) := by rfl

/-- `p1Interp P hP u` belongs to `p1Submodule P hP`. -/
theorem p1Interp_mem_p1Submodule (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) : p1Interp P hP u ∈ p1Submodule P hP :=
  ⟨evalNodesCLM P u, rfl⟩

/-- `p1Interp P hP u` agrees with `u` at every node `P.pts j`. -/
@[simp, grind =]
theorem evalAtL_p1Interp_pts (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) (j : Fin (P.n + 1)) :
    evalAtL ⟨P.pts j, P.pts_mem_Icc j⟩ (p1Interp P hP u) =
      evalAtL ⟨P.pts j, P.pts_mem_Icc j⟩ u :=
  evalAtL_p1OfNodes_pts P hP (evalNodesCLM P u) j

/-- `p1Interp P hP` preserves the left-endpoint trace `evalLeftL`. -/
@[simp, grind =]
theorem evalLeftL_p1Interp (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) : evalLeftL (p1Interp P hP u) = evalLeftL u := by
  have h0 : leftEndpoint a b = ⟨P.pts 0, P.pts_mem_Icc 0⟩ :=
    Subtype.ext (by rw [coe_leftEndpoint]; exact P.pts_zero.symm)
  rw [← evalAtL_leftEndpoint, h0, evalAtL_p1Interp_pts, ← h0, evalAtL_leftEndpoint]

/-- `p1Interp P hP` preserves the right-endpoint trace `evalRightL`. -/
@[simp, grind =]
theorem evalRightL_p1Interp (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) : evalRightL (p1Interp P hP u) = evalRightL u := by
  have hlast : rightEndpoint a b = ⟨P.pts (Fin.last P.n), P.pts_mem_Icc (Fin.last P.n)⟩ :=
    Subtype.ext (by rw [coe_rightEndpoint]; exact P.pts_last.symm)
  rw [← evalAtL_rightEndpoint, hlast, evalAtL_p1Interp_pts, ← hlast, evalAtL_rightEndpoint]

/-- The continuous representative of `p1Interp P hP u` agrees on `Icc a b` with
`P.piecewiseLinear` applied to the clamped continuous representative of `u`. -/
theorem toContinuousMapL_p1Interp_apply (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) (t : Icc a b) :
    toContinuousMapL (p1Interp P hP u) t =
      P.piecewiseLinear (fun r ↦ toContinuousMapL u (projIcc a b (Fact.out : a < b).le r)) t :=
  toContinuousMapL_p1OfNodes_eq_piecewiseLinear P hP (evalNodesCLM P u) (fun j ↦ by
    rw [projIcc_of_mem (Fact.out : a < b).le (P.pts_mem_Icc j), evalNodesCLM_apply,
      evalAtL_eq_toContinuousMapL_apply]) t

/-- `p1Interp P hP` fixes every element of `p1Submodule P hP`. -/
theorem p1Interp_eq_self_of_mem (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    {v : IntervalEnergySpace H a b} (hv : v ∈ p1Submodule P hP) :
    p1Interp P hP v = v := by
  rcases (mem_p1Submodule_iff P hP).mp hv with ⟨vals, rfl⟩
  rw [p1Interp_apply, evalNodesCLM_p1OfNodes]

/-- `p1Interp P hP` is a continuous linear projection (`p1Interp ∘ p1Interp = p1Interp`). -/
theorem isIdempotentElem_p1Interp (P : IntervalSubdivision a b) (hP : StrictMono P.pts) :
    IsIdempotentElem (p1Interp (H := H) P hP) :=
  ContinuousLinearMap.ext fun u ↦ p1Interp_eq_self_of_mem P hP (p1Interp_mem_p1Submodule P hP u)

/-- On each open cell `(P.pts i.castSucc, P.pts i.succ)`, the weak derivative of `p1Interp P hP u`
equals the cell average `(h_i)⁻¹ • ∫ s in t_i..t_{i+1}, weakDerivL u s`. -/
theorem weakDerivL_p1Interp_ae_eq_cellAvg (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) (i : Fin P.n) :
    (weakDerivL (p1Interp P hP u) : ℝ → H) =ᵐ[
        volume.restrict (Ioo (P.pts i.castSucc) (P.pts i.succ))]
      fun _ ↦ (P.pts i.succ - P.pts i.castSucc)⁻¹ •
        ∫ s in P.pts i.castSucc..P.pts i.succ, weakDerivL u s := by
  rw [p1Interp_apply, weakDerivL_p1OfNodes]
  filter_upwards [p1DerivLp_ae_eq_on_cell P hP (evalNodesCLM P u) i] with t ht
  rw [ht, evalNodesCLM_apply, evalNodesCLM_apply, evalAtL_sub_evalAtL]

/-- Energy-seminorm contraction `‖weakDerivL (p1Interp P hP u)‖ ≤ ‖weakDerivL u‖`. -/
theorem norm_weakDerivL_p1Interp_le (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) :
    ‖weakDerivL (p1Interp P hP u)‖ ≤ ‖weakDerivL u‖ := by
  have hsq : ‖weakDerivL (p1Interp P hP u)‖ ^ 2 ≤ ‖weakDerivL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      setIntegral_Ioo_eq_sum_cells P ((Lp.memLp _).integrable_norm_pow two_ne_zero),
      setIntegral_Ioo_eq_sum_cells P ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpos : 0 < P.pts i.succ - P.pts i.castSucc := cellLen_pos P hP i
    have : IsFiniteMeasure (volume.restrict (Ioo (P.pts i.castSucc) (P.pts i.succ))) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hf_sub := memLp_restrict_Ioo_subset (cellIoo_subset_Ioo P i) (weakDerivL u)
    have hae_sq : (fun t ↦ ‖weakDerivL (p1Interp P hP u) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (P.pts i.castSucc) (P.pts i.succ))]
        fun _ ↦ ‖(P.pts i.succ - P.pts i.castSucc)⁻¹ •
          ∫ s in P.pts i.castSucc..P.pts i.succ, weakDerivL u s‖ ^ 2 :=
      (weakDerivL_p1Interp_ae_eq_cellAvg P hP u i).mono fun t ht ↦ by dsimp only; rw [ht]
    have hcell_lhs : ∫ t in Ioo (P.pts i.castSucc) (P.pts i.succ),
        ‖weakDerivL (p1Interp P hP u) t‖ ^ 2 =
        (P.pts i.succ - P.pts i.castSucc)⁻¹ *
          ‖∫ s in Ioo (P.pts i.castSucc) (P.pts i.succ), weakDerivL u s‖ ^ 2 := by
      rw [MeasureTheory.integral_congr_ae hae_sq, setIntegral_const,
        Real.volume_real_Ioo_of_le (P.pts_castSucc_le_succ i), smul_eq_mul,
        intervalIntegral.integral_of_le (P.pts_castSucc_le_succ i), integral_Ioc_eq_integral_Ioo,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow]
      field_simp [hpos.ne']
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (μ := volume.restrict (Ioo (P.pts i.castSucc) (P.pts i.succ)))
      (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ ‖weakDerivL u s‖) (memLp_const 1) hf_sub.norm
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (P.pts_castSucc_le_succ i)] at hcs
    rw [hcell_lhs]
    exact (inv_mul_le_iff₀ hpos).mpr
      ((pow_le_pow_left₀ (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _) 2).trans
        hcs)
  nlinarith [norm_nonneg (weakDerivL (p1Interp P hP u)), norm_nonneg (weakDerivL u)]

/-- Energy-norm identity `‖u - p1Interp P hP u‖ = ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖`. -/
theorem norm_sub_p1Interp_eq (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    (u : IntervalEnergySpace H a b) :
    ‖u - p1Interp P hP u‖ = ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ := by
  have hsq : ‖u - p1Interp P hP u‖ ^ 2 = ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ ^ 2 := by
    rw [norm_sq_eq, map_sub, map_sub, evalLeftL_p1Interp, sub_self, norm_zero,
      zero_pow two_ne_zero, add_zero]
  nlinarith [norm_nonneg (u - p1Interp P hP u),
    norm_nonneg (weakDerivL u - weakDerivL (p1Interp P hP u))]

/-- Uniform energy-norm stability bound `‖u - p1Interp P hP u‖ ≤ 2 * ‖weakDerivL u‖`. -/
theorem norm_sub_p1Interp_le_two_mul_weakDerivL (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) (u : IntervalEnergySpace H a b) :
    ‖u - p1Interp P hP u‖ ≤ 2 * ‖weakDerivL u‖ := by
  rw [norm_sub_p1Interp_eq]
  linarith [norm_sub_le (weakDerivL u) (weakDerivL (p1Interp P hP u)),
    norm_weakDerivL_p1Interp_le P hP u]

end P1Space

/-! ### 2. Optimal `H²` Interpolation and Projection Error Estimates -/

section H2Estimates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ} [Fact (a < b)]

private lemma norm_sub_starProjection_le_of_mem (K : Submodule ℝ (IntervalEnergySpace H a b))
    [K.HasOrthogonalProjection] (u : IntervalEnergySpace H a b)
    {v : IntervalEnergySpace H a b} (hv : v ∈ K) :
    ‖u - K.starProjection u‖ ≤ ‖u - v‖ := by
  have hortho : ⟪u - K.starProjection u, K.starProjection u - v⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero u _
      (Submodule.sub_mem K (Submodule.starProjection_apply_mem K u) hv)
  have hsq : ‖u - v‖ ^ 2 = ‖u - K.starProjection u‖ ^ 2 + ‖K.starProjection u - v‖ ^ 2 := by
    have hsplit : u - v = (u - K.starProjection u) + (K.starProjection u - v) := by abel
    rw [hsplit, norm_add_sq_real, hortho]; ring
  nlinarith [norm_nonneg (u - K.starProjection u), norm_nonneg (u - v),
    sq_nonneg ‖K.starProjection u - v‖]

omit [CompleteSpace H] [Fact (a < b)] in
private lemma norm_integral_sub_sq_le_cell (f : Lp H 2 (volume.restrict (Ioo a b)))
    {c d s t : ℝ} (hc : a ≤ c) (hd : d ≤ b) (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) :
    ‖∫ r in s..t, f r‖ ^ 2 ≤ (d - c) * ∫ r in Ioo c d, ‖f r‖ ^ 2 := by
  have hsub_cd : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hc hd
  have : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hf_cd := memLp_restrict_Ioo_subset hsub_cd f
  have hst : Ioo (min s t) (max s t) ⊆ Ioo c d :=
    Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have : IsFiniteMeasure (volume.restrict (Ioo (min s t) (max s t))) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hf_st := memLp_restrict_Ioo_subset (hst.trans hsub_cd) f
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Ioo (min s t) (max s t)))
    (f := fun _ ↦ (1 : ℝ)) (g := fun r ↦ ‖f r‖) (memLp_const 1) hf_st.norm
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le (min_le_max : min s t ≤ max s t)] at hcs
  have hmono : ∫ r in Ioo (min s t) (max s t), ‖f r‖ ^ 2 ≤ ∫ r in Ioo c d, ‖f r‖ ^ 2 :=
    setIntegral_mono_set (hf_cd.integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hst)
  have hnorm_int : ‖∫ r in s..t, f r‖ ≤ ∫ r in Ioo (min s t) (max s t), ‖f r‖ := by
    rcases le_total s t with hle | hle
    · rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
        min_eq_left hle, max_eq_right hle]
      exact MeasureTheory.norm_integral_le_integral_norm _
    · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hle,
        integral_Ioc_eq_integral_Ioo, min_eq_right hle, max_eq_left hle]
      exact MeasureTheory.norm_integral_le_integral_norm _
  calc ‖∫ r in s..t, f r‖ ^ 2
      ≤ (∫ r in Ioo (min s t) (max s t), ‖f r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2
    _ ≤ (max s t - min s t) * ∫ r in Ioo (min s t) (max s t), ‖f r‖ ^ 2 := hcs
    _ ≤ (d - c) * ∫ r in Ioo c d, ‖f r‖ ^ 2 :=
        mul_le_mul (sub_le_sub (max_le hs.2 ht.2) (le_min hs.1 ht.1)) hmono
          (integral_nonneg fun _ ↦ sq_nonneg _) (sub_nonneg.mpr (hs.1.trans hs.2))

private lemma cell_deriv_error_sq_le (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    {u : IntervalEnergySpace H a b} (hu : u ∈ intervalH2Submodule H a b) (i : Fin P.n) :
    ∫ t in Ioo (P.pts i.castSucc) (P.pts i.succ),
        ‖weakDerivL u t - weakDerivL (p1Interp P hP u) t‖ ^ 2 ≤
      (P.pts i.succ - P.pts i.castSucc) ^ 2 *
        ∫ r in Ioo (P.pts i.castSucc) (P.pts i.succ), ‖secondWeakDeriv u r‖ ^ 2 := by
  let t₀ := P.pts i.castSucc
  let t₁ := P.pts i.succ
  have hlt : t₀ < t₁ := hP (Fin.castSucc_lt_succ (i := i))
  have hsub : Ioo t₀ t₁ ⊆ Ioo a b := cellIoo_subset_Ioo P i
  let u₁ : IntervalEnergySpace H a b := firstDerivOfMemH2 hu
  let w : ℝ → H := fun t ↦ toContinuousMapL u₁ (projIcc a b (Fact.out : a < b).le t)
  have hu₁_ae : (weakDerivL u : ℝ → H) =ᵐ[volume.restrict (Ioo t₀ t₁)] w := by
    have h := toL2L_ae_eq_toContinuousMapL u₁
    rw [toL2L_firstDerivOfMemH2 hu] at h
    exact ae_restrict_of_ae_restrict_of_subset hsub h
  have hc_eq : (t₁ - t₀)⁻¹ • ∫ s in t₀..t₁, weakDerivL u s =
      (t₁ - t₀)⁻¹ • ∫ s in Ioo t₀ t₁, w s := by
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_congr_ae hu₁_ae]
  have hae_diff : (fun t ↦ ‖weakDerivL u t - weakDerivL (p1Interp P hP u) t‖ ^ 2) =ᵐ[
      volume.restrict (Ioo t₀ t₁)]
      fun t ↦ ‖w t - (t₁ - t₀)⁻¹ • ∫ s in Ioo t₀ t₁, w s‖ ^ 2 := by
    filter_upwards [hu₁_ae, weakDerivL_p1Interp_ae_eq_cellAvg P hP u i] with t ht1 ht2
    rw [ht1, ht2, hc_eq]
  rw [MeasureTheory.integral_congr_ae hae_diff]
  let M : ℝ := Real.sqrt ((t₁ - t₀) * ∫ r in Ioo t₀ t₁, ‖secondWeakDeriv u r‖ ^ 2)
  have hbound : ∫ t in Ioo t₀ t₁, ‖w t - (t₁ - t₀)⁻¹ • ∫ s in Ioo t₀ t₁, w s‖ ^ 2 ≤
      (t₁ - t₀) * M ^ 2 := by
    refine setIntegral_sub_cellAvg_sq_le hlt
      ((toContinuousMapL u₁).continuous.comp continuous_projIcc).continuousOn fun t ht s hs ↦ ?_
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self (hsub ht)
    have hsIcc : s ∈ Icc a b := Ioo_subset_Icc_self (hsub hs)
    have hsub_u1 : w t - w s = ∫ r in s..t, secondWeakDeriv u r := by
      dsimp only [w]
      rw [projIcc_of_mem (Fact.out : a < b).le htIcc, projIcc_of_mem (Fact.out : a < b).le hsIcc,
        ← evalAtL_eq_toContinuousMapL_apply, ← evalAtL_eq_toContinuousMapL_apply,
        evalAtL_sub_evalAtL u₁ ⟨s, hsIcc⟩ ⟨t, htIcc⟩, weakDerivL_firstDerivOfMemH2 hu]
    rw [hsub_u1, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_integral_sub_sq_le_cell (secondWeakDeriv u)
      (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2
      (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht))
  have hsq_nn : 0 ≤ (t₁ - t₀) * ∫ r in Ioo t₀ t₁, ‖secondWeakDeriv u r‖ ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hlt.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine hbound.trans_eq ?_
  rw [Real.sq_sqrt hsq_nn]; ring

/-- Optimal `O(h)` `L²` derivative error estimate for nodal `P₁` interpolation of `H²` trajectories:
`‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ ≤ P.mesh * ‖secondWeakDeriv u‖`. -/
theorem norm_weakDerivL_sub_p1Interp_le (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    {u : IntervalEnergySpace H a b} (hu : u ∈ intervalH2Submodule H a b) :
    ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ ≤ P.mesh * ‖secondWeakDeriv u‖ := by
  have hsq : ‖weakDerivL u - weakDerivL (p1Interp P hP u)‖ ^ 2 ≤
      (P.mesh * ‖secondWeakDeriv u‖) ^ 2 := by
    have hae : (fun t ↦ ‖(weakDerivL u - weakDerivL (p1Interp P hP u)) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo a b)]
        fun t ↦ ‖weakDerivL u t - weakDerivL (p1Interp P hP u) t‖ ^ 2 :=
      (Lp.coeFn_sub (weakDerivL u) (weakDerivL (p1Interp P hP u))).mono fun t ht ↦ by
        dsimp only; rw [ht, Pi.sub_apply]
    have hint_diff : IntegrableOn (fun t ↦ ‖weakDerivL u t - weakDerivL (p1Interp P hP u) t‖ ^ 2)
        (Ioo a b) :=
      ((Lp.memLp (weakDerivL u - weakDerivL (p1Interp P hP u))).integrable_norm_pow
        two_ne_zero).congr hae
    rw [← Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.integral_congr_ae hae,
      setIntegral_Ioo_eq_sum_cells P hint_diff, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq,
      setIntegral_Ioo_eq_sum_cells P ((Lp.memLp _).integrable_norm_pow two_ne_zero),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (cell_deriv_error_sq_le P hP hu i).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (P.sub_nonneg_pts i) (P.sub_le_mesh i) 2)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hpos : 0 ≤ P.mesh * ‖secondWeakDeriv u‖ := mul_nonneg P.mesh_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (weakDerivL u - weakDerivL (p1Interp P hP u))]

/-- Optimal `O(h)` energy-norm error estimate for nodal `P₁` interpolation of `H²` trajectories:
`‖u - p1Interp P hP u‖ ≤ P.mesh * ‖secondWeakDeriv u‖`. -/
theorem norm_sub_p1Interp_le (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    {u : IntervalEnergySpace H a b} (hu : u ∈ intervalH2Submodule H a b) :
    ‖u - p1Interp P hP u‖ ≤ P.mesh * ‖secondWeakDeriv u‖ := by
  rw [norm_sub_p1Interp_eq]; exact norm_weakDerivL_sub_p1Interp_le P hP hu

/-- Optimal `O(h)` energy-norm error estimate for the energy-orthogonal projection onto
`p1Submodule P hP` of an `H²` trajectory:
`‖u - (p1Submodule P hP).starProjection u‖ ≤ P.mesh * ‖secondWeakDeriv u‖`. -/
theorem norm_sub_starProjection_p1Submodule_le (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) {u : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) :
    ‖u - ((p1Submodule P hP).starProjection u : IntervalEnergySpace H a b)‖ ≤
      P.mesh * ‖secondWeakDeriv u‖ :=
  (norm_sub_starProjection_le_of_mem (p1Submodule P hP) u
    (p1Interp_mem_p1Submodule P hP u)).trans (norm_sub_p1Interp_le P hP hu)

/-- Sharp `O(h²)` `L²`-norm error estimate for nodal `P₁` interpolation with constant `1 / √2`:
`‖toL2L u - toL2L (p1Interp P hP u)‖ ≤ (1 / √2) * P.mesh ^ 2 * ‖secondWeakDeriv u‖`. -/
theorem norm_toL2L_sub_p1Interp_le_div_sqrt_two (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) {u : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) :
    ‖toL2L u - toL2L (p1Interp P hP u)‖ ≤
      (1 / Real.sqrt 2) * P.mesh ^ 2 * ‖secondWeakDeriv u‖ := by
  let e : IntervalEnergySpace H a b := u - p1Interp P hP u
  rw [show toL2L u - toL2L (p1Interp P hP u) = toL2L e from (map_sub toL2L u _).symm]
  have hsq : ‖toL2L e‖ ^ 2 ≤ ((1 / Real.sqrt 2) * P.mesh ^ 2 * ‖secondWeakDeriv u‖) ^ 2 := by
    let w : ℝ → H := fun t ↦ toContinuousMapL e (projIcc a b (Fact.out : a < b).le t)
    have hw_ae : (fun t ↦ ‖toL2L e t‖ ^ 2) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ ‖w t‖ ^ 2 :=
      (toL2L_ae_eq_toContinuousMapL e).mono fun t ht ↦ by dsimp only; rw [ht]
    have hw_int : IntegrableOn (fun t ↦ ‖w t‖ ^ 2) (Ioo a b) :=
      (((toContinuousMapL e).continuous.comp continuous_projIcc).continuousOn.norm.pow 2
        |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.integral_congr_ae hw_ae,
      setIntegral_Ioo_eq_sum_cells P hw_int]
    have hcell : ∀ i : Fin P.n,
        ∫ t in Ioo (P.pts i.castSucc) (P.pts i.succ), ‖w t‖ ^ 2 ≤
          ((P.pts i.succ - P.pts i.castSucc) ^ 4 / 2) *
            ∫ r in Ioo (P.pts i.castSucc) (P.pts i.succ), ‖secondWeakDeriv u r‖ ^ 2 := by
      intro i
      let t₀ := P.pts i.castSucc
      let t₁ := P.pts i.succ
      have hle : t₀ ≤ t₁ := P.pts_castSucc_le_succ i
      have hsub : Ioo t₀ t₁ ⊆ Ioo a b := cellIoo_subset_Ioo P i
      have hpt : ∀ t ∈ Ioo t₀ t₁,
          ‖w t‖ ^ 2 ≤ (t - t₀) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2 := fun t ht ↦ by
        have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self (hsub ht)
        have ht0Icc : t₀ ∈ Icc a b := P.pts_mem_Icc i.castSucc
        have he_t0 : evalAtL ⟨t₀, ht0Icc⟩ e = 0 := by
          dsimp only [e]; rw [map_sub, evalAtL_p1Interp_pts, sub_self]
        have hwt : w t = ∫ s in t₀..t, weakDerivL e s := by
          have hftc := evalAtL_sub_evalAtL e ⟨t₀, ht0Icc⟩ ⟨t, htIcc⟩
          rw [he_t0, sub_zero] at hftc
          dsimp only [w]
          rw [projIcc_of_mem (Fact.out : a < b).le htIcc, ← evalAtL_eq_toContinuousMapL_apply, hftc]
        have hsub_t : Ioo t₀ t ⊆ Ioo t₀ t₁ := Ioo_subset_Ioo_right ht.2.le
        have : IsFiniteMeasure (volume.restrict (Ioo t₀ t₁)) :=
          isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
        have he_mem := memLp_restrict_Ioo_subset hsub (weakDerivL e)
        have : IsFiniteMeasure (volume.restrict (Ioo t₀ t)) :=
          isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
        have he_mem_t := memLp_restrict_Ioo_subset (hsub_t.trans hsub) (weakDerivL e)
        have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
          (μ := volume.restrict (Ioo t₀ t))
          (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ ‖weakDerivL e s‖) (memLp_const 1) he_mem_t.norm
        simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioo_of_le ht.1.le] at hcs
        have hmono : ∫ s in Ioo t₀ t, ‖weakDerivL e s‖ ^ 2 ≤
            ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2 :=
          setIntegral_mono_set (he_mem.integrable_norm_pow two_ne_zero)
            (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_t)
        calc ‖w t‖ ^ 2 = ‖∫ s in Ioo t₀ t, weakDerivL e s‖ ^ 2 := by
                rw [hwt, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
          _ ≤ (∫ s in Ioo t₀ t, ‖weakDerivL e s‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (MeasureTheory.norm_integral_le_integral_norm _) 2
          _ ≤ (t - t₀) * ∫ s in Ioo t₀ t, ‖weakDerivL e s‖ ^ 2 := hcs
          _ ≤ (t - t₀) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr ht.1.le)
      have hrhs_cont : Continuous fun t : ℝ ↦ (t - t₀) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2 :=
        by fun_prop
      have hrhs_int : IntegrableOn
          (fun t : ℝ ↦ (t - t₀) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2) (Ioo t₀ t₁) :=
        (hrhs_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hcalc : ∫ t in Ioo t₀ t₁, (t - t₀) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2 =
          ((t₁ - t₀) ^ 2 / 2) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
        let F : ℝ → ℝ := fun t ↦ ((t - t₀) ^ 2 / 2) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2
        have hF : ∀ t ∈ Icc t₀ t₁,
            HasDerivAt F ((t - t₀) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2) t := fun t _ ↦ by
          have hd1 : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
          have hd2 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 / 2) (t - t₀) t := by
            have heq : ((2 : ℕ) : ℝ) * (t - t₀) ^ (2 - 1) * 1 / 2 = t - t₀ := by norm_num
            exact heq ▸ (hd1.pow 2).div_const 2
          exact hd2.mul_const _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (by fun_prop)
          (fun t ht ↦ hF t (Ioo_subset_Icc_self ht)) (hrhs_cont.intervalIntegrable t₀ t₁)]
        simp [F]
      have hae_e : (fun s ↦ ‖weakDerivL e s‖ ^ 2) =ᵐ[volume.restrict (Ioo t₀ t₁)]
          fun s ↦ ‖weakDerivL u s - weakDerivL (p1Interp P hP u) s‖ ^ 2 :=
        (ae_restrict_of_ae_restrict_of_subset hsub
          (Lp.coeFn_sub (weakDerivL u) (weakDerivL (p1Interp P hP u)))).mono fun s hs ↦ by
            dsimp only [e]; rw [map_sub, hs, Pi.sub_apply]
      calc ∫ t in Ioo t₀ t₁, ‖w t‖ ^ 2
          ≤ ∫ t in Ioo t₀ t₁, (t - t₀) * ∫ s in Ioo t₀ t₁, ‖weakDerivL e s‖ ^ 2 :=
            setIntegral_mono_on (hw_int.mono_set hsub) hrhs_int measurableSet_Ioo hpt
        _ = ((t₁ - t₀) ^ 2 / 2) * ∫ s in Ioo t₀ t₁,
              ‖weakDerivL u s - weakDerivL (p1Interp P hP u) s‖ ^ 2 := by
            rw [hcalc, MeasureTheory.integral_congr_ae hae_e]
        _ ≤ ((t₁ - t₀) ^ 2 / 2) * ((t₁ - t₀) ^ 2 *
              ∫ r in Ioo t₀ t₁, ‖secondWeakDeriv u r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (cell_deriv_error_sq_le P hP hu i) (by positivity)
        _ = ((t₁ - t₀) ^ 4 / 2) * ∫ r in Ioo t₀ t₁, ‖secondWeakDeriv u r‖ ^ 2 := by ring
    have hrhs_sq : ((1 / Real.sqrt 2) * P.mesh ^ 2 * ‖secondWeakDeriv u‖) ^ 2 =
        (P.mesh ^ 4 / 2) * ‖secondWeakDeriv u‖ ^ 2 := by
      rw [mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hrhs_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      setIntegral_Ioo_eq_sum_cells P ((Lp.memLp _).integrable_norm_pow two_ne_zero),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (hcell i).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (P.sub_nonneg_pts i) (P.sub_le_mesh i) 4)
        (by positivity)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hpos : 0 ≤ (1 / Real.sqrt 2) * P.mesh ^ 2 * ‖secondWeakDeriv u‖ := by positivity
  nlinarith [norm_nonneg (toL2L e)]

/-- Optimal `O(h²)` `L²`-norm error estimate for nodal `P₁` interpolation:
`‖toL2L u - toL2L (p1Interp P hP u)‖ ≤ P.mesh ^ 2 * ‖secondWeakDeriv u‖`. -/
theorem norm_toL2L_sub_p1Interp_le (P : IntervalSubdivision a b) (hP : StrictMono P.pts)
    {u : IntervalEnergySpace H a b} (hu : u ∈ intervalH2Submodule H a b) :
    ‖toL2L u - toL2L (p1Interp P hP u)‖ ≤ P.mesh ^ 2 * ‖secondWeakDeriv u‖ := by
  refine (norm_toL2L_sub_p1Interp_le_div_sqrt_two P hP hu).trans ?_
  have h1 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hnn : 0 ≤ P.mesh ^ 2 * ‖secondWeakDeriv u‖ := by positivity
  calc (1 / Real.sqrt 2) * P.mesh ^ 2 * ‖secondWeakDeriv u‖
      = (1 / Real.sqrt 2) * (P.mesh ^ 2 * ‖secondWeakDeriv u‖) := by ring
    _ ≤ 1 * (P.mesh ^ 2 * ‖secondWeakDeriv u‖) := mul_le_mul_of_nonneg_right h1 hnn
    _ = P.mesh ^ 2 * ‖secondWeakDeriv u‖ := one_mul _

end H2Estimates

/-! ### 3. Aubin–Nitsche Duality and Optimal `L²` Projection Estimate -/

section AubinNitsche
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ} [Fact (a < b)]

/-- Backward Volterra primitive `ψ(t) = ∫ s in t..b, w(s)` of `w ∈ L²(a, b; H)`, constructed so
that `ψ' = -w`, `ψ(a) = ∫ s in a..b, w s`, and `ψ(b) = 0`. -/
def backwardVolterra (w : Lp H 2 (volume.restrict (Ioo a b))) : IntervalEnergySpace H a b :=
  volterraPrimitiveLIE (WithLp.toLp 2 (-w, ∫ s in a..b, w s))

/-- Unfolding identity for `backwardVolterra`. -/
theorem backwardVolterra_def (w : Lp H 2 (volume.restrict (Ioo a b))) :
    backwardVolterra w = volterraPrimitiveLIE (WithLp.toLp 2 (-w, ∫ s in a..b, w s)) := by rfl

/-- The weak derivative of `backwardVolterra w` is `-w`. -/
@[simp, grind =]
theorem weakDerivL_backwardVolterra (w : Lp H 2 (volume.restrict (Ioo a b))) :
    weakDerivL (backwardVolterra w) = -w := by
  rw [backwardVolterra_def, weakDerivL_volterraPrimitiveLIE]; rfl

/-- The left-endpoint value of `backwardVolterra w` is `∫ s in a..b, w s`. -/
@[simp, grind =]
theorem evalLeftL_backwardVolterra (w : Lp H 2 (volume.restrict (Ioo a b))) :
    evalLeftL (backwardVolterra w) = ∫ s in a..b, w s := by
  rw [backwardVolterra_def, evalLeftL_volterraPrimitiveLIE]; rfl

/-- The right-endpoint value of `backwardVolterra w` vanishes. -/
@[simp, grind =]
theorem evalRightL_backwardVolterra (w : Lp H 2 (volume.restrict (Ioo a b))) :
    evalRightL (backwardVolterra w) = 0 := by
  rw [backwardVolterra_def, evalRightL_volterraPrimitiveLIE]
  change (∫ s in a..b, w s) + ∫ s in a..b, (-w : Lp H 2 (volume.restrict (Ioo a b))) s = 0
  have hab : a ≤ b := (Fact.out : a < b).le
  have hae : ((-w : Lp H 2 (volume.restrict (Ioo a b))) : ℝ → H) =ᵐ[volume.restrict (Ioo a b)]
      fun s ↦ -(w s) := Lp.coeFn_neg w
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_neg, add_neg_cancel]

/-- Aubin–Nitsche adjoint solution `φ ∈ H²(a, b; H)` associated with `w ∈ L²(a, b; H)`,
characterized by `⟪φ, v⟫_ℝ = ⟪w, toL2L v⟫_ℝ` for all `v : IntervalEnergySpace H a b` and
`φ'' = -w`. -/
def aubinNitscheDual (w : Lp H 2 (volume.restrict (Ioo a b))) : IntervalEnergySpace H a b :=
  volterraPrimitiveLIE (WithLp.toLp 2 (toL2L (backwardVolterra w), evalLeftL (backwardVolterra w)))

/-- Unfolding identity for `aubinNitscheDual`. -/
theorem aubinNitscheDual_def (w : Lp H 2 (volume.restrict (Ioo a b))) :
    aubinNitscheDual w =
      volterraPrimitiveLIE
        (WithLp.toLp 2 (toL2L (backwardVolterra w), evalLeftL (backwardVolterra w))) := by rfl

/-- Regularity `aubinNitscheDual w ∈ intervalH2Submodule H a b`. -/
theorem aubinNitscheDual_mem_intervalH2Submodule (w : Lp H 2 (volume.restrict (Ioo a b))) :
    aubinNitscheDual w ∈ intervalH2Submodule H a b :=
  (volterraPrimitive_toL2L_mem_intervalH2Submodule (backwardVolterra w)
    (evalLeftL (backwardVolterra w))).1

/-- Second weak derivative identity `secondWeakDeriv (aubinNitscheDual w) = -w`. -/
@[simp, grind =]
theorem secondWeakDeriv_aubinNitscheDual (w : Lp H 2 (volume.restrict (Ioo a b))) :
    secondWeakDeriv (aubinNitscheDual w) = -w := by
  rw [aubinNitscheDual_def,
    (volterraPrimitive_toL2L_mem_intervalH2Submodule (backwardVolterra w)
      (evalLeftL (backwardVolterra w))).2,
    weakDerivL_backwardVolterra]

/-- Exact `H²` regularity bound `‖secondWeakDeriv (aubinNitscheDual w)‖ = ‖w‖`. -/
@[grind =]
theorem norm_secondWeakDeriv_aubinNitscheDual (w : Lp H 2 (volume.restrict (Ioo a b))) :
    ‖secondWeakDeriv (aubinNitscheDual w)‖ = ‖w‖ := by
  rw [secondWeakDeriv_aubinNitscheDual, norm_neg]

/-- Adjoint variational identity `⟪aubinNitscheDual w, v⟫_ℝ = ⟪w, toL2L v⟫_ℝ` for all
`v : IntervalEnergySpace H a b`. -/
theorem inner_aubinNitscheDual_left (w : Lp H 2 (volume.restrict (Ioo a b)))
    (v : IntervalEnergySpace H a b) :
    ⟪aubinNitscheDual w, v⟫_ℝ = ⟪w, toL2L v⟫_ℝ := by
  have hab : a ≤ b := (Fact.out : a < b).le
  rw [aubinNitscheDual_def, inner_volterraPrimitive_left, L2.inner_def]
  have hibp := integral_inner_weakDerivL_eq_sub (backwardVolterra w) v
  rw [evalRightL_backwardVolterra, inner_zero_left, zero_sub, weakDerivL_backwardVolterra] at hibp
  have hlhs : (∫ r in a..b, ⟪(-w : Lp H 2 (volume.restrict (Ioo a b))) r, toL2L v r⟫_ℝ) =
      -∫ r in Ioo a b, ⟪w r, toL2L v r⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    have hae : (fun r ↦ ⟪(-w : Lp H 2 (volume.restrict (Ioo a b))) r, toL2L v r⟫_ℝ) =ᵐ[
        volume.restrict (Ioo a b)] fun r ↦ -⟪w r, toL2L v r⟫_ℝ :=
      (Lp.coeFn_neg w).mono fun r hr ↦ by dsimp only; rw [hr, Pi.neg_apply, inner_neg_left]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_neg]
  rw [hlhs, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hibp
  linarith

/-- **Aubin–Nitsche `L²` Error Estimate.** For every strict subdivision `P` of `[a, b]` and every
`u ∈ intervalH2Submodule H a b`, the energy-orthogonal projection onto `p1Submodule P hP` satisfies
`‖toL2L u - toL2L ((p1Submodule P hP).starProjection u)‖ ≤ P.mesh ^ 2 * ‖secondWeakDeriv u‖`. -/
theorem norm_toL2L_sub_starProjection_p1Submodule_le (P : IntervalSubdivision a b)
    (hP : StrictMono P.pts) {u : IntervalEnergySpace H a b}
    (hu : u ∈ intervalH2Submodule H a b) :
    ‖toL2L u - toL2L ((p1Submodule P hP).starProjection u : IntervalEnergySpace H a b)‖ ≤
      P.mesh ^ 2 * ‖secondWeakDeriv u‖ := by
  let e : IntervalEnergySpace H a b := u - (p1Submodule P hP).starProjection u
  rw [show toL2L u - toL2L ((p1Submodule P hP).starProjection u) = toL2L e from
    (map_sub toL2L u _).symm]
  let φ : IntervalEnergySpace H a b := aubinNitscheDual (toL2L e)
  have hortho : ⟪(p1Submodule P hP).starProjection φ, e⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero u _ (Submodule.starProjection_apply_mem _ φ)
  have hsq : ‖toL2L e‖ ^ 2 ≤ P.mesh ^ 2 * ‖secondWeakDeriv u‖ * ‖toL2L e‖ := by
    calc ‖toL2L e‖ ^ 2 = ⟪toL2L e, toL2L e⟫_ℝ := (real_inner_self_eq_norm_sq (toL2L e)).symm
      _ = ⟪φ, e⟫_ℝ := (inner_aubinNitscheDual_left (toL2L e) e).symm
      _ = ⟪φ - (p1Submodule P hP).starProjection φ, e⟫_ℝ := by
            rw [inner_sub_left, hortho, sub_zero]
      _ ≤ ‖φ - (p1Submodule P hP).starProjection φ‖ * ‖e‖ := real_inner_le_norm _ _
      _ ≤ (P.mesh * ‖secondWeakDeriv φ‖) * (P.mesh * ‖secondWeakDeriv u‖) :=
            mul_le_mul (norm_sub_starProjection_p1Submodule_le P hP
              (aubinNitscheDual_mem_intervalH2Submodule (toL2L e)))
              (norm_sub_starProjection_p1Submodule_le P hP hu) (norm_nonneg _)
              (mul_nonneg P.mesh_nonneg (norm_nonneg _))
      _ = P.mesh ^ 2 * ‖secondWeakDeriv u‖ * ‖toL2L e‖ := by
            rw [norm_secondWeakDeriv_aubinNitscheDual]; ring
  rcases eq_or_lt_of_le (norm_nonneg (toL2L e)) with hz | hpos
  · rw [← hz]; positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos

end AubinNitsche

/-! ### 4. Strong Energy-Norm Convergence as Mesh Size Vanishes -/

section StrongConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ} [Fact (a < b)]

private lemma norm_sub_p1Interp_volterra_continuous_le {f : ℝ → H} (hf : Continuous f) (g : H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (P : IntervalSubdivision a b) (hP : StrictMono P.pts), P.mesh < δ →
      ‖volterraPrimitiveLIE (WithLp.toLp 2
          ((memLp_two_Ioo_of_continuousOn_Icc (a := a) (b := b) hf.continuousOn).toLp f, g)) -
        p1Interp P hP (volterraPrimitiveLIE (WithLp.toLp 2
          ((memLp_two_Ioo_of_continuousOn_Icc (a := a) (b := b) hf.continuousOn).toLp f, g)))‖ ≤
        Real.sqrt (b - a) * ε := by
  have hab : a < b := Fact.out
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨δ, hδ, fun P hP hmesh ↦ ?_⟩
  let fLp : Lp H 2 (volume.restrict (Ioo a b)) :=
    (memLp_two_Ioo_of_continuousOn_Icc (a := a) (b := b) hf.continuousOn).toLp f
  let v : IntervalEnergySpace H a b := volterraPrimitiveLIE (WithLp.toLp 2 (fLp, g))
  have hv_ae : (weakDerivL v : ℝ → H) =ᵐ[volume.restrict (Ioo a b)] f := by
    rw [weakDerivL_volterraPrimitiveLIE]
    exact (memLp_two_Ioo_of_continuousOn_Icc (a := a) (b := b) hf.continuousOn).coeFn_toLp
  change ‖v - p1Interp P hP v‖ ≤ Real.sqrt (b - a) * ε
  rw [norm_sub_p1Interp_eq]
  have hsq : ‖weakDerivL v - weakDerivL (p1Interp P hP v)‖ ^ 2 ≤ (Real.sqrt (b - a) * ε) ^ 2 := by
    have hae : (fun t ↦ ‖(weakDerivL v - weakDerivL (p1Interp P hP v)) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo a b)]
        fun t ↦ ‖weakDerivL v t - weakDerivL (p1Interp P hP v) t‖ ^ 2 :=
      (Lp.coeFn_sub (weakDerivL v) (weakDerivL (p1Interp P hP v))).mono fun t ht ↦ by
        dsimp only; rw [ht, Pi.sub_apply]
    have hint_diff : IntegrableOn (fun t ↦ ‖weakDerivL v t - weakDerivL (p1Interp P hP v) t‖ ^ 2)
        (Ioo a b) :=
      ((Lp.memLp (weakDerivL v - weakDerivL (p1Interp P hP v))).integrable_norm_pow
        two_ne_zero).congr hae
    rw [← Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.integral_congr_ae hae,
      setIntegral_Ioo_eq_sum_cells P hint_diff]
    have hcell : ∀ i : Fin P.n,
        ∫ t in Ioo (P.pts i.castSucc) (P.pts i.succ),
            ‖weakDerivL v t - weakDerivL (p1Interp P hP v) t‖ ^ 2 ≤
          (P.pts i.succ - P.pts i.castSucc) * ε ^ 2 := by
      intro i
      let t₀ := P.pts i.castSucc
      let t₁ := P.pts i.succ
      have hlt : t₀ < t₁ := hP (Fin.castSucc_lt_succ (i := i))
      have hsub : Ioo t₀ t₁ ⊆ Ioo a b := cellIoo_subset_Ioo P i
      have hf_cell : (weakDerivL v : ℝ → H) =ᵐ[volume.restrict (Ioo t₀ t₁)] f :=
        ae_restrict_of_ae_restrict_of_subset hsub hv_ae
      have hc_eq : (t₁ - t₀)⁻¹ • ∫ s in t₀..t₁, weakDerivL v s =
          (t₁ - t₀)⁻¹ • ∫ s in Ioo t₀ t₁, f s := by
        rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_congr_ae hf_cell]
      have hae_cell : (fun t ↦ ‖weakDerivL v t - weakDerivL (p1Interp P hP v) t‖ ^ 2) =ᵐ[
          volume.restrict (Ioo t₀ t₁)]
          fun t ↦ ‖f t - (t₁ - t₀)⁻¹ • ∫ s in Ioo t₀ t₁, f s‖ ^ 2 := by
        filter_upwards [hf_cell, weakDerivL_p1Interp_ae_eq_cellAvg P hP v i] with t ht1 ht2
        rw [ht1, ht2, hc_eq]
      rw [MeasureTheory.integral_congr_ae hae_cell]
      refine setIntegral_sub_cellAvg_sq_le hlt hf.continuousOn fun t ht s hs ↦ ?_
      have hts : dist t s < δ := by
        rw [Real.dist_eq, abs_lt]
        have hdm : t₁ - t₀ < δ := (P.sub_le_mesh i).trans_lt hmesh
        constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      have hdlt := hdist t (Ioo_subset_Icc_self (hsub ht)) s (Ioo_subset_Icc_self (hsub hs)) hts
      rw [dist_eq_norm] at hdlt; exact hdlt.le
    calc ∑ i : Fin P.n, ∫ t in Ioo (P.pts i.castSucc) (P.pts i.succ),
            ‖weakDerivL v t - weakDerivL (p1Interp P hP v) t‖ ^ 2
        ≤ ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) * ε ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcell i
      _ = (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) * ε ^ 2 := (Finset.sum_mul ..).symm
      _ = (b - a) * ε ^ 2 := by
          have ht : ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) = b - a :=
            Order.sum_sub_apply_of_endpoints (fun x : ℝ ↦ x) P.pts_zero P.pts_last
          rw [ht]
      _ = (Real.sqrt (b - a) * ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab.le)]
  have hpos : 0 ≤ Real.sqrt (b - a) * ε := mul_nonneg (Real.sqrt_nonneg _) hε.le
  nlinarith [norm_nonneg (weakDerivL v - weakDerivL (p1Interp P hP v))]

/-- **Strong Energy-Norm Convergence of Nodal `P₁` Interpolation.** Whenever a family of strict
subdivisions `P : ι → IntervalSubdivision a b` has vanishing mesh `(P i).mesh → 0` along a filter
`l`, `u - p1Interp (P i) (hP i) u → 0` in `IntervalEnergySpace H a b` for every `u`. -/
theorem tendsto_sub_p1Interp {ι : Type*} {l : Filter ι} (P : ι → IntervalSubdivision a b)
    (hP : ∀ i, StrictMono (P i).pts) (hmesh : Tendsto (fun i ↦ (P i).mesh) l (𝓝 0))
    (u : IntervalEnergySpace H a b) :
    Tendsto (fun i ↦ u - p1Interp (P i) (hP i) u) l (𝓝 0) := by
  have hab : a < b := Fact.out
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη_pos : 0 < ε / 4 := by linarith
  have hη_ne : ENNReal.ofReal (ε / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨f, _, hfe, hf_cont, _⟩ :=
    (Lp.memLp (weakDerivL u)).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num) hη_ne
  let fLp : Lp H 2 (volume.restrict (Ioo a b)) :=
    (memLp_two_Ioo_of_continuousOn_Icc (a := a) (b := b) hf_cont.continuousOn).toLp f
  let v : IntervalEnergySpace H a b := volterraPrimitiveLIE (WithLp.toLp 2 (fLp, evalLeftL u))
  have hdist_wd : ‖weakDerivL (u - v)‖ ≤ ε / 4 := by
    rw [map_sub, weakDerivL_volterraPrimitiveLIE]
    change ‖weakDerivL u - fLp‖ ≤ ε / 4
    rw [Lp.norm_def]
    have hae : ((weakDerivL u - fLp : Lp H 2 (volume.restrict (Ioo a b))) : ℝ → H) =ᵐ[
        volume.restrict (Ioo a b)] (weakDerivL u : ℝ → H) - f := by
      filter_upwards [Lp.coeFn_sub (weakDerivL u) fLp,
        (memLp_two_Ioo_of_continuousOn_Icc (a := a) (b := b) hf_cont.continuousOn).coeFn_toLp]
        with t ht1 ht2
      rw [ht1, Pi.sub_apply, Pi.sub_apply, ht2]
    rw [eLpNorm_congr_ae hae]
    calc (eLpNorm ((weakDerivL u : ℝ → H) - f) 2 (volume.restrict (Ioo a b))).toReal
        ≤ (ENNReal.ofReal (ε / 4)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfe
      _ = ε / 4 := ENNReal.toReal_ofReal hη_pos.le
  have hε₂ : 0 < ε / (3 * Real.sqrt (b - a)) := by positivity
  obtain ⟨δ, hδ, hv_err⟩ :=
    norm_sub_p1Interp_volterra_continuous_le (a := a) (b := b) hf_cont (evalLeftL u) hε₂
  filter_upwards [hmesh.eventually (Iio_mem_nhds hδ)] with i hi
  rw [dist_zero_right]
  have hsplit : u - p1Interp (P i) (hP i) u =
      ((u - v) - p1Interp (P i) (hP i) (u - v)) + (v - p1Interp (P i) (hP i) v) := by
    rw [map_sub]; abel
  have h1 : ‖(u - v) - p1Interp (P i) (hP i) (u - v)‖ ≤ 2 * (ε / 4) :=
    (norm_sub_p1Interp_le_two_mul_weakDerivL (P i) (hP i) (u - v)).trans
      (mul_le_mul_of_nonneg_left hdist_wd (by norm_num))
  have h2 : ‖v - p1Interp (P i) (hP i) v‖ ≤ ε / 3 := by
    refine (hv_err (P i) (hP i) hi).trans_eq ?_
    have hsq : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    field_simp [hsq]
  calc ‖u - p1Interp (P i) (hP i) u‖
      = ‖((u - v) - p1Interp (P i) (hP i) (u - v)) + (v - p1Interp (P i) (hP i) v)‖ := by
          rw [hsplit]
    _ ≤ ‖(u - v) - p1Interp (P i) (hP i) (u - v)‖ + ‖v - p1Interp (P i) (hP i) v‖ :=
          norm_add_le _ _
    _ ≤ 2 * (ε / 4) + ε / 3 := add_le_add h1 h2
    _ < ε := by linarith

/-- **Strong Energy-Norm Convergence of the `P₁` Energy-Orthogonal Projection.** Whenever
`(P i).mesh → 0` along a filter `l`, `u - (p1Submodule (P i) (hP i)).starProjection u → 0` in
`IntervalEnergySpace H a b` for every `u`. -/
theorem tendsto_sub_starProjection_p1Submodule {ι : Type*} {l : Filter ι}
    (P : ι → IntervalSubdivision a b) (hP : ∀ i, StrictMono (P i).pts)
    (hmesh : Tendsto (fun i ↦ (P i).mesh) l (𝓝 0)) (u : IntervalEnergySpace H a b) :
    Tendsto (fun i ↦
      u - ((p1Submodule (P i) (hP i)).starProjection u : IntervalEnergySpace H a b)) l (𝓝 0) := by
  have hnorm : Tendsto (fun i ↦ ‖u - p1Interp (P i) (hP i) u‖) l (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_sub_p1Interp P hP hmesh u).norm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ norm_sub_starProjection_le_of_mem (p1Submodule (P i) (hP i)) u
      (p1Interp_mem_p1Submodule (P i) (hP i) u))
    hnorm

/-- Specialization of `tendsto_sub_starProjection_p1Submodule` to the uniform `(k + 1)`-cell
subdivisions of `[a, b]`. -/
theorem tendsto_sub_starProjection_p1Submodule_uniform (u : IntervalEnergySpace H a b) :
    Tendsto (fun k : ℕ ↦
      let P := IntervalSubdivision.uniform (Fact.out : a < b).le (k + 1) (Nat.succ_pos k)
      let hP := IntervalSubdivision.strictMono_uniform (Fact.out : a < b) (k + 1) (Nat.succ_pos k)
      u - ((p1Submodule P hP).starProjection u : IntervalEnergySpace H a b)) atTop (𝓝 0) :=
  tendsto_sub_starProjection_p1Submodule
    (fun k : ℕ ↦ IntervalSubdivision.uniform (Fact.out : a < b).le (k + 1) (Nat.succ_pos k))
    (fun k : ℕ ↦ IntervalSubdivision.strictMono_uniform (Fact.out : a < b) (k + 1) (Nat.succ_pos k))
    (IntervalSubdivision.tendsto_mesh_uniform (Fact.out : a < b).le) u

end StrongConvergence

/-! ### 5. Non-Degenerate Unit-Interval Quadratic Witness -/

section UnitQuadraticWitness

/-- `Fact ((0 : ℝ) < 1)` local instance for unit-interval `P₁` witnesses. -/
local instance instFactZeroLtOneReal_intervalEnergyP1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Unit-interval quadratic trajectory `u(t) = t ^ 2` in `IntervalEnergySpace ℝ 0 1`. -/
def unitQuadraticEnergyWitness : IntervalEnergySpace ℝ 0 1 :=
  ofContDiffOn (f := fun t : ℝ ↦ t ^ 2) (contDiff_id.pow 2).contDiffOn

/-- Pointwise trace formula `evalAtL t unitQuadraticEnergyWitness = t ^ 2` on `[0, 1]`. -/
@[simp, grind =]
theorem evalAtL_unitQuadraticEnergyWitness (t : Icc (0 : ℝ) 1) :
    evalAtL t unitQuadraticEnergyWitness = (t : ℝ) ^ 2 :=
  evalAtL_ofContDiffOn _ t

/-- `unitQuadraticEnergyWitness` belongs to `intervalH2Submodule ℝ 0 1` with constant second weak
derivative `2` almost everywhere on `(0, 1)` and
`‖secondWeakDeriv unitQuadraticEnergyWitness‖ = 2`. -/
theorem unitQuadraticEnergyWitness_mem_intervalH2Submodule :
    unitQuadraticEnergyWitness ∈ intervalH2Submodule ℝ 0 1 ∧
      (secondWeakDeriv unitQuadraticEnergyWitness : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun _ ↦ (2 : ℝ)) ∧
      ‖secondWeakDeriv unitQuadraticEnergyWitness‖ = 2 := by
  let u₁ : IntervalEnergySpace ℝ 0 1 :=
    ofContDiffOn (f := fun t : ℝ ↦ 2 * t) (contDiff_const.mul contDiff_id).contDiffOn
  have hwd_u : weakDerivL unitQuadraticEnergyWitness = toL2L u₁ := by
    apply Lp.ext
    have h1 := weakDerivL_ofContDiffOn_ae_eq (f := fun t : ℝ ↦ t ^ 2)
      ((contDiff_id.pow 2).contDiffOn (s := Icc (0 : ℝ) 1))
    have h2 := toL2L_ae_eq_toContinuousMapL u₁
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 hmem
    have hderiv : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t :=
      ((hasDerivAt_id t).pow 2).deriv.trans (by norm_num)
    have hu1_t : evalAtL ⟨t, Ioo_subset_Icc_self hmem⟩ u₁ = 2 * t :=
      evalAtL_ofContDiffOn (f := fun s : ℝ ↦ 2 * s) (contDiff_const.mul contDiff_id).contDiffOn _
    rw [unitQuadraticEnergyWitness, ht1, hderiv, ht2,
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem), ← evalAtL_eq_toContinuousMapL_apply,
      hu1_t]
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (weakDerivL unitQuadraticEnergyWitness) (weakDerivL u₁) 1 := by
    rw [hwd_u]; exact hasWeakLineDerivOn_toL2L u₁
  have hmem : unitQuadraticEnergyWitness ∈ intervalH2Submodule ℝ 0 1 :=
    mem_intervalH2Submodule.mpr ⟨weakDerivL u₁, hw⟩
  have hsec_eq : secondWeakDeriv unitQuadraticEnergyWitness = weakDerivL u₁ :=
    (secondWeakDeriv_eq_iff hmem (weakDerivL u₁)).mpr hw
  have hsec_ae : (secondWeakDeriv unitQuadraticEnergyWitness : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (2 : ℝ) := by
    rw [hsec_eq]
    filter_upwards [weakDerivL_ofContDiffOn_ae_eq (f := fun t : ℝ ↦ 2 * t)
      ((contDiff_const.mul contDiff_id).contDiffOn (s := Icc (0 : ℝ) 1))] with t ht
    rw [ht]; exact ((hasDerivAt_id t).const_mul (2 : ℝ)).deriv.trans (by norm_num)
  have hnorm : ‖secondWeakDeriv unitQuadraticEnergyWitness‖ = 2 := by
    have hsq : ‖secondWeakDeriv unitQuadraticEnergyWitness‖ ^ 2 = 4 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae2 : (fun t ↦ ‖secondWeakDeriv unitQuadraticEnergyWitness t‖ ^ 2) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (4 : ℝ) :=
        hsec_ae.mono fun t ht ↦ by dsimp only; rw [ht]; norm_num
      rw [MeasureTheory.integral_congr_ae hae2, setIntegral_const,
        Real.volume_real_Ioo_of_le zero_le_one]; norm_num
    nlinarith [norm_nonneg (secondWeakDeriv unitQuadraticEnergyWitness)]
  exact ⟨hmem, hsec_ae, hnorm⟩

/-- `unitQuadraticEnergyWitness` does not lie in the `2`-cell uniform `P₁` subspace of `[0, 1]`. -/
theorem unitQuadraticEnergyWitness_notMem_p1Submodule_two :
    let P := IntervalSubdivision.uniform (zero_le_one : (0 : ℝ) ≤ 1) 2 (by norm_num)
    let hP := IntervalSubdivision.strictMono_uniform (zero_lt_one : (0 : ℝ) < 1) 2 (by norm_num)
    unitQuadraticEnergyWitness ∉ p1Submodule P hP := by
  intro P hP hmem
  have hfix : p1Interp P hP unitQuadraticEnergyWitness = unitQuadraticEnergyWitness :=
    p1Interp_eq_self_of_mem P hP hmem
  have hquarter : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have heval := congrArg (evalAtL ⟨1 / 4, hquarter⟩) hfix
  rw [evalAtL_eq_toContinuousMapL_apply, toContinuousMapL_p1Interp_apply,
    evalAtL_unitQuadraticEnergyWitness] at heval
  let i0 : Fin P.n := ⟨0, P.hn⟩
  have h0 : P.pts i0.castSucc = 0 := by simp [P, i0]
  have h1 : P.pts i0.succ = 1 / 2 := by
    change (0 : ℝ) + ((1 : ℕ) : ℝ) * ((1 - 0) / (2 : ℝ)) = 1 / 2
    norm_num
  have hcell : (1 / 4 : ℝ) ∈ Icc (P.pts i0.castSucc) (P.pts i0.succ) := by
    rw [h0, h1]; norm_num
  rw [P.piecewiseLinear_eq_lineMap _ i0 hcell, h0, h1] at heval
  have hp0 : toContinuousMapL unitQuadraticEnergyWitness (projIcc 0 1 zero_le_one 0) = 0 := by
    rw [projIcc_of_mem zero_le_one (by norm_num : (0 : ℝ) ∈ Icc 0 1),
      ← evalAtL_eq_toContinuousMapL_apply, evalAtL_unitQuadraticEnergyWitness]; norm_num
  have hp1 : toContinuousMapL unitQuadraticEnergyWitness (projIcc 0 1 zero_le_one (1 / 2)) =
      1 / 4 := by
    rw [projIcc_of_mem zero_le_one (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1),
      ← evalAtL_eq_toContinuousMapL_apply, evalAtL_unitQuadraticEnergyWitness]; norm_num
  rw [hp0, hp1, AffineMap.lineMap_apply_module'] at heval
  norm_num at heval

/-- Quantitative `H¹` and Aubin–Nitsche `L²` projection error bounds with strictly positive
residual error for `unitQuadraticEnergyWitness` on the `2`-cell uniform mesh (`h = 1 / 2`). -/
theorem unitQuadraticEnergyWitness_p1_error_bounds :
    let P := IntervalSubdivision.uniform (zero_le_one : (0 : ℝ) ≤ 1) 2 (by norm_num)
    let hP := IntervalSubdivision.strictMono_uniform (zero_lt_one : (0 : ℝ) < 1) 2 (by norm_num)
    let u := unitQuadraticEnergyWitness
    0 < ‖u - ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1)‖ ∧
      ‖u - ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1)‖ ≤ 1 ∧
      0 < ‖toL2L u - toL2L ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1)‖ ∧
      ‖toL2L u - toL2L ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1)‖ ≤
        1 / 2 := by
  intro P hP u
  obtain ⟨hu_h2, _, hsec_norm⟩ := unitQuadraticEnergyWitness_mem_intervalH2Submodule
  have hnotmem : u ∉ p1Submodule P hP := unitQuadraticEnergyWitness_notMem_p1Submodule_two
  have hne : u - ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1) ≠ 0 := by
    intro hzero
    exact hnotmem (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hzero).symm)
  have hmesh : P.mesh = 1 / 2 := by simp [P]
  have hh1 : ‖u - ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1)‖ ≤ 1 := by
    have h := norm_sub_starProjection_p1Submodule_le P hP hu_h2
    rw [hmesh, hsec_norm] at h; linarith
  have hl2_ne : toL2L u -
      toL2L ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1) ≠ 0 := fun hzero ↦
    hne (sub_eq_zero.mpr (toL2L_injective (sub_eq_zero.mp hzero)))
  have hl2 : ‖toL2L u -
      toL2L ((p1Submodule P hP).starProjection u : IntervalEnergySpace ℝ 0 1)‖ ≤ 1 / 2 := by
    have h := norm_toL2L_sub_starProjection_p1Submodule_le P hP hu_h2
    rw [hmesh, hsec_norm] at h; norm_num at h; exact h
  exact ⟨norm_pos_iff.mpr hne, hh1, norm_pos_iff.mpr hl2_ne, hl2⟩

end UnitQuadraticWitness

end FiniteElement.IntervalEnergySpace
