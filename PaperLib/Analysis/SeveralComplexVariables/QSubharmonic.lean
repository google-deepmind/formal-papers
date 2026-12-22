module

public import PaperLib.Analysis.Convolution.BoundaryHolder
public import PaperLib.Analysis.Convolution.HolderMollifier
public import PaperLib.Analysis.Matrix.KyFanSum
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Continuous $q$-Subharmonic Functions on Complex Inner Product Spaces

This module develops the theory of continuous $q$-subharmonic functions on open and general
subsets of finite-dimensional complex inner product spaces `V` (Sibony 1987, *Duke Math. J.* 55;
Fu–Straube 2001; Ahn–Dieu 2009, *Osaka J. Math.* 46; Straube 2010), together with their $C^2$
Levi-form and Ky Fan smallest-eigenvalue-sum characterizations, maximum and gluing principles,
and smooth radial mollification.

## Main declarations

* `Complex.IsQSubharmonicOn`, `Complex.isQSubharmonicOn_def`, `Complex.isQSubharmonicOn_iff`,
  `Complex.IsQSubharmonicOn.continuousOn`, `Complex.IsQSubharmonicOn.subharmonicOn_affine`:
  definition and unfolding API for continuous $q$-subharmonic functions on subsets of `V`.
* `Complex.IsQSubharmonicOn.mono`, `Complex.IsQSubharmonicOn.congr`,
  `Complex.isQSubharmonicOn_const`, `Complex.isQSubharmonicOn_of_locally`,
  `Complex.IsQSubharmonicOn.max`, `Complex.IsQSubharmonicOn.add`,
  `Complex.IsQSubharmonicOn.const_smul`, `Complex.IsQSubharmonicOn.gluing`:
  restriction, local character, cone and pointwise-maximum stability, and open-cover gluing.
* `Complex.leviFormMatrix`, `Complex.leviFormMatrix_def`, `Complex.leviFormMatrix_apply`,
  `Complex.isHermitian_leviFormMatrix`, `Complex.re_inner_toEuclideanLin_leviFormMatrix_apply`:
  the Hermitian $n \times n$ Levi matrix on `EuclideanSpace ℂ (Fin n)` and its Rayleigh pairing.
* `Complex.isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg`,
  `Complex.isQSubharmonicOn_iff_sumSmallestEigenvalues_nonneg`:
  $C^2$ characterization via nonnegative traces of the Levi form on orthonormal $q$-frames and
  nonnegativity of the Ky Fan sum of the $q$ smallest Levi eigenvalues.
* `Complex.isQSubharmonicOn_radialMollification`,
  `Complex.isQSubharmonicOn_of_isPlurisubharmonicOn`, `Complex.isQSubharmonicOn_norm_sq_smul_add`:
  preservation under smooth radial mollification on `Metric.shrunkDomain U δ`, implication from
  continuous plurisubharmonicity, and shifted quadratic norms.
* `Complex.isQSubharmonicOn_norm_sq_fin_two`: explicit witness on `EuclideanSpace ℂ (Fin 2)`.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Laplacian Matrix

namespace Complex

/-! ### Real Subharmonic Ball-Average Helpers -/

section RealSubharmonicHelpers

private lemma integral_toSphere_eq_of_harmonicOnNhd_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : E → ℝ} {c : E} {s : ℝ} (hs : 0 < s)
    (hH : HarmonicOnNhd H (ball c s)) (hHc : ContinuousOn H (closedBall c s)) :
    ∫ θ : sphere (0 : E) 1, H (c + s • (θ : E)) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ * H c := by
  have hlim : Tendsto
      (fun t : ℝ ↦ ∫ θ : sphere (0 : E) 1, H (c + t • (θ : E)) ∂(volume : Measure E).toSphere)
      (𝓝[<] s)
      (𝓝 (∫ θ : sphere (0 : E) 1, H (c + s • (θ : E)) ∂(volume : Measure E).toSphere)) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall c s).exists_bound_of_continuousOn hHc
    refine tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure E).toSphere)
      (fun _ ↦ max M 0) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hs] with t ht
      refine Continuous.aestronglyMeasurable ?_
      exact hHc.comp_continuous
        (continuous_const.add (continuous_const.smul continuous_subtypeVal))
        fun θ ↦ mem_closedBall.mpr (by
          rw [dist_self_add_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2.le)
    · filter_upwards [Ioo_mem_nhdsLT hs] with t ht
      refine Eventually.of_forall fun θ ↦ ?_
      have hmem : c + t • (θ : E) ∈ closedBall c s := mem_closedBall.mpr (by
        rw [dist_self_add_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2.le)
      exact (hM _ hmem).trans (le_max_left M 0)
    · exact integrable_const _
    · refine Eventually.of_forall fun θ ↦ ?_
      have hcont : ContinuousWithinAt (fun t : ℝ ↦ H (c + t • (θ : E))) (Icc 0 s) s :=
        ContinuousWithinAt.comp
          (hHc (c + s • (θ : E)) (mem_closedBall.mpr (by
            rw [dist_self_add_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg hs.le])))
          (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
          fun t ht ↦ mem_closedBall.mpr (by
            rw [dist_self_add_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg ht.1]
            exact ht.2)
      exact hcont.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hs))
  have hconst : (fun t : ℝ ↦ ∫ θ : sphere (0 : E) 1, H (c + t • (θ : E))
      ∂(volume : Measure E).toSphere) =ᶠ[𝓝[<] s]
      fun _ ↦ (volume : Measure E).toSphere.real univ * H c := by
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht
    simpa [smul_eq_mul] using
      (hH.mono (closedBall_subset_ball ht.2)).integral_toSphere_eq (μ := volume) ht.1.le
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hconst))

private lemma subharmonicOn_le_setAverage_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u : E → ℝ} {U : Set E} (hu : TauCeti.SubharmonicOn u U)
    {c : E} {r : ℝ} (hr : 0 < r) (hcr : closedBall c r ⊆ U) :
    u c ≤ ⨍ y in ball c r, u y := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · have heq : Set.EqOn u (fun _ ↦ u c) (ball c r) := fun y _ ↦ congrArg u (Subsingleton.elim y c)
    rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ heq),
      setAverage_const (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne]
  · have hsphere : ∀ s ∈ Ioo 0 r,
        (volume : Measure E).toSphere.real univ * u c ≤
          ∫ θ : sphere (0 : E) 1, u (c + s • (θ : E)) ∂(volume : Measure E).toSphere := by
      intro s hs
      have hcs : closedBall c s ⊆ U := (closedBall_subset_closedBall hs.2.le).trans hcr
      obtain ⟨H, hH, hHc, hH_sph⟩ :=
        TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
          ((hu.continuousOn.mono hcs).mono sphere_subset_closedBall)
      have hucH : u c ≤ H c :=
        (hu.mono (ball_subset_closedBall.trans hcs)).le_of_le_sphere
          (hu.continuousOn.mono hcs) hH hHc (fun x hx ↦ (hH_sph hx).ge) c
          (mem_closedBall_self hs.1.le)
      have hsph_eq : ∫ θ : sphere (0 : E) 1, H (c + s • (θ : E)) ∂(volume : Measure E).toSphere =
          ∫ θ : sphere (0 : E) 1, u (c + s • (θ : E)) ∂(volume : Measure E).toSphere := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ hH_sph ?_)
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ,
          mul_one, Real.norm_of_nonneg hs.1.le]
      rw [← hsph_eq, integral_toSphere_eq_of_harmonicOnNhd_ball hs.1 hH hHc]
      exact mul_le_mul_of_nonneg_left hucH measureReal_nonneg
    have hshift : ∫ y in ball c r, u y = ∫ x in ball (0 : E) r, u (c + x) := by
      have h0 := TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (μ := volume) u c r
      simpa [add_comm] using h0
    have hcont_c : ContinuousOn (fun x : E ↦ u (c + x)) (closedBall (0 : E) r) :=
      (hu.continuousOn.mono hcr).comp (continuous_const.add continuous_id).continuousOn
        fun x hx ↦ by simpa [dist_eq_norm] using hx
    have hpol := TauCeti.setIntegral_ball_zero_eq_integral_Ioo (μ := volume)
      (hcont_c.integrableOn_compact (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall)
    have hint_s : IntegrableOn
        (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) * ((volume : Measure E).toSphere.real univ * u c))
        (Ioo 0 r) volume :=
      (((continuous_id.pow (Module.finrank ℝ E - 1)).mul
        continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hint_u : IntegrableOn
        (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1, u (c + s • (θ : E)) ∂(volume : Measure E).toSphere)
        (Ioo 0 r) volume := by
      have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) *
          ∫ θ : sphere (0 : E) 1, u (c + s • (θ : E)) ∂(volume : Measure E).toSphere) (Icc 0 r) :=
        (continuousOn_pow _).mul hcont_c.integral_toSphere_smul
      simpa only [smul_eq_mul] using hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmono :
        (∫ s in Ioo 0 r, s ^ (Module.finrank ℝ E - 1) *
            ((volume : Measure E).toSphere.real univ * u c)) ≤
          ∫ s in Ioo 0 r, s ^ (Module.finrank ℝ E - 1) •
            ∫ θ : sphere (0 : E) 1, u (c + s • (θ : E)) ∂(volume : Measure E).toSphere := by
      refine setIntegral_mono_on hint_s hint_u measurableSet_Ioo fun s hs ↦ ?_
      rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hsphere s hs) (pow_nonneg hs.1.le _)
    have hvol_eq : (∫ s in Ioo 0 r, s ^ (Module.finrank ℝ E - 1) *
          ((volume : Measure E).toSphere.real univ * u c)) =
        volume.real (ball c r) * u c := by
      rw [integral_mul_const, ← mul_assoc, TauCeti.integral_Ioo_pow_mul_toSphere_real_univ,
        Measure.addHaar_real_ball_center, Measure.real_def, Measure.real_def]
      simp [Measure.addHaar_ball_center]
    have hpos : 0 < volume.real (ball c r) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm, hshift, hpol]
    linarith

private lemma subharmonicOn_add_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u v : E → ℝ} {U : Set E} (hu : TauCeti.SubharmonicOn u U) (hv : TauCeti.SubharmonicOn v U)
    (hU : IsOpen U) : TauCeti.SubharmonicOn (fun x ↦ u x + v x) U := by
  refine ⟨hu.continuousOn.add hv.continuousOn, fun x hx ↦ ?_⟩
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hRU
  have hint : ∀ f : E → ℝ, ContinuousOn f U → IntegrableOn f (ball x r) := fun f hf ↦
    ((hf.mono hrU).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  change u x + v x ≤ ⨍ y in ball x r, (u + v) y
  rw [setAverage_add (hint u hu.continuousOn) (hint v hv.continuousOn)]
  exact add_le_add (subharmonicOn_le_setAverage_ball hu hr.1 hrU)
    (subharmonicOn_le_setAverage_ball hv hr.1 hrU)

end RealSubharmonicHelpers

/-! ### 1. Continuous $q$-Subharmonic Functions on Open Sets -/

section OpenSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A real-valued function `u : V → ℝ` is **continuous $q$-subharmonic** on a set `U ⊆ V` if `u` is
continuous on `U` and, for every base point `z₀ ∈ V` and every $q$-dimensional complex linear
subspace `L ≤ V`, the affine restriction `w ↦ u (z₀ + w.1)` is subharmonic in the real sense
(`TauCeti.SubharmonicOn`) on `{w : L | z₀ + w.1 ∈ U}`. -/
def IsQSubharmonicOn (q : ℕ) (u : V → ℝ) (U : Set V) : Prop :=
  ContinuousOn u U ∧
    ∀ (z₀ : V) (L : Submodule ℂ V), Module.finrank ℂ L = q →
      @TauCeti.SubharmonicOn L _ (InnerProductSpace.rclikeToReal ℂ L) _ _ _
        (fun w : L ↦ u (z₀ + w.val)) {w : L | z₀ + w.val ∈ U}

/-- Definitional unfolding of `Complex.IsQSubharmonicOn`. -/
theorem isQSubharmonicOn_def (q : ℕ) (u : V → ℝ) (U : Set V) :
    IsQSubharmonicOn q u U =
      (ContinuousOn u U ∧
        ∀ (z₀ : V) (L : Submodule ℂ V), Module.finrank ℂ L = q →
          @TauCeti.SubharmonicOn L _ (InnerProductSpace.rclikeToReal ℂ L) _ _ _
            (fun w : L ↦ u (z₀ + w.val)) {w : L | z₀ + w.val ∈ U}) :=
  rfl

/-- Logical equivalence unfolding `Complex.IsQSubharmonicOn`. -/
theorem isQSubharmonicOn_iff {q : ℕ} {u : V → ℝ} {U : Set V} :
    IsQSubharmonicOn q u U ↔
      ContinuousOn u U ∧
        ∀ (z₀ : V) (L : Submodule ℂ V), Module.finrank ℂ L = q →
          @TauCeti.SubharmonicOn L _ (InnerProductSpace.rclikeToReal ℂ L) _ _ _
            (fun w : L ↦ u (z₀ + w.val)) {w : L | z₀ + w.val ∈ U} :=
  Iff.rfl

/-- A continuous $q$-subharmonic function on `U` is continuous on `U`. -/
theorem IsQSubharmonicOn.continuousOn {q : ℕ} {u : V → ℝ} {U : Set V}
    (hu : IsQSubharmonicOn q u U) : ContinuousOn u U :=
  hu.1

/-- Restriction of a continuous $q$-subharmonic function to any $q$-dimensional complex affine
slice `z₀ + L` is subharmonic in the real sense. -/
theorem IsQSubharmonicOn.subharmonicOn_affine {q : ℕ} {u : V → ℝ} {U : Set V}
    (hu : IsQSubharmonicOn q u U) (z₀ : V) {L : Submodule ℂ V} (hL : Module.finrank ℂ L = q) :
    @TauCeti.SubharmonicOn L _ (InnerProductSpace.rclikeToReal ℂ L) _ _ _
      (fun w : L ↦ u (z₀ + w.val)) {w : L | z₀ + w.val ∈ U} :=
  hu.2 z₀ L hL

/-- Continuous $q$-subharmonicity is hereditary under subsets. -/
theorem IsQSubharmonicOn.mono {q : ℕ} {u : V → ℝ} {U U' : Set V}
    (hu : IsQSubharmonicOn q u U) (hsub : U' ⊆ U) : IsQSubharmonicOn q u U' := by
  refine ⟨hu.1.mono hsub, fun z₀ L hL ↦ ?_⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  exact (hu.2 z₀ L hL).mono fun _ hw ↦ hsub hw

/-- On an open set `U`, a function agreeing with a continuous $q$-subharmonic function on `U` is
continuous $q$-subharmonic on `U`. -/
theorem IsQSubharmonicOn.congr {q : ℕ} {u v : V → ℝ} {U : Set V}
    (hu : IsQSubharmonicOn q u U) (hU : IsOpen U) (h : Set.EqOn v u U) :
    IsQSubharmonicOn q v U := by
  refine ⟨hu.1.congr h, fun z₀ L hL ↦ ?_⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  have hopen : IsOpen {w : L | z₀ + w.val ∈ U} :=
    hU.preimage (continuous_const.add continuous_subtypeVal)
  exact (hu.2 z₀ L hL).congr hopen fun _ hw ↦ h hw

/-- Every real constant function is continuous $q$-subharmonic on any set `U`. -/
theorem isQSubharmonicOn_const (q : ℕ) (c : ℝ) (U : Set V) :
    IsQSubharmonicOn q (fun _ : V ↦ c) U :=
  ⟨continuousOn_const, fun _ L _ ↦ by
    let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
    exact ((InnerProductSpace.harmonicOnNhd_const (E := L) c).subharmonicOn).mono (subset_univ _)⟩

/-- Continuous $q$-subharmonicity is a local property. -/
theorem isQSubharmonicOn_of_locally {q : ℕ} {u : V → ℝ} {U : Set V}
    (h : ∀ z ∈ U, ∃ W, IsOpen W ∧ z ∈ W ∧ IsQSubharmonicOn q u (U ∩ W)) :
    IsQSubharmonicOn q u U := by
  refine ⟨continuousOn_of_locally_continuousOn fun z hz ↦ ?_, fun z₀ L hL ↦ ?_⟩
  · obtain ⟨W, hW, hzW, huW⟩ := h z hz
    exact ⟨W, hW, hzW, huW.1⟩
  · let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
    refine TauCeti.subharmonicOn_of_locally_subharmonicOn (E := L) fun w hw ↦ ?_
    obtain ⟨W, hW, hzW, huW⟩ := h (z₀ + w.val) hw
    refine ⟨{w' : L | z₀ + w'.val ∈ W}, hW.preimage (continuous_const.add continuous_subtypeVal),
      hzW, ?_⟩
    exact huW.2 z₀ L hL

/-- The pointwise maximum of two continuous $q$-subharmonic functions on an open set `U` is
continuous $q$-subharmonic on `U`. -/
theorem IsQSubharmonicOn.max {q : ℕ} {u v : V → ℝ} {U : Set V}
    (hu : IsQSubharmonicOn q u U) (hv : IsQSubharmonicOn q v U) (hU : IsOpen U) :
    IsQSubharmonicOn q (fun z ↦ Max.max (u z) (v z)) U := by
  refine ⟨hu.1.sup hv.1, fun z₀ L hL ↦ ?_⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  have hopen : IsOpen {w : L | z₀ + w.val ∈ U} :=
    hU.preimage (continuous_const.add continuous_subtypeVal)
  exact TauCeti.SubharmonicOn.sup (hu.2 z₀ L hL) (hv.2 z₀ L hL) hopen

/-- The pointwise sum of two continuous $q$-subharmonic functions on an open set `U` is continuous
$q$-subharmonic on `U`. -/
theorem IsQSubharmonicOn.add {q : ℕ} {u v : V → ℝ} {U : Set V}
    (hu : IsQSubharmonicOn q u U) (hv : IsQSubharmonicOn q v U) (hU : IsOpen U) :
    IsQSubharmonicOn q (fun z ↦ u z + v z) U := by
  refine ⟨hu.1.add hv.1, fun z₀ L hL ↦ ?_⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  have hopen : IsOpen {w : L | z₀ + w.val ∈ U} :=
    hU.preimage (continuous_const.add continuous_subtypeVal)
  exact subharmonicOn_add_of_isOpen (hu.2 z₀ L hL) (hv.2 z₀ L hL) hopen

/-- Scaling a continuous $q$-subharmonic function by a nonnegative real scalar preserves
continuous $q$-subharmonicity. -/
theorem IsQSubharmonicOn.const_smul {q : ℕ} {u : V → ℝ} {U : Set V}
    (hu : IsQSubharmonicOn q u U) {c : ℝ} (hc : 0 ≤ c) :
    IsQSubharmonicOn q (fun z ↦ c * u z) U := by
  refine ⟨hu.1.const_smul c, fun z₀ L hL ↦ ?_⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  exact TauCeti.SubharmonicOn.const_smul (E := L) (hu.2 z₀ L hL) hc

/-- **Gluing lemma for continuous $q$-subharmonic functions**: if `U` and `W ⊆ U` are open,
`u` is continuous $q$-subharmonic on `U`, `v` is continuous $q$-subharmonic on `W`, and near
every boundary point `y ∈ frontier W ∩ U` there is an open neighborhood `N ⊆ U` on which
`Max.max (u z) (v z) = u z` for `z ∈ N ∩ W`, then `z ↦ if z ∈ W then Max.max (u z) (v z) else u z`
is continuous $q$-subharmonic on `U`. -/
theorem IsQSubharmonicOn.gluing {q : ℕ} {u v : V → ℝ} {U W : Set V}
    [DecidablePred (· ∈ W)]
    (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U)
    (hu : IsQSubharmonicOn q u U) (hv : IsQSubharmonicOn q v W)
    (hglue : ∀ y ∈ frontier W ∩ U, ∃ N, IsOpen N ∧ N ⊆ U ∧ y ∈ N ∧
      ∀ z ∈ N ∩ W, Max.max (u z) (v z) = u z) :
    IsQSubharmonicOn q (fun z ↦ if z ∈ W then Max.max (u z) (v z) else u z) U := by
  let w : V → ℝ := fun z ↦ if z ∈ W then Max.max (u z) (v z) else u z
  refine isQSubharmonicOn_of_locally fun y hy ↦ ?_
  by_cases hyW : y ∈ W
  · refine ⟨W, hW, hyW, ?_⟩
    have hmax : IsQSubharmonicOn q (fun z ↦ Max.max (u z) (v z)) (U ∩ W) := by
      rw [inter_eq_right.mpr hWU]
      exact (hu.mono hWU).max hv hW
    refine hmax.congr (hU.inter hW) fun z hz ↦ ?_
    dsimp only [w]
    simp [hz.2]
  · by_cases hyfr : y ∈ frontier W
    · obtain ⟨N, hN, hNU, hyN, hN_eq⟩ := hglue y ⟨hyfr, hy⟩
      refine ⟨N, hN, hyN, ?_⟩
      have heq : Set.EqOn w u (U ∩ N) := fun z hz ↦ by
        dsimp only [w]
        split_ifs with hzW
        · exact hN_eq z ⟨hz.2, hzW⟩
        · rfl
      exact (hu.mono inter_subset_left).congr (hU.inter hN) heq
    · have hnot_cl : y ∉ closure W := by
        rw [frontier, hW.interior_eq] at hyfr
        exact fun hcl ↦ hyfr ⟨hcl, hyW⟩
      have hopen_c : IsOpen (closure W)ᶜ := isClosed_closure.isOpen_compl
      have heq : Set.EqOn w u (U ∩ (closure W)ᶜ) := fun z hz ↦ by
        have hzW : z ∉ W := fun hmem ↦ hz.2 (subset_closure hmem)
        dsimp only [w]
        simp [hzW]
      exact ⟨(closure W)ᶜ, hopen_c, hnot_cl,
        (hu.mono inter_subset_left).congr (hU.inter hopen_c) heq⟩

end OpenSets

/-! ### 2. $C^2$ Levi Form and Ky Fan Smallest-Eigenvalue-Sum Characterization -/

section C2LeviCharacterization

/-- The Hermitian $n \times n$ Levi matrix of a real-valued function `u` at
`z : EuclideanSpace ℂ (Fin n)`, with $(i, j)$-entry
`TauCeti.leviForm u z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)`. -/
noncomputable def leviFormMatrix {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ TauCeti.leviForm u z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `Complex.leviFormMatrix`. -/
theorem leviFormMatrix_def {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    leviFormMatrix u z =
      fun i j ↦ TauCeti.leviForm u z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Entrywise evaluation of `Complex.leviFormMatrix`. -/
@[simp, grind =]
theorem leviFormMatrix_apply {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    leviFormMatrix u z i j =
      TauCeti.leviForm u z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- For a function `u` that is $C^2$ at `z`, `leviFormMatrix u z` is Hermitian. -/
theorem isHermitian_leviFormMatrix {n : ℕ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hu : ContDiffAt ℝ 2 u z) :
    (leviFormMatrix u z).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, leviFormMatrix_apply, RCLike.star_def]
  exact (TauCeti.isSymm_leviForm hu).eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- The Rayleigh pairing `RCLike.re ⟪v, (leviFormMatrix u z).toEuclideanLin v⟫_ℂ` equals the real
diagonal `(TauCeti.leviForm u z v v).re` of the Levi form. -/
theorem re_inner_toEuclideanLin_leviFormMatrix_apply {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℝ)
    (z v : EuclideanSpace ℂ (Fin n)) :
    RCLike.re ⟪v, (leviFormMatrix u z).toEuclideanLin v⟫_ℂ =
      (TauCeti.leviForm u z v v).re := by
  have hv_exp : v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
    refine PiLp.ext fun k ↦ ?_
    simp [Pi.single_apply]
  have hinner : ⟪v, (leviFormMatrix u z).toEuclideanLin v⟫_ℂ =
      TauCeti.leviForm u z v v := by
    conv_rhs => rw [hv_exp]
    simp only [map_sum, map_smulₛₗ, LinearMap.coe_sum, LinearMap.smul_apply,
      Finset.sum_apply, smul_eq_mul, starRingEnd_apply]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      leviFormMatrix_apply, RCLike.inner_apply', RCLike.star_def, RingHom.id_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hinner]
  rfl

private lemma subharmonicOn_iff_laplacian_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) :
    TauCeti.SubharmonicOn f Ω ↔ ∀ x ∈ Ω, 0 ≤ Δ f x := by
  constructor
  · intro hf_sub x hx
    by_contra! hlt
    have hcont : ContinuousOn (Δ f) Ω := hf.continuousOn_laplacian hΩ
    obtain ⟨R, hR, hRΩ⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hΩ.mem_nhds hx)
        ((hcont.continuousAt (hΩ.mem_nhds hx)).preimage_mem_nhds (Iio_mem_nhds hlt)))
    have hsub_neg : TauCeti.SubharmonicOn (-f) (ball x R) := by
      refine ⟨(hf.continuousOn.mono fun y hy ↦ (hRΩ hy).1).neg, fun y hy ↦ ?_⟩
      obtain ⟨r₀, hr₀, hr₀B⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
      have hcr : closedBall y r ⊆ ball x R := (closedBall_subset_closedBall hr.2.le).trans hr₀B
      refine TauCeti.le_setAverage_ball_of_laplacian_nonneg
        ((hf.mono fun z hz ↦ (hRΩ hz).1).neg.mono (ball_subset_closedBall.trans hcr))
        ((hf.continuousOn.mono fun z hz ↦ (hRΩ hz).1).neg.mono hcr) (fun z hz ↦ ?_) hr.1
      have hzB : z ∈ ball x R := hcr (ball_subset_closedBall hz)
      have hz_diff : ContDiffAt ℝ 2 f z := hf.contDiffAt (hΩ.mem_nhds (hRΩ hzB).1)
      have hlap_neg : Δ (-f) z = - Δ f z := by
        let bE := stdOrthonormalBasis ℝ E
        have hfd1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ (-f) w) z :=
          ((hz_diff.neg).hasFDerivAt_fderiv le_rfl).differentiableAt
        have hfd2 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w) z :=
          (hz_diff.hasFDerivAt_fderiv le_rfl).differentiableAt
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply bE hfd1,
          TauCeti.laplacian_eq_sum_fderiv_fderiv_apply bE hfd2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfun : (fun w ↦ fderiv ℝ (-f) w (bE i)) = -(fun w ↦ fderiv ℝ f w (bE i)) := by
          ext w; simp [fderiv_neg]
        rw [hfun, fderiv_neg, neg_apply]
      rw [hlap_neg]
      exact neg_nonneg.mpr (hRΩ hzB).2.le
    have hharm : HarmonicOnNhd f (ball x R) := by
      refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) isOpen_ball
        (hf.continuousOn.mono fun y hy ↦ (hRΩ hy).1) fun y hy ↦ ?_
      obtain ⟨r₀, hr₀, hr₀B⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
      refine Frequently.mono
        (((TauCeti.SubharmonicOn.mono hf_sub fun z hz ↦ (hRΩ hz).1).frequently_le_setAverage y hy
          ).and_eventually (Ioo_mem_nhdsGT hr₀)) fun r ⟨h1, hr⟩ ↦ ?_
      have hcr : closedBall y r ⊆ ball x R := (closedBall_subset_closedBall hr.2.le).trans hr₀B
      have h2 := subharmonicOn_le_setAverage_ball hsub_neg hr.1 hcr
      simp only [Pi.neg_apply, setAverage_eq, MeasureTheory.integral_neg, smul_eq_mul,
        mul_neg] at h2
      simp only [setAverage_eq, smul_eq_mul] at h1 ⊢
      linarith
    have hΔ0 : Δ f x = 0 := (hharm x (mem_ball_self hR)).2.eq_of_nhds
    linarith
  · intro hΔ
    refine ⟨hf.continuousOn, fun x hx ↦ ?_⟩
    obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hcr : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hr.2.le).trans hRΩ
    exact TauCeti.le_setAverage_ball_of_laplacian_nonneg
      (hf.mono (ball_subset_closedBall.trans hcr)) (hf.continuousOn.mono hcr)
      (fun y hy ↦ hΔ y (hcr (ball_subset_closedBall hy))) hr.1

private lemma laplacian_affine_slice_eq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {u : V → ℝ} {z₀ : V} {q : ℕ} {L : Submodule ℂ V} (hL : Module.finrank ℂ L = q)
    (b : OrthonormalBasis (Fin q) ℂ L) {w : L} (hu : ContDiffAt ℝ 2 u (z₀ + w.val)) :
    let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
    Δ (fun w' : L ↦ u (z₀ + w'.val)) w =
      4 * ∑ r : Fin q, (TauCeti.leviForm u (z₀ + w.val) ((b r).val) ((b r).val)).re := by
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  let uL : L → ℝ := fun w' : L ↦ u (z₀ + w'.val)
  let φ : L →L[ℂ] V := L.subtypeL
  have hφ_diff : ContDiff ℝ 2 (fun w' : L ↦ z₀ + w'.val) :=
    (contDiff_const.add φ.contDiff).restrict_scalars ℝ
  have huL_diff : ContDiffAt ℝ 2 uL w := hu.comp w hφ_diff.contDiffAt
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · have hsub : Subsingleton L := Module.finrank_zero_iff.mp hL
    have hfin0 : Module.finrank ℝ L = 0 := Module.finrank_zero_of_subsingleton
    have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      ((stdOrthonormalBasis ℝ L).reindex (finCongr hfin0))
      (huL_diff.hasFDerivAt_fderiv le_rfl).differentiableAt
    change Δ uL w = 4 * ∑ r : Fin 0, (TauCeti.leviForm u (z₀ + w.val) ((b r).val) ((b r).val)).re
    rw [hlap]
    simp
  · classical
    have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq0
    let vℝ : Fin q ⊕ Fin q → L := Sum.elim (fun r ↦ b r) (fun r ↦ (Complex.I : ℂ) • b r)
    have hb_orth : ∀ i j : Fin q, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal
    have hvℝ : Orthonormal ℝ vℝ := by
      rw [orthonormal_iff_ite]
      intro i j
      rcases i with r | r <;> rcases j with s | s
      · simp only [vℝ, Sum.elim_inl, Sum.inl.injEq, real_inner_eq_re_inner ℂ, hb_orth]
        split_ifs <;> simp
      · simp only [vℝ, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
          real_inner_eq_re_inner ℂ, inner_smul_right, hb_orth]
        split_ifs <;> simp
      · simp only [vℝ, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte,
          real_inner_eq_re_inner ℂ, inner_smul_left, Complex.conj_I, hb_orth]
        split_ifs <;> simp
      · simp only [vℝ, Sum.elim_inr, Sum.inr.injEq, real_inner_eq_re_inner ℂ,
          inner_smul_left, inner_smul_right, Complex.conj_I, hb_orth]
        split_ifs <;> simp
    have hcard : Fintype.card (Fin q ⊕ Fin q) = Module.finrank ℝ L := by
      simp [Fintype.card_sum, TauCeti.finrank_real_eq_two_mul_finrank_complex, hL]; omega
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range vℝ) :=
      (hvℝ.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
    let bℝ : OrthonormalBasis (Fin q ⊕ Fin q) ℝ L := OrthonormalBasis.mk hvℝ hsp
    have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply bℝ
      (huL_diff.hasFDerivAt_fderiv le_rfl).differentiableAt
    have hsnd : ∀ x : L, fderiv ℝ (fun y ↦ fderiv ℝ uL y x) w x = fderiv ℝ (fderiv ℝ uL) w x x :=
      fun x ↦ by
        have happ := ((ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp w
          (huL_diff.hasFDerivAt_fderiv le_rfl))
        exact happ.fderiv ▸ rfl
    dsimp only [uL]
    rw [hlap]
    simp_rw [hsnd, bℝ, OrthonormalBasis.coe_mk, Fintype.sum_sum_type,
      vℝ, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hre := TauCeti.re_leviForm_apply uL w (b r) (b r)
    have hcomp : TauCeti.leviForm uL w (b r) (b r) =
        TauCeti.leviForm u (z₀ + w.val) ((b r).val) ((b r).val) := by
      have hψ_diff : ContDiffAt ℂ 2 (fun w' : L ↦ z₀ + φ w') w :=
        (contDiff_const.add φ.contDiff).contDiffAt
      have hd : HasFDerivAt (fun w' : L ↦ z₀ + φ w') φ w := by
        have h0 := (hasFDerivAt_const z₀ w).add φ.hasFDerivAt
        rw [zero_add] at h0
        exact h0
      have hc := TauCeti.leviForm_comp_apply (g := fun w' : L ↦ z₀ + φ w') (b := w)
        hu hψ_diff (b r) (b r)
      rw [hd.fderiv] at hc
      exact hc
    rw [hcomp] at hre
    linarith

section LeviCriterionQ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **$C^2$ Levi-form criterion for continuous $q$-subharmonicity**: on an open set `U ⊆ V`, a
$C^2$ function `u : V → ℝ` is continuous $q$-subharmonic if and only if at every point `z ∈ U`
and for every orthonormal $q$-tuple `(v_0, \dots, v_{q-1})` in `V`,
$$\sum_{r=0}^{q-1} \mathrm{Re}\,\mathcal{L}_u(z; v_r, v_r) \ge 0.$$ -/
theorem isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg {q : ℕ} {u : V → ℝ}
    {U : Set V} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    IsQSubharmonicOn q u U ↔
      ∀ z ∈ U, ∀ (v : Fin q → V), Orthonormal ℂ v →
        0 ≤ ∑ r : Fin q, (TauCeti.leviForm u z (v r) (v r)).re := by
  constructor
  · intro hq z hz v hv
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp
    · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq0
      let L : Submodule ℂ V := Submodule.span ℂ (Set.range v)
      let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
      have hL : Module.finrank ℂ L = q := by
        rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
      have hopen : IsOpen {w : L | z + w.val ∈ U} :=
        hU.preimage (continuous_const.add continuous_subtypeVal)
      have huL_c2 : ContDiffOn ℝ 2 (fun w : L ↦ u (z + w.val)) {w : L | z + w.val ∈ U} :=
        hu.comp ((contDiff_const.add L.subtypeL.contDiff).restrict_scalars ℝ).contDiffOn
          fun _ hw ↦ hw
      have hΔ0 := (subharmonicOn_iff_laplacian_nonneg hopen huL_c2).mp (hq.2 z L hL) 0
        (by simpa using hz)
      let vL : Fin q → L := fun r ↦ ⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩
      have hvL : Orthonormal ℂ vL := hv
      have hspL : ⊤ ≤ Submodule.span ℂ (Set.range vL) :=
        (hvL.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hL])).ge
      let b : OrthonormalBasis (Fin q) ℂ L := OrthonormalBasis.mk hvL hspL
      have hlap := laplacian_affine_slice_eq hL b (w := 0)
        (by simpa using hu.contDiffAt (hU.mem_nhds hz))
      simp only [ZeroMemClass.coe_zero, add_zero, b, OrthonormalBasis.coe_mk] at hlap
      rw [hlap] at hΔ0
      linarith
  · intro hlevi
    refine ⟨hu.continuousOn, fun z₀ L hL ↦ ?_⟩
    let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
    have hopen : IsOpen {w : L | z₀ + w.val ∈ U} :=
      hU.preimage (continuous_const.add continuous_subtypeVal)
    have huL_c2 : ContDiffOn ℝ 2 (fun w : L ↦ u (z₀ + w.val)) {w : L | z₀ + w.val ∈ U} :=
      hu.comp ((contDiff_const.add L.subtypeL.contDiff).restrict_scalars ℝ).contDiffOn
        fun _ hw ↦ hw
    refine (subharmonicOn_iff_laplacian_nonneg hopen huL_c2).mpr fun w hw ↦ ?_
    let b : OrthonormalBasis (Fin q) ℂ L :=
      (stdOrthonormalBasis ℂ L).reindex (finCongr hL)
    have hv : Orthonormal ℂ (fun r : Fin q ↦ (b r).val) := b.orthonormal
    have hlap := laplacian_affine_slice_eq hL b (hu.contDiffAt (hU.mem_nhds hw))
    rw [hlap]
    exact mul_nonneg (by norm_num) (hlevi (z₀ + w.val) hw _ hv)

end LeviCriterionQ

/-- **Ky Fan eigenvalue-sum characterization of continuous $q$-subharmonicity**: on an open set
`U ⊆ EuclideanSpace ℂ (Fin n)`, a $C^2$ function `u` is continuous $q$-subharmonic (`q ≤ n`)
if and only if at every point `z ∈ U`, the sum of the `q` smallest eigenvalues of the Hermitian
Levi matrix `leviFormMatrix u z` is nonnegative. -/
theorem isQSubharmonicOn_iff_sumSmallestEigenvalues_nonneg {n q : ℕ}
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hq : q ≤ n) :
    IsQSubharmonicOn q u U ↔
      ∀ (z : EuclideanSpace ℂ (Fin n)) (hz : z ∈ U),
        0 ≤ (isHermitian_leviFormMatrix (hu.contDiffAt (hU.mem_nhds hz))
          ).sumSmallestEigenvalues q := by
  rw [isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hU hu]
  constructor
  · intro h z hz
    have hH := isHermitian_leviFormMatrix (hu.contDiffAt (hU.mem_nhds hz))
    obtain ⟨v, hv, hv_sum⟩ :=
      hH.exists_orthonormal_sum_re_inner_eq_sumSmallestEigenvalues (by simpa using hq)
    rw [← hv_sum]
    simp_rw [re_inner_toEuclideanLin_leviFormMatrix_apply]
    exact h z hz v hv
  · intro h z hz v hv
    have hH := isHermitian_leviFormMatrix (hu.contDiffAt (hU.mem_nhds hz))
    simp_rw [← re_inner_toEuclideanLin_leviFormMatrix_apply]
    exact (h z hz).trans (hH.sumSmallestEigenvalues_le_sum_re_inner_of_orthonormal hv)

/-- For `0 ≤ c`, the shifted quadratic function `z ↦ c * ‖z - p‖ ^ 2 + b` is continuous
$q$-subharmonic on every set `U ⊆ V`. -/
theorem isQSubharmonicOn_norm_sq_smul_add {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V]
    (q : ℕ) {c : ℝ} (hc : 0 ≤ c) (p : V) (b : ℝ) (U : Set V) :
    IsQSubharmonicOn q (fun z : V ↦ c * ‖z - p‖ ^ 2 + b) U := by
  suffices h : IsQSubharmonicOn q (fun z : V ↦ c * ‖z - p‖ ^ 2 + b) Set.univ from
    h.mono (Set.subset_univ U)
  have hshift : ContDiff ℂ 2 (fun w : V ↦ w - p) := contDiff_id.sub contDiff_const
  have hc2 : ContDiffOn ℝ 2 (fun z : V ↦ c * ‖z - p‖ ^ 2 + b) Set.univ :=
    (((contDiff_norm_sq ℂ).comp (hshift.restrict_scalars ℝ)).const_smul c |>.add
      contDiff_const).contDiffOn
  refine (isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg isOpen_univ hc2).mpr
    fun z _ v _ ↦ ?_
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have h1 : ContDiffAt ℝ 2 (fun w : V ↦ c * ‖w - p‖ ^ 2) z :=
    (((contDiff_norm_sq ℂ).comp (hshift.restrict_scalars ℝ)).const_smul c).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun _ : V ↦ b) z := contDiffAt_const
  have hadd := TauCeti.leviForm_add h1 h2
  have hconst : TauCeti.leviForm (fun _ : V ↦ b) z = 0 :=
    TauCeti.leviForm_re_eq_zero (contDiffAt_const (c := (b : ℂ)))
  have hsmul := TauCeti.leviForm_smul c (fun w : V ↦ ‖w - p‖ ^ 2) z
  have hcomp : TauCeti.leviForm (fun w : V ↦ ‖w - p‖ ^ 2) z (v r) (v r) =
      ⟪v r, v r⟫_ℂ := by
    have hd : HasFDerivAt (fun w : V ↦ w - p) (ContinuousLinearMap.id ℂ V) z := by
      simpa using (hasFDerivAt_id z).sub_const p
    have hc := TauCeti.leviForm_comp_apply (b := z)
      ((contDiff_norm_sq ℂ).contDiffAt (x := z - p))
      (hshift.contDiffAt (x := z)) (v r) (v r)
    rw [hd.fderiv] at hc
    change TauCeti.leviForm ((fun x ↦ ‖x‖ ^ 2) ∘ fun w ↦ w - p) z (v r) (v r) = ⟪v r, v r⟫_ℂ
    simpa [TauCeti.leviForm_norm_sq] using hc
  have heq : (fun w : V ↦ c * ‖w - p‖ ^ 2 + b) =
      (fun w : V ↦ c * ‖w - p‖ ^ 2) + fun _ : V ↦ b := rfl
  have hsmul_fn : (fun w : V ↦ c * ‖w - p‖ ^ 2) = c • fun w : V ↦ ‖w - p‖ ^ 2 := rfl
  rw [heq, hadd, hconst, add_zero, hsmul_fn, hsmul]
  simp only [LinearMap.smul_apply, smul_eq_mul, hcomp, inner_self_eq_norm_sq_to_K,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  norm_cast
  exact mul_nonneg hc (sq_nonneg ‖v r‖)

end C2LeviCharacterization

/-! ### 3. Smooth Radial Mollification and Plurisubharmonicity -/

section Mollification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma exists_closedBall_subset_of_mem_shrunkDomain_aux {X : Type*} [PseudoMetricSpace X]
    {Ω : Set X} {δ : ℝ} {x : X} (hx : x ∈ Metric.shrunkDomain Ω δ) :
    ∃ r : ℝ, δ < r ∧ closedBall x r ⊆ Ω := by
  classical
  rcases eq_or_ne Ω univ with rfl | hne
  · exact ⟨δ + 1, by linarith, subset_univ _⟩
  · have hlt : δ < infDist x Ωᶜ := (Metric.mem_shrunkDomain_iff.mp hx).2.resolve_left hne
    refine ⟨(δ + infDist x Ωᶜ) / 2, by linarith, fun y hy ↦ notMem_compl_iff.mp <|
      notMem_of_dist_lt_infDist <| ((dist_comm x y).trans_le (mem_closedBall.mp hy)).trans_lt
        (by linarith)⟩

/-- Radial mollification of a function `u` continuous on `U` against the normalized radial bump
is `C^∞` on `Metric.shrunkDomain U δ` for every `δ > 0`. -/
theorem contDiffOn_radialMollification_normalizedRadialBump {u : V → ℝ} {U : Set V}
    (hu : ContinuousOn u U) {δ : ℝ} (hδ : 0 < δ) :
    let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
    ContDiffOn ℝ ∞ (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u)
      (Metric.shrunkDomain U δ) := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  intro _ x₀ hx₀
  obtain ⟨r, hrδ, hrU⟩ := exists_closedBall_subset_of_mem_shrunkDomain_aux hx₀
  let u' : V → ℝ := (closedBall x₀ r).indicator u
  have hu'_int : Integrable u' volume :=
    ((ContinuousOn.mono hu hrU).integrableOn_compact
      (isCompact_closedBall x₀ r)).integrable_indicator isClosed_closedBall.measurableSet
  have hu'_cinf : ContDiff ℝ ∞
      (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u') :=
    MeasureTheory.contDiff_radialMollification hδ
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
      MeasureTheory.contDiff_normalizedRadialBump hu'_int.locallyIntegrable
  have heq : MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u =ᶠ[𝓝 x₀]
      MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u' := by
    filter_upwards [ball_mem_nhds x₀ (sub_pos.mpr hrδ)] with x hx
    simp only [MeasureTheory.radialMollification_apply]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : δ ≤ ‖y‖
    · rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ
        (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy,
        mul_zero, mul_zero]
    · push Not at hy
      have hmem : x - y ∈ closedBall x₀ r := by
        rw [mem_closedBall, dist_eq_norm]
        calc ‖x - y - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ (r - δ) + δ := by
            rw [← dist_eq_norm]
            exact add_le_add (mem_ball.mp hx).le hy.le
          _ = r := by ring
      simp [u', indicator_of_mem hmem]
  exact (hu'_cinf.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
private lemma continuousOn_setIntegral_of_dominated {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {s : Set X} {t : Set V}
    {F : V → X → ℝ} {bound : X → ℝ} (hbound : IntegrableOn bound s μ)
    (hF_meas : ∀ y ∈ t, AEStronglyMeasurable (F y) (μ.restrict s))
    (hF_bound : ∀ y ∈ t, ∀ᵐ x ∂(μ.restrict s), ‖F y x‖ ≤ bound x)
    (hF_cont : ∀ᵐ x ∂(μ.restrict s), ContinuousOn (fun y ↦ F y x) t) :
    ContinuousOn (fun y : V ↦ ∫ x in s, F y x ∂μ) t := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro y₀
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun y : t ↦ hF_meas y.val y.property)
    (Eventually.of_forall fun y : t ↦ hF_bound y.val y.property)
    hbound ?_
  filter_upwards [hF_cont] with x hx
  exact (continuousOn_iff_continuous_domRestrict.mp hx).continuousAt

/-- If `|u (z - y) - u z| ≤ ε` for all `y ∈ closedBall 0 δ`, then the radial mollification of `u`
at `z` differs from `u z` by at most `ε`. -/
theorem abs_radialMollification_sub_le_of_ball {u : V → ℝ} {U : Set V}
    (hu : ContinuousOn u U) {z : V} {δ ε : ℝ} (hδ : 0 < δ)
    (hsub : ∀ y ∈ closedBall (0 : V) δ, z - y ∈ U)
    (hdiff : ∀ y ∈ closedBall (0 : V) δ, |u (z - y) - u z| ≤ ε) :
    let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
    |MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u z - u z| ≤ ε := by
  dsimp only
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let φ : V → ℝ := MeasureTheory.normalizedRadialBump
  let ψ : V → ℝ := MeasureTheory.rescaledMollifier φ δ
  have hψ_int : Integrable ψ volume :=
    MeasureTheory.integrable_rescaledMollifier hδ MeasureTheory.integrable_normalizedRadialBump
  have hψ_one : ∫ y : V, ψ y = 1 := by
    dsimp only [ψ, φ]
    rw [MeasureTheory.integral_rescaledMollifier hδ, MeasureTheory.integral_normalizedRadialBump]
  have hψ_zero : ∀ {y : V}, δ ≤ ‖y‖ → ψ y = 0 := fun hy ↦
    MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ
      (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy
  have hψ_nn : ∀ y : V, 0 ≤ ψ y := MeasureTheory.rescaledMollifier_nonneg hδ.le
    (fun _ ↦ MeasureTheory.normalizedRadialBump_nonneg _)
  have h1 : Integrable (fun y : V ↦ u (z - y) * ψ y) volume := by
    have heq : (fun y : V ↦ u (z - y) * ψ y) =
        (closedBall (0 : V) δ).indicator (fun y : V ↦ u (z - y) * ψ y) := by
      ext y
      by_cases hy : y ∈ closedBall (0 : V) δ
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        rw [mem_closedBall_zero_iff] at hy; push Not at hy
        rw [hψ_zero hy.le, mul_zero]
    rw [heq, integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact ((hu.comp (continuous_const.sub continuous_id).continuousOn hsub).mul
      (MeasureTheory.contDiff_rescaledMollifier δ
        (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous.continuousOn
      ).integrableOn_compact (isCompact_closedBall 0 δ)
  have hsub_eq : MeasureTheory.radialMollification φ δ u z - u z =
      ∫ y : V, (u (z - y) - u z) * ψ y := by
    have hc : ∫ y : V, u z * ψ y = u z := by rw [integral_const_mul, hψ_one, mul_one]
    calc MeasureTheory.radialMollification φ δ u z - u z
        = (∫ y : V, u (z - y) * ψ y) - ∫ y : V, u z * ψ y := by
          dsimp only [ψ]; rw [MeasureTheory.radialMollification_apply, hc]
      _ = ∫ y : V, (u (z - y) * ψ y - u z * ψ y) := (integral_sub h1 (hψ_int.const_mul _)).symm
      _ = ∫ y : V, (u (z - y) - u z) * ψ y := integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hbd : ‖∫ y : V, (u (z - y) - u z) * ψ y‖ ≤ ∫ y : V, ε * ψ y := by
    refine norm_integral_le_of_norm_le (hψ_int.const_mul ε) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn y)]
    by_cases hy : δ ≤ ‖y‖
    · rw [hψ_zero hy, mul_zero, mul_zero]
    · push Not at hy
      exact mul_le_mul_of_nonneg_right (hdiff y (mem_closedBall_zero_iff.mpr hy.le)) (hψ_nn y)
  rw [integral_const_mul, hψ_one, mul_one] at hbd
  exact hbd

private lemma tendsto_radialMollification_normalizedRadialBump_of_continuousOn
    {u : V → ℝ} {U : Set V} (hU : IsOpen U) (hu : ContinuousOn u U) {z : V} (hz : z ∈ U) :
    let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
    Tendsto (fun δ : ℝ ↦ MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u z)
      (𝓝[>] 0) (𝓝 (u z)) := by
  dsimp only
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousOn_iff.mp hu z hz (ε / 2) (half_pos hε)
  refine ⟨min r δ₁, lt_min hr hδ₁, fun {δ} hδ0 hδd ↦ ?_⟩
  have hδ : 0 < δ := hδ0
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hδd
  have hzy : ∀ y ∈ closedBall (0 : V) δ, z - y ∈ closedBall z r := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact (mem_closedBall_zero_iff.mp hy).trans (le_of_lt (lt_of_lt_of_le hδd (min_le_left _ _)))
  have hbd := abs_radialMollification_sub_le_of_ball hu hδ
    (fun y hy ↦ hrU (hzy y hy)) fun y hy ↦ by
      have hd : dist (z - y) z < δ₁ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (mem_closedBall_zero_iff.mp hy).trans_lt (lt_of_lt_of_le hδd (min_le_right _ _))
      simpa [Real.dist_eq] using (hcont (z - y) (hrU (hzy y hy)) hd).le
  rw [Real.dist_eq]
  linarith

/-- Smooth radial mollification with `MeasureTheory.normalizedRadialBump` preserves continuous
$q$-subharmonicity on `Metric.shrunkDomain U δ` for any open set `U ⊆ V` and radius `δ > 0`. -/
theorem isQSubharmonicOn_radialMollification {q : ℕ} {u : V → ℝ} {U : Set V}
    (hU : IsOpen U) (hu : IsQSubharmonicOn q u U) {δ : ℝ} (hδ : 0 < δ) :
    let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
    IsQSubharmonicOn q
      (MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u)
      (Metric.shrunkDomain U δ) := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let φ : V → ℝ := MeasureTheory.normalizedRadialBump
  let uδ : V → ℝ := MeasureTheory.radialMollification φ δ u
  let Uδ : Set V := Metric.shrunkDomain U δ
  refine ⟨(contDiffOn_radialMollification_normalizedRadialBump hu.1 hδ).continuousOn,
    fun z₀ L hL ↦ ?_⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  have hUδ_open : IsOpen Uδ := hU.shrunkDomain δ
  have hopen_L : IsOpen {w : L | z₀ + w.val ∈ Uδ} :=
    hUδ_open.preimage (continuous_const.add continuous_subtypeVal)
  refine ⟨(contDiffOn_radialMollification_normalizedRadialBump hu.1 hδ).continuousOn.comp
    ((continuous_const.add continuous_subtypeVal).continuousOn (s := {w : L | z₀ + w.val ∈ Uδ}))
    fun _ hw ↦ hw, fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨R, hR, hRL⟩ := nhds_basis_closedBall.mem_iff.mp (hopen_L.mem_nhds hw₀)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hcr : closedBall w₀ r ⊆ {w : L | z₀ + w.val ∈ Uδ} :=
    (closedBall_subset_closedBall hr.2.le).trans hRL
  have hsub_U : ∀ (w : L) (y : V), w ∈ closedBall w₀ r → y ∈ closedBall (0 : V) δ →
      z₀ + w.val - y ∈ U := fun w y hw hy ↦
    Metric.closedBall_subset_of_mem_shrunkDomain (hcr hw) (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact mem_closedBall_zero_iff.mp hy)
  have hslice_y : ∀ y ∈ closedBall (0 : V) δ,
      u (z₀ + w₀.val - y) ≤ ⨍ w in ball w₀ r, u (z₀ + w.val - y) := fun y hy ↦ by
    have hUy : IsOpen {z : V | z - y ∈ U} := hU.preimage (continuous_id.sub continuous_const)
    have hu_trans : IsQSubharmonicOn q (fun z : V ↦ u (z - y)) {z : V | z - y ∈ U} := by
      refine ⟨ContinuousOn.comp hu.1 (continuous_id.sub continuous_const).continuousOn
        fun _ hz ↦ hz, fun z₁ M hM ↦ ?_⟩
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hu.2 (z₁ - y) M hM
    exact subharmonicOn_le_setAverage_ball (hu_trans.2 z₀ L hL) hr.1
      (fun w hw ↦ hsub_U w y hw hy)
  have hLHS : uδ (z₀ + w₀.val) =
      ∫ y in closedBall (0 : V) δ, u (z₀ + w₀.val - y) * MeasureTheory.rescaledMollifier φ δ y := by
    dsimp only [uδ]
    rw [MeasureTheory.radialMollification_apply,
      ← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : V) δ
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      rw [mem_closedBall_zero_iff] at hy; push Not at hy
      rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ
        (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy.le, mul_zero]
  have hRHS : (⨍ w in ball w₀ r, uδ (z₀ + w.val)) =
      ∫ y in closedBall (0 : V) δ,
        (⨍ w in ball w₀ r, u (z₀ + w.val - y)) * MeasureTheory.rescaledMollifier φ δ y := by
    have hprod_cont : ContinuousOn
        (fun p : L × V ↦ u (z₀ + p.1.val - p.2) * MeasureTheory.rescaledMollifier φ δ p.2)
        (closedBall w₀ r ×ˢ closedBall (0 : V) δ) :=
      (ContinuousOn.comp hu.1
        ((continuous_const.add (continuous_subtypeVal.comp continuous_fst)).sub
          continuous_snd).continuousOn
        fun (p : L × V) (hp : p ∈ closedBall w₀ r ×ˢ closedBall (0 : V) δ) ↦
          hsub_U p.1 p.2 hp.1 hp.2).mul
        ((MeasureTheory.contDiff_rescaledMollifier δ
          (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous.comp
          continuous_snd).continuousOn
    have hprod_int : IntegrableOn
        (fun p : L × V ↦ u (z₀ + p.1.val - p.2) * MeasureTheory.rescaledMollifier φ δ p.2)
        (ball w₀ r ×ˢ closedBall (0 : V) δ) (volume.prod volume) :=
      (hprod_cont.integrableOn_compact
        ((isCompact_closedBall w₀ r).prod (isCompact_closedBall 0 δ))).mono_set
        (Set.prod_mono ball_subset_closedBall Subset.rfl)
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
    have hswap := MeasureTheory.integral_integral_swap (f := fun (w : L) (y : V) ↦
      u (z₀ + w.val - y) * MeasureTheory.rescaledMollifier φ δ y) hprod_int
    have hinner : ∀ w ∈ ball w₀ r,
        (∫ y in closedBall (0 : V) δ, u (z₀ + w.val - y) * MeasureTheory.rescaledMollifier φ δ y) =
          uδ (z₀ + w.val) := fun w _ ↦ by
      dsimp only [uδ]
      rw [MeasureTheory.radialMollification_apply,
        ← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      by_cases hy : y ∈ closedBall (0 : V) δ
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        rw [mem_closedBall_zero_iff] at hy; push Not at hy
        rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ
          (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy.le, mul_zero]
    rw [setAverage_eq, smul_eq_mul,
      setIntegral_congr_fun measurableSet_ball fun w hw ↦ (hinner w hw).symm, hswap]
    simp_rw [setAverage_eq, smul_eq_mul, mul_assoc, integral_const_mul, integral_mul_const]
  have hint_left : IntegrableOn
      (fun y : V ↦ u (z₀ + w₀.val - y) * MeasureTheory.rescaledMollifier φ δ y)
      (closedBall (0 : V) δ) volume :=
    ((ContinuousOn.comp hu.1 (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ hsub_U w₀ y (mem_closedBall_self hr.1.le) hy).mul
      (MeasureTheory.contDiff_rescaledMollifier δ
        (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous.continuousOn
      ).integrableOn_compact (isCompact_closedBall 0 δ)
  have hint_right : IntegrableOn
      (fun y : V ↦ (⨍ w in ball w₀ r, u (z₀ + w.val - y)) * MeasureTheory.rescaledMollifier φ δ y)
      (closedBall (0 : V) δ) volume := by
    let K : Set V :=
      (fun p : L × V ↦ z₀ + p.1.val - p.2) '' (closedBall w₀ r ×ˢ closedBall (0 : V) δ)
    have hK_comp : IsCompact K :=
      ((isCompact_closedBall w₀ r).prod (isCompact_closedBall 0 δ)).image
        ((continuous_const.add (continuous_subtypeVal.comp continuous_fst)).sub continuous_snd)
    have hKU : K ⊆ U := by
      rintro _ ⟨⟨w, y⟩, hwy, rfl⟩
      exact hsub_U w y hwy.1 hwy.2
    have hbdd : BddAbove (|u| '' K) :=
      (hK_comp.image_of_continuousOn (hu.1.mono hKU).norm).bddAbove
    have : IsFiniteMeasure (volume.restrict (ball w₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono ball_subset_closedBall).trans_lt
            (isCompact_closedBall w₀ r).measure_lt_top⟩
    have hcont : ContinuousOn (fun y : V ↦ ⨍ w in ball w₀ r, u (z₀ + w.val - y))
        (closedBall (0 : V) δ) := by
      simp_rw [setAverage_eq, smul_eq_mul]
      refine continuousOn_const.mul ?_
      refine continuousOn_setIntegral_of_dominated
        (bound := fun _ ↦ max (sSup (|u| '' K)) 0) (integrable_const _)
        (fun y hy ↦ (ContinuousOn.comp hu.1
          ((continuous_const.add continuous_subtypeVal).sub continuous_const).continuousOn
          fun w hw ↦ hsub_U w y (ball_subset_closedBall hw) hy).aestronglyMeasurable
          measurableSet_ball)
        (fun y hy ↦ ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
          ContinuousOn.comp hu.1 (continuous_const.sub continuous_id).continuousOn
            fun y hy ↦ hsub_U w y (ball_subset_closedBall hw) hy)
      have hmem : z₀ + w.val - y ∈ K := ⟨(w, y), ⟨ball_subset_closedBall hw, hy⟩, rfl⟩
      exact (le_csSup hbdd ⟨_, hmem, rfl⟩).trans (le_max_left _ 0)
    exact (hcont.mul (MeasureTheory.contDiff_rescaledMollifier δ
      (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous.continuousOn
      ).integrableOn_compact (isCompact_closedBall 0 δ)
  change uδ (z₀ + w₀.val) ≤ ⨍ w in ball w₀ r, uδ (z₀ + w.val)
  rw [hLHS, hRHS]
  refine setIntegral_mono_on hint_left hint_right isClosed_closedBall.measurableSet fun y hy ↦ ?_
  exact mul_le_mul_of_nonneg_right (hslice_y y hy)
    (MeasureTheory.rescaledMollifier_nonneg hδ.le
      (fun _ ↦ MeasureTheory.normalizedRadialBump_nonneg _) y)

/-- Every continuous plurisubharmonic function on an open set `U ⊆ V` is continuous
$q$-subharmonic on `U` for all `q : ℕ`. -/
theorem isQSubharmonicOn_of_isPlurisubharmonicOn {q : ℕ} {u : V → ℝ} {U : Set V}
    (hU : IsOpen U) (hu_cont : ContinuousOn u U)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) U) :
    IsQSubharmonicOn q u U := by
  classical
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let φ : V → ℝ := MeasureTheory.normalizedRadialBump
  refine ⟨hu_cont, fun z₀ L hL ↦ ?_⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.rclikeToReal ℂ L
  refine ⟨hu_cont.comp ((continuous_const.add continuous_subtypeVal).continuousOn
    (s := {w : L | z₀ + w.val ∈ U})) fun _ hw ↦ hw, fun w₀ hw₀ ↦ ?_⟩
  have hopen_L : IsOpen {w : L | z₀ + w.val ∈ U} :=
    hU.preimage (continuous_const.add continuous_subtypeVal)
  obtain ⟨R, hR, hR_ball⟩ := Metric.isOpen_iff.mp hU (z₀ + w₀.val) hw₀
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  dsimp only [r] at hs
  have hsub_ball : ∀ (w : L) (y : V), w ∈ closedBall w₀ s → y ∈ closedBall (0 : V) (R / 4) →
      z₀ + w.val - y ∈ ball (z₀ + w₀.val) R := fun w y hw hy ↦ by
    rw [mem_ball, dist_eq_norm]
    calc ‖z₀ + w.val - y - (z₀ + w₀.val)‖ = ‖(w - w₀).val - y‖ := by
          congr 1; simp only [Submodule.coe_sub]; abel
      _ ≤ ‖w - w₀‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ s + R / 4 := by
        rw [← dist_eq_norm]
        exact add_le_add (mem_closedBall.mp hw) (mem_closedBall_zero_iff.mp hy)
      _ ≤ R / 2 + R / 4 := by linarith [hs.2]
      _ < R := by linarith
  have hmol_qsub : ∀ δ ∈ Ioo (0 : ℝ) (R / 4),
      IsQSubharmonicOn q (MeasureTheory.radialMollification φ δ u) (Metric.shrunkDomain U δ) := by
    intro δ hδ
    let uδ := MeasureTheory.radialMollification φ δ u
    let Uδ := Metric.shrunkDomain U δ
    have hUδ_open : IsOpen Uδ := hU.shrunkDomain δ
    have huδ_c2 : ContDiffOn ℝ 2 uδ Uδ :=
      (contDiffOn_radialMollification_normalizedRadialBump hu_cont hδ.1).of_le
        (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have huδ_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (uδ z : EReal)) Uδ := by
      refine (Complex.isPlurisubharmonicOn_coe_iff huδ_c2.continuousOn).mpr fun z hz v hD ↦ ?_
      have hsub_D : ∀ (ζ : ℂ) (y : V), ζ ∈ closedBall (0 : ℂ) 1 → y ∈ closedBall (0 : V) δ →
          z - y + ζ • v ∈ U := fun ζ y hζ hy ↦ by
        have hmem : z + ζ • v ∈ Uδ := hD ⟨ζ, hζ, rfl⟩
        exact Metric.closedBall_subset_of_mem_shrunkDomain hmem (by
          rw [mem_closedBall, dist_eq_norm, show z - y + ζ • v - (z + ζ • v) = -y by abel,
            norm_neg]
          exact mem_closedBall_zero_iff.mp hy)
      have hcirc_y : ∀ y ∈ closedBall (0 : V) δ,
          u (z - y) ≤ Real.circleAverage (fun ζ : ℂ ↦ u (z - y + ζ • v)) 0 1 := fun y hy ↦ by
        have hzy : z - y ∈ U := by simpa using hsub_D 0 y (mem_closedBall_self zero_le_one) hy
        exact hu_psh.le_circleAverage hu_cont hzy fun _ ⟨ζ, hζ, hζeq⟩ ↦
          hζeq ▸ hsub_D ζ y hζ hy
      have hLHS : uδ z =
          ∫ y in closedBall (0 : V) δ, u (z - y) * MeasureTheory.rescaledMollifier φ δ y := by
        dsimp only [uδ]
        rw [MeasureTheory.radialMollification_apply,
          ← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        by_cases hy : y ∈ closedBall (0 : V) δ
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]
          rw [mem_closedBall_zero_iff] at hy; push Not at hy
          rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ.1
            (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy.le, mul_zero]
      have hRHS : Real.circleAverage (fun ζ : ℂ ↦ uδ (z + ζ • v)) 0 1 =
          ∫ y in closedBall (0 : V) δ,
            Real.circleAverage (fun ζ : ℂ ↦ u (z - y + ζ • v)) 0 1 *
              MeasureTheory.rescaledMollifier φ δ y := by
        have hprod_cont : ContinuousOn
            (fun p : ℝ × V ↦ u (z - p.2 + circleMap 0 1 p.1 • v) *
              MeasureTheory.rescaledMollifier φ δ p.2)
            (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : V) δ) :=
          (hu_cont.comp (((continuous_const.sub continuous_snd).add
            ((continuous_circleMap 0 1).comp continuous_fst |>.smul continuous_const))).continuousOn
            fun (p : ℝ × V) (hp : p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : V) δ) ↦
              hsub_D (circleMap 0 1 p.1) p.2
                (mem_closedBall_zero_iff.mpr (by simp [norm_circleMap_zero])) hp.2).mul
            ((MeasureTheory.contDiff_rescaledMollifier δ
              (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous.comp
              continuous_snd).continuousOn
        have hprod_int : IntegrableOn
            (fun p : ℝ × V ↦ u (z - p.2 + circleMap 0 1 p.1 • v) *
              MeasureTheory.rescaledMollifier φ δ p.2)
            (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : V) δ) (volume.prod volume) :=
          (hprod_cont.integrableOn_compact
            (isCompact_Icc.prod (isCompact_closedBall 0 δ))).mono_set
            (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
        rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
        have hswap := MeasureTheory.integral_integral_swap (f := fun (θ : ℝ) (y : V) ↦
          u (z - y + circleMap 0 1 θ • v) * MeasureTheory.rescaledMollifier φ δ y) hprod_int
        have hinner : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
            (∫ y in closedBall (0 : V) δ,
              u (z - y + circleMap 0 1 θ • v) * MeasureTheory.rescaledMollifier φ δ y) =
            uδ (z + circleMap 0 1 θ • v) := fun θ _ ↦ by
          dsimp only [uδ]
          rw [MeasureTheory.radialMollification_apply,
            ← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ closedBall (0 : V) δ
          · rw [indicator_of_mem hy]
            congr 2; abel
          · rw [indicator_of_notMem hy]
            rw [mem_closedBall_zero_iff] at hy; push Not at hy
            rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ.1
              (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy.le, mul_zero]
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le Real.two_pi_pos.le,
          setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ (hinner θ hθ).symm, hswap]
        simp_rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le Real.two_pi_pos.le, mul_assoc, integral_const_mul,
          integral_mul_const]
      have hint_l : IntegrableOn
          (fun y : V ↦ u (z - y) * MeasureTheory.rescaledMollifier φ δ y)
          (closedBall (0 : V) δ) volume :=
        ((hu_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
          simpa using hsub_D 0 y (mem_closedBall_self zero_le_one) hy).mul
          (MeasureTheory.contDiff_rescaledMollifier δ
            (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous.continuousOn
          ).integrableOn_compact (isCompact_closedBall 0 δ)
      let K : Set V :=
        (fun p : ℝ × V ↦ z - p.2 + circleMap 0 1 p.1 • v) ''
          (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : V) δ)
      have hK_comp : IsCompact K :=
        (isCompact_Icc.prod (isCompact_closedBall 0 δ)).image
          ((continuous_const.sub continuous_snd).add
            ((continuous_circleMap 0 1).comp continuous_fst |>.smul continuous_const))
      have hKU : K ⊆ U := by
        rintro _ ⟨⟨θ, y⟩, hθy, rfl⟩
        exact hsub_D (circleMap 0 1 θ) y
          (mem_closedBall_zero_iff.mpr (by simp [norm_circleMap_zero])) hθy.2
      have hbdd : BddAbove (|u| '' K) :=
        (hK_comp.image_of_continuousOn (hu_cont.mono hKU).norm).bddAbove
      have hint_r : IntegrableOn
          (fun y : V ↦
            Real.circleAverage (fun ζ : ℂ ↦ u (z - y + ζ • v)) 0 1 *
              MeasureTheory.rescaledMollifier φ δ y)
          (closedBall (0 : V) δ) volume := by
        have hcont : ContinuousOn
            (fun y : V ↦ Real.circleAverage (fun ζ : ℂ ↦ u (z - y + ζ • v)) 0 1)
            (closedBall (0 : V) δ) := by
          simp_rw [Real.circleAverage_def, smul_eq_mul,
            intervalIntegral.integral_of_le Real.two_pi_pos.le]
          refine continuousOn_const.mul ?_
          refine continuousOn_setIntegral_of_dominated
            (bound := fun _ ↦ max (sSup (|u| '' K)) 0) (integrable_const _)
            (fun y hy ↦ (hu_cont.comp ((continuous_const.sub continuous_const).add
              ((continuous_circleMap 0 1).smul continuous_const)).continuousOn
              fun θ hθ ↦ hsub_D (circleMap 0 1 θ) y
                (mem_closedBall_zero_iff.mpr (by simp [norm_circleMap_zero])) hy
              ).aestronglyMeasurable measurableSet_Ioc)
            (fun y hy ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ ?_)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦
              hu_cont.comp ((continuous_const.sub continuous_id).add continuous_const
                ).continuousOn fun y hy ↦ hsub_D (circleMap 0 1 θ) y
                  (mem_closedBall_zero_iff.mpr (by simp [norm_circleMap_zero])) hy)
          have hmem : z - y + circleMap 0 1 θ • v ∈ K :=
            ⟨(θ, y), ⟨Ioc_subset_Icc_self hθ, hy⟩, rfl⟩
          exact (le_csSup hbdd ⟨_, hmem, rfl⟩).trans (le_max_left _ 0)
        exact (hcont.mul (MeasureTheory.contDiff_rescaledMollifier δ
          (MeasureTheory.contDiff_normalizedRadialBump (n := 0))).continuous.continuousOn
          ).integrableOn_compact (isCompact_closedBall 0 δ)
      rw [hLHS, hRHS]
      refine setIntegral_mono_on hint_l hint_r isClosed_closedBall.measurableSet fun y hy ↦ ?_
      exact mul_le_mul_of_nonneg_right (hcirc_y y hy)
        (MeasureTheory.rescaledMollifier_nonneg hδ.1.le
          (fun _ ↦ MeasureTheory.normalizedRadialBump_nonneg _) y)
    have hlevi := (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hUδ_open huδ_c2).mp
      huδ_psh
    refine (isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hUδ_open huδ_c2).mpr
      fun z hz v _ ↦ ?_
    exact Finset.sum_nonneg fun i _ ↦ hlevi z hz (v i)
  have hcr_Uδ : ∀ δ ∈ Ioo (0 : ℝ) (R / 4),
      closedBall w₀ s ⊆ {w : L | z₀ + w.val ∈ Metric.shrunkDomain U δ} := by
    intro δ hδ w hw
    refine Metric.mem_shrunkDomain_iff.mpr ⟨hR_ball (by
      simpa using hsub_ball w 0 hw (mem_closedBall_self (by linarith))), ?_⟩
    rcases eq_or_ne U univ with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hdist : R / 4 ≤ infDist (z₀ + w.val) Uᶜ := by
        refine (le_infDist ?_).mpr fun y hyU ↦ ?_
        · by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
          exact hne hemp
        · have hnot : y ∉ ball (z₀ + w₀.val) R := fun hyB ↦ hyU (hR_ball hyB)
          rw [mem_ball, dist_comm] at hnot; push Not at hnot
          have hww₀ : dist (z₀ + w.val) (z₀ + w₀.val) ≤ R / 2 := by
            rw [dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
            exact (mem_closedBall.mp hw).trans hs.2.le
          have htri := dist_triangle y (z₀ + w.val) (z₀ + w₀.val)
          rw [dist_comm y (z₀ + w.val), dist_comm y (z₀ + w₀.val)] at htri
          linarith
      linarith [hδ.2]
  have hstep : ∀ δ ∈ Ioo (0 : ℝ) (R / 4),
      MeasureTheory.radialMollification φ δ u (z₀ + w₀.val) ≤
        ⨍ w in ball w₀ s, MeasureTheory.radialMollification φ δ u (z₀ + w.val) := fun δ hδ ↦
    subharmonicOn_le_setAverage_ball ((hmol_qsub δ hδ).2 z₀ L hL) hs.1 (hcr_Uδ δ hδ)
  have hlim_lhs : Tendsto (fun δ : ℝ ↦ MeasureTheory.radialMollification φ δ u (z₀ + w₀.val))
      (𝓝[>] 0) (𝓝 (u (z₀ + w₀.val))) :=
    tendsto_radialMollification_normalizedRadialBump_of_continuousOn hU hu_cont hw₀
  obtain ⟨M, hM⟩ := (isCompact_closedBall (z₀ + w₀.val) (3 * R / 4)).exists_bound_of_continuousOn
    (hu_cont.mono fun x hx ↦ hR_ball (by
      rw [mem_ball]; exact (mem_closedBall.mp hx).trans_lt (by linarith)))
  have : IsFiniteMeasure (volume.restrict (ball w₀ s)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall w₀ s).measure_lt_top⟩
  have hlim_rhs : Tendsto
      (fun δ : ℝ ↦ ⨍ w in ball w₀ s, MeasureTheory.radialMollification φ δ u (z₀ + w.val))
      (𝓝[>] 0) (𝓝 (⨍ w in ball w₀ s, u (z₀ + w.val))) := by
    simp_rw [setAverage_eq, smul_eq_mul]
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (ball w₀ s)) (fun _ ↦ max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 4 by positivity)] with δ hδ
      exact (ContinuousOn.comp (hmol_qsub δ hδ).1
        (continuous_const.add continuous_subtypeVal).continuousOn
        (fun w hw ↦ hcr_Uδ δ hδ (ball_subset_closedBall hw))).aestronglyMeasurable
        measurableSet_ball
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 4 by positivity)] with δ hδ
      refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
      rw [Real.norm_eq_abs, MeasureTheory.radialMollification_apply]
      have hbd : ‖∫ y : V, u (z₀ + w.val - y) * MeasureTheory.rescaledMollifier φ δ y‖ ≤
          ∫ y : V, max M 0 * MeasureTheory.rescaledMollifier φ δ y := by
        refine norm_integral_le_of_norm_le
          ((MeasureTheory.integrable_rescaledMollifier hδ.1
            MeasureTheory.integrable_normalizedRadialBump).const_mul (max M 0))
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (MeasureTheory.rescaledMollifier_nonneg hδ.1.le
            (fun _ ↦ MeasureTheory.normalizedRadialBump_nonneg _) y)]
        by_cases hy : δ ≤ ‖y‖
        · rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hδ.1
            (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm) hy,
            mul_zero, mul_zero]
        · push Not at hy
          have hmem : z₀ + w.val - y ∈ closedBall (z₀ + w₀.val) (3 * R / 4) := by
            rw [mem_closedBall, dist_eq_norm]
            calc ‖z₀ + w.val - y - (z₀ + w₀.val)‖ = ‖(w - w₀).val - y‖ := by
                  congr 1; simp only [Submodule.coe_sub]; abel
              _ ≤ ‖w - w₀‖ + ‖y‖ := norm_sub_le _ _
              _ ≤ s + δ := by
                rw [← dist_eq_norm]
                exact add_le_add (mem_ball.mp hw).le hy.le
              _ ≤ R / 2 + R / 4 := add_le_add hs.2.le hδ.2.le
              _ = 3 * R / 4 := by ring
          exact mul_le_mul_of_nonneg_right ((hM _ hmem).trans (le_max_left M 0))
            (MeasureTheory.rescaledMollifier_nonneg hδ.1.le
              (fun _ ↦ MeasureTheory.normalizedRadialBump_nonneg _) y)
      rw [integral_const_mul, MeasureTheory.integral_rescaledMollifier hδ.1,
        MeasureTheory.integral_normalizedRadialBump, mul_one, Real.norm_eq_abs] at hbd
      exact hbd
    · refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
      have hwU : z₀ + w.val ∈ U := hR_ball (by
        rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
        exact lt_trans (mem_ball.mp hw) (hs.2.trans (by linarith)))
      exact tendsto_radialMollification_normalizedRadialBump_of_continuousOn hU hu_cont hwU
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.Eventually.mono (Ioo_mem_nhdsGT (show (0 : ℝ) < R / 4 by positivity))
      fun δ hδ ↦ hstep δ hδ)

end Mollification

/-! ### 4. Concrete Witness -/

section Witness

/-- On `EuclideanSpace ℂ (Fin 2)`, the squared Euclidean norm `z ↦ ‖z‖ ^ 2` is continuous
$q$-subharmonic on `Set.univ` for every `q : ℕ`. -/
theorem isQSubharmonicOn_norm_sq_fin_two (q : ℕ) :
    IsQSubharmonicOn q (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z‖ ^ 2) Set.univ := by
  simpa using isQSubharmonicOn_norm_sq_smul_add q zero_le_one
    (0 : EuclideanSpace ℂ (Fin 2)) 0 Set.univ

end Witness

end Complex
