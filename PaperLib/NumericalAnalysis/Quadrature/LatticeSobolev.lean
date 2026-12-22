module

public import PaperLib.NumericalAnalysis.Quadrature.LatticeCompact
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Sobolev Embedding `W^{d,1}(ℝᵈ) ↪ C₀(ℝᵈ)` and Raviart's Lattice Quadrature Theorem

This module constructs the canonical continuous linear representative operator from the critical
whole-space Sobolev space `TauCeti.Wkp volume ⊤ 1 d` into `C₀(EuclideanSpace ℝ (Fin d), ℝ)`,
proves discrete `ℓ¹(ℤᵈ)` summability and stability of shifted lattice traces on
`TauCeti.Wkp volume ⊤ 1 m` (`d ≤ m`), and establishes Raviart's `O(εᵐ)` Cartesian lattice
quadrature error bound on `W^{m,1}(ℝᵈ)` together with exactness, `d = 1` hat-function, and
subcritical `m = 0 < d` sharpness witnesses.

## Main declarations

- `Quadrature.abs_le_integral_norm_iteratedFDeriv_of_hasCompactSupport`: fundamental theorem of
  calculus supremum bound `|f x| ≤ ∫ y, ‖iteratedFDeriv ℝ d f y‖` for `f ∈ C_c^d(ℝᵈ)`.
- `Quadrature.sobolevContinuousRep`, `Quadrature.sobolevRepWkp`: canonical continuous linear
  representative operators `W^{d,1}(ℝᵈ) →L[ℝ] C₀(ℝᵈ)` and `W^{m,1}(ℝᵈ) →L[ℝ] C₀(ℝᵈ)` (`d ≤ m`),
  with `Quadrature.norm_sobolevContinuousRep_le`, `Quadrature.sobolevContinuousRep_ofTestFunction`,
  `Quadrature.value_ae_eq_sobolevContinuousRep`, `Quadrature.eq_sobolevContinuousRep_of_ae_eq`,
  `Quadrature.norm_sobolevRepWkp_le`, and `Quadrature.value_ae_eq_sobolevRepWkp`.
- `Quadrature.summable_sobolevRepWkp_latticePoint`, `Quadrature.latticeSum_abs_sobolevRepWkp_le`:
  summability and `(1 + ε)ᵈ ‖u‖_{W^{m,1}}` bound for shifted lattice traces.
- `Quadrature.raviart_latticeQuadrature_wkp`, `Quadrature.raviart_latticeQuadrature_wkp_lt`,
  `Quadrature.raviart_latticeQuadrature_wkp_exists`: Raviart's `(2ᵈ - 1) εᵐ ‖u‖_{W^{m,1}}`
  quadrature error theorem on `W^{m,1}(ℝᵈ)` (`d ≤ m` and `d < m`).
- `Quadrature.periodic_const_quadrature_exact`, `Quadrature.dim_one_hat_quadrature_witness`,
  `Quadrature.subcritical_lattice_trace_unbounded_witness`: exactness, `d = 1` hat witness, and
  `m = 0 < d` subcritical sharpness witness.

## References

* Rafael Bailo, Julie Binard, Pierre Degond, Pascal Noble, *A Particle method for stationary
  transport equations*, arXiv:2511.08774 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Quadrature

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ZeroAtInfty Topology ENNReal

/-! ### 1. Fundamental Theorem of Calculus Supremum Bound on `C_c^d(ℝᵈ)` -/

/-- **Fundamental theorem of calculus supremum bound.** Every `f ∈ C_c^d(ℝᵈ)` satisfies
`|f x| ≤ ∫ y, ‖iteratedFDeriv ℝ d f y‖` for all `x ∈ ℝᵈ`. -/
theorem abs_le_integral_norm_iteratedFDeriv_of_hasCompactSupport :
    ∀ {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ d f → HasCompactSupport f → ∀ x : EuclideanSpace ℝ (Fin d),
        |f x| ≤ ∫ y, ‖iteratedFDeriv ℝ d f y‖
  | 0, f, _, _, x => by
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 := by
        have h1 := volume_real_unitCube 0
        have hu : unitCube 0 = Set.univ := by ext y; simp [mem_unitCube_iff]
        rwa [hu] at h1
      have hint : ∫ y : EuclideanSpace ℝ (Fin 0), ‖iteratedFDeriv ℝ 0 f y‖ = |f 0| := by
        have hcon : (fun y : EuclideanSpace ℝ (Fin 0) ↦ ‖iteratedFDeriv ℝ 0 f y‖) =
            fun _ ↦ |f 0| := by
          ext y
          rw [Subsingleton.elim y 0, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        rw [hcon, integral_const, hvol, one_smul]
      linarith
  | n + 1, f, hf_cd, hf_cs, x => by
      let e := EuclideanSpace.consEquivL ℝ n
      let z₀ : EuclideanSpace ℝ (Fin n) := (e.symm x).2
      let x₀ : ℝ := (e.symm x).1
      have hx_eq : e (x₀, z₀) = x := e.apply_symm_apply x
      let i₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      have hi₂_norm : ‖i₂‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
        have hw : i₂ w = e ((0 : ℝ), w) := rfl
        rw [hw, one_mul]
        have hsq : ‖e ((0 : ℝ), w)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
          have h0 : e ((0 : ℝ), w) 0 = 0 := EuclideanSpace.consEquivL_apply_zero ((0 : ℝ), w)
          have hs : ∀ j : Fin n, e ((0 : ℝ), w) j.succ = w j :=
            EuclideanSpace.consEquivL_apply_succ ((0 : ℝ), w)
          simp [h0, hs]
        nlinarith [norm_nonneg (e ((0 : ℝ), w)), norm_nonneg w]
      let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := e (1, 0)
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
          have h0 : e₀ 0 = 1 := EuclideanSpace.consEquivL_apply_zero (1, 0)
          have hs : ∀ j : Fin n, e₀ j.succ = 0 := fun j ↦
            EuclideanSpace.consEquivL_apply_succ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) j
          simp [h0, hs]
        nlinarith [norm_nonneg e₀]
      let df₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ fderiv ℝ f y e₀
      have hdf₀_cd : ContDiff ℝ n df₀ := by
        have hf1 : ContDiff ℝ ((n : ℕ∞) + 1) f := by exact_mod_cast hf_cd
        exact ((ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.comp (hf1.fderiv_right le_rfl))
      have hdf₀_cs : HasCompactSupport df₀ := by
        refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun y hy ↦ ?_
        exact support_fderiv_subset ℝ (fun h0 ↦ hy (by simp [df₀, h0]))
      obtain ⟨R₀, hR₀⟩ := hf_cs.isCompact.isBounded.subset_closedBall 0
      let R : ℝ := max R₀ |x₀| + 1
      have hR_lt : -R ≤ x₀ := by
        have : -|x₀| ≤ x₀ := neg_abs_le x₀
        have : |x₀| ≤ max R₀ |x₀| := le_max_right _ _
        linarith
      have he_fst_le : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin n)), |s| ≤ ‖e (s, w)‖ := by
        intro s w
        have h0 : e (s, w) 0 = s := EuclideanSpace.consEquivL_apply_zero (s, w)
        simpa [h0, Real.norm_eq_abs] using PiLp.norm_apply_le (e (s, w)) 0
      have he_snd_le : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin n)), ‖w‖ ≤ ‖e (s, w)‖ := by
        intro s w
        have hle : ‖w‖ ^ 2 ≤ ‖e (s, w)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
          have hs : ∀ j : Fin n, e (s, w) j.succ = w j :=
            EuclideanSpace.consEquivL_apply_succ (s, w)
          simp only [hs, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg (e (s, w) 0)]
        nlinarith [norm_nonneg w, norm_nonneg (e (s, w))]
      have hf_negR : f (e (-R, z₀)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hnorm : ‖e (-R, z₀)‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
        have hge : R ≤ ‖e (-R, z₀)‖ := by
          have := he_fst_le (-R) z₀
          rwa [abs_neg, abs_of_pos (by linarith [abs_nonneg x₀, le_max_right R₀ |x₀|] : 0 < R)]
            at this
        have : R₀ < R := lt_of_le_of_lt (le_max_left R₀ |x₀|) (by linarith)
        linarith
      have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (e (s, z₀))) (df₀ (e (t, z₀))) t := by
        intro t
        have hf_diff : DifferentiableAt ℝ f (e (t, z₀)) :=
          (hf_cd.differentiable (by exact_mod_cast Nat.succ_ne_zero n)).differentiableAt
        have hpath : HasDerivAt (fun s : ℝ ↦ e (s, z₀)) e₀ t := by
          have heq : (fun s : ℝ ↦ e (s, z₀)) = fun s ↦ e (0, z₀) + s • e₀ := by
            ext s j
            rw [← map_smul, ← map_add]
            simp
          rw [heq]
          simpa using ((hasDerivAt_id' t).smul_const e₀).const_add (e (0, z₀))
        exact hf_diff.hasFDerivAt.comp_hasDerivAt t hpath
      have hftc : f x = ∫ t in (-R)..x₀, df₀ (e (t, z₀)) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := -R) (b := x₀)
          (fun t _ ↦ hline_deriv t)
          ((hdf₀_cd.continuous.comp (e.continuous.comp
            (continuous_id.prodMk continuous_const))).intervalIntegrable (-R) x₀)
        rw [← hx_eq]
        linarith [hf_negR]
      have h1d_int : Integrable (fun t : ℝ ↦ |df₀ (e (t, z₀))|) := by
        obtain ⟨R₁, hR₁⟩ := hdf₀_cs.isCompact.isBounded.subset_closedBall 0
        have hcs : HasCompactSupport (fun t : ℝ ↦ |df₀ (e (t, z₀))|) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R₁)
            fun t ht ↦ ?_
          rw [Function.mem_support] at ht
          have hmem : e (t, z₀) ∈ tsupport df₀ :=
            subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ ht (by simp [h0]))
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
          exact (he_fst_le t z₀).trans (mem_closedBall_zero_iff.mp (hR₁ hmem))
        exact (hdf₀_cd.continuous.comp
          (e.continuous.comp (continuous_id.prodMk continuous_const))
            ).abs.integrable_of_hasCompactSupport hcs
      have hx_le : |f x| ≤ ∫ t : ℝ, |df₀ (e (t, z₀))| := by
        rw [hftc]
        calc |∫ t in (-R)..x₀, df₀ (e (t, z₀))|
            ≤ ∫ t in (-R)..x₀, |df₀ (e (t, z₀))| :=
              intervalIntegral.abs_integral_le_integral_abs hR_lt
          _ = ∫ t in Set.Ioc (-R) x₀, |df₀ (e (t, z₀))| :=
              intervalIntegral.integral_of_le hR_lt
          _ ≤ ∫ t : ℝ, |df₀ (e (t, z₀))| :=
              setIntegral_le_integral h1d_int (ae_of_all _ fun _ ↦ abs_nonneg _)
      have hslice_le : ∀ t : ℝ,
          |df₀ (e (t, z₀))| ≤ ∫ w : EuclideanSpace ℝ (Fin n),
            ‖iteratedFDeriv ℝ (n + 1) f (e (t, w))‖ := by
        intro t
        let gt : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ df₀ (e (t, w))
        have hgt_eq : gt = fun w ↦ df₀ (e (t, 0) + i₂ w) := by
          ext w; simp only [gt, i₂, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, ← map_add,
            Prod.mk_add_mk, add_zero, zero_add]
        have hgt_cd : ContDiff ℝ n gt := by
          rw [hgt_eq]
          exact hdf₀_cd.comp (contDiff_const.add i₂.contDiff)
        have hgt_cs : HasCompactSupport gt := by
          obtain ⟨R₁, hR₁⟩ := hdf₀_cs.isCompact.isBounded.subset_closedBall 0
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₁)
            fun w hw ↦ ?_
          rw [Function.mem_support] at hw
          have hmem : e (t, w) ∈ tsupport df₀ := subset_tsupport _ (Function.mem_support.mpr hw)
          rw [mem_closedBall_zero_iff]
          exact (he_snd_le t w).trans (mem_closedBall_zero_iff.mp (hR₁ hmem))
        have hslice_cs : HasCompactSupport
            (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖iteratedFDeriv ℝ (n + 1) f (e (t, w))‖) := by
          obtain ⟨R₂, hR₂⟩ :=
            (hf_cs.iteratedFDeriv (𝕜 := ℝ) (n + 1)).isCompact.isBounded.subset_closedBall 0
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₂)
            fun w hw ↦ ?_
          rw [Function.mem_support] at hw
          have hmem : e (t, w) ∈ tsupport (iteratedFDeriv ℝ (n + 1) f) :=
            subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ hw (by simp [h0]))
          rw [mem_closedBall_zero_iff]
          exact (he_snd_le t w).trans (mem_closedBall_zero_iff.mp (hR₂ hmem))
        have hih := abs_le_integral_norm_iteratedFDeriv_of_hasCompactSupport hgt_cd hgt_cs z₀
        refine hih.trans ?_
        refine integral_mono
          ((hgt_cd.continuous_iteratedFDeriv le_rfl).norm.integrable_of_hasCompactSupport
            (hgt_cs.iteratedFDeriv (𝕜 := ℝ) n).norm)
          (((hf_cd.continuous_iteratedFDeriv le_rfl).norm.comp
            (e.continuous.comp (continuous_const.prodMk continuous_id))
            ).integrable_of_hasCompactSupport hslice_cs)
          fun w ↦ ?_
        have h1 : ‖iteratedFDeriv ℝ n gt w‖ ≤ ‖iteratedFDeriv ℝ n df₀ (e (t, w))‖ := by
          let df_shift : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u ↦ df₀ (e (t, 0) + u)
          have hs_cd : ContDiff ℝ n df_shift := hdf₀_cd.comp (contDiff_const.add contDiff_id)
          have hgt_comp : gt = df_shift ∘ i₂ := by
            rw [hgt_eq]; rfl
          rw [hgt_comp, i₂.iteratedFDeriv_comp_right hs_cd w le_rfl]
          have hcomp_le := (iteratedFDeriv ℝ n df_shift (i₂ w)).norm_compContinuousLinearMap_le
            (fun _ : Fin n ↦ i₂)
          have hprod_le : (∏ _i : Fin n, ‖i₂‖) ≤ 1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hi₂_norm
          have hshift_eq : iteratedFDeriv ℝ n df_shift (i₂ w) =
              iteratedFDeriv ℝ n df₀ (e (t, 0) + i₂ w) :=
            iteratedFDeriv_comp_add_left n (e (t, 0)) (i₂ w)
          have he_add : e (t, 0) + i₂ w = e (t, w) := by
            simp only [i₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
              ContinuousLinearEquiv.coe_coe, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
          rw [hshift_eq, he_add]
          rw [hshift_eq, he_add] at hcomp_le
          exact hcomp_le.trans (mul_le_of_le_one_right (norm_nonneg _) hprod_le)
        have h2 : ‖iteratedFDeriv ℝ n df₀ (e (t, w))‖ ≤
            ‖iteratedFDeriv ℝ (n + 1) f (e (t, w))‖ := by
          have hmin : minSmoothness ℝ (n + 1) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by simp
          have hle := hf_cd.norm_iteratedFDeriv_fderiv_apply_le (i := n) hmin e₀ (e (t, w))
          simpa [df₀, he₀_norm] using hle
        exact h1.trans h2
      have hH_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          ‖iteratedFDeriv ℝ (n + 1) f (e p)‖) :=
        ((hf_cd.continuous_iteratedFDeriv le_rfl).norm.comp e.continuous
          ).integrable_of_hasCompactSupport
            ((hf_cs.iteratedFDeriv (𝕜 := ℝ) (n + 1)).norm.comp_homeomorph e.toHomeomorph)
      have hfub : ∫ t : ℝ, ∫ w : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ (n + 1) f (e (t, w))‖ =
          ∫ y : EuclideanSpace ℝ (Fin (n + 1)), ‖iteratedFDeriv ℝ (n + 1) f y‖ := by
        rw [← integral_prod _ hH_int]
        exact (EuclideanSpace.measurePreserving_consEquivL n).integral_comp
          e.toHomeomorph.measurableEmbedding (fun y ↦ ‖iteratedFDeriv ℝ (n + 1) f y‖)
      exact hx_le.trans ((integral_mono h1d_int hH_int.integral_prod_left hslice_le).trans_eq hfub)

/-! ### 2. Continuous Representative `W^{d,1}(ℝᵈ) →L[ℝ] C₀(ℝᵈ)` -/

private def testFunctionToZeroAtInftyₗ (d : ℕ) :
    TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ →ₗ[ℝ]
      C₀(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun φ :=
    { toFun := φ
      continuous_toFun := φ.contDiff.continuous
      zero_at_infty' := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro V hV
        have h0 : (0 : ℝ) ∈ V := mem_of_mem_nhds hV
        refine Filter.mem_cocompact.mpr ⟨tsupport φ, φ.hasCompactSupport, fun x hx ↦ ?_⟩
        rw [Set.mem_compl_iff] at hx
        change φ x ∈ V
        rw [image_eq_zero_of_notMem_tsupport hx]
        exact h0 }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

private theorem norm_testFunctionToZeroAtInftyₗ_le (d : ℕ)
    (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ‖testFunctionToZeroAtInftyₗ d φ‖ ≤
      ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d φ‖ := by
  let u := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d φ
  have hcd : ContDiff ℝ d (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    φ.contDiff.of_le (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))
  have hae_top : (TauCeti.Wkp.value d u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae 1 φ
  have hlp :=
    TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn d u hcd.contDiffOn hae_top d le_rfl
  have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
    simp
  rw [hres, MeasureTheory.lpNorm_one_eq_integral_norm
    (hcd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable] at hlp
  rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg u)]
  intro x
  have hpt := abs_le_integral_norm_iteratedFDeriv_of_hasCompactSupport hcd φ.hasCompactSupport x
  change |φ x| ≤ ‖u‖
  exact hpt.trans hlp

/-- **Canonical continuous representative operator**
`W^{d,1}(ℝᵈ) →L[ℝ] C₀(ℝᵈ)` obtained by extending `C_c^∞(ℝᵈ) ↪ C₀(ℝᵈ)` by density. -/
def sobolevContinuousRep (d : ℕ) :
    TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 d →L[ℝ]
      C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  LinearMap.extendOfNorm (testFunctionToZeroAtInftyₗ d)
    (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d)

/-- On test functions `φ ∈ 𝓓(⊤, ℝ)`, `sobolevContinuousRep d` evaluates pointwise to `φ`. -/
@[simp]
theorem sobolevContinuousRep_ofTestFunction (d : ℕ)
    (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevContinuousRep d
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d φ) x = φ x := by
  have hd : DenseRange (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) d) :=
    TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.one_ne_top d
  have heq := LinearMap.extendOfNorm_eq (f := testFunctionToZeroAtInftyₗ d) hd
    ⟨1, fun ψ ↦ by simpa only [one_mul] using norm_testFunctionToZeroAtInftyₗ_le d ψ⟩ φ
  exact DFunLike.congr_fun heq x

/-- Norm bound `‖sobolevContinuousRep d u‖ ≤ ‖u‖` for every `u ∈ W^{d,1}(ℝᵈ)`. -/
theorem norm_sobolevContinuousRep_le (d : ℕ)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 d) :
    ‖sobolevContinuousRep d u‖ ≤ ‖u‖ := by
  have hd : DenseRange (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) d) :=
    TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.one_ne_top d
  have hle := LinearMap.norm_extendOfNorm_apply_le (f := testFunctionToZeroAtInftyₗ d) hd 1
    (fun ψ ↦ by simpa only [one_mul] using norm_testFunctionToZeroAtInftyₗ_le d ψ) u
  rw [one_mul] at hle
  exact hle

/-- Almost-everywhere agreement `(Wkp.value d u : ℝᵈ → ℝ) =ᵐ[volume] sobolevContinuousRep d u`. -/
theorem value_ae_eq_sobolevContinuousRep (d : ℕ)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 d) :
    (TauCeti.Wkp.value d u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (sobolevContinuousRep d u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hd : DenseRange (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) d) :=
    TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.one_ne_top d
  obtain ⟨φ, hφ_mem, hφ⟩ := mem_closure_iff_seq_limit.mp (by rw [hd.closure_range]; trivial :
    u ∈ closure (Set.range (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) d)))
  choose ψ hψ using hφ_mem
  have hψ_tend : Tendsto (fun n ↦ TauCeti.Wkp.ofTestFunctionₗ
      (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) atTop (𝓝 u) := by
    simpa only [hψ] using hφ
  have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
    simp
  have hval_tend : Tendsto (fun n ↦ TauCeti.Wkp.value d (TauCeti.Wkp.ofTestFunctionₗ
      (mu := volume) (Omega := ⊤) (p := 1) d (ψ n))) atTop (𝓝 (TauCeti.Wkp.value d u)) := by
    have hcomp := (TauCeti.Wkp.valueL d).continuous.tendsto u |>.comp hψ_tend
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using hcomp
  have hrep_tend : Tendsto (fun n ↦ sobolevContinuousRep d (TauCeti.Wkp.ofTestFunctionₗ
      (mu := volume) (Omega := ⊤) (p := 1) d (ψ n))) atTop (𝓝 (sobolevContinuousRep d u)) :=
    (sobolevContinuousRep d).continuous.tendsto u |>.comp hψ_tend
  -- Show a.e. equality on every ball `ball 0 (N + 1)`, whose countable union is `Set.univ`.
  have hcov : (⋃ N : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (N + 1 : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    exact ⟨⌈‖x‖⌉₊, lt_of_le_of_lt (Nat.le_ceil ‖x‖) (by linarith)⟩
  let valFn : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.Wkp.value d u
  let repFn : EuclideanSpace ℝ (Fin d) → ℝ := sobolevContinuousRep d u
  change ∀ᵐ x ∂volume, valFn x = repFn x
  rw [← Measure.restrict_univ (μ := volume), ← hcov, MeasureTheory.ae_restrict_iUnion_iff]
  intro N
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (N + 1 : ℝ)
  have hB_fin : volume B < (⊤ : ℝ≥0∞) := MeasureTheory.measure_ball_lt_top
  have h1 : Tendsto (fun n ↦ eLpNorm ((ψ n : EuclideanSpace ℝ (Fin d) → ℝ) - valFn)
      1 (volume.restrict B)) atTop (𝓝 0) := by
    have hL1 : Tendsto (fun n ↦ ‖TauCeti.Wkp.value d (TauCeti.Wkp.ofTestFunctionₗ
        (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - TauCeti.Wkp.value d u‖)
        atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hval_tend
    have hL1_enn : Tendsto (fun n ↦ ENNReal.ofReal
        ‖TauCeti.Wkp.value d (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - TauCeti.Wkp.value d u‖)
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hL1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_enn
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hae_n : ((TauCeti.Wkp.value d (TauCeti.Wkp.ofTestFunctionₗ
        (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) : EuclideanSpace ℝ (Fin d) → ℝ) -
        valFn) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))]
        (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) - valFn := by
      have hval_eq := TauCeti.Wkp.value_ofTestFunctionₗ
        (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 1 (ψ n)]
        with y hy
      simp only [Pi.sub_apply, hval_eq, hy]
    have hnorm_eq : ‖TauCeti.Wkp.value d (TauCeti.Wkp.ofTestFunctionₗ
        (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - TauCeti.Wkp.value d u‖ =
        (eLpNorm ((ψ n : EuclideanSpace ℝ (Fin d) → ℝ) - valFn) 1 volume).toReal := by
      rw [MeasureTheory.Lp.norm_def]
      congr 1
      have hcoe := MeasureTheory.Lp.coeFn_sub
        (TauCeti.Wkp.value d (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)))
        (TauCeti.Wkp.value d u)
      rw [eLpNorm_congr_ae (hcoe.trans hae_n), hres]
    have hfin_eLp : eLpNorm ((ψ n : EuclideanSpace ℝ (Fin d) → ℝ) - valFn) 1 volume ≠ ⊤ := by
      have hm1 : MemLp (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) 1 volume :=
        memLp_one_iff_integrable.mpr ((ψ n).contDiff.continuous.integrable_of_hasCompactSupport
          (ψ n).hasCompactSupport)
      have hm2 : MemLp valFn 1 volume := by
        simpa [valFn, hres] using MeasureTheory.Lp.memLp (TauCeti.Wkp.value d u)
      exact (hm1.sub hm2).eLpNorm_lt_top.ne
    rw [hnorm_eq, ENNReal.ofReal_toReal hfin_eLp]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h2 : Tendsto (fun n ↦ eLpNorm ((ψ n : EuclideanSpace ℝ (Fin d) → ℝ) - repFn)
      1 (volume.restrict B)) atTop (𝓝 0) := by
    have hunif : Tendsto (fun n ↦ ‖sobolevContinuousRep d (TauCeti.Wkp.ofTestFunctionₗ
        (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - sobolevContinuousRep d u‖)
        atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hrep_tend
    have hunif_enn : Tendsto (fun n ↦ ENNReal.ofReal
        ‖sobolevContinuousRep d (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - sobolevContinuousRep d u‖)
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hunif
    have hzero : Tendsto (fun n ↦ volume B * ENNReal.ofReal
        (‖sobolevContinuousRep d (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - sobolevContinuousRep d u‖))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hunif_enn (Or.inr hB_fin.ne)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hbound : ∀ y, ‖((ψ n : EuclideanSpace ℝ (Fin d) → ℝ) - repFn) y‖ ≤
        ‖sobolevContinuousRep d (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - sobolevContinuousRep d u‖ := by
      intro y
      have hpt := ZeroAtInftyContinuousMap.norm_coe_le_norm
        (sobolevContinuousRep d (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) - sobolevContinuousRep d u) y
      simpa [repFn, sobolevContinuousRep_ofTestFunction] using hpt
    have hmeas : AEStronglyMeasurable
        ((ψ n : EuclideanSpace ℝ (Fin d) → ℝ) - repFn) (volume.restrict B) :=
      ((ψ n).contDiff.continuous.sub (sobolevContinuousRep d u).continuous).aestronglyMeasurable
    simpa [Measure.restrict_apply_univ] using
      MeasureTheory.eLpNorm_le_of_ae_bound (p := 1) hmeas (Filter.Eventually.of_forall hbound)
  exact MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub one_ne_zero le_rfl h1 h2

/-- Any continuous function agreeing a.e. with `Wkp.value d u` equals `sobolevContinuousRep d u`
everywhere. -/
theorem eq_sobolevContinuousRep_of_ae_eq {d : ℕ}
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (hae : (TauCeti.Wkp.value d u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g) :
    g = sobolevContinuousRep d u :=
  (hg.ae_eq_iff_eq volume (sobolevContinuousRep d u).continuous).mp
    (hae.symm.trans (value_ae_eq_sobolevContinuousRep d u))

/-! ### 3. Higher-Order Inclusion `W^{m,1}(ℝᵈ) →L[ℝ] C₀(ℝᵈ)` and Summable Lattice Trace -/

private def lowerOrderIterL (d : ℕ) :
    ∀ k : ℕ, TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 (d + k) →L[ℝ]
      TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 d
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (lowerOrderIterL d k).comp (TauCeti.Wkp.lowerOrderL (d + k))

private def castOrderCLM (d : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m₁ →L[ℝ]
      TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m₂ :=
  h ▸ ContinuousLinearMap.id ℝ _

private theorem norm_castOrderCLM_eq (d : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m₁) :
    ‖castOrderCLM d h u‖ = ‖u‖ := by subst h; rfl

private theorem value_castOrderCLM (d : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m₁) :
    TauCeti.Wkp.value m₂ (castOrderCLM d h u) = TauCeti.Wkp.value m₁ u := by subst h; rfl

private theorem norm_lowerOrderIterL_le (d : ℕ) :
    ∀ (k : ℕ) (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 (d + k)),
      ‖lowerOrderIterL d k u‖ ≤ ‖u‖
  | 0, _ => le_rfl
  | k + 1, u => by
      change ‖(lowerOrderIterL d k) ((TauCeti.Wkp.lowerOrderL (d + k)) u)‖ ≤ ‖u‖
      rw [TauCeti.Wkp.lowerOrderL_apply]
      exact (norm_lowerOrderIterL_le d k _).trans (TauCeti.Wkp.norm_lowerOrder_le (d + k) u)

private theorem value_succ_cast {d m₁ m₂ : ℕ} (h : m₁ = m₂ + 1)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m₁) :
    TauCeti.Wkp.value m₁ u =
      TauCeti.Wkp.value m₂ (TauCeti.Wkp.lowerOrder m₂ (castOrderCLM d h u)) := by
  subst h
  exact TauCeti.Wkp.value_succ m₂ u

private theorem lowerOrder_castOrderCLM {d m : ℕ} {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm₁ : m + 1 = m₁)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m₁) :
    TauCeti.Wkp.lowerOrder m (castOrderCLM d hm₁.symm u) =
      TauCeti.Wkp.lowerOrder m (castOrderCLM d (hm₁.trans h).symm (castOrderCLM d h u)) := by
  subst h; subst hm₁; rfl

private theorem value_lowerOrderIterL (d : ℕ) :
    ∀ (k : ℕ) (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 (d + k)),
      TauCeti.Wkp.value d (lowerOrderIterL d k u) = TauCeti.Wkp.value (d + k) u
  | 0, _ => rfl
  | k + 1, u => by
      change TauCeti.Wkp.value d ((lowerOrderIterL d k) ((TauCeti.Wkp.lowerOrderL (d + k)) u)) =
        TauCeti.Wkp.value (d + (k + 1)) u
      rw [TauCeti.Wkp.lowerOrderL_apply, value_lowerOrderIterL d k]
      have hcast : ∀ {n : ℕ} (hn : n = d + k + 1)
          (v : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 n),
          TauCeti.Wkp.value (d + k) (TauCeti.Wkp.lowerOrder (d + k) (castOrderCLM d hn v)) =
            TauCeti.Wkp.value n v := by
        intro n hn v
        subst hn
        exact (TauCeti.Wkp.value_succ (d + k) v).symm
      -- Note `d + (k + 1)` and `d + k + 1` are definitionally equal in `ℕ`!
      exact (TauCeti.Wkp.value_succ (d + k) u).symm

/-- **Continuous representative operator on `W^{m,1}(ℝᵈ)` (`d ≤ m`).** -/
def sobolevRepWkp {d m : ℕ} (hm : d ≤ m) :
    TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m →L[ℝ]
      C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  (sobolevContinuousRep d).comp
    ((lowerOrderIterL d (m - d)).comp (castOrderCLM d (Nat.add_sub_of_le hm).symm))

/-- Norm bound `‖sobolevRepWkp hm u‖ ≤ ‖u‖` for `u ∈ W^{m,1}(ℝᵈ)` (`d ≤ m`). -/
theorem norm_sobolevRepWkp_le {d m : ℕ} (hm : d ≤ m)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m) :
    ‖sobolevRepWkp hm u‖ ≤ ‖u‖ := by
  let ud := (lowerOrderIterL d (m - d)) (castOrderCLM d (Nat.add_sub_of_le hm).symm u)
  have heq : sobolevRepWkp hm u = sobolevContinuousRep d ud := rfl
  rw [heq]
  exact (norm_sobolevContinuousRep_le d ud).trans
    ((norm_lowerOrderIterL_le d (m - d) _).trans_eq
      (norm_castOrderCLM_eq d (Nat.add_sub_of_le hm).symm u))

/-- Almost-everywhere agreement `(Wkp.value m u : ℝᵈ → ℝ) =ᵐ[volume] sobolevRepWkp hm u`. -/
theorem value_ae_eq_sobolevRepWkp {d m : ℕ} (hm : d ≤ m)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m) :
    (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (sobolevRepWkp hm u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  let ud := (lowerOrderIterL d (m - d)) (castOrderCLM d (Nat.add_sub_of_le hm).symm u)
  have hv : TauCeti.Wkp.value m u = TauCeti.Wkp.value d ud := by
    dsimp [ud]
    rw [value_lowerOrderIterL, value_castOrderCLM]
  have heq : sobolevRepWkp hm u = sobolevContinuousRep d ud := rfl
  rw [hv, heq]
  exact value_ae_eq_sobolevContinuousRep d ud

private theorem sobolevRepWkp_ofTestFunction {d m : ℕ} (hm : d ≤ m)
    (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    (sobolevRepWkp hm (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) m φ) :
      EuclideanSpace ℝ (Fin d) → ℝ) = φ := by
  let u := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) m φ
  have hae_top : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae 1 φ
  have hae1 : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa using hae_top
  exact ((sobolevRepWkp hm u).continuous.ae_eq_iff_eq volume φ.contDiff.continuous).mp
    ((value_ae_eq_sobolevRepWkp hm u).symm.trans hae1)

private theorem finset_sum_abs_sobolevContinuousRep_le (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 d)
    (x : EuclideanSpace ℝ (Fin d)) (F : Finset (Fin d → ℤ)) :
    ∑ k ∈ F, ε ^ d * |sobolevContinuousRep d u (x + latticePoint d ε k)| ≤
      (1 + ε) ^ d * ‖u‖ := by
  have hd : DenseRange (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) d) :=
    TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.one_ne_top d
  obtain ⟨φ, hφ_mem, hφ⟩ := mem_closure_iff_seq_limit.mp (by rw [hd.closure_range]; trivial :
    u ∈ closure (Set.range (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) d)))
  choose ψ hψ using hφ_mem
  have hψ_tend : Tendsto (fun n ↦ TauCeti.Wkp.ofTestFunctionₗ
      (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)) atTop (𝓝 u) := by
    simpa only [hψ] using hφ
  have hterm_psi : ∀ n : ℕ,
      ∑ k ∈ F, ε ^ d * |(ψ n : EuclideanSpace ℝ (Fin d) → ℝ) (x + latticePoint d ε k)| ≤
        (1 + ε) ^ d *
          ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)‖ := by
    intro n
    let un := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)
    have hcd : ContDiff ℝ d (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (ψ n).contDiff.of_le (by exact_mod_cast (le_top : (d : ℕ∞) ≤ ⊤))
    have hsum_fn := Summable.sum_le_tsum F
      (fun k _ ↦ mul_nonneg (pow_nonneg hε.le d) (abs_nonneg _))
      ((summable_latticePoint_of_hasCompactSupport hε (ψ n).hasCompactSupport x).abs.mul_left
        (ε ^ d))
    have hlat := latticeSum_abs_le_of_contDiff_hasCompactSupport hε hcd (ψ n).hasCompactSupport x
    have hae_top : (TauCeti.Wkp.value d un : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))]
        (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [TauCeti.Wkp.value_ofTestFunctionₗ]; exact TauCeti.testFunctionLp_apply_ae 1 (ψ n)
    have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
      simp
    have hlp : ∀ r ∈ Finset.range (d + 1),
        ∫ y, ‖iteratedFDeriv ℝ r (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ≤ ‖un‖ := by
      intro r hr
      have hle := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn d un hcd.contDiffOn hae_top
        r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      rwa [hres, MeasureTheory.lpNorm_one_eq_integral_norm
        ((hcd.of_le (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
          ).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable] at hle
    have hbinom : ∑ r ∈ Finset.range (d + 1), (d.choose r : ℝ) * ε ^ r = (1 + ε) ^ d := by
      rw [add_comm 1 ε, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    calc ∑ k ∈ F, ε ^ d * |(ψ n : EuclideanSpace ℝ (Fin d) → ℝ) (x + latticePoint d ε k)|
        ≤ ∑ r ∈ Finset.range (d + 1),
            ((d.choose r : ℝ) * ε ^ r *
              ∫ y, ‖iteratedFDeriv ℝ r (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) y‖) :=
          hsum_fn.trans hlat
      _ ≤ ∑ r ∈ Finset.range (d + 1), ((d.choose r : ℝ) * ε ^ r * ‖un‖) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hlp r hr)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε.le r))
      _ = (1 + ε) ^ d * ‖un‖ := by rw [← Finset.sum_mul, hbinom]
  have hLHS : Tendsto (fun n ↦ ∑ k ∈ F, ε ^ d *
      |(ψ n : EuclideanSpace ℝ (Fin d) → ℝ) (x + latticePoint d ε k)|) atTop
      (𝓝 (∑ k ∈ F, ε ^ d * |sobolevContinuousRep d u (x + latticePoint d ε k)|)) := by
    refine tendsto_finsetSum F fun k _ ↦ ?_
    have hcomp := ((ZeroAtInftyContinuousMap.evalCLM ℝ (x + latticePoint d ε k)
      ).continuous.tendsto _).comp ((sobolevContinuousRep d).continuous.tendsto u |>.comp hψ_tend)
    have hpt : Tendsto (fun n ↦ sobolevContinuousRep d
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d (ψ n))
        (x + latticePoint d ε k)) atTop
        (𝓝 (sobolevContinuousRep d u (x + latticePoint d ε k))) := by
      simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using hcomp
    simpa only [sobolevContinuousRep_ofTestFunction] using hpt.abs.const_mul (ε ^ d)
  have hRHS : Tendsto (fun n ↦ (1 + ε) ^ d *
      ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) d (ψ n)‖) atTop
      (𝓝 ((1 + ε) ^ d * ‖u‖)) :=
    (hψ_tend.norm).const_mul ((1 + ε) ^ d)
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hterm_psi)

/-- **Summability of shifted lattice traces on `W^{m,1}(ℝᵈ)` (`d ≤ m`).** -/
theorem summable_sobolevRepWkp_latticePoint {d m : ℕ} (hm : d ≤ m) {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : Fin d → ℤ ↦ |sobolevRepWkp hm u (x + latticePoint d ε k)|) := by
  let ud := (lowerOrderIterL d (m - d)) (castOrderCLM d (Nat.add_sub_of_le hm).symm u)
  refine summable_of_sum_le (c := (ε ^ d)⁻¹ * ((1 + ε) ^ d * ‖ud‖)) (fun _ ↦ abs_nonneg _)
    fun F ↦ ?_
  have h := finset_sum_abs_sobolevContinuousRep_le d hε ud x F
  rw [← Finset.mul_sum] at h
  have heq : sobolevRepWkp hm u = sobolevContinuousRep d ud := rfl
  rw [heq]
  exact (le_inv_mul_iff₀ (pow_pos hε d)).mpr h

/-- **Discrete `ℓ¹(ℤᵈ)` lattice-trace bound on `W^{m,1}(ℝᵈ)` (`d ≤ m`).** -/
theorem latticeSum_abs_sobolevRepWkp_le {d m : ℕ} (hm : d ≤ m) {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑' k : Fin d → ℤ, ε ^ d * |sobolevRepWkp hm u (x + latticePoint d ε k)| ≤
      (1 + ε) ^ d * ‖u‖ := by
  let ud := (lowerOrderIterL d (m - d)) (castOrderCLM d (Nat.add_sub_of_le hm).symm u)
  have hsum :
      Summable (fun k : Fin d → ℤ ↦ ε ^ d * |sobolevRepWkp hm u (x + latticePoint d ε k)|) :=
    (summable_sobolevRepWkp_latticePoint hm hε u x).mul_left (ε ^ d)
  have hud_le : ‖ud‖ ≤ ‖u‖ :=
    (norm_lowerOrderIterL_le d (m - d) _).trans_eq
      (norm_castOrderCLM_eq d (Nat.add_sub_of_le hm).symm u)
  have heq : sobolevRepWkp hm u = sobolevContinuousRep d ud := rfl
  refine (hsum.tsum_le_of_sum_le fun F ↦ ?_).trans
    (mul_le_mul_of_nonneg_left hud_le (pow_nonneg (by positivity) d))
  rw [heq]
  exact finset_sum_abs_sobolevContinuousRep_le d hε ud x F

/-! ### 4. Raviart's Quadrature Error Theorem on `W^{m,1}(ℝᵈ)` -/

private theorem integral_value_wkp_sub_le {d m : ℕ}
    (u v : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m) :
    |(∫ y, (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) y) -
      (∫ y, (TauCeti.Wkp.value m v : EuclideanSpace ℝ (Fin d) → ℝ) y)| ≤ ‖u - v‖ := by
  have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
    simp
  let fu : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.Wkp.value m u
  let fv : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.Wkp.value m v
  have hu_int : Integrable fu volume :=
    memLp_one_iff_integrable.mp
      (by simpa [fu, hres] using MeasureTheory.Lp.memLp (TauCeti.Wkp.value m u))
  have hv_int : Integrable fv volume :=
    memLp_one_iff_integrable.mp
      (by simpa [fv, hres] using MeasureTheory.Lp.memLp (TauCeti.Wkp.value m v))
  change |(∫ y, fu y) - (∫ y, fv y)| ≤ ‖u - v‖
  rw [← integral_sub hu_int hv_int, ← Real.norm_eq_abs]
  have hsub_val : TauCeti.Wkp.value m (u - v) = TauCeti.Wkp.value m u - TauCeti.Wkp.value m v := by
    simp only [← TauCeti.Wkp.valueL_apply, map_sub]
  have hae : (((TauCeti.Wkp.value m u - TauCeti.Wkp.value m v :
        Lp ℝ 1 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))))) : EuclideanSpace ℝ (Fin d) → ℝ)) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))]
      fu - fv :=
    MeasureTheory.Lp.coeFn_sub (TauCeti.Wkp.value m u) (TauCeti.Wkp.value m v)
  have hnorm_eq : ‖TauCeti.Wkp.value m (u - v)‖ = ∫ y, ‖fu y - fv y‖ := by
    rw [hsub_val, MeasureTheory.Lp.norm_def, eLpNorm_congr_ae hae, hres]
    change (lpNorm (fu - fv) 1 volume) = ∫ y, ‖fu y - fv y‖
    exact MeasureTheory.lpNorm_one_eq_integral_norm (hu_int.sub hv_int).aestronglyMeasurable
  exact (norm_integral_le_integral_norm _).trans
    (hnorm_eq.symm.trans_le (TauCeti.Wkp.norm_value_le m (u - v)))

/-- **Raviart's multidimensional lattice quadrature theorem on `W^{m,1}(ℝᵈ)` (`d ≤ m`).** -/
theorem raviart_latticeQuadrature_wkp {d m : ℕ} (hm : d ≤ m) {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m)
    (x : EuclideanSpace ℝ (Fin d)) :
    |(∫ y, (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) y) -
        ∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm u (x + latticePoint d ε k)| ≤
      ((2 : ℝ) ^ d - 1) * ε ^ m * ‖u‖ := by
  have hd : DenseRange (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) m) :=
    TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.one_ne_top m
  obtain ⟨φ, hφ_mem, hφ⟩ := mem_closure_iff_seq_limit.mp (by rw [hd.closure_range]; trivial :
    u ∈ closure (Set.range (TauCeti.Wkp.ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 1) m)))
  choose ψ hψ using hφ_mem
  have hψ_tend : Tendsto (fun n ↦ TauCeti.Wkp.ofTestFunctionₗ
      (mu := volume) (Omega := ⊤) (p := 1) m (ψ n)) atTop (𝓝 u) := by
    simpa only [hψ] using hφ
  have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = volume := by
    simp
  have h_test : ∀ n : ℕ,
      |(∫ y, (TauCeti.Wkp.value m (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) m (ψ n)) : EuclideanSpace ℝ (Fin d) → ℝ) y) -
        ∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm (TauCeti.Wkp.ofTestFunctionₗ
          (mu := volume) (Omega := ⊤) (p := 1) m (ψ n)) (x + latticePoint d ε k)| ≤
        ((2 : ℝ) ^ d - 1) * ε ^ m *
          ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) m (ψ n)‖ := by
    intro n
    let un := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) m (ψ n)
    have hcd : ContDiff ℝ m (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (ψ n).contDiff.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
    have hae_top : (TauCeti.Wkp.value m un : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))]
        (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [TauCeti.Wkp.value_ofTestFunctionₗ]; exact TauCeti.testFunctionLp_apply_ae 1 (ψ n)
    have hint_eq : ∫ y, (TauCeti.Wkp.value m un : EuclideanSpace ℝ (Fin d) → ℝ) y =
        ∫ y, (ψ n : EuclideanSpace ℝ (Fin d) → ℝ) y :=
      integral_congr_ae (by simpa [hres] using hae_top)
    have hrep_eq := sobolevRepWkp_ofTestFunction hm (ψ n)
    have hlp :=
      TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m un hcd.contDiffOn hae_top m le_rfl
    rw [hres, MeasureTheory.lpNorm_one_eq_integral_norm
      (hcd.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable] at hlp
    rw [hint_eq]
    simp_rw [congrFun hrep_eq]
    exact (abs_integral_sub_latticeSum_le_of_hasCompactSupport hm hε hcd (ψ n).hasCompactSupport
      x).trans (mul_le_mul_of_nonneg_left hlp
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)))
          (pow_nonneg hε.le m)))
  have hint_tend : Tendsto (fun n ↦ ∫ y, (TauCeti.Wkp.value m (TauCeti.Wkp.ofTestFunctionₗ
      (mu := volume) (Omega := ⊤) (p := 1) m (ψ n)) : EuclideanSpace ℝ (Fin d) → ℝ) y) atTop
      (𝓝 (∫ y, (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) y)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [tendsto_iff_norm_sub_tendsto_zero.mp hψ_tend (Metric.ball_mem_nhds 0 hδ)]
      with n hn
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (norm_nonneg _)] at hn
    rw [Real.dist_eq]
    exact (integral_value_wkp_sub_le _ u).trans_lt hn
  have hlat_tend : Tendsto (fun n ↦ ∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) m (ψ n))
      (x + latticePoint d ε k)) atTop
      (𝓝 (∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm u (x + latticePoint d ε k))) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hpos : 0 < (1 + ε) ^ d := pow_pos (by positivity) d
    filter_upwards [tendsto_iff_norm_sub_tendsto_zero.mp hψ_tend
      (Metric.ball_mem_nhds 0 (div_pos hδ hpos))] with n hn
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (norm_nonneg _)] at hn
    rw [Real.dist_eq]
    let un := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 1) m (ψ n)
    have hs1 :
        Summable (fun k : Fin d → ℤ ↦ ε ^ d * sobolevRepWkp hm un (x + latticePoint d ε k)) :=
      (summable_sobolevRepWkp_latticePoint hm hε un x).of_abs.mul_left (ε ^ d)
    have hs2 :
        Summable (fun k : Fin d → ℤ ↦ ε ^ d * sobolevRepWkp hm u (x + latticePoint d ε k)) :=
      (summable_sobolevRepWkp_latticePoint hm hε u x).of_abs.mul_left (ε ^ d)
    have hdiff_sum : (∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm un (x + latticePoint d ε k)) -
        (∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm u (x + latticePoint d ε k)) =
        ∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm (un - u) (x + latticePoint d ε k) := by
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun k ↦ ?_
      rw [map_sub, sub_apply, mul_sub]
    rw [hdiff_sum]
    have hs_abs : Summable (fun k : Fin d → ℤ ↦
        ‖ε ^ d * sobolevRepWkp hm (un - u) (x + latticePoint d ε k)‖) :=
      ((summable_sobolevRepWkp_latticePoint hm hε (un - u) x).mul_left (ε ^ d)).congr
        fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hε d)]
    calc |∑' k : Fin d → ℤ, ε ^ d * sobolevRepWkp hm (un - u) (x + latticePoint d ε k)|
        ≤ ∑' k : Fin d → ℤ, |ε ^ d * sobolevRepWkp hm (un - u) (x + latticePoint d ε k)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_abs
      _ = ∑' k : Fin d → ℤ, ε ^ d * |sobolevRepWkp hm (un - u) (x + latticePoint d ε k)| :=
          tsum_congr fun k ↦ by rw [abs_mul, abs_of_pos (pow_pos hε d)]
      _ ≤ (1 + ε) ^ d * ‖un - u‖ := latticeSum_abs_sobolevRepWkp_le hm hε (un - u) x
      _ < (1 + ε) ^ d * (δ / (1 + ε) ^ d) := mul_lt_mul_of_pos_left hn hpos
      _ = δ := mul_div_cancel₀ δ hpos.ne'
  exact le_of_tendsto_of_tendsto (hint_tend.sub hlat_tend).abs
    ((hψ_tend.norm).const_mul (((2 : ℝ) ^ d - 1) * ε ^ m))
    (Eventually.of_forall h_test)

/-- Specialization of `raviart_latticeQuadrature_wkp` to `m > d` at `x = 0`. -/
theorem raviart_latticeQuadrature_wkp_lt {d m : ℕ} (hm : d < m) {ε : ℝ} (hε : 0 < ε)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m) :
    |(∫ y, (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) y) -
        ε ^ d * ∑' k : Fin d → ℤ, sobolevRepWkp hm.le u (latticePoint d ε k)| ≤
      ((2 : ℝ) ^ d - 1) * ε ^ m * ‖u‖ := by
  have h := raviart_latticeQuadrature_wkp hm.le hε u 0
  have hsum := summable_sobolevRepWkp_latticePoint hm.le hε u 0
  simp_rw [zero_add] at h hsum
  rwa [hsum.of_abs.tsum_mul_left (ε ^ d)] at h

/-- Existential positive-constant form of Raviart's quadrature theorem for `1 ≤ d < m`. -/
theorem raviart_latticeQuadrature_wkp_exists {d m : ℕ} (hd : 1 ≤ d) (hm : d < m) :
    ∃ C > 0, ∀ (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 1 m)
      {ε : ℝ}, 0 < ε →
      |(∫ y, (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ) y) -
          ε ^ d * ∑' k : Fin d → ℤ, sobolevRepWkp hm.le u (latticePoint d ε k)| ≤
        C * ε ^ m * ‖u‖ := by
  refine ⟨(2 : ℝ) ^ d - 1, ?_, fun u {ε} hε ↦ raviart_latticeQuadrature_wkp_lt hm hε u⟩
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)
  linarith

/-! ### 5. Exactness, Base-Case, and Subcritical Sharpness Witnesses -/

/-- **Exactness on periodic constants.** Every constant function `x ↦ c` on `ℝᵈ` is `1`-periodic
and has zero unit-cube quadrature error. -/
theorem periodic_const_quadrature_exact (d : ℕ) (c : ℝ) :
    (∀ (j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) (x + EuclideanSpace.single j 1) = c) ∧
    (c - ∫ _y in unitCube d, c) = 0 := by
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  rw [setIntegral_const, volume_real_unitCube, one_smul, sub_self]

/-- **One-dimensional `d = 1` hat-function quadrature witness.** The continuous piecewise-linear
hat function `x ↦ max (1 - |x 0|) 0` on `EuclideanSpace ℝ (Fin 1)` has integral `1`, exact
quadrature sum `1` at `ε = 1`, and quadrature sum `2` (error `1`) at `ε = 2`. -/
theorem dim_one_hat_quadrature_witness :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ max (1 - |x 0|) 0
    Continuous h ∧ HasCompactSupport h ∧
      (∫ y, h y = 1) ∧
      (∑' k : Fin 1 → ℤ, (1 : ℝ) ^ 1 * h (latticePoint 1 1 k) = 1) ∧
      (∑' k : Fin 1 → ℤ, (2 : ℝ) ^ 1 * h (latticePoint 1 2 k) = 2) ∧
      |(∫ y, h y) - ∑' k : Fin 1 → ℤ, (2 : ℝ) ^ 1 * h (latticePoint 1 2 k)| = 1 := by
  intro h
  have hcont : Continuous h :=
    (continuous_const.sub (PiLp.continuous_apply 2 _ 0).abs).max continuous_const
  have hcs : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs, abs_abs]
    by_contra hgt
    have : 1 - |x 0| ≤ 0 := by linarith [not_le.mp hgt]
    exact hx (max_eq_right this)
  have hint : ∫ y, h y = 1 := by
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ |>.symm.trans
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))) volume volume :=
      (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
    let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
    rw [← hmp.integral_comp e.measurableEmbedding h]
    have heq : (fun t : ℝ ↦ h (e t)) = fun t : ℝ ↦ max (1 - |t|) 0 := by
      ext t; simp [h, e]
    rw [heq]
    have hsupp : Function.support (fun t : ℝ ↦ max (1 - |t|) 0) ⊆ Set.Icc (-1 : ℝ) 1 := by
      intro t ht
      rw [Function.mem_support] at ht
      rw [Set.mem_Icc, ← abs_le]
      by_contra hgt
      exact ht (max_eq_right (by linarith [not_le.mp hgt]))
    have hsplit : (∫ t in (-1 : ℝ)..0, max (1 - |t|) 0) + (∫ t in (0 : ℝ)..1, max (1 - |t|) 0) =
        ∫ t in (-1 : ℝ)..1, max (1 - |t|) 0 :=
      intervalIntegral.integral_add_adjacent_intervals
        (f := fun t : ℝ ↦ max (1 - |t|) 0) (a := -1) (b := 0) (c := 1)
        (((continuous_const.sub continuous_abs).max continuous_const).intervalIntegrable _ _)
        (((continuous_const.sub continuous_abs).max continuous_const).intervalIntegrable _ _)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht ↦ Function.notMem_support.mp fun hts ↦ ht (hsupp hts)),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← hsplit]
    have hL : ∫ t in (-1 : ℝ)..0, max (1 - |t|) 0 = 1 / 2 := by
      have hc : Set.EqOn (fun t : ℝ ↦ max (1 - |t|) 0) (fun t ↦ 1 + t) (Set.uIcc (-1) 0) := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
        dsimp only
        rw [abs_of_nonpos ht.2, sub_neg_eq_add, max_eq_left (by linarith [ht.1])]
      have hftcL := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t + t ^ 2 / 2) (f' := fun t : ℝ ↦ 1 + t) (a := -1) (b := 0)
        (fun t _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + ((2 : ℝ) * t ^ (2 - 1)) / 2) t :=
            (hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)
          have heq : 1 + ((2 : ℝ) * t ^ (2 - 1)) / 2 = 1 + t := by ring
          exact heq ▸ hd)
        ((continuous_const.add continuous_id).intervalIntegrable _ _)
      rw [intervalIntegral.integral_congr hc, hftcL]
      norm_num
    have hR : ∫ t in (0 : ℝ)..1, max (1 - |t|) 0 = 1 / 2 := by
      have hc : Set.EqOn (fun t : ℝ ↦ max (1 - |t|) 0) (fun t ↦ 1 - t) (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        dsimp only
        rw [abs_of_nonneg ht.1, max_eq_left (by linarith [ht.2])]
      have hftcR := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t - t ^ 2 / 2) (f' := fun t : ℝ ↦ 1 - t) (a := 0) (b := 1)
        (fun t _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - ((2 : ℝ) * t ^ (2 - 1)) / 2) t :=
            (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
          have heq : 1 - ((2 : ℝ) * t ^ (2 - 1)) / 2 = 1 - t := by ring
          exact heq ▸ hd)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)
      rw [intervalIntegral.integral_congr hc, hftcR]
      norm_num
    linarith
  have hlat : ∀ {ε : ℝ}, 1 ≤ ε →
      ∑' k : Fin 1 → ℤ, ε ^ 1 * h (latticePoint 1 ε k) = ε := by
    intro ε hε
    rw [tsum_eq_single (0 : Fin 1 → ℤ)]
    · simp [h]
    · intro k hk
      have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; rw [Subsingleton.elim i 0]; exact h0)
      have hge1 : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hprod : (1 : ℝ) ≤ |(k 0 : ℝ) * ε| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < ε)]
        nlinarith
      have hval : h (latticePoint 1 ε k) = 0 := by
        dsimp [h]
        rw [latticePoint_apply, max_eq_right (by linarith)]
      rw [hval, mul_zero]
  refine ⟨hcont, hcs, hint, hlat le_rfl, hlat (by norm_num), ?_⟩
  rw [hint, hlat (by norm_num)]
  norm_num

/-- **Subcritical `m = 0 < d` sharpness witness.** When `1 ≤ d`, rescaled smooth compactly
supported bumps concentrate at the origin `0 ∈ ℤᵈ` so that `∫ |f_n| → 0` while
`∑' k, εᵈ |f_n(k ε)| = εᵈ > 0`; hence the lattice trace is unbounded in the `L¹(ℝᵈ)` norm. -/
theorem subcritical_lattice_trace_unbounded_witness {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n)) ∧
      (∀ n, ∑' k : Fin d → ℤ, ε ^ d * |f n (latticePoint d ε k)| = ε ^ d) ∧
      Tendsto (fun n ↦ ∫ y, |f n y|) atTop (𝓝 0) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    { rIn := 1 / 4
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ χ (((n + 1 : ℝ) / ε) • x)
  have hf_reg : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n) := fun n ↦ by
    have hpos : 0 < (n + 1 : ℝ) / ε := div_pos (by positivity) hε
    refine ⟨χ.contDiff.comp (contDiff_id.const_smul _), ?_⟩
    exact χ.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 _ hpos.ne'))
  have hf_lat : ∀ n, ∑' k : Fin d → ℤ, ε ^ d * |f n (latticePoint d ε k)| = ε ^ d := fun n ↦ by
    rw [tsum_eq_single (0 : Fin d → ℤ)]
    · have h0 : f n 0 = 1 := by
        dsimp [f]
        rw [smul_zero]
        exact χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      simp [h0]
    · intro k hk
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
      have hge1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have hnorm : (1 / 2 : ℝ) ≤ ‖((n + 1 : ℝ) / ε) • latticePoint d ε k‖ := by
        have h1 := PiLp.norm_apply_le (((n + 1 : ℝ) / ε) • latticePoint d ε k) i
        have hval : (((n + 1 : ℝ) / ε) • latticePoint d ε k) i = (n + 1 : ℝ) * (k i : ℝ) := by
          rw [PiLp.smul_apply, latticePoint_apply, smul_eq_mul]
          field_simp [hε.ne']
        have hn1 : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n + 1)] at h1
        nlinarith
      have hzero : f n (latticePoint d ε k) = 0 := by
        dsimp [f]
        refine Function.notMem_support.mp ?_
        rw [χ.support_eq, Metric.mem_ball, dist_zero_right]
        exact not_lt.mpr hnorm
      rw [hzero, abs_zero, mul_zero]
  have hf_int : Tendsto (fun n ↦ ∫ y, |f n y|) atTop (𝓝 0) := by
    have hI_eq : ∀ n : ℕ, ∫ y, |f n y| = (ε / (n + 1 : ℝ)) ^ d * ∫ z, |χ z| := fun n ↦ by
      have hc : 0 < (n + 1 : ℝ) / ε := div_pos (by positivity) hε
      have hsm := Measure.integral_comp_smul_of_nonneg
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (fun z ↦ |χ z|) ((n + 1 : ℝ) / ε)
        (hR := hc.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul, ← inv_pow, inv_div] at hsm
      exact hsm
    simp_rw [hI_eq]
    have hbase : Tendsto (fun n : ℕ ↦ ε / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow : Tendsto (fun n : ℕ ↦ (ε / (n + 1 : ℝ)) ^ d) atTop (𝓝 0) := by
      simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hd)] using hbase.pow d
    simpa [zero_mul] using hpow.mul_const (∫ z, |χ z|)
  exact ⟨f, hf_reg, hf_lat, hf_int⟩

end Quadrature

end
