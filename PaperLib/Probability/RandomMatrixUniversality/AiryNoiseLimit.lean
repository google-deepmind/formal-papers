module

public import PaperLib.Probability.RandomMatrixUniversality.AiryNoisePath
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.BrownianMotion.Bridge
import PaperLib.Probability.Cdf.QuantileConvergence
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile.Map

/-!
# Atomlessness of the Stochastic Airy Spectrum and `χ`-Quantile `L²` Coupling

Proves atomlessness of every stochastic Airy eigenvalue via the pathwise Brownian-bridge
decomposition and strict ramp monotonicity, defines the continuous limiting GOE joint edge
distribution function `goeEdgeLimitCdf`, and establishes the `L²(0, 1)` quantile coupling between
centered rescaled `χ_m` variables and standard Gaussian variables.

## Main definitions

* `ProbabilityTheory.goeEdgeLimitCdf`: limiting `k`-point GOE edge distribution function.
* `ProbabilityTheory.chiQuantile`, `ProbabilityTheory.gaussQuantile`: monotone quantile couplings
  for `chiMeasure m 1` and `gaussianReal 0 1` on `(0, 1)`.

## Main results

* `ProbabilityTheory.stdWienerInfinitePi_airyPathEigenvalue_eq_zero`: every stochastic Airy
  eigenvalue has an atomless law.
* `ProbabilityTheory.continuous_goeEdgeLimitCdf`: continuity of `goeEdgeLimitCdf k`.
* `ProbabilityTheory.tendsto_chiQuantile_L2`: `L²(0, 1)` convergence of
  `√2 * (chiQuantile m - √m)` to `gaussQuantile`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Pathwise bridge decomposition, atomlessness, and continuous GOE edge limit CDF -/

/-- Brownian bridge transform on `[0, 1]`: `γ ↦ (s ↦ γ s - γ 0 - s (γ 1 - γ 0))`. -/
private def bridgeZero (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun s : unitInterval ↦ γ s - γ 0 - (s : ℝ) * (γ 1 - γ 0),
    (γ.continuous.sub continuous_const).sub
      (continuous_subtypeVal.mul continuous_const)⟩

private lemma measurable_bridgeZero : Measurable bridgeZero := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro s _
  dsimp only [bridgeZero, ContinuousMap.coe_mk]
  exact ((ContinuousMap.measurable_eval s).sub (ContinuousMap.measurable_eval 0)).sub
    (measurable_const.mul ((ContinuousMap.measurable_eval 1).sub
      (ContinuousMap.measurable_eval 0)))

/-- Pathwise decomposition replacing coordinate `0` with its Brownian bridge while keeping
coordinates `n + 1` unchanged. -/
private def bridgeDecomp (ω : ℕ → C(unitInterval, ℝ)) : ℕ → C(unitInterval, ℝ)
  | 0 => bridgeZero (ω 0)
  | n + 1 => ω (n + 1)

private lemma measurable_bridgeDecomp : Measurable bridgeDecomp := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  cases n with
  | zero => exact measurable_bridgeZero.comp (measurable_pi_apply 0)
  | succ k => exact measurable_pi_apply (k + 1)

private lemma gluedWienerProcess_one_eq (ω : ℕ → C(unitInterval, ℝ)) :
    gluedWienerProcess 1 ω = ω 0 1 - ω 0 0 := by
  have hmem : (1 : ℝ≥0) ∈ Icc ((0 : ℕ) : ℝ≥0) (((0 : ℕ) : ℝ≥0) + 1) := by
    simp
  have h := gluedWienerProcess_eq_on_Icc 0 hmem ω
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero] at h
  exact h

private lemma airyWienerPath_eq_bridgeDecomp_add_ramp (ω : ℕ → C(unitInterval, ℝ))
    {x : ℝ} (hx : 0 ≤ x) :
    airyWienerPath ω x =
      airyWienerPath (bridgeDecomp ω) x + (ω 0 1 - ω 0 0) * min x 1 := by
  rw [airyWienerPath_def, airyWienerPath_def]
  by_cases hx1 : x ≤ 1
  · have hmem : x.toNNReal ∈ Icc ((0 : ℕ) : ℝ≥0) (((0 : ℕ) : ℝ≥0) + 1) := by
      refine ⟨by rw [Nat.cast_zero]; exact zero_le, ?_⟩
      rw [Nat.cast_zero, zero_add]
      exact_mod_cast show (x.toNNReal : ℝ) ≤ 1 by rw [Real.coe_toNNReal x hx]; exact hx1
    rw [gluedWienerProcess_eq_on_Icc 0 hmem ω,
      gluedWienerProcess_eq_on_Icc 0 hmem (bridgeDecomp ω)]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero,
      bridgeDecomp, bridgeZero, ContinuousMap.coe_mk, Real.coe_toNNReal x hx,
      min_eq_left hx1, Set.Icc.coe_zero, zero_mul]
    ring
  · have hx_gt : 1 < x := not_le.mp hx1
    rw [min_eq_right hx_gt.le]
    let n : ℕ := ⌊(x.toNNReal : ℝ)⌋₊
    have hn_pos : 1 ≤ n := by
      dsimp only [n]; rw [Real.coe_toNNReal x hx]; exact Nat.le_floor (by exact_mod_cast hx_gt.le)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)
    rw [gluedWienerProcess_def, gluedWienerProcess_def]
    change ∑ k ∈ Finset.range n, (ω k 1 - ω k 0) + (ω n ⟨_, _⟩ - ω n 0) =
      (∑ k ∈ Finset.range n, (bridgeDecomp ω k 1 - bridgeDecomp ω k 0) +
        (bridgeDecomp ω n ⟨_, _⟩ - bridgeDecomp ω n 0)) + (ω 0 1 - ω 0 0) * 1
    rw [hm, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0_br : bridgeDecomp ω 0 1 - bridgeDecomp ω 0 0 = 0 := by
      simp [bridgeDecomp, bridgeZero]
    have hsucc_br (k : ℕ) : bridgeDecomp ω (k + 1) = ω (k + 1) := rfl
    simp only [hsucc_br, h0_br, add_zero, mul_one]
    ring

private lemma indepFun_bridgeDecomp_eval :
    IndepFun bridgeDecomp (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω 0 1 - ω 0 0)
      stdWienerInfinitePi := by
  -- Step 1: `ω ↦ bridgeZero (ω 0)` is independent of `Z(ω) = ω 0 1 - ω 0 0` via
  -- `indepFun_brownianBridge_eval`.
  let Z (ω : ℕ → C(unitInterval, ℝ)) : ℝ := ω 0 1 - ω 0 0
  have hZ_eq : Z = gluedWienerProcess 1 := by
    ext ω; exact (gluedWienerProcess_one_eq ω).symm
  have hZ_meas : Measurable Z := hZ_eq ▸ measurable_gluedWienerProcess 1
  have hind0 : IndepFun (fun ω ↦ bridgeZero (ω 0)) Z stdWienerInfinitePi := by
    have hbr := indepFun_brownianBridge_eval isPreBrownianReal_gluedWienerProcess
      (zero_lt_one : (0 : ℝ≥0) < 1)
    rw [← hZ_eq] at hbr
    -- Compare comapped σ-algebras via `measurableSpace_eq_iSup_comap_eval_of_dense`.
    rw [IndepFun_iff_Indep] at hbr ⊢
    refine indep_of_indep_of_le_left hbr ?_
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
      MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    let s : ℝ≥0 := ⟨(t.val : ℝ), unitInterval.nonneg t.val⟩
    have hs1 : s ≤ 1 := by exact_mod_cast unitInterval.le_one t.val
    have heval : (fun f : C(unitInterval, ℝ) ↦ f t.val) ∘ (fun ω ↦ bridgeZero (ω 0)) =
        (fun g : ℝ≥0 → ℝ ↦ g s) ∘
          (fun ω r ↦ brownianBridge 1 gluedWienerProcess r ω) := by
      ext ω
      simp only [Function.comp_apply, bridgeZero, ContinuousMap.coe_mk]
      rw [brownianBridge_eq_min (zero_lt_one : (0 : ℝ≥0) < 1), min_eq_left hs1]
      have hgl1 : gluedWienerProcess 1 ω = ω 0 1 - ω 0 0 := gluedWienerProcess_one_eq ω
      have hglt : gluedWienerProcess s ω = ω 0 t.val - ω 0 0 := by
        have hmem : s ∈ Icc ((0 : ℕ) : ℝ≥0) (((0 : ℕ) : ℝ≥0) + 1) := by
          refine ⟨by rw [Nat.cast_zero]; exact zero_le, ?_⟩
          rw [Nat.cast_zero, zero_add]; exact hs1
        have h := gluedWienerProcess_eq_on_Icc 0 hmem ω
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero] at h
        rw [h]
        have hpt : (⟨(s : ℝ), by exact ⟨s.val_nonneg, hs1⟩⟩ : unitInterval) = t.val :=
          Subtype.ext rfl
        rw [hpt]
      rw [hgl1, hglt]
      have hs_val : (s : ℝ) = (t.val : ℝ) := rfl
      rw [hs_val]; simp
    rw [heval, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (le_iSup (fun r : ℝ≥0 ↦
      MeasurableSpace.comap (fun g : ℝ≥0 → ℝ ↦ g r) inferInstance) s)
  -- Step 2: Coordinate `0` is independent of tail `(n ↦ ω (n + 1))` under `stdWienerInfinitePi`.
  let tail (ω : ℕ → C(unitInterval, ℝ)) : ℕ → C(unitInterval, ℝ) := fun n ↦ ω (n + 1)
  have htail_meas : Measurable tail := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  have hind_0_tail : IndepFun (fun ω : ℕ → C(unitInterval, ℝ) ↦ (bridgeZero (ω 0), Z ω)) tail
      stdWienerInfinitePi := by
    have hdisj : Disjoint ({0} : Set ℕ) {n | 0 < n} := by
      rw [Set.disjoint_singleton_left]; simp
    have hbase := indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))) hdisj
    rw [← stdWienerInfinitePi_def] at hbase
    have h0_eval : Measurable (fun f : ↥({0} : Set ℕ) → C(unitInterval, ℝ) ↦ f ⟨0, rfl⟩) :=
      measurable_pi_apply (⟨0, rfl⟩ : ↥({0} : Set ℕ))
    have hφ : Measurable (fun f : ↥({0} : Set ℕ) → C(unitInterval, ℝ) ↦
        (bridgeZero (f ⟨0, rfl⟩), f ⟨0, rfl⟩ 1 - f ⟨0, rfl⟩ 0)) :=
      (measurable_bridgeZero.comp h0_eval).prodMk
        (((ContinuousMap.measurable_eval (1 : unitInterval)).comp h0_eval).sub
          ((ContinuousMap.measurable_eval (0 : unitInterval)).comp h0_eval))
    have hψ : Measurable (fun f : ↥({n : ℕ | 0 < n}) → C(unitInterval, ℝ) ↦
        fun n : ℕ ↦ f ⟨n + 1, Nat.succ_pos n⟩) :=
      measurable_pi_iff.mpr fun n ↦
        measurable_pi_apply (⟨n + 1, Nat.succ_pos n⟩ : ↥({n : ℕ | 0 < n}))
    exact hbase.comp hφ hψ
  -- Step 3: Combine `(bridgeZero (ω 0), Z) ⊥ tail` and `bridgeZero (ω 0) ⊥ Z` to get
  -- `(bridgeZero (ω 0), tail) ⊥ Z`, then compose with reconstruction `bridgeDecomp`!
  have hmb0 : Measurable (fun ω : ℕ → C(unitInterval, ℝ) ↦ bridgeZero (ω 0)) :=
    measurable_bridgeZero.comp (measurable_pi_apply 0)
  have hprod_pair : IndepFun (fun ω ↦ (bridgeZero (ω 0), tail ω)) Z stdWienerInfinitePi := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hmb0.prodMk htail_meas).aemeasurable
      hZ_meas.aemeasurable]
    have h1 := hind_0_tail.map_prod_eq_prod_map_map (hmb0.prodMk hZ_meas).aemeasurable
      htail_meas.aemeasurable
    have h2 := hind0.map_prod_eq_prod_map_map hmb0.aemeasurable hZ_meas.aemeasurable
    -- Reassociate `((b0, Z), tail) ↦ ((b0, tail), Z)` and `((b0, Z), tail) ↦ (b0, tail)`.
    let swap1 : (C(unitInterval, ℝ) × ℝ) × (ℕ → C(unitInterval, ℝ)) →
        (C(unitInterval, ℝ) × (ℕ → C(unitInterval, ℝ))) × ℝ :=
      fun p ↦ ((p.1.1, p.2), p.1.2)
    let proj1 : (C(unitInterval, ℝ) × ℝ) × (ℕ → C(unitInterval, ℝ)) →
        C(unitInterval, ℝ) × (ℕ → C(unitInterval, ℝ)) :=
      fun p ↦ (p.1.1, p.2)
    have hswap1 : Measurable swap1 :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
    have hproj1 : Measurable proj1 :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    let μ₀ : Measure C(unitInterval, ℝ) := stdWienerInfinitePi.map fun ω ↦ bridgeZero (ω 0)
    let μZ : Measure ℝ := stdWienerInfinitePi.map Z
    let μt : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi.map tail
    have h_lhs : stdWienerInfinitePi.map (fun ω ↦ ((bridgeZero (ω 0), tail ω), Z ω)) =
        ((μ₀.prod μZ).prod μt).map swap1 := by
      dsimp only [μ₀, μZ, μt]
      rw [← h2, ← h1, Measure.map_map hswap1 ((hmb0.prodMk hZ_meas).prodMk htail_meas)]
      rfl
    have h_marg : stdWienerInfinitePi.map (fun ω ↦ (bridgeZero (ω 0), tail ω)) =
        μ₀.prod μt := by
      have h_eq : stdWienerInfinitePi.map (fun ω ↦ (bridgeZero (ω 0), tail ω)) =
          ((μ₀.prod μZ).prod μt).map proj1 := by
        dsimp only [μ₀, μZ, μt]
        rw [← h2, ← h1, Measure.map_map hproj1 ((hmb0.prodMk hZ_meas).prodMk htail_meas)]
        rfl
      rw [h_eq]
      have hproj_eq : proj1 = Prod.map Prod.fst id := rfl
      rw [hproj_eq, ← Measure.map_prod_map _ _ measurable_fst measurable_id,
        Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
    rw [h_lhs, h_marg]
    change ((μ₀.prod μZ).prod μt).map swap1 = (μ₀.prod μt).prod μZ
    let f1 := MeasurableEquiv.prodAssoc (α := C(unitInterval, ℝ)) (β := ℝ)
      (γ := ℕ → C(unitInterval, ℝ))
    let f2 : C(unitInterval, ℝ) × (ℝ × (ℕ → C(unitInterval, ℝ))) →
        C(unitInterval, ℝ) × ((ℕ → C(unitInterval, ℝ)) × ℝ) := Prod.map id Prod.swap
    let f3 := MeasurableEquiv.prodAssoc (α := C(unitInterval, ℝ))
      (β := ℕ → C(unitInterval, ℝ)) (γ := ℝ)
    have hf2 : Measurable f2 := measurable_id.prodMap measurable_swap
    have hcomp : swap1 = f3.symm ∘ (f2 ∘ f1) := rfl
    rw [hcomp, ← Measure.map_map f3.symm.measurable (hf2.comp f1.measurable),
      ← Measure.map_map hf2 f1.measurable, Measure.prodAssoc_prod]
    dsimp only [f2]
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap,
      ← Measure.prodAssoc_prod, Measure.map_map f3.symm.measurable f3.measurable]
    have hcomp_id : (f3.symm : _ → _) ∘ (f3 : _ → _) = id := funext fun p ↦ f3.symm_apply_apply p
    rw [hcomp_id, Measure.map_id]
  let recon : C(unitInterval, ℝ) × (ℕ → C(unitInterval, ℝ)) → (ℕ → C(unitInterval, ℝ)) :=
    fun p n ↦ match n with | 0 => p.1 | k + 1 => p.2 k
  have hrecon : Measurable recon := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  exact hprod_pair.comp hrecon measurable_id

/-- **Atomlessness of stochastic Airy eigenvalues**: for every `r : ℕ` and `c : ℝ`,
`stdWienerInfinitePi {ω | airyPathEigenvalue (airyWienerPath ω) r = c} = 0`. -/
theorem stdWienerInfinitePi_airyPathEigenvalue_eq_zero (r : ℕ) (c : ℝ) :
    stdWienerInfinitePi {ω | airyPathEigenvalue (airyWienerPath ω) r = c} = 0 := by
  let Z (ω : ℕ → C(unitInterval, ℝ)) : ℝ := ω 0 1 - ω 0 0
  have hZ_eq : Z = gluedWienerProcess 1 := by ext ω; exact (gluedWienerProcess_one_eq ω).symm
  have hZ_law : HasLaw Z (gaussianReal 0 1) stdWienerInfinitePi := by
    rw [hZ_eq]
    have h := hasLaw_sub_gluedWienerProcess (zero_le : (0 : ℝ≥0) ≤ 1)
    have hsub : gluedWienerProcess 1 - gluedWienerProcess 0 = gluedWienerProcess 1 := by
      ext ω; simp [gluedWienerProcess_zero]
    rw [hsub] at h
    simpa using h
  have hZ_meas : Measurable Z := hZ_eq ▸ measurable_gluedWienerProcess 1
  let F : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ :=
    fun p ↦ airyPathEigenvalue (fun x ↦ airyWienerPath p.1 x + p.2 * min x 1) r
  have hF_meas : Measurable F := measurable_airyPathEigenvalue_add_ramp r
  have hmap := indepFun_bridgeDecomp_eval.map_prod_eq_prod_map_map
    measurable_bridgeDecomp.aemeasurable hZ_meas.aemeasurable
  rw [hZ_law.map_eq] at hmap
  let ν : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi.map bridgeDecomp
  -- Show `airyPathEigenvalue (airyWienerPath ω) r = F (bridgeDecomp ω, Z ω)` everywhere!
  have hpt (ω : ℕ → C(unitInterval, ℝ)) :
      airyPathEigenvalue (airyWienerPath ω) r = F (bridgeDecomp ω, Z ω) := by
    dsimp only [F]
    by_cases hadm : ∃ C, IsAdmissibleNoise (airyWienerPath ω) C
    · obtain ⟨C, hC⟩ := hadm
      have hC' : IsAdmissibleNoise (fun x ↦ airyWienerPath (bridgeDecomp ω) x + Z ω * min x 1) C :=
        ⟨(continuous_airyWienerPath (bridgeDecomp ω)).continuousOn.add
          ((continuous_const.mul (continuous_id.min continuous_const)).continuousOn),
          hC.nonneg, fun x hx y hy ↦ by
            rw [← airyWienerPath_eq_bridgeDecomp_add_ramp ω hx,
              ← airyWienerPath_eq_bridgeDecomp_add_ramp ω (hx.trans hy.1)]
            exact hC.osc_le x hx y hy⟩
      rw [airyPathEigenvalue_of_admissible hC, airyPathEigenvalue_of_admissible hC']
      exact airyEigenvalue_congr_on hC hC'
        (fun x hx ↦ airyWienerPath_eq_bridgeDecomp_add_ramp ω hx) r
    · have hnot : ¬ ∃ C, IsAdmissibleNoise
          (fun x ↦ airyWienerPath (bridgeDecomp ω) x + Z ω * min x 1) C := by
        rintro ⟨C, hC'⟩
        refine hadm ⟨C, continuousOn_airyWienerPath ω, hC'.nonneg, fun x hx y hy ↦ ?_⟩
        rw [airyWienerPath_eq_bridgeDecomp_add_ramp ω hx,
          airyWienerPath_eq_bridgeDecomp_add_ramp ω (hx.trans hy.1)]
        exact hC'.osc_le x hx y hy
      rw [airyPathEigenvalue_def, dite_eq_right hadm, airyPathEigenvalue_def, dite_eq_right hnot]
  -- Evaluate `stdWienerInfinitePi {ω | F (bridgeDecomp ω, Z ω) = c}` via Tonelli!
  have hS_meas : MeasurableSet {p : (ℕ → C(unitInterval, ℝ)) × ℝ | F p = c} :=
    hF_meas (measurableSet_singleton c)
  have hpre : {ω | airyPathEigenvalue (airyWienerPath ω) r = c} =
      (fun ω ↦ (bridgeDecomp ω, Z ω)) ⁻¹' {p | F p = c} := by
    ext ω; simp [hpt ω]
  rw [hpre, ← Measure.map_apply (measurable_bridgeDecomp.prodMk hZ_meas) hS_meas,
    hmap, Measure.prod_apply hS_meas]
  -- Almost every `w` under `ν` is admissible!
  have hν_adm : ∀ᵐ w ∂ν, ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C := by
    rw [ae_map_iff measurable_bridgeDecomp.aemeasurable measurableSet_admissible_airyWienerPath]
    filter_upwards [ae_admissible_airyWienerPath] with ω ⟨C, hC⟩
    refine ⟨C + |Z ω|, continuousOn_airyWienerPath (bridgeDecomp ω),
      add_nonneg hC.nonneg (abs_nonneg _), fun x hx y hy ↦ ?_⟩
    have hneg := isAdmissibleNoise_signed_ramp (-Z ω)
    rw [abs_neg] at hneg
    have hsum := hC.add hneg
    have hsub (t : ℝ) (ht : 0 ≤ t) :
        airyWienerPath (bridgeDecomp ω) t = airyWienerPath ω t + (-Z ω) * min t 1 := by
      have := airyWienerPath_eq_bridgeDecomp_add_ramp ω ht
      dsimp only [Z] at this ⊢; linarith
    rw [hsub x hx, hsub y (hx.trans hy.1)]
    exact hsum.osc_le x hx y hy
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas) |>.mpr ?_
  filter_upwards [hν_adm] with w ⟨C, hCw⟩
  -- For admissible `w`, `z ↦ F (w, z)` is strictly increasing by `airyEigenvalue_lt_add_min_one`!
  have hsub : (Prod.mk w ⁻¹' {p | F p = c}).Subsingleton := by
    intro z₁ hz₁ z₂ hz₂
    by_contra hne
    have hlt_imp {a b : ℝ} (hab : a < b) : F (w, a) < F (w, b) := by
      let Ba (x : ℝ) : ℝ := airyWienerPath w x + a * min x 1
      have hBa : IsAdmissibleNoise Ba (C + |a|) := hCw.add (isAdmissibleNoise_signed_ramp a)
      have hδ : 0 < b - a := sub_pos.mpr hab
      have hBb : IsAdmissibleNoise (fun x ↦ Ba x + (b - a) * min x 1) (C + |a| + (b - a)) :=
        hBa.add (isAdmissibleNoise_min_one hδ.le)
      have heq_b : (fun x ↦ airyWienerPath w x + b * min x 1) =
          fun x ↦ Ba x + (b - a) * min x 1 := by ext x; dsimp only [Ba]; ring
      dsimp only [F]
      rw [heq_b, airyPathEigenvalue_of_admissible hBa, airyPathEigenvalue_of_admissible hBb]
      exact airyEigenvalue_lt_add_min_one Ba hBa hδ r
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hlt_imp hlt).ne (hz₁.trans hz₂.symm)
    · exact (hlt_imp hgt).ne (hz₂.trans hz₁.symm)
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact hsub.measure_zero (gaussianReal 0 1)

/-- Limiting `k`-point GOE Airy edge joint distribution function:
`goeEdgeLimitCdf k s = P(∀ r : Fin k, -s r ≤ Λ_r)` where `Λ_0 ≤ Λ_1 ≤ ⋯` are the stochastic Airy
eigenvalues of standard Brownian motion (`β = 1`). -/
def goeEdgeLimitCdf (k : ℕ) (s : Fin k → ℝ) : ℝ :=
  stdWienerInfinitePi.real {ω | ∀ r : Fin k, -s r ≤ airyPathEigenvalue (airyWienerPath ω) r.val}

/-- Definitional unfolding of `ProbabilityTheory.goeEdgeLimitCdf`. -/
theorem goeEdgeLimitCdf_def (k : ℕ) (s : Fin k → ℝ) :
    goeEdgeLimitCdf k s =
      stdWienerInfinitePi.real
        {ω | ∀ r : Fin k, -s r ≤ airyPathEigenvalue (airyWienerPath ω) r.val} := by rfl

/-- For `k = 0`, `goeEdgeLimitCdf 0 s = 1`. -/
@[simp]
theorem goeEdgeLimitCdf_zero (s : Fin 0 → ℝ) : goeEdgeLimitCdf 0 s = 1 := by
  simp [goeEdgeLimitCdf_def]

/-- Continuity of the limiting `k`-point GOE edge distribution function `goeEdgeLimitCdf k`. -/
theorem continuous_goeEdgeLimitCdf (k : ℕ) : Continuous (goeEdgeLimitCdf k) := by
  rw [continuous_iff_continuousAt]
  intro s
  -- For each `r : Fin k`, `t ↦ P(min (-s r) (-t) ≤ Λ_r ≤ max (-s r) (-t)) → 0` as `t → s r`
  -- by atomlessness `P(Λ_r = -s r) = 0` and monotone continuity from above!
  have hcoord (r : Fin k) :
      Tendsto (fun t : ℝ ↦ stdWienerInfinitePi.real
        {ω | min (-s r) (-t) ≤ airyPathEigenvalue (airyWienerPath ω) r.val ∧
          airyPathEigenvalue (airyWienerPath ω) r.val ≤ max (-s r) (-t)}) (𝓝 (s r)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let A (n : ℕ) : Set (ℕ → C(unitInterval, ℝ)) :=
      {ω | -s r - 1 / ((n : ℝ) + 1) ≤ airyPathEigenvalue (airyWienerPath ω) r.val ∧
        airyPathEigenvalue (airyWienerPath ω) r.val ≤ -s r + 1 / ((n : ℝ) + 1)}
    have hA_anti : Antitone A := by
      intro m n hmn ω hω
      have hmono : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hA_meas (n : ℕ) : MeasurableSet (A n) :=
      (measurableSet_le measurable_const (measurable_airyPathEigenvalue r.val)).inter
        (measurableSet_le (measurable_airyPathEigenvalue r.val) measurable_const)
    have hInter : ⋂ n : ℕ, A n = {ω | airyPathEigenvalue (airyWienerPath ω) r.val = -s r} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, A]
      constructor
      · intro h
        refine le_antisymm ?_ ?_
        · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          linarith [(h n).2]
        · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          linarith [(h n).1]
      · intro h n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [h]; exact ⟨by linarith, by linarith⟩
    have htend_e : Tendsto (fun n ↦ stdWienerInfinitePi (A n)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
        ⟨0, measure_ne_top stdWienerInfinitePi (A 0)⟩
      rwa [hInter, stdWienerInfinitePi_airyPathEigenvalue_eq_zero] at h
    have htend_r : Tendsto (fun n ↦ stdWienerInfinitePi.real (A n)) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp htend_e
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using h
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_r ε hε)
    have hAN : stdWienerInfinitePi.real (A N) < ε := by
      have h := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (s r)
      (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)) fun t ht ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | min (-s r) (-t) ≤ airyPathEigenvalue (airyWienerPath ω) r.val ∧
        airyPathEigenvalue (airyWienerPath ω) r.val ≤ max (-s r) (-t)} ⊆ A N := by
      intro ω hω
      have hdist : |t - s r| < 1 / ((N : ℝ) + 1) := by
        simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hlo : -s r - 1 / ((N : ℝ) + 1) ≤ min (-s r) (-t) :=
        le_min (by linarith [abs_nonneg (t - s r)]) (by linarith [(abs_lt.mp hdist).2])
      have hhi : max (-s r) (-t) ≤ -s r + 1 / ((N : ℝ) + 1) :=
        max_le (by linarith [abs_nonneg (t - s r)]) (by linarith [(abs_lt.mp hdist).1])
      exact ⟨hlo.trans hω.1, hω.2.trans hhi⟩
    exact (measureReal_mono hsub).trans_lt hAN
  -- Combine coordinates via `|goeEdgeLimitCdf k t - goeEdgeLimitCdf k s| ≤ ∑ r, P(band_r)`.
  have hsum_tend : Tendsto (fun t : Fin k → ℝ ↦
      ∑ r : Fin k, stdWienerInfinitePi.real
        {ω | min (-s r) (-t r) ≤ airyPathEigenvalue (airyWienerPath ω) r.val ∧
          airyPathEigenvalue (airyWienerPath ω) r.val ≤ max (-s r) (-t r)})
      (𝓝 s) (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun r (_ : r ∈ Finset.univ) ↦
      (hcoord r).comp (continuous_apply r).continuousAt.tendsto
    simpa using h
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hsum_tend) ε hε] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)] at ht
  rw [Real.dist_eq]
  let Es := {ω | ∀ r : Fin k, -s r ≤ airyPathEigenvalue (airyWienerPath ω) r.val}
  let Et := {ω | ∀ r : Fin k, -t r ≤ airyPathEigenvalue (airyWienerPath ω) r.val}
  let B (r : Fin k) : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | min (-s r) (-t r) ≤ airyPathEigenvalue (airyWienerPath ω) r.val ∧
      airyPathEigenvalue (airyWienerPath ω) r.val ≤ max (-s r) (-t r)}
  have hdiff_sub (A₁ A₂ : Set (ℕ → C(unitInterval, ℝ)))
      (h12 : A₁ \ A₂ ⊆ ⋃ r : Fin k, B r) :
      stdWienerInfinitePi.real A₁ - stdWienerInfinitePi.real A₂ ≤
        ∑ r : Fin k, stdWienerInfinitePi.real (B r) := by
    have hsub1 : A₁ ⊆ A₂ ∪ ⋃ r : Fin k, B r := fun ω hω ↦
      by_cases (fun h : ω ∈ A₂ ↦ Or.inl h) (fun h ↦ Or.inr (h12 ⟨hω, h⟩))
    have hle1 : stdWienerInfinitePi.real A₁ ≤
        stdWienerInfinitePi.real A₂ + stdWienerInfinitePi.real (⋃ r : Fin k, B r) :=
      (measureReal_mono hsub1).trans (measureReal_union_le _ _)
    have hle2 : stdWienerInfinitePi.real (⋃ r : Fin k, B r) ≤
        ∑ r : Fin k, stdWienerInfinitePi.real (B r) := by
      have := measureReal_biUnion_finset_le (μ := stdWienerInfinitePi) Finset.univ B
      simpa using this
    linarith
  have hts : Et \ Es ⊆ ⋃ r : Fin k, B r := by
    rintro ω ⟨hωt, hωs⟩
    rw [mem_ofPred_eq] at hωs; push Not at hωs
    obtain ⟨r, hr⟩ := hωs
    exact mem_iUnion.mpr ⟨r, (min_le_right _ _).trans (hωt r), hr.le.trans (le_max_left _ _)⟩
  have hst : Es \ Et ⊆ ⋃ r : Fin k, B r := by
    rintro ω ⟨hωs, hωt⟩
    rw [mem_ofPred_eq] at hωt; push Not at hωt
    obtain ⟨r, hr⟩ := hωt
    exact mem_iUnion.mpr ⟨r, (min_le_left _ _).trans (hωs r), hr.le.trans (le_max_right _ _)⟩
  have h1 := hdiff_sub Et Es hts
  have h2 := hdiff_sub Es Et hst
  dsimp only [goeEdgeLimitCdf]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt ht

/-! ### `χ_m`-to-Gaussian `L²` quantile coupling on `(0, 1)` -/

/-- Quantile coupling for `chiMeasure m 1` on `(0, 1)`. -/
def chiQuantile (m : ℕ) (u : ℝ) : ℝ :=
  (chiMeasure (m : ℝ) 1).quantile u

/-- Definitional unfolding of `ProbabilityTheory.chiQuantile`. -/
theorem chiQuantile_def (m : ℕ) (u : ℝ) :
    chiQuantile m u = (chiMeasure (m : ℝ) 1).quantile u := by rfl

/-- Quantile coupling for `gaussianReal 0 1` on `(0, 1)`. -/
def gaussQuantile (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Definitional unfolding of `ProbabilityTheory.gaussQuantile`. -/
theorem gaussQuantile_def (u : ℝ) :
    gaussQuantile u = (gaussianReal 0 1).quantile u := by rfl

/-- Measurability of `chiQuantile m`. -/
theorem measurable_chiQuantile (m : ℕ) : Measurable (chiQuantile m) :=
  Measure.measurable_quantile (chiMeasure (m : ℝ) 1)

/-- Measurability of `gaussQuantile`. -/
theorem measurable_gaussQuantile : Measurable gaussQuantile :=
  Measure.measurable_quantile (gaussianReal 0 1)

/-- Under `volume.restrict (Ioo 0 1)`, `chiQuantile m` has law `chiMeasure m 1`. -/
theorem hasLaw_chiQuantile (m : ℕ) :
    HasLaw (chiQuantile m) (chiMeasure (m : ℝ) 1) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg m) zero_lt_one
  exact ⟨(measurable_chiQuantile m).aemeasurable, Measure.map_quantile_volume_Ioo _⟩

/-- Under `volume.restrict (Ioo 0 1)`, `gaussQuantile` has law `gaussianReal 0 1`. -/
theorem hasLaw_gaussQuantile :
    HasLaw gaussQuantile (gaussianReal 0 1) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨measurable_gaussQuantile.aemeasurable, Measure.map_quantile_volume_Ioo _⟩

/-- Pointwise convergence `√2 * (chiQuantile m u - √m) → gaussQuantile u` for `u ∈ (0, 1)`. -/
private lemma tendsto_chiQuantile_pointwise {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun m : ℕ ↦ Real.sqrt 2 * (chiQuantile m u - Real.sqrt m))
      atTop (𝓝 (gaussQuantile u)) := by
  -- Define the standardized `χ²_m` law `ν m = (chiSquaredMeasure m).map ((· - m) / √(2 m))`.
  let μ1 : Measure ℝ := chiSquaredMeasure 1
  have _ : IsProbabilityMeasure μ1 := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ1
  have _ : IsProbabilityMeasure P_inf := inferInstance
  let X (j : ℕ) (ω : ℕ → ℝ) : ℝ := ω j
  have hX_ind : iIndepFun X P_inf := iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ1)
  have hX_ident (j : ℕ) : IdentDistrib (X j) (X 0) P_inf P_inf :=
    μ1.identDistrib_eval_infinitePi j 0
  have hX0_law : HasLaw (X 0) μ1 P_inf :=
    ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
  have hmean : P_inf[X 0] = 1 := by
    rw [hX0_law.integral_eq, integral_id_chiSquaredMeasure zero_le_one]
  have hvar : Var[X 0; P_inf] = 2 := by
    rw [hX0_law.variance_eq, variance_id_chiSquaredMeasure zero_le_one]; norm_num
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P_inf := by
    have h1 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ1 := by
      have hrp := (integrable_rpow_chiSquaredMeasure_iff zero_lt_one (q := (3 : ℝ))).mpr
        (by norm_num)
      refine hrp.congr ?_
      filter_upwards [ae_pos_chiSquaredMeasure zero_lt_one] with x hx
      rw [abs_of_pos hx, Real.rpow_ofNat]
    exact hX0_law.integrable_comp h1
  let ν (m : ℕ) : Measure ℝ :=
    (chiSquaredMeasure (m : ℝ)).map fun y ↦ (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ * (y - m)
  have hν_prob (m : ℕ) : IsProbabilityMeasure (ν m) := by
    have _ : IsProbabilityMeasure (chiSquaredMeasure (m : ℝ)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)
    infer_instance
  -- Berry--Esseen gives `kolmogorovCdfDist (cdf (ν m)) (cdf (gaussianReal 0 1)) → 0`.
  have hkol : Tendsto (fun m : ℕ ↦ kolmogorovCdfDist (cdf (ν m)) (cdf (gaussianReal 0 1)))
      atTop (𝓝 0) := by
    let C_be : ℝ := 27 * (∫ ω, |X 0 ω - 1| ^ 3 ∂P_inf) / (Real.sqrt 2) ^ 3
    have hbe_le (m : ℕ) (hm : 1 ≤ m) :
        kolmogorovCdfDist (cdf (ν m)) (cdf (gaussianReal 0 1)) ≤ C_be / Real.sqrt (m : ℝ) := by
      have hsum_law : HasLaw (fun ω ↦ ∑ j ∈ Finset.range m, X j ω)
          (chiSquaredMeasure (m : ℝ)) P_inf := by
        have hind_fin : iIndepFun (fun j : Fin m ↦ X j.val) P_inf :=
          hX_ind.precomp (g := fun j : Fin m ↦ j.val) Fin.val_injective
        have hfin := iIndepFun.hasLaw_sum_chiSquared hind_fin (k := fun _ : Fin m ↦ (1 : ℝ))
          fun j ↦ ⟨(measurable_pi_apply j.val).aemeasurable, Measure.infinitePi_map_eval _ j.val⟩
        have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range m, X j ω) = fun ω ↦ ∑ i : Fin m, X i.val ω :=
          funext fun ω ↦ (Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) m).symm
        rw [hsum_eq]
        simpa using hfin
      have hstd_law : HasLaw (fun ω ↦ (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ *
          ∑ j ∈ Finset.range m, (X j ω - 1)) (ν m) P_inf := by
        have h1 : (fun ω ↦ (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ *
            ∑ j ∈ Finset.range m, (X j ω - 1)) =
            (fun y ↦ (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ * (y - m)) ∘
              fun ω ↦ ∑ j ∈ Finset.range m, X j ω := by
          ext ω; simp [Finset.sum_sub_distrib]
        rw [h1]
        exact (hasLaw_map (by fun_prop)).comp hsum_law
      have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hX_ind hX_ident hint3
        (by rw [hvar]; norm_num) hm
      rw [hmean, hvar] at hbe
      have hcdf_eq (x : ℝ) : cdf (ν m) x = P_inf.real {ω | (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ *
          ∑ j ∈ Finset.range m, (X j ω - 1) ≤ x} := by
        rw [cdf_eq_real]
        exact (hstd_law.measureReal_eq (p := fun y ↦ y ≤ x) measurableSet_Iic).symm
      rw [kolmogorovCdfDist_def]
      simp_rw [hcdf_eq]
      calc sSup (Set.range fun x : ℝ ↦
            |P_inf.real {ω | (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ *
              ∑ j ∈ Finset.range m, (X j ω - 1) ≤ x} - cdf (gaussianReal 0 1) x|)
          ≤ 27 * (∫ ω, |X 0 ω - 1| ^ 3 ∂P_inf) / ((Real.sqrt 2) ^ 3 * Real.sqrt (m : ℝ)) := hbe
        _ = C_be / Real.sqrt (m : ℝ) := by dsimp only [C_be]; ring
    refine squeeze_zero' (Eventually.of_forall fun m ↦ by
        rw [kolmogorovCdfDist_def]
        exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _))
      (Filter.eventually_atTop.mpr ⟨1, hbe_le⟩) ?_
    have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := C_be)).div_atTop hsqrt_top
  -- Hence `(ν m).quantile u → gaussQuantile u`!
  have hν_q : Tendsto (fun m : ℕ ↦ (ν m).quantile u) atTop (𝓝 (gaussQuantile u)) := by
    have h := tendsto_genInvCdf_stdNormal_of_tendsto_kolmogorovCdfDist
      (fun m ↦ isCdf_cdf (ν m)) hkol hu.1 hu.2
    simpa [genInvCdf_cdf, stdNormalQuantile_eq_quantile, gaussQuantile_def] using h
  -- Express `(ν m).quantile u` in terms of `chiQuantile m u` for `m ≥ 1`!
  have hq_rel (m : ℕ) (hm : 1 ≤ m) :
      (ν m).quantile u = (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ *
        (chiQuantile m u ^ 2 - (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have _ : IsProbabilityMeasure (chiSquaredMeasure (m : ℝ)) :=
      isProbabilityMeasure_chiSquaredMeasure hm_pos.le
    have hlin_mono : Monotone (fun y : ℝ ↦ (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ * (y - m)) :=
      fun a b hab ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) (by positivity)
    have h1 : (ν m).quantile u = (Real.sqrt 2 * Real.sqrt (m : ℝ))⁻¹ *
        ((chiSquaredMeasure (m : ℝ)).quantile u - m) :=
      Measure.quantile_map_of_monotone hlin_mono (by fun_prop) hu.1 hu.2
    have h2 : chiQuantile m u = Real.sqrt ((chiSquaredMeasure (m : ℝ)).quantile u) := by
      rw [chiQuantile_def, chiMeasure_of_scale_pos zero_lt_one]
      have hsq1 : (fun x : ℝ ↦ (1 : ℝ) * Real.sqrt x) = Real.sqrt := by ext x; simp
      rw [hsq1]
      exact Measure.quantile_map_sqrt hu.1 hu.2
    have hq_nn : 0 ≤ (chiSquaredMeasure (m : ℝ)).quantile u :=
      Set.ordConnected_Ici.quantile_mem
        ((ae_pos_chiSquaredMeasure hm_pos).mono fun _ hx ↦ hx.le) hu.1 hu.2
    rw [h1, h2, Real.sq_sqrt hq_nn]
  -- Deduce `chiQuantile m u / √m → 1`, hence `√2 * (chiQuantile m u - √m) → gaussQuantile u`!
  have hratio : Tendsto (fun m : ℕ ↦ chiQuantile m u / Real.sqrt (m : ℝ)) atTop (𝓝 1) := by
    have hsq_eq : ∀ᶠ m : ℕ in atTop,
        (chiQuantile m u / Real.sqrt (m : ℝ)) ^ 2 =
          1 + Real.sqrt 2 / Real.sqrt (m : ℝ) * (ν m).quantile u := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      rw [hq_rel m hm, div_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hsm_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [Real.sq_sqrt hm_pos.le]; ring
    have hsq_tend : Tendsto (fun m : ℕ ↦ (chiQuantile m u / Real.sqrt (m : ℝ)) ^ 2)
        atTop (𝓝 1) := by
      refine Tendsto.congr' (hsq_eq.mono fun _ h ↦ h.symm) ?_
      have hzero : Tendsto (fun m : ℕ ↦ Real.sqrt 2 / Real.sqrt (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add (hzero.mul hν_q)
    have hnn : ∀ᶠ m : ℕ in atTop, 0 ≤ chiQuantile m u / Real.sqrt (m : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
        isProbabilityMeasure_chiMeasure hm_pos.le zero_lt_one
      have hchi_nn : 0 ≤ chiQuantile m u :=
        Set.ordConnected_Ici.quantile_mem
          ((ae_pos_chiMeasure hm_pos).mono fun _ hx ↦ hx.le) hu.1 hu.2
      exact div_nonneg hchi_nn (Real.sqrt_nonneg _)
    have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend)
    rw [Real.sqrt_one] at hrt
    exact hrt.congr' (hnn.mono fun m hm ↦ Real.sqrt_sq hm)
  have halg : ∀ᶠ m : ℕ in atTop,
      Real.sqrt 2 * (chiQuantile m u - Real.sqrt (m : ℝ)) =
        (ν m).quantile u * (2 / (chiQuantile m u / Real.sqrt (m : ℝ) + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
      isProbabilityMeasure_chiMeasure hm_pos.le zero_lt_one
    have hchi_nn : 0 ≤ chiQuantile m u :=
      Set.ordConnected_Ici.quantile_mem
        ((ae_pos_chiMeasure hm_pos).mono fun _ hx ↦ hx.le) hu.1 hu.2
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hden_pos : 0 < chiQuantile m u / Real.sqrt (m : ℝ) + 1 := by positivity
    rw [hq_rel m hm]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsm2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hsm_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne', hden_pos.ne']
    nlinarith [hsq2, hsm2]
  have hfac : Tendsto (fun m : ℕ ↦ 2 / (chiQuantile m u / Real.sqrt (m : ℝ) + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div
      (hratio.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num : (1 : ℝ) + 1 ≠ 0)
    rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num] at h
    exact h
  simpa using (hν_q.mul hfac).congr' (halg.mono fun _ h ↦ h.symm)

/-- Uniform 4th-moment bound `∫_{Ioo 0 1} (√2 (chiQuantile m u - √m))^4 ≤ 240` for `m ≥ 1`. -/
theorem integral_pow_four_chiQuantile_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Ioo (0 : ℝ) 1, (Real.sqrt 2 * (chiQuantile m u - Real.sqrt m)) ^ 4 ≤ 240 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hm_pos.le zero_lt_one
  have hmp := hasLaw_chiQuantile m
  have hpush : ∫ u in Ioo (0 : ℝ) 1, (Real.sqrt 2 * (chiQuantile m u - Real.sqrt m)) ^ 4 =
      ∫ x, (Real.sqrt 2 * (x - Real.sqrt m)) ^ 4 ∂chiMeasure (m : ℝ) 1 := by
    have h := hmp.integral_comp (f := fun x : ℝ ↦ (Real.sqrt 2 * (x - Real.sqrt m)) ^ 4)
      (by fun_prop)
    exact h
  rw [hpush]
  -- For `x ≥ 0`, `|x - √m| ≤ |x² - m| / √m`, so `(√2 (x - √m))^4 ≤ 4 (x² - m)^4 / m²`.
  have hpt : ∀ᵐ x ∂chiMeasure (m : ℝ) 1,
      (Real.sqrt 2 * (x - Real.sqrt m)) ^ 4 ≤ 4 * (x ^ 2 - (m : ℝ)) ^ 4 / (m : ℝ) ^ 2 := by
    filter_upwards [ae_pos_chiMeasure hm_pos] with x hx
    have hsq2 : (Real.sqrt 2) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
    rw [mul_pow, hsq2]
    have hfac : (x - Real.sqrt m) ^ 4 * (x + Real.sqrt m) ^ 4 = (x ^ 2 - (m : ℝ)) ^ 4 := by
      rw [← mul_pow, show (x - Real.sqrt m) * (x + Real.sqrt m) = x ^ 2 - (Real.sqrt m) ^ 2 by ring,
        Real.sq_sqrt hm_pos.le]
    have hden : (m : ℝ) ^ 2 ≤ (x + Real.sqrt m) ^ 4 := by
      have h1 : Real.sqrt (m : ℝ) ≤ x + Real.sqrt m := by linarith
      have h2 := pow_le_pow_left₀ hsm_pos.le h1 4
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hm_pos.le] at h2
      exact h2
    rw [le_div_iff₀ (sq_pos_of_pos hm_pos), ← hfac]
    have hnn4 : 0 ≤ (x - Real.sqrt m) ^ 4 := Even.pow_nonneg (by decide) _
    have h1 := mul_le_mul_of_nonneg_left hden (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hnn4)
    linarith
  have hi8 : Integrable (fun x : ℝ ↦ x ^ 8) (chiMeasure (m : ℝ) 1) :=
    integrable_pow_chiMeasure (m : ℝ) 1 8
  have hi6 : Integrable (fun x : ℝ ↦ 4 * (m : ℝ) * x ^ 6) (chiMeasure (m : ℝ) 1) :=
    (integrable_pow_chiMeasure (m : ℝ) 1 6).const_mul _
  have hi4 : Integrable (fun x : ℝ ↦ 6 * (m : ℝ) ^ 2 * x ^ 4) (chiMeasure (m : ℝ) 1) :=
    (integrable_pow_chiMeasure (m : ℝ) 1 4).const_mul _
  have hi2 : Integrable (fun x : ℝ ↦ 4 * (m : ℝ) ^ 3 * x ^ 2) (chiMeasure (m : ℝ) 1) :=
    (integrable_pow_chiMeasure (m : ℝ) 1 2).const_mul _
  have hi0 : Integrable (fun _ : ℝ ↦ (m : ℝ) ^ 4) (chiMeasure (m : ℝ) 1) :=
    integrable_const _
  have hi_sub1 : Integrable (fun x : ℝ ↦ x ^ 8 - 4 * (m : ℝ) * x ^ 6) (chiMeasure (m : ℝ) 1) :=
    hi8.sub hi6
  have hi_add1 : Integrable (fun x : ℝ ↦ x ^ 8 - 4 * (m : ℝ) * x ^ 6 + 6 * (m : ℝ) ^ 2 * x ^ 4)
      (chiMeasure (m : ℝ) 1) := hi_sub1.add hi4
  have hi_sub2 : Integrable (fun x : ℝ ↦ x ^ 8 - 4 * (m : ℝ) * x ^ 6 + 6 * (m : ℝ) ^ 2 * x ^ 4 -
      4 * (m : ℝ) ^ 3 * x ^ 2) (chiMeasure (m : ℝ) 1) := hi_add1.sub hi2
  have hint_rhs : Integrable (fun x : ℝ ↦ 4 * (x ^ 2 - (m : ℝ)) ^ 4 / (m : ℝ) ^ 2)
      (chiMeasure (m : ℝ) 1) := by
    have hexp (x : ℝ) : 4 * (x ^ 2 - (m : ℝ)) ^ 4 / (m : ℝ) ^ 2 =
        (4 / (m : ℝ) ^ 2) * (x ^ 8 - 4 * (m : ℝ) * x ^ 6 + 6 * (m : ℝ) ^ 2 * x ^ 4 -
          4 * (m : ℝ) ^ 3 * x ^ 2 + (m : ℝ) ^ 4) := by ring
    simp_rw [hexp]
    exact (hi_sub2.add hi0).const_mul (4 / (m : ℝ) ^ 2)
  have hint_lhs : Integrable (fun x : ℝ ↦ (Real.sqrt 2 * (x - Real.sqrt m)) ^ 4)
      (chiMeasure (m : ℝ) 1) :=
    hint_rhs.mono' (by fun_prop) (hpt.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]; exact hx)
  -- Compute exact even moments of `chiMeasure m 1`: `E[X^(2j)] = ∏_{i < j} (m + 2i)`.
  have hmom2j (j : ℕ) : ∫ x, x ^ (2 * j) ∂chiMeasure (m : ℝ) 1 =
      ∏ i ∈ Finset.range j, ((m : ℝ) + 2 * i) := by
    rw [integral_pow_chiMeasure hm_pos zero_lt_one (2 * j), one_pow, one_mul]
    have h2pow : (2 : ℝ) ^ (((2 * j : ℕ) : ℝ) / 2) = (2 : ℝ) ^ j := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
    rw [h2pow]
    clear h2pow
    induction j with
    | zero =>
        simp [div_self (Real.Gamma_pos_of_pos (half_pos hm_pos)).ne']
    | succ j ih =>
        rw [Finset.prod_range_succ, pow_succ, ← ih]
        have hg : Real.Gamma (((m : ℝ) + (2 * (j + 1) : ℕ)) / 2) =
            (((m : ℝ) + (2 * j : ℕ)) / 2) * Real.Gamma (((m : ℝ) + (2 * j : ℕ)) / 2) := by
          rw [show ((m : ℝ) + (2 * (j + 1) : ℕ)) / 2 = (((m : ℝ) + (2 * j : ℕ)) / 2) + 1 by
            push_cast; ring]
          exact Real.Gamma_add_one (by positivity)
        rw [hg]
        have hGne : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hm_pos)).ne'
        push_cast; field_simp [hGne]
  have hm2 : ∫ x, x ^ 2 ∂chiMeasure (m : ℝ) 1 = (m : ℝ) := by
    rw [hmom2j 1]; simp
  have hm4 : ∫ x, x ^ 4 ∂chiMeasure (m : ℝ) 1 = (m : ℝ) * ((m : ℝ) + 2) := by
    rw [hmom2j 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one]
    ring
  have hm6 : ∫ x, x ^ 6 ∂chiMeasure (m : ℝ) 1 = (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4) := by
    rw [hmom2j 3]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have hm8 : ∫ x, x ^ 8 ∂chiMeasure (m : ℝ) 1 =
      (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4) * ((m : ℝ) + 6) := by
    rw [hmom2j 4]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have hrhs_val : ∫ x, 4 * (x ^ 2 - (m : ℝ)) ^ 4 / (m : ℝ) ^ 2 ∂chiMeasure (m : ℝ) 1 =
      48 + 192 / (m : ℝ) := by
    have hexp (x : ℝ) : 4 * (x ^ 2 - (m : ℝ)) ^ 4 / (m : ℝ) ^ 2 =
        (4 / (m : ℝ) ^ 2) * (x ^ 8 - 4 * (m : ℝ) * x ^ 6 + 6 * (m : ℝ) ^ 2 * x ^ 4 -
          4 * (m : ℝ) ^ 3 * x ^ 2 + (m : ℝ) ^ 4) := by ring
    simp_rw [hexp]
    rw [integral_const_mul, integral_add hi_sub2 hi0, integral_sub hi_add1 hi2,
      integral_add hi_sub1 hi4, integral_sub hi8 hi6,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul, hm2, hm4, hm6, hm8]
    field_simp [hm_pos.ne']; ring
  calc ∫ x, (Real.sqrt 2 * (x - Real.sqrt m)) ^ 4 ∂chiMeasure (m : ℝ) 1
      ≤ ∫ x, 4 * (x ^ 2 - (m : ℝ)) ^ 4 / (m : ℝ) ^ 2 ∂chiMeasure (m : ℝ) 1 :=
        integral_mono_ae hint_lhs hint_rhs hpt
    _ = 48 + 192 / (m : ℝ) := hrhs_val
    _ ≤ 240 := by
        have h1 : 192 / (m : ℝ) ≤ 192 := div_le_self (by norm_num) (by exact_mod_cast hm)
        linarith

/-- **`L²(0, 1)` quantile coupling for `χ_m` variables**:
`∫ u in Ioo 0 1, (√2 * (chiQuantile m u - √m) - gaussQuantile u)^2 → 0` as `m → ∞`. -/
theorem tendsto_chiQuantile_L2 :
    Tendsto (fun m : ℕ ↦
      ∫ u in Ioo (0 : ℝ) 1, (Real.sqrt 2 * (chiQuantile m u - Real.sqrt m) - gaussQuantile u) ^ 2)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let f (m : ℕ) (u : ℝ) : ℝ :=
    (Real.sqrt 2 * (chiQuantile m u - Real.sqrt m) - gaussQuantile u) ^ 2
  have hg4 : ∫ u, (gaussQuantile u) ^ 4 ∂μ = 3 := by
    have hpush := hasLaw_gaussQuantile.integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simpa [μ] using hpush.trans (by simpa using h)
  have hgau4 : Integrable (fun u ↦ (gaussQuantile u) ^ 4) μ := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (4 : ℝ≥0)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h.congr (Eventually.of_forall fun x ↦ ?_)
      have h4 : ((4 : ℝ≥0) : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
      dsimp only
      rw [Real.norm_eq_abs, id_eq, h4, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    exact hasLaw_gaussQuantile.integrable_comp h1
  have hchi4 (m : ℕ) (hm : 1 ≤ m) :
      Integrable (fun u ↦ (Real.sqrt 2 * (chiQuantile m u - Real.sqrt m)) ^ 4) μ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have _ : IsProbabilityMeasure (chiMeasure (m : ℝ) 1) :=
      isProbabilityMeasure_chiMeasure hm_pos.le zero_lt_one
    have h1 : Integrable (fun x : ℝ ↦ (Real.sqrt 2 * (x - Real.sqrt m)) ^ 4)
        (chiMeasure (m : ℝ) 1) := by
      have hexp (x : ℝ) : (Real.sqrt 2 * (x - Real.sqrt m)) ^ 4 =
          4 * (x ^ 4 - 4 * Real.sqrt m * x ^ 3 + 6 * (m : ℝ) * x ^ 2 -
            4 * (m : ℝ) * Real.sqrt m * x + (m : ℝ) ^ 2) := by
        have hsq2 : (Real.sqrt 2) ^ 4 = 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
        have hsm2 : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        rw [mul_pow, hsq2]
        have h4 : (x - Real.sqrt m) ^ 4 = x ^ 4 - 4 * Real.sqrt m * x ^ 3 +
            6 * (Real.sqrt m) ^ 2 * x ^ 2 - 4 * (Real.sqrt m) ^ 2 * Real.sqrt m * x +
              ((Real.sqrt m) ^ 2) ^ 2 := by ring
        rw [h4, hsm2]
      simp_rw [hexp]
      have ha4 : Integrable (fun x : ℝ ↦ x ^ 4) (chiMeasure (m : ℝ) 1) :=
        integrable_pow_chiMeasure (m : ℝ) 1 4
      have ha3 : Integrable (fun x : ℝ ↦ 4 * Real.sqrt m * x ^ 3) (chiMeasure (m : ℝ) 1) :=
        (integrable_pow_chiMeasure (m : ℝ) 1 3).const_mul _
      have ha2 : Integrable (fun x : ℝ ↦ 6 * (m : ℝ) * x ^ 2) (chiMeasure (m : ℝ) 1) :=
        (integrable_pow_chiMeasure (m : ℝ) 1 2).const_mul _
      have ha1 : Integrable (fun x : ℝ ↦ 4 * (m : ℝ) * Real.sqrt m * x) (chiMeasure (m : ℝ) 1) :=
        ((integrable_pow_chiMeasure (m : ℝ) 1 1).congr
          (Eventually.of_forall fun x ↦ pow_one x)).const_mul _
      have ha0 : Integrable (fun _ : ℝ ↦ (m : ℝ) ^ 2) (chiMeasure (m : ℝ) 1) := integrable_const _
      exact ((((ha4.sub ha3).add ha2).sub ha1).add ha0).const_mul 4
    exact (hasLaw_chiQuantile m).integrable_comp h1
  have hf_sq_int (m : ℕ) (hm : 1 ≤ m) : Integrable (fun u ↦ (f m u) ^ 2) μ := by
    refine (((hchi4 m hm).add hgau4).const_mul 8).mono'
      (((measurable_const.mul ((measurable_chiQuantile m).sub measurable_const)).sub
        measurable_gaussQuantile).pow_const 2 |>.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    dsimp only [f, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    -- `((a - b)^2)^2 = (a - b)^4 ≤ 8 (a^4 + b^4)`.
    set a := Real.sqrt 2 * (chiQuantile m u - Real.sqrt m)
    set b := gaussQuantile u
    have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    nlinarith [sq_nonneg (a - b), h1, h2]
  have hf_sq_bound (m : ℕ) (hm : 1 ≤ m) : ∫ u, (f m u) ^ 2 ∂μ ≤ 1944 := by
    calc ∫ u, (f m u) ^ 2 ∂μ
        ≤ ∫ u, 8 * ((Real.sqrt 2 * (chiQuantile m u - Real.sqrt m)) ^ 4 +
            (gaussQuantile u) ^ 4) ∂μ := by
          refine integral_mono (hf_sq_int m hm) (((hchi4 m hm).add hgau4).const_mul 8) fun u ↦ ?_
          dsimp only [f]
          set a := Real.sqrt 2 * (chiQuantile m u - Real.sqrt m)
          set b := gaussQuantile u
          have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
          have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
            nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
          nlinarith [sq_nonneg (a - b), h1, h2]
      _ = 8 * ((∫ u, (Real.sqrt 2 * (chiQuantile m u - Real.sqrt m)) ^ 4 ∂μ) +
            ∫ u, (gaussQuantile u) ^ 4 ∂μ) := by
          rw [integral_const_mul, integral_add (hchi4 m hm) hgau4]
      _ ≤ 8 * (240 + 3) := by linarith [integral_pow_four_chiQuantile_le hm, hg4]
      _ = 1944 := by norm_num
  -- Truncation at `R` + DCT + uniform tail bound `≤ 1944 / R`!
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := 3888 / ε
  have hR : 0 < R := by positivity
  have htrunc_tend : Tendsto (fun m : ℕ ↦ ∫ u, min (f m u) R ∂μ) atTop (𝓝 0) := by
    have h0 : ∫ _u, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ R)
      (fun m ↦ (((measurable_const.mul ((measurable_chiQuantile m).sub measurable_const)).sub
        measurable_gaussQuantile).pow_const 2 |>.min measurable_const).aestronglyMeasurable)
      (integrable_const R)
      (fun m ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hR.le)]
        exact min_le_right _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hpt := tendsto_chiQuantile_pointwise hu
    have hsq : Tendsto (fun m ↦ f m u) atTop (𝓝 0) := by
      have h := (hpt.sub (tendsto_const_nhds (x := gaussQuantile u))).pow 2
      simpa [f] using h
    simpa [min_eq_left hR.le] using hsq.min (tendsto_const_nhds (x := R))
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htrunc_tend (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨max M 1, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
  have hmM : M ≤ m := (le_max_left M 1).trans hm
  have hfm_int : Integrable (f m) μ :=
    ((hf_sq_int m hm1).add (integrable_const (1 : ℝ))).mono'
      (((measurable_const.mul ((measurable_chiQuantile m).sub measurable_const)).sub
        measurable_gaussQuantile).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        have hf_nn : 0 ≤ f m u := sq_nonneg _
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg hf_nn]
        nlinarith [sq_nonneg (f m u - 1)])
  have hpt_split (u : ℝ) : f m u ≤ min (f m u) R + (f m u) ^ 2 / R := by
    by_cases hle : f m u ≤ R
    · rw [min_eq_left hle]; linarith [div_nonneg (sq_nonneg (f m u)) hR.le]
    · have hgt : R < f m u := not_le.mp hle
      rw [min_eq_right hgt.le]
      have h1 : f m u ≤ (f m u) ^ 2 / R := by
        rw [le_div_iff₀ hR]; nlinarith
      linarith
  have hmin_int : Integrable (fun u ↦ min (f m u) R) μ :=
    (integrable_const R).mono'
      ((((measurable_const.mul ((measurable_chiQuantile m).sub measurable_const)).sub
        measurable_gaussQuantile).pow_const 2 |>.min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hR.le)]
        exact min_le_right _ _)
  have hint_le : ∫ u, f m u ∂μ ≤ (∫ u, min (f m u) R ∂μ) + (∫ u, (f m u) ^ 2 ∂μ) / R := by
    rw [← integral_div, ← integral_add hmin_int ((hf_sq_int m hm1).div_const R)]
    exact integral_mono hfm_int (hmin_int.add ((hf_sq_int m hm1).div_const R)) hpt_split
  have htr : ∫ u, min (f m u) R ∂μ < ε / 2 := by
    have h := hM m hmM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun u ↦ le_min (sq_nonneg _) hR.le)]
      at h
    exact h
  have htail : (∫ u, (f m u) ^ 2 ∂μ) / R ≤ ε / 2 := by
    calc (∫ u, (f m u) ^ 2 ∂μ) / R ≤ 1944 / R :=
          div_le_div_of_nonneg_right (hf_sq_bound m hm1) hR.le
      _ = ε / 2 := by dsimp only [R]; field_simp; ring
  have hnn : 0 ≤ ∫ u, f m u ∂μ := integral_nonneg fun u ↦ sq_nonneg _
  change dist (∫ u, f m u ∂μ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end ProbabilityTheory
