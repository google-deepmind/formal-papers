module

public import PaperLib.Probability.EmpiricalProcess.CubeMultilinear

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap

/-!
# Cube Empirical Tightness, Uniform Grid Approximation, and FDD CLT

This module proves the uniform grid-interpolation tail bound
`measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge_le` (and its vanishing-in-probability
triangular-array corollary `tendsto_measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge`),
dyadic-chaining tightness `isTightMeasureSet_range_map_cubeMultilinearInterp` in
`C(Cube01 l, ℝ)` under $1$-Lipschitz marginals, and the finite-dimensional multivariate empirical
central limit theorem `tendstoInDistribution_evalFinset_cubeEmpiricalProcess` converging to
`ContinuousMap.evalFinset I` under `pinnedBridgeLaw μ hcont`.

## Main declarations

- **Uniform grid-approximation discrepancy**:
  `ProbabilityTheory.measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge_le`,
  `ProbabilityTheory.tendsto_measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge`.
- **Tightness in `C(Cube01 l, ℝ)`**:
  `ProbabilityTheory.isTightMeasureSet_range_map_cubeMultilinearInterp`.
- **Finite-dimensional multivariate empirical CLT**:
  `ProbabilityTheory.tendstoInDistribution_evalFinset_cubeEmpiricalProcess`.

## References

* Youri Davydov, Arkady Tempelman, *Randomized limit theorems for stationary ergodic random
  processes and fields*, arXiv:2201.08981 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Uniform Grid-Interpolation Discrepancy Bound -/

section UniformGridApproximation

private lemma abs_cubeEmpiricalProcess_le_sqrt {l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (k : ℕ) {U : ℕ → Ω → Cube01 l}
    (hU0 : Measurable (U 0)) (ω : Ω) (x : Cube01 l) :
    |cubeEmpiricalProcess k U (cubeCdf (P.map (U 0))) ω x| ≤ √(k : ℝ) := by
  have : IsProbabilityMeasure (P.map (U 0)) :=
    (Measure.isProbabilityMeasure_map_iff hU0.aemeasurable).mpr inferInstance
  rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
    ⟨by linarith [cubeEmpiricalCdf_nonneg k U ω x, cubeCdf_le_one (P.map (U 0)) x],
      by linarith [cubeEmpiricalCdf_le_one k U ω x, cubeCdf_nonneg (P.map (U 0)) x]⟩)

/-- **Uniform grid-interpolation discrepancy bound** under $1$-Lipschitz marginals: the uniform
error $\sup_x |V_{k, U, J}(\omega, x) - \mathcal{I}_k(V_{k, U, J}(\omega))(x)|$ is
$O_{\mathbb{P}}(k^{-1/(2l+2)})$ and vanishes in probability as $k \to \infty$. -/
theorem measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge_le (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {k : ℕ}, 1 ≤ k → {U : ℕ → Ω → Cube01 l} →
      (∀ i < k, Measurable (U i)) →
      iIndepFun ((Finset.range k).restrict U) P →
      (∀ i < k, P.map (U i) = P.map (U 0)) →
      HasLipschitzCubeMarginals (P.map (U 0)) →
      ∀ {ε : ℝ}, 0 < ε →
      P.real {ω | ε ≤ sSup (Set.range fun x : Cube01 l ↦
        |cubeEmpiricalProcess k U (cubeCdf (P.map (U 0))) ω x -
          cubeMultilinearInterp k (cubeEmpiricalProcess k U (cubeCdf (P.map (U 0))) ω) x|)} ≤
        (if ε / 2 ≤ 2 * (l : ℝ) / √(k : ℝ) then 1 else 0) +
          C / ((ε / 2) ^ (2 * l + 2) * (k : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hmom⟩ := integral_abs_cubeMultilinearInterp_sub_pow_le l
  refine ⟨C₀, hC₀_pos, fun {Ω} _ P _ {k} hk {U} hU_meas hindep hiid hlip {ε} hε ↦ ?_⟩
  let μ₀ : Measure (Cube01 l) := P.map (U 0)
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (hU_meas 0 (by omega)).aemeasurable).mpr inferInstance
  let J := cubeCdf μ₀
  let V := cubeEmpiricalProcess k U J
  by_cases hcond : ε / 2 ≤ 2 * (l : ℝ) / √(k : ℝ)
  · simp only [hcond, ↓reduceIte]
    exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
  · simp only [hcond, ↓reduceIte, zero_add]
    push Not at hcond
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · have hemp : {ω : Ω | ε ≤ sSup (Set.range fun x : Cube01 0 ↦
          |V ω x - cubeMultilinearInterp k (V ω) x|)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hε.not_ge (hω.trans ?_)
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        have hx1 : x = 1 := Subsingleton.elim x 1
        dsimp only
        rw [hx1, cubeMultilinearInterp_one hk, sub_self, abs_zero]
      rw [hemp, measureReal_empty]; positivity
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      let p : ℕ := 2 * l + 2
      let loPt : (Fin l → Fin k) → Cube01 l := fun cell ↦
        cubeGridPt k fun r ↦ ⟨(cell r).val, by omega⟩
      let hiPt : (Fin l → Fin k) → Cube01 l := fun cell ↦
        cubeGridPt k fun r ↦ ⟨(cell r).val + 1, by omega⟩
      have hsub : {ω : Ω | ε ≤ sSup (Set.range fun x : Cube01 l ↦
            |V ω x - cubeMultilinearInterp k (V ω) x|)} ⊆
          ⋃ cell : Fin l → Fin k, {ω : Ω | ε / 2 ≤
            |cubeMultilinearInterp k (V ω) (hiPt cell) -
              cubeMultilinearInterp k (V ω) (loPt cell)|} := by
        intro ω hω
        have hbdd : BddAbove (Set.range fun x : Cube01 l ↦
            |V ω x - cubeMultilinearInterp k (V ω) x|) := by
          refine ⟨2 * √(k : ℝ), ?_⟩
          rintro _ ⟨x, rfl⟩
          have hV_le : |V ω x| ≤ √(k : ℝ) :=
            abs_cubeEmpiricalProcess_le_sqrt k (hU_meas 0 (by omega)) ω x
          have hI_le : |cubeMultilinearInterp k (V ω) x| ≤ √(k : ℝ) :=
            abs_cubeMultilinearInterp_le k
              (fun m ↦ abs_cubeEmpiricalProcess_le_sqrt k (hU_meas 0 (by omega)) ω _) x
          linarith [abs_sub (V ω x) (cubeMultilinearInterp k (V ω) x)]
        have hlt_sup : 2 * (l : ℝ) / √(k : ℝ) + ε / 2 < ε := by linarith
        obtain ⟨_, ⟨x, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
          (hlt_sup.trans_le hω)
        let cell : Fin l → Fin k := fun r ↦
          ⟨min (k - 1) ⌊(k : ℝ) * (x r : ℝ)⌋₊,
            Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)⟩
        refine Set.mem_iUnion.mpr ⟨cell, ?_⟩
        have hlo_le_x : loPt cell ≤ x := fun r ↦ by
          obtain ⟨_, ha_le, _, _, _, _⟩ := cubeHatBasis_cell_split hk (x r)
          change ((cell r).val : ℝ) / (k : ℝ) ≤ (x r : ℝ)
          rwa [div_le_iff₀ hk_pos, mul_comm]
        have hx_le_hi : x ≤ hiPt cell := fun r ↦ by
          obtain ⟨_, _, hu_le, _, _, _⟩ := cubeHatBasis_cell_split hk (x r)
          change (x r : ℝ) ≤ (((cell r).val + 1 : ℕ) : ℝ) / (k : ℝ)
          rw [le_div_iff₀ hk_pos, Nat.cast_add, Nat.cast_one, mul_comm]; exact hu_le
        have hlo_hi : loPt cell ≤ hiPt cell := hlo_le_x.trans hx_le_hi
        let Δ : ℝ := √(k : ℝ) * (J (hiPt cell) - J (loPt cell))
        have hΔ_nn : 0 ≤ Δ := mul_nonneg (Real.sqrt_nonneg _)
          (sub_nonneg.mpr (monotone_cubeCdf μ₀ hlo_hi))
        have h2Δ_le : 2 * Δ ≤ 2 * (l : ℝ) / √(k : ℝ) := by
          have hJ_sub : J (hiPt cell) - J (loPt cell) ≤ (l : ℝ) * (k : ℝ)⁻¹ := by
            refine (cubeCdf_sub_le_of_hasLipschitzCubeMarginals hlip hlo_hi).trans ?_
            have hstep (r : Fin l) : (hiPt cell r : ℝ) - (loPt cell r : ℝ) = (k : ℝ)⁻¹ := by
              change (((cell r).val + 1 : ℕ) : ℝ) / (k : ℝ) - ((cell r).val : ℝ) / (k : ℝ) =
                  (k : ℝ)⁻¹
              push_cast; field_simp [hk_pos.ne']; ring
            simp [hstep]
          calc 2 * Δ ≤ 2 * √(k : ℝ) * ((l : ℝ) * (k : ℝ)⁻¹) := by
                dsimp [Δ]; nlinarith [Real.sqrt_nonneg (k : ℝ)]
            _ = 2 * (l : ℝ) / √(k : ℝ) := by
                field_simp [(Real.sqrt_ne_zero'.mpr hk_pos)]
                rw [Real.sq_sqrt hk_pos.le]
        have hbox {u : Cube01 l} (h1 : loPt cell ≤ u) (h2 : u ≤ hiPt cell) :
            V ω (loPt cell) - Δ ≤ V ω u ∧ V ω u ≤ V ω (hiPt cell) + Δ := by
          have hH1 : cubeEmpiricalCdf k U ω (loPt cell) ≤ cubeEmpiricalCdf k U ω u :=
            monotone_cubeEmpiricalCdf k U ω h1
          have hH2 : cubeEmpiricalCdf k U ω u ≤ cubeEmpiricalCdf k U ω (hiPt cell) :=
            monotone_cubeEmpiricalCdf k U ω h2
          have hJ1 : J (loPt cell) ≤ J u := monotone_cubeCdf μ₀ h1
          have hJ2 : J u ≤ J (hiPt cell) := monotone_cubeCdf μ₀ h2
          refine ⟨?_, ?_⟩ <;> (dsimp only [V, Δ]; simp only [cubeEmpiricalProcess_def])
          · nlinarith [Real.sqrt_nonneg (k : ℝ)]
          · nlinarith [Real.sqrt_nonneg (k : ℝ)]
        have hVx := hbox hlo_le_x hx_le_hi
        have hI_box : V ω (loPt cell) - Δ ≤ cubeMultilinearInterp k (V ω) x ∧
            cubeMultilinearInterp k (V ω) x ≤ V ω (hiPt cell) + Δ := by
          have hterm_bds (m : Fin l → Fin (k + 1)) :
              (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * (V ω (loPt cell) - Δ) ≤
                (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * V ω (cubeGridPt k m) ∧
                (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * V ω (cubeGridPt k m) ≤
                  (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) * (V ω (hiPt cell) + Δ) := by
            have hwt_nn : 0 ≤ ∏ r : Fin l, cubeHatBasis k (m r).val (x r) :=
              Finset.prod_nonneg fun r _ ↦ cubeHatBasis_nonneg _ _ _
            by_cases hwt0 : (∏ r : Fin l, cubeHatBasis k (m r).val (x r)) = 0
            · simp [hwt0]
            · have hactive (r : Fin l) :
                  (m r).val = (cell r).val ∨ (m r).val = (cell r).val + 1 := by
                by_contra! hnot
                obtain ⟨_, _, _, _, _, h_zero⟩ := cubeHatBasis_cell_split hk (x r)
                exact hwt0 (Finset.prod_eq_zero (Finset.mem_univ r)
                  (h_zero (m r) hnot.1 hnot.2))
              have hm_lo : loPt cell ≤ cubeGridPt k m := fun r ↦ by
                change ((cell r).val : ℝ) / (k : ℝ) ≤ ((m r).val : ℝ) / (k : ℝ)
                gcongr
                exact_mod_cast (hactive r).elim (fun h ↦ h.symm.le) fun h ↦ by
                  rw [h]; exact Nat.le_succ _
              have hm_hi : cubeGridPt k m ≤ hiPt cell := fun r ↦ by
                change ((m r).val : ℝ) / (k : ℝ) ≤ (((cell r).val + 1 : ℕ) : ℝ) / (k : ℝ)
                gcongr
                exact_mod_cast (hactive r).elim (fun h ↦ by
                  rw [h]; exact Nat.le_succ _) le_of_eq
              exact ⟨mul_le_mul_of_nonneg_left (hbox hm_lo hm_hi).1 hwt_nn,
                mul_le_mul_of_nonneg_left (hbox hm_lo hm_hi).2 hwt_nn⟩
          rw [cubeMultilinearInterp_apply]
          refine ⟨?_, ?_⟩
          · have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l → Fin (k + 1))))
              fun m _ ↦ (hterm_bds m).1
            rwa [← Finset.sum_mul, sum_prod_cubeHatBasis_eq_one, one_mul] at h1
          · have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l → Fin (k + 1))))
              fun m _ ↦ (hterm_bds m).2
            rwa [← Finset.sum_mul, sum_prod_cubeHatBasis_eq_one, one_mul] at h2
        have hdiff_le : |V ω x - cubeMultilinearInterp k (V ω) x| ≤
            |V ω (hiPt cell) - V ω (loPt cell)| + 2 * Δ := by
          rw [abs_le]
          exact ⟨by linarith [hVx.1, hI_box.2, le_abs_self (V ω (hiPt cell) - V ω (loPt cell))],
            by linarith [hVx.2, hI_box.1, le_abs_self (V ω (hiPt cell) - V ω (loPt cell))]⟩
        simp only [Set.mem_ofPred_eq]
        rw [cubeMultilinearInterp_gridPt hk (V ω) (fun r ↦ ⟨(cell r).val + 1, by omega⟩),
          cubeMultilinearInterp_gridPt hk (V ω) (fun r ↦ ⟨(cell r).val, by omega⟩)]
        change ε / 2 ≤ |V ω (hiPt cell) - V ω (loPt cell)|
        linarith
      have hcell_prob (cell : Fin l → Fin k) :
          P.real {ω : Ω | ε / 2 ≤
            |cubeMultilinearInterp k (V ω) (hiPt cell) -
              cubeMultilinearInterp k (V ω) (loPt cell)|} ≤
            C₀ * (k : ℝ)⁻¹ ^ (l + 1) / (ε / 2) ^ p := by
        let D_cell : Ω → ℝ := fun ω ↦
          |cubeMultilinearInterp k (V ω) (hiPt cell) - cubeMultilinearInterp k (V ω) (loPt cell)|
        have hD_meas : Measurable D_cell := by
          refine continuous_abs.measurable.comp (Measurable.sub ?_ ?_) <;>
            exact Finset.measurable_sum _ fun m _ ↦ measurable_const.mul <|
              measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
                (measurable_cubeQuadrantIndicator _).comp
                  (hU_meas i (Finset.mem_range.mp hi)))).sub measurable_const)
        have hdist_cell : dist (hiPt cell) (loPt cell) ≤ (k : ℝ)⁻¹ :=
          (dist_pi_le_iff (inv_nonneg.mpr hk_pos.le)).mpr fun r ↦ by
            change |(((cell r).val + 1 : ℕ) : ℝ) / (k : ℝ) - ((cell r).val : ℝ) / (k : ℝ)| ≤
                (k : ℝ)⁻¹
            rw [show (((cell r).val + 1 : ℕ) : ℝ) / (k : ℝ) - ((cell r).val : ℝ) / (k : ℝ) =
                (k : ℝ)⁻¹
              by push_cast; field_simp [hk_pos.ne']; ring, abs_of_pos (inv_pos.mpr hk_pos)]
        have hp_ne0 : ENNReal.ofReal (p : ℝ) ≠ 0 :=
          ENNReal.ofReal_pos.mpr (by positivity) |>.ne'
        have hmarkov := mul_meas_ge_le_pow_eLpNorm' (μ := P) (f := D_cell)
          (p := ENNReal.ofReal (p : ℝ)) hp_ne0 ENNReal.ofReal_ne_top (ENNReal.ofReal (ε / 2))
        have heLp_eq : eLpNorm D_cell (ENNReal.ofReal (p : ℝ)) P ^ (p : ℝ) =
            ENNReal.ofReal (∫ ω, D_cell ω ^ p ∂P) := by
          have hLp_D : MemLp D_cell (ENNReal.ofReal (p : ℝ)) P := by
            refine MemLp.of_bound hD_meas.aestronglyMeasurable (2 * (√(k : ℝ) + 1))
              (ae_of_all _ fun ω ↦ ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            have hI_bdd (u : Cube01 l) : |cubeMultilinearInterp k (V ω) u| ≤ √(k : ℝ) + 1 :=
              (abs_cubeMultilinearInterp_le k
                (fun m ↦ abs_cubeEmpiricalProcess_le_sqrt k (hU_meas 0 (by omega)) ω _) u).trans
                (le_add_of_nonneg_right zero_le_one)
            linarith [abs_sub (cubeMultilinearInterp k (V ω) (hiPt cell))
              (cubeMultilinearInterp k (V ω) (loPt cell)), hI_bdd (hiPt cell), hI_bdd (loPt cell)]
          rw [eLpNorm_rpow_eq_ofReal_integral (by dsimp [p]; positivity) hLp_D]
          congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [Real.rpow_natCast, Real.norm_of_nonneg (abs_nonneg _)]
        have hset_eq : {ω : Ω | ENNReal.ofReal (ε / 2) ≤ ‖D_cell ω‖ₑ} =
            {ω : Ω | ε / 2 ≤ D_cell ω} := by
          ext ω
          have hnn : 0 ≤ D_cell ω := abs_nonneg _
          simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal hnn,
            ENNReal.ofReal_le_ofReal_iff hnn]
        rw [ENNReal.toReal_ofReal (by dsimp [p]; positivity), hset_eq, heLp_eq,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by dsimp [p]; positivity),
          Real.rpow_natCast] at hmarkov
        have hreal := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top P _)) ENNReal.ofReal_ne_top).mpr hmarkov
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) p),
          ← measureReal_def] at hreal
        have hmom_cell : ∫ ω, D_cell ω ^ p ∂P ≤ C₀ * (k : ℝ)⁻¹ ^ (l + 1) :=
          (hmom P k hU_meas hindep hiid hlip (hiPt cell) (loPt cell)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist_cell (l + 1)) hC₀_pos.le)
        rw [le_div_iff₀' (by positivity)]
        exact hreal.trans hmom_cell
      calc P.real {ω | ε ≤ sSup (Set.range fun x : Cube01 l ↦
            |V ω x - cubeMultilinearInterp k (V ω) x|)}
        _ ≤ P.real (⋃ cell : Fin l → Fin k, {ω : Ω | ε / 2 ≤
              |cubeMultilinearInterp k (V ω) (hiPt cell) -
                cubeMultilinearInterp k (V ω) (loPt cell)|}) := measureReal_mono hsub
        _ ≤ ∑ cell : Fin l → Fin k, P.real {ω : Ω | ε / 2 ≤
              |cubeMultilinearInterp k (V ω) (hiPt cell) -
                cubeMultilinearInterp k (V ω) (loPt cell)|} := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _cell : Fin l → Fin k, (C₀ * (k : ℝ)⁻¹ ^ (l + 1) / (ε / 2) ^ p) :=
            Finset.sum_le_sum fun cell _ ↦ hcell_prob cell
        _ = C₀ / ((ε / 2) ^ p * (k : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, pow_succ, inv_pow]
            field_simp [hk_pos.ne', (pow_pos (half_pos hε) p).ne']

/-- **Triangular-array uniform grid-approximation convergence in probability**: along any
sequence `k n → ∞` with `1`-Lipschitz marginals, the uniform discrepancy
$\sup_x |V_{k_n, U_n, J_n}(\omega, x) - \mathcal{I}_{k_n}(V_{k_n, U_n, J_n}(\omega))(x)|$
converges to `0` in probability. -/
theorem tendsto_measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge {l : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {U : (n : ℕ) → ℕ → Ω n → Cube01 l}
    (hU_meas : ∀ n, ∀ i < k n, Measurable (U n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (U n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (U n i) = (P n).map (U n 0))
    (hlip : ∀ n, HasLipschitzCubeMarginals ((P n).map (U n 0)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ sSup (Set.range fun x : Cube01 l ↦
      |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω x -
        cubeMultilinearInterp (k n)
          (cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω) x|)})
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := measureReal_sSup_abs_cubeEmpiricalProcess_sub_interp_ge_le l
  have hsqrt : Tendsto (fun n ↦ 2 * (l : ℝ) / √(k n : ℝ)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    rw [show (0 : ℝ) = 2 * (l : ℝ) * 0 by ring]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)))
  have htail : Tendsto (fun n ↦ C / ((ε / 2) ^ (2 * l + 2) * (k n : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ ((ε / 2) ^ (2 * l + 2) * (k n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <| Tendsto.const_mul_atTop (pow_pos (half_pos hε) _)
        (tendsto_natCast_atTop_atTop.comp hk)
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 1),
    hsqrt.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hn2
  have hb := hbound (P n) hn1 (hU_meas n) (hindep n) (hiid n) (hlip n) hε
  simp only [hn2.not_ge, ↓reduceIte, zero_add] at hb
  exact hb

end UniformGridApproximation

/-! ### 2. Dyadic-Chaining Tightness in `C(Cube01 l, ℝ)` -/

section Tightness

private def dyadicIdxVec {l : ℕ} (m : ℕ) (x : Cube01 l) : Fin l → Fin (2 ^ m + 1) :=
  fun r ↦ ⟨min (2 ^ m) (⌊(2 : ℝ) ^ m * (x r : ℝ)⌋₊ + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩

private def dyadicProj {l : ℕ} (m : ℕ) (x : Cube01 l) : Cube01 l :=
  cubeGridPt (2 ^ m) (dyadicIdxVec m x)

private lemma dyadicProj_props {l : ℕ} (m : ℕ) (x : Cube01 l) :
    x ≤ dyadicProj m x ∧ dist (dyadicProj m x) x ≤ (2 : ℝ)⁻¹ ^ m ∧
      ∀ r : Fin l, (dyadicIdxVec m x r).val = ((dyadicIdxVec (m + 1) x r).val + 1) / 2 := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨fun r ↦ ?_, (dist_pi_le_iff (by positivity)).mpr fun r ↦ ?_, fun r ↦ ?_⟩
  · change (x r : ℝ) ≤ ((dyadicIdxVec m x r).val : ℝ) / ((2 ^ m : ℕ) : ℝ)
    rw [Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ h2m_pos, mul_comm]
    rcases le_or_gt (2 ^ m) (⌊(2 : ℝ) ^ m * (x r : ℝ)⌋₊ + 1) with hle | hlt
    · simp only [dyadicIdxVec, min_eq_left hle, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right h2m_pos.le (x r).property.2
    · simp only [dyadicIdxVec, min_eq_right hlt.le, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
  · have hge : (x r : ℝ) ≤ (dyadicProj m x r : ℝ) := by
      change (x r : ℝ) ≤ ((dyadicIdxVec m x r).val : ℝ) / ((2 ^ m : ℕ) : ℝ)
      rw [Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ h2m_pos, mul_comm]
      rcases le_or_gt (2 ^ m) (⌊(2 : ℝ) ^ m * (x r : ℝ)⌋₊ + 1) with hle | hlt
      · simp only [dyadicIdxVec, min_eq_left hle, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_of_le_one_right h2m_pos.le (x r).property.2
      · simp only [dyadicIdxVec, min_eq_right hlt.le, Nat.cast_add, Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
    change |(dyadicProj m x r : ℝ) - (x r : ℝ)| ≤ (2 : ℝ)⁻¹ ^ m
    rw [abs_of_nonneg (sub_nonneg.mpr hge), sub_le_iff_le_add', inv_pow, ← one_div]
    change ((dyadicIdxVec m x r).val : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ (x r : ℝ) + 1 / (2 : ℝ) ^ m
    rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ h2m_pos, add_mul, one_div_mul_cancel h2m_pos.ne']
    have hle_fl : ((dyadicIdxVec m x r).val : ℝ) ≤ (⌊(2 : ℝ) ^ m * (x r : ℝ)⌋₊ : ℝ) + 1 := by
      dsimp [dyadicIdxVec]
      exact_mod_cast min_le_right (2 ^ m) (⌊(2 : ℝ) ^ m * (x r : ℝ)⌋₊ + 1)
    linarith [Nat.floor_le (mul_nonneg h2m_pos.le (x r).property.1)]
  · dsimp only [dyadicIdxVec]
    set y : ℝ := (2 : ℝ) ^ m * (x r : ℝ)
    have hy_nn : 0 ≤ y := mul_nonneg h2m_pos.le (x r).property.1
    have h2y : (2 : ℝ) ^ (m + 1) * (x r : ℝ) = 2 * y := by rw [pow_succ']; ring
    rw [h2y]
    have hfl1 : 2 * ⌊y⌋₊ ≤ ⌊2 * y⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le hy_nn])
    have hfl2 : ⌊2 * y⌋₊ < 2 * ⌊y⌋₊ + 2 :=
      (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith [Nat.lt_floor_add_one y])
    have h2pow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    omega

/-- **Tightness of multilinearly interpolated empirical processes in `C(Cube01 l, ℝ)`** under
$1$-Lipschitz marginals across arbitrary sequences of probability spaces and sample sizes. -/
theorem isTightMeasureSet_range_map_cubeMultilinearInterp {l : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] (k : ℕ → ℕ)
    {U : (n : ℕ) → ℕ → Ω n → Cube01 l}
    (hU_meas : ∀ n, ∀ i < k n, Measurable (U n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (U n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (U n i) = (P n).map (U n 0))
    (hlip : ∀ n, HasLipschitzCubeMarginals ((P n).map (U n 0))) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map fun ω ↦
      cubeMultilinearInterp (k n) (cubeEmpiricalProcess (k n) (U n)
        (cubeCdf ((P n).map (U n 0))) ω)) := by
  obtain ⟨C₀, hC₀_pos, hmom⟩ := integral_abs_cubeMultilinearInterp_sub_pow_le l
  let p : ℕ := 2 * l + 2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp [p]; positivity
  let W_n : (n : ℕ) → Ω n → C(Cube01 l, ℝ) := fun n ω ↦
    cubeMultilinearInterp (k n) (cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) ω)
  have hWn_meas (n : ℕ) : Measurable (W_n n) :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun x _ ↦
      Finset.measurable_sum _ fun m _ ↦ measurable_const.mul <|
        measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
          (measurable_cubeQuadrantIndicator _).comp
            (hU_meas n i (Finset.mem_range.mp hi)))).sub measurable_const)
  have hmarkov_pair (n : ℕ) (x y : Cube01 l) {θ : ℝ} (hθ : 0 < θ) :
      (P n) {ω | θ ≤ |W_n n ω x - W_n n ω y|} ≤
        ENNReal.ofReal (C₀ * dist x y ^ (l + 1) / θ ^ p) := by
    let D : Ω n → ℝ := fun ω ↦ |W_n n ω x - W_n n ω y|
    have hD_meas : Measurable D := continuous_abs.measurable.comp
      (((ContinuousMap.measurable_eval x).comp (hWn_meas n)).sub
        ((ContinuousMap.measurable_eval y).comp (hWn_meas n)))
    have hD_Lp : MemLp D (ENNReal.ofReal (p : ℝ)) (P n) := by
      refine MemLp.of_bound hD_meas.aestronglyMeasurable (2 * (√(k n : ℝ) + 1))
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      rcases Nat.eq_zero_or_pos (k n) with hk0 | hk_pos
      · simp [W_n, hk0]
      · have hI_bdd (u : Cube01 l) : |W_n n ω u| ≤ √(k n : ℝ) + 1 :=
          (abs_cubeMultilinearInterp_le (k n)
            (fun m ↦ abs_cubeEmpiricalProcess_le_sqrt (k n) (hU_meas n 0 hk_pos) ω _) u).trans
            (le_add_of_nonneg_right zero_le_one)
        linarith [abs_sub (W_n n ω x) (W_n n ω y), hI_bdd x, hI_bdd y]
    have hp_ne0 : ENNReal.ofReal (p : ℝ) ≠ 0 := ENNReal.ofReal_pos.mpr hp_pos |>.ne'
    have hmk := mul_meas_ge_le_pow_eLpNorm' (μ := P n) (f := D)
      (p := ENNReal.ofReal (p : ℝ)) hp_ne0 ENNReal.ofReal_ne_top (ENNReal.ofReal θ)
    have heLp : eLpNorm D (ENNReal.ofReal (p : ℝ)) (P n) ^ (p : ℝ) ≤
        ENNReal.ofReal (C₀ * dist x y ^ (l + 1)) := by
      rw [eLpNorm_rpow_eq_ofReal_integral hp_pos hD_Lp]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (∫ ω, ‖D ω‖ ^ (p : ℝ) ∂(P n)) = ∫ ω, D ω ^ p ∂(P n) :=
        integral_congr_ae <| ae_of_all _ fun ω ↦ by
          dsimp only; rw [Real.rpow_natCast, Real.norm_of_nonneg (abs_nonneg _)]
      rw [heq]
      rcases Nat.eq_zero_or_pos (k n) with hk0 | hk_pos
      · have hp0 : p ≠ 0 := by dsimp [p]; omega
        have h0 : ∀ ω, D ω ^ p = 0 := fun ω ↦ by simp [D, W_n, hk0, zero_pow hp0]
        simp only [h0, integral_zero]; positivity
      · exact hmom (P n) (k n) (hU_meas n) (hindep n) (hiid n) (hlip n) x y
    have hset : {ω : Ω n | ENNReal.ofReal θ ≤ ‖D ω‖ₑ} = {ω | θ ≤ D ω} := by
      ext ω
      have hnn : 0 ≤ D ω := abs_nonneg _
      simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_le_ofReal_iff hnn]
    rw [ENNReal.toReal_ofReal hp_pos.le, hset, ENNReal.ofReal_rpow_of_nonneg hθ.le hp_pos.le,
      Real.rpow_natCast] at hmk
    have hθ_ne0 : ENNReal.ofReal (θ ^ p) ≠ 0 := by simp [pow_pos hθ p]
    rw [ENNReal.ofReal_div_of_pos (pow_pos hθ p)]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hθ_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
      ((mul_comm _ _).trans_le (hmk.trans heLp))
  refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus dense_univ
    (fun t _ ↦ ?_) (fun η hη ε hε ↦ ?_)
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hε_real : 0 < (min 1 ε).toReal :=
      ENNReal.toReal_pos (lt_min one_pos hε).ne' ((min_le_left 1 ε).trans_lt ENNReal.one_lt_top).ne
    let R : ℝ := max 1 ((C₀ / (min 1 ε).toReal) + 1)
    have hR_pos : 0 < R := by positivity
    have hR_ge1 : 1 ≤ R := le_max_left 1 _
    refine ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall 0 R, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [Measure.map_map (ContinuousMap.measurable_eval t) (hWn_meas n),
      Measure.map_apply ((ContinuousMap.measurable_eval t).comp (hWn_meas n))
        (isCompact_closedBall 0 R).isClosed.measurableSet.compl]
    have hsub_ev : ((fun γ : C(Cube01 l, ℝ) ↦ γ t) ∘ W_n n) ⁻¹' (Metric.closedBall (0 : ℝ) R)ᶜ ⊆
        {ω : Ω n | R ≤ |W_n n ω t - W_n n ω 1|} := by
      intro ω hω
      have h1 : W_n n ω 1 = 0 := by
        rcases Nat.eq_zero_or_pos (k n) with hk0 | hk_pos
        · simp [W_n, hk0]
        · have : IsProbabilityMeasure ((P n).map (U n 0)) :=
            (Measure.isProbabilityMeasure_map_iff (hU_meas n 0 hk_pos).aemeasurable).mpr
              inferInstance
          dsimp only [W_n]
          rw [cubeMultilinearInterp_one hk_pos, cubeEmpiricalProcess_one _ _ (cubeCdf_one _)]
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs, Function.comp_apply, not_le] at hω
      simp only [Set.mem_ofPred_eq, h1, sub_zero]; exact hω.le
    have hdist_le1 : dist t (1 : Cube01 l) ≤ 1 :=
      (dist_pi_le_iff zero_le_one).mpr fun r ↦ by
        change |(t r : ℝ) - 1| ≤ 1
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
            (t r).property.2)]; linarith [(t r).property.1]
    have hRp : R ≤ R ^ p := le_self_pow₀ hR_ge1 (by dsimp [p]; omega)
    calc (P n) (((fun γ : C(Cube01 l, ℝ) ↦ γ t) ∘ W_n n) ⁻¹' (Metric.closedBall (0 : ℝ) R)ᶜ)
      _ ≤ (P n) {ω | R ≤ |W_n n ω t - W_n n ω 1|} := measure_mono hsub_ev
      _ ≤ ENNReal.ofReal (C₀ * dist t 1 ^ (l + 1) / R ^ p) := hmarkov_pair n t 1 hR_pos
      _ ≤ ENNReal.ofReal ((min 1 ε).toReal) := ENNReal.ofReal_le_ofReal <| by
          have hd1 : dist t (1 : Cube01 l) ^ (l + 1) ≤ 1 := pow_le_one₀ dist_nonneg hdist_le1
          have hCR : C₀ / R ≤ (min 1 ε).toReal := by
            rw [div_le_iff₀ hR_pos]
            have : C₀ / (min 1 ε).toReal < R :=
              (lt_add_one _).trans_le (le_max_right 1 _)
            exact ((div_lt_iff₀ hε_real).mp this).le.trans_eq (mul_comm _ _)
          calc C₀ * dist t 1 ^ (l + 1) / R ^ p ≤ C₀ / R :=
                (div_le_div_iff₀ (pow_pos hR_pos p) hR_pos).mpr (by
                  calc C₀ * dist t 1 ^ (l + 1) * R ≤ C₀ * 1 * R := by gcongr
                    _ ≤ C₀ * R ^ p := by
                        rw [mul_one, mul_comm C₀ R, mul_comm C₀ (R ^ p)]
                        exact mul_le_mul_of_nonneg_right hRp hC₀_pos.le)
            _ ≤ (min 1 ε).toReal := hCR
      _ = min 1 ε := ENNReal.ofReal_toReal
          ((min_le_left 1 ε).trans_lt ENNReal.one_lt_top).ne
      _ ≤ ε := min_le_right 1 ε
  · rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · refine ⟨1, zero_lt_one, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hemp : {γ : C(Cube01 0, ℝ) | ∃ s t, dist s t < 1 ∧ η ≤ dist (γ s) (γ t)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun γ ⟨s, t, _, hle⟩ ↦ by
          rw [Subsingleton.elim s t, dist_self] at hle; exact hη.not_ge hle
      rw [hemp, measure_empty]; exact bot_le
    · have hsum_poly : Summable (fun j : ℕ ↦ ((j : ℝ) + 2) ^ (2 * p) * (1 / 2 : ℝ) ^ j) := by
        have hs0 := summable_pow_mul_geometric_of_norm_lt_one (2 * p)
          (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
        have hs2 := (summable_nat_add_iff 2).mpr hs0
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) (hs2.mul_left 4)
        push_cast; rw [pow_add (1 / 2 : ℝ) j 2]; ring_nf; exact le_rfl
      let S_poly : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ (2 * p) * (1 / 2 : ℝ) ^ j
      have hS_poly_nn : 0 ≤ S_poly := tsum_nonneg fun _ ↦ by positivity
      let A_const : ℝ :=
        10 ^ l * C₀ * 2 ^ (l + 1) / (η / 4) ^ p +
          2 * 4 ^ l * C₀ / (η / 4) ^ p * S_poly
      have hA_pos : 0 < A_const := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      have hε_real : 0 < (min 1 ε).toReal :=
        ENNReal.toReal_pos (lt_min one_pos hε).ne'
          ((min_le_left 1 ε).trans_lt ENNReal.one_lt_top).ne
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (A_const / (min 1 ε).toReal)
      have hm₀_pow : A_const * (2 : ℝ)⁻¹ ^ m₀ ≤ (min 1 ε).toReal := by
        have hlt : (m₀ : ℝ) < (2 : ℝ) ^ m₀ := by
          exact_mod_cast Nat.lt_two_pow_self
        have h1 : A_const / (min 1 ε).toReal < (2 : ℝ) ^ m₀ := hm₀.trans hlt
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        exact ((div_lt_iff₀ hε_real).mp h1).le.trans_eq (mul_comm _ _)
      refine ⟨(2 : ℝ)⁻¹ ^ m₀, by positivity, ?_⟩
      rintro _ ⟨n, rfl⟩
      let shiftIdx : (Fin l → Fin (2 ^ m₀ + 1)) → (Fin l → Fin 5) → (Fin l → Fin (2 ^ m₀ + 1)) :=
        fun idx δ r ↦ ⟨min (2 ^ m₀) ((idx r).val +
            (δ r).val - 2), Nat.lt_succ_of_le (min_le_left _ _)⟩
      let parentIdx : ∀ m : ℕ, (Fin l → Fin (2 ^ (m + 1) + 1)) → (Fin l → Fin (2 ^ m + 1)) :=
        fun m idx r ↦ ⟨((idx r).val + 1) / 2, by
          have := (idx r).isLt; have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m; omega⟩
      let E_base : Set (Ω n) :=
        ⋃ (idx : Fin l → Fin (2 ^ m₀ + 1)) (δ : Fin l → Fin 5),
          {ω | η / 4 ≤ |W_n n ω (cubeGridPt (2 ^ m₀) idx) -
            W_n n ω (cubeGridPt (2 ^ m₀) (shiftIdx idx δ))|}
      let E_step : ℕ → Set (Ω n) := fun j ↦
        ⋃ idx : Fin l → Fin (2 ^ (m₀ + j + 1) + 1),
          {ω | (η / 4) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
            |W_n n ω (cubeGridPt (2 ^ (m₀ + j + 1)) idx) -
              W_n n ω (cubeGridPt (2 ^ (m₀ + j)) (parentIdx (m₀ + j) idx))|}
      have hbad_sub : W_n n ⁻¹' {γ : C(Cube01 l, ℝ) |
            ∃ s t, dist s t < (2 : ℝ)⁻¹ ^ m₀ ∧ η ≤ dist (γ s) (γ t)} ⊆
          E_base ∪ ⋃ j : ℕ, E_step j := by
        intro ω ⟨s, t, hst, hle⟩
        let γ := W_n n ω
        have hconv (u : Cube01 l) : Tendsto (fun m ↦ γ (dyadicProj m u)) atTop (𝓝 (γ u)) :=
          (γ.continuous.tendsto u).comp <| Metric.tendsto_atTop.mpr fun δ hδ ↦ by
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
            refine ⟨N, fun m hm ↦ (dyadicProj_props m u).2.1.trans_lt ?_⟩
            rw [inv_pow, ← one_div]
            refine (one_div_le_one_div_of_le (by positivity) ?_).trans_lt hN
            exact_mod_cast Nat.succ_le_of_lt (hm.trans_lt (Nat.lt_two_pow_self (n := m)))
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hconv s) (η / 8) (by positivity)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hconv t) (η / 8) (by positivity)
        let M : ℕ := max m₀ (max N₁ N₂)
        have hMs : |γ (dyadicProj M s) - γ s| < η / 8 :=
          Real.dist_eq _ _ ▸ hN₁ M ((le_max_left _ _).trans (le_max_right _ _))
        have hMt : |γ (dyadicProj M t) - γ t| < η / 8 :=
          Real.dist_eq _ _ ▸ hN₂ M ((le_max_right _ _).trans (le_max_right _ _))
        rw [Real.dist_eq] at hle
        have hM_diff : 3 * η / 4 < |γ (dyadicProj M s) - γ (dyadicProj M t)| := by
          linarith [abs_sub_le (γ s) (γ (dyadicProj M s)) (γ t),
            abs_sub_le (γ (dyadicProj M s)) (γ (dyadicProj M t)) (γ t),
            abs_sub_comm (γ s) (γ (dyadicProj M s))]
        have htel (u : Cube01 l) : |γ (dyadicProj M u) - γ (dyadicProj m₀ u)| ≤
            ∑ j ∈ Finset.range (M - m₀),
              |γ (dyadicProj (m₀ + j + 1) u) - γ (dyadicProj (m₀ + j) u)| := by
          have hm₀M : m₀ + (M - m₀) = M := Nat.add_sub_of_le (le_max_left _ _)
          conv_lhs => rw [← hm₀M]
          generalize M - m₀ = K
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, ← Nat.add_assoc]
            exact ((abs_sub_le _ (γ (dyadicProj (m₀ + K) u)) _).trans_eq (add_comm _ _)).trans
              (add_le_add ih le_rfl)
        have hbudget : ∑ j ∈ Finset.range (M - m₀),
            (η / 4) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ η / 4 := by
          have hterm_eq (j : ℕ) : (η / 4) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
              (η / 4) / ((j : ℝ) + 1) - (η / 4) / ((j : ℝ) + 2) := by
            field_simp; ring
          simp_rw [hterm_eq]
          let f : ℕ → ℝ := fun j ↦ -(η / 4) / ((j : ℝ) + 1)
          have hf_sub (j : ℕ) : (η / 4) / ((j : ℝ) + 1) - (η / 4) / ((j : ℝ) + 2) =
              f (j + 1) - f j := by dsimp [f]; push_cast; ring
          simp_rw [hf_sub, Finset.sum_range_sub f]
          dsimp [f]; simp only [Nat.cast_zero, zero_add, div_one, sub_neg_eq_add]
          have hrem : 0 ≤ (η / 4) / ((M - m₀ : ℕ) + 1 : ℝ) := by positivity
          linarith [neg_div ((M - m₀ : ℕ) + 1 : ℝ) (η / 4)]
        by_contra hnot
        simp only [E_base, E_step, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
        have hbase_lt : |γ (dyadicProj m₀ s) - γ (dyadicProj m₀ t)| < η / 4 := by
          let idx₁ := dyadicIdxVec m₀ s
          let idx₂ := dyadicIdxVec m₀ t
          have hidx_diff (r : Fin l) : |(idx₁ r : ℝ) - (idx₂ r : ℝ)| < 3 := by
            have h1 := (dist_le_pi_dist _ _ r).trans (dyadicProj_props m₀ s).2.1
            have h2 := (dist_le_pi_dist _ _ r).trans (dyadicProj_props m₀ t).2.1
            have h3 := (dist_le_pi_dist s t r).trans_lt hst
            change |(dyadicProj m₀ s r : ℝ) - (s r : ℝ)| ≤ _ at h1
            change |(dyadicProj m₀ t r : ℝ) - (t r : ℝ)| ≤ _ at h2
            change |(s r : ℝ) - (t r : ℝ)| < _ at h3
            have hsum : |(dyadicProj m₀ s r : ℝ) - (dyadicProj m₀ t r : ℝ)| <
                3 * (2 : ℝ)⁻¹ ^ m₀ := by
              linarith [abs_sub_le (dyadicProj m₀ s r : ℝ) (s r : ℝ) (dyadicProj m₀ t r : ℝ),
                abs_sub_le (s r : ℝ) (t r : ℝ) (dyadicProj m₀ t r : ℝ),
                abs_sub_comm (dyadicProj m₀ t r : ℝ) (t r : ℝ)]
            have hmul := mul_lt_mul_of_pos_left hsum (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₀)
            have h20 : (2 : ℝ) ^ m₀ ≠ 0 := by positivity
            have hlhs : (2 : ℝ) ^ m₀ * |(dyadicProj m₀ s r : ℝ) - (dyadicProj m₀ t r : ℝ)| =
                |(idx₁ r : ℝ) - (idx₂ r : ℝ)| := by
              rw [← abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m₀), ← abs_mul]
              congr 1
              have hdiv (a b : ℝ) :
                  (2 : ℝ) ^ m₀ * (a / (2 : ℝ) ^ m₀ - b / (2 : ℝ) ^ m₀) = a - b := by
                rw [mul_sub, mul_div_cancel₀ _ h20, mul_div_cancel₀ _ h20]
              change (2 : ℝ) ^ m₀ * (((idx₁ r).val : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) -
                ((idx₂ r).val : ℝ) / ((2 ^ m₀ : ℕ) : ℝ)) = _
              rw [Nat.cast_pow, Nat.cast_ofNat]
              exact hdiv ((idx₁ r).val : ℝ) ((idx₂ r).val : ℝ)
            rwa [hlhs, ← mul_assoc, mul_comm ((2 : ℝ) ^ m₀) 3, mul_assoc, inv_pow,
              mul_inv_cancel₀ h20, mul_one] at hmul
          let δ : Fin l → Fin 5 := fun r ↦ ⟨(idx₂ r).val + 2 - (idx₁ r).val, by
            have hlt3 := abs_lt.mp (hidx_diff r)
            have h1 : (idx₁ r).val ≤ (idx₂ r).val + 2 := by
              have : ((idx₁ r).val : ℝ) < ((idx₂ r).val : ℝ) + 3 := by linarith
              exact Nat.le_of_lt_succ (by exact_mod_cast this)
            have h2 : (idx₂ r).val ≤ (idx₁ r).val + 2 := by
              have : ((idx₂ r).val : ℝ) < ((idx₁ r).val : ℝ) + 3 := by linarith
              exact Nat.le_of_lt_succ (by exact_mod_cast this)
            omega⟩
          have hshift_eq : shiftIdx idx₁ δ = idx₂ := by
            ext r; dsimp only [shiftIdx, δ]
            have hlt3 := abs_lt.mp (hidx_diff r)
            have h1 : (idx₁ r).val ≤ (idx₂ r).val + 2 := by
              have hlt : ((idx₁ r).val : ℝ) < (idx₂ r).val + 3 := by linarith
              exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
            have h2 : (idx₂ r).val ≤ 2 ^ m₀ := Nat.le_of_lt_succ (idx₂ r).isLt
            omega
          have hmem := hnot.1 idx₁ δ
          simp only [Set.mem_ofPred_eq, not_le, hshift_eq] at hmem
          exact hmem
        have hstep_lt (u : Cube01 l) (j : ℕ) :
            |γ (dyadicProj (m₀ + j + 1) u) - γ (dyadicProj (m₀ + j) u)| ≤
              (η / 4) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
          have hp_eq : parentIdx (m₀ + j) (dyadicIdxVec (m₀ + j + 1) u) =
              dyadicIdxVec (m₀ + j) u := by
            ext r; exact ((dyadicProj_props (m₀ + j) u).2.2 r).symm
          have hmem := hnot.2 j (dyadicIdxVec (m₀ + j + 1) u)
          simp only [Set.mem_ofPred_eq, not_le, hp_eq] at hmem
          exact hmem.le
        have htot : |γ (dyadicProj M s) - γ (dyadicProj M t)| ≤ 3 * η / 4 := by
          have hs_le := (htel s).trans ((Finset.sum_le_sum fun j _ ↦ hstep_lt s j).trans hbudget)
          have ht_le := (htel t).trans ((Finset.sum_le_sum fun j _ ↦ hstep_lt t j).trans hbudget)
          linarith [abs_sub_le (γ (dyadicProj M s)) (γ (dyadicProj m₀ s)) (γ (dyadicProj M t)),
            abs_sub_le (γ (dyadicProj m₀ s)) (γ (dyadicProj m₀ t)) (γ (dyadicProj M t)),
            abs_sub_comm (γ (dyadicProj M t)) (γ (dyadicProj m₀ t)), hbase_lt]
        linarith
      have hE_base_le : (P n) E_base ≤
          ENNReal.ofReal ((10 ^ l * C₀ * 2 ^ (l + 1) / (η / 4) ^ p) * (2 : ℝ)⁻¹ ^ m₀) := by
        have hpair (idx : Fin l → Fin (2 ^ m₀ + 1)) (δ : Fin l → Fin 5) :
            dist (cubeGridPt (2 ^ m₀) idx) (cubeGridPt (2 ^ m₀) (shiftIdx idx δ)) ≤
              2 * (2 : ℝ)⁻¹ ^ m₀ :=
          (dist_pi_le_iff (by positivity)).mpr fun r ↦ by
            have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
            change |((idx r).val : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) -
              ((shiftIdx idx δ r).val : ℝ) / ((2 ^ m₀ : ℕ) : ℝ)| ≤ 2 * (2 : ℝ)⁻¹ ^ m₀
            rw [Nat.cast_pow, Nat.cast_ofNat, ← sub_div, abs_div, abs_of_pos h2m_pos,
              inv_pow, ← div_eq_mul_inv, div_le_div_iff_of_pos_right h2m_pos]
            have hnat : (idx r).val ≤ (shiftIdx idx δ r).val + 2 ∧
                (shiftIdx idx δ r).val ≤ (idx r).val + 2 := by
              dsimp [shiftIdx]; have := (idx r).isLt; have := (δ r).isLt; omega
            have h1 : ((idx r).val : ℝ) ≤ ((shiftIdx idx δ r).val : ℝ) + 2 := by
              exact_mod_cast hnat.1
            have h2 : ((shiftIdx idx δ r).val : ℝ) ≤ ((idx r).val : ℝ) + 2 := by
              exact_mod_cast hnat.2
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        calc (P n) E_base
          _ ≤ ∑ idx : Fin l → Fin (2 ^ m₀ + 1), ∑ δ : Fin l → Fin 5,
                (P n) {ω | η / 4 ≤ |W_n n ω (cubeGridPt (2 ^ m₀) idx) -
                  W_n n ω (cubeGridPt (2 ^ m₀) (shiftIdx idx δ))|} :=
              (measure_iUnion_fintype_le _ _).trans
                (Finset.sum_le_sum fun idx _ ↦ measure_iUnion_fintype_le _ _)
          _ ≤ ∑ _idx : Fin l → Fin (2 ^ m₀ + 1), ∑ _δ : Fin l → Fin 5,
                ENNReal.ofReal (C₀ * (2 * (2 : ℝ)⁻¹ ^ m₀) ^ (l + 1) / (η / 4) ^ p) :=
              Finset.sum_le_sum fun idx _ ↦ Finset.sum_le_sum fun δ _ ↦
                (hmarkov_pair n _ _ (by positivity)).trans <| ENNReal.ofReal_le_ofReal <|
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ dist_nonneg (hpair idx δ) (l + 1)) hC₀_pos.le)
                    (by positivity)
          _ ≤ ENNReal.ofReal ((10 ^ l * C₀ * 2 ^ (l + 1) / (η / 4) ^ p) * (2 : ℝ)⁻¹ ^ m₀) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hcard_le : (((2 ^ m₀ + 1) ^ l * 5 ^ l : ℕ) : ℝ) ≤
                  10 ^ l * ((2 : ℝ) ^ m₀) ^ l := by
                have h21 : 2 ^ m₀ + 1 ≤ 2 * 2 ^ m₀ := by
                  have := Nat.one_le_two_pow (n := m₀); omega
                have hnat : (2 ^ m₀ + 1) ^ l * 5 ^ l ≤ 10 ^ l * (2 ^ m₀) ^ l := by
                  calc (2 ^ m₀ + 1) ^ l * 5 ^ l ≤ (2 * 2 ^ m₀) ^ l * 5 ^ l :=
                        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h21 l)
                    _ = 10 ^ l * (2 ^ m₀) ^ l := by
                        rw [Nat.mul_pow, ← mul_comm (5 ^ l), ← mul_assoc, ← Nat.mul_pow]
                exact_mod_cast hnat
              have halg : ((2 : ℝ) ^ m₀) ^ l * (2 * (2 : ℝ)⁻¹ ^ m₀) ^ (l + 1) =
                  2 ^ (l + 1) * (2 : ℝ)⁻¹ ^ m₀ := by
                have h1 : ((2 : ℝ) ^ m₀) ^ l * ((2 : ℝ)⁻¹ ^ m₀) ^ l = 1 := by
                  rw [← mul_pow, inv_pow, mul_inv_cancel₀ (by positivity), one_pow]
                calc ((2 : ℝ) ^ m₀) ^ l * (2 * (2 : ℝ)⁻¹ ^ m₀) ^ (l + 1)
                  _ = (2 : ℝ) ^ (l + 1) * (((2 : ℝ) ^ m₀) ^ l * ((2 : ℝ)⁻¹ ^ m₀) ^ l) *
                        (2 : ℝ)⁻¹ ^ m₀ := by rw [mul_pow, pow_succ ((2 : ℝ)⁻¹ ^ m₀) l]; ring
                  _ = 2 ^ (l + 1) * (2 : ℝ)⁻¹ ^ m₀ := by rw [h1, mul_one]
              calc (((2 ^ m₀ + 1) ^ l * 5 ^ l : ℕ) : ℝ) *
                    (C₀ * (2 * (2 : ℝ)⁻¹ ^ m₀) ^ (l + 1) / (η / 4) ^ p)
                _ ≤ (10 ^ l * ((2 : ℝ) ^ m₀) ^ l) *
                      (C₀ * (2 * (2 : ℝ)⁻¹ ^ m₀) ^ (l + 1) / (η / 4) ^ p) :=
                    mul_le_mul_of_nonneg_right hcard_le (by positivity)
                _ = (10 ^ l * C₀ / (η / 4) ^ p) *
                      (((2 : ℝ) ^ m₀) ^ l * (2 * (2 : ℝ)⁻¹ ^ m₀) ^ (l + 1)) := by ring
                _ = (10 ^ l * C₀ * 2 ^ (l + 1) / (η / 4) ^ p) * (2 : ℝ)⁻¹ ^ m₀ := by
                    rw [halg]; ring
      have hE_step_le (j : ℕ) : (P n) (E_step j) ≤
          ENNReal.ofReal ((2 * 4 ^ l * C₀ / (η / 4) ^ p * (2 : ℝ)⁻¹ ^ m₀) *
            (((j : ℝ) + 2) ^ (2 * p) * (1 / 2 : ℝ) ^ j)) := by
        let m : ℕ := m₀ + j
        have hdist_pc (idx : Fin l → Fin (2 ^ (m + 1) + 1)) :
            dist (cubeGridPt (2 ^ (m + 1)) idx) (cubeGridPt (2 ^ m) (parentIdx m idx)) ≤
              (2 : ℝ)⁻¹ ^ (m + 1) :=
          (dist_pi_le_iff (by positivity)).mpr fun r ↦ by
            have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
            change |((idx r).val : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) -
              ((parentIdx m idx r).val : ℝ) / ((2 ^ m : ℕ) : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (m + 1)
            have h2eq : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
              push_cast; rw [pow_succ' (2 : ℝ) m]
            have hnum : |((idx r).val : ℝ) - 2 * (((idx r).val + 1) / 2 : ℕ)| ≤ 1 := by
              have h1 : 2 * (((idx r).val + 1) / 2) ≤ (idx r).val + 1 := Nat.mul_div_le _ 2
              have h2 : (idx r).val ≤ 2 * (((idx r).val + 1) / 2) := by omega
              have hle1 : ((idx r).val : ℝ) ≤ (2 * (((idx r).val + 1) / 2) : ℕ) + 1 := by
                exact_mod_cast Nat.le_succ_of_le h2
              have hle2 : (2 * (((idx r).val + 1) / 2) : ℕ) ≤ ((idx r).val : ℝ) + 1 := by
                exact_mod_cast h1
              push_cast at hle1 hle2
              rw [abs_sub_le_iff]
              exact ⟨by linarith, by linarith⟩
            have hdiff : ((idx r).val : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) -
                ((parentIdx m idx r).val : ℝ) / ((2 ^ m : ℕ) : ℝ) =
                (((idx r).val : ℝ) - 2 * (((idx r).val + 1) / 2 : ℕ)) / (2 : ℝ) ^ (m + 1) := by
              dsimp [parentIdx]; rw [h2eq]; push_cast
              have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              rw [pow_succ' (2 : ℝ) m]
              field_simp [h2m_ne]
            rw [hdiff, abs_div, abs_of_pos h2m_pos, inv_pow, ← one_div]
            exact div_le_div_of_nonneg_right hnum h2m_pos.le
        let θ_j : ℝ := (η / 4) / (((j : ℝ) + 1) * ((j : ℝ) + 2))
        have hθ_pos : 0 < θ_j := by positivity
        calc (P n) (E_step j)
          _ ≤ ∑ idx : Fin l → Fin (2 ^ (m + 1) + 1),
                (P n) {ω | θ_j ≤ |W_n n ω (cubeGridPt (2 ^ (m + 1)) idx) -
                  W_n n ω (cubeGridPt (2 ^ m) (parentIdx m idx))|} :=
              measure_iUnion_fintype_le _ _
          _ ≤ ∑ _idx : Fin l → Fin (2 ^ (m + 1) + 1),
                ENNReal.ofReal (C₀ * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1) / θ_j ^ p) :=
              Finset.sum_le_sum fun idx _ ↦ (hmarkov_pair n _ _ hθ_pos).trans <|
                ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ dist_nonneg (hdist_pc idx) (l + 1)) hC₀_pos.le)
                  (by positivity)
          _ ≤ ENNReal.ofReal ((2 * 4 ^ l * C₀ / (η / 4) ^ p * (2 : ℝ)⁻¹ ^ m₀) *
                (((j : ℝ) + 2) ^ (2 * p) * (1 / 2 : ℝ) ^ j)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hcard_le : (((2 ^ (m + 1) + 1) ^ l : ℕ) : ℝ) ≤ 4 ^ l * ((2 : ℝ) ^ m) ^ l := by
                have h4 : 2 ^ (m + 1) + 1 ≤ 4 * 2 ^ m := by
                  have := Nat.one_le_two_pow (n := m); rw [pow_succ']; omega
                have hnat : (2 ^ (m + 1) + 1) ^ l ≤ 4 ^ l * (2 ^ m) ^ l := by
                  calc (2 ^ (m + 1) + 1) ^ l ≤ (4 * 2 ^ m) ^ l := Nat.pow_le_pow_left h4 l
                    _ = 4 ^ l * (2 ^ m) ^ l := Nat.mul_pow 4 (2 ^ m) l
                exact_mod_cast hnat
              have hθ_inv : (θ_j ^ p)⁻¹ ≤ ((j : ℝ) + 2) ^ (2 * p) / (η / 4) ^ p := by
                dsimp [θ_j]; rw [div_pow, inv_div]
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                have hsq : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
                calc (((j : ℝ) + 1) * ((j : ℝ) + 2)) ^ p
                  _ ≤ (((j : ℝ) + 2) ^ 2) ^ p := pow_le_pow_left₀ (by positivity) hsq p
                  _ = ((j : ℝ) + 2) ^ (2 * p) := by rw [← pow_mul]
              have halg : ((2 : ℝ) ^ m) ^ l * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1) ≤
                  2 * (2 : ℝ)⁻¹ ^ m₀ * (1 / 2 : ℝ) ^ j := by
                have h1 : ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1) ≤ ((2 : ℝ)⁻¹ ^ m) ^ (l + 1) :=
                  pow_le_pow_left₀ (by positivity)
                    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)) (l + 1)
                have h2 : ((2 : ℝ) ^ m) ^ l * ((2 : ℝ)⁻¹ ^ m) ^ (l + 1) =
                    (2 : ℝ)⁻¹ ^ m₀ * (1 / 2 : ℝ) ^ j := by
                  rw [pow_succ ((2 : ℝ)⁻¹ ^ m) l, ← mul_assoc, ← mul_pow, inv_pow,
                    mul_inv_cancel₀ (by positivity), one_pow, one_mul]
                  dsimp [m]; rw [pow_add, one_div, mul_inv, ← inv_pow, ← inv_pow]
                calc ((2 : ℝ) ^ m) ^ l * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1)
                  _ ≤ ((2 : ℝ) ^ m) ^ l * ((2 : ℝ)⁻¹ ^ m) ^ (l + 1) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = (2 : ℝ)⁻¹ ^ m₀ * (1 / 2 : ℝ) ^ j := h2
                  _ ≤ 2 * ((2 : ℝ)⁻¹ ^ m₀ * (1 / 2 : ℝ) ^ j) :=
                      le_mul_of_one_le_left (by positivity) one_le_two
                  _ = 2 * (2 : ℝ)⁻¹ ^ m₀ * (1 / 2 : ℝ) ^ j := by ring
              calc (((2 ^ (m + 1) + 1) ^ l : ℕ) : ℝ) *
                    (C₀ * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1) / θ_j ^ p)
                _ = (((2 ^ (m + 1) + 1) ^ l : ℕ) : ℝ) *
                      (C₀ * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1) * (θ_j ^ p)⁻¹) := by
                    rw [div_eq_mul_inv]
                _ ≤ (4 ^ l * ((2 : ℝ) ^ m) ^ l) *
                      (C₀ * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1) *
                        (((j : ℝ) + 2) ^ (2 * p) / (η / 4) ^ p)) :=
                    mul_le_mul hcard_le
                      (mul_le_mul_of_nonneg_left hθ_inv (by positivity))
                      (by positivity) (by positivity)
                _ = (4 ^ l * C₀ / (η / 4) ^ p * ((j : ℝ) + 2) ^ (2 * p)) *
                      (((2 : ℝ) ^ m) ^ l * ((2 : ℝ)⁻¹ ^ (m + 1)) ^ (l + 1)) := by ring
                _ ≤ (4 ^ l * C₀ / (η / 4) ^ p * ((j : ℝ) + 2) ^ (2 * p)) *
                      (2 * (2 : ℝ)⁻¹ ^ m₀ * (1 / 2 : ℝ) ^ j) :=
                    mul_le_mul_of_nonneg_left halg (by positivity)
                _ = (2 * 4 ^ l * C₀ / (η / 4) ^ p * (2 : ℝ)⁻¹ ^ m₀) *
                      (((j : ℝ) + 2) ^ (2 * p) * (1 / 2 : ℝ) ^ j) := by ring
      have hbad_meas : MeasurableSet
          {γ : C(Cube01 l, ℝ) | ∃ s t, dist s t < (2 : ℝ)⁻¹ ^ m₀ ∧ η ≤ dist (γ s) (γ t)} := by
        let badSet : ℕ → Set C(Cube01 l, ℝ) := fun q ↦
          {γ | ∃ s t, dist s t ≤ (2 : ℝ)⁻¹ ^ m₀ - 1 / ((q : ℝ) + 1) ∧ η ≤ dist (γ s) (γ t)}
        have hbad_eq : {γ : C(Cube01 l, ℝ) |
              ∃ s t, dist s t < (2 : ℝ)⁻¹ ^ m₀ ∧ η ≤ dist (γ s) (γ t)} = ⋃ q : ℕ, badSet q := by
          ext γ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, badSet]
          constructor
          · rintro ⟨s, t, hlt, hge⟩
            obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            exact ⟨q, s, t, by linarith, hge⟩
          · rintro ⟨q, s, t, hle, hge⟩
            exact ⟨s, t, by linarith [(by positivity : (0 : ℝ) < 1 / ((q : ℝ) + 1))], hge⟩
        have hbad_closed (q : ℕ) : IsClosed (badSet q) := by
          rw [← isSeqClosed_iff_isClosed]
          intro γn γ hγn hlim
          choose sn tn hst_le hdist_ge using hγn
          obtain ⟨⟨s, t⟩, _, φ, hφ, hst_lim⟩ :=
            isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (sn n, tn n))
          have h_eval {un : ℕ → Cube01 l} {u : Cube01 l}
              (hun : Tendsto un atTop (𝓝 u)) :
              Tendsto (fun k ↦ γn (φ k) (un k)) atTop (𝓝 (γ u)) :=
            Metric.tendsto_atTop.mpr fun δ hδ ↦ by
              obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
                (hlim.comp hφ.tendsto_atTop) (δ / 2) (half_pos hδ)
              obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
                ((γ.continuous.tendsto u).comp hun) (δ / 2) (half_pos hδ)
              refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
              have h1 : |γn (φ k) (un k) - γ (un k)| < δ / 2 :=
                (ContinuousMap.dist_apply_le_dist (un k)).trans_lt
                  (hN₁ k (le_trans (le_max_left _ _) hk))
              have h2 : |γ (un k) - γ u| < δ / 2 := hN₂ k (le_trans (le_max_right _ _) hk)
              rw [Real.dist_eq]
              linarith [abs_sub_le (γn (φ k) (un k)) (γ (un k)) (γ u)]
          have hs_lim : Tendsto (fun k ↦ sn (φ k)) atTop (𝓝 s) :=
            continuous_fst.tendsto (s, t) |>.comp hst_lim
          have ht_lim : Tendsto (fun k ↦ tn (φ k)) atTop (𝓝 t) :=
            continuous_snd.tendsto (s, t) |>.comp hst_lim
          refine ⟨s, t, le_of_tendsto ((continuous_dist.tendsto (s, t)).comp hst_lim)
            (Eventually.of_forall fun k ↦ hst_le (φ k)), ?_⟩
          exact ge_of_tendsto ((h_eval hs_lim).dist (h_eval ht_lim))
            (Eventually.of_forall fun k ↦ hdist_ge (φ k))
        rw [hbad_eq]
        exact MeasurableSet.iUnion fun q ↦ (hbad_closed q).measurableSet
      calc ((P n).map (W_n n)) {γ | ∃ s t, dist s t < (2 : ℝ)⁻¹ ^ m₀ ∧ η ≤ dist (γ s) (γ t)}
        _ = (P n) (W_n n ⁻¹' {γ | ∃ s t, dist s t < (2 : ℝ)⁻¹ ^ m₀ ∧ η ≤ dist (γ s) (γ t)}) :=
            Measure.map_apply (hWn_meas n) hbad_meas
        _ ≤ (P n) (E_base ∪ ⋃ j : ℕ, E_step j) := measure_mono hbad_sub
        _ ≤ (P n) E_base + ∑' j : ℕ, (P n) (E_step j) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
        _ ≤ ENNReal.ofReal ((10 ^ l * C₀ * 2 ^ (l + 1) / (η / 4) ^ p) * (2 : ℝ)⁻¹ ^ m₀) +
              ∑' j : ℕ, ENNReal.ofReal ((2 * 4 ^ l * C₀ / (η / 4) ^ p * (2 : ℝ)⁻¹ ^ m₀) *
                (((j : ℝ) + 2) ^ (2 * p) * (1 / 2 : ℝ) ^ j)) :=
            add_le_add hE_base_le (tsum_le_tsum hE_step_le)
        _ = ENNReal.ofReal (A_const * (2 : ℝ)⁻¹ ^ m₀) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_poly.mul_left _),
              tsum_mul_left, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp [A_const, S_poly]; ring
        _ ≤ ENNReal.ofReal ((min 1 ε).toReal) := ENNReal.ofReal_le_ofReal hm₀_pow
        _ = min 1 ε := ENNReal.ofReal_toReal ((min_le_left 1 ε).trans_lt ENNReal.one_lt_top).ne
        _ ≤ ε := min_le_right 1 ε

end Tightness

/-! ### 3. Finite-Dimensional Multivariate Empirical Central Limit Theorem -/

section FiniteDimensionalCLT

/-- **Finite-dimensional multivariate empirical central limit theorem**: under $k_n \to \infty$
and pointwise convergence $J_n(x) \to F_\mu(x)$, finite-dimensional evaluations of
`cubeEmpiricalProcess` converge in distribution to `ContinuousMap.evalFinset T` under
`pinnedBridgeLaw μ hcont`. -/
theorem tendstoInDistribution_evalFinset_cubeEmpiricalProcess {l : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Y : (n : ℕ) → ℕ → Ω n → Cube01 l}
    (hY_meas : ∀ n, ∀ i < k n, Measurable (Y n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) (P n))
    (hiid : ∀ n, ∀ i < k n, (P n).map (Y n i) = (P n).map (Y n 0))
    {μ : Measure (Cube01 l)} [IsProbabilityMeasure μ] (hcont : Continuous (cubeCdf μ))
    (hJ : ∀ x : Cube01 l, Tendsto (fun n ↦ cubeCdf ((P n).map (Y n 0)) x) atTop (𝓝 (cubeCdf μ x)))
    (T : Finset (Cube01 l)) :
    TendstoInDistribution
      (fun n ω (x : T) ↦ cubeEmpiricalProcess (k n) (Y n) (cubeCdf ((P n).map (Y n 0))) ω x.val)
      atTop (ContinuousMap.evalFinset T) P (pinnedBridgeLaw μ hcont : Measure C(Cube01 l, ℝ)) := by
  classical
  let K := pinnedBridgeCov (cubeCdf μ)
  let S : Matrix T T ℝ := Matrix.of fun a b : T ↦ K a.val b.val
  have hS : S.PosSemidef := isCovarianceKernel_pinnedBridgeCov μ T
  let W : Measure C(Cube01 l, ℝ) := pinnedBridgeLaw μ hcont
  let Jn : ℕ → Cube01 l → ℝ := fun n ↦ cubeCdf ((P n).map (Y n 0))
  let X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ T := fun n j ω ↦
    if j < k n then
      WithLp.toLp 2 fun a : T ↦ (√(k n : ℝ))⁻¹ * (cubeQuadrantIndicator a.val (Y n j ω) -
          Jn n a.val)
    else 0
  have hX_meas (n j : ℕ) (hj : j < k n) : Measurable (X n j) := by
    rw [show X n j = fun ω ↦ WithLp.toLp 2 fun a : T ↦
        (√(k n : ℝ))⁻¹ * (cubeQuadrantIndicator a.val (Y n j ω) -
            Jn n a.val) by ext ω; simp [X, hj]]
    exact (MeasurableEquiv.toLp 2 (T → ℝ)).measurable.comp <|
      measurable_pi_iff.mpr fun a ↦
        measurable_const.mul (((measurable_cubeQuadrantIndicator a.val).comp (hY_meas n j hj)).sub
          measurable_const)
  have hX_norm_sq (n j : ℕ) (ω : Ω n) : ‖X n j ω‖ ^ 2 ≤ (T.card : ℝ) * (k n : ℝ)⁻¹ := by
    by_cases hj : j < k n
    · rw [EuclideanSpace.norm_sq_eq]
      calc ∑ a : T, ‖X n j ω a‖ ^ 2
        _ ≤ ∑ _a : T, (k n : ℝ)⁻¹ := Finset.sum_le_sum fun a _ ↦ by
            have : IsProbabilityMeasure ((P n).map (Y n 0)) :=
              (Measure.isProbabilityMeasure_map_iff (hY_meas n 0 (by omega)).aemeasurable).mpr
                inferInstance
            have habs : |cubeQuadrantIndicator a.val (Y n j ω) - Jn n a.val| ≤ 1 :=
              abs_le.mpr ⟨by linarith [cubeQuadrantIndicator_nonneg a.val (Y n j ω),
                  cubeCdf_le_one ((P n).map (Y n 0)) a.val],
                by linarith [cubeQuadrantIndicator_le_one a.val (Y n j ω),
                  cubeCdf_nonneg ((P n).map (Y n 0)) a.val]⟩
            simp only [X, hj, ↓reduceIte, WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul,
              abs_inv, mul_pow, inv_pow]
            rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg (k n))]
            exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _))
              ((sq_le_one_iff₀ (abs_nonneg _)).mpr habs)
        _ = (T.card : ℝ) * (k n : ℝ)⁻¹ := by simp
    · simp only [X, hj, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; positivity
  have hLp (n j : ℕ) (hj : j < k n) : MemLp (X n j) 2 (P n) :=
    MemLp.of_bound (hX_meas n j hj).aestronglyMeasurable √((T.card : ℝ) * (k n : ℝ)⁻¹) <|
      ae_of_all _ fun ω ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hX_norm_sq n j ω)
  have hindep_X (n : ℕ) : iIndepFun ((Finset.range (k n)).restrict (X n)) (P n) := by
    let g : Finset.range (k n) → Cube01 l → EuclideanSpace ℝ T := fun j z ↦
      WithLp.toLp 2 fun a : T ↦ (√(k n : ℝ))⁻¹ * (cubeQuadrantIndicator a.val z - Jn n a.val)
    have hg_meas (j : Finset.range (k n)) : Measurable (g j) :=
      (MeasurableEquiv.toLp 2 (T → ℝ)).measurable.comp <|
        measurable_pi_iff.mpr fun a ↦
          measurable_const.mul ((measurable_cubeQuadrantIndicator a.val).sub measurable_const)
    have heq : (Finset.range (k n)).restrict (X n) =
        fun j ω ↦ g j (((Finset.range (k n)).restrict (Y n)) j ω) := by
      ext j ω a; simp [X, Finset.mem_range.mp j.property, g]
    rw [heq]; exact (hindep n).comp g hg_meas
  have hmean (n j : ℕ) (hj : j < k n) : ∫ ω, X n j ω ∂(P n) = 0 := by
    refine (EuclideanSpace.equiv T ℝ).injective ?_
    rw [map_zero]
    ext a
    let evalCLM : EuclideanSpace ℝ T →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) a).comp
        (EuclideanSpace.equiv T ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    change evalCLM (∫ ω, X n j ω ∂(P n)) = 0
    rw [← evalCLM.integral_comp_comm ((hLp n j hj).integrable one_le_two)]
    have hpt : (fun ω ↦ evalCLM (X n j ω)) =
        fun ω ↦ (√(k n : ℝ))⁻¹ * (cubeQuadrantIndicator a.val (Y n j ω) - Jn n a.val) := by
      ext ω; simp [evalCLM, X, hj]
    have : IsProbabilityMeasure ((P n).map (Y n j)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas n j hj).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((P n).map (Y n 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas n 0 (by omega)).aemeasurable).mpr inferInstance
    have hint_meas : Integrable (fun ω ↦ cubeQuadrantIndicator a.val (Y n j ω)) (P n) := by
      have h := (memLp_cubeQuadrantIndicator ((P n).map (Y n j)) a.val 1).integrable le_rfl
      rwa [integrable_map_measure (measurable_cubeQuadrantIndicator a.val).aestronglyMeasurable
        (hY_meas n j hj).aemeasurable] at h
    rw [hpt, integral_const_mul, integral_sub hint_meas (integrable_const _)]
    have hint_j : ∫ ω, cubeQuadrantIndicator a.val (Y n j ω) ∂(P n) = Jn n a.val := by
      rw [← integral_map (hY_meas n j hj).aemeasurable
          (measurable_cubeQuadrantIndicator a.val).aestronglyMeasurable,
        hiid n j hj, integral_cubeQuadrantIndicator]
    rw [hint_j, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hlind (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
        ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun n ↦ (T.card : ℝ) * (k n : ℝ)⁻¹) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = (T.card : ℝ) * 0 by ring]
      exact tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h_inv.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hemp : {ω : Ω n | ε < ‖X n j ω‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        ((sq_lt_sq₀ hε.le (norm_nonneg _)).mpr hω).not_ge ((hX_norm_sq n j ω).trans hn.le)
    simp [hemp]
  have hcov (a b : T) :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω a * X n j ω b ∂(P n))
        atTop (𝓝 (S a b)) := by
    have hlim : Tendsto (fun n ↦ pinnedBridgeCov (Jn n) a.val b.val) atTop (𝓝 (S a b)) :=
      (hJ (a.val ⊓ b.val)).sub ((hJ a.val).mul (hJ b.val))
    refine hlim.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
    have hk_pos : (0 : ℝ) < k n := by positivity
    have : IsProbabilityMeasure ((P n).map (Y n 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas n 0 (by omega)).aemeasurable).mpr inferInstance
    have hterm (j : ℕ) (hj : j < k n) :
        ∫ ω, X n j ω a * X n j ω b ∂(P n) = (k n : ℝ)⁻¹ * pinnedBridgeCov (Jn n) a.val b.val := by
      have hfn : (fun ω ↦ X n j ω a * X n j ω b) = fun ω ↦ (k n : ℝ)⁻¹ *
          ((cubeQuadrantIndicator a.val (Y n j ω) - Jn n a.val) *
            (cubeQuadrantIndicator b.val (Y n j ω) - Jn n b.val)) := by
        ext ω; simp only [X, hj, ↓reduceIte, WithLp.ofLp_toLp]
        rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hk_pos.le]
      rw [hfn, integral_const_mul]
      congr 1
      have hcov_eq := covariance_cubeQuadrantIndicator ((P n).map (Y n 0)) a.val b.val
      have hprod_meas : AEStronglyMeasurable
          (fun z : Cube01 l ↦
            (cubeQuadrantIndicator a.val z - Jn n a.val) *
              (cubeQuadrantIndicator b.val z - Jn n b.val))
          ((P n).map (Y n j)) :=
        (((measurable_cubeQuadrantIndicator a.val).sub measurable_const).mul
          ((measurable_cubeQuadrantIndicator b.val).sub measurable_const)).aestronglyMeasurable
      rw [covariance, integral_cubeQuadrantIndicator, integral_cubeQuadrantIndicator] at hcov_eq
      rw [← integral_map (hY_meas n j hj).aemeasurable hprod_meas, hiid n j hj]
      exact hcov_eq
    rw [Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_range.mp hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hk_pos.ne', one_mul]
  let Z_lp : C(Cube01 l, ℝ) → EuclideanSpace ℝ T :=
    MeasurableEquiv.toLp 2 (T → ℝ) ∘ ContinuousMap.evalFinset T
  have hZ : HasLaw Z_lp (multivariateGaussian 0 S) W := by
    obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
      (fun x ↦ ContinuousMap.measurable_eval x) (isGaussianProcess_eval_pinnedBridgeLaw μ hcont)
      (m := 0) (integral_eval_pinnedBridgeLaw μ hcont) (covariance_eval_pinnedBridgeLaw μ hcont)
    have hmeas_ev : Measurable (fun (f : C(Cube01 l, ℝ)) x ↦ f x) :=
      measurable_pi_iff.mpr fun x ↦ ContinuousMap.measurable_eval x
    refine ⟨((MeasurableEquiv.toLp 2 (T → ℝ)).measurable.comp
      (ContinuousMap.measurable_evalFinset T)).aemeasurable, ?_⟩
    have hres : ContinuousMap.evalFinset T =
        T.restrict ∘ (fun (f : C(Cube01 l, ℝ)) x ↦ f x) := by
      ext f a; simp [ContinuousMap.evalFinset_apply]
    have h1 : W.map (ContinuousMap.evalFinset T) = gaussianProjectiveFamily 0 K T := by
      rw [hres, ← Measure.map_map (Finset.measurable_restrict T) hmeas_ev, hmap,
        map_restrict_gaussianProcessLaw]
    rw [show Z_lp = MeasurableEquiv.toLp 2 (T → ℝ) ∘ ContinuousMap.evalFinset T from rfl,
      ← Measure.map_map (MeasurableEquiv.toLp 2 (T → ℝ)).measurable
        (ContinuousMap.measurable_evalFinset T),
      h1, gaussianProjectiveFamily_def,
      Measure.map_map (MeasurableEquiv.toLp 2 (T → ℝ)).measurable
        (MeasurableEquiv.toLp 2 (T → ℝ)).symm.measurable]
    have hid : (⇑(MeasurableEquiv.toLp 2 (T → ℝ)) ∘ ⇑(MeasurableEquiv.toLp 2 (T → ℝ)).symm) = id :=
      funext fun y ↦ (MeasurableEquiv.toLp 2 (T → ℝ)).apply_symm_apply y
    have h0 : WithLp.toLp 2 (T.restrict (0 : Cube01 l → ℝ)) = 0 := rfl
    rw [hid, Measure.map_id, h0]
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS hLp hindep_X hmean
    hlind hcov hZ
  have hback := hclt.continuous_comp (EuclideanSpace.equiv T ℝ).continuous
  have hsum_eq (n : ℕ) (ω : Ω n) :
      ((EuclideanSpace.equiv T ℝ) (∑ j ∈ Finset.range (k n), X n j ω) : T → ℝ) =
        fun a : T ↦ cubeEmpiricalProcess (k n) (Y n) (Jn n) ω a.val := by
    ext a
    change (∑ j ∈ Finset.range (k n), X n j ω).ofLp a = _
    rw [WithLp.ofLp_sum, cubeEmpiricalProcess_eq_inv_sqrt_mul_sum, Finset.mul_sum]
    refine (Finset.sum_apply a (Finset.range (k n)) fun j ↦ (X n j ω).ofLp).trans ?_
    exact Finset.sum_congr rfl fun j hj ↦ by simp [X, Finset.mem_range.mp hj]
  have hZ_eq : (fun f ↦ (EuclideanSpace.equiv T ℝ) (Z_lp f)) = ContinuousMap.evalFinset T := by
    ext f a; simp [Z_lp, ContinuousMap.evalFinset_apply]
  simpa only [Function.comp_def, hsum_eq, hZ_eq, Jn] using hback

end FiniteDimensionalCLT

end ProbabilityTheory
