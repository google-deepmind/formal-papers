module

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Analytic.IteratedFDeriv
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Real-Analytic Superposition and Nonautonomous Picard Flows

This module develops compact-interval real-analytic superposition on `C(Icc a b, E)` and the
real-analytic nonautonomous Picard flow theorem with explicit monodromy and parameter derivatives.

## Main declarations

- `ODE.analyticAt_mkD_comp_of_analyticOnNhd` and `ODE.hasStrictFDerivAt_mkD_comp`:
  compact-interval real-analytic superposition on `C(Icc a b, E)` with pointwise Fréchet
  derivative `applyContinuousLinearMap`.
- `ODE.exists_analyticOnNhd_nonaut_picard_flow`: real-analytic nonautonomous Picard flow theorem
  via `HasStrictFDerivAt.analyticAt_jointImplicitFunctionOfProdDomain`, including Grönwall
  uniqueness and exact monodromy and parameter derivative formulas.

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral Metric Set Topology
open scoped ContDiff ENNReal Matrix Matrix.Norms.Operator NNReal

namespace ODE

/-!
-/

section CompactAnalyticSuperposition

private lemma continuous_iteratedFDeriv_snd_of_analyticOnNhd
    {a b : ℝ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → F}
    (hf : AnalyticOnNhd ℝ f U) (g : C(Icc a b, E))
    (hg : ∀ t : Icc a b, ((t : ℝ), g t) ∈ U) (n : ℕ) :
    Continuous (fun t : Icc a b ↦ iteratedFDeriv ℝ n (fun y ↦ f ((t : ℝ), y)) (g t)) := by
  have hcd : ContDiffOn ℝ ∞ f U := hf.contDiffOn hU.uniqueDiffOn
  have hcont_F : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ n f p) U :=
    (hcd.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr fun p hp ↦
      (iteratedFDerivWithin_of_isOpen n hU hp).symm
  let L : ((ℝ × E) [×n]→L[ℝ] F) →L[ℝ] (E [×n]→L[ℝ] F) :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n ↦ ContinuousLinearMap.inr ℝ ℝ E)
  have hcont_right : ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ n (fun y ↦ f (p.1, y)) p.2) U := by
    refine (L.continuous.comp_continuousOn hcont_F).congr fun p hp ↦ ?_
    let ψ : E →ᴬ[ℝ] ℝ × E :=
      { toFun := fun y ↦ (p.1, y)
        linear := LinearMap.inr ℝ ℝ E
        map_vadd' := fun _ _ ↦ by simp
        cont := continuous_const.prodMk continuous_id }
    let V : Set E := ψ ⁻¹' U
    have hV : IsOpen V := hU.preimage ψ.continuous
    have hpV : p.2 ∈ V := hp
    have hψ_lin : ψ.contLinear = ContinuousLinearMap.inr ℝ ℝ E := by ext y <;> rfl
    have htay : HasFTaylorSeriesUpToOn n f (ftaylorSeriesWithin ℝ f U) U :=
      (hcd.of_le (by simp)).ftaylorSeriesWithin hU.uniqueDiffOn
    have htay_comp : HasFTaylorSeriesUpToOn n (f ∘ ψ)
        (fun y i ↦ (ftaylorSeriesWithin ℝ f U (ψ y) i).compContinuousLinearMap
          (fun _ ↦ ψ.contLinear)) V :=
      (htay.comp_continuousAffineMap ψ).mono fun _ hz ↦ hz
    change iteratedFDeriv ℝ n (f ∘ ψ) p.2 = L (iteratedFDeriv ℝ n f p)
    rw [← iteratedFDerivWithin_of_isOpen n hV hpV,
      ← htay_comp.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hV.uniqueDiffOn hpV]
    change (iteratedFDerivWithin ℝ n f U p).compContinuousLinearMap (fun _ ↦ ψ.contLinear) = _
    rw [hψ_lin, iteratedFDerivWithin_of_isOpen n hU hp]
    rfl
  exact hcont_right.comp_continuous (continuous_subtypeVal.prodMk g.continuous) hg

private lemma norm_inv_factorial_smul_iteratedFDeriv_le_of_hasFPowerSeriesOnBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {p : FormalMultilinearSeries ℝ E F} {x₀ : E} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p x₀ r) {n : ℕ} :
    ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀‖ ≤ ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
  rw [smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    hp.iteratedFDeriv_eq_sum_of_completeSpace v]
  have hsum : ‖∑ σ : Equiv.Perm (Fin n), p n (fun i ↦ v (σ i))‖ ≤
      ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i : Fin n, ‖v i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    refine ((p n).le_opNorm _).trans_eq ?_
    congr 1
    exact Equiv.prod_comp σ (fun i ↦ ‖v i‖)
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hne]

private lemma norm_changeOrigin_le_of_geometric
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : FormalMultilinearSeries ℝ E F} {C₀ R : ℝ} (hC₀ : 0 < C₀) (hR : 0 < R)
    (hbound : ∀ m : ℕ, ‖p m‖ * R ^ m ≤ C₀)
    {w : E} (hw : ‖w‖ ≤ R / 4) (k : ℕ) :
    ‖p.changeOrigin w k‖ ≤ (2 * C₀) * (2 / R) ^ k := by
  have hr_rad : ENNReal.ofReal R ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact p.le_radius_of_bound C₀ hbound
  have hw_lt : (‖w‖₊ : ℝ≥0∞) < p.radius := by
    have h1 : (‖w‖₊ : ℝ≥0∞) < ENNReal.ofReal R := by
      rw [ENNReal.ofReal_eq_coe_nnreal hR.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      exact hw.trans_lt (by simp only [NNReal.coe_mk]; linarith)
    exact h1.trans_le hr_rad
  have hnn := p.nnNorm_changeOrigin_le k hw_lt
  have hsummable_nn : Summable fun s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l } ↦
      ‖p (k + s.1)‖₊ * ‖w‖₊ ^ s.1 := p.changeOriginSeries_summable_aux₂ hw_lt k
  have hsummable_real : Summable fun s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l } ↦
      ‖p (k + s.1)‖ * ‖w‖ ^ s.1 := by
    simpa only [← coe_nnNorm, ← NNReal.coe_mul, ← NNReal.coe_pow] using
      NNReal.summable_coe.mpr hsummable_nn
  have hcoe : ‖p.changeOrigin w k‖ ≤
      ∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
        ‖p (k + s.1)‖ * ‖w‖ ^ s.1 := by
    have h1 := NNReal.coe_le_coe.mpr hnn
    rw [coe_nnNorm, NNReal.coe_tsum] at h1
    simpa only [coe_nnNorm, NNReal.coe_mul, NNReal.coe_pow] using h1
  have hsum_term : ∀ l : ℕ,
      (∑' _s : { s : Finset (Fin (k + l)) // s.card = l }, ‖p (k + l)‖ * ‖w‖ ^ l) ≤
        (2 * C₀) * (2 / R) ^ k * (1 / 2 : ℝ) ^ (l + 1) := fun l ↦ by
    have hcard : Fintype.card { s : Finset (Fin (k + l)) // s.card = l } = (k + l).choose l := by
      rw [Fintype.card_subtype, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hchoose : ((k + l).choose l : ℝ) ≤ 2 ^ (k + l) := by
      have h1 : (k + l).choose l ≤ ∑ m ∈ Finset.range (k + l + 1), (k + l).choose m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose] at h1
      exact_mod_cast h1
    have hpn : ‖p (k + l)‖ ≤ C₀ / R ^ (k + l) :=
      (le_div_iff₀ (pow_pos hR (k + l))).mpr (hbound (k + l))
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    calc ((k + l).choose l : ℝ) * (‖p (k + l)‖ * ‖w‖ ^ l)
        ≤ 2 ^ (k + l) * (C₀ / R ^ (k + l) * (R / 4) ^ l) := by gcongr
      _ = C₀ * (2 / R) ^ k * (1 / 2 : ℝ) ^ l := by
            rw [pow_add, pow_add R k l, div_pow, div_pow, div_pow]
            have hR0 : R ≠ 0 := hR.ne'
            have h4 : (4 : ℝ) ^ l = 2 ^ l * 2 ^ l := by
              rw [← mul_pow]; norm_num
            rw [h4]
            calc 2 ^ k * 2 ^ l * (C₀ / (R ^ k * R ^ l) * (R ^ l / (2 ^ l * 2 ^ l)))
                = C₀ * (2 ^ k / R ^ k) * ((2 ^ l / 2 ^ l) * (R ^ l / R ^ l)) / 2 ^ l := by ring
              _ = C₀ * (2 ^ k / R ^ k) * (1 * 1) / 2 ^ l := by
                  rw [div_self (by positivity), div_self (pow_ne_zero l hR0)]
              _ = C₀ * (2 ^ k / R ^ k) * (1 ^ l / 2 ^ l) := by
                  rw [mul_one, one_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ = (2 * C₀) * (2 / R) ^ k * (1 / 2 : ℝ) ^ (l + 1) := by
            rw [pow_succ]; ring
  have hgeom : HasSum (fun l : ℕ ↦ (2 * C₀) * (2 / R) ^ k * (1 / 2 : ℝ) ^ (l + 1))
      ((2 * C₀) * (2 / R) ^ k) := by
    have h1 : HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l) 2 := by
      have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      convert h0 using 1
      norm_num
    have h2 : HasSum (fun l : ℕ ↦ (1 / 2 : ℝ) ^ (l + 1)) 1 := by
      have h0 := h1.mul_left (1 / 2 : ℝ)
      convert h0 using 1
      · funext l; rw [pow_succ']
      · norm_num
    simpa only [mul_one] using h2.mul_left ((2 * C₀) * (2 / R) ^ k)
  refine hcoe.trans ?_
  rw [hsummable_real.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), ← hgeom.tsum_eq]
  exact Summable.tsum_le_tsum (fun l ↦ hsum_term l) (hsummable_real.sigma) hgeom.summable

private lemma exists_uniform_geometric_snd_of_analyticOnNhd
    {a b : ℝ} (hab : a ≤ b) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → F}
    (hf : AnalyticOnNhd ℝ f U) (g : C(Icc a b, E))
    (hg : ∀ t : Icc a b, ((t : ℝ), g t) ∈ U) :
    ∃ ρ > 0, ∃ C > 0, ∃ B > 0,
      (∀ t : Icc a b, ∀ y : E, ‖y‖ < ρ → ((t : ℝ), g t + y) ∈ U) ∧
      (∀ t : Icc a b, ∀ y : E, ‖y‖ < ρ →
        HasSum (fun n ↦ (n.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ n (fun z ↦ f ((t : ℝ), z)) (g t) (fun _ ↦ y))
          (f ((t : ℝ), g t + y))) ∧
      (∀ t : Icc a b, ∀ n : ℕ,
        ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n (fun z ↦ f ((t : ℝ), z)) (g t)‖ ≤
          C * B ^ n) := by
  have hpoint : ∀ x : Icc a b, ∃ r_x : ℝ, 0 < r_x ∧
      Metric.ball ((x : ℝ), g x) (2 * r_x) ⊆ U ∧
      ∃ C_x > 0, ∃ B_x > 0,
        ∀ s : ℝ × E, dist s ((x : ℝ), g x) < r_x →
          (∀ y : E, ‖y‖ < r_x →
            HasSum (fun n ↦ (n.factorial : ℝ)⁻¹ •
              iteratedFDeriv ℝ n (fun z ↦ f (s.1, z)) s.2 (fun _ ↦ y))
              (f (s.1, s.2 + y))) ∧
          ∀ n : ℕ, ‖(n.factorial : ℝ)⁻¹ •
            iteratedFDeriv ℝ n (fun z ↦ f (s.1, z)) s.2‖ ≤ C_x * B_x ^ n := by
    intro x
    obtain ⟨p_x, r_x', hp_x⟩ := hf ((x : ℝ), g x) (hg x)
    obtain ⟨r_U, hr_U, hball_U⟩ := Metric.isOpen_iff.mp hU ((x : ℝ), g x) (hg x)
    obtain ⟨ρ_x, hρ_x_pos, hρ_x_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (lt_min hp_x.r_pos (ENNReal.ofReal_pos.mpr hr_U))
    have hρ_lt_rx : (ρ_x : ℝ≥0∞) < r_x' := hρ_x_lt.trans_le (min_le_left _ _)
    have hρ_lt_U : (ρ_x : ℝ) < r_U := by
      have h1 : (ρ_x : ℝ≥0∞) < ENNReal.ofReal r_U := hρ_x_lt.trans_le (min_le_right _ _)
      rwa [ENNReal.ofReal_eq_coe_nnreal hr_U.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at h1
    have hρ_pos : 0 < (ρ_x : ℝ) := ENNReal.coe_pos.mp hρ_x_pos
    let r_x : ℝ := (ρ_x : ℝ) / 4
    have hr_x_pos : 0 < r_x := by positivity
    have hball_sub : Metric.ball ((x : ℝ), g x) (2 * r_x) ⊆ U := fun z hz ↦
      hball_U (lt_trans hz (by change 2 * ((ρ_x : ℝ) / 4) < r_U; linarith))
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := p_x.norm_mul_pow_le_of_lt_radius (hρ_lt_rx.trans_le hp_x.r_le)
    refine ⟨r_x, hr_x_pos, hball_sub, 2 * C₀, by positivity, 2 / (ρ_x : ℝ), by positivity, ?_⟩
    intro s hs
    have hw_lt : ‖s - ((x : ℝ), g x)‖ < r_x := by simpa [dist_eq_norm] using hs
    have hw_nn : (‖s - ((x : ℝ), g x)‖₊ : ℝ≥0∞) < r_x' := by
      have h1 : (‖s - ((x : ℝ), g x)‖₊ : ℝ≥0∞) < (ρ_x : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
        exact hw_lt.trans (by simp only [r_x]; linarith)
      exact h1.trans hρ_lt_rx
    have hp_s : HasFPowerSeriesOnBall f (p_x.changeOrigin (s - ((x : ℝ), g x))) s
        (r_x' - ‖s - ((x : ℝ), g x)‖₊) := by
      simpa [add_sub_cancel] using hp_x.changeOrigin hw_nn
    have hrx_le_rad : ENNReal.ofReal r_x ≤ r_x' - ‖s - ((x : ℝ), g x)‖₊ := by
      have hsum_le : r_x + ‖s - ((x : ℝ), g x)‖ < (ρ_x : ℝ) := by
        dsimp only [r_x] at hw_lt ⊢; linarith
      have he1 : ENNReal.ofReal r_x + (‖s - ((x : ℝ), g x)‖₊ : ℝ≥0∞) ≤ (ρ_x : ℝ≥0∞) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hr_x_pos.le, ← ENNReal.coe_add, ENNReal.coe_le_coe,
          ← NNReal.coe_le_coe]
        exact hsum_le.le
      exact ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top (he1.trans hρ_lt_rx.le)
    have hp_s_rx : HasFPowerSeriesOnBall f (p_x.changeOrigin (s - ((x : ℝ), g x))) s
        (ENNReal.ofReal r_x) :=
      hp_s.mono (ENNReal.ofReal_pos.mpr hr_x_pos) hrx_le_rad
    have hp_snd : HasFPowerSeriesOnBall (fun z ↦ f (s.1, z))
        ((p_x.changeOrigin (s - ((x : ℝ), g x))).compContinuousLinearMap
          (ContinuousLinearMap.inr ℝ ℝ E)) s.2 (ENNReal.ofReal r_x) := by
      refine ⟨?_, ENNReal.ofReal_pos.mpr hr_x_pos, fun {y} hy ↦ ?_⟩
      · have hdiv := ((p_x.changeOrigin (s - ((x : ℝ), g x))).div_le_radius_compContinuousLinearMap
          (ContinuousLinearMap.inr ℝ ℝ E))
        have hinr : ‖ContinuousLinearMap.inr ℝ ℝ E‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ENNReal.ofReal_le_one]
          exact ContinuousLinearMap.norm_inr_le_one ℝ ℝ E
        have hle1 : (p_x.changeOrigin (s - ((x : ℝ), g x))).radius ≤
            ((p_x.changeOrigin (s - ((x : ℝ), g x))).compContinuousLinearMap
              (ContinuousLinearMap.inr ℝ ℝ E)).radius := by
          calc (p_x.changeOrigin (s - ((x : ℝ), g x))).radius
              = (p_x.changeOrigin (s - ((x : ℝ), g x))).radius / 1 := (div_one _).symm
            _ ≤ (p_x.changeOrigin (s - ((x : ℝ), g x))).radius /
                  ‖ContinuousLinearMap.inr ℝ ℝ E‖ₑ :=
                ENNReal.div_le_div_left hinr _
            _ ≤ _ := hdiv
        exact hp_s_rx.r_le.trans hle1
      · have hy' : (0, y) ∈ Metric.eball (0 : ℝ × E) (ENNReal.ofReal r_x) := by
          simpa [Metric.mem_eball, edist_zero_right] using hy
        have hs' : (s + (0, y)) = (s.1, s.2 + y) := by ext <;> simp
        simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_def,
          ContinuousLinearMap.inr_apply, hs'] using hp_s_rx.hasSum hy'
    refine ⟨fun y hy ↦ ?_, fun n ↦ ?_⟩
    · have hy_eb : y ∈ Metric.eball (0 : E) (ENNReal.ofReal r_x) := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact ENNReal.ofReal_lt_ofReal_iff hr_x_pos |>.mpr hy
      exact hp_snd.hasSum_iteratedFDeriv hy_eb
    · have h1 :
          ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n (fun z ↦ f (s.1, z)) s.2‖ ≤
            ‖((p_x.changeOrigin (s - ((x : ℝ), g x))).compContinuousLinearMap
              (ContinuousLinearMap.inr ℝ ℝ E)) n‖ :=
        norm_inv_factorial_smul_iteratedFDeriv_le_of_hasFPowerSeriesOnBall hp_snd
      have h2 : ‖((p_x.changeOrigin (s - ((x : ℝ), g x))).compContinuousLinearMap
            (ContinuousLinearMap.inr ℝ ℝ E)) n‖ ≤
          ‖p_x.changeOrigin (s - ((x : ℝ), g x)) n‖ :=
        (p_x.changeOrigin (s - ((x : ℝ), g x)) n).norm_compContinuous_linearIsometry_le
          (fun _ ↦ LinearIsometry.inr ℝ ℝ E)
      have h3 := norm_changeOrigin_le_of_geometric hC₀_pos hρ_pos hC₀ hw_lt.le n
      exact h1.trans (h2.trans h3)
  choose r_x hr_x_pos hball_x C_x hC_x_pos B_x hB_x_pos hspec using hpoint
  have hcomp_univ : IsCompact (univ : Set (Icc a b)) := isCompact_univ
  let V : Icc a b → Set (Icc a b) := fun x ↦
    {t : Icc a b | dist ((t : ℝ), g t) ((x : ℝ), g x) < r_x x}
  have hV_open : ∀ x : Icc a b, IsOpen (V x) := fun x ↦
    isOpen_ball.preimage (continuous_subtypeVal.prodMk g.continuous)
  have hV_cover : (univ : Set (Icc a b)) ⊆ ⋃ x : Icc a b, V x := fun t _ ↦
    mem_iUnion.mpr ⟨t, by simp [V, hr_x_pos t]⟩
  obtain ⟨S, hS⟩ := hcomp_univ.elim_finite_subcover V hV_open hV_cover
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hmem : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈ ⋃ x ∈ S, V x := hS (mem_univ _)
    simp [hEmp] at hmem
  let ρ : ℝ := S.inf' hSne r_x
  let C : ℝ := S.sup' hSne C_x
  let B : ℝ := S.sup' hSne B_x
  have hρ : 0 < ρ := (Finset.lt_inf'_iff hSne).mpr fun x _ ↦ hr_x_pos x
  have hC : 0 < C := by
    obtain ⟨x₀, hx₀⟩ := hSne
    exact lt_of_lt_of_le (hC_x_pos x₀) (Finset.le_sup' C_x hx₀)
  have hB : 0 < B := by
    obtain ⟨x₀, hx₀⟩ := hSne
    exact lt_of_lt_of_le (hB_x_pos x₀) (Finset.le_sup' B_x hx₀)
  refine ⟨ρ, hρ, C, hC, B, hB, ?_, ?_, ?_⟩
  · intro t y hy
    obtain ⟨x, hxS, hxt⟩ := mem_iUnion₂.mp (hS (mem_univ t))
    have hdist : dist ((t : ℝ), g t + y) ((x : ℝ), g x) < 2 * r_x x := by
      have h1 : dist ((t : ℝ), g t) ((x : ℝ), g x) < r_x x := hxt
      have h2 : dist ((t : ℝ), g t + y) ((t : ℝ), g t) < r_x x := by
        simpa [Prod.dist_eq, dist_self] using hy.trans_le (Finset.inf'_le r_x hxS)
      exact (dist_triangle _ ((t : ℝ), g t) _).trans_lt (by linarith)
    exact hball_x x hdist
  · intro t y hy
    obtain ⟨x, hxS, hxt⟩ := mem_iUnion₂.mp (hS (mem_univ t))
    exact (hspec x ((t : ℝ), g t) hxt).1 y (hy.trans_le (Finset.inf'_le r_x hxS))
  · intro t n
    obtain ⟨x, hxS, hxt⟩ := mem_iUnion₂.mp (hS (mem_univ t))
    have hbd := (hspec x ((t : ℝ), g t) hxt).2 n
    have hCx : C_x x ≤ C := Finset.le_sup' C_x hxS
    have hBx : B_x x ≤ B := Finset.le_sup' B_x hxS
    exact hbd.trans (mul_le_mul hCx (pow_le_pow_left₀ (hB_x_pos x).le hBx n)
      (pow_nonneg (hB_x_pos x).le n) hC.le)

/-- **Compact-interval real-analytic superposition lemma**:
for `a ≤ b`, an open set `U ⊆ ℝ × E`, a real-analytic map `f : ℝ × E → F` on `U` into a
real Banach space `F`, and a continuous curve `g : C(Icc a b, E)` whose graph lies in `U`,
the totalized superposition map `h ↦ ContinuousMap.mkD (fun t : Icc a b ↦ f (t, h t)) 0` is
real-analytic at `g`. -/
theorem analyticAt_mkD_comp_of_analyticOnNhd
    {a b : ℝ} (hab : a ≤ b) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → F}
    (hf : AnalyticOnNhd ℝ f U) (g : C(Icc a b, E))
    (hg : ∀ t : Icc a b, ((t : ℝ), g t) ∈ U) :
    AnalyticAt ℝ
      (fun h : C(Icc a b, E) ↦
        ContinuousMap.mkD (fun t : Icc a b ↦ f ((t : ℝ), h t)) (0 : C(Icc a b, F))) g := by
  obtain ⟨ρ, hρ, C, hC, B, hB, hmemU, hsum_pt, hbound_pt⟩ :=
    exists_uniform_geometric_snd_of_analyticOnNhd hab hU hf g hg
  let p : FormalMultilinearSeries ℝ C(Icc a b, E) C(Icc a b, F) := fun n ↦
    MultilinearMap.mkContinuous
      { toFun := fun v ↦
          ⟨fun t : Icc a b ↦ (n.factorial : ℝ)⁻¹ •
            iteratedFDeriv ℝ n (fun z ↦ f ((t : ℝ), z)) (g t) (fun i ↦ v i t), by
            have hder := continuous_iteratedFDeriv_snd_of_analyticOnNhd hU hf g hg n
            have harg : Continuous (fun t : Icc a b ↦ fun i : Fin n ↦ v i t) :=
              continuous_pi fun i ↦ (v i).continuous
            exact continuous_const.smul (continuous_eval.comp (hder.prodMk harg))⟩
        map_update_add' := fun v i x y ↦ by
          ext t
          simp only [ContinuousMap.coe_mk, add_apply]
          have hupd : (fun j : Fin n ↦ Function.update v i (x + y) j t) =
              Function.update (fun j ↦ v j t) i (x t + y t) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have hupd_x : (fun j : Fin n ↦ Function.update v i x j t) =
              Function.update (fun j ↦ v j t) i (x t) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have hupd_y : (fun j : Fin n ↦ Function.update v i y j t) =
              Function.update (fun j ↦ v j t) i (y t) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hupd_x, hupd_y, ContinuousMultilinearMap.map_update_add, smul_add]
        map_update_smul' := fun v i c x ↦ by
          ext t
          simp only [ContinuousMap.coe_mk, smul_apply]
          have hupd : (fun j : Fin n ↦ Function.update v i (c • x) j t) =
              Function.update (fun j ↦ v j t) i (c • x t) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have hupd_x : (fun j : Fin n ↦ Function.update v i x j t) =
              Function.update (fun j ↦ v j t) i (x t) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          rw [hupd, hupd_x, ContinuousMultilinearMap.map_update_smul, RingHom.id_apply, smul_comm] }
      (C * B ^ n) fun v ↦ by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
        simp only [MultilinearMap.coe_mk, ContinuousMap.coe_mk]
        calc ‖(n.factorial : ℝ)⁻¹ •
              iteratedFDeriv ℝ n (fun z ↦ f ((t : ℝ), z)) (g t) (fun i ↦ v i t)‖
            = ‖((n.factorial : ℝ)⁻¹ •
                iteratedFDeriv ℝ n (fun z ↦ f ((t : ℝ), z)) (g t)) (fun i ↦ v i t)‖ := rfl
          _ ≤ ‖(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n (fun z ↦ f ((t : ℝ), z)) (g t)‖ *
                ∏ i : Fin n, ‖v i t‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ (C * B ^ n) * ∏ i : Fin n, ‖v i‖ := by
              gcongr with i
              · exact hbound_pt t n
              · exact ContinuousMap.norm_coe_le_norm (v i) t
  let r₀ : ℝ≥0 := ⟨min ρ (1 / (2 * B)), le_min hρ.le (by positivity)⟩
  have hr₀_pos : 0 < (r₀ : ℝ) := lt_min hρ (by positivity)
  have hrad : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound C fun n ↦ ?_
    have hpn : ‖p n‖ ≤ C * B ^ n := MultilinearMap.mkContinuous_norm_le _ (by positivity) _
    have hr₀_le : (r₀ : ℝ) ≤ 1 / (2 * B) := min_le_right _ _
    calc ‖p n‖ * (r₀ : ℝ) ^ n
        ≤ (C * B ^ n) * (1 / (2 * B)) ^ n := by gcongr
      _ = C * (1 / 2 : ℝ) ^ n := by
          rw [mul_assoc, ← mul_pow, mul_one_div, div_mul_cancel_right₀ hB.ne', one_div]
      _ ≤ C * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = C := mul_one C
  refine ⟨p, (r₀ : ℝ≥0∞), hrad, ENNReal.coe_pos.mpr (by exact_mod_cast hr₀_pos), fun {y} hy ↦ ?_⟩
  have hy_norm : ‖y‖ < (r₀ : ℝ) := by
    rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe] at hy
  have hy_ρ : ‖y‖ < ρ := hy_norm.trans_le (min_le_left _ _)
  have hy_half : B * ‖y‖ ≤ 1 / 2 := by
    have h1 : ‖y‖ ≤ 1 / (2 * B) := hy_norm.le.trans (min_le_right _ _)
    calc B * ‖y‖ ≤ B * (1 / (2 * B)) := by gcongr
      _ = 1 / 2 := by field_simp [hB.ne']
  have hcont_gy : Continuous (fun t : Icc a b ↦ f ((t : ℝ), (g + y) t)) := by
    refine hf.continuousOn.comp_continuous (continuous_subtypeVal.prodMk (g + y).continuous)
      fun t ↦ ?_
    simpa [add_apply] using hmemU t (y t)
      ((ContinuousMap.norm_coe_le_norm y t).trans_lt hy_ρ)
  rw [ContinuousMap.mkD_of_continuous hcont_gy]
  have hy_nn : (‖y‖₊ : ℝ≥0∞) < (r₀ : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    exact hy_norm
  have hsummable_p : Summable (fun n ↦ ‖p n fun _ ↦ y‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (p.summable_norm_mul_pow (hy_nn.trans_le hrad))
    exact (p n).le_opNorm _ |>.trans_eq (by simp)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsummable_p, Metric.tendsto_atTop]
  intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ 2 * C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C)
  obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro t
  have hyt : ‖y t‖ < ρ := (ContinuousMap.norm_coe_le_norm y t).trans_lt hy_ρ
  have hsum_t := hsum_pt t (y t) hyt
  have hgeom_t : ∀ m : ℕ, ‖(m.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ m (fun z ↦ f ((t : ℝ), z)) (g t) (fun _ ↦ y t)‖ ≤
      C * (1 / 2 : ℝ) ^ m := fun m ↦ by
    calc ‖((m.factorial : ℝ)⁻¹ •
          iteratedFDeriv ℝ m (fun z ↦ f ((t : ℝ), z)) (g t)) (fun _ ↦ y t)‖
        ≤ ‖(m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m (fun z ↦ f ((t : ℝ), z)) (g t)‖ *
            ∏ _i : Fin m, ‖y t‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (C * B ^ m) * ‖y‖ ^ m := by
          rw [Finset.prod_const, Finset.card_fin]
          gcongr
          · exact hbound_pt t m
          · exact ContinuousMap.norm_coe_le_norm y t
      _ = C * (B * ‖y‖) ^ m := by rw [mul_pow, mul_assoc]
      _ ≤ C * (1 / 2 : ℝ) ^ m := by gcongr
  have hsub_t := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num : (1 / 2 : ℝ) < 1)
    hgeom_t hsum_t n
  have hdiv_t : C * (1 / 2 : ℝ) ^ n / (1 - 1 / 2 : ℝ) = 2 * C * (1 / 2 : ℝ) ^ n := by ring
  rw [hdiv_t] at hsub_t
  have hval_t : (∑ m ∈ Finset.range n, p m fun _ ↦ y) t -
      (⟨fun s : Icc a b ↦ f ((s : ℝ), (g + y) s), hcont_gy⟩ : C(Icc a b, F)) t =
      (∑ m ∈ Finset.range n, (m.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ m (fun z ↦ f ((t : ℝ), z)) (g t) (fun _ ↦ y t)) -
      f ((t : ℝ), g t + y t) := by
    simp only [ContinuousMap.coe_mk, add_apply]
    congr 1
    induction n with
    | zero => simp
    | succ m _ => simp [Finset.sum_range_succ, p]
  change ‖(∑ m ∈ Finset.range n, p m fun _ ↦ y) t -
    (⟨fun s : Icc a b ↦ f ((s : ℝ), (g + y) s), hcont_gy⟩ : C(Icc a b, F)) t‖ < ε
  rw [hval_t]
  exact hsub_t.trans_lt (hN n hn)

/-- **Strict Fréchet derivative of compact-interval real-analytic superposition**:
the superposition operator `h ↦ ContinuousMap.mkD (fun t : Icc a b ↦ f (t, h t)) 0` has strict
Fréchet derivative `ContinuousMap.applyContinuousLinearMap D` where
`D t = fderiv ℝ (f (t, ·)) (g t)` at any `g : C(Icc a b, E)` whose graph lies in `U`. -/
theorem hasStrictFDerivAt_mkD_comp
    {a b : ℝ} (hab : a ≤ b) {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → F}
    (hf : AnalyticOnNhd ℝ f U) (g : C(Icc a b, E))
    (hg : ∀ t : Icc a b, ((t : ℝ), g t) ∈ U) :
    HasStrictFDerivAt
      (fun h : C(Icc a b, E) ↦
        ContinuousMap.mkD (fun t : Icc a b ↦ f ((t : ℝ), h t)) (0 : C(Icc a b, F)))
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t : Icc a b ↦ fderiv ℝ (fun z ↦ f ((t : ℝ), z)) (g t), by
          have h1 := continuous_iteratedFDeriv_snd_of_analyticOnNhd hU hf g hg 1
          have hfun : (fun t : Icc a b ↦ fderiv ℝ (fun z ↦ f ((t : ℝ), z)) (g t)) =
              (continuousMultilinearCurryFin1 ℝ E F) ∘
                (fun t : Icc a b ↦ iteratedFDeriv ℝ 1 (fun z ↦ f ((t : ℝ), z)) (g t)) := by
            ext t v; simp [continuousMultilinearCurryFin1_apply]
          rw [hfun]
          exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp h1⟩) g := by
  have han := analyticAt_mkD_comp_of_analyticOnNhd hab hU hf g hg
  have hstrict := han.hasStrictFDerivAt
  let D : C(Icc a b, E →L[ℝ] F) :=
    ⟨fun t : Icc a b ↦ fderiv ℝ (fun z ↦ f ((t : ℝ), z)) (g t), by
      have h1 := continuous_iteratedFDeriv_snd_of_analyticOnNhd hU hf g hg 1
      have hfun : (fun t : Icc a b ↦ fderiv ℝ (fun z ↦ f ((t : ℝ), z)) (g t)) =
          (continuousMultilinearCurryFin1 ℝ E F) ∘
            (fun t : Icc a b ↦ iteratedFDeriv ℝ 1 (fun z ↦ f ((t : ℝ), z)) (g t)) := by
        ext t v; simp [continuousMultilinearCurryFin1_apply]
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp h1⟩
  have hderiv_eq : fderiv ℝ (fun h : C(Icc a b, E) ↦
      ContinuousMap.mkD (fun t : Icc a b ↦ f ((t : ℝ), h t)) (0 : C(Icc a b, F))) g =
      ContinuousMap.applyContinuousLinearMap D := by
    ext v t
    have heval := ((ContinuousMap.evalCLM (R := ℝ) t).hasFDerivAt.comp g hstrict.hasFDerivAt)
    have hnear : ∀ᶠ h in 𝓝 g, ∀ s : Icc a b, ((s : ℝ), h s) ∈ U := by
      have hcomp : IsCompact (univ : Set (Icc a b)) := isCompact_univ
      have hcont : Continuous (fun p : C(Icc a b, E) × Icc a b ↦ ((p.2 : ℝ), p.1 p.2)) :=
        (continuous_subtypeVal.comp continuous_snd).prodMk
          (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
      have hopen : IsOpen {p : C(Icc a b, E) × Icc a b | ((p.2 : ℝ), p.1 p.2) ∈ U} :=
        hU.preimage hcont
      have htube := hcomp.eventually_forall_of_forall_eventually (x₀ := g)
        (P := fun h s ↦ ((s : ℝ), h s) ∈ U) fun s (_ : s ∈ univ) ↦
          hopen.mem_nhds (hg s)
      exact htube.mono fun h hh s ↦ hh s (mem_univ s)
    have hval_ev : (fun h : C(Icc a b, E) ↦ f ((t : ℝ), h t)) =ᶠ[𝓝 g]
        ((ContinuousMap.evalCLM (R := ℝ) t) ∘ fun h : C(Icc a b, E) ↦
          ContinuousMap.mkD (fun s : Icc a b ↦ f ((s : ℝ), h s)) (0 : C(Icc a b, F))) := by
      filter_upwards [hnear] with h hh
      have hc : Continuous (fun s : Icc a b ↦ f ((s : ℝ), h s)) :=
        hf.continuousOn.comp_continuous (continuous_subtypeVal.prodMk h.continuous) hh
      simp only [Function.comp_apply, ContinuousMap.evalCLM_apply]
      rw [ContinuousMap.mkD_apply_of_continuous hc]
    have hf_t : HasFDerivAt (fun h : C(Icc a b, E) ↦ f ((t : ℝ), h t))
        ((D t).comp (ContinuousMap.evalCLM (R := ℝ) t)) g := by
      have h1 : HasFDerivAt (fun y : E ↦ f ((t : ℝ), y)) (D t) (g t) :=
        ((hf ((t : ℝ), g t) (hg t)).curry_right.differentiableAt).hasFDerivAt
      exact h1.comp g (ContinuousMap.evalCLM (R := ℝ) t).hasFDerivAt
    have huniq := (heval.congr_of_eventuallyEq hval_ev).unique hf_t
    simpa [ContinuousMap.applyContinuousLinearMap_apply] using congrArg (fun L ↦ L v) huniq
  rwa [← hderiv_eq]

end CompactAnalyticSuperposition

/-!
-/

section AnalyticNonautPicard

private noncomputable def picardVolterraOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  let hab : a ≤ b := ht₀.1.trans ht₀.2
  ContinuousMap.intervalIntegralOperator a b hab -
    (ContinuousLinearMap.const ℝ (Icc a b)).comp
      ((ContinuousMap.evalCLM (R := ℝ) (⟨t₀, ht₀⟩ : Icc a b)).comp
        (ContinuousMap.intervalIntegralOperator a b hab))

private lemma picardVolterraOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (f : C(Icc a b, E)) (t : Icc a b) :
    picardVolterraOp ht₀ f t = ∫ s in t₀..(t : ℝ), f (projIcc a b (ht₀.1.trans ht₀.2) s) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hc : Continuous fun s : ℝ ↦ f (projIcc a b hab s) :=
    f.continuous.comp (continuous_projIcc (h := hab))
  simp only [picardVolterraOp, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.const_apply_apply, ContinuousMap.evalCLM_apply,
    ContinuousMap.intervalIntegralOperator_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a t₀) (hc.intervalIntegrable t₀ t), add_sub_cancel_left]

private lemma isInvertible_sub_picardVolterraOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (A : C(Icc a b, E →L[ℝ] E)) :
    (ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (picardVolterraOp ht₀).comp (ContinuousMap.applyContinuousLinearMap A)).IsInvertible := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  set L : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
    ContinuousLinearMap.id ℝ C(Icc a b, E) -
      (picardVolterraOp ht₀).comp (ContinuousMap.applyContinuousLinearMap A)
  have hL_apply (h : C(Icc a b, E)) (t : Icc a b) :
      L h t = h t - ∫ s in t₀..(t : ℝ), A (projIcc a b hab s) (h (projIcc a b hab s)) := by
    change (ContinuousLinearMap.id ℝ C(Icc a b, E) h -
      picardVolterraOp ht₀ (ContinuousMap.applyContinuousLinearMap A h)) t = _
    simp only [sub_apply, ContinuousLinearMap.id_apply, picardVolterraOp_apply,
      ContinuousMap.applyContinuousLinearMap_apply]
  have hinj : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro h hh
    have heq (t : Icc a b) : h t = ∫ s in t₀..(t : ℝ),
        A (projIcc a b hab s) (h (projIcc a b hab s)) :=
      sub_eq_zero.mp ((hL_apply h t).symm.trans (congrArg (fun w : C(Icc a b, E) ↦ w t) hh))
    let H : ℝ → E := fun r ↦ h (projIcc a b hab r)
    have hH_cont : Continuous H := h.continuous.comp (continuous_projIcc (h := hab))
    have hH_deriv : ∀ r ∈ Ioo a b, HasDerivAt H (A (projIcc a b hab r) (H r)) r := fun r hr ↦ by
      have hgc : Continuous fun s : ℝ ↦ A (projIcc a b hab s) (H s) :=
        (A.continuous.comp (continuous_projIcc (h := hab))).clm_apply hH_cont
      refine (hgc.integral_hasStrictDerivAt t₀ r).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
      simpa only [H, projIcc_of_mem hab hs] using heq ⟨s, hs⟩
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := H)
      (f' := fun r ↦ A (projIcc a b hab r) (H r)) (δ := 0) (K := ‖A‖) (ε := 0) ht₀
      hH_cont.continuousOn hH_deriv
      (by have h0 := heq ⟨t₀, ht₀⟩; simp only [intervalIntegral.integral_same] at h0
          simp [H, projIcc_of_mem hab ht₀, h0])
      (fun r _ ↦ by
        rw [add_zero]
        exact ((A _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _)))
    ext t
    have ht0 := hgr t t.property; rw [gronwallBound_ε0_δ0] at ht0
    simpa only [H, projIcc_of_mem hab t.property, zero_apply] using norm_le_zero_iff.mp ht0
  have hsurj : L.range = ⊤ := by
    rw [LinearMap.range_eq_top]; intro g
    let M : ℝ → E →L[ℝ] E := fun s ↦ A (projIcc a b hab s)
    let f_rhs : ℝ → E := fun s ↦ A (projIcc a b hab s) (g (projIcc a b hab s))
    have hM_cont : Continuous M := A.continuous.comp (continuous_projIcc (h := hab))
    have hf_cont : Continuous f_rhs :=
      hM_cont.clm_apply (g.continuous.comp (continuous_projIcc (h := hab)))
    let w : ℝ → E := fun s ↦ ∫ r in t₀..s, TauCeti.linearPropagator M s r (f_rhs r)
    have hw_deriv : ∀ s : ℝ, HasDerivAt w (M s (w s) + f_rhs s) s := fun s ↦ by
      simpa only [map_zero, zero_add] using
        TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM_cont hf_cont t₀ (0 : E) s
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt
    refine ⟨⟨fun t ↦ w t + g t, (hw_cont.comp continuous_subtypeVal).add g.continuous⟩, ?_⟩
    ext t; rw [show (L.toLinearMap _) t = L _ t from rfl, hL_apply]
    have hw0 : w t₀ = 0 := by simp [w]
    have hderiv_eq : ∀ s : ℝ, HasDerivAt (fun r ↦ ∫ u in t₀..r,
        M u (w u + g (projIcc a b hab u))) (M s (w s) + f_rhs s) s := fun s ↦ by
      have hgc : Continuous fun u : ℝ ↦ M u (w u + g (projIcc a b hab u)) :=
        hM_cont.clm_apply (hw_cont.add (g.continuous.comp (continuous_projIcc (h := hab))))
      refine (hgc.integral_hasStrictDerivAt t₀ s).hasDerivAt.congr_deriv ?_
      simp [M, f_rhs, map_add]
    have hw_eq : ∀ s : ℝ, w s = ∫ u in t₀..s, M u (w u + g (projIcc a b hab u)) := fun s ↦ by
      have hdiff : ∀ r : ℝ, HasDerivAt (fun r ↦ w r - ∫ u in t₀..r,
          M u (w u + g (projIcc a b hab u))) 0 r := fun r ↦ by
        exact ((hw_deriv r).sub (hderiv_eq r)).congr_deriv (sub_self _)
      have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hdiff r).differentiableAt)
        (fun r ↦ (hdiff r).deriv) s t₀
      have h0 : w t₀ - ∫ u in t₀..t₀, M u (w u + g (projIcc a b hab u)) = 0 := by
        simp [hw0]
      exact sub_eq_zero.mp (hconst.trans h0)
    have hcongr : ∫ s in t₀..(t : ℝ), A (projIcc a b hab s)
        (w (projIcc a b hab s) + g (projIcc a b hab s)) =
        ∫ s in t₀..(t : ℝ), M s (w s + g (projIcc a b hab s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        simp [M, projIcc_of_mem hab (uIcc_subset_Icc ht₀ t.property hs)]
    simpa only [ContinuousMap.coe_mk, hcongr, ← hw_eq t] using add_sub_cancel_left (w t) (g t)
  exact ⟨ContinuousLinearEquiv.ofBijective L hinj hsurj, rfl⟩

/-- **Real-analytic nonautonomous Picard flow theorem**:
given `a ≤ b`, `t₀ ∈ Icc a b`, an open set `U ⊆ ℝ × (P × E)`, a real-analytic vector field
`F : ℝ × P × E → E` on `U` (where `P` and `E` are real Banach spaces), and a basepoint
`(p₀, x₀) : P × E` with base curve `γ₀ : C(Icc a b, E)` solving
`γ₀(t) = x₀ + ∫_{t₀}^t F(s, p₀, γ₀(s)) ds` whose graph stays in `U`, there exist an open
neighborhood `W ⊆ P × E` of `(p₀, x₀)` and a real-analytic path-valued map
`Φ : P × E → C(Icc a b, E)` on `W` such that:
1. `Φ (p₀, x₀) = γ₀`;
2. for every `(p, x) ∈ W`, `Φ (p, x)` solves the Picard integral equation on `[a, b]` and the ODE
   within `[a, b]` (hence on `(a, b)`), and is the unique continuous solution on `[a, b]` with
   `γ t₀ = x` whose graph stays in `U`;
3. the evaluation maps `(p, x) ↦ Φ (p, x) t` are real-analytic on `W` for every `t ∈ Icc a b`;
4. the spatial and parameter Fréchet derivatives at `(p₀, x₀)` solve the variational linear ODEs
   given by `TauCeti.linearPropagator` along the base solution `γ₀`. -/
theorem exists_analyticOnNhd_nonaut_picard_flow
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b)
    {U : Set (ℝ × P × E)} (hU : IsOpen U) {F : ℝ × P × E → E} (hF : AnalyticOnNhd ℝ F U)
    (p₀ : P) (x₀ : E) (γ₀ : C(Icc a b, E))
    (hγ₀_U : ∀ t : Icc a b, ((t : ℝ), p₀, γ₀ t) ∈ U)
    (hγ₀_int : ∀ t : Icc a b, γ₀ t = x₀ + ∫ s in t₀..(t : ℝ), F (s, p₀, γ₀ (projIcc a b hab s))) :
    ∃ W : Set (P × E), IsOpen W ∧ (p₀, x₀) ∈ W ∧
      ∃ Φ : P × E → C(Icc a b, E), AnalyticOnNhd ℝ Φ W ∧
        Φ (p₀, x₀) = γ₀ ∧
        (∀ q ∈ W, ∀ t : Icc a b, ((t : ℝ), q.1, Φ q t) ∈ U) ∧
        (∀ q ∈ W, ∀ t : Icc a b,
          Φ q t = q.2 + ∫ s in t₀..(t : ℝ), F (s, q.1, Φ q (projIcc a b hab s))) ∧
        (∀ q ∈ W, ∀ t : Icc a b,
          HasDerivWithinAt (fun r ↦ Φ q (projIcc a b hab r))
            (F (t, q.1, Φ q t)) (Icc a b) t) ∧
        (∀ q ∈ W, ∀ γ : ℝ → E, ContinuousOn γ (Icc a b) → γ t₀ = q.2 →
          (∀ t ∈ Icc a b, (t, q.1, γ t) ∈ U) →
          (∀ t ∈ Ioo a b, HasDerivAt γ (F (t, q.1, γ t)) t) →
          EqOn γ (fun r ↦ Φ q (projIcc a b hab r)) (Icc a b)) ∧
        (∀ t : Icc a b, AnalyticOnNhd ℝ (fun q : P × E ↦ Φ q t) W) ∧
        (let M₀ : ℝ → E →L[ℝ] E := fun t ↦
          fderiv ℝ (fun y ↦ F (projIcc a b hab t, p₀, y)) (γ₀ (projIcc a b hab t))
         let B₀ : ℝ → P →L[ℝ] E := fun t ↦
          fderiv ℝ (fun p ↦ F (projIcc a b hab t, p, γ₀ (projIcc a b hab t))) p₀
         (∀ t : Icc a b, ∀ v : E,
          fderiv ℝ (fun x ↦ Φ (p₀, x) t) x₀ v =
            TauCeti.linearPropagator M₀ t t₀ v) ∧
         (∀ t : Icc a b, ∀ u : P,
          fderiv ℝ (fun p ↦ Φ (p, x₀) t) p₀ u =
            ∫ s in t₀..(t : ℝ), TauCeti.linearPropagator M₀ t s (B₀ s u))) := by
  let emb : P × C(Icc a b, E) →L[ℝ] C(Icc a b, P × E) :=
    (((ContinuousLinearMap.inl ℝ P E).compLeftContinuous ℝ (Icc a b)).comp
      (ContinuousLinearMap.const ℝ (Icc a b))).coprod
      ((ContinuousLinearMap.inr ℝ P E).compLeftContinuous ℝ (Icc a b))
  have hemb_apply (p : P) (γ : C(Icc a b, E)) (t : Icc a b) : emb (p, γ) t = (p, γ t) := by
    simp [emb]
  let N : P × C(Icc a b, E) → C(Icc a b, E) := fun z ↦
    ContinuousMap.mkD (fun t : Icc a b ↦ F ((t : ℝ), emb z t)) (0 : C(Icc a b, E))
  let R : P × C(Icc a b, E) → C(Icc a b, E) := fun z ↦ z.2 - picardVolterraOp ht₀ (N z)
  let z₀ : P × C(Icc a b, E) := (p₀, γ₀)
  have hN_an : AnalyticAt ℝ N z₀ := by
    have hsup := analyticAt_mkD_comp_of_analyticOnNhd hab hU hF (emb z₀) fun t ↦ by
      simpa [hemb_apply] using hγ₀_U t
    exact hsup.comp (emb.analyticAt z₀)
  have hR_an : AnalyticAt ℝ R z₀ := by
    have h1 : AnalyticAt ℝ (fun z ↦ (picardVolterraOp ht₀) (N z)) z₀ :=
      ((picardVolterraOp ht₀).analyticAt (N z₀)).comp (f := N) (g := picardVolterraOp ht₀) hN_an
    exact analyticAt_snd.sub h1
  have hR_strict : HasStrictFDerivAt R (fderiv ℝ R z₀) z₀ := hR_an.hasStrictFDerivAt
  let A_lin : C(Icc a b, (P × E) →L[ℝ] E) :=
    ⟨fun t : Icc a b ↦ fderiv ℝ (fun y ↦ F ((t : ℝ), y)) (emb z₀ t), by
      have h1 := continuous_iteratedFDeriv_snd_of_analyticOnNhd hU hF (emb z₀) (fun t ↦ by
        simpa [hemb_apply] using hγ₀_U t) 1
      have hfun : (fun t : Icc a b ↦ fderiv ℝ (fun y ↦ F ((t : ℝ), y)) (emb z₀ t)) =
          (continuousMultilinearCurryFin1 ℝ (P × E) E) ∘
            (fun t : Icc a b ↦ iteratedFDeriv ℝ 1 (fun y ↦ F ((t : ℝ), y)) (emb z₀ t)) := by
        ext t q <;> simp [continuousMultilinearCurryFin1_apply]
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ (P × E) E).continuous.comp h1⟩
  have hN_strict : HasStrictFDerivAt N
      ((ContinuousMap.applyContinuousLinearMap A_lin).comp emb) z₀ :=
    (hasStrictFDerivAt_mkD_comp hab hU hF (emb z₀) fun t ↦ by
      simpa [hemb_apply] using hγ₀_U t).comp z₀ emb.hasStrictFDerivAt
  have hR_deriv : HasStrictFDerivAt R
      (ContinuousLinearMap.snd ℝ P C(Icc a b, E) -
        (picardVolterraOp ht₀).comp ((ContinuousMap.applyContinuousLinearMap A_lin).comp emb))
      z₀ :=
    hasStrictFDerivAt_snd.sub ((picardVolterraOp ht₀).hasStrictFDerivAt.comp z₀ hN_strict)
  have hfderiv_eq : fderiv ℝ R z₀ =
      ContinuousLinearMap.snd ℝ P C(Icc a b, E) -
        (picardVolterraOp ht₀).comp ((ContinuousMap.applyContinuousLinearMap A_lin).comp emb) :=
    hR_deriv.hasFDerivAt.fderiv
  let A_E : C(Icc a b, E →L[ℝ] E) :=
    ⟨fun t : Icc a b ↦ (A_lin t).comp (ContinuousLinearMap.inr ℝ P E),
      (ContinuousLinearMap.compL ℝ E (P × E) E |>.flip
        (ContinuousLinearMap.inr ℝ P E)).continuous.comp A_lin.continuous⟩
  have hpartial_eq : fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E) =
      ContinuousLinearMap.id ℝ C(Icc a b, E) -
        (picardVolterraOp ht₀).comp (ContinuousMap.applyContinuousLinearMap A_E) := by
    rw [hfderiv_eq]
    ext v t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply, picardVolterraOp_apply, sub_apply,
      ContinuousMap.applyContinuousLinearMap_apply, A_E, hemb_apply]
    rfl
  have hinv : (fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)).IsInvertible := by
    rw [hpartial_eq]
    exact isInvertible_sub_picardVolterraOp ht₀ A_E
  let Φ_raw : P × C(Icc a b, E) → C(Icc a b, E) :=
    hR_strict.jointImplicitFunctionOfProdDomain hinv
  have hΦ_raw_an : AnalyticAt ℝ Φ_raw (z₀.1, R z₀) :=
    hR_strict.analyticAt_jointImplicitFunctionOfProdDomain hinv hR_an
  have hR_z₀ : R z₀ = ContinuousMap.const (Icc a b) x₀ := by
    ext t
    have hcont_F : Continuous (fun s : Icc a b ↦ F ((s : ℝ), emb z₀ s)) :=
      hF.continuousOn.comp_continuous (continuous_subtypeVal.prodMk (emb z₀).continuous)
        fun s ↦ by simpa [hemb_apply] using hγ₀_U s
    have hN_eq : N z₀ = ⟨fun s : Icc a b ↦ F ((s : ℝ), emb z₀ s), hcont_F⟩ :=
      ContinuousMap.mkD_of_continuous hcont_F
    simp only [R, sub_apply, picardVolterraOp_apply, hN_eq, ContinuousMap.coe_mk,
      hemb_apply, ContinuousMap.const_apply, z₀]
    have hcongr : ∫ s in t₀..(t : ℝ), F (projIcc a b hab s, p₀, γ₀ (projIcc a b hab s)) =
        ∫ s in t₀..(t : ℝ), F (s, p₀, γ₀ (projIcc a b hab s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [projIcc_of_mem hab (uIcc_subset_Icc ht₀ t.property hs)]
    rw [hcongr]
    have ht := hγ₀_int t
    rw [ht]
    abel
  let cCLM : P × E →L[ℝ] P × C(Icc a b, E) :=
    (ContinuousLinearMap.fst ℝ P E).prod
      ((ContinuousLinearMap.const ℝ (Icc a b)).comp (ContinuousLinearMap.snd ℝ P E))
  let Φ : P × E → C(Icc a b, E) := fun q ↦ Φ_raw (cCLM q)
  have hΦ_base : cCLM (p₀, x₀) = (z₀.1, R z₀) := by rw [hR_z₀]; rfl
  have hΦ_an0 : AnalyticAt ℝ Φ (p₀, x₀) :=
    (hΦ_base ▸ hΦ_raw_an).comp_of_eq (cCLM.analyticAt (p₀, x₀)) rfl
  have hΦ_eq_γ₀ : Φ (p₀, x₀) = γ₀ := by
    dsimp only [Φ]
    rw [hΦ_base]
    exact hR_strict.jointImplicitFunctionOfProdDomain_apply_self hinv
  have hΦ_solve_raw : ∀ᶠ r in 𝓝 (z₀.1, R z₀), R (r.1, Φ_raw r) = r.2 :=
    hR_strict.eventually_apply_jointImplicitFunctionOfProdDomain hinv
  have hΦ_solve : ∀ᶠ q in 𝓝 (p₀, x₀), R (q.1, Φ q) = ContinuousMap.const (Icc a b) q.2 := by
    have htend : Tendsto cCLM (𝓝 (p₀, x₀)) (𝓝 (z₀.1, R z₀)) := by
      rw [← hΦ_base]; exact cCLM.continuous.continuousAt.tendsto
    exact htend.eventually hΦ_solve_raw
  have hΦ_U_ev : ∀ᶠ q in 𝓝 (p₀, x₀), ∀ t : Icc a b, ((t : ℝ), q.1, Φ q t) ∈ U := by
    have hcomp : IsCompact (univ : Set (Icc a b)) := isCompact_univ
    have hcont_Φ : ContinuousAt Φ (p₀, x₀) := hΦ_an0.continuousAt
    have htube : ∀ᶠ r in 𝓝 (p₀, γ₀), ∀ t : Icc a b, ((t : ℝ), r.1, r.2 t) ∈ U := by
      have hcont : Continuous (fun p : (P × C(Icc a b, E)) × Icc a b ↦
          ((p.2 : ℝ), p.1.1, p.1.2 p.2)) :=
        (continuous_subtypeVal.comp continuous_snd).prodMk
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hopen : IsOpen {p : (P × C(Icc a b, E)) × Icc a b |
          ((p.2 : ℝ), p.1.1, p.1.2 p.2) ∈ U} := hU.preimage hcont
      have h1 := hcomp.eventually_forall_of_forall_eventually (x₀ := (p₀, γ₀))
        (P := fun r t ↦ ((t : ℝ), r.1, r.2 t) ∈ U) fun t _ ↦ hopen.mem_nhds (hγ₀_U t)
      exact h1.mono fun r hr t ↦ hr t (mem_univ t)
    have htend : Tendsto (fun q : P × E ↦ (q.1, Φ q)) (𝓝 (p₀, x₀)) (𝓝 (p₀, γ₀)) := by
      simpa only [hΦ_eq_γ₀] using (continuousAt_fst.prodMk hcont_Φ).tendsto
    exact htend.eventually htube
  obtain ⟨W, hW_sub, hW_open, hp₀_W⟩ :=
    _root_.mem_nhds_iff.mp (hΦ_an0.eventually_analyticAt.and (hΦ_solve.and hΦ_U_ev))
  have hΦ_an : AnalyticOnNhd ℝ Φ W := fun q hq ↦ (hW_sub hq).1
  have hΦ_U : ∀ q ∈ W, ∀ t : Icc a b, ((t : ℝ), q.1, Φ q t) ∈ U := fun q hq ↦ (hW_sub hq).2.2
  have hΦ_int : ∀ q ∈ W, ∀ t : Icc a b,
      Φ q t = q.2 + ∫ s in t₀..(t : ℝ), F (s, q.1, Φ q (projIcc a b hab s)) := by
    intro q hq t
    have hRq := (hW_sub hq).2.1
    have hcont_F : Continuous (fun s : Icc a b ↦ F ((s : ℝ), emb (q.1, Φ q) s)) :=
      hF.continuousOn.comp_continuous (continuous_subtypeVal.prodMk (emb (q.1, Φ q)).continuous)
        fun s ↦ by simpa [hemb_apply] using hΦ_U q hq s
    have hN_eq : N (q.1, Φ q) = ⟨fun s : Icc a b ↦ F ((s : ℝ), emb (q.1, Φ q) s), hcont_F⟩ :=
      ContinuousMap.mkD_of_continuous hcont_F
    have hpt := congrArg (fun w : C(Icc a b, E) ↦ w t) hRq
    simp only [R, sub_apply, picardVolterraOp_apply, hN_eq, ContinuousMap.coe_mk,
      hemb_apply, ContinuousMap.const_apply] at hpt
    have hcongr : ∫ s in t₀..(t : ℝ), F (projIcc a b hab s, q.1, Φ q (projIcc a b hab s)) =
        ∫ s in t₀..(t : ℝ), F (s, q.1, Φ q (projIcc a b hab s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [projIcc_of_mem hab (uIcc_subset_Icc ht₀ t.property hs)]
    rw [hcongr] at hpt
    exact eq_add_of_sub_eq hpt
  have hΦ_deriv : ∀ q ∈ W, ∀ t : Icc a b,
      HasDerivWithinAt (fun r ↦ Φ q (projIcc a b hab r)) (F (t, q.1, Φ q t)) (Icc a b) t := by
    intro q hq t
    have hcont_g : Continuous (fun s : ℝ ↦ F (projIcc a b hab s, q.1, Φ q (projIcc a b hab s))) :=
      hF.continuousOn.comp_continuous
        ((continuous_subtypeVal.comp (continuous_projIcc (h := hab))).prodMk
          (continuous_const.prodMk ((Φ q).continuous.comp (continuous_projIcc (h := hab)))))
        fun s ↦ hΦ_U q hq (projIcc a b hab s)
    have hprim := (hcont_g.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add q.2
    have hEqOn : EqOn (fun r ↦ Φ q (projIcc a b hab r))
        (fun r ↦ q.2 + ∫ s in t₀..r, F (projIcc a b hab s, q.1, Φ q (projIcc a b hab s)))
        (Icc a b) := fun r hr ↦ by
      dsimp only
      rw [projIcc_of_mem hab hr]
      have hcongr : ∫ s in t₀..r, F (projIcc a b hab s, q.1, Φ q (projIcc a b hab s)) =
          ∫ s in t₀..r, F (s, q.1, Φ q (projIcc a b hab s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [projIcc_of_mem hab (uIcc_subset_Icc ht₀ hr hs)]
      rw [hcongr]
      exact hΦ_int q hq ⟨r, hr⟩
    refine (hprim.hasDerivWithinAt.congr hEqOn (hEqOn t.property)).congr_deriv ?_
    simp [projIcc_of_mem hab t.property]
  have hΦ_uniq : ∀ q ∈ W, ∀ γ : ℝ → E, ContinuousOn γ (Icc a b) → γ t₀ = q.2 →
      (∀ t ∈ Icc a b, (t, q.1, γ t) ∈ U) →
      (∀ t ∈ Ioo a b, HasDerivAt γ (F (t, q.1, γ t)) t) →
      EqOn γ (fun r ↦ Φ q (projIcc a b hab r)) (Icc a b) := by
    intro q hq γ hγ_cont hγ_init hγ_U hγ_deriv
    let ψ : ℝ → E := fun r ↦ Φ q (projIcc a b hab r)
    have hψ_cont : ContinuousOn ψ (Icc a b) :=
      ((Φ q).continuous.comp (continuous_projIcc (h := hab))).continuousOn
    have hψ_init : ψ t₀ = q.2 := by
      simp only [ψ, projIcc_of_mem hab ht₀]
      simpa using hΦ_int q hq ⟨t₀, ht₀⟩
    have hψ_deriv : ∀ t ∈ Ioo a b, HasDerivAt ψ (F (t, q.1, ψ t)) t := fun t ht ↦ by
      have h1 := (hΦ_deriv q hq ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      simpa [ψ, projIcc_of_mem hab (Ioo_subset_Icc_self ht)] using h1
    let S_eq : Set (Icc a b) := {t : Icc a b | γ t = ψ t}
    have hS_closed : IsClosed S_eq := isClosed_eq hγ_cont.domRestrict hψ_cont.domRestrict
    have hS_open : IsOpen S_eq := by
      rw [isOpen_iff_mem_nhds]
      intro s hs
      have hmem_U : ((s : ℝ), q.1, ψ s) ∈ U := by
        have hs' : projIcc a b hab s = s := projIcc_of_mem hab s.property
        change ((s : ℝ), q.1, Φ q (projIcc a b hab s)) ∈ U
        rw [hs']
        exact hΦ_U q hq s
      have hcd : ContDiffAt ℝ 1 F ((s : ℝ), q.1, ψ s) :=
        ((hF _ hmem_U).contDiffAt (n := ω)).of_le le_top
      obtain ⟨K, V_lip, hV_lip, hLip⟩ := hcd.exists_lipschitzOnWith
      obtain ⟨δ, hδ, hball_V⟩ := Metric.mem_nhds_iff.mp hV_lip
      have hγ_nhds : ∀ᶠ t in 𝓝[(Icc a b)] (s : ℝ), dist (γ t) (ψ s) < δ := by
        have h1 : ContinuousWithinAt γ (Icc a b) s := hγ_cont s s.property
        have hs_eq : γ s = ψ s := hs
        rw [← hs_eq]
        exact h1.eventually (Metric.ball_mem_nhds (γ s) hδ)
      have hψ_nhds : ∀ᶠ t in 𝓝[(Icc a b)] (s : ℝ), dist (ψ t) (ψ s) < δ :=
        (hψ_cont s s.property).eventually (Metric.ball_mem_nhds (ψ s) hδ)
      have htime_nhds : ∀ᶠ t in 𝓝[(Icc a b)] (s : ℝ), dist t (s : ℝ) < δ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (s : ℝ) hδ)
      obtain ⟨r_t, hr_t, hball_t⟩ := Metric.mem_nhdsWithin_iff.mp
        (htime_nhds.and (hγ_nhds.and hψ_nhds))
      refine Filter.mem_of_superset (Metric.ball_mem_nhds s hr_t) fun t ht ↦ ?_
      have htr : dist (t : ℝ) (s : ℝ) < r_t := ht
      have hpair : ∀ τ ∈ Icc (min (s : ℝ) t) (max (s : ℝ) t),
          ((τ, q.1, γ τ) ∈ V_lip) ∧ ((τ, q.1, ψ τ) ∈ V_lip) := by
        intro τ hτ
        have hτ_Icc : τ ∈ Icc a b :=
          ⟨(le_min s.property.1 t.property.1).trans hτ.1, hτ.2.trans
              (max_le s.property.2 t.property.2)⟩
        have hτ_dist : dist τ (s : ℝ) ≤ dist (t : ℝ) (s : ℝ) := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total (s : ℝ) t with hst | hst
          · rw [min_eq_left hst, max_eq_right hst] at hτ
            rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hst)]
            linarith [hτ.2]
          · rw [min_eq_right hst, max_eq_left hst] at hτ
            rw [abs_sub_comm, abs_sub_comm (t : ℝ),
              abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg (sub_nonneg.mpr hst)]
            linarith [hτ.1]
        have hmem_ball := hball_t ⟨hτ_dist.trans_lt htr, hτ_Icc⟩
        refine ⟨hball_V ?_, hball_V ?_⟩
        · simpa [Prod.dist_eq, dist_self, hδ] using
            max_lt hmem_ball.1 (max_lt hδ hmem_ball.2.1)
        · simpa [Prod.dist_eq, dist_self, hδ] using
            max_lt hmem_ball.1 (max_lt hδ hmem_ball.2.2)
      have hsub : Icc (min (s : ℝ) t) (max (s : ℝ) t) ⊆ Icc a b := fun τ hτ ↦
        ⟨(le_min s.property.1 t.property.1).trans hτ.1, hτ.2.trans
            (max_le s.property.2 t.property.2)⟩
      have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun τ ↦ γ τ - ψ τ)
        (f' := fun τ ↦ F (τ, q.1, γ τ) - F (τ, q.1, ψ τ))
        (a := min (s : ℝ) t) (b := max (s : ℝ) t) (t₀ := s) (δ := 0) (K := K) (ε := 0)
        ⟨min_le_left _ _, le_max_left _ _⟩
        ((hγ_cont.mono hsub).sub (hψ_cont.mono hsub))
        (fun τ hτ ↦ (hγ_deriv τ ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hτ.1,
          lt_of_lt_of_le hτ.2 (max_le s.property.2 t.property.2)⟩).sub
          (hψ_deriv τ ⟨lt_of_le_of_lt (le_min s.property.1 t.property.1) hτ.1,
            lt_of_lt_of_le hτ.2 (max_le s.property.2 t.property.2)⟩))
        (by simp [show γ s = ψ s from hs])
        (fun τ hτ ↦ by
          have hp := hpair τ (Ioo_subset_Icc_self hτ)
          have hl := hLip.dist_le_mul _ hp.1 _ hp.2
          simpa [Prod.dist_eq, dist_eq_norm] using hl)
        t ⟨min_le_right _ _, le_max_right _ _⟩
      rw [gronwallBound_ε0_δ0] at hgr
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
    have hpc : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    have huniv : S_eq = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩
      ⟨⟨t₀, ht₀⟩, by simp [S_eq, hγ_init, hψ_init]⟩
    intro t ht
    have hmem : (⟨t, ht⟩ : Icc a b) ∈ S_eq := by rw [huniv]; trivial
    exact hmem
  have hΦ_eval_an : ∀ t : Icc a b, AnalyticOnNhd ℝ (fun q : P × E ↦ Φ q t) W := fun t q hq ↦
    ((ContinuousMap.evalCLM (R := ℝ) t).analyticAt (Φ q)).comp (f := Φ)
      (g := ContinuousMap.evalCLM (R := ℝ) t) (hΦ_an q hq)
  let M₀ : ℝ → E →L[ℝ] E := fun t ↦
    fderiv ℝ (fun y ↦ F (projIcc a b hab t, p₀, y)) (γ₀ (projIcc a b hab t))
  let B₀ : ℝ → P →L[ℝ] E := fun t ↦
    fderiv ℝ (fun p ↦ F (projIcc a b hab t, p, γ₀ (projIcc a b hab t))) p₀
  have hM₀_eq (s : ℝ) : M₀ s = A_E (projIcc a b hab s) := by
    ext v
    have h_diff : DifferentiableAt ℝ (fun y : P × E ↦ F (projIcc a b hab s, y))
        (p₀, γ₀ (projIcc a b hab s)) :=
      ((hF _ (hγ₀_U (projIcc a b hab s))).curry_right.differentiableAt)
    have h_sub : HasFDerivAt (fun y : E ↦ F (projIcc a b hab s, p₀, y))
        ((fderiv ℝ (fun y : P × E ↦ F (projIcc a b hab s, y))
          (p₀, γ₀ (projIcc a b hab s))).comp (ContinuousLinearMap.inr ℝ P E))
        (γ₀ (projIcc a b hab s)) :=
      h_diff.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right p₀ (γ₀ (projIcc a b hab s)))
    have hf := h_sub.fderiv
    simpa [M₀, A_E, A_lin, emb, hemb_apply] using congrArg (fun L : E →L[ℝ] E ↦ L v) hf
  have hM₀_cont : Continuous M₀ :=
    (A_E.continuous.comp (continuous_projIcc (h := hab))).congr fun s ↦ (hM₀_eq s).symm
  let A_P : C(Icc a b, P →L[ℝ] E) :=
    ⟨fun t : Icc a b ↦ (A_lin t).comp (ContinuousLinearMap.inl ℝ P E),
      (ContinuousLinearMap.compL ℝ P (P × E) E |>.flip
        (ContinuousLinearMap.inl ℝ P E)).continuous.comp A_lin.continuous⟩
  have hB₀_eq (s : ℝ) : B₀ s = A_P (projIcc a b hab s) := by
    ext u
    have h_diff : DifferentiableAt ℝ (fun y : P × E ↦ F (projIcc a b hab s, y))
        (p₀, γ₀ (projIcc a b hab s)) :=
      ((hF _ (hγ₀_U (projIcc a b hab s))).curry_right.differentiableAt)
    have h_sub : HasFDerivAt (fun p : P ↦ F (projIcc a b hab s, p, γ₀ (projIcc a b hab s)))
        ((fderiv ℝ (fun y : P × E ↦ F (projIcc a b hab s, y))
          (p₀, γ₀ (projIcc a b hab s))).comp (ContinuousLinearMap.inl ℝ P E)) p₀ :=
      HasFDerivAt.comp p₀ (f := fun p : P ↦ (p, γ₀ (projIcc a b hab s)))
        (g := fun y : P × E ↦ F (projIcc a b hab s, y))
        h_diff.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p₀ (γ₀ (projIcc a b hab s)))
    have hf := h_sub.fderiv
    simpa [B₀, A_P, A_lin, emb, hemb_apply] using congrArg (fun L : P →L[ℝ] E ↦ L u) hf
  have hB₀_cont : Continuous B₀ :=
    (A_P.continuous.comp (continuous_projIcc (h := hab))).congr fun s ↦ (hB₀_eq s).symm
  have hΦ_strict_raw : HasStrictFDerivAt Φ_raw
      ((fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)).inverse ∘L
        (ContinuousLinearMap.snd ℝ P C(Icc a b, E) -
          fderiv ℝ R z₀ ∘L ContinuousLinearMap.inl ℝ P C(Icc a b, E) ∘L
            ContinuousLinearMap.fst ℝ P C(Icc a b, E)))
      (z₀.1, R z₀) :=
    hR_strict.hasStrictFDerivAt_jointImplicitFunctionOfProdDomain hinv
  have hΦ_fderiv : HasStrictFDerivAt Φ
      (((fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)).inverse ∘L
        (ContinuousLinearMap.snd ℝ P C(Icc a b, E) -
          fderiv ℝ R z₀ ∘L ContinuousLinearMap.inl ℝ P C(Icc a b, E) ∘L
            ContinuousLinearMap.fst ℝ P C(Icc a b, E))).comp cCLM)
      (p₀, x₀) :=
    (hΦ_base ▸ hΦ_strict_raw).comp (p₀, x₀) cCLM.hasStrictFDerivAt
  have hspatial_var : ∀ t : Icc a b, ∀ v : E,
      fderiv ℝ (fun x ↦ Φ (p₀, x) t) x₀ v = TauCeti.linearPropagator M₀ t t₀ v := by
    intro t v
    have hfx : HasFDerivAt (fun x : E ↦ Φ (p₀, x))
        (((fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)).inverse ∘L
          (ContinuousLinearMap.snd ℝ P C(Icc a b, E) -
            fderiv ℝ R z₀ ∘L ContinuousLinearMap.inl ℝ P C(Icc a b, E) ∘L
              ContinuousLinearMap.fst ℝ P C(Icc a b, E))).comp
          (cCLM.comp (ContinuousLinearMap.inr ℝ P E))) x₀ :=
      hΦ_fderiv.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right p₀ x₀)
    let w_path : C(Icc a b, E) := fderiv ℝ (fun x : E ↦ Φ (p₀, x)) x₀ v
    have hw_path_eq : ∀ s : Icc a b, fderiv ℝ (fun x : E ↦ Φ (p₀, x) s) x₀ v = w_path s := by
      intro s
      have hcomp := (ContinuousMap.evalCLM (R := ℝ) s).hasFDerivAt.comp x₀ hfx
      have hfd : fderiv ℝ (fun x : E ↦ Φ (p₀, x) s) x₀ =
          (ContinuousMap.evalCLM (R := ℝ) s).comp (fderiv ℝ (fun x : E ↦ Φ (p₀, x)) x₀) := by
        rw [hfx.fderiv]
        exact hcomp.fderiv
      rw [hfd]
      rfl
    have hL_w : (fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)) w_path =
        ContinuousMap.const (Icc a b) v := by
      have h1 := hfx.fderiv
      dsimp only [w_path]
      rw [h1]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_fst', cCLM, ContinuousLinearMap.prod_apply,
        map_zero, sub_zero]
      exact (hinv.inverse_apply_eq.mp rfl).symm
    have h_int_w : ∀ s : Icc a b,
        w_path s = v + ∫ r in t₀..(s : ℝ), M₀ r (w_path (projIcc a b hab r)) := by
      intro s
      have hpt := congrArg (fun g : C(Icc a b, E) ↦ g s) hL_w
      rw [hpartial_eq] at hpt
      change w_path s -
          picardVolterraOp ht₀ (ContinuousMap.applyContinuousLinearMap A_E w_path) s = v at hpt
      rw [picardVolterraOp_apply] at hpt
      have hcongr : ∫ r in t₀..(s : ℝ),
          (ContinuousMap.applyContinuousLinearMap A_E w_path) (projIcc a b hab r) =
          ∫ r in t₀..(s : ℝ), M₀ r (w_path (projIcc a b hab r)) :=
        intervalIntegral.integral_congr fun r _ ↦ by
          rw [ContinuousMap.applyContinuousLinearMap_apply, hM₀_eq r]
      rw [hcongr] at hpt
      exact eq_add_of_sub_eq hpt
    let w : ℝ → E := fun s ↦ w_path (projIcc a b hab s)
    have hw_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ v + ∫ u in t₀..r, M₀ u (w u)) (M₀ s (w s)) s :=
      fun s ↦ by
        have hc : Continuous fun u : ℝ ↦ M₀ u (w u) :=
          hM₀_cont.clm_apply (w_path.continuous.comp (continuous_projIcc (h := hab)))
        exact (hc.integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add v
    have hw_eq_int : EqOn w (fun r ↦ v + ∫ u in t₀..r, M₀ u (w u)) (Icc a b) := fun s hs ↦ by
      dsimp only [w]
      rw [projIcc_of_mem hab hs]
      exact h_int_w ⟨s, hs⟩
    have hw_deriv_Ioo : ∀ s ∈ Ioo a b, HasDerivAt w (M₀ s (w s)) s := fun s hs ↦
      (hw_deriv s).congr_of_eventuallyEq (hw_eq_int.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))
    have hprop_cont : ContinuousOn (fun s ↦ TauCeti.linearPropagator M₀ s t₀ v) (Icc a b) :=
      (((TauCeti.continuous_linearPropagator hM₀_cont).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const).continuousOn
    have hprop_deriv : ∀ s ∈ Ioo a b,
        HasDerivAt (fun r ↦ TauCeti.linearPropagator M₀ r t₀ v)
          (M₀ s (TauCeti.linearPropagator M₀ s t₀ v)) s := fun s _ ↦
      TauCeti.hasDerivAt_linearPropagator_apply hM₀_cont t₀ v s
    have hw_sub : ∀ s ∈ Icc a b,
        ‖w s - TauCeti.linearPropagator M₀ s t₀ v‖ ≤
          gronwallBound 0 ‖A_E‖ 0 |s - t₀| := fun s hs ↦ by
      have hsub : Icc (min t₀ s) (max t₀ s) ⊆ Icc a b := fun r hr ↦
        ⟨(le_min ht₀.1 hs.1).trans hr.1, hr.2.trans (max_le ht₀.2 hs.2)⟩
      exact TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun r ↦ w r - TauCeti.linearPropagator M₀ r t₀ v)
        (f' := fun r ↦ M₀ r (w r - TauCeti.linearPropagator M₀ r t₀ v))
        (a := min t₀ s) (b := max t₀ s) (t₀ := t₀) (δ := 0) (K := ‖A_E‖) (ε := 0)
        ⟨min_le_left _ _, le_max_left _ _⟩
        ((w_path.continuous.comp (continuous_projIcc (h := hab))).continuousOn.mono hsub |>.sub
          (hprop_cont.mono hsub))
        (fun r hr ↦ by
          have hr_Ioo : r ∈ Ioo a b :=
            ⟨lt_of_le_of_lt (le_min ht₀.1 hs.1) hr.1,
              lt_of_lt_of_le hr.2 (max_le ht₀.2 hs.2)⟩
          have hd := (hw_deriv_Ioo r hr_Ioo).sub (hprop_deriv r hr_Ioo)
          refine hd.congr_deriv ?_
          rw [map_sub])
        (by
          have h0 : w t₀ = v := by
            have := hw_eq_int ht₀
            simpa only [intervalIntegral.integral_same, add_zero] using this
          simp [h0, TauCeti.linearPropagator_self hM₀_cont t₀])
        (fun r _ ↦ by
          rw [add_zero, hM₀_eq r]
          exact ((A_E _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A_E _) (norm_nonneg _)))
        s ⟨min_le_right _ _, le_max_right _ _⟩
    have ht_eq := hw_sub t.val t.property
    rw [gronwallBound_ε0_δ0] at ht_eq
    have hw_t : w t.val = TauCeti.linearPropagator M₀ t.val t₀ v :=
      sub_eq_zero.mp (norm_le_zero_iff.mp ht_eq)
    rw [hw_path_eq t]
    simpa [w, projIcc_of_mem hab t.property] using hw_t
  have hparam_var : ∀ t : Icc a b, ∀ u : P,
      fderiv ℝ (fun p ↦ Φ (p, x₀) t) p₀ u =
        ∫ s in t₀..(t : ℝ), TauCeti.linearPropagator M₀ t s (B₀ s u) := by
    intro t u
    have hfp : HasFDerivAt (fun p : P ↦ Φ (p, x₀))
        ((((fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)).inverse ∘L
          (ContinuousLinearMap.snd ℝ P C(Icc a b, E) -
            fderiv ℝ R z₀ ∘L ContinuousLinearMap.inl ℝ P C(Icc a b, E) ∘L
              ContinuousLinearMap.fst ℝ P C(Icc a b, E))).comp cCLM).comp
          (ContinuousLinearMap.inl ℝ P E)) p₀ := by
      have h1 := hΦ_fderiv.hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) p₀ x₀)
      exact h1.congr_fderiv (ContinuousLinearMap.comp_assoc _ _ _)
    let y_path : C(Icc a b, E) := fderiv ℝ (fun p : P ↦ Φ (p, x₀)) p₀ u
    have hy_path_eq : ∀ s : Icc a b, fderiv ℝ (fun p : P ↦ Φ (p, x₀) s) p₀ u = y_path s := by
      intro s
      have hcomp := (ContinuousMap.evalCLM (R := ℝ) s).hasFDerivAt.comp p₀ hfp
      have hfd : fderiv ℝ (fun p : P ↦ Φ (p, x₀) s) p₀ =
          (ContinuousMap.evalCLM (R := ℝ) s).comp (fderiv ℝ (fun p : P ↦ Φ (p, x₀)) p₀) := by
        rw [hfp.fderiv]
        exact hcomp.fderiv
      rw [hfd]
      rfl
    have hL_y : (fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)) y_path =
        -(fderiv ℝ R z₀ ∘L ContinuousLinearMap.inl ℝ P C(Icc a b, E)) u := by
      have h1 := hfp.fderiv
      dsimp only [y_path]
      rw [h1]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, cCLM,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', map_zero]
      have hsub : (0 - (fderiv ℝ R z₀) (u, (0 : C(Icc a b, E)))) =
          -(fderiv ℝ R z₀) (u, (0 : C(Icc a b, E))) := zero_sub _
      change (fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E))
        ((fderiv ℝ R z₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc a b, E)).inverse
          (0 - (fderiv ℝ R z₀) (u, (0 : C(Icc a b, E))))) =
        -((fderiv ℝ R z₀) (u, (0 : C(Icc a b, E))))
      rw [(hinv.inverse_apply_eq.mp rfl).symm, hsub]
    have h_int_y : ∀ s : Icc a b,
        y_path s = ∫ r in t₀..(s : ℝ),
          (M₀ r (y_path (projIcc a b hab r)) + B₀ r u) := by
      intro s
      have hpt := congrArg (fun g : C(Icc a b, E) ↦ g s) hL_y
      rw [hpartial_eq, hfderiv_eq] at hpt
      change y_path s -
          picardVolterraOp ht₀ (ContinuousMap.applyContinuousLinearMap A_E y_path) s =
        -(0 - picardVolterraOp ht₀
          (ContinuousMap.applyContinuousLinearMap A_lin (emb (u, 0))) s) at hpt
      rw [picardVolterraOp_apply, picardVolterraOp_apply, zero_sub, neg_neg] at hpt
      have hcongr1 : ∫ r in t₀..(s : ℝ),
          (ContinuousMap.applyContinuousLinearMap A_E y_path) (projIcc a b hab r) =
          ∫ r in t₀..(s : ℝ), M₀ r (y_path (projIcc a b hab r)) :=
        intervalIntegral.integral_congr fun r _ ↦ by
          rw [ContinuousMap.applyContinuousLinearMap_apply, hM₀_eq r]
      have hcongr2 : ∫ r in t₀..(s : ℝ),
          (ContinuousMap.applyContinuousLinearMap A_lin (emb (u, 0))) (projIcc a b hab r) =
          ∫ r in t₀..(s : ℝ), B₀ r u :=
        intervalIntegral.integral_congr fun r _ ↦ by
          rw [ContinuousMap.applyContinuousLinearMap_apply, hemb_apply, hB₀_eq r]
          rfl
      rw [hcongr1, hcongr2] at hpt
      have hsum_int : (∫ r in t₀..(s : ℝ), M₀ r (y_path (projIcc a b hab r))) +
          ∫ r in t₀..(s : ℝ), B₀ r u =
          ∫ r in t₀..(s : ℝ), (M₀ r (y_path (projIcc a b hab r)) + B₀ r u) := by
        have hint1 : IntervalIntegrable (fun r ↦ M₀ r (y_path (projIcc a b hab r)))
            MeasureTheory.volume t₀ s :=
          (hM₀_cont.clm_apply (y_path.continuous.comp
            (continuous_projIcc (h := hab)))).intervalIntegrable _ _
        have hint2 : IntervalIntegrable (fun r ↦ B₀ r u) MeasureTheory.volume t₀ s :=
          (hB₀_cont.clm_apply continuous_const).intervalIntegrable _ _
        exact (intervalIntegral.integral_add hint1 hint2).symm
      rw [← hsum_int]
      exact eq_add_of_sub_eq' hpt
    let y : ℝ → E := fun s ↦ y_path (projIcc a b hab s)
    let rhs : ℝ → E := fun s ↦ B₀ s u
    have hrhs_cont : Continuous rhs := hB₀_cont.clm_apply continuous_const
    have hy_deriv : ∀ s : ℝ,
        HasDerivAt (fun r ↦ ∫ r' in t₀..r, (M₀ r' (y r') + rhs r')) (M₀ s (y s) + rhs s) s :=
      fun s ↦
        (((hM₀_cont.clm_apply (y_path.continuous.comp (continuous_projIcc (h := hab)))).add
          hrhs_cont).integral_hasStrictDerivAt t₀ s).hasDerivAt
    have hy_eq_int : EqOn y (fun r ↦ ∫ r' in t₀..r, (M₀ r' (y r') + rhs r')) (Icc a b) :=
      fun s hs ↦ by
        dsimp only [y]
        rw [projIcc_of_mem hab hs]
        exact h_int_y ⟨s, hs⟩
    have hy_deriv_Ioo : ∀ s ∈ Ioo a b, HasDerivAt y (M₀ s (y s) + rhs s) s := fun s hs ↦
      (hy_deriv s).congr_of_eventuallyEq (hy_eq_int.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))
    let z : ℝ → E := fun s ↦ ∫ r in t₀..s, TauCeti.linearPropagator M₀ s r (rhs r)
    have hz_deriv : ∀ s : ℝ, HasDerivAt z (M₀ s (z s) + rhs s) s := fun s ↦ by
      simpa only [map_zero, zero_add] using
        TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM₀_cont hrhs_cont t₀ (0 : E) s
    have hz_cont : ContinuousOn z (Icc a b) :=
      (continuous_iff_continuousAt.mpr fun s ↦ (hz_deriv s).continuousAt).continuousOn
    have hy_sub : ∀ s ∈ Icc a b, ‖y s - z s‖ ≤ gronwallBound 0 ‖A_E‖ 0 |s - t₀| := fun s hs ↦ by
      have hsub : Icc (min t₀ s) (max t₀ s) ⊆ Icc a b := fun r hr ↦
        ⟨(le_min ht₀.1 hs.1).trans hr.1, hr.2.trans (max_le ht₀.2 hs.2)⟩
      exact TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun r ↦ y r - z r)
        (f' := fun r ↦ M₀ r (y r - z r))
        (a := min t₀ s) (b := max t₀ s) (t₀ := t₀) (δ := 0) (K := ‖A_E‖) (ε := 0)
        ⟨min_le_left _ _, le_max_left _ _⟩
        ((y_path.continuous.comp (continuous_projIcc (h := hab))).continuousOn.mono hsub |>.sub
          (hz_cont.mono hsub))
        (fun r hr ↦ by
          have hr_Ioo : r ∈ Ioo a b :=
            ⟨lt_of_le_of_lt (le_min ht₀.1 hs.1) hr.1,
              lt_of_lt_of_le hr.2 (max_le ht₀.2 hs.2)⟩
          have hd := (hy_deriv_Ioo r hr_Ioo).sub (hz_deriv r)
          refine hd.congr_deriv ?_
          rw [map_sub]; abel)
        (by
          have h0 : y t₀ = 0 := by
            have := hy_eq_int ht₀
            simpa only [intervalIntegral.integral_same] using this
          simp [h0, z])
        (fun r _ ↦ by
          rw [add_zero, hM₀_eq r]
          exact ((A_E _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A_E _) (norm_nonneg _)))
        s ⟨min_le_right _ _, le_max_right _ _⟩
    have ht_eq := hy_sub t.val t.property
    rw [gronwallBound_ε0_δ0] at ht_eq
    have hy_t : y t.val = z t.val := sub_eq_zero.mp (norm_le_zero_iff.mp ht_eq)
    rw [hy_path_eq t]
    simpa [y, z, rhs, projIcc_of_mem hab t.property] using hy_t
  exact ⟨W, hW_open, hp₀_W, Φ, hΦ_an, hΦ_eq_γ₀, hΦ_U, hΦ_int, hΦ_deriv, hΦ_uniq,
    hΦ_eval_an, hspatial_var, hparam_var⟩

end AnalyticNonautPicard

end ODE

