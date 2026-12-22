module

public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Interior Continuous Convergence, Dense Pointwise Criteria, and Subgradient Boundedness

On a finite-dimensional real normed space `E`, extended-real functionals with convex real epigraphs
upgrade Γ-convergence (`TauCeti.TendstoGamma`) on the interior of the limit effective domain
`interior {x : E | f x < ⊤}` to eventual local finiteness, uniform boundedness, and uniform
Lipschitz continuity on balls, continuous convergence along arbitrary sequences `u n → x₀`, uniform
convergence on compact subsets of `interior {x : E | f x < ⊤}`, and norm boundedness of dual and
Hilbert primal subgradients. Conversely, for finite convex functions on `E`, pointwise convergence
on any dense subset upgrades to continuous convergence, uniform convergence on compact sets, and
Γ-convergence. A sharpness counterexample on `ℝ` shows that interiority `x₀ ∈ interior (dom f)`
cannot be weakened to membership `x₀ ∈ dom f`.

## Main declarations

- `TauCeti.TendstoGamma.exists_lipschitzOnWith_ball_of_mem_interior`: eventual local finiteness,
  uniform bound, and uniform Lipschitz constant on a ball around `x₀ ∈ interior {x | f x < ⊤}`.
- `TauCeti.TendstoGamma.tendsto_toReal_of_mem_interior`,
  `TauCeti.TendstoGamma.tendsto_apply_of_mem_interior`,
  `TauCeti.TendstoGamma.tendsto_toReal_of_ne_top`, `TauCeti.TendstoGamma.tendsto_apply_of_ne_top`,
  `TauCeti.TendstoGamma.tendstoUniformlyOn_of_isCompact_subset_interior`: continuous convergence
  and compact uniform convergence on `interior {x | f x < ⊤}`.
- `TauCeti.TendstoGamma.exists_eventually_norm_subdifferential_le_of_mem_interior`,
  `TauCeti.TendstoGamma.isBounded_range_subdifferential_of_mem_interior`,
  `TauCeti.TendstoGamma.exists_eventually_norm_innerLimitingSubdiff_le_of_mem_interior`,
  `TauCeti.TendstoGamma.isBounded_range_innerLimitingSubdiff_of_mem_interior`,
  `TauCeti.TendstoGamma.isBounded_range_innerSubdifferential_of_mem_interior`: dual and Hilbert
  primal subgradient norm boundedness along sequences converging to an interior domain point.
- `VariationalAnalysis.exists_lipschitzOnWith_ball_of_convexOn_of_dense`,
  `VariationalAnalysis.tendsto_apply_of_convexOn_of_dense`,
  `VariationalAnalysis.tendsto_pointwise_of_convexOn_of_dense`,
  `VariationalAnalysis.tendstoGamma_coe_of_convexOn_of_dense`,
  `VariationalAnalysis.tendstoUniformlyOn_of_convexOn_of_dense`: dense pointwise criteria for
  finite convex functions.
- `VariationalAnalysis.exists_boundary_not_tendsto_apply_real_witness`: boundary sharpness witness
  on `ℝ`.

## References

* Johannes O. Royset, *Consistent approximations in composite optimization*, arXiv:2201.05250
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Metric Set TauCeti Topology
open scoped NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Simplex Perturbation and Convex Difference-Quotient Helpers -/

private lemma exists_coord_perturbation_of_invertible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} (hd : 0 < d)
    (Ψ : E →L[ℝ] (Fin d → ℝ)) (Φ : (Fin d → ℝ) →L[ℝ] E) (hΨΦ : ∀ c, Ψ (Φ c) = c)
    (hΦΨ : ∀ v, Φ (Ψ v) = v) (x₀ q₀ : E) (q : Fin d → E)
    (hΦ_q : ∀ c, Φ c = ∑ i : Fin d, c i • (q i - q₀)) (c₀ : Fin d → ℝ)
    (hΨ_c₀ : Ψ (x₀ - q₀) = c₀) {δc : ℝ} (hδc : 0 < δc) :
    ∃ (η r₁ : ℝ), 0 < η ∧ 0 < r₁ ∧ ∀ (z₀ : E) (z : Fin d → E) (y : E),
      dist z₀ q₀ < η → (∀ i, dist (z i) (q i) < η) → dist y x₀ < r₁ →
      ∃ cy : Fin d → ℝ, (∑ i : Fin d, cy i • (z i - z₀)) = y - z₀ ∧ ‖cy - c₀‖ < δc := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  let K : ℝ := ‖Ψ‖ + 1
  have hK_pos : 0 < K := by positivity
  have hΨ_le : ‖Ψ‖ ≤ K := by simp [K]
  let D₀ : ℝ := ‖x₀ - q₀‖ + 2
  have hD₀_pos : 0 < D₀ := by positivity
  let r₁ : ℝ := min 1 (δc / (4 * K))
  let η : ℝ := min 1 (min (1 / (8 * (d : ℝ) * K))
    (min (δc / (8 * K)) (δc / (8 * (d : ℝ) * K ^ 2 * D₀))))
  refine ⟨η, r₁, lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
    (by positivity))), lt_min zero_lt_one (by positivity), fun z₀ z y hz₀ hz hy ↦ ?_⟩
  let A : (Fin d → ℝ) →L[ℝ] E := ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (z i - z₀)
  have hA_apply : ∀ c : Fin d → ℝ, A c = ∑ i : Fin d, c i • (z i - z₀) := fun c ↦ by simp [A]
  let B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.id ℝ (Fin d → ℝ) - Ψ.comp A
  have hB_norm : ‖B‖ ≤ 2 * (d : ℝ) * K * η := by
    refine B.opNorm_le_bound (by positivity) fun c ↦ ?_
    have hBc : B c = ∑ i : Fin d, c i • Ψ ((q i - q₀) - (z i - z₀)) := by
      rw [show B c = Ψ (Φ c - A c) by simp [B, hΨΦ c, map_sub], hΦ_q, hA_apply,
        ← Finset.sum_sub_distrib, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub, map_smul]
    rw [hBc]
    calc ‖∑ i : Fin d, c i • Ψ ((q i - q₀) - (z i - z₀))‖
        ≤ ∑ i : Fin d, ‖c i • Ψ ((q i - q₀) - (z i - z₀))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, (2 * K * η) * ‖c‖ := Finset.sum_le_sum fun i _ ↦ by
        have hdiff : ‖(q i - q₀) - (z i - z₀)‖ ≤ 2 * η := by
          have h1 : ‖z i - q i‖ < η := by simpa [dist_eq_norm] using hz i
          have h2 : ‖z₀ - q₀‖ < η := by simpa [dist_eq_norm] using hz₀
          rw [show (q i - q₀) - (z i - z₀) = (z₀ - q₀) - (z i - q i) by abel]
          linarith [norm_sub_le (z₀ - q₀) (z i - q i)]
        rw [norm_smul, Real.norm_eq_abs, show (2 * K * η) * ‖c‖ = ‖c‖ * (K * (2 * η)) by ring]
        exact mul_le_mul (norm_le_pi_norm c i)
          ((Ψ.le_opNorm _).trans (mul_le_mul hΨ_le hdiff (norm_nonneg _) hK_pos.le))
          (norm_nonneg _) (norm_nonneg _)
      _ = (2 * (d : ℝ) * K * η) * ‖c‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le2 : η ≤ 1 / (8 * (d : ℝ) * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le3 : η ≤ δc / (8 * K) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_le4 : η ≤ δc / (8 * (d : ℝ) * K ^ 2 * D₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
  have hr₁_le2 : r₁ ≤ δc / (4 * K) := min_le_right _ _
  have hB_half : ‖B‖ ≤ 1 / 2 := by
    have h1 : 2 * (d : ℝ) * K * η ≤ 2 * (d : ℝ) * K * (1 / (8 * (d : ℝ) * K)) := by gcongr
    have h2 : 2 * (d : ℝ) * K * (1 / (8 * (d : ℝ) * K)) = 1 / 4 := by field_simp; ring
    linarith
  have hB_lt_one : ‖B‖ < 1 := by linarith
  let u := Units.oneSub B hB_lt_one
  let cy : Fin d → ℝ := (↑u⁻¹ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Ψ (y - z₀))
  have hu_cy : (1 - B) cy = Ψ (y - z₀) := by
    have hval : (↑u : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = 1 - B := Units.val_oneSub B hB_lt_one
    calc (1 - B) cy = (↑u : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
            ((↑u⁻¹ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (Ψ (y - z₀))) := by rw [hval]
      _ = ((↑(u * u⁻¹) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) (Ψ (y - z₀)) := rfl
      _ = Ψ (y - z₀) := by simp
  have hA_cy : A cy = y - z₀ := by
    have hid : (1 - B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = Ψ.comp A := by
      change ContinuousLinearMap.id ℝ (Fin d → ℝ) -
        (ContinuousLinearMap.id ℝ (Fin d → ℝ) - Ψ.comp A) = Ψ.comp A; abel
    simpa [hΦΨ] using congrArg Φ (show Ψ (A cy) = Ψ (y - z₀) by simpa [hid] using hu_cy)
  have hcy_eq : cy = Ψ (y - z₀) + B cy := eq_add_of_sub_eq (by simpa [sub_apply] using hu_cy)
  have hy' : ‖y - x₀‖ < r₁ := by simpa [dist_eq_norm] using hy
  have hz₀' : ‖z₀ - q₀‖ < η := by simpa [dist_eq_norm] using hz₀
  have hyz₀_norm : ‖y - z₀‖ ≤ D₀ := by
    rw [show y - z₀ = (y - x₀) + (x₀ - q₀) - (z₀ - q₀) by abel]; dsimp only [D₀]
    linarith [norm_sub_le ((y - x₀) + (x₀ - q₀)) (z₀ - q₀), norm_add_le (y - x₀) (x₀ - q₀)]
  have hcy_norm : ‖cy‖ ≤ 2 * K * D₀ := by
    have h1 := (congrArg norm hcy_eq).trans_le (norm_add_le _ _)
    have h2 := (Ψ.le_opNorm (y - z₀)).trans (mul_le_mul hΨ_le hyz₀_norm (norm_nonneg _) hK_pos.le)
    have h3 := (B.le_opNorm cy).trans (mul_le_mul_of_nonneg_right hB_half (norm_nonneg _))
    linarith
  refine ⟨cy, by rw [← hA_apply, hA_cy], ?_⟩
  have hdiff_eq : cy - c₀ = Ψ ((y - x₀) - (z₀ - q₀)) + B cy := by
    have hlin : Ψ (y - z₀) - c₀ = Ψ ((y - x₀) - (z₀ - q₀)) := by
      rw [← hΨ_c₀, ← map_sub]; congr 1; abel
    calc cy - c₀ = (Ψ (y - z₀) + B cy) - c₀ := congrArg (· - c₀) hcy_eq
      _ = (Ψ (y - z₀) - c₀) + B cy := by abel
      _ = Ψ ((y - x₀) - (z₀ - q₀)) + B cy := by rw [hlin]
  rw [hdiff_eq]
  have hterm1 : ‖Ψ ((y - x₀) - (z₀ - q₀))‖ < δc / 2 := calc
    ‖Ψ ((y - x₀) - (z₀ - q₀))‖ ≤ K * ‖(y - x₀) - (z₀ - q₀)‖ :=
      (Ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΨ_le (norm_nonneg _))
    _ < K * (r₁ + η) := mul_lt_mul_of_pos_left ((norm_sub_le _ _).trans_lt (add_lt_add hy' hz₀'))
      hK_pos
    _ ≤ K * (δc / (4 * K) + δc / (8 * K)) := by gcongr
    _ = 3 * δc / 8 := by field_simp; ring
    _ < δc / 2 := by linarith
  have hterm2 : ‖B cy‖ ≤ δc / 2 := calc
    ‖B cy‖ ≤ ‖B‖ * ‖cy‖ := B.le_opNorm _
    _ ≤ (2 * (d : ℝ) * K * η) * (2 * K * D₀) :=
      mul_le_mul hB_norm hcy_norm (norm_nonneg _) (by positivity)
    _ = (4 * (d : ℝ) * K ^ 2 * D₀) * η := by ring
    _ ≤ (4 * (d : ℝ) * K ^ 2 * D₀) * (δc / (8 * (d : ℝ) * K ^ 2 * D₀)) := by gcongr
    _ = δc / 2 := by field_simp; ring
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma exists_simplex_weights_of_pos_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    let d := Module.finrank ℝ E
    let b := Module.finBasis ℝ E
    let q₀ := x₀ - R • ∑ i : Fin d, b i
    let q : Fin d → E := fun i ↦ q₀ + (((d : ℝ) + 1) * R) • b i
    ∃ (η r₁ : ℝ), 0 < η ∧ 0 < r₁ ∧ ∀ (z₀ : E) (z : Fin d → E) (y : E),
      dist z₀ q₀ < η → (∀ i, dist (z i) (q i) < η) → dist y x₀ < r₁ →
      ∃ (w₀ : ℝ) (w : Fin d → ℝ), 0 ≤ w₀ ∧ (∀ i, 0 ≤ w i) ∧
        w₀ + ∑ i : Fin d, w i = 1 ∧ w₀ • z₀ + ∑ i : Fin d, w i • z i = y := by
  intro d b q₀ q
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let s : ℝ := ((d : ℝ) + 1) * R
  have hs_pos : 0 < s := mul_pos hd1_pos hR
  let e : E ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  let Ψ : E →L[ℝ] (Fin d → ℝ) := s⁻¹ • (e : E →L[ℝ] (Fin d → ℝ))
  let Φ : (Fin d → ℝ) →L[ℝ] E := s • (e.symm : (Fin d → ℝ) →L[ℝ] E)
  have hΨΦ : ∀ c : Fin d → ℝ, Ψ (Φ c) = c := fun c ↦ by
    simpa [Ψ, Φ, smul_smul] using
      show (s * s⁻¹) • c = c by rw [mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hΦΨ : ∀ v : E, Φ (Ψ v) = v := fun v ↦ by
    simpa [Ψ, Φ, smul_smul] using
      show (s⁻¹ * s) • v = v by rw [inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hΦ_q : ∀ c : Fin d → ℝ, Φ c = ∑ i : Fin d, c i • (q i - q₀) := fun c ↦ by
    have he : e.symm c = ∑ i : Fin d, c i • b i := b.equivFun_symm_apply c
    simp only [Φ, smul_apply, ContinuousLinearEquiv.coe_coe, he, Finset.smul_sum, q,
      add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm s (c i) (b i)
  let c₀ : Fin d → ℝ := fun _ ↦ ((d : ℝ) + 1)⁻¹
  have hΨ_c₀ : Ψ (x₀ - q₀) = c₀ := by
    have hΦ_c₀ : Φ c₀ = x₀ - q₀ := by
      rw [hΦ_q]; simp only [c₀, q, add_sub_cancel_left]
      have hsum : ∑ i : Fin d, ((d : ℝ) + 1)⁻¹ • (((d : ℝ) + 1) * R) • b i = ∑ i : Fin d, R • b i :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [smul_smul, inv_mul_cancel_left₀ hd1_pos.ne']
      rw [hsum, ← Finset.smul_sum]; simp [q₀]
    rw [← hΦ_c₀, hΨΦ]
  let δc : ℝ := (4 * (d : ℝ) * ((d : ℝ) + 1))⁻¹
  obtain ⟨η, r₁, hη, hr₁, hpert⟩ := exists_coord_perturbation_of_invertible hd Ψ Φ hΨΦ hΦΨ
    x₀ q₀ q hΦ_q c₀ hΨ_c₀ (by positivity : 0 < δc)
  refine ⟨η, r₁, hη, hr₁, fun z₀ z y hz₀ hz hy ↦ ?_⟩
  obtain ⟨cy, hsum_cy, hcy_dist⟩ := hpert z₀ z y hz₀ hz hy
  have hcoord_abs : ∀ i : Fin d, |cy i - ((d : ℝ) + 1)⁻¹| < δc := fun i ↦
    (norm_le_pi_norm (cy - c₀) i).trans_lt hcy_dist
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hδc_le_inv : δc ≤ (4 * ((d : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  refine ⟨1 - ∑ i : Fin d, cy i, cy, ?_, fun i ↦ ?_, by ring, ?_⟩
  · have hsum_le : ∑ i : Fin d, cy i ≤ ∑ _i : Fin d, (((d : ℝ) + 1)⁻¹ + δc) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [(abs_lt.1 (hcoord_abs i)).2]
    have hsum_val : (∑ _i : Fin d, (((d : ℝ) + 1)⁻¹ + δc)) ≤ 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprod : (d : ℝ) * δc = (4 * ((d : ℝ) + 1))⁻¹ := by dsimp only [δc]; field_simp
      rw [mul_add, hprod, ← div_eq_mul_inv, ← one_div]
      have hfrac : ((d : ℝ) + 1 / 4) / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one hd1_pos]; linarith
      have heq : (d : ℝ) / ((d : ℝ) + 1) + 1 / (4 * ((d : ℝ) + 1)) =
          ((d : ℝ) + 1 / 4) / ((d : ℝ) + 1) := by field_simp
      linarith
    linarith
  · have hlow := (abs_lt.1 (hcoord_abs i)).1
    have hpos_inv : 0 < ((d : ℝ) + 1)⁻¹ - (4 * ((d : ℝ) + 1))⁻¹ := by
      rw [show ((d : ℝ) + 1)⁻¹ - (4 * ((d : ℝ) + 1))⁻¹ = 3 / (4 * ((d : ℝ) + 1)) by
        field_simp; ring]
      positivity
    linarith
  · have hsum_sub : (∑ i : Fin d, cy i • z i) - ∑ i : Fin d, cy i • z₀ = y - z₀ := by
      simpa [smul_sub, Finset.sum_sub_distrib] using hsum_cy
    rw [sub_smul, one_smul, Finset.sum_smul,
      show z₀ - ∑ i : Fin d, cy i • z₀ + ∑ i : Fin d, cy i • z i =
        z₀ + ((∑ i : Fin d, cy i • z i) - ∑ i : Fin d, cy i • z₀) by abel,
      hsum_sub, add_sub_cancel]

private lemma le_coe_of_convex_epigraph_simplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → EReal} {d : ℕ} (hg_conv : Convex ℝ {pt : E × ℝ | g pt.1 ≤ (pt.2 : EReal)})
    {z₀ y : E} {z : Fin d → E} {M₁ w₀ : ℝ} {w : Fin d → ℝ}
    (hz₀ : g z₀ ≤ (M₁ : EReal)) (hz : ∀ i, g (z i) ≤ (M₁ : EReal)) (hw₀ : 0 ≤ w₀)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : w₀ + ∑ i : Fin d, w i = 1)
    (hy : w₀ • z₀ + ∑ i : Fin d, w i • z i = y) : g y ≤ (M₁ : EReal) := by
  let p : Option (Fin d) → E × ℝ := fun j ↦ (Option.elim j z₀ z, M₁)
  let wt : Option (Fin d) → ℝ := fun j ↦ Option.elim j w₀ w
  have hwt_nn : ∀ j ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ wt j := by
    rintro (_ | i) _ <;> [exact hw₀; exact hw i]
  have hwt_sum : ∑ j ∈ (Finset.univ : Finset (Option (Fin d))), wt j = 1 := by
    simpa [wt] using hw_sum
  have hp_mem : ∀ j ∈ (Finset.univ : Finset (Option (Fin d))),
      p j ∈ {pt : E × ℝ | g pt.1 ≤ (pt.2 : EReal)} := by
    rintro (_ | i) _ <;> [exact hz₀; exact hz i]
  have hmem := hg_conv.sum_mem hwt_nn hwt_sum hp_mem
  have hsum_eq : (∑ j ∈ (Finset.univ : Finset (Option (Fin d))), wt j • p j) = (y, M₁) := by
    ext
    · rw [Prod.fst_sum]; simpa [wt, p] using hy
    · rw [Prod.snd_sum]; simp [p, ← Finset.sum_mul, hwt_sum]
  rwa [hsum_eq] at hmem

private lemma abs_toReal_le_and_lipschitzOnWith_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → EReal} (hg_bot : ∀ x, g x ≠ ⊥)
    (hg_conv : Convex ℝ {pt : E × ℝ | g pt.1 ≤ (pt.2 : EReal)}) {x₀ p : E} {r₁ M₁ m₀ : ℝ}
    (hr₁ : 0 < r₁) (hupper : ∀ y ∈ ball x₀ r₁, g y ≤ (M₁ : EReal))
    (hp_ball : p ∈ ball x₀ (r₁ / 4)) (hlower : (m₀ : EReal) ≤ g p) :
    let M := max (max |M₁| |2 * m₀ - M₁|) 0
    (∀ y ∈ ball x₀ (r₁ / 4), g y ≠ ⊤ ∧ |(g y).toReal| ≤ M) ∧
      LipschitzOnWith (2 * M / (r₁ / 4)).toNNReal (fun y ↦ (g y).toReal) (ball x₀ (r₁ / 4)) := by
  intro M
  have hfin_r₁ : ∀ y ∈ ball x₀ r₁, g y ≠ ⊤ ∧ (g y).toReal ≤ M₁ := fun y hy ↦
    ⟨ne_top_of_le_ne_top (EReal.coe_ne_top M₁) (hupper y hy), by
      simpa only [EReal.toReal_coe] using
        EReal.toReal_le_toReal (hupper y hy) (hg_bot y) (EReal.coe_ne_top M₁)⟩
  have hconv_toReal : ConvexOn ℝ {x | g x ≠ ⊤} (fun x ↦ (g x).toReal) :=
    convexOn_toReal hg_conv hg_bot
  have hp_r₁ : p ∈ ball x₀ r₁ := ball_subset_ball (by linarith) hp_ball
  have hp_m₀ : m₀ ≤ (g p).toReal := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal hlower (EReal.coe_ne_bot m₀) (hfin_r₁ p hp_r₁).1
  have habs_half : ∀ y ∈ ball x₀ (r₁ / 2), g y ≠ ⊤ ∧ |(g y).toReal| ≤ M := fun y hy ↦ by
    have hy_r₁ : y ∈ ball x₀ r₁ := ball_subset_ball (by linarith) hy
    let y' : E := (2 : ℝ) • p - y
    have hy'_r₁ : y' ∈ ball x₀ r₁ := by
      have hp_norm : ‖p - x₀‖ < r₁ / 4 := by simpa [mem_ball, dist_eq_norm] using hp_ball
      have hy_norm : ‖y - x₀‖ < r₁ / 2 := by simpa [mem_ball, dist_eq_norm] using hy
      rw [mem_ball, dist_eq_norm,
        show y' - x₀ = (2 : ℝ) • (p - x₀) - (y - x₀) by dsimp [y']; module]
      have h2 : ‖(2 : ℝ) • (p - x₀)‖ = 2 * ‖p - x₀‖ := by simp [norm_smul]
      linarith [norm_sub_le ((2 : ℝ) • (p - x₀)) (y - x₀)]
    have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' = p := by dsimp [y']; module
    have hmid_le := hconv_toReal.2 (hfin_r₁ y hy_r₁).1 (hfin_r₁ y' hy'_r₁).1
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by ring)
    rw [hmid] at hmid_le; simp only [smul_eq_mul] at hmid_le
    refine ⟨(hfin_r₁ y hy_r₁).1, abs_le.2 ⟨?_, ?_⟩⟩
    · have h1 : -M ≤ -|2 * m₀ - M₁| := neg_le_neg ((le_max_right _ _).trans (le_max_left _ _))
      linarith [hp_m₀, (hfin_r₁ y' hy'_r₁).2, neg_abs_le (2 * m₀ - M₁)]
    · exact (hfin_r₁ y hy_r₁).2.trans
        ((le_abs_self M₁).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hlip := (hconv_toReal.subset (fun y hy ↦ (habs_half y hy).1)
    (convex_ball x₀ (r₁ / 2))).lipschitzOnWith_of_abs_le (by positivity : 0 < r₁ / 4)
    fun a ha ↦ (habs_half a ha).2
  rw [show r₁ / 2 - r₁ / 4 = r₁ / 4 by ring] at hlip
  exact ⟨fun y hy ↦ habs_half y (ball_subset_ball (by linarith) hy), hlip⟩

private lemma exists_lipschitzOnWith_ball_of_approx_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : ℕ → E → EReal}
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    {x₀ : E} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hup : ∀ q ∈ ball x₀ δ₀, ∀ η > 0, ∃ (w : ℕ → E) (μ : ℝ),
      ∀ᶠ n in atTop, dist (w n) q < η ∧ F n (w n) ≤ (μ : EReal))
    (hlow : ∀ ρ > 0, ∃ p ∈ ball x₀ ρ, ∃ m₀ : ℝ, ∀ᶠ n in atTop, (m₀ : EReal) ≤ F n p) :
    ∃ (r M : ℝ) (L : ℝ≥0) (N : ℕ), 0 < r ∧ 0 ≤ M ∧
      ∀ n ≥ N, (∀ y ∈ ball x₀ r, F n y ≠ ⊤ ∧ |(F n y).toReal| ≤ M) ∧
        LipschitzOnWith L (fun y ↦ (F n y).toReal) (ball x₀ r) := by
  by_cases hd0 : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.1 hd0
    obtain ⟨w, M₁, hw⟩ := hup x₀ (mem_ball_self hδ₀) 1 one_pos
    obtain ⟨p, -, m₀, hp⟩ := hlow 1 one_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.and hp)
    let M : ℝ := max (max |M₁| |m₀|) 0
    refine ⟨1, M, 0, N, one_pos, le_max_right _ _, fun n hn ↦ ⟨fun y _ ↦ ?_,
      LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ by rw [hsub.elim y₁ y₂]; simp⟩⟩
    obtain ⟨⟨-, hM₁⟩, hm₀⟩ := hN n hn
    rw [hsub.elim (w n) y] at hM₁; rw [hsub.elim p y] at hm₀
    have hnt : F n y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M₁) hM₁
    have hcoe : ((F n y).toReal : EReal) = F n y := EReal.coe_toReal hnt (hF_bot n y)
    have hle : (F n y).toReal ≤ M₁ := EReal.coe_le_coe_iff.1 (hcoe.symm ▸ hM₁)
    have hge : m₀ ≤ (F n y).toReal := EReal.coe_le_coe_iff.1 (hcoe.symm ▸ hm₀)
    refine ⟨hnt, abs_le.2 ⟨?_, hle.trans ((le_abs_self M₁).trans
        ((le_max_left _ _).trans (le_max_left _ _)))⟩⟩
    have hneg : -M ≤ -|m₀| := neg_le_neg ((le_max_right _ _).trans (le_max_left _ _))
    linarith [neg_abs_le m₀]
  · have hd : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd0
    let d := Module.finrank ℝ E; let b := Module.finBasis ℝ E
    let C : ℝ := 1 + ‖∑ j : Fin d, b j‖ + ∑ i : Fin d, ((d : ℝ) + 1) * ‖b i‖
    have hsum_nn : 0 ≤ ∑ i : Fin d, ((d : ℝ) + 1) * ‖b i‖ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hC_pos : 0 < C := by positivity
    let R : ℝ := δ₀ / (2 * C); have hR_pos : 0 < R := by positivity
    let q₀ : E := x₀ - R • ∑ j : Fin d, b j
    let q : Fin d → E := fun i ↦ q₀ + (((d : ℝ) + 1) * R) • b i
    have hRC_lt : R * C < δ₀ := by
      rw [show R * C = δ₀ / 2 by dsimp [R]; field_simp]; exact half_lt_self hδ₀
    have hq₀_ball : q₀ ∈ ball x₀ δ₀ := by
      rw [mem_ball, dist_eq_norm, show q₀ - x₀ = -(R • ∑ j : Fin d, b j) by dsimp [q₀]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hR_pos.le]
      exact (mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hR_pos.le).trans_lt hRC_lt
    have hq_ball : ∀ i : Fin d, q i ∈ ball x₀ δ₀ := fun i ↦ by
      rw [mem_ball, dist_eq_norm,
        show q i - x₀ = (((d : ℝ) + 1) * R) • b i - R • ∑ j : Fin d, b j by dsimp [q, q₀]; abel]
      have hbi_le : ((d : ℝ) + 1) * ‖b i‖ ≤ ∑ k : Fin d, ((d : ℝ) + 1) * ‖b k‖ :=
        Finset.single_le_sum (f := fun k : Fin d ↦ ((d : ℝ) + 1) * ‖b k‖)
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      refine ((norm_sub_le _ _).trans ?_).trans_lt hRC_lt
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hR_pos.le]
      have heq : ((d : ℝ) + 1) * R * ‖b i‖ + R * ‖∑ j : Fin d, b j‖ =
          R * (((d : ℝ) + 1) * ‖b i‖ + ‖∑ j : Fin d, b j‖) := by ring
      exact heq.le.trans (mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hR_pos.le)
    obtain ⟨η, r₁, hη_pos, hr₁_pos, hsimplex⟩ :=
      exists_simplex_weights_of_pos_finrank hd x₀ hR_pos
    obtain ⟨p₀, μ₀, hp₀⟩ := hup q₀ hq₀_ball η hη_pos
    choose p μ hp using fun i : Fin d ↦ hup (q i) (hq_ball i) η hη_pos
    obtain ⟨pStar, hpStar_ball, m₀, hpStar⟩ := hlow (r₁ / 4) (by positivity)
    let M₁ : ℝ := max μ₀ (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ μ)
    have hev_p₀ : ∀ᶠ n in atTop, dist (p₀ n) q₀ < η ∧ F n (p₀ n) ≤ (M₁ : EReal) :=
      hp₀.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))⟩
    have hev_p : ∀ᶠ n in atTop, ∀ i : Fin d, dist (p i n) (q i) < η ∧ F n (p i n) ≤ (M₁ : EReal) :=
      eventually_all.2 fun i ↦ (hp i).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (EReal.coe_le_coe_iff.2
        ((Finset.le_sup' μ (Finset.mem_univ i)).trans (le_max_right _ _)))⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_p₀.and (hev_p.and hpStar))
    let M : ℝ := max (max |M₁| |2 * m₀ - M₁|) 0
    refine ⟨r₁ / 4, M, (2 * M / (r₁ / 4)).toNNReal, N, by positivity, le_max_right _ _,
      fun n hn ↦ ?_⟩
    obtain ⟨⟨hd_p₀, hF_p₀⟩, h_pi, hF_low⟩ := hN n hn
    refine abs_toReal_le_and_lipschitzOnWith_ball (hF_bot n) (hF_conv n) hr₁_pos (fun y hy ↦ ?_)
      hpStar_ball hF_low
    obtain ⟨w₀, w, hw₀, hw, hw_sum, hy_eq⟩ :=
      hsimplex (p₀ n) (fun i ↦ p i n) y hd_p₀ (fun i ↦ (h_pi i).1) hy
    exact le_coe_of_convex_epigraph_simplex (hF_conv n) hF_p₀ (fun i ↦ (h_pi i).2)
      hw₀ hw hw_sum hy_eq

private lemma isBounded_range_of_eventually_norm_le {X : Type*} [SeminormedAddCommGroup X]
    {ξ : ℕ → X} {B : ℝ} (hB : ∀ᶠ n in atTop, ‖ξ n‖ ≤ B) : IsBounded (range ξ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hB
  refine (((Set.finite_lt_nat N).image ξ).isBounded.union
    (isBounded_closedBall (x := (0 : X)) (r := B))).subset ?_
  rintro _ ⟨n, rfl⟩
  exact if hn : n < N then Or.inl ⟨n, hn, rfl⟩
    else Or.inr (mem_closedBall_zero_iff.2 (hN n (not_lt.1 hn)))

private lemma convex_epigraph_of_tendstoGamma {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {F : ℕ → E → EReal}
    {f : E → EReal} (h : TendstoGamma F f)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨t, hlt_t, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  let ε : ℝ := t - (a * r₁ + b * r₂)
  have hε : 0 < ε := sub_pos.2 (EReal.coe_lt_coe_iff.1 hlt_t)
  obtain ⟨u₁, hu₁, hlim₁⟩ := h.exists_tendsto_limsup_le x₁
  obtain ⟨u₂, hu₂, hlim₂⟩ := h.exists_tendsto_limsup_le x₂
  have hev₁ : ∀ᶠ n in atTop, F n (u₁ n) < ((r₁ + ε : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (hlim₁.trans_lt (hx₁.trans_lt
      (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₁ hε))))
  have hev₂ : ∀ᶠ n in atTop, F n (u₂ n) < ((r₂ + ε : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (hlim₂.trans_lt (hx₂.trans_lt
      (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₂ hε))))
  have hev_comb : ∀ᶠ n in atTop, F n (a • u₁ n + b • u₂ n) ≤ (t : EReal) := by
    filter_upwards [hev₁, hev₂] with n hn₁ hn₂
    have hmem := hF_conv n (x := (u₁ n, r₁ + ε)) (y := (u₂ n, r₂ + ε)) hn₁.le hn₂.le ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
    rwa [show a * (r₁ + ε) + b * (r₂ + ε) = t by dsimp only [ε]; linear_combination ε * hab] at hmem
  exact (h.le_liminf ((hu₁.const_smul a).add (hu₂.const_smul b))).trans_lt
    (((liminf_le_liminf hev_comb).trans_eq (liminf_const _)).trans_lt htc)

/-! ### Part 1: Interior Lipschitzness, Continuous Convergence, and Compact Uniformity -/

end VariationalAnalysis

namespace TauCeti.TendstoGamma

open VariationalAnalysis

section InteriorFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : ℕ → E → EReal} {f : E → EReal} {x₀ : E}

/-- At an interior point `x₀ ∈ interior {x : E | f x < ⊤}` of the effective domain of a Γ-limit on
a finite-dimensional real normed space, the sequence `F n` (with convex real epigraphs and values
in `(-∞, +∞]`) is eventually finite, uniformly bounded in absolute value, and uniformly Lipschitz
on an open ball centered at `x₀`. -/
theorem exists_lipschitzOnWith_ball_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : E | f x < ⊤}) :
    ∃ (r M : ℝ) (L : ℝ≥0) (N : ℕ), 0 < r ∧ 0 ≤ M ∧
      ∀ n ≥ N, (∀ y ∈ ball x₀ r, F n y ≠ ⊤ ∧ |(F n y).toReal| ≤ M) ∧
        LipschitzOnWith L (fun y ↦ (F n y).toReal) (ball x₀ r) := by
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  refine exists_lipschitzOnWith_ball_of_approx_bounds hF_bot hF_conv hδ₀
    (fun q hq η hη ↦ ?_) (fun ρ hρ ↦ ?_)
  · obtain ⟨w, hw_lim, hw_sup⟩ := h.exists_tendsto_limsup_le q
    have hlt : f q < (((f q).toReal + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal (lt_top_iff_ne_top.1 (hδ₀_sub hq)) (hf_bot q), EReal.coe_lt_coe_iff]
      exact lt_add_one _
    exact ⟨w, (f q).toReal + 1, (hw_lim.eventually (ball_mem_nhds q hη)).and
      ((eventually_lt_of_limsup_lt (hw_sup.trans_lt hlt)).mono fun _ hn ↦ hn.le)⟩
  · have hlt : (((f x₀).toReal - 1 : ℝ) : EReal) < f x₀ := by
      rw [← EReal.coe_toReal (lt_top_iff_ne_top.1 (interior_subset hx₀)) (hf_bot x₀),
        EReal.coe_lt_coe_iff]
      exact sub_one_lt _
    exact ⟨x₀, mem_ball_self hρ, (f x₀).toReal - 1, (eventually_lt_of_lt_liminf
      (hlt.trans_le (h.le_liminf tendsto_const_nhds))).mono fun _ hn ↦ hn.le⟩

/-- Continuous convergence of real representatives at interior domain points: if `F` Γ-converges to
`f` on a finite-dimensional real normed space, each `F n` and `f` avoid `⊥`, each `F n` has convex
real epigraph, and `x₀ ∈ interior {x : E | f x < ⊤}`, then `(F n (u n)).toReal → (f x₀).toReal`
along every sequence `u n → x₀`. -/
theorem tendsto_toReal_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : E | f x < ⊤}) {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ (F n (u n)).toReal) atTop (𝓝 (f x₀).toReal) := by
  obtain ⟨r, _, L, N, hr, -, hball⟩ :=
    h.exists_lipschitzOnWith_ball_of_mem_interior hF_bot hf_bot hF_conv hx₀
  obtain ⟨w, hw, hw_sup⟩ := h.exists_tendsto_limsup_le x₀
  have hf_coe : ((f x₀).toReal : EReal) = f x₀ :=
    EReal.coe_toReal (lt_top_iff_ne_top.1 (interior_subset hx₀)) (hf_bot x₀)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hev_low := eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.2 (sub_lt_self _ hε)).trans_le (hf_coe.trans_le (h.le_liminf hu)))
  have hev_high_w := eventually_lt_of_limsup_lt
    (hw_sup.trans_lt (hf_coe ▸ EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ (half_pos hε))))
  have hev_lip : ∀ᶠ n in atTop, (L : ℝ) * dist (u n) (w n) < ε / 2 := by
    have hlim0 : Tendsto (fun n ↦ (L : ℝ) * dist (u n) (w n)) atTop (𝓝 0) := by
      simpa [dist_self] using (hu.dist hw).const_mul (L : ℝ)
    exact hlim0.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop N).and ((hu.eventually (ball_mem_nhds x₀ hr)).and
      ((hw.eventually (ball_mem_nhds x₀ hr)).and (hev_low.and (hev_high_w.and hev_lip)))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hnN, hu_r, hw_r, hlow, hhigh_w, hL_uw⟩ := hN₀ n hn
  obtain ⟨hfin, hLip⟩ := hball n hnN
  have hcoe_u := EReal.coe_toReal (hfin (u n) hu_r).1 (hF_bot n (u n))
  have hcoe_w := EReal.coe_toReal (hfin (w n) hw_r).1 (hF_bot n (w n))
  have hlow_r : (f x₀).toReal - ε < (F n (u n)).toReal :=
    EReal.coe_lt_coe_iff.1 (hcoe_u.symm ▸ hlow)
  have hhigh_w_r : (F n (w n)).toReal < (f x₀).toReal + ε / 2 :=
    EReal.coe_lt_coe_iff.1 (hcoe_w.symm ▸ hhigh_w)
  have hdiff_uw : |(F n (u n)).toReal - (F n (w n)).toReal| ≤ (L : ℝ) * dist (u n) (w n) := by
    simpa [Real.dist_eq] using hLip.dist_le_mul (u n) hu_r (w n) hw_r
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [(abs_le.1 hdiff_uw).2]⟩

/-- Continuous convergence in `EReal` at interior domain points: if `F` Γ-converges to `f` on a
finite-dimensional real normed space, each `F n` and `f` avoid `⊥`, each `F n` has convex real
epigraph, and `x₀ ∈ interior {x : E | f x < ⊤}`, then `F n (u n) → f x₀` along every sequence
`u n → x₀`. -/
theorem tendsto_apply_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : E | f x < ⊤}) {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (f x₀)) := by
  obtain ⟨r, _, _, N, hr, -, hball⟩ :=
    h.exists_lipschitzOnWith_ball_of_mem_interior hF_bot hf_bot hF_conv hx₀
  have hcoe_lim : Tendsto (fun n ↦ ((F n (u n)).toReal : EReal)) atTop (𝓝 (f x₀)) := by
    rw [← EReal.coe_toReal (lt_top_iff_ne_top.1 (interior_subset hx₀)) (hf_bot x₀)]
    exact EReal.tendsto_coe.2 (h.tendsto_toReal_of_mem_interior hF_bot hf_bot hF_conv hx₀ hu)
  refine hcoe_lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, hu.eventually (ball_mem_nhds x₀ hr)] with n hnN hu_r
  exact EReal.coe_toReal ((hball n hnN).1 (u n) hu_r).1 (hF_bot n (u n))

/-- Everywhere continuous convergence of real representatives when the Γ-limit `f` is finite-valued
(`∀ x, f x ≠ ⊤`) on a finite-dimensional real normed space. -/
theorem tendsto_toReal_of_ne_top (h : TendstoGamma F f) (hF_bot : ∀ n x, F n x ≠ ⊥)
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∀ x, f x ≠ ⊤)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ (F n (u n)).toReal) atTop (𝓝 (f x₀).toReal) := by
  have hdom : {x : E | f x < ⊤} = univ := eq_univ_of_forall fun x ↦ lt_top_iff_ne_top.2 (hf_top x)
  exact h.tendsto_toReal_of_mem_interior hF_bot hf_bot hF_conv (by simp [hdom]) hu

/-- Everywhere continuous convergence in `EReal` when the Γ-limit `f` is finite-valued
(`∀ x, f x ≠ ⊤`) on a finite-dimensional real normed space. -/
theorem tendsto_apply_of_ne_top (h : TendstoGamma F f) (hF_bot : ∀ n x, F n x ≠ ⊥)
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∀ x, f x ≠ ⊤)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (f x₀)) := by
  have hdom : {x : E | f x < ⊤} = univ := eq_univ_of_forall fun x ↦ lt_top_iff_ne_top.2 (hf_top x)
  exact h.tendsto_apply_of_mem_interior hF_bot hf_bot hF_conv (by simp [hdom]) hu

/-- On every compact subset `K ⊆ interior {x : E | f x < ⊤}` of a finite-dimensional real normed
space, a Γ-convergent sequence `F` of functionals with convex real epigraphs (and values in
`(-∞, +∞]`, with `f` never `⊥`) is eventually finite on `K` and its real representatives converge
uniformly to `fun x ↦ (f x).toReal` on `K`. -/
theorem tendstoUniformlyOn_of_isCompact_subset_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    {K : Set E} (hK : IsCompact K) (hK_sub : K ⊆ interior {x : E | f x < ⊤}) :
    (∀ᶠ n in atTop, ∀ x ∈ K, F n x ≠ ⊤) ∧
      TendstoUniformlyOn (fun n x ↦ (F n x).toReal) (fun x ↦ (f x).toReal) atTop K := by
  classical
  refine ⟨?_, ?_⟩
  · choose r _ _ N hr _ hball using fun x : K ↦
      h.exists_lipschitzOnWith_ball_of_mem_interior hF_bot hf_bot hF_conv (hK_sub x.property)
    obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (r x))
      (fun _ ↦ isOpen_ball) (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩)
    refine (eventually_ge_atTop (t.sup N)).mono fun n hn y hy ↦ ?_
    obtain ⟨x, hx_mem, hy_ball⟩ := mem_iUnion₂.1 (ht_cover hy)
    exact ((hball x n ((Finset.le_sup hx_mem).trans hn)).1 y hy_ball).1
  · by_contra hnot; rw [Metric.tendstoUniformlyOn_iff] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ, hφ_err⟩ := extraction_of_frequently_atTop hfreq
    choose x hxK hx_dist using hφ_err
    obtain ⟨x₀, hx₀K, ψ, hψ, hx_lim⟩ := hK.tendsto_subseq hxK
    have hF_sub := (h.comp (hφ.comp hψ).tendsto_atTop).tendsto_toReal_of_mem_interior
      (fun m ↦ hF_bot (φ (ψ m))) hf_bot (fun m ↦ hF_conv (φ (ψ m))) (hK_sub hx₀K) hx_lim
    have hdom_eq : {z : E | f z < ⊤} = {z : E | f z ≠ ⊤} := by
      ext z; simp only [mem_ofPred_eq, lt_top_iff_ne_top]
    have hf_cont : ContinuousAt (fun z ↦ (f z).toReal) x₀ :=
      ((convexOn_toReal (convex_epigraph_of_tendstoGamma h hF_conv) hf_bot).continuousOn_interior
        ).continuousAt (isOpen_interior.mem_nhds (hdom_eq ▸ hK_sub hx₀K))
    have hdist_zero : Tendsto (fun m ↦ dist (f (x (ψ m))).toReal (F (φ (ψ m)) (x (ψ m))).toReal)
        atTop (𝓝 0) := by simpa [dist_self] using (hf_cont.tendsto.comp hx_lim).dist hF_sub
    obtain ⟨m, hm⟩ := (hdist_zero.eventually (Iio_mem_nhds hε)).exists
    exact hm.not_ge (hx_dist (ψ m))

/-! ### Part 2: Dual and Hilbert Primal Subgradient Norm Boundedness -/

/-- Dual subgradient norm boundedness on a finite-dimensional real normed space: if `F` Γ-converges
to `f`, each `F n` and `f` avoid `⊥`, each `F n` has convex real epigraph,
`x₀ ∈ interior {x : E | f x < ⊤}`, `u n → x₀`, and eventually
`ξ n ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (F n) (u n)`, then there exists
`B ≥ 0` such that `‖ξ n‖ ≤ B` eventually. -/
theorem exists_eventually_norm_subdifferential_le_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : E | f x < ⊤}) {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x₀))
    {ξ : ℕ → E →L[ℝ] ℝ} (hξ : ∀ᶠ n in atTop,
      ξ n ∈ subdifferential (topDualPairing ℝ E).flip (F n) (u n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ‖ξ n‖ ≤ B := by
  obtain ⟨r, _, L, N, hr, -, hball⟩ :=
    h.exists_lipschitzOnWith_ball_of_mem_interior hF_bot hf_bot hF_conv hx₀
  refine ⟨(L : ℝ), L.coe_nonneg, ?_⟩
  filter_upwards [eventually_ge_atTop N, hu.eventually (ball_mem_nhds x₀ (half_pos hr)), hξ] with
    n hnN hu_half hξn
  obtain ⟨hfin, hLip⟩ := hball n hnN
  have hu_r : u n ∈ ball x₀ r := ball_subset_ball (half_le_self hr.le) hu_half
  have hone : ∀ z : E, z ≠ 0 → ξ n z ≤ (L : ℝ) * ‖z‖ := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
    let t : ℝ := r / (4 * ‖z‖); have ht_pos : 0 < t := by positivity
    let y : E := u n + t • z
    have hy_r : y ∈ ball x₀ r := by
      have hu_norm : ‖u n - x₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hu_half
      have htz : ‖t • z‖ = r / 4 := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; dsimp [t]; field_simp
      rw [mem_ball, dist_eq_norm, show y - x₀ = (u n - x₀) + t • z by dsimp [y]; abel]
      linarith [norm_add_le (u n - x₀) (t • z)]
    have hsub := toReal_add_le_toReal_of_mem_subdifferential
      (topDualPairing ℝ E).flip hξn (hfin y hy_r).1
    have hy_sub : y - u n = t • z := add_sub_cancel_left (u n) (t • z)
    rw [hy_sub, LinearMap.flip_apply, topDualPairing_apply, map_smul, smul_eq_mul] at hsub
    have hd := hLip.dist_le_mul y hy_r (u n) hu_r
    rw [Real.dist_eq, dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le] at hd
    have hlip_y : (F n y).toReal - (F n (u n)).toReal ≤ (L : ℝ) * (t * ‖z‖) :=
      (le_abs_self _).trans hd
    exact le_of_mul_le_mul_left (by linarith : t * ξ n z ≤ t * ((L : ℝ) * ‖z‖)) ht_pos
  refine (ξ n).opNorm_le_bound L.coe_nonneg fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Real.norm_eq_abs, abs_le]
    have hneg := hone (-w) (neg_ne_zero.2 hw); rw [map_neg, norm_neg] at hneg
    exact ⟨by linarith, hone w hw⟩

/-- Under the hypotheses of
`TauCeti.TendstoGamma.exists_eventually_norm_subdifferential_le_of_mem_interior`, the entire range
`Set.range ξ` is bounded in `E →L[ℝ] ℝ`. -/
theorem isBounded_range_subdifferential_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : E × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : E | f x < ⊤}) {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x₀))
    {ξ : ℕ → E →L[ℝ] ℝ} (hξ : ∀ᶠ n in atTop,
      ξ n ∈ subdifferential (topDualPairing ℝ E).flip (F n) (u n)) :
    IsBounded (range ξ) := by
  obtain ⟨_, -, hB⟩ :=
    h.exists_eventually_norm_subdifferential_le_of_mem_interior hF_bot hf_bot hF_conv hx₀ hu hξ
  exact isBounded_range_of_eventually_norm_le hB

end InteriorFiniteDimensional

section InteriorHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : ℕ → H → EReal} {f : H → EReal} {x₀ : H}

/-- Primal subgradient norm boundedness on a finite-dimensional real Hilbert space: if `F`
Γ-converges to `f`, each `F n` and `f` avoid `⊥`, each `F n` has convex real epigraph,
`x₀ ∈ interior {x : H | f x < ⊤}`, `u n → x₀`, and eventually
`v n ∈ VariationalAnalysis.innerLimitingSubdiff (F n) (u n)`, then there exists `B ≥ 0` such that
`‖v n‖ ≤ B` eventually. -/
theorem exists_eventually_norm_innerLimitingSubdiff_le_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : H | f x < ⊤}) {u : ℕ → H} (hu : Tendsto u atTop (𝓝 x₀))
    {v : ℕ → H} (hv : ∀ᶠ n in atTop, v n ∈ VariationalAnalysis.innerLimitingSubdiff (F n) (u n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ‖v n‖ ≤ B := by
  have hξ : ∀ᶠ n in atTop,
      innerSL ℝ (v n) ∈ subdifferential (topDualPairing ℝ H).flip (F n) (u n) :=
    hv.mono fun n hn ↦ by
      rwa [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph (hF_conv n)] at hn
  obtain ⟨B, hB₀, hB⟩ :=
    h.exists_eventually_norm_subdifferential_le_of_mem_interior hF_bot hf_bot hF_conv hx₀ hu hξ
  exact ⟨B, hB₀, hB.mono fun n hn ↦ by simpa [innerSL_apply_norm] using hn⟩

/-- On a finite-dimensional real Hilbert space, if `F` Γ-converges to `f`, each `F n` and `f`
avoid `⊥`, each `F n` has convex real epigraph, `x₀ ∈ interior {x : H | f x < ⊤}`, `u n → x₀`, and
eventually `v n ∈ VariationalAnalysis.innerLimitingSubdiff (F n) (u n)`, then `Set.range v` is
norm-bounded in `H`. -/
theorem isBounded_range_innerLimitingSubdiff_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : H | f x < ⊤}) {u : ℕ → H} (hu : Tendsto u atTop (𝓝 x₀))
    {v : ℕ → H} (hv : ∀ᶠ n in atTop, v n ∈ VariationalAnalysis.innerLimitingSubdiff (F n) (u n)) :
    IsBounded (range v) := by
  obtain ⟨_, -, hB⟩ :=
    h.exists_eventually_norm_innerLimitingSubdiff_le_of_mem_interior hF_bot hf_bot hF_conv hx₀ hu hv
  exact isBounded_range_of_eventually_norm_le hB

/-- Global convex primal subdifferential specialization on a finite-dimensional real Hilbert space:
if eventually `v n ∈ TauCeti.subdifferential (innerₗ H) (F n) (u n)` along `u n → x₀` for
`x₀ ∈ interior {x : H | f x < ⊤}`, then `Set.range v` is norm-bounded in `H`. -/
theorem isBounded_range_innerSubdifferential_of_mem_interior (h : TendstoGamma F f)
    (hF_bot : ∀ n x, F n x ≠ ⊥) (hf_bot : ∀ x, f x ≠ ⊥)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ (p.2 : EReal)})
    (hx₀ : x₀ ∈ interior {x : H | f x < ⊤}) {u : ℕ → H} (hu : Tendsto u atTop (𝓝 x₀))
    {v : ℕ → H} (hv : ∀ᶠ n in atTop, v n ∈ subdifferential (innerₗ H) (F n) (u n)) :
    IsBounded (range v) := by
  refine h.isBounded_range_innerLimitingSubdiff_of_mem_interior hF_bot hf_bot hF_conv hx₀ hu ?_
  refine hv.mono fun n hn ↦ ?_
  have hdual : InnerProductSpace.toDual ℝ H (v n) = innerSL ℝ (v n) := by ext w; rfl
  rwa [VariationalAnalysis.mem_innerLimitingSubdiff_iff, ← hdual,
    VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential (hF_conv n)]

end InteriorHilbert

end TauCeti.TendstoGamma

namespace VariationalAnalysis

/-! ### Part 3: Dense Pointwise Criterion for Finite Convex Functions -/

section DenseFiniteConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If finite convex functions `g n : E → ℝ` on a finite-dimensional real normed space converge
pointwise on a dense subset `D ⊆ E`, then around every `x₀ : E` there exist `r > 0`, `M ≥ 0`,
`L : ℝ≥0`, and `N : ℕ` such that for all `n ≥ N`, `|g n y| ≤ M` on `Metric.ball x₀ r` and `g n` is
`L`-Lipschitz on `Metric.ball x₀ r`. -/
theorem exists_lipschitzOnWith_ball_of_convexOn_of_dense {g : ℕ → E → ℝ} {l : E → ℝ} {D : Set E}
    (hg : ∀ n, ConvexOn ℝ univ (g n)) (hD : Dense D)
    (hlim : ∀ z ∈ D, Tendsto (fun n ↦ g n z) atTop (𝓝 (l z))) (x₀ : E) :
    ∃ (r M : ℝ) (L : ℝ≥0) (N : ℕ), 0 < r ∧ 0 ≤ M ∧
      ∀ n ≥ N, (∀ y ∈ ball x₀ r, |g n y| ≤ M) ∧ LipschitzOnWith L (g n) (ball x₀ r) := by
  obtain ⟨r, M, L, N, hr, hM, hball⟩ := exists_lipschitzOnWith_ball_of_approx_bounds
    (F := fun n x ↦ (g n x : EReal)) (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun n ↦ (hg n).convex_epigraph_coe) (x₀ := x₀) one_pos
    (fun q _ η hη ↦ by
      obtain ⟨z, hz_ball, hzD⟩ :=
        hD.inter_open_nonempty (ball q η) isOpen_ball ⟨q, mem_ball_self hη⟩
      exact ⟨fun _ ↦ z, l z + 1, ((hlim z hzD).eventually (Iio_mem_nhds (lt_add_one _))).mono
        fun _ hn ↦ ⟨hz_ball, EReal.coe_le_coe_iff.2 hn.le⟩⟩)
    (fun ρ hρ ↦ by
      obtain ⟨p, hp_ball, hpD⟩ :=
        hD.inter_open_nonempty (ball x₀ ρ) isOpen_ball ⟨x₀, mem_ball_self hρ⟩
      exact ⟨p, hp_ball, l p - 1, ((hlim p hpD).eventually (Ioi_mem_nhds (sub_one_lt _))).mono
        fun _ hn ↦ EReal.coe_le_coe_iff.2 hn.le⟩)
  exact ⟨r, M, L, N, hr, hM, fun n hn ↦
    ⟨fun y hy ↦ by simpa only [EReal.toReal_coe] using ((hball n hn).1 y hy).2,
      by simpa only [EReal.toReal_coe] using (hball n hn).2⟩⟩

/-- Dense pointwise criterion for continuous convergence of finite convex functions on a
finite-dimensional real normed space: if `g n` and `h` are convex on `E` and `g n z → h z` for
every `z` in a dense subset `D ⊆ E`, then `g n (u n) → h x` along every sequence `u n → x`. -/
theorem tendsto_apply_of_convexOn_of_dense {g : ℕ → E → ℝ} {h : E → ℝ} {D : Set E}
    (hg : ∀ n, ConvexOn ℝ univ (g n)) (hh : ConvexOn ℝ univ h) (hD : Dense D)
    (hlim : ∀ z ∈ D, Tendsto (fun n ↦ g n z) atTop (𝓝 (h z)))
    {x : E} {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ g n (u n)) atTop (𝓝 (h x)) := by
  obtain ⟨r, _, L, N, hr, -, hball⟩ :=
    exists_lipschitzOnWith_ball_of_convexOn_of_dense hg hD hlim x
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hh_ball⟩ :=
    Metric.continuousAt_iff.1 hh.locallyLipschitz.continuous.continuousAt (ε / 3) (by positivity)
  let δ : ℝ := min r (min δ₁ ((ε / 6) / ((L : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min hr (lt_min hδ₁ (by positivity))
  obtain ⟨z, hz_ball, hzD⟩ :=
    hD.inter_open_nonempty (ball x δ) isOpen_ball ⟨x, mem_ball_self hδ_pos⟩
  have hz_r : z ∈ ball x r := ball_subset_ball (min_le_left _ _) hz_ball
  have hz_δ₁ : dist z x < δ₁ :=
    (mem_ball.1 hz_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_L : δ ≤ (ε / 6) / ((L : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and
    ((hu.eventually (ball_mem_nhds x hδ_pos)).and
      ((hlim z hzD).eventually (ball_mem_nhds (h z) (by positivity : 0 < ε / 3)))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hnN, hu_δ, hgz_ε⟩ := hN₀ n hn
  have hL_uz : dist (g n (u n)) (g n z) ≤ ε / 3 := by
    have hduz : dist (u n) z < 2 * δ := by
      have h1 : dist (u n) x < δ := hu_δ; have h2 : dist x z < δ := by rwa [dist_comm]
      linarith [dist_triangle (u n) x z]
    have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc dist (g n (u n)) (g n z) ≤ (L : ℝ) * dist (u n) z :=
          (hball n hnN).2.dist_le_mul (u n) (ball_subset_ball (min_le_left _ _) hu_δ) z hz_r
      _ ≤ ((L : ℝ) + 1) * (2 * δ) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) hduz.le dist_nonneg hpos.le
      _ ≤ ((L : ℝ) + 1) * (2 * ((ε / 6) / ((L : ℝ) + 1))) := by gcongr
      _ = ε / 3 := by field_simp; ring
  have hhz_ε : dist (h z) (h x) < ε / 3 := hh_ball hz_δ₁
  exact (dist_triangle4 (g n (u n)) (g n z) (h z) (h x)).trans_lt (by linarith)

/-- Pointwise convergence everywhere on a finite-dimensional real normed space from pointwise
convergence of finite convex functions on a dense subset. -/
theorem tendsto_pointwise_of_convexOn_of_dense {g : ℕ → E → ℝ} {h : E → ℝ} {D : Set E}
    (hg : ∀ n, ConvexOn ℝ univ (g n)) (hh : ConvexOn ℝ univ h) (hD : Dense D)
    (hlim : ∀ z ∈ D, Tendsto (fun n ↦ g n z) atTop (𝓝 (h z))) (x : E) :
    Tendsto (fun n ↦ g n x) atTop (𝓝 (h x)) :=
  tendsto_apply_of_convexOn_of_dense hg hh hD hlim tendsto_const_nhds

/-- Dense pointwise criterion for Γ-convergence of finite convex functions on a finite-dimensional
real normed space: pointwise convergence on a dense subset `D ⊆ E` implies
`TauCeti.TendstoGamma (fun n x ↦ (g n x : EReal)) (fun x ↦ (h x : EReal))`. -/
theorem tendstoGamma_coe_of_convexOn_of_dense {g : ℕ → E → ℝ} {h : E → ℝ} {D : Set E}
    (hg : ∀ n, ConvexOn ℝ univ (g n)) (hh : ConvexOn ℝ univ h) (hD : Dense D)
    (hlim : ∀ z ∈ D, Tendsto (fun n ↦ g n z) atTop (𝓝 (h z))) :
    TendstoGamma (fun n x ↦ (g n x : EReal)) (fun x ↦ (h x : EReal)) where
  le_liminf _ _ hu :=
    ((EReal.tendsto_coe.2 (tendsto_apply_of_convexOn_of_dense hg hh hD hlim hu)).liminf_eq).ge
  exists_tendsto_limsup_le x := ⟨fun _ ↦ x, tendsto_const_nhds,
    ((EReal.tendsto_coe.2
      (tendsto_pointwise_of_convexOn_of_dense hg hh hD hlim x)).limsup_eq).le⟩

/-- Uniform convergence on compact sets from pointwise convergence of finite convex functions on a
dense subset of a finite-dimensional real normed space. -/
theorem tendstoUniformlyOn_of_convexOn_of_dense {g : ℕ → E → ℝ} {h : E → ℝ} {D : Set E}
    (hg : ∀ n, ConvexOn ℝ univ (g n)) (hh : ConvexOn ℝ univ h) (hD : Dense D)
    (hlim : ∀ z ∈ D, Tendsto (fun n ↦ g n z) atTop (𝓝 (h z))) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn g h atTop K := by
  have hGamma := tendstoGamma_coe_of_convexOn_of_dense hg hh hD hlim
  have hres := (hGamma.tendstoUniformlyOn_of_isCompact_subset_interior
    (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    (fun n ↦ (hg n).convex_epigraph_coe) hK (by simp)).2
  simpa only [EReal.toReal_coe] using hres

end DenseFiniteConvex

/-! ### Part 4: Boundary Sharpness Witness on `ℝ` -/

section BoundaryWitness

/-- Sharpness witness on `ℝ` showing that `x₀ ∈ interior {x | f x < ⊤}` cannot be weakened to
`x₀ ∈ {x | f x < ⊤}` in `TauCeti.TendstoGamma.tendsto_apply_of_mem_interior` and
`TauCeti.TendstoGamma.tendsto_toReal_of_mem_interior`: the convex functionals
`F n x = max 0 (1 - (n + 1) * x)` on `[0, +∞)` (and `⊤` on `(-∞, 0)`) Γ-converge to the
characteristic indicator `f` of `[0, +∞)`, whose effective domain `[0, +∞)` has nonempty interior
`(0, +∞)` and contains `x₀ = 0` on its boundary, yet for the constant sequence `u n = 0 → 0` each
`F n 0 = 1` is finite while `f 0 = 0`, so neither `F n (u n) → f 0` nor
`(F n (u n)).toReal → (f 0).toReal` holds. -/
theorem exists_boundary_not_tendsto_apply_real_witness :
    ∃ (F : ℕ → ℝ → EReal) (f : ℝ → EReal) (x₀ : ℝ) (u : ℕ → ℝ),
      (∀ n x, F n x ≠ ⊥) ∧ (∀ x, f x ≠ ⊥) ∧
      (∀ n, Convex ℝ {p : ℝ × ℝ | F n p.1 ≤ (p.2 : EReal)}) ∧
      Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} ∧ TendstoGamma F f ∧
      (interior {x : ℝ | f x < ⊤}).Nonempty ∧ x₀ ∈ {x : ℝ | f x < ⊤} ∧
      x₀ ∉ interior {x : ℝ | f x < ⊤} ∧ Tendsto u atTop (𝓝 x₀) ∧ (∀ n, F n (u n) ≠ ⊤) ∧
      ¬ Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (f x₀)) ∧
      ¬ Tendsto (fun n ↦ (F n (u n)).toReal) atTop (𝓝 (f x₀).toReal) := by
  classical
  let F : ℕ → ℝ → EReal := fun n x ↦
    if x ∈ Ici (0 : ℝ) then ((max 0 (1 - ((n : ℝ) + 1) * x) : ℝ) : EReal) else ⊤
  let f : ℝ → EReal := fun x ↦ if x ∈ Ici (0 : ℝ) then ((0 : ℝ) : EReal) else ⊤
  have hF_bot : ∀ n x, F n x ≠ ⊥ := fun n x ↦ by dsimp [F]; split_ifs <;> simp
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ by dsimp [f]; split_ifs <;> simp
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    convexOn_iff_convex_epigraph_ite.1 (convexOn_const 0 (convex_Ici 0))
  have hF_conv : ∀ n, Convex ℝ {p : ℝ × ℝ | F n p.1 ≤ (p.2 : EReal)} := fun n ↦ by
    refine (convexOn_iff_convex_epigraph_ite (Ω := Ici (0 : ℝ))
      (u := fun x ↦ max 0 (1 - ((n : ℝ) + 1) * x))).1 ?_
    refine (convexOn_const 0 (convex_Ici 0)).sup ⟨convex_Ici 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]; exact le_of_eq (by linear_combination -hab)
  have hGamma : TendstoGamma F f := by
    refine ⟨fun x v hv ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : 0 ≤ x
      · rw [show f x = 0 by simp [f, hx]]
        refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
        by_cases hvn : 0 ≤ v n
        · simp only [F, mem_Ici, hvn, ↓reduceIte, EReal.coe_nonneg]; exact le_max_left 0 _
        · simp [F, hvn]
      · have hev_top : ∀ᶠ n in atTop, F n (v n) = ⊤ :=
          (hv.eventually (Iio_mem_nhds (not_le.1 hx))).mono fun n hvn ↦ by simp [F, not_le.2 hvn]
        rw [liminf_congr hev_top, liminf_const]; exact le_top
    · by_cases hx : 0 ≤ x
      · refine ⟨fun n ↦ x + ((n : ℝ) + 1)⁻¹, ?_, ?_⟩
        · simpa [one_div] using
            (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
        · have hFn_zero : ∀ n, F n (x + ((n : ℝ) + 1)⁻¹) = 0 := fun n ↦ by
            have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hmem : (0 : ℝ) ≤ x + ((n : ℝ) + 1)⁻¹ := by positivity
            have hle : 1 - ((n : ℝ) + 1) * (x + ((n : ℝ) + 1)⁻¹) ≤ 0 := by
              have hp : ((n : ℝ) + 1) * (x + ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1) * x + 1 := by
                field_simp
              rw [hp]; nlinarith
            simp only [F, mem_Ici, hmem, ↓reduceIte, max_eq_left hle, EReal.coe_zero]
          simp [hFn_zero, f, hx]
      · exact ⟨fun _ ↦ x, tendsto_const_nhds, by simp [f, hx]⟩
  have hdom : {x : ℝ | f x < ⊤} = Ici 0 := by ext x; by_cases hx : 0 ≤ x <;> simp [f, hx]
  have hint : interior {x : ℝ | f x < ⊤} = Ioi 0 := by rw [hdom, interior_Ici]
  refine ⟨F, f, 0, fun _ ↦ 0, hF_bot, hf_bot, hF_conv, hf_conv, hGamma,
    ⟨1, by simp [hint]⟩, by simp [hdom], by simp [hint], tendsto_const_nhds,
    fun n ↦ by simpa [F] using EReal.coe_ne_top (1 : ℝ), ?_, ?_⟩
  · intro hlim
    rw [show (fun n ↦ F n 0) = fun _ ↦ (1 : EReal) by ext n; simp [F],
      show f 0 = 0 by simp [f]] at hlim
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : EReal))) hlim)
  · intro hlim
    rw [show (fun n ↦ (F n 0).toReal) = fun _ ↦ (1 : ℝ) by ext n; simp [F],
      show (f 0).toReal = 0 by simp [f]] at hlim
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)

end BoundaryWitness

end VariationalAnalysis
