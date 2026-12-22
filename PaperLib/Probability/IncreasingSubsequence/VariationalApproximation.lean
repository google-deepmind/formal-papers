module

public import PaperLib.Probability.IncreasingSubsequence.Basic
public import PaperLib.Probability.IncreasingSubsequence.Variational

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemann Box Variational Approximation for Planar LIS

Deterministic analytic discretization lemma approximating the variational supremum
`ProbabilityTheory.variationalSquareLISConst` from below by monotone axis-aligned box partitions
on $[0, 1]^2$.

1. `ProbabilityTheory.exists_admissible_riemann_boxes`: for any $C_b^1$ bounded-below probability
   density $\rho$ on $[0, 1]^2$ and any $\eta > 0$, there exists a northeast-ordered partition
   $0 = x_0 \le \dots \le x_m = 1$, $0 = y_0 \le \dots \le y_m = 1$ together with constant
   density minorants $0 \le c_k \le \rho(p)$ on each half-open rectangle
   $[x_k, x_{k+1}) \times [y_k, y_{k+1})$ whose discrete variational sum exceeds
   $K_\rho - \eta$.

## Main declarations

- `ProbabilityTheory.exists_admissible_riemann_boxes`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma uniqueDiffOn_closedUnitInterval : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) :=
  uniqueDiffOn_Icc zero_lt_one

private lemma deriv_coord_nonneg_of_isAdmissible {φ : ℝ → ℝ × ℝ} (hφ : IsAdmissibleSquarePath φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv (fun s ↦ (φ s).1) t ∧ 0 ≤ deriv (fun s ↦ (φ s).2) t := by
  rw [isAdmissibleSquarePath_iff] at hφ
  have h1 : 0 ≤ deriv (fun s ↦ (φ s).1) t := by
    have hd : DifferentiableAt ℝ (fun s ↦ (φ s).1) t :=
      (hφ.1.fst.differentiable one_ne_zero) t
    rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_closedUnitInterval t ht)]
    exact hφ.2.2.2.1.derivWithin_nonneg
  have h2 : 0 ≤ deriv (fun s ↦ (φ s).2) t := by
    have hd : DifferentiableAt ℝ (fun s ↦ (φ s).2) t :=
      (hφ.1.snd.differentiable one_ne_zero) t
    rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_closedUnitInterval t ht)]
    exact hφ.2.2.2.2.derivWithin_nonneg
  exact ⟨h1, h2⟩

private lemma max_sub_nonneg_abs_le {a b : ℝ} (hb : 0 ≤ b) : |max a 0 - b| ≤ |a - b| := by
  have hmax : b = max b 0 := (max_eq_left hb).symm
  conv_lhs => rw [hmax]
  simpa using abs_max_sub_max_le_max a 0 b 0

private lemma prod_three_sub_abs_le {a a' b b' c c' M D : ℝ}
    (ha'0 : 0 ≤ a') (ha'M : a' ≤ M) (hb0 : 0 ≤ b) (hbD : b ≤ D)
    (hc0 : 0 ≤ c) (hcD : c ≤ D) (hb'0 : 0 ≤ b') (hb'D : b' ≤ D) :
    |a * b * c - a' * b' * c'| ≤
      |a - a'| * D ^ 2 + M * D * |b - b'| + M * D * |c - c'| := by
  have hsplit : a * b * c - a' * b' * c' =
      (a - a') * (b * c) + a' * (b - b') * c + a' * b' * (c - c') := by ring
  have htri : |a * b * c - a' * b' * c'| ≤
      |(a - a') * (b * c)| + |a' * (b - b') * c| + |a' * b' * (c - c')| := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ht1 : |(a - a') * (b * c)| ≤ |a - a'| * D ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hb0 hc0)]
    have hbc : b * c ≤ D ^ 2 := by
      calc b * c ≤ D * D := mul_le_mul hbD hcD hc0 (hb0.trans hbD)
        _ = D ^ 2 := (sq D).symm
    exact mul_le_mul_of_nonneg_left hbc (abs_nonneg _)
  have ht2 : |a' * (b - b') * c| ≤ M * D * |b - b'| := by
    rw [mul_assoc, abs_mul, abs_of_nonneg ha'0, abs_mul, abs_of_nonneg hc0]
    have hmul : a' * (|b - b'| * c) = (a' * c) * |b - b'| := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha'M hcD hc0 (ha'0.trans ha'M)) (abs_nonneg _)
  have ht3 : |a' * b' * (c - c')| ≤ M * D * |c - c'| := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha'0, abs_of_nonneg hb'0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ha'M hb'D hb'0 (ha'0.trans ha'M)) (abs_nonneg _)
  linarith

/-- For any $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$ and any $\eta > 0$,
there exists a monotone partition $0 = x_0 \le \dots \le x_m = 1$, $0 = y_0 \le \dots \le y_m = 1$
and box density lower bounds $0 \le c_k \le \rho(p)$ on $[x_k, x_{k+1}) \times [y_k, y_{k+1})$
whose discrete Riemann variational sum exceeds $K_\rho - \eta$. -/
theorem exists_admissible_riemann_boxes {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ)
    {η : ℝ} (hη0 : 0 < η) :
    ∃ (m : ℕ) (x y : ℕ → ℝ) (c : Fin m → ℝ),
      1 ≤ m ∧
      x 0 = 0 ∧ x m = 1 ∧ y 0 = 0 ∧ y m = 1 ∧
      (∀ i < m, x i ≤ x (i + 1) ∧ y i ≤ y (i + 1)) ∧
      (∀ k : Fin m, 0 ≤ c k) ∧
      (∀ k : Fin m, ∀ p ∈ Ico (x k.val) (x (k.val + 1)) ×ˢ Ico (y k.val) (y (k.val + 1)),
        c k ≤ ρ p) ∧
      variationalSquareLISConst ρ - η <
        ∑ k : Fin m, 2 * Real.sqrt (c k * (x (k.val + 1) - x k.val) * (y (k.val +
            1) - y k.val)) := by
  obtain ⟨M_ρ, hMρ0, hMρ_abs⟩ := hρ.exists_abs_le
  have hMρ : ∀ p ∈ closedUnitSquare, ρ p ≤ M_ρ := fun p hp ↦ (le_abs_self _).trans (hMρ_abs p hp)
  obtain ⟨L_ρ, hLip⟩ := hρ.exists_lipschitzOnWith
  let S_var : Set ℝ := {v : ℝ | ∃ φ : ℝ → ℝ × ℝ, IsAdmissibleSquarePath φ ∧
    v = 2 * ∫ t in (0 : ℝ)..1,
      Real.sqrt (ρ (φ t) * deriv (fun s ↦ (φ s).1) t * deriv (fun s ↦ (φ s).2) t)}
  have hS_ne : S_var.Nonempty := ⟨_, ⟨fun t ↦ (t, t), isAdmissibleSquarePath_diag, rfl⟩⟩
  have hlt_sup : variationalSquareLISConst ρ - η / 2 < sSup S_var := by
    change variationalSquareLISConst ρ - η / 2 < variationalSquareLISConst ρ
    linarith
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hφ_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_sup
  let φ₁ : ℝ → ℝ := fun s ↦ (φ s).1
  let φ₂ : ℝ → ℝ := fun s ↦ (φ s).2
  have hc_path : ContDiff ℝ 1 φ := (isAdmissibleSquarePath_iff φ).mp hφ |>.1
  have hc₁ : ContDiff ℝ 1 φ₁ := hc_path.fst
  have hc₂ : ContDiff ℝ 1 φ₂ := hc_path.snd
  have hd₁_cont : Continuous (deriv φ₁) := hc₁.continuous_deriv_one
  have hd₂_cont : Continuous (deriv φ₂) := hc₂.continuous_deriv_one
  obtain ⟨t₁, _, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (continuous_abs.comp hd₁_cont).continuousOn
  obtain ⟨t₂, _, ht₂_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (continuous_abs.comp hd₂_cont).continuousOn
  let D : ℝ := max |deriv φ₁ t₁| |deriv φ₂ t₂|
  have hD0 : 0 ≤ D := le_max_of_le_left (abs_nonneg _)
  have hd₁_bd : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ deriv φ₁ t ∧ deriv φ₁ t ≤ D := fun t ht ↦
    ⟨(deriv_coord_nonneg_of_isAdmissible hφ ht).1,
      (le_abs_self _).trans ((ht₁_max ht).trans (le_max_left _ _))⟩
  have hd₂_bd : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ deriv φ₂ t ∧ deriv φ₂ t ≤ D := fun t ht ↦
    ⟨(deriv_coord_nonneg_of_isAdmissible hφ ht).2,
      (le_abs_self _).trans ((ht₂_max ht).trans (le_max_right _ _))⟩
  let B : ℝ := M_ρ * D ^ 2 + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg hMρ0 (sq_nonneg D)]
  have huc_sqrt := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := B)).uniformContinuousOn_of_continuous
      Real.continuous_sqrt.continuousOn) (η / 8) (by positivity)
  obtain ⟨δ_s, hδ_s, hsqrt_close⟩ := huc_sqrt
  let K_bd : ℝ := D ^ 2 + 2 * M_ρ * D + 1
  have hKbd_pos : 0 < K_bd := by dsimp [K_bd]; positivity
  let δ_p : ℝ := δ_s / (3 * K_bd)
  have hδ_p : 0 < δ_p := div_pos hδ_s (by positivity)
  have huc_φ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hc_path.continuous.continuousOn) (δ_p / (2 * ((L_ρ : ℝ) + 1))) (by positivity)
  obtain ⟨δ_φ, hδ_φ, hφ_close⟩ := huc_φ
  have huc_d₁ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hd₁_cont.continuousOn) δ_p hδ_p
  obtain ⟨δ₁, hδ₁, hd₁_close⟩ := huc_d₁
  have huc_d₂ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hd₂_cont.continuousOn) δ_p hδ_p
  obtain ⟨δ₂, hδ₂, hd₂_close⟩ := huc_d₂
  let δ_m : ℝ := min δ_φ (min δ₁ δ₂)
  have hδ_m : 0 < δ_m := lt_min hδ_φ (lt_min hδ₁ hδ₂)
  let m : ℕ := ⌈2 / δ_m⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_inv_lt : (m : ℝ)⁻¹ < δ_m := by
    have h2 : 2 / δ_m < m :=
      (Nat.le_ceil (2 / δ_m)).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    have hinv : (m : ℝ)⁻¹ < δ_m / 2 := by
      rw [inv_lt_comm₀ hm_pos (by positivity), inv_div]
      exact h2
    linarith
  let tpt : ℕ → ℝ := fun i ↦ (i : ℝ) / m
  let x : ℕ → ℝ := fun i ↦ (φ (tpt i)).1
  let y : ℕ → ℝ := fun i ↦ (φ (tpt i)).2
  let c : Fin m → ℝ := fun k ↦
    max (ρ (φ (tpt k.val)) - (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val))) 0
  have htpt_mem : ∀ i ≤ m, tpt i ∈ Icc (0 : ℝ) 1 := fun i hi ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
      (div_le_one hm_pos).mpr (Nat.cast_le.mpr hi)⟩
  have hx0 : x 0 = 0 := by simp [x, tpt, ((isAdmissibleSquarePath_iff φ).mp hφ).2.1]
  have hx1 : x m = 1 := by
    simp [x, tpt, ((isAdmissibleSquarePath_iff φ).mp hφ).2.2.1]
  have hy0 : y 0 = 0 := by simp [y, tpt, ((isAdmissibleSquarePath_iff φ).mp hφ).2.1]
  have hy1 : y m = 1 := by
    simp [y, tpt, ((isAdmissibleSquarePath_iff φ).mp hφ).2.2.1]
  have hxy_mono : ∀ i < m, x i ≤ x (i + 1) ∧ y i ≤ y (i + 1) := fun i hi ↦ by
    have htle : tpt i ≤ tpt (i + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hm_pos.le
    exact ⟨((isAdmissibleSquarePath_iff φ).mp hφ).2.2.2.1
        (htpt_mem i hi.le) (htpt_mem (i + 1) hi) htle,
      ((isAdmissibleSquarePath_iff φ).mp hφ).2.2.2.2
        (htpt_mem i hi.le) (htpt_mem (i + 1) hi) htle⟩
  have hc_nonneg : ∀ k : Fin m, 0 ≤ c k := fun k ↦ le_max_right _ _
  have hc_le : ∀ k : Fin m,
      ∀ p ∈ Ico (x k.val) (x (k.val + 1)) ×ˢ Ico (y k.val) (y (k.val + 1)), c k ≤ ρ p := by
    intro k p hp
    simp only [mem_prod, mem_Ico] at hp
    have hpk_sq : φ (tpt k.val) ∈ closedUnitSquare :=
      hφ.mem_closedUnitSquare (htpt_mem k.val k.isLt.le)
    have hpk1_sq : φ (tpt (k.val + 1)) ∈ closedUnitSquare :=
      hφ.mem_closedUnitSquare (htpt_mem (k.val + 1) k.isLt)
    rw [mem_closedUnitSquare] at hpk_sq hpk1_sq
    have hp_sq : p ∈ closedUnitSquare := mem_closedUnitSquare.mpr
      ⟨⟨hpk_sq.1.1.trans hp.1.1, hp.1.2.le.trans hpk1_sq.1.2⟩,
       ⟨hpk_sq.2.1.trans hp.2.1, hp.2.2.le.trans hpk1_sq.2.2⟩⟩
    have hdist_le : dist p (φ (tpt k.val)) ≤ dist (φ (tpt (k.val + 1))) (φ (tpt k.val)) := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      change max |p.1 - x k.val| |p.2 - y k.val| ≤
          max |x (k.val + 1) - x k.val| |y (k.val + 1) - y k.val|
      refine max_le ?_ ?_
      · refine le_max_of_le_left ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1),
          abs_of_nonneg (sub_nonneg.mpr (hxy_mono k.val k.isLt).1)]
        linarith [hp.1.2]
      · refine le_max_of_le_right ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1),
          abs_of_nonneg (sub_nonneg.mpr (hxy_mono k.val k.isLt).2)]
        linarith [hp.2.2]
    have hlip := hLip.dist_le_mul p hp_sq (φ (tpt k.val))
      (hφ.mem_closedUnitSquare (htpt_mem _ k.isLt.le))
    have hsub_le : ρ (φ (tpt k.val)) - (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val)) ≤
        ρ p := by
      have h1 := (abs_sub_le_iff.mp hlip).2
      have h2 : (L_ρ : ℝ) * dist p (φ (tpt k.val)) ≤
          (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val)) :=
        mul_le_mul_of_nonneg_left hdist_le L_ρ.coe_nonneg
      linarith only [h1, h2]
    exact max_le hsub_le (hρ.nonneg_on hp_sq)
  have hmvt : ∀ k : Fin m, ∃ ξ ∈ Ioo (tpt k.val) (tpt (k.val + 1)),
      ∃ ζ ∈ Ioo (tpt k.val) (tpt (k.val + 1)),
        x (k.val + 1) - x k.val = (m : ℝ)⁻¹ * deriv φ₁ ξ ∧
        y (k.val + 1) - y k.val = (m : ℝ)⁻¹ * deriv φ₂ ζ := fun k ↦ by
    have hlt : tpt k.val < tpt (k.val + 1) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.val) hm_pos
    have hwidth : tpt (k.val + 1) - tpt k.val = (m : ℝ)⁻¹ := by
      dsimp [tpt]; push_cast; field_simp [hm_pos.ne']; ring
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ₁ (deriv φ₁) hlt
      hc₁.continuous.continuousOn fun t _ ↦ ((hc₁.differentiable one_ne_zero) t).hasDerivAt
    obtain ⟨ζ, hζ_mem, hζ_eq⟩ := exists_hasDerivAt_eq_slope φ₂ (deriv φ₂) hlt
      hc₂.continuous.continuousOn fun t _ ↦ ((hc₂.differentiable one_ne_zero) t).hasDerivAt
    refine ⟨ξ, hξ_mem, ζ, hζ_mem, ?_, ?_⟩
    · rw [hwidth, div_eq_inv_mul] at hξ_eq
      change deriv φ₁ ξ = (m : ℝ)⁻¹⁻¹ * (x (k.val + 1) - x k.val) at hξ_eq
      rw [inv_inv] at hξ_eq
      calc x (k.val + 1) - x k.val = (m : ℝ)⁻¹ * ((m : ℝ) * (x (k.val + 1) - x k.val)) := by
            field_simp [hm_pos.ne']
        _ = (m : ℝ)⁻¹ * deriv φ₁ ξ := by rw [← hξ_eq]
    · rw [hwidth, div_eq_inv_mul] at hζ_eq
      change deriv φ₂ ζ = (m : ℝ)⁻¹⁻¹ * (y (k.val + 1) - y k.val) at hζ_eq
      rw [inv_inv] at hζ_eq
      calc y (k.val + 1) - y k.val = (m : ℝ)⁻¹ * ((m : ℝ) * (y (k.val + 1) - y k.val)) := by
            field_simp [hm_pos.ne']
        _ = (m : ℝ)⁻¹ * deriv φ₂ ζ := by rw [← hζ_eq]
  let F : ℝ → ℝ := fun t ↦ Real.sqrt (ρ (φ t) * deriv φ₁ t * deriv φ₂ t)
  have hF_cont : ContinuousOn F (Icc 0 1) := Real.continuous_sqrt.comp_continuousOn
    (((hρ.continuousOn.comp hc_path.continuous.continuousOn fun _ ht ↦
      hφ.mem_closedUnitSquare ht).mul hd₁_cont.continuousOn).mul hd₂_cont.continuousOn)
  have hk_err : ∀ k : Fin m,
      (∫ t in (tpt k.val)..(tpt (k.val + 1)), F t) -
        Real.sqrt (c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) ≤
      (m : ℝ)⁻¹ * (η / 8) := fun k ↦ by
    obtain ⟨ξ, hξ_mem, ζ, hζ_mem, hdx, hdy⟩ := hmvt k
    have hsub_icc : Icc (tpt k.val) (tpt (k.val + 1)) ⊆ Icc 0 1 :=
      Icc_subset_Icc (htpt_mem k.val k.isLt.le).1 (htpt_mem (k.val + 1) k.isLt).2
    have hξ_icc : ξ ∈ Icc (0 : ℝ) 1 := hsub_icc (Ioo_subset_Icc_self hξ_mem)
    have hζ_icc : ζ ∈ Icc (0 : ℝ) 1 := hsub_icc (Ioo_subset_Icc_self hζ_mem)
    have hak_icc : tpt k.val ∈ Icc (0 : ℝ) 1 := htpt_mem k.val k.isLt.le
    have hbk_icc : tpt (k.val + 1) ∈ Icc (0 : ℝ) 1 := htpt_mem (k.val + 1) k.isLt
    have hwidth : tpt (k.val + 1) - tpt k.val = (m : ℝ)⁻¹ := by
      dsimp [tpt]; push_cast; field_simp [hm_pos.ne']; ring
    have hdist_ab : dist (tpt (k.val + 1)) (tpt k.val) < δ_m := by
      rw [Real.dist_eq, hwidth, abs_of_pos (inv_pos.mpr hm_pos)]
      exact hm_inv_lt
    have hck_mem : c k ≤ ρ (φ (tpt k.val)) := by
      have hdist_nonneg : 0 ≤ (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val)) :=
        mul_nonneg L_ρ.coe_nonneg dist_nonneg
      exact max_le (by linarith) (hρ.nonneg_on (hφ.mem_closedUnitSquare hak_icc))
    have hck_M : c k ≤ M_ρ := hck_mem.trans (hMρ _ (hφ.mem_closedUnitSquare hak_icc))
    have hval_k : Real.sqrt (c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) =
        (m : ℝ)⁻¹ * Real.sqrt (c k * deriv φ₁ ξ * deriv φ₂ ζ) := by
      rw [hdx, hdy, show c k * ((m : ℝ)⁻¹ * deriv φ₁ ξ) * ((m : ℝ)⁻¹ * deriv φ₂ ζ) =
          (m : ℝ)⁻¹ ^ 2 * (c k * deriv φ₁ ξ * deriv φ₂ ζ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hpt_err : ∀ t ∈ Icc (tpt k.val) (tpt (k.val + 1)),
        F t ≤ Real.sqrt (c k * deriv φ₁ ξ * deriv φ₂ ζ) + η / 8 := fun t ht ↦ by
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := hsub_icc ht
      have hdist_ta : dist t (tpt k.val) < δ_m := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact (sub_le_sub_right ht.2 _).trans_lt (hwidth ▸ hm_inv_lt)
      have hdist_tξ : dist t ξ < δ_m := by
        rw [Real.dist_eq]
        have habs : |t - ξ| ≤ tpt (k.val + 1) - tpt k.val := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hξ_mem.1, hξ_mem.2]
        exact habs.trans_lt (hwidth ▸ hm_inv_lt)
      have hdist_tζ : dist t ζ < δ_m := by
        rw [Real.dist_eq]
        have habs : |t - ζ| ≤ tpt (k.val + 1) - tpt k.val := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hζ_mem.1, hζ_mem.2]
        exact habs.trans_lt (hwidth ▸ hm_inv_lt)
      have hφ_ta : dist (φ t) (φ (tpt k.val)) < δ_p / (2 * ((L_ρ : ℝ) + 1)) :=
        hφ_close t ht_icc (tpt k.val) hak_icc (hdist_ta.trans_le (min_le_left _ _))
      have hφ_ba : dist (φ (tpt (k.val + 1))) (φ (tpt k.val)) < δ_p / (2 * ((L_ρ : ℝ) + 1)) :=
        hφ_close (tpt (k.val + 1)) hbk_icc (tpt k.val) hak_icc (hdist_ab.trans_le (min_le_left _ _))
      have hd₁_tξ : |deriv φ₁ t - deriv φ₁ ξ| < δ_p := by
        simpa [Real.dist_eq] using hd₁_close t ht_icc ξ hξ_icc
          (hdist_tξ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hd₂_tζ : |deriv φ₂ t - deriv φ₂ ζ| < δ_p := by
        simpa [Real.dist_eq] using hd₂_close t ht_icc ζ hζ_icc
          (hdist_tζ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hρ_t_nonneg : 0 ≤ ρ (φ t) := hρ.nonneg_on (hφ.mem_closedUnitSquare ht_icc)
      have hρ_close : |ρ (φ t) - c k| < δ_p := by
        have h1 : |ρ (φ t) - (ρ (φ (tpt k.val)) -
            (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val)))| ≤
            |ρ (φ t) - ρ (φ (tpt k.val))| + (L_ρ : ℝ) * dist (φ (tpt (k.val +
                1))) (φ (tpt k.val)) := by
          rw [show ρ (φ t) - (ρ (φ (tpt k.val)) -
              (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val))) =
              (ρ (φ t) - ρ (φ (tpt k.val))) +
                (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val)) by ring]
          exact (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (mul_nonneg L_ρ.coe_nonneg dist_nonneg)])
        have h2 := hLip.dist_le_mul (φ t) (hφ.mem_closedUnitSquare ht_icc)
          (φ (tpt k.val)) (hφ.mem_closedUnitSquare hak_icc)
        rw [Real.dist_eq] at h2
        have h4 : |c k - ρ (φ t)| ≤ |(ρ (φ (tpt k.val)) -
            (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val))) - ρ (φ t)| :=
          max_sub_nonneg_abs_le hρ_t_nonneg
        rw [abs_sub_comm (ρ (φ t)) (c k)]
        rw [abs_sub_comm (ρ (φ (tpt k.val)) - _) (ρ (φ t))] at h4
        have h5 : (L_ρ : ℝ) * dist (φ t) (φ (tpt k.val)) +
            (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val)) < δ_p := by
          calc (L_ρ : ℝ) * dist (φ t) (φ (tpt k.val)) +
                (L_ρ : ℝ) * dist (φ (tpt (k.val + 1))) (φ (tpt k.val))
              ≤ ((L_ρ : ℝ) + 1) * (dist (φ t) (φ (tpt k.val)) +
                  dist (φ (tpt (k.val + 1))) (φ (tpt k.val))) := by
                nlinarith [dist_nonneg (x := φ t) (y := φ (tpt k.val)),
                  dist_nonneg (x := φ (tpt (k.val + 1))) (y := φ (tpt k.val))]
            _ < ((L_ρ : ℝ) + 1) * (δ_p / (2 * ((L_ρ : ℝ) + 1)) +
                  δ_p / (2 * ((L_ρ : ℝ) + 1))) := by
                exact mul_lt_mul_of_pos_left (add_lt_add hφ_ta hφ_ba) (by positivity)
            _ = δ_p := by
                have hnz : ((L_ρ : ℝ) + 1) ≠ 0 := by positivity
                field_simp [hnz]
                ring
        linarith [h4.trans h1]
      have hprod_close : |ρ (φ t) * deriv φ₁ t * deriv φ₂ t -
          c k * deriv φ₁ ξ * deriv φ₂ ζ| < δ_s := by
        have hbd := prod_three_sub_abs_le (a := ρ (φ t)) (c' := deriv φ₂ ζ)
          (hc_nonneg k) hck_M (hd₁_bd t ht_icc).1 (hd₁_bd t ht_icc).2
          (hd₂_bd t ht_icc).1 (hd₂_bd t ht_icc).2 (hd₁_bd ξ hξ_icc).1 (hd₁_bd ξ hξ_icc).2
        have hsum_lt : |ρ (φ t) - c k| * D ^ 2 + M_ρ * D * |deriv φ₁ t - deriv φ₁ ξ| +
            M_ρ * D * |deriv φ₂ t - deriv φ₂ ζ| ≤
            δ_p * (D ^ 2 + 2 * M_ρ * D) := by
          calc |ρ (φ t) - c k| * D ^ 2 + M_ρ * D * |deriv φ₁ t - deriv φ₁ ξ| +
                M_ρ * D * |deriv φ₂ t - deriv φ₂ ζ|
              ≤ δ_p * D ^ 2 + M_ρ * D * δ_p + M_ρ * D * δ_p := by gcongr
            _ = δ_p * (D ^ 2 + 2 * M_ρ * D) := by ring
        have hδp_lt : δ_p * (D ^ 2 + 2 * M_ρ * D) < δ_s := by
          dsimp [δ_p, K_bd]
          have hnn : 0 ≤ D ^ 2 + 2 * M_ρ * D := by positivity
          have h1 : D ^ 2 + 2 * M_ρ * D < 3 * (D ^ 2 + 2 * M_ρ * D + 1) := by linarith only [hnn]
          calc δ_s / (3 * (D ^ 2 + 2 * M_ρ * D + 1)) * (D ^ 2 + 2 * M_ρ * D)
              = δ_s * ((D ^ 2 + 2 * M_ρ * D) / (3 * (D ^ 2 + 2 * M_ρ * D + 1))) := by ring
            _ < δ_s * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr h1) hδ_s
            _ = δ_s := mul_one _
        exact hbd.trans_lt (hsum_lt.trans_lt hδp_lt)
      have hu_mem : ρ (φ t) * deriv φ₁ t * deriv φ₂ t ∈ Icc (0 : ℝ) B := by
        refine ⟨mul_nonneg (mul_nonneg hρ_t_nonneg (hd₁_bd t ht_icc).1) (hd₂_bd t ht_icc).1, ?_⟩
        calc ρ (φ t) * deriv φ₁ t * deriv φ₂ t
            ≤ M_ρ * D * D := mul_le_mul (mul_le_mul (hMρ _ (hφ.mem_closedUnitSquare ht_icc))
              (hd₁_bd t ht_icc).2 (hd₁_bd t ht_icc).1 hMρ0) (hd₂_bd t ht_icc).2
              (hd₂_bd t ht_icc).1 (mul_nonneg hMρ0 hD0)
          _ = M_ρ * D ^ 2 := by ring
          _ ≤ B := by dsimp [B]; linarith
      have hv_mem : c k * deriv φ₁ ξ * deriv φ₂ ζ ∈ Icc (0 : ℝ) B := by
        refine ⟨mul_nonneg (mul_nonneg (hc_nonneg k) (hd₁_bd ξ hξ_icc).1) (hd₂_bd ζ hζ_icc).1, ?_⟩
        calc c k * deriv φ₁ ξ * deriv φ₂ ζ
            ≤ M_ρ * D * D := mul_le_mul (mul_le_mul hck_M
              (hd₁_bd ξ hξ_icc).2 (hd₁_bd ξ hξ_icc).1 hMρ0) (hd₂_bd ζ hζ_icc).2
              (hd₂_bd ζ hζ_icc).1 (mul_nonneg hMρ0 hD0)
          _ = M_ρ * D ^ 2 := by ring
          _ ≤ B := by dsimp [B]; linarith
      have hsq_close := hsqrt_close _ hu_mem _ hv_mem (by simpa [Real.dist_eq] using hprod_close)
      rw [Real.dist_eq] at hsq_close
      linarith [(abs_lt.mp hsq_close).2]
    have hle_ab : tpt k.val ≤ tpt (k.val + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) hm_pos.le
    have hF_int : IntervalIntegrable F volume (tpt k.val) (tpt (k.val + 1)) :=
      (hF_cont.mono hsub_icc).intervalIntegrable_of_Icc hle_ab
    have hint_le : ∫ t in (tpt k.val)..(tpt (k.val + 1)), F t ≤
        ∫ _ in (tpt k.val)..(tpt (k.val + 1)),
          (Real.sqrt (c k * deriv φ₁ ξ * deriv φ₂ ζ) + η / 8) :=
      intervalIntegral.integral_mono_on hle_ab hF_int intervalIntegrable_const hpt_err
    rw [intervalIntegral.integral_const, hwidth, smul_eq_mul, mul_add] at hint_le
    rw [hval_k]
    linarith
  have hsum_int : ∑ k : Fin m, ∫ t in (tpt k.val)..(tpt (k.val + 1)), F t =
      ∫ t in (0 : ℝ)..1, F t := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in (tpt k)..(tpt (k + 1)), F t)]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := tpt) (n := m)
      (f := F) (μ := volume) fun k hk ↦ by
        have hle_ab : tpt k ≤ tpt (k + 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_pos.le
        have hsub : Icc (tpt k) (tpt (k + 1)) ⊆ Icc 0 1 :=
          Icc_subset_Icc (htpt_mem k hk.le).1 (htpt_mem (k + 1) hk).2
        exact (hF_cont.mono hsub).intervalIntegrable_of_Icc hle_ab
    simpa [tpt, div_self hm_pos.ne'] using hsum
  have hsum_le : (∫ t in (0 : ℝ)..1, F t) -
      ∑ k : Fin m, Real.sqrt (c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val)) ≤
          η / 8 := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun k _ ↦ hk_err k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_int] at hs
    have hmeq : (m : ℝ) * ((m : ℝ)⁻¹ * (η / 8)) = η / 8 := by field_simp [hm_pos.ne']
    linarith
  refine ⟨m, x, y, c, hm1, hx0, hx1, hy0, hy1, hxy_mono, hc_nonneg, hc_le, ?_⟩
  rw [← Finset.mul_sum]
  change variationalSquareLISConst ρ - η <
    2 * ∑ k : Fin m, Real.sqrt (c k * (x (k.val + 1) - x k.val) * (y (k.val + 1) - y k.val))
  have h2int : variationalSquareLISConst ρ - η / 2 < 2 * ∫ t in (0 : ℝ)..1, F t := hφ_gt
  linarith

end ProbabilityTheory
