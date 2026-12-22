module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Analytic.Uniqueness
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Connectedness of Punctured Polydiscs and Hartogs's Kugelsatz

This module establishes connectedness criteria for complements of compact convex or closed
sub-polydisc holes inside open polydiscs in `Fin n → ℂ` (`1 ≤ n`), and proves Hartogs's Kugelsatz
across closed holes `K ⊆ ∏ j, closedBall (c j) (r j)` inside arbitrary open domains `U` containing
`∏ j, ball (c j) (R j)` in complex dimension `2 ≤ n`, including the explicit extension operator
`Complex.hartogsPolydiscExtend`, uniqueness, and scalar range preservation.

## Main declarations

* `Complex.isConnected_pi_ball_diff_pi_closedBall`, `Complex.isConnected_pi_ball_diff_singleton`,
  `Complex.isConnected_pi_ball_diff_of_convex`,
  `Complex.isConnected_pi_ball_diff_of_isCompact_of_convex`: connectedness of polydisc complements.
* `Complex.hartogsPolydiscExtend`, `Complex.hartogsPolydiscExtend_def`,
  `Complex.hartogsPolydiscExtend_apply_of_notMem`, `Complex.eqOn_hartogsPolydiscExtend_sdiff`,
  `Complex.differentiableOn_hartogsPolydiscExtend`,
  `Complex.eqOn_of_differentiableOn_of_eqOn_sdiff`,
  `Complex.exists_differentiableOn_eqOn_sdiff`,
  `Complex.image_pi_ball_eq_image_sdiff_of_eqOn_sdiff`,
  `Complex.image_eq_image_sdiff_of_eqOn_sdiff`: Hartogs's Kugelsatz across compact holes (`2 ≤ n`).
-/

public section

open Metric Set
open scoped Topology

namespace Complex

/-! ### Connectedness of punctured polydiscs -/

section PolydiscConnectedness

variable {n : ℕ} {c : Fin n → ℂ} {r R : Fin n → ℝ} {K : Set (Fin n → ℂ)}

private lemma isPreconnected_annulus (c₀ : ℂ) {r₀ R₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    IsPreconnected {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} := by
  have heq : {z₀ : ℂ | r₀ < ‖z₀ - c₀‖ ∧ ‖z₀ - c₀‖ < R₀} =
      (fun w : ℂ ↦ w + c₀) '' (ball (0 : ℂ) R₀ \ closedBall 0 r₀) := by
    ext z₀
    simp only [Set.mem_ofPred_eq, mem_image, Set.mem_sdiff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_le]
    exact ⟨fun h ↦ ⟨z₀ - c₀, ⟨h.2, h.1⟩, sub_add_cancel z₀ c₀⟩,
      by rintro ⟨w, ⟨hwR, hwr⟩, rfl⟩; simpa only [add_sub_cancel_right] using ⟨hwr, hwR⟩⟩
  rw [heq]
  exact (TauCeti.Complex.isPreconnected_ball_diff_closedBall hr₀ R₀).image _ (by fun_prop)

/-- In complex dimension `1 ≤ n`, removing a concentric closed sub-polydisc
`∏ j, closedBall (c j) (r j)` (`0 ≤ r j < R j`) from `∏ j, ball (c j) (R j)` leaves a connected
set. -/
theorem isConnected_pi_ball_diff_pi_closedBall
    (hn : 1 ≤ n) (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j) :
    IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \
      (univ.pi fun j ↦ closedBall (c j) (r j))) := by
  set S := (univ.pi fun j ↦ ball (c j) (R j)) \ (univ.pi fun j ↦ closedBall (c j) (r j))
  let p₀ : Fin n → ℂ := fun j ↦ c j + ((r j + R j) / 2 : ℝ)
  have hp₀_norm : ∀ j, ‖p₀ j - c j‖ = (r j + R j) / 2 := fun j ↦ by
    have hpos : 0 < (r j + R j) / 2 := by have := hr j; have := hrR j; linarith
    simp only [p₀, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hp₀ : p₀ ∈ S := by
    refine ⟨mem_univ_pi.mpr fun j ↦ mem_ball_iff_norm.mpr ?_, fun hcl ↦ ?_⟩
    · rw [hp₀_norm j]; have := hrR j; linarith
    · have hle := mem_closedBall_iff_norm.mp (mem_univ_pi.mp hcl ⟨0, by omega⟩)
      rw [hp₀_norm] at hle; have := hrR ⟨0, by omega⟩; linarith
  refine ⟨⟨p₀, hp₀⟩, ?_⟩
  have hsub : S ⊆ connectedComponentIn S p₀ := fun z ⟨hzR, hzr⟩ ↦ by
    rw [mem_univ_pi, not_forall] at hzr; obtain ⟨j₀, hj₀⟩ := hzr
    rw [mem_closedBall_iff_norm, not_le] at hj₀
    let fA : Fin n → Set ℂ := fun k ↦
      if k = j₀ then {w : ℂ | r j₀ < ‖w - c j₀‖ ∧ ‖w - c j₀‖ < R j₀} else ball (c k) (R k)
    have hAj_pre : IsPreconnected (univ.pi fA) := isPreconnected_univ_pi fun k ↦ by
      dsimp only [fA]; split_ifs
      · exact isPreconnected_annulus (c j₀) (hr j₀)
      · exact (convex_ball (c k) (R k)).isPreconnected
    have hAj_sub : univ.pi fA ⊆ S := fun w hw ↦ by
      refine ⟨mem_univ_pi.mpr fun k ↦ ?_, fun hcl ↦ ?_⟩
      · have hwk : w k ∈ fA k := mem_univ_pi.mp hw k
        dsimp only [fA] at hwk; split_ifs at hwk with hk
        · subst hk; exact mem_ball_iff_norm.mpr hwk.2
        · exact hwk
      · have hwj₀ : w j₀ ∈ fA j₀ := mem_univ_pi.mp hw j₀
        simp only [fA, ↓reduceIte, Set.mem_ofPred_eq] at hwj₀
        have hle := mem_closedBall_iff_norm.mp (mem_univ_pi.mp hcl j₀); linarith
    have hp₀_Aj : p₀ ∈ univ.pi fA := mem_univ_pi.mpr fun k ↦ by
      dsimp only [fA]; split_ifs with hk
      · subst hk; simp only [Set.mem_ofPred_eq, hp₀_norm]
        have := hrR k; constructor <;> linarith
      · exact mem_univ_pi.mp hp₀.1 k
    have hz_Aj : z ∈ univ.pi fA := mem_univ_pi.mpr fun k ↦ by
      dsimp only [fA]; split_ifs with hk
      · subst hk; exact ⟨hj₀, mem_ball_iff_norm.mp (mem_univ_pi.mp hzR k)⟩
      · exact mem_univ_pi.mp hzR k
    exact hAj_pre.subset_connectedComponentIn hp₀_Aj hAj_sub hz_Aj
  exact Subset.antisymm (connectedComponentIn_subset S p₀) hsub ▸
    isPreconnected_connectedComponentIn

/-- In complex dimension `1 ≤ n`, if `K ⊆ ∏ j, closedBall (c j) (r j)` (`0 ≤ r j < R j`) is
`ℝ`-convex, then `(∏ j, ball (c j) (R j)) \ K` is connected. -/
theorem isConnected_pi_ball_diff_of_convex (hn : 1 ≤ n) (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j)
    (hKr : K ⊆ univ.pi fun j ↦ closedBall (c j) (r j)) (hKconv : Convex ℝ K) :
    IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · rw [sdiff_empty]
    exact ⟨⟨c, mem_univ_pi.mpr fun j ↦ mem_ball_self ((hr j).trans_lt (hrR j))⟩,
      isPreconnected_univ_pi fun j ↦ (convex_ball (c j) (R j)).isPreconnected⟩
  set Δ := univ.pi fun j ↦ ball (c j) (R j)
  set Δcl := univ.pi fun j ↦ closedBall (c j) (r j)
  set S₀ := Δ \ Δcl; set S := Δ \ K
  have hS₀_conn : IsConnected S₀ := isConnected_pi_ball_diff_pi_closedBall hn hr hrR
  have hS₀_sub : S₀ ⊆ S := sdiff_subset_sdiff Subset.rfl hKr
  obtain ⟨p₀, hp₀⟩ := hS₀_conn.nonempty
  refine ⟨⟨p₀, hS₀_sub hp₀⟩, ?_⟩
  have hS₀_comp : S₀ ⊆ connectedComponentIn S p₀ :=
    hS₀_conn.isPreconnected.subset_connectedComponentIn hp₀ hS₀_sub
  have hsub : S ⊆ connectedComponentIn S p₀ := fun z ⟨hzΔ, hzK⟩ ↦ by
    by_cases hzcl : z ∈ Δcl
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (fun heq : z = k₀ ↦ hzK (heq ▸ hk₀))
      have hd_pos : 0 < ‖z j₀ - k₀ j₀‖ := norm_sub_pos_iff.mpr hj₀
      let γ : ℝ → (Fin n → ℂ) := fun t ↦ k₀ + t • (z - k₀)
      have hγ_cont : Continuous γ := by fun_prop
      have hγ_notK : ∀ {t : ℝ}, 1 ≤ t → γ t ∉ K := fun {t} ht hmem ↦ by
        rcases ht.eq_or_lt with rfl | hlt
        · exact hzK (by simpa [γ] using hmem)
        · have ht_pos : 0 < t := zero_lt_one.trans hlt
          have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
          have ht_inv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
          have hz_eq : (1 - t⁻¹) • k₀ + t⁻¹ • γ t = z := by
            simp only [γ, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, sub_smul]; abel
          exact hzK (hz_eq ▸ hKconv hk₀ hmem (by linarith) ht_inv_pos.le (by linarith))
      let T := {t : ℝ | 1 ≤ t ∧ γ t ∈ Δcl}
      have hT_sub : T ⊆ Icc 1 (max 1 ((2 * r j₀) / ‖z j₀ - k₀ j₀‖)) := fun t ⟨ht1, htcl⟩ ↦ by
        refine ⟨ht1, le_max_of_le_right ((le_div_iff₀ hd_pos).mpr ?_)⟩
        have hk₀_le := mem_closedBall_iff_norm.mp (mem_univ_pi.mp (hKr hk₀) j₀)
        have hγ_le := mem_closedBall_iff_norm.mp (mem_univ_pi.mp htcl j₀)
        have heq : (t : ℂ) * (z j₀ - k₀ j₀) = (γ t j₀ - c j₀) - (k₀ j₀ - c j₀) := by
          simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul]; ring
        have htri : t * ‖z j₀ - k₀ j₀‖ ≤ ‖γ t j₀ - c j₀‖ + ‖k₀ j₀ - c j₀‖ :=
          calc t * ‖z j₀ - k₀ j₀‖
              = ‖(t : ℂ) * (z j₀ - k₀ j₀)‖ := by
                rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht1)]
            _ ≤ ‖γ t j₀ - c j₀‖ + ‖k₀ j₀ - c j₀‖ := heq ▸ norm_sub_le _ _
        linarith
      have hT_cpct : IsCompact T := isCompact_Icc.of_isClosed_subset
        (isClosed_Ici.inter ((isClosed_set_pi fun _ _ ↦ isClosed_closedBall).preimage hγ_cont))
        hT_sub
      obtain ⟨t₀, ht₀T, ht₀_max⟩ :=
        hT_cpct.exists_isMaxOn ⟨1, le_rfl, by simpa [γ] using hzcl⟩ continuousOn_id
      have ht₀_ge : 1 ≤ t₀ := ht₀T.1
      have hΔ_open : IsOpen Δ := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
      have hγt₀_Δ : γ t₀ ∈ Δ :=
        mem_univ_pi.mpr fun j ↦ closedBall_subset_ball (hrR j) (mem_univ_pi.mp ht₀T.2 j)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.mem_nhds_iff.mp ((hΔ_open.preimage hγ_cont).mem_nhds hγt₀_Δ)
      let t₁ := t₀ + δ / 2
      have ht₁_eq : t₁ = t₀ + δ / 2 := rfl
      have ht₁_ge : 1 ≤ t₁ := by linarith
      have ht₁_Δ : γ t₁ ∈ Δ := hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, ht₁_eq]
        have hsub_eq : t₀ + δ / 2 - t₀ = δ / 2 := by ring
        rw [hsub_eq, abs_of_pos (half_pos hδ_pos)]; linarith)
      have ht₁_S₀ : γ t₁ ∈ S₀ := ⟨ht₁_Δ, fun hcl ↦ by
        have hle : t₁ ≤ t₀ := isMaxOn_iff.mp ht₀_max t₁ ⟨ht₁_ge, hcl⟩; linarith⟩
      have hseg_sub : γ '' Icc 1 t₁ ⊆ S := by
        rintro _ ⟨t, ⟨ht1, htt₁⟩, rfl⟩
        refine ⟨?_, hγ_notK ht1⟩
        have ht_seg : t ∈ segment ℝ (1 : ℝ) t₁ := by
          rw [segment_eq_Icc ht₁_ge]; exact ⟨ht1, htt₁⟩
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := ht_seg
        have hγ_aff : γ (a * 1 + b * t₁) = a • γ 1 + b • γ t₁ := by
          ext j; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul]
          push_cast; have habℂ : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
          linear_combination -k₀ j * habℂ
        exact hγ_aff ▸ (convex_pi fun j _ ↦ convex_ball (c j) (R j))
          (by simp only [γ, one_smul, add_sub_cancel]; exact hzΔ) ht₁_Δ ha hb hab
      rw [← (connectedComponentIn_eq (hS₀_comp ht₁_S₀)).symm]
      exact (isPreconnected_Icc.image γ hγ_cont.continuousOn).subset_connectedComponentIn
        ⟨t₁, ⟨ht₁_ge, le_rfl⟩, rfl⟩ hseg_sub ⟨1, ⟨le_rfl, ht₁_ge⟩, by simp [γ]⟩
    · exact hS₀_comp ⟨hzΔ, hzcl⟩
  exact Subset.antisymm (connectedComponentIn_subset S p₀) hsub ▸
    isPreconnected_connectedComponentIn

/-- In complex dimension `1 ≤ n`, removing `{c}` from `∏ j, ball (c j) (R j)` (`0 < R j`) leaves a
connected set. -/
theorem isConnected_pi_ball_diff_singleton (hn : 1 ≤ n) (hR : ∀ j, 0 < R j) :
    IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ {c}) :=
  isConnected_pi_ball_diff_of_convex (r := fun _ ↦ 0) hn (fun _ ↦ le_rfl) hR
    (singleton_subset_iff.mpr (mem_univ_pi.mpr fun j ↦ mem_closedBall_self (x := c j) le_rfl))
    (convex_singleton c)

/-- In complex dimension `1 ≤ n`, removing any compact `ℝ`-convex subset `K` of
`∏ j, ball (c j) (R j)` (`0 < R j`) leaves a connected set. -/
theorem isConnected_pi_ball_diff_of_isCompact_of_convex (hn : 1 ≤ n) (hR : ∀ j, 0 < R j)
    (hKΔ : K ⊆ univ.pi fun j ↦ ball (c j) (R j)) (hKcomp : IsCompact K) (hKconv : Convex ℝ K) :
    IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ K) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [sdiff_empty]
    exact ⟨⟨c, mem_univ_pi.mpr fun j ↦ mem_ball_self (hR j)⟩,
      isPreconnected_univ_pi fun j ↦ (convex_ball (c j) (R j)).isPreconnected⟩
  have hex : ∀ j, ∃ rj : ℝ, 0 ≤ rj ∧ rj < R j ∧ ∀ z ∈ K, z j ∈ closedBall (c j) rj := fun j ↦ by
    obtain ⟨z₀, hz₀K, hz₀_max⟩ := hKcomp.exists_isMaxOn hKne
      (((continuous_apply j).sub continuous_const).norm.continuousOn)
    exact ⟨‖z₀ j - c j‖, norm_nonneg _, mem_ball_iff_norm.mp (mem_univ_pi.mp (hKΔ hz₀K) j),
      fun z hz ↦ mem_closedBall_iff_norm.mpr (hz₀_max hz)⟩
  choose r' hr_nonneg hrR hKr using hex
  exact isConnected_pi_ball_diff_of_convex (r := r') hn hr_nonneg hrR
    (fun z hz ↦ mem_univ_pi.mpr fun j ↦ hKr j z hz) hKconv

end PolydiscConnectedness

/-! ### Hartogs's Kugelsatz on concentric polydiscs (`2 ≤ n`) -/

section HartogsPolydiscKugelsatz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
  {U K : Set (Fin n → ℂ)} {c : Fin n → ℂ} {r R : Fin n → ℝ}

/-- Explicit extension operator across `K ⊆ Fin n → ℂ` inside a concentric polydisc: returns `f z`
outside `K`, and when `0 < n` and `z ∈ K` evaluates the first-coordinate Cauchy integral at
adaptive radius `(max (r 0) ‖z 0 - c 0‖ + R 0) / 2`. -/
noncomputable def hartogsPolydiscExtend (c : Fin n → ℂ) (r R : Fin n → ℝ)
    (K : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) : E :=
  @dite E (0 < n ∧ z ∈ K) (Classical.propDecidable _)
    (fun h ↦ (2 * Real.pi * I : ℂ)⁻¹ •
      ∮ ζ in C(c ⟨0, h.1⟩, (max (r ⟨0, h.1⟩) ‖z ⟨0, h.1⟩ - c ⟨0, h.1⟩‖ + R ⟨0, h.1⟩) / 2),
        (ζ - z ⟨0, h.1⟩)⁻¹ • f (Function.update z ⟨0, h.1⟩ ζ))
    (fun _ ↦ f z)

/-- Definitional unfolding of `Complex.hartogsPolydiscExtend`. -/
theorem hartogsPolydiscExtend_def (c : Fin n → ℂ) (r R : Fin n → ℝ)
    (K : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    hartogsPolydiscExtend c r R K f z =
      @dite E (0 < n ∧ z ∈ K) (Classical.propDecidable _)
        (fun h ↦ (2 * Real.pi * I : ℂ)⁻¹ •
          ∮ ζ in C(c ⟨0, h.1⟩, (max (r ⟨0, h.1⟩) ‖z ⟨0, h.1⟩ - c ⟨0, h.1⟩‖ + R ⟨0, h.1⟩) / 2),
            (ζ - z ⟨0, h.1⟩)⁻¹ • f (Function.update z ⟨0, h.1⟩ ζ))
        (fun _ ↦ f z) := by rfl

/-- Outside `K`, `hartogsPolydiscExtend c r R K f` evaluates to `f z`. -/
@[simp, grind =]
theorem hartogsPolydiscExtend_apply_of_notMem {f : (Fin n → ℂ) → E} {z : Fin n → ℂ} (hz : z ∉ K) :
    hartogsPolydiscExtend c r R K f z = f z := by simp [hartogsPolydiscExtend, hz]

private lemma hartogsPolydiscExtend_apply_of_mem {f : (Fin n → ℂ) → E} {z : Fin n → ℂ}
    (hn : 0 < n) (hz : z ∈ K) :
    hartogsPolydiscExtend c r R K f z =
      (2 * Real.pi * I : ℂ)⁻¹ •
        ∮ ζ in C(c ⟨0, hn⟩, (max (r ⟨0, hn⟩) ‖z ⟨0, hn⟩ - c ⟨0, hn⟩‖ + R ⟨0, hn⟩) / 2),
          (ζ - z ⟨0, hn⟩)⁻¹ • f (Function.update z ⟨0, hn⟩ ζ) := by
  simp [hartogsPolydiscExtend, hn, hz]

/-- `hartogsPolydiscExtend c r R K f` agrees with `f` on `U \ K` for every `U`. -/
theorem eqOn_hartogsPolydiscExtend_sdiff (c : Fin n → ℂ) (r R : Fin n → ℝ)
    (U K : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → E) :
    EqOn (hartogsPolydiscExtend c r R K f) f (U \ K) :=
  fun _ hz ↦ hartogsPolydiscExtend_apply_of_notMem hz.2

private noncomputable def tailPolydisc {m : ℕ} (c : Fin (m + 2) → ℂ) (R : Fin (m + 2) → ℝ) :
    Set (Fin (m + 1) → ℂ) := univ.pi fun j ↦ ball (c j.succ) (R j.succ)

private noncomputable def tailOuterSlice {m : ℕ} (c : Fin (m + 2) → ℂ) (r R : Fin (m + 2) → ℝ) :
    Set (Fin (m + 1) → ℂ) := {z' ∈ tailPolydisc c R | r 1 < ‖z' 0 - c 1‖}

section CompleteSpace

variable [CompleteSpace E]

private lemma hartogsFigure_model_succ_succ {m : ℕ}
    {U K : Set (Fin (m + 2) → ℂ)} {c : Fin (m + 2) → ℂ} {r R : Fin (m + 2) → ℝ}
    {f : (Fin (m + 2) → ℂ) → E}
    (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j)
    (hΔU : (univ.pi fun j ↦ ball (c j) (R j)) ⊆ U)
    (hKc : IsClosed K) (hKr : K ⊆ univ.pi fun j ↦ closedBall (c j) (r j))
    (hconn : IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ K))
    (hf : DifferentiableOn ℂ f (U \ K)) :
    let V := tailPolydisc c R; let W := tailOuterSlice c r R
    let g : ℂ × (Fin (m + 1) → ℂ) → E := fun p ↦ f (Fin.cons p.1 p.2)
    IsOpen V ∧ IsConnected V ∧ IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      DifferentiableOn ℂ g (hartogsFigure (c 0) (r 0) (R 0) V W) ∧
      ((fun p : ℂ × (Fin (m + 1) → ℂ) ↦ Fin.cons p.1 p.2) ''
        hartogsFigure (c 0) (r 0) (R 0) V W ⊆ (univ.pi fun j ↦ ball (c j) (R j)) \ K) ∧
      EqOn (hartogsPolydiscExtend c r R K f)
        (fun z ↦ hartogsFigureExtend (c 0) (r 0) (R 0) g (z 0, Fin.tail z))
        (univ.pi fun j ↦ ball (c j) (R j)) ∧
      DifferentiableOn ℂ (hartogsPolydiscExtend c r R K f)
        (univ.pi fun j ↦ ball (c j) (R j)) := by
  intro V W g
  have hVo : IsOpen V := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hVc : IsConnected V :=
    ⟨⟨fun j ↦ c j.succ, mem_univ_pi.mpr fun j ↦ mem_ball_self ((hr j.succ).trans_lt (hrR j.succ))⟩,
      isPreconnected_univ_pi fun j ↦ (convex_ball (c j.succ) (R j.succ)).isPreconnected⟩
  have hWo : IsOpen W :=
    hVo.inter (isOpen_Ioi.preimage (((continuous_apply 0).sub continuous_const).norm))
  have hWV : W ⊆ V := fun _ hz ↦ hz.1
  have hWne : W.Nonempty := by
    let w₀ := Function.update (fun j : Fin (m + 1) ↦ c j.succ) 0 (c 1 + ((r 1 + R 1) / 2 : ℝ))
    have hpos : 0 < (r 1 + R 1) / 2 := by have := hr 1; have := hrR 1; linarith
    refine ⟨w₀, mem_univ_pi.mpr fun j ↦ ?_, ?_⟩
    · by_cases hj : j = 0
      · subst hj
        simp only [w₀, Function.update_self, Fin.succ_zero_eq_one, mem_ball_iff_norm,
          add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        have := hrR 1; linarith
      · simp only [w₀, Function.update_of_ne hj]
        exact mem_ball_self ((hr j.succ).trans_lt (hrR j.succ))
    · simp only [w₀, Function.update_self, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_pos hpos]; have := hrR 1; linarith
  have hcons_diff : Differentiable ℂ
      (fun p : ℂ × (Fin (m + 1) → ℂ) ↦ (Fin.cons p.1 p.2 : Fin (m + 2) → ℂ)) := by
    refine differentiable_pi.2 (Fin.forall_fin_succ.2 ⟨?_, fun i ↦ ?_⟩)
    · simpa only [Fin.cons_zero] using differentiable_fst
    · simp only [Fin.cons_succ]; fun_prop
  have hsplit_diff : Differentiable ℂ (fun z : Fin (m + 2) → ℂ ↦ (z 0, Fin.tail z)) :=
    (differentiable_apply 0).prodMk (differentiable_pi.2 fun i ↦ differentiable_apply i.succ)
  have hH_maps : ∀ p ∈ hartogsFigure (c 0) (r 0) (R 0) V W,
      (Fin.cons p.1 p.2 : Fin (m + 2) → ℂ) ∈ (univ.pi fun j ↦ ball (c j) (R j)) \ K := by
    intro p hp
    rcases mem_hartogsFigure_iff.mp hp with ⟨⟨hp₁_gt, hp₁_lt⟩, hp₂⟩ | ⟨hp₁, hp₂V, hp₂_gt⟩
    · refine ⟨?_, fun hK ↦ ?_⟩
      · rw [mem_univ_pi, Fin.forall_fin_succ]
        exact ⟨mem_ball_iff_norm.mpr hp₁_lt, fun j ↦ mem_univ_pi.mp hp₂ j⟩
      · have hle := mem_closedBall_iff_norm.mp (mem_univ_pi.mp (hKr hK) 0)
        simp only [Fin.cons_zero] at hle; linarith
    · refine ⟨?_, fun hK ↦ ?_⟩
      · rw [mem_univ_pi, Fin.forall_fin_succ]
        exact ⟨hp₁, fun j ↦ mem_univ_pi.mp hp₂V j⟩
      · have hle := mem_closedBall_iff_norm.mp (mem_univ_pi.mp (hKr hK) 1)
        change ‖p.2 0 - c 1‖ ≤ r 1 at hle; linarith
  have hH_img : (fun p : ℂ × (Fin (m + 1) → ℂ) ↦ Fin.cons p.1 p.2) ''
      hartogsFigure (c 0) (r 0) (R 0) V W ⊆ (univ.pi fun j ↦ ball (c j) (R j)) \ K := by
    rintro _ ⟨p, hp, rfl⟩; exact hH_maps p hp
  have hgd : DifferentiableOn ℂ g (hartogsFigure (c 0) (r 0) (R 0) V W) :=
    hf.comp hcons_diff.differentiableOn fun p hp ↦ ⟨hΔU (hH_maps p hp).1, (hH_maps p hp).2⟩
  set F₀ : (Fin (m + 2) → ℂ) → E :=
    fun z ↦ hartogsFigureExtend (c 0) (r 0) (R 0) g (z 0, Fin.tail z)
  have hF₀_diff : DifferentiableOn ℂ F₀ (univ.pi fun j ↦ ball (c j) (R j)) :=
    (differentiableOn_hartogsFigureExtend (hr 0) (hrR 0) hVo hVc hWo hWne hWV hgd).comp
      hsplit_diff.differentiableOn fun z hz ↦
        mem_hartogsAmbient_iff.mpr ⟨mem_univ_pi.mp hz 0, mem_univ_pi.mpr fun j ↦
          mem_univ_pi.mp hz j.succ⟩
  have hΔ_open : IsOpen (univ.pi fun j ↦ ball (c j) (R j)) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hF₀_eq_sdiff : EqOn F₀ f ((univ.pi fun j ↦ ball (c j) (R j)) \ K) := by
    have hF₀_an := (hF₀_diff.mono sdiff_subset).analyticOnNhd_of_finiteDimensional
      (hΔ_open.sdiff hKc)
    have hf_an := (hf.mono (sdiff_subset_sdiff hΔU Subset.rfl)).analyticOnNhd_of_finiteDimensional
      (hΔ_open.sdiff hKc)
    obtain ⟨p₀, hp₀⟩ := hartogsFigure_nonempty (c₀ := c 0) (W := W) (hr 0) (hrR 0) hVc.nonempty
    let z₀ : Fin (m + 2) → ℂ := Fin.cons p₀.1 p₀.2
    refine hF₀_an.eqOn_of_preconnected_of_eventuallyEq hf_an hconn.isPreconnected
      (hH_maps p₀ hp₀) ?_
    have hpre_open :=
      (isOpen_hartogsFigure (c₀ := c 0) (r₀ := r 0) (R₀ := R 0) hVo hWo).preimage
        hsplit_diff.continuous
    filter_upwards [hpre_open.mem_nhds (by simpa [z₀] using hp₀)] with z hz
    simpa only [F₀, g, Fin.cons_self_tail] using
      eqOn_hartogsFigureExtend (hr 0) (hrR 0) hVo hVc hWo hWne hWV hgd hz
  have hExt_eq_F₀ : EqOn (hartogsPolydiscExtend c r R K f) F₀
      (univ.pi fun j ↦ ball (c j) (R j)) := fun z hz ↦ by
    by_cases hzK : z ∈ K
    · rw [hartogsPolydiscExtend_apply_of_mem (Nat.succ_pos _) hzK]
      have hupd : ∀ ζ : ℂ, Function.update z 0 ζ = Fin.cons ζ (Fin.tail z) := fun ζ ↦ by
        ext j; refine Fin.cases (by simp) (fun i ↦ by simp [Fin.tail]) j
      simp only [F₀, hartogsFigureExtend_apply, g, Fin.zero_eta, hupd]
    · rw [hartogsPolydiscExtend_apply_of_notMem hzK, (hF₀_eq_sdiff ⟨hz, hzK⟩).symm]
  exact ⟨hVo, hVc, hWo, hWne, hWV, hgd, hH_img, hExt_eq_F₀, hF₀_diff.congr hExt_eq_F₀⟩

/-- **Hartogs's Kugelsatz** (explicit operator form): for `2 ≤ n`, an open set `U ⊆ Fin n → ℂ`
containing `∏ j, ball (c j) (R j)` (`0 ≤ r j < R j`), and a closed subset
`K ⊆ ∏ j, closedBall (c j) (r j)` with `(∏ j, ball (c j) (R j)) \ K` connected,
`hartogsPolydiscExtend c r R K f` is complex differentiable on `U` whenever `f` is complex
differentiable on `U \ K`. -/
theorem differentiableOn_hartogsPolydiscExtend {f : (Fin n → ℂ) → E}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j)
    (hΔU : (univ.pi fun j ↦ ball (c j) (R j)) ⊆ U)
    (hKc : IsClosed K) (hKr : K ⊆ univ.pi fun j ↦ closedBall (c j) (r j))
    (hconn : IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ K))
    (hf : DifferentiableOn ℂ f (U \ K)) :
    DifferentiableOn ℂ (hartogsPolydiscExtend c r R K f) U := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨-, -, -, -, -, -, -, -, hdiffΔ⟩ :=
    hartogsFigure_model_succ_succ hr hrR hΔU hKc hKr hconn hf
  have hΔ_open : IsOpen (univ.pi fun j ↦ ball (c j) (R j)) :=
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  intro z hzU
  by_cases hzΔ : z ∈ univ.pi fun j ↦ ball (c j) (R j)
  · exact (hdiffΔ.differentiableAt (hΔ_open.mem_nhds hzΔ)).differentiableWithinAt
  · have hzK : z ∉ K := fun hk ↦
      hzΔ (mem_univ_pi.mpr fun j ↦ closedBall_subset_ball (hrR j) (mem_univ_pi.mp (hKr hk) j))
    have hdiff_sdiff := hf.congr (eqOn_hartogsPolydiscExtend_sdiff c r R U K f)
    have hnhds := (hUo.sdiff hKc).mem_nhds ⟨hzU, hzK⟩
    exact (hdiff_sdiff.differentiableAt hnhds).differentiableWithinAt

/-- Uniqueness in Hartogs's Kugelsatz on an arbitrary open set `U` (not assumed connected)
containing `∏ j, ball (c j) (R j)`. -/
theorem eqOn_of_differentiableOn_of_eqOn_sdiff {f F G : (Fin n → ℂ) → E}
    (hUo : IsOpen U) (hrR : ∀ j, r j < R j)
    (hΔU : (univ.pi fun j ↦ ball (c j) (R j)) ⊆ U)
    (hKc : IsClosed K) (hKr : K ⊆ univ.pi fun j ↦ closedBall (c j) (r j))
    (hKne : ((univ.pi fun j ↦ ball (c j) (R j)) \ K).Nonempty)
    (hFd : DifferentiableOn ℂ F U) (hGd : DifferentiableOn ℂ G U)
    (hFf : EqOn F f (U \ K)) (hGf : EqOn G f (U \ K)) :
    EqOn G F U := fun z hzU ↦ by
  by_cases hzK : z ∈ K
  · set Δ := univ.pi fun j ↦ ball (c j) (R j)
    have hΔ_open : IsOpen Δ := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
    have hGa := (hGd.mono hΔU).analyticOnNhd_of_finiteDimensional hΔ_open
    have hFa := (hFd.mono hΔU).analyticOnNhd_of_finiteDimensional hΔ_open
    obtain ⟨z₁, hz₁Δ, hz₁K⟩ := hKne
    have hzΔ : z ∈ Δ :=
      mem_univ_pi.mpr fun j ↦ closedBall_subset_ball (hrR j) (mem_univ_pi.mp (hKr hzK) j)
    refine hGa.eqOn_of_preconnected_of_eventuallyEq hFa
      (isPreconnected_univ_pi fun j ↦ (convex_ball (c j) (R j)).isPreconnected) hz₁Δ ?_ hzΔ
    filter_upwards [(hUo.sdiff hKc).mem_nhds ⟨hΔU hz₁Δ, hz₁K⟩] with w hw
    exact (hGf hw).trans (hFf hw).symm
  · exact (hGf ⟨hzU, hzK⟩).trans (hFf ⟨hzU, hzK⟩).symm

/-- **Hartogs's theorem on concentric polydiscs and compact holes** (`2 ≤ n`): every map
`f : (Fin n → ℂ) → E` into a complex Banach space complex differentiable on `U \ K` extends
holomorphically to `U`, uniquely up to `Set.EqOn`. -/
theorem exists_differentiableOn_eqOn_sdiff {f : (Fin n → ℂ) → E}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j)
    (hΔU : (univ.pi fun j ↦ ball (c j) (R j)) ⊆ U)
    (hKc : IsClosed K) (hKr : K ⊆ univ.pi fun j ↦ closedBall (c j) (r j))
    (hconn : IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ K))
    (hf : DifferentiableOn ℂ f (U \ K)) :
    ∃ F : (Fin n → ℂ) → E, DifferentiableOn ℂ F U ∧ EqOn F f (U \ K) ∧
      ∀ G : (Fin n → ℂ) → E, DifferentiableOn ℂ G U → EqOn G f (U \ K) → EqOn G F U :=
  ⟨hartogsPolydiscExtend c r R K f,
    differentiableOn_hartogsPolydiscExtend hn hUo hr hrR hΔU hKc hKr hconn hf,
    eqOn_hartogsPolydiscExtend_sdiff c r R U K f, fun G hGd hGf ↦
      eqOn_of_differentiableOn_of_eqOn_sdiff (G := G) hUo hrR hΔU hKc hKr hconn.nonempty
        (differentiableOn_hartogsPolydiscExtend hn hUo hr hrR hΔU hKc hKr hconn hf) hGd
        (eqOn_hartogsPolydiscExtend_sdiff c r R U K f) hGf⟩

end CompleteSpace

/-- Polydisc image preservation in Hartogs's Kugelsatz when `E = ℂ`:
`F '' (∏ j, ball (c j) (R j)) = f '' ((∏ j, ball (c j) (R j)) \ K)`. -/
theorem image_pi_ball_eq_image_sdiff_of_eqOn_sdiff {f F : (Fin n → ℂ) → ℂ}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j)
    (hΔU : (univ.pi fun j ↦ ball (c j) (R j)) ⊆ U)
    (hKc : IsClosed K) (hKr : K ⊆ univ.pi fun j ↦ closedBall (c j) (r j))
    (hconn : IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ K))
    (hf : DifferentiableOn ℂ f (U \ K))
    (hFd : DifferentiableOn ℂ F U) (hFf : EqOn F f (U \ K)) :
    F '' (univ.pi fun j ↦ ball (c j) (R j)) =
      f '' ((univ.pi fun j ↦ ball (c j) (R j)) \ K) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hVo, hVc, hWo, hWne, hWV, hgd, hH_img, hExt_eq_F₀, -⟩ :=
    hartogsFigure_model_succ_succ hr hrR hΔU hKc hKr hconn hf
  set Δ := univ.pi fun j ↦ ball (c j) (R j)
  set V := tailPolydisc c R; set W := tailOuterSlice c r R
  set g : ℂ × (Fin (m + 1) → ℂ) → ℂ := fun p ↦ f (Fin.cons p.1 p.2)
  have hF_eq_Ext : EqOn F (hartogsPolydiscExtend c r R K f) U :=
    eqOn_of_differentiableOn_of_eqOn_sdiff hUo hrR hΔU hKc hKr hconn.nonempty
      (differentiableOn_hartogsPolydiscExtend (by omega) hUo hr hrR hΔU hKc hKr hconn hf)
      hFd (eqOn_hartogsPolydiscExtend_sdiff c r R U K f) hFf
  refine Subset.antisymm ?_
    ((hFf.mono (sdiff_subset_sdiff hΔU Subset.rfl)).image_eq ▸ image_mono sdiff_subset)
  have hΔ_eq_amb : (fun z : Fin (m + 2) → ℂ ↦ (z 0, Fin.tail z)) '' Δ =
      hartogsAmbient (c 0) (R 0) V := by
    ext p; refine ⟨?_, fun hp ↦ ⟨Fin.cons p.1 p.2, ?_, by simp⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact mem_hartogsAmbient_iff.mpr
        ⟨mem_univ_pi.mp hz 0, mem_univ_pi.mpr fun j ↦ mem_univ_pi.mp hz j.succ⟩
    · rcases mem_hartogsAmbient_iff.mp hp with ⟨hp₁, hp₂⟩
      rw [mem_univ_pi, Fin.forall_fin_succ]
      exact ⟨hp₁, fun j ↦ mem_univ_pi.mp hp₂ j⟩
  calc F '' Δ
      = hartogsPolydiscExtend c r R K f '' Δ := (hF_eq_Ext.mono hΔU).image_eq
    _ = (fun z : Fin (m + 2) → ℂ ↦
          hartogsFigureExtend (c 0) (r 0) (R 0) g (z 0, Fin.tail z)) '' Δ := hExt_eq_F₀.image_eq
    _ = hartogsFigureExtend (c 0) (r 0) (R 0) g '' hartogsAmbient (c 0) (R 0) V := by
        rw [← image_image (hartogsFigureExtend (c 0) (r 0) (R 0) g)
          (fun z : Fin (m + 2) → ℂ ↦ (z 0, Fin.tail z)) Δ, hΔ_eq_amb]
    _ = g '' hartogsFigure (c 0) (r 0) (R 0) V W :=
        image_hartogsFigureExtend_eq (hr 0) (hrR 0) hVo hVc hWo hWne hWV hgd
    _ = f '' ((fun p : ℂ × (Fin (m + 1) → ℂ) ↦ Fin.cons p.1 p.2) ''
          hartogsFigure (c 0) (r 0) (R 0) V W) := by
        rw [← image_image f (fun p : ℂ × (Fin (m + 1) → ℂ) ↦ Fin.cons p.1 p.2)]
    _ ⊆ f '' (Δ \ K) := image_mono hH_img

/-- Global domain image preservation in Hartogs's Kugelsatz (`E = ℂ`): `F '' U = f '' (U \ K)`. -/
theorem image_eq_image_sdiff_of_eqOn_sdiff {f F : (Fin n → ℂ) → ℂ}
    (hn : 2 ≤ n) (hUo : IsOpen U) (hr : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < R j)
    (hΔU : (univ.pi fun j ↦ ball (c j) (R j)) ⊆ U)
    (hKc : IsClosed K) (hKr : K ⊆ univ.pi fun j ↦ closedBall (c j) (r j))
    (hconn : IsConnected ((univ.pi fun j ↦ ball (c j) (R j)) \ K))
    (hf : DifferentiableOn ℂ f (U \ K))
    (hFd : DifferentiableOn ℂ F U) (hFf : EqOn F f (U \ K)) :
    F '' U = f '' (U \ K) := by
  refine Subset.antisymm ?_ (hFf.image_eq ▸ image_mono sdiff_subset)
  rintro w ⟨z, hzU, rfl⟩
  by_cases hzK : z ∈ K
  · have hzΔ : z ∈ univ.pi fun j ↦ ball (c j) (R j) :=
      mem_univ_pi.mpr fun j ↦ closedBall_subset_ball (hrR j) (mem_univ_pi.mp (hKr hzK) j)
    have hmem : F z ∈ F '' (univ.pi fun j ↦ ball (c j) (R j)) := ⟨z, hzΔ, rfl⟩
    rw [image_pi_ball_eq_image_sdiff_of_eqOn_sdiff hn hUo hr hrR hΔU hKc hKr hconn hf hFd hFf]
      at hmem
    exact image_mono (sdiff_subset_sdiff hΔU Subset.rfl) hmem
  · exact ⟨z, ⟨hzU, hzK⟩, (hFf ⟨hzU, hzK⟩).symm⟩

end HartogsPolydiscKugelsatz

end Complex
