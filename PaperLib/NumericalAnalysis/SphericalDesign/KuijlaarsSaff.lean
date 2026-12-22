module

public import PaperLib.NumericalAnalysis.SphericalDesign.CollarMeasure

/-!
# Kuijlaars–Saff Small-Diameter Area-Regular Partitions Across All Dimensions

Inductive construction proving that for every sphere dimension $d \ge 1$, there exists a constant
$B_d > 0$ such that for every $N \ge 1$, $S^d$ admits an $N$-cell area-regular partition
$R = (R_1, \dots, R_N)$ with geodesic partition norm $\|R\| \le B_d N^{-1/d}$.

## Main declarations

* `Quadrature.exists_slab_partition`.
* `Quadrature.exists_areaRegularPartition_succ`.
* `Quadrature.exists_areaRegularPartition_norm_le`.
-/

public section

noncomputable section

open Finset MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Quadrature

/-! ### 1. Even-Grid Colatitude Band Lower Bound and Equal-Measure Slab Fallback -/

private lemma colatitudeCDF_even_band_lower_bound (m : ℕ) {L : ℕ} (hL : 2 ≤ L)
    (k : ℕ) (hk : k < 2 * L) :
    Real.pi * sphereZonalNormConst (m + 2) / 2 * (((2 * L : ℕ) : ℝ)⁻¹) ^ (m + 1) ≤
      colatitudeCDF m (Real.pi * (((k + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) -
        colatitudeCDF m (Real.pi * (k : ℝ) / ((2 * L : ℕ) : ℝ)) := by
  let K : ℝ := ((2 * L : ℕ) : ℝ)
  change Real.pi * sphereZonalNormConst (m + 2) / 2 * (K⁻¹) ^ (m + 1) ≤
    colatitudeCDF m (Real.pi * (((k + 1 : ℕ) : ℝ)) / K) - colatitudeCDF m (Real.pi * (k : ℝ) / K)
  rw [Nat.cast_add, Nat.cast_one]
  have hK4 : (4 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (show 4 ≤ 2 * L by omega)
  have hK_pos : 0 < K := by linarith
  have hc_pos : 0 < sphereZonalNormConst (m + 2) := sphereZonalNormConst_pos (by omega)
  have hcont : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ m) := by fun_prop
  have hpolar : Real.pi / 2 * (K⁻¹) ^ (m + 1) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / K), (Real.sin θ) ^ m := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / (2 * K)))
      (hcont.intervalIntegrable (μ := volume) (Real.pi / (2 * K)) (Real.pi / K))
    have h1_nn : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / (2 * K)), (Real.sin θ) ^ m :=
      intervalIntegral.integral_nonneg (by positivity) fun θ hθ ↦
        pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])⟩) m
    have h2_lb : ∫ _ in (Real.pi / (2 * K))..(Real.pi / K), (K⁻¹) ^ m ≤
        ∫ θ in (Real.pi / (2 * K))..(Real.pi / K), (Real.sin θ) ^ m := by
      refine intervalIntegral.integral_mono_on
        (by rw [div_le_div_iff₀ (by positivity) hK_pos]; nlinarith [Real.pi_pos])
        (intervalIntegrable_const (μ := volume))
        (hcont.intervalIntegrable (μ := volume) _ _) fun θ hθ ↦ ?_
      have hθ_pi2 : θ ≤ Real.pi / 2 := hθ.2.trans (by
        rw [div_le_div_iff₀ hK_pos two_pos]; nlinarith [Real.pi_pos])
      have hsin_lb : K⁻¹ ≤ Real.sin θ := by
        have hθ_pos : 0 ≤ θ := le_trans (by positivity) hθ.1
        have hj := Real.mul_le_sin hθ_pos hθ_pi2
        have h3 : Real.pi / K ≤ 2 * θ := by
          have h1 := hθ.1
          rw [div_le_iff₀ (by positivity)] at h1
          exact (div_le_iff₀ hK_pos).mpr (by nlinarith)
        have hlin : K⁻¹ ≤ 2 / Real.pi * θ := by
          calc K⁻¹ = Real.pi⁻¹ * (Real.pi / K) := by field_simp [Real.pi_pos.ne']
            _ ≤ Real.pi⁻¹ * (2 * θ) :=
                mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr Real.pi_pos.le)
            _ = 2 / Real.pi * θ := by ring
        exact hlin.trans hj
      exact pow_le_pow_left₀ (by positivity) hsin_lb m
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h2_lb
    have hconst_val : (Real.pi / K - Real.pi / (2 * K)) * (K⁻¹) ^ m =
        Real.pi / 2 * (K⁻¹) ^ (m + 1) := by
      have hlen : Real.pi / K - Real.pi / (2 * K) = Real.pi / 2 * K⁻¹ := by
        field_simp [hK_pos.ne']; ring
      rw [hlen, pow_succ]
      ring
    rw [hconst_val] at h2_lb
    linarith
  have hlower_half : ∀ j : ℕ, j < L →
      ∫ θ in (0 : ℝ)..(Real.pi / K), (Real.sin θ) ^ m ≤
        ∫ θ in (Real.pi * (j : ℝ) / K)..(Real.pi * ((j : ℝ) + 1) / K), (Real.sin θ) ^ m := by
    intro j hj
    set a := Real.pi * (j : ℝ) / K
    have hb_eq : Real.pi * ((j : ℝ) + 1) / K = Real.pi / K + a := by dsimp [a]; ring
    rw [hb_eq]
    have hshift := intervalIntegral.integral_comp_add_right
      (a := (0 : ℝ)) (b := Real.pi / K) (fun θ ↦ (Real.sin θ) ^ m) a
    rw [zero_add] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont.intervalIntegrable (μ := volume) _ _)
      ((hcont.comp (continuous_add_const a)).intervalIntegrable (μ := volume) _ _) fun θ hθ ↦ ?_
    have ha_nn : 0 ≤ a := by dsimp [a]; positivity
    have htop_pi2 : θ + a ≤ Real.pi / 2 := by
      dsimp only [a, K] at hθ ⊢
      have hj1 : (j : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hj
      have h2L : (((2 * L : ℕ) : ℝ)) = 2 * (L : ℝ) := by push_cast; ring
      rw [h2L] at hθ ⊢
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      calc θ + Real.pi * (j : ℝ) / (2 * (L : ℝ))
          ≤ Real.pi / (2 * (L : ℝ)) + Real.pi * (j : ℝ) / (2 * (L : ℝ)) :=
            add_le_add_left hθ.2 _
        _ = Real.pi * ((j : ℝ) + 1) / (2 * (L : ℝ)) := by ring
        _ ≤ Real.pi * (L : ℝ) / (2 * (L : ℝ)) :=
            div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
        _ = Real.pi / 2 := by field_simp [hL_pos.ne']
    exact pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [Real.pi_pos]⟩)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hθ.1]) htop_pi2
        (by linarith)) m
  rw [colatitudeCDF_sub_eq]
  have hband_int : ∫ θ in (0 : ℝ)..(Real.pi / K), (Real.sin θ) ^ m ≤
      ∫ θ in (Real.pi * (k : ℝ) / K)..(Real.pi * ((k : ℝ) + 1) / K), (Real.sin θ) ^ m := by
    by_cases hkL : k < L
    · exact hlower_half k hkL
    · set j := 2 * L - 1 - k
      have hjL : j < L := by omega
      have hsub := intervalIntegral.integral_comp_sub_left
        (a := Real.pi * (k : ℝ) / K) (b := Real.pi * ((k : ℝ) + 1) / K)
        (fun θ ↦ (Real.sin θ) ^ m) Real.pi
      simp only [Real.sin_pi_sub] at hsub
      have h_end1 : Real.pi - Real.pi * ((k : ℝ) + 1) / K = Real.pi * (j : ℝ) / K := by
        have hnat : k + 1 + j = 2 * L := by omega
        have hreal : (k : ℝ) + 1 + (j : ℝ) = K := by dsimp [K]; exact_mod_cast hnat
        rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hK_pos.ne']
        linear_combination Real.pi * hreal.symm
      have h_end2 : Real.pi - Real.pi * (k : ℝ) / K = Real.pi * ((j : ℝ) + 1) / K := by
        have hnat : k + (j + 1) = 2 * L := by omega
        have hreal : (k : ℝ) + ((j : ℝ) + 1) = K := by dsimp [K]; exact_mod_cast hnat
        rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hK_pos.ne']
        linear_combination Real.pi * hreal.symm
      rw [h_end1, h_end2] at hsub
      rw [hsub]
      exact hlower_half j hjL
  have hmul := mul_le_mul_of_nonneg_left (hpolar.trans hband_int) hc_pos.le
  linarith

private lemma exists_mem_adjacent_Icc {K : ℕ} (hK : 1 ≤ K) {β : ℕ → ℝ}
    (h0 : β 0 = 0) (hpi : β K = Real.pi) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    ∃ k < K, θ ∈ Set.Icc (β k) (β (k + 1)) := by
  have hex : ∀ r : ℕ, 1 ≤ r → r ≤ K → θ ∈ Set.Icc (β 0) (β r) →
      ∃ k < r, θ ∈ Set.Icc (β k) (β (k + 1)) := by
    intro r
    induction r with
    | zero => intro h1; omega
    | succ r ih =>
      intro _ hr hθr
      by_cases hr0 : r = 0
      · subst hr0; exact ⟨0, Nat.zero_lt_one, hθr⟩
      · by_cases hle_r : θ ≤ β r
        · obtain ⟨k, hkr, hk_mem⟩ := ih (by omega) (by omega) ⟨hθr.1, hle_r⟩
          exact ⟨k, by omega, hk_mem⟩
        · exact ⟨r, Nat.lt_succ_self r, ⟨le_of_not_ge hle_r, hθr.2⟩⟩
  exact hex K hK le_rfl (by rwa [h0, hpi])

/-- Equal-measure colatitude slab partition of $S^{m+1}$ into $N \ge 1$ cells of geodesic norm at
most $\pi$ (used for bounded $N$). -/
theorem exists_slab_partition (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ R : Fin N → Set (UnitSphere (m + 1)),
      IsAreaRegularPartition (m + 1) N R ∧ partitionNorm R ≤ Real.pi := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq : ∀ j : ℕ, j ≤ N →
      ∃ β ∈ Set.Icc 0 Real.pi, colatitudeCDF m β = (j : ℝ) / (N : ℝ) :=
    fun j hj ↦ exists_colatitude_quantile m
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hN_pos.le⟩
  let β : ℕ → ℝ := fun j ↦
    if j = 0 then 0
    else if j = N then Real.pi
    else if hle : j ≤ N then Classical.choose (hq j hle)
    else Real.pi
  have hβ_spec : ∀ j : ℕ, j ≤ N → β j ∈ Set.Icc 0 Real.pi ∧
      colatitudeCDF m (β j) = (j : ℝ) / (N : ℝ) := by
    intro j hj
    dsimp only [β]
    split_ifs with hj0 hjN
    · subst hj0; exact ⟨⟨le_rfl, Real.pi_pos.le⟩, by simp⟩
    · subst hjN; exact ⟨⟨Real.pi_pos.le, le_rfl⟩, by rw [colatitudeCDF_pi, div_self hN_pos.ne']⟩
    · exact Classical.choose_spec (hq j hj)
  have hβ_mono : ∀ j : ℕ, j < N → β j ≤ β (j + 1) := by
    intro j hj
    obtain ⟨hm1, hv1⟩ := hβ_spec j hj.le
    obtain ⟨hm2, hv2⟩ := hβ_spec (j + 1) (by omega)
    by_contra hgt; push Not at hgt
    have hlt := strictMonoOn_colatitudeCDF m hm2 hm1 hgt
    rw [hv1, hv2, div_lt_div_iff_of_pos_right hN_pos] at hlt
    have : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
    linarith
  let R : Fin N → Set (UnitSphere (m + 1)) := fun i ↦
    collarCell Set.univ (β i.val) (β (i.val + 1))
  have hclosed : ∀ i, IsClosed (R i) := fun _ ↦ isClosed_collarCell isClosed_univ _ _
  have hcover : ⋃ i, R i = Set.univ := by
    have huniv_0pi : collarCell (m := m) Set.univ 0 Real.pi = Set.univ := by
      rw [collarCell_univ_eq_slab le_rfl Real.pi_pos.le le_rfl, Real.cos_pi, Real.cos_zero]
      ext y
      simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
      exact abs_le.mp ((PiLp.norm_apply_le y.val (Fin.last (m + 1))).trans
        (le_of_eq (mem_sphere_zero_iff_norm.mp y.property)))
    rw [← huniv_0pi]
    ext y
    simp only [R, collarCell_def, Set.mem_iUnion, Set.mem_image, Set.mem_prod,
      Set.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨u, θ⟩, hθ, rfl⟩
      exact ⟨(u, θ), ⟨(hβ_spec i.val i.isLt.le).1.1.trans hθ.1,
        hθ.2.trans (hβ_spec (i.val + 1) i.isLt).1.2⟩, rfl⟩
    · rintro ⟨⟨u, θ⟩, hθ, rfl⟩
      have hβ0 : β 0 = 0 := by simp [β]
      have hβN : β N = Real.pi := by simp [β, (show N ≠ 0 by omega)]
      obtain ⟨k, hkN, hk_mem⟩ := exists_mem_adjacent_Icc hN hβ0 hβN hθ
      exact ⟨⟨k, hkN⟩, (u, θ), hk_mem, rfl⟩
  have hmeas : ∀ i : Fin N, (sphereProbMeasure (m + 1)).real (R i) = (N : ℝ)⁻¹ := by
    intro i
    dsimp only [R]
    rw [measureReal_collarSlab (hβ_spec i.val i.isLt.le).1.1 (hβ_mono i.val i.isLt)
      (hβ_spec (i.val + 1) i.isLt).1.2, (hβ_spec (i.val + 1) i.isLt).2, (hβ_spec i.val i.isLt.le).2]
    push_cast
    ring
  refine ⟨R, isAreaRegularPartition_of_closed_cover_measureReal hN hclosed hcover hmeas, ?_⟩
  rw [partitionNorm_le_iff hN]
  exact fun i ↦ cellGeodesicDiam_le_pi (R i)

/-! ### 2. Kuijlaars–Saff Rounded Collar Grid and Inductive Step -/

private lemma rounded_cumulative_counts (m : ℕ) {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L)
    (hK_pow : (((2 * L : ℕ) : ℝ)) ^ (m + 1) ≤
      Real.pi * sphereZonalNormConst (m + 2) / 8 * (N : ℝ)) :
    ∃ (M : ℕ → ℕ),
      M 0 = 0 ∧ M (2 * L) = N ∧
      (∀ j ≤ 2 * L, M j ≤ N) ∧
      (∀ j ≤ 2 * L,
        |(M j : ℝ) - (N : ℝ) *
          colatitudeCDF m (Real.pi * (j : ℝ) / ((2 * L : ℕ) : ℝ))| ≤ 1 / 2) ∧
      (∀ k < 2 * L,
        4 ≤ (N : ℝ) *
          (colatitudeCDF m (Real.pi * (((k + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) -
            colatitudeCDF m (Real.pi * (k : ℝ) / ((2 * L : ℕ) : ℝ)))) ∧
      (∀ k < 2 * L, 3 ≤ M (k + 1) - M k) ∧
      (∀ k < 2 * L,
        (3 / 4 : ℝ) * ((N : ℝ) *
          (colatitudeCDF m (Real.pi * (((k + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) -
            colatitudeCDF m (Real.pi * (k : ℝ) / ((2 * L : ℕ) : ℝ)))) ≤
          ((M (k + 1) - M k : ℕ) : ℝ)) ∧
      (∑ k : Fin (2 * L), (M (k.val + 1) - M k.val) = N) := by
  let K_nat := 2 * L
  let K : ℝ := ((2 * L : ℕ) : ℝ)
  let α : ℕ → ℝ := fun j ↦ Real.pi * (j : ℝ) / K
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hband_ge4 : ∀ k < K_nat,
      4 ≤ (N : ℝ) * (colatitudeCDF m (α (k + 1)) - colatitudeCDF m (α k)) := by
    intro k hk
    have hlb := colatitudeCDF_even_band_lower_bound m hL k hk
    have hmul := mul_le_mul_of_nonneg_left hlb hN_pos.le
    have hK_pow_pos : 0 < K ^ (m + 1) := pow_pos hK_pos (m + 1)
    have h4 : 4 ≤ (N : ℝ) *
        (Real.pi * sphereZonalNormConst (m + 2) / 2 * (K⁻¹) ^ (m + 1)) := by
      have heq : (N : ℝ) *
          (Real.pi * sphereZonalNormConst (m + 2) / 2 * (K⁻¹) ^ (m + 1)) =
          ((N : ℝ) * (Real.pi * sphereZonalNormConst (m + 2) / 2)) / K ^ (m + 1) := by
        rw [inv_pow]; ring
      rw [heq, le_div_iff₀ hK_pow_pos]
      dsimp [K] at hK_pow ⊢
      linarith
    exact h4.trans hmul
  let M : ℕ → ℕ := fun j ↦
    if j = 0 then 0
    else if j = K_nat then N
    else ⌊(N : ℝ) * colatitudeCDF m (α j) + 1 / 2⌋₊
  have hα_mem : ∀ j ≤ K_nat, α j ∈ Set.Icc 0 Real.pi := fun j hj ↦
    ⟨by dsimp [α]; positivity, by
      dsimp [α]; rw [div_le_iff₀ hK_pos]
      have hjK : (j : ℝ) ≤ K := by dsimp [K, K_nat] at hj ⊢; exact_mod_cast hj
      nlinarith [Real.pi_pos]⟩
  have hM_approx : ∀ j ≤ K_nat,
      |(M j : ℝ) - (N : ℝ) * colatitudeCDF m (α j)| ≤ 1 / 2 := by
    intro j hj
    dsimp only [M]
    split_ifs with hj0 hjK
    · subst hj0; simp [α]
    · subst hjK
      have hαK : α K_nat = Real.pi := by
        dsimp [α]; exact mul_div_cancel_right₀ Real.pi hK_pos.ne'
      rw [hαK, colatitudeCDF_pi, mul_one, sub_self, abs_zero]
      norm_num
    · have hα_nn : 0 ≤ colatitudeCDF m (α j) := by
        rcases eq_or_lt_of_le (hα_mem j hj).1 with heq | hlt
        · rw [← heq, colatitudeCDF_zero]
        · exact (colatitudeCDF_zero m ▸
            strictMonoOn_colatitudeCDF m ⟨le_rfl, Real.pi_pos.le⟩ (hα_mem j hj) hlt).le
      have hfl_le := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) * colatitudeCDF m (α j) + 1 / 2)
      have hfl_gt := (Nat.lt_floor_add_one ((N : ℝ) * colatitudeCDF m (α j) + 1 / 2)).le
      rw [abs_le]; constructor <;> linarith
  have hm_props : ∀ k < K_nat,
      3 ≤ M (k + 1) - M k ∧
        (3 / 4 : ℝ) * ((N : ℝ) * (colatitudeCDF m (α (k + 1)) - colatitudeCDF m (α k))) ≤
          ((M (k + 1) - M k : ℕ) : ℝ) := by
    intro k hk
    have ha1 := (abs_le.mp (hM_approx k hk.le)).2
    have ha2 := (abs_le.mp (hM_approx (k + 1) hk)).1
    have hge4 := hband_ge4 k hk
    have hle_nat : M k ≤ M (k + 1) := by
      have : (M k : ℝ) ≤ (M (k + 1) : ℝ) := by linarith
      exact_mod_cast this
    have hcast : ((M (k + 1) - M k : ℕ) : ℝ) = (M (k + 1) : ℝ) - (M k : ℝ) :=
      Nat.cast_sub hle_nat
    have hge3 : 3 ≤ M (k + 1) - M k := by
      have : (3 : ℝ) ≤ ((M (k + 1) - M k : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨hge3, by linarith⟩
  have hm_sum : ∑ k : Fin K_nat, (M (k.val + 1) - M k.val) = N := by
    have htelesc : ∀ r ≤ K_nat, (∑ k : Fin r, (M (k.val + 1) - M k.val)) = M r - M 0 := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Fin.sum_univ_castSucc]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h0 : M 0 = 0 := by simp [M]
        have hstep : 3 ≤ M (r + 1) - M r := (hm_props r hr).1
        omega
    have hL0 : L ≠ 0 := by omega
    simpa [M, K_nat, hL0] using htelesc K_nat le_rfl
  have hM_le_N : ∀ j ≤ K_nat, M j ≤ N := by
    have hmono : ∀ r ≤ K_nat, M r ≤ M K_nat := by
      intro r hr
      induction h : K_nat - r generalizing r with
      | zero =>
        have hrK : r = K_nat := by omega
        rw [hrK]
      | succ d ih =>
        have hr_lt : r < K_nat := by omega
        have hstep : 3 ≤ M (r + 1) - M r := (hm_props r hr_lt).1
        have hle1 : M r ≤ M (r + 1) := by omega
        exact hle1.trans (ih (r + 1) (by omega) (by omega))
    have hMK : M K_nat = N := by
      have hL0 : L ≠ 0 := by omega
      simp [M, K_nat, hL0]
    exact fun j hj ↦ (hmono j hj).trans hMK.le
  exact ⟨M, by simp [M], by
      have hL0 : L ≠ 0 := by omega
      simp [M, K_nat, hL0], hM_le_N, hM_approx, hband_ge4,
    fun k hk ↦ (hm_props k hk).1, fun k hk ↦ (hm_props k hk).2, hm_sum⟩

private lemma kuijlaarsSaff_band_grid (m : ℕ) {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L)
    (hK_pow : (((2 * L : ℕ) : ℝ)) ^ (m + 1) ≤
      Real.pi * sphereZonalNormConst (m + 2) / 8 * (N : ℝ)) :
    ∃ (m_cnt : Fin (2 * L) → ℕ) (β : ℕ → ℝ),
      (∑ k : Fin (2 * L), m_cnt k = N) ∧
      (∀ k : Fin (2 * L), 3 ≤ m_cnt k) ∧
      (∀ k : Fin (2 * L),
        (3 / 4 : ℝ) * ((N : ℝ) *
          (colatitudeCDF m (Real.pi * (((k.val + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) -
            colatitudeCDF m (Real.pi * (k.val : ℝ) / ((2 * L : ℕ) : ℝ)))) ≤
          (m_cnt k : ℝ)) ∧
      β 0 = 0 ∧ β (2 * L) = Real.pi ∧
      (∀ j ≤ 2 * L, β j ∈ Set.Icc 0 Real.pi) ∧
      (∀ k : Fin (2 * L), β k.val ≤ β (k.val + 1)) ∧
      (∀ k : Fin (2 * L), colatitudeCDF m (β (k.val + 1)) - colatitudeCDF m (β k.val) =
        (m_cnt k : ℝ) / (N : ℝ)) ∧
      (∀ (k : Fin (2 * L)) {θ₁ θ₂ : ℝ},
        θ₁ ∈ Set.Icc (min (Real.pi * (k.val : ℝ) / ((2 * L : ℕ) : ℝ)) (β k.val))
          (max (Real.pi * (((k.val + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) (β (k.val + 1))) →
        θ₂ ∈ Set.Icc (min (Real.pi * (k.val : ℝ) / ((2 * L : ℕ) : ℝ)) (β k.val))
          (max (Real.pi * (((k.val + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) (β (k.val + 1))) →
        θ₂ - θ₁ ≤ 3 * Real.pi / ((2 * L : ℕ) : ℝ)) := by
  obtain ⟨M, hM0, hMK, hM_le_N, hM_approx, hband_ge4, hm_ge3, hm_lb, hm_sum⟩ :=
    rounded_cumulative_counts m hN hL hK_pow
  let K_nat := 2 * L
  let K : ℝ := ((2 * L : ℕ) : ℝ)
  let α : ℕ → ℝ := fun j ↦ Real.pi * (j : ℝ) / K
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hα_mem : ∀ j ≤ K_nat, α j ∈ Set.Icc 0 Real.pi := fun j hj ↦
    ⟨by dsimp [α]; positivity, by
      dsimp [α]; rw [div_le_iff₀ hK_pos]
      have hjK : (j : ℝ) ≤ K := by dsimp [K, K_nat] at hj ⊢; exact_mod_cast hj
      nlinarith [Real.pi_pos]⟩
  let m_cnt : Fin K_nat → ℕ := fun k ↦ M (k.val + 1) - M k.val
  have hm_cast : ∀ k : Fin K_nat, (m_cnt k : ℝ) = (M (k.val + 1) : ℝ) - (M k.val : ℝ) := fun k ↦
    Nat.cast_sub (by have := hm_ge3 k.val k.isLt; omega)
  have hqβ : ∀ j ≤ K_nat, ∃ b ∈ Set.Icc 0 Real.pi, colatitudeCDF m b = (M j : ℝ) / (N : ℝ) :=
    fun j hj ↦ exists_colatitude_quantile m
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hM_le_N j hj) hN_pos.le⟩
  let β : ℕ → ℝ := fun j ↦
    if j = 0 then 0
    else if j = K_nat then Real.pi
    else if hle : j ≤ K_nat then Classical.choose (hqβ j hle)
    else Real.pi
  have hβ_spec : ∀ j ≤ K_nat, β j ∈ Set.Icc 0 Real.pi ∧
      colatitudeCDF m (β j) = (M j : ℝ) / (N : ℝ) := by
    intro j hj
    dsimp only [β]
    split_ifs with hj0 hjK
    · subst hj0; exact ⟨⟨le_rfl, Real.pi_pos.le⟩, by simp [hM0]⟩
    · subst hjK
      exact ⟨⟨Real.pi_pos.le, le_rfl⟩, by rw [colatitudeCDF_pi, hMK, div_self hN_pos.ne']⟩
    · exact Classical.choose_spec (hqβ j hj)
  have hβ_mono : ∀ k : Fin K_nat, β k.val ≤ β (k.val + 1) := by
    intro k
    obtain ⟨hm1, hv1⟩ := hβ_spec k.val k.isLt.le
    obtain ⟨hm2, hv2⟩ := hβ_spec (k.val + 1) k.isLt
    by_contra hgt; push Not at hgt
    have hlt := strictMonoOn_colatitudeCDF m hm2 hm1 hgt
    rw [hv1, hv2, div_lt_div_iff_of_pos_right hN_pos] at hlt
    have hc := hm_cast k
    have h3 : (3 : ℝ) ≤ (m_cnt k : ℝ) := by exact_mod_cast hm_ge3 k.val k.isLt
    linarith
  have hβ_sandwich : ∀ j ≤ K_nat, α (j - 1) ≤ β j ∧ β j ≤ α (min K_nat (j + 1)) := by
    intro j hj
    obtain ⟨hβm, hβv⟩ := hβ_spec j hj
    constructor
    · by_cases hj0 : j = 0
      · subst hj0; simp [α, β]
      · have hj1_lt : j - 1 < K_nat := by omega
        have hband := hband_ge4 (j - 1) hj1_lt
        rw [show j - 1 + 1 = j by omega] at hband
        have happr := (abs_le.mp (hM_approx j hj)).1
        have hF_lt : colatitudeCDF m (α (j - 1)) < colatitudeCDF m (β j) := by
          rw [hβv, lt_div_iff₀ hN_pos]; linarith
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hF_lt
          ((strictMonoOn_colatitudeCDF m).monotoneOn hβm (hα_mem _ hj1_lt.le) hgt.le)
    · by_cases hjK : j = K_nat
      · subst hjK
        have hαK : α K_nat = Real.pi := by
          dsimp [α]; exact mul_div_cancel_right₀ Real.pi hK_pos.ne'
        rw [min_eq_left (Nat.le_succ _), hαK]; exact hβm.2
      · have hj_lt : j < K_nat := by omega
        rw [min_eq_right hj_lt]
        have hband := hband_ge4 j hj_lt
        have happr := (abs_le.mp (hM_approx j hj)).2
        have hF_lt : colatitudeCDF m (β j) < colatitudeCDF m (α (j + 1)) := by
          rw [hβv, div_lt_iff₀ hN_pos]; linarith
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hF_lt
          ((strictMonoOn_colatitudeCDF m).monotoneOn (hα_mem _ hj_lt) hβm hgt.le)
  refine ⟨m_cnt, β, hm_sum, fun k ↦ hm_ge3 k.val k.isLt, fun k ↦ hm_lb k.val k.isLt,
    by simp [β], by
      have hL0 : L ≠ 0 := by omega
      simp [β, K_nat, hL0], fun j hj ↦ (hβ_spec j hj).1, hβ_mono,
    fun k ↦ by rw [(hβ_spec (k.val +
        1) k.isLt).2, (hβ_spec k.val k.isLt.le).2, ← sub_div, hm_cast k],
    fun k θ₁ θ₂ hθ₁ hθ₂ ↦ ?_⟩
  have hlo : α (k.val - 1) ≤ min (α k.val) (β k.val) :=
    le_min (by
      dsimp [α]; refine div_le_div_of_nonneg_right ?_ hK_pos.le
      have : ((k.val - 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.sub_le k.val 1
      nlinarith [Real.pi_pos]) (hβ_sandwich k.val k.isLt.le).1
  have hhi : max (α (k.val + 1)) (β (k.val + 1)) ≤ α (k.val + 2) := by
    refine max_le (by dsimp [α]; refine div_le_div_of_nonneg_right ?_ hK_pos.le
                      push_cast; nlinarith [Real.pi_pos])
      (((hβ_sandwich (k.val + 1) k.isLt).2).trans ?_)
    dsimp [α]; refine div_le_div_of_nonneg_right ?_ hK_pos.le
    have : ((min K_nat (k.val + 2) : ℕ) : ℝ) ≤ ((k.val + 2 : ℕ) : ℝ) :=
      by exact_mod_cast min_le_right K_nat (k.val + 2)
    nlinarith [Real.pi_pos]
  have hdiff_grid : α (k.val + 2) - α (k.val - 1) ≤ 3 * Real.pi / K := by
    dsimp only [α]
    have hsub_idx : ((k.val + 2 : ℕ) : ℝ) - ((k.val - 1 : ℕ) : ℝ) ≤ 3 := by
      by_cases hk0 : k.val = 0
      · simp [hk0]; norm_num
      · have h1 : ((k.val - 1 : ℕ) : ℝ) + 1 = (k.val : ℝ) :=
          by exact_mod_cast (show k.val - 1 + 1 = k.val by omega)
        push_cast; linarith
    calc Real.pi * ((k.val + 2 : ℕ) : ℝ) / K - Real.pi * ((k.val - 1 : ℕ) : ℝ) / K
        = Real.pi * (((k.val + 2 : ℕ) : ℝ) - ((k.val - 1 : ℕ) : ℝ)) / K := by ring
      _ ≤ Real.pi * 3 / K := div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hK_pos.le
      _ = 3 * Real.pi / K := by ring
  change θ₂ - θ₁ ≤ 3 * Real.pi / K
  change θ₁ ∈ Set.Icc (min (α k.val) (β k.val)) (max (α (k.val + 1)) (β (k.val + 1))) at hθ₁
  change θ₂ ∈ Set.Icc (min (α k.val) (β k.val)) (max (α (k.val + 1)) (β (k.val + 1))) at hθ₂
  linarith [hθ₁.1, hθ₂.2]

private lemma caseB_rpow_cancel {m m_k N : ℕ} (hm : 1 ≤ m) (hmk : 3 ≤ m_k) (hN : 1 ≤ N)
    {c₀ γ K S_k : ℝ} (hc₀ : 0 < c₀) (hγ : 0 < γ) (hK : 0 < K) (hSk : 0 < S_k)
    (hK_le : K ≤ 2 * γ * (N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))
    (hm_Sk_lb : (3 * Real.pi * c₀ / (4 * (2 : ℝ) ^ m)) * ((N : ℝ) / K) * S_k ^ m ≤ (m_k : ℝ)) :
    let C_low : ℝ := (3 * Real.pi * c₀ / (4 * (2 : ℝ) ^ m)) ^ ((1 : ℝ) / (m : ℝ))
    S_k * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) ≤
      C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) *
        ((N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))⁻¹ := by
  intro C_low
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos_cast : (0 : ℝ) < (m_k : ℝ) := by positivity
  have hC_low_pos : 0 < C_low := by dsimp [C_low]; positivity
  set rN : ℝ := (N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hrN_pos : 0 < rN := by positivity
  have hrpow_lb : C_low * ((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)) * S_k ≤
      (m_k : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hpow_le := Real.rpow_le_rpow (by positivity) hm_Sk_lb
      (by positivity : 0 ≤ (1 : ℝ) / (m : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast S_k m, ← Real.rpow_mul hSk.le,
      mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hpow_le
    exact hpow_le
  have h1 : S_k * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) ≤
      C_low⁻¹ * (K / (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hm_rpow_pos : 0 < (m_k : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by positivity
    have hNK_pos : 0 < ((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)) := by positivity
    have hcancel : (m_k : ℝ) ^ ((1 : ℝ) / (m : ℝ)) *
        (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) = 1 := by
      rw [neg_div, Real.rpow_neg hm_pos_cast.le, mul_inv_cancel₀ hm_rpow_pos.ne']
    have hNK_inv : (((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)))⁻¹ =
        (K / (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hmul : C_low * ((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)) *
        (S_k * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) ≤ 1 := by
      calc C_low * ((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)) *
            (S_k * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))
          = (C_low * ((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)) * S_k) *
              (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by ring
        _ ≤ (m_k : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hrpow_lb (by positivity)
        _ = 1 := hcancel
    have hmul2 := mul_le_mul_of_nonneg_left hmul
      (mul_nonneg (inv_nonneg.mpr hC_low_pos.le) (inv_nonneg.mpr hNK_pos.le))
    have h_lhs : C_low⁻¹ * (((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)))⁻¹ *
        (C_low * ((N : ℝ) / K) ^ ((1 : ℝ) / (m : ℝ)) *
          (S_k * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))) =
        S_k * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
      field_simp [hC_low_pos.ne', hNK_pos.ne']
    rw [mul_one, h_lhs, hNK_inv] at hmul2
    exact hmul2
  have hKN_le : (K / (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹ := by
    have hdiv_le : K / (N : ℝ) ≤ (2 * γ) * (rN / (N : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hK_le hN_pos.le
    have hrpow1 : (K / (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
        ((2 * γ) * (rN / (N : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow1
    have hrN_ratio : (rN / (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) = rN⁻¹ := by
      dsimp only [rN]
      have hN1 : (N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) / (N : ℝ) =
          (N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos, sub_eq_add_neg]
      rw [hN1, ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
      congr 1
      field_simp [hm_pos.ne', hm1_pos.ne']
      push_cast; ring
    rwa [hrN_ratio] at hrpow1
  calc S_k * (m_k : ℝ) ^ (-(1 : ℝ) / (m : ℝ))
      ≤ C_low⁻¹ * (K / (N : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := h1
    _ ≤ C_low⁻¹ * ((2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹) :=
        mul_le_mul_of_nonneg_left hKN_le (by positivity)
    _ = C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹ := by ring

private lemma collarSubdivision_isAreaRegularPartition {m N K_nat : ℕ} (hN : 1 ≤ N)
    (hK : 1 ≤ K_nat) {m_cnt : Fin K_nat → ℕ} {β : ℕ → ℝ}
    (hm_ge3 : ∀ k : Fin K_nat, 3 ≤ m_cnt k) (hβ0 : β 0 = 0) (hβK : β K_nat = Real.pi)
    (hβ_Icc : ∀ j ≤ K_nat, β j ∈ Set.Icc 0 Real.pi) (hβ_mono : ∀ k : Fin K_nat, β k.val ≤
        β (k.val + 1))
    (hβ_diff_cdf : ∀ k : Fin K_nat, colatitudeCDF m (β (k.val + 1)) - colatitudeCDF m (β k.val) =
      (m_cnt k : ℝ) / (N : ℝ))
    (Q : ∀ k : Fin K_nat, Fin (m_cnt k) → Set (UnitSphere m))
    (hQ : ∀ k : Fin K_nat, IsAreaRegularPartition m (m_cnt k) (Q k))
    (σv : (Σ k : Fin K_nat, Fin (m_cnt k)) ≃ Fin N) :
    IsAreaRegularPartition (m + 1) N (fun i ↦
      let kr := σv.symm i
      collarCell (Q kr.1 kr.2) (β kr.1.val) (β (kr.1.val + 1))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let R : Fin N → Set (UnitSphere (m + 1)) := fun i ↦
    let kr := σv.symm i
    collarCell (Q kr.1 kr.2) (β kr.1.val) (β (kr.1.val + 1))
  have hclosed : ∀ i, IsClosed (R i) := fun i ↦
    isClosed_collarCell ((hQ (σv.symm i).1).isClosed_cell (σv.symm i).2) _ _
  have hcover : ⋃ i, R i = Set.univ := by
    have huniv_0pi : collarCell (m := m) Set.univ 0 Real.pi = Set.univ := by
      rw [collarCell_univ_eq_slab le_rfl Real.pi_pos.le le_rfl, Real.cos_pi, Real.cos_zero]
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact abs_le.mp ((PiLp.norm_apply_le y.val (Fin.last (m + 1))).trans
        (le_of_eq (mem_sphere_zero_iff_norm.mp y.property)))
    rw [← huniv_0pi]; ext y
    simp only [R, collarCell_def, Set.mem_iUnion, Set.mem_image, Set.mem_prod,
      Set.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨u, θ⟩, ⟨_, hθ⟩, rfl⟩
      set k := (σv.symm i).1
      exact ⟨(u, θ), ⟨(hβ_Icc k.val k.isLt.le).1.trans hθ.1, hθ.2.trans (hβ_Icc _ k.isLt).2⟩, rfl⟩
    · rintro ⟨⟨u, θ⟩, hθ, rfl⟩
      obtain ⟨k_nat, hk_lt, hk_mem⟩ := exists_mem_adjacent_Icc hK hβ0 hβK hθ
      let k : Fin K_nat := ⟨k_nat, hk_lt⟩
      have hu_mem : u ∈ ⋃ r : Fin (m_cnt k), Q k r := by
        rw [(hQ k).iUnion_eq_univ]; trivial
      obtain ⟨r, hr_mem⟩ := Set.mem_iUnion.mp hu_mem
      refine ⟨σv ⟨k, r⟩, (u, θ), ?_, rfl⟩
      dsimp only; rw [Equiv.symm_apply_apply]; exact ⟨hr_mem, hk_mem⟩
  have hmeas : ∀ i : Fin N, (sphereProbMeasure (m + 1)).real (R i) = (N : ℝ)⁻¹ := by
    intro i
    dsimp only [R]
    set k := (σv.symm i).1
    set r := (σv.symm i).2
    have hmk_pos : (0 : ℝ) < (m_cnt k : ℝ) := by have := hm_ge3 k; positivity
    rw [measureReal_collarCell ((hQ k).isClosed_cell r)
      (hβ_Icc k.val k.isLt.le).1 (hβ_mono k) (hβ_Icc _ k.isLt).2,
      (hQ k).measureReal_eq r, hβ_diff_cdf k]
    field_simp [hmk_pos.ne', hN_pos.ne']
  exact isAreaRegularPartition_of_closed_cover_measureReal hN hclosed hcover hmeas

private lemma collarCell_diam_case_split {m N L : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {B_m γ : ℝ} (hBm : 0 < B_m) (hγ_pos : 0 < γ)
    (hK_le : (((2 * L : ℕ) : ℝ)) ≤ 2 * γ * (N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))
    (hK_inv_le : (((2 * L : ℕ) : ℝ))⁻¹ ≤
      (3 / (4 * γ)) * ((N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))⁻¹)
    {m_cnt : Fin (2 * L) → ℕ} {β : ℕ → ℝ} (hL_ge2 : 2 ≤ L)
    (hm_ge3 : ∀ k : Fin (2 * L), 3 ≤ m_cnt k)
    (hm_lb : ∀ k : Fin (2 * L),
      (3 / 4 : ℝ) * ((N : ℝ) *
        (colatitudeCDF m (Real.pi * (((k.val + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) -
          colatitudeCDF m (Real.pi * (k.val : ℝ) / ((2 * L : ℕ) : ℝ)))) ≤ (m_cnt k : ℝ))
    (hβ_Icc : ∀ j ≤ 2 * L, β j ∈ Set.Icc 0 Real.pi)
    (hβ_mono : ∀ k : Fin (2 * L), β k.val ≤ β (k.val + 1))
    (hspan_le : ∀ (k : Fin (2 * L)) {θ₁ θ₂ : ℝ},
      θ₁ ∈ Set.Icc (min (Real.pi * (k.val : ℝ) / ((2 * L : ℕ) : ℝ)) (β k.val))
        (max (Real.pi * (((k.val + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) (β (k.val + 1))) →
      θ₂ ∈ Set.Icc (min (Real.pi * (k.val : ℝ) / ((2 * L : ℕ) : ℝ)) (β k.val))
        (max (Real.pi * (((k.val + 1 : ℕ) : ℝ)) / ((2 * L : ℕ) : ℝ)) (β (k.val + 1))) →
      θ₂ - θ₁ ≤ 3 * Real.pi / ((2 * L : ℕ) : ℝ))
    {k : Fin (2 * L)} {Q_kr : Set (UnitSphere m)}
    (hdiam_Q : cellGeodesicDiam Q_kr ≤ B_m * (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) :
    let c₀ := sphereZonalNormConst (m + 2)
    let C_low := (3 * Real.pi * c₀ / (4 * (2 : ℝ) ^ m)) ^ ((1 : ℝ) / (m : ℝ))
    let B_caseA := (3 * Real.pi + 3 * Real.pi ^ 2 * B_m) * (3 / (4 * γ))
    let B_caseB := 3 * Real.pi * (3 / (4 * γ)) +
      (Real.pi / 2) * B_m * C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ))
    cellGeodesicDiam (collarCell Q_kr (β k.val) (β (k.val + 1))) ≤
      max B_caseA B_caseB * ((N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))⁻¹ := by
  intro c₀ C_low B_caseA B_caseB
  have hc₀_pos : 0 < c₀ := sphereZonalNormConst_pos (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set rN : ℝ := (N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  let K : ℝ := ((2 * L : ℕ) : ℝ)
  have h2L_pos : 0 < 2 * L := by omega
  have hK_pos : 0 < K := Nat.cast_pos.mpr h2L_pos
  let α : ℕ → ℝ := fun j ↦ Real.pi * (j : ℝ) / K
  obtain ⟨θ_star, hθ_star_mem, hθ_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (hβ_mono k))
      Real.continuous_sin.continuousOn
  set S_k := Real.sin θ_star
  have hSk_nn : 0 ≤ S_k := Real.sin_nonneg_of_mem_Icc
    ⟨(hβ_Icc k.val k.isLt.le).1.trans hθ_star_mem.1, hθ_star_mem.2.trans (hβ_Icc _ k.isLt).2⟩
  have hdiam_cell := cellGeodesicDiam_collarCell_le Q_kr
    (hβ_Icc k.val k.isLt.le).1 (hβ_mono k) (hβ_Icc _ k.isLt).2 hSk_nn (fun θ hθ ↦ hθ_star_max hθ)
  have hβ_diff : β (k.val + 1) - β k.val ≤ 3 * Real.pi / K :=
    hspan_le k ⟨min_le_right _ _, (hβ_mono k).trans (le_max_right _ _)⟩
      ⟨(min_le_right _ _).trans (hβ_mono k), le_max_right _ _⟩
  by_cases hSk_small : S_k ≤ 6 * Real.pi / K
  · have hm_rpow_le1 : (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) ≤ 1 := by
      have h1_le_m : (1 : ℝ) ≤ (m_cnt k : ℝ) := by
        have := hm_ge3 k; exact_mod_cast (show 1 ≤ m_cnt k by omega)
      rw [neg_div, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1_le_m (by positivity))
    have hlat_A : (Real.pi / 2) * S_k * cellGeodesicDiam Q_kr ≤
        3 * Real.pi ^ 2 * B_m * K⁻¹ := by
      have hQ_le : cellGeodesicDiam Q_kr ≤ B_m :=
        hdiam_Q.trans (mul_le_of_le_one_right hBm.le hm_rpow_le1)
      calc (Real.pi / 2) * S_k * cellGeodesicDiam Q_kr
          ≤ (Real.pi / 2) * (6 * Real.pi / K) * B_m := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hSk_small (by positivity))
              hQ_le (cellGeodesicDiam_nonneg _) (by positivity)
        _ = 3 * Real.pi ^ 2 * B_m * K⁻¹ := by ring
    have htot_A : cellGeodesicDiam (collarCell Q_kr (β k.val) (β (k.val + 1))) ≤
        B_caseA * rN⁻¹ := by
      calc cellGeodesicDiam (collarCell Q_kr (β k.val) (β (k.val + 1)))
          ≤ (3 * Real.pi / K) + 3 * Real.pi ^ 2 * B_m * K⁻¹ :=
            hdiam_cell.trans (add_le_add hβ_diff hlat_A)
        _ = (3 * Real.pi + 3 * Real.pi ^ 2 * B_m) * K⁻¹ := by ring
        _ ≤ (3 * Real.pi + 3 * Real.pi ^ 2 * B_m) * ((3 / (4 * γ)) * rN⁻¹) :=
            mul_le_mul_of_nonneg_left hK_inv_le (by positivity)
        _ = B_caseA * rN⁻¹ := by dsimp only [B_caseA]; ring
    exact htot_A.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hSk_small
    have hSk_pos : 0 < S_k := lt_trans (by positivity) hSk_small
    have hα_le : α k.val ≤ α (k.val + 1) := by
      dsimp [α]; refine div_le_div_of_nonneg_right ?_ hK_pos.le
      push_cast; nlinarith [Real.pi_pos]
    have hsin_band : ∀ θ ∈ Set.Icc (α k.val) (α (k.val + 1)), S_k / 2 ≤ Real.sin θ := by
      intro θ hθ
      have hθ_in : θ ∈ Set.Icc (min (α k.val) (β k.val)) (max (α (k.val + 1)) (β (k.val + 1))) :=
        ⟨(min_le_left _ _).trans hθ.1, hθ.2.trans (le_max_left _ _)⟩
      have hstar_in : θ_star ∈
          Set.Icc (min (α k.val) (β k.val)) (max (α (k.val + 1)) (β (k.val + 1))) :=
        ⟨(min_le_right _ _).trans hθ_star_mem.1, hθ_star_mem.2.trans (le_max_right _ _)⟩
      have habs_θ : |θ_star - θ| ≤ 3 * Real.pi / K :=
        abs_sub_le_iff.mpr ⟨hspan_le k hθ_in hstar_in, hspan_le k hstar_in hθ_in⟩
      have hbs : |S_k - Real.sin θ| ≤ |θ_star - θ| := by
        dsimp only [S_k]; exact Real.abs_sin_sub_sin_le θ_star θ
      have hlip : S_k - Real.sin θ ≤ 3 * Real.pi / K :=
        (le_abs_self _).trans (hbs.trans habs_θ)
      have hhalf : 3 * Real.pi / K < S_k / 2 := by
        rw [show 6 * Real.pi / K = 2 * (3 * Real.pi / K) by ring] at hSk_small
        linarith
      linarith
    have hcdf_lb : c₀ * (Real.pi / K) * (S_k / 2) ^ m ≤
        colatitudeCDF m (α (k.val + 1)) - colatitudeCDF m (α k.val) := by
      rw [colatitudeCDF_sub_eq]
      have hcont_s : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ m) := by fun_prop
      have hint_lb : ∫ _ in (α k.val)..(α (k.val + 1)), (S_k / 2) ^ m ≤
          ∫ θ in (α k.val)..(α (k.val + 1)), (Real.sin θ) ^ m :=
        intervalIntegral.integral_mono_on hα_le (intervalIntegrable_const (μ := volume))
          (hcont_s.intervalIntegrable (μ := volume) _ _) fun θ hθ ↦
            pow_le_pow_left₀ (by positivity) (hsin_band θ hθ) m
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_lb
      have hlen : α (k.val + 1) - α k.val = Real.pi / K := by dsimp [α]; push_cast; ring
      rw [hlen] at hint_lb
      have hmul := mul_le_mul_of_nonneg_left hint_lb hc₀_pos.le
      linarith
    have hm_Sk_lb : (3 * Real.pi * c₀ / (4 * (2 : ℝ) ^ m)) * ((N : ℝ) / K) * S_k ^ m ≤
        (m_cnt k : ℝ) := by
      have h1 : (3 * Real.pi * c₀ / (4 * (2 : ℝ) ^ m)) * ((N : ℝ) / K) * S_k ^ m =
          (3 / 4 : ℝ) * ((N : ℝ) * (c₀ * (Real.pi / K) * (S_k / 2) ^ m)) := by
        rw [div_pow]; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcdf_lb hN_pos.le) (by positivity)).trans (hm_lb k)
    have hSk_prod_le : S_k * (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) ≤
        C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹ :=
      caseB_rpow_cancel hm (hm_ge3 k) hN hc₀_pos hγ_pos hK_pos hSk_pos hK_le hm_Sk_lb
    have htot_B : cellGeodesicDiam (collarCell Q_kr (β k.val) (β (k.val + 1))) ≤
        B_caseB * rN⁻¹ := by
      have hlat_B : (Real.pi / 2) * S_k * cellGeodesicDiam Q_kr ≤
          (Real.pi / 2) * B_m * C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹ := by
        calc (Real.pi / 2) * S_k * cellGeodesicDiam Q_kr
            ≤ (Real.pi / 2) * S_k * (B_m * (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hdiam_Q (by positivity)
          _ = (Real.pi / 2) * B_m * (S_k * (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) := by ring
          _ ≤ (Real.pi / 2) * B_m * (C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹) :=
              mul_le_mul_of_nonneg_left hSk_prod_le (by positivity)
          _ = (Real.pi / 2) * B_m * C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹ := by ring
      have hmerid_B : β (k.val + 1) - β k.val ≤ 3 * Real.pi * (3 / (4 * γ)) * rN⁻¹ := by
        calc β (k.val + 1) - β k.val ≤ 3 * Real.pi * K⁻¹ := by rw [← div_eq_mul_inv]; exact hβ_diff
          _ ≤ 3 * Real.pi * ((3 / (4 * γ)) * rN⁻¹) :=
              mul_le_mul_of_nonneg_left hK_inv_le (by positivity)
          _ = 3 * Real.pi * (3 / (4 * γ)) * rN⁻¹ := by ring
      calc cellGeodesicDiam (collarCell Q_kr (β k.val) (β (k.val + 1)))
          ≤ 3 * Real.pi * (3 / (4 * γ)) * rN⁻¹ +
              (Real.pi / 2) * B_m * C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ)) * rN⁻¹ :=
            hdiam_cell.trans (add_le_add hmerid_B hlat_B)
        _ = B_caseB * rN⁻¹ := by dsimp only [B_caseB]; ring
    exact htot_B.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Dimension-Step Construction of Small-Diameter Area-Regular Partitions**: for $m \ge 1$, if
$S^m$ admits $n$-cell area-regular partitions of geodesic norm at most $B_m n^{-1/m}$, then
$S^{m+1}$ admits $N$-cell area-regular partitions of geodesic norm at most
$B_{m+1} N^{-1/(m+1)}$. -/
theorem exists_areaRegularPartition_succ {m : ℕ} (hm : 1 ≤ m) {B_m : ℝ} (hBm : 0 < B_m)
    (hIH : ∀ n : ℕ, 1 ≤ n → ∃ Q : Fin n → Set (UnitSphere m),
      IsAreaRegularPartition m n Q ∧ partitionNorm Q ≤ B_m * (n : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) :
    ∃ B_succ > 0, ∀ N : ℕ, 1 ≤ N → ∃ R : Fin N → Set (UnitSphere (m + 1)),
      IsAreaRegularPartition (m + 1) N R ∧
        partitionNorm R ≤ B_succ * (N : ℝ) ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  set c₀ := sphereZonalNormConst (m + 2)
  have hc₀_pos : 0 < c₀ := sphereZonalNormConst_pos (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set γ : ℝ := (1 / 2 : ℝ) * (Real.pi * c₀ / 8) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hγ_pos : 0 < γ := by positivity
  set C_low : ℝ := (3 * Real.pi * c₀ / (4 * (2 : ℝ) ^ m)) ^ ((1 : ℝ) / (m : ℝ))
  have hC_low_pos : 0 < C_low := by positivity
  set B_small : ℝ := Real.pi * (2 / γ)
  set B_caseA : ℝ := (3 * Real.pi + 3 * Real.pi ^ 2 * B_m) * (3 / (4 * γ))
  set B_caseB : ℝ := 3 * Real.pi * (3 / (4 * γ)) +
    (Real.pi / 2) * B_m * C_low⁻¹ * (2 * γ) ^ ((1 : ℝ) / (m : ℝ))
  set B_succ : ℝ := max B_small (max B_caseA B_caseB)
  refine ⟨B_succ, lt_of_lt_of_le (by positivity : 0 < B_small) (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set rN : ℝ := (N : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hrN_pos : 0 < rN := by positivity
  have hrN_inv : (N : ℝ) ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = rN⁻¹ := by
    dsimp only [rN]; rw [neg_div, Real.rpow_neg hN_pos.le]
  set L : ℕ := ⌊γ * rN⌋₊
  by_cases hL2 : L < 2
  · have hlt2 : γ * rN < 2 := (Nat.floor_lt (by positivity)).mp hL2
    have h1_le : 1 ≤ (2 / γ) * rN⁻¹ := by
      rw [show (2 / γ) * rN⁻¹ = 2 / (γ * rN) by ring, one_le_div (mul_pos hγ_pos hrN_pos)]
      linarith
    obtain ⟨R, hR_part, hR_norm⟩ := exists_slab_partition m hN
    refine ⟨R, hR_part, hR_norm.trans ?_⟩
    rw [hrN_inv]
    calc Real.pi = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * ((2 / γ) * rN⁻¹) := mul_le_mul_of_nonneg_left h1_le Real.pi_pos.le
      _ = B_small * rN⁻¹ := by dsimp only [B_small]; ring
      _ ≤ B_succ * rN⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hL_ge2 : 2 ≤ L := not_lt.mp hL2
    set K_nat : ℕ := 2 * L
    set K : ℝ := (K_nat : ℝ)
    have hK_pos : 0 < K := by dsimp [K, K_nat]; positivity
    have hK_le : K ≤ 2 * γ * rN := by
      have hL_le : (L : ℝ) ≤ γ * rN := Nat.floor_le (by positivity)
      have : K = 2 * (L : ℝ) := by dsimp [K, K_nat]; push_cast; ring
      linarith
    have hK_pow_le : K ^ (m + 1) ≤ Real.pi * c₀ / 8 * (N : ℝ) := by
      have h1 : K ^ (m + 1) ≤ (2 * γ * rN) ^ (m + 1) := pow_le_pow_left₀ hK_pos.le hK_le (m + 1)
      have h2γ : (2 * γ) ^ (m + 1) = Real.pi * c₀ / 8 := by
        dsimp only [γ]
        rw [show (2 : ℝ) * (1 / 2 * (Real.pi * c₀ / 8) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) =
          (Real.pi * c₀ / 8) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) by ring,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hm1_pos.ne', Real.rpow_one]
      have hrN_pow : rN ^ (m + 1) = (N : ℝ) := by
        dsimp only [rN]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
          one_div_mul_cancel hm1_pos.ne', Real.rpow_one]
      rwa [mul_pow, h2γ, hrN_pow] at h1
    have hK_inv_le : K⁻¹ ≤ (3 / (4 * γ)) * rN⁻¹ := by
      have hL1_gt : γ * rN < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have hL2_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
      have hK_ge : (4 / 3 : ℝ) * γ * rN ≤ K := by
        have : K = 2 * (L : ℝ) := by dsimp [K, K_nat]; push_cast; ring
        linarith
      rw [inv_le_iff_one_le_mul₀' hK_pos]
      have hpos_rhs : 0 < (3 / (4 * γ)) * rN⁻¹ := by positivity
      calc (1 : ℝ) = ((4 / 3 : ℝ) * γ * rN) * ((3 / (4 * γ)) * rN⁻¹) := by
            field_simp [hγ_pos.ne', hrN_pos.ne']
        _ ≤ K * ((3 / (4 * γ)) * rN⁻¹) := mul_le_mul_of_nonneg_right hK_ge hpos_rhs.le
    let α : ℕ → ℝ := fun j ↦ Real.pi * (j : ℝ) / K
    obtain ⟨m_cnt, β, hm_sum, hm_ge3, hm_lb, hβ0, hβK, hβ_Icc, hβ_mono, hβ_diff_cdf, hspan_le⟩ :=
      kuijlaarsSaff_band_grid m hN hL_ge2 hK_pow_le
    have hQ_ex : ∀ k : Fin K_nat, ∃ Q : Fin (m_cnt k) → Set (UnitSphere m),
        IsAreaRegularPartition m (m_cnt k) Q ∧
          partitionNorm Q ≤ B_m * (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) :=
      fun k ↦ hIH (m_cnt k) (by have := hm_ge3 k; omega)
    let Q : ∀ k : Fin K_nat, Fin (m_cnt k) → Set (UnitSphere m) :=
      fun k ↦ Classical.choose (hQ_ex k)
    have hQ_spec : ∀ k : Fin K_nat, IsAreaRegularPartition m (m_cnt k) (Q k) ∧
        partitionNorm (Q k) ≤ B_m * (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) :=
      fun k ↦ Classical.choose_spec (hQ_ex k)
    let σv : (Σ k : Fin K_nat, Fin (m_cnt k)) ≃ Fin N :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]
        simpa [K_nat] using hm_sum)
    let R : Fin N → Set (UnitSphere (m + 1)) := fun i ↦
      let kr := σv.symm i
      collarCell (Q kr.1 kr.2) (β kr.1.val) (β (kr.1.val + 1))
    refine ⟨R, collarSubdivision_isAreaRegularPartition hN (by omega) hm_ge3 hβ0 hβK hβ_Icc
      hβ_mono hβ_diff_cdf Q (fun k ↦ (hQ_spec k).1) σv, ?_⟩
    rw [partitionNorm_le_iff hN, hrN_inv]
    intro i
    dsimp only [R]
    set k := (σv.symm i).1
    set r := (σv.symm i).2
    have hdiam_Q : cellGeodesicDiam (Q k r) ≤ B_m * (m_cnt k : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) :=
      (cellGeodesicDiam_le_partitionNorm (Q k) r).trans (hQ_spec k).2
    exact (collarCell_diam_case_split hm hN hBm hγ_pos hK_le hK_inv_le hL_ge2
      hm_ge3 hm_lb hβ_Icc hβ_mono hspan_le hdiam_Q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Existence of Small-Diameter Area-Regular Partitions**: for every sphere dimension $d \ge 1$,
there exists a constant $B_d > 0$ such that for every $N \ge 1$, $S^d$ admits an $N$-cell
area-regular partition $\mathcal{R} = \{R_1, \dots, R_N\}$ satisfying
$\|\mathcal{R}\| \le B_d N^{-1/d}$. -/
theorem exists_areaRegularPartition_norm_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ B_d > 0, ∀ N : ℕ, 1 ≤ N →
      ∃ R : Fin N → Set (UnitSphere d),
        IsAreaRegularPartition d N R ∧
          partitionNorm R ≤ B_d * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  clear hd
  induction m with
  | zero =>
    simpa using exists_areaRegularPartition_dim_one
  | succ m ih =>
    obtain ⟨B_prev, hB_pos, hB_part⟩ := ih
    exact exists_areaRegularPartition_succ (Nat.succ_pos m) hB_pos hB_part

end Quadrature

end
