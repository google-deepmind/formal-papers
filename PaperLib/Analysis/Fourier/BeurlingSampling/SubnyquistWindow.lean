module

public import PaperLib.Analysis.Fourier.BeurlingSampling.LowerDensity

/-!
# Sub-Nyquist Density-Drop Windows for Uniformly Discrete Sets

This module extracts the iterative bisection and center-shifting lemma used in the necessity
direction of Beurling's sampling theorem: whenever $X \subseteq \mathbb{R}$ is uniformly discrete
with separation $\delta > 0$ and satisfies $D^-(X) \le 2B$ ($B > 0$), for every $\varepsilon_0 > 0$,
$\delta_{\mathrm{frac}} \in (0, 1/4]$, and $L_{\min} > 0$ there exist a center $c' \in \mathbb{R}$
and a scale $L \ge L_{\min} / 3$ such that the shifted set $X' := X - c'$ stays at distance
$\ge \delta / 6$ from $0$ and satisfies sub-Nyquist counting bounds on $[-y, y]$ for every
$y \in [3 \delta_{\mathrm{frac}} L, 3L]$ and on $[-3L, 0)$ and $(0, 3L]$.

## Main declarations

* `Real.exists_subnyquist_window`: existence of a shifted center $c'$ and scale $L \ge L_{\min}/3$
  with origin separation $\delta / 6$ and uniform sub-Nyquist interval bounds on $[-3L, 3L]$.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Real Set Filter Topology Metric

namespace Real

/-! ### Sub-Nyquist Density-Drop and Origin-Separated Windows -/

section SubnyquistWindow

private lemma exists_shift_away_from_set {δ : ℝ} {X : Set ℝ}
    (hX : Metric.IsUniformlyDiscreteWith δ X) (c : ℝ) :
    ∃ c' : ℝ, |c' - c| ≤ δ / 3 ∧ ∀ x ∈ X, δ / 6 ≤ |x - c'| := by
  have hδ : 0 < δ := hX.1
  by_contra hno
  push Not at hno
  obtain ⟨x₀, hx₀X, hx₀⟩ := hno c (by simp only [sub_self, abs_zero]; positivity)
  obtain ⟨x₁, hx₁X, hx₁⟩ := hno (c + δ / 3) (by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)])
  obtain ⟨x₂, hx₂X, hx₂⟩ := hno (c - δ / 3) (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)])
  have h01 : x₀ ≠ x₁ := fun h ↦ by subst h; rw [abs_lt] at hx₀ hx₁; linarith
  have h02 : x₀ ≠ x₂ := fun h ↦ by subst h; rw [abs_lt] at hx₀ hx₂; linarith
  have h12 : x₁ ≠ x₂ := fun h ↦ by subst h; rw [abs_lt] at hx₁ hx₂; linarith
  have hs01 : δ ≤ |x₀ - x₁| := by simpa [Real.dist_eq] using hX.2 hx₀X hx₁X h01
  have hs02 : δ ≤ |x₀ - x₂| := by simpa [Real.dist_eq] using hX.2 hx₀X hx₂X h02
  have hs12 : δ ≤ |x₁ - x₂| := by simpa [Real.dist_eq] using hX.2 hx₁X hx₂X h12
  rw [abs_lt] at hx₀ hx₁ hx₂
  have habs01 : |x₀ - x₁| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma half_gap_lower_bound {L_min α₀ R y₀ : ℝ} {k N_steps : ℕ}
    (hα₀_pos : 0 < α₀) (hk_lt_N : k < N_steps)
    (hR_ge : L_min / α₀ ^ (N_steps - k) ≤ R)
    (hRy_gap : 2 * α₀ * R ≤ R - y₀) :
    L_min / α₀ ^ (N_steps - (k + 1)) ≤ (R - y₀) / 2 := by
  have hpow_eq : α₀ ^ (N_steps - k) = α₀ * α₀ ^ (N_steps - (k + 1)) := by
    have hsub : N_steps - k = (N_steps - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have h1 : α₀ * R ≤ (R - y₀) / 2 := by linarith only [hRy_gap]
  calc L_min / α₀ ^ (N_steps - (k + 1))
      = α₀ * (L_min / α₀ ^ (N_steps - k)) := by rw [hpow_eq]; field_simp [hα₀_pos.ne']
    _ ≤ α₀ * R := mul_le_mul_of_nonneg_left hR_ge hα₀_pos.le
    _ ≤ (R - y₀) / 2 := h1

private lemma drop_from_heavy_left {B δ ε₀ δ_frac L_min c R y₀ : ℝ} {k N_steps : ℕ}
    (hB : 0 < B) (hε₀ : 0 < ε₀) (hδ_frac_pos : 0 < δ_frac) (hL_min_pos : 0 < L_min)
    {X : Set ℝ} (hδ : Metric.IsUniformlyDiscreteWith δ X)
    (hk_lt_N : k < N_steps)
    (hR_ge : L_min / (ε₀ / (4 * B + 4 * ε₀)) ^ (N_steps - k) ≤ R)
    (hcnt : ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) ≤
      (2 * B + ε₀ - (k : ℝ) * (δ_frac * ε₀ / 4)) * (2 * R))
    (hR_half : (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * (δ_frac * ε₀ / 4)) * (2 * (R / 2)) <
      ((X ∩ Icc c (c + R)).ncard : ℝ))
    (hL_half_le : ((X ∩ Icc (c - R) c).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * R + 1)
    (hy₀ : y₀ ∈ Icc (δ_frac * R) R)
    (hbad_L : (2 * B + 4 * ε₀) * y₀ + 2 < ((X ∩ Icc (c - y₀) c).ncard : ℝ)) :
    ∃ (c' R' : ℝ),
      L_min / (ε₀ / (4 * B + 4 * ε₀)) ^ (N_steps - (k + 1)) ≤ R' ∧
      ((X ∩ Icc (c' - R') (c' + R')).ncard : ℝ) ≤
        (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * (δ_frac * ε₀ / 4)) * (2 * R') := by
  let α₀ : ℝ := ε₀ / (4 * B + 4 * ε₀)
  let step_drop : ℝ := δ_frac * ε₀ / 4
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hstep_drop_pos : 0 < step_drop := by dsimp only [step_drop]; positivity
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos hL_min_pos (pow_pos hα₀_pos _)) hR_ge
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (mul_pos hδ_frac_pos hR_pos) hy₀.1
  have hk_nn : 0 ≤ (k : ℝ) * step_drop := by positivity
  have hsub_L : X ∩ Icc (c - y₀) c ⊆ X ∩ Icc (c - R) c := fun u ⟨hx, h1, h2⟩ ↦
    ⟨hx, by linarith only [h1, hy₀.2], h2⟩
  have hcnt_L_le : ((X ∩ Icc (c - y₀) c).ncard : ℝ) ≤ ((X ∩ Icc (c - R) c).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub_L (hδ.finite_inter_Icc (c - R) c)
  have hRy_gap : 2 * α₀ * R ≤ R - y₀ := by
    have h1 : (2 * B + 4 * ε₀) * y₀ + 2 ≤ (2 * B + 2 * ε₀) * R + 1 := by
      linarith only [hbad_L, hcnt_L_le, hL_half_le]
    dsimp only [α₀]
    rw [show 2 * (ε₀ / (4 * B + 4 * ε₀)) * R = (2 * ε₀ * R) / (4 * B + 4 * ε₀) by ring,
      div_le_iff₀ (by positivity)]
    have h2 : 2 * ε₀ * R ≤ (2 * B + 4 * ε₀) * (R - y₀) := by linarith only [h1]
    have h3 : (2 * B + 4 * ε₀) * (R - y₀) ≤ (R - y₀) * (4 * B + 4 * ε₀) := by
      nlinarith only [hB, hε₀, hy₀.2]
    linarith only [h2, h3]
  let R_new : ℝ := (R - y₀) / 2
  have hR_new_ge : L_min / α₀ ^ (N_steps - (k + 1)) ≤ R_new :=
    half_gap_lower_bound hα₀_pos hk_lt_N hR_ge hRy_gap
  let c_L : ℝ := c - (R + y₀) / 2
  have hI_L : Icc (c_L - R_new) (c_L + R_new) = Icc (c - R) (c - y₀) := by
    dsimp only [c_L, R_new]; ext u; simp only [mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨c_L, R_new, hR_new_ge, ?_⟩
  rw [hI_L]
  have hfin1 : (X ∩ Ico (c - R) (c - y₀)).Finite :=
    (hδ.finite_inter_Icc (c - R) (c - y₀)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
  have hfin2 : (X ∩ Icc (c - y₀) c).Finite := hδ.finite_inter_Icc _ _
  have hfin3 : (X ∩ Ioc c (c + R)).Finite :=
    (hδ.finite_inter_Icc c (c + R)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
  have hdisj1 : Disjoint (X ∩ Ico (c - R) (c - y₀)) (X ∩ Icc (c - y₀) c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2.1 h1.2.2
  have hdisj2 : Disjoint ((X ∩ Ico (c - R) (c - y₀)) ∪ (X ∩ Icc (c - y₀) c))
      (X ∩ Ioc c (c + R)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> linarith [h1.2.2, h2.2.1, hy₀_pos]
  have hunion : (X ∩ Ico (c - R) (c - y₀)) ∪ (X ∩ Icc (c - y₀) c) ∪
      (X ∩ Ioc c (c + R)) = X ∩ Icc (c - R) (c + R) := by
    ext u; simp only [mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_Ioc]
    refine ⟨?_, fun ⟨hx, hlo, hhi⟩ ↦ ?_⟩
    · rintro ((⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩) | ⟨hx, h1, h2⟩)
      · exact ⟨hx, h1, by linarith only [h2, hy₀_pos, hR_pos]⟩
      · exact ⟨hx, by linarith only [h1, hy₀.2], by linarith only [h2, hR_pos]⟩
      · exact ⟨hx, by linarith only [h1, hR_pos], h2⟩
    · rcases lt_or_ge u (c - y₀) with h1 | h1
      · exact Or.inl (Or.inl ⟨hx, hlo, h1⟩)
      · rcases le_or_gt u c with h2 | h2
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h2, hhi⟩
  have hnc_tot : (X ∩ Ico (c - R) (c - y₀)).ncard + (X ∩ Icc (c - y₀) c).ncard +
      (X ∩ Ioc c (c + R)).ncard = (X ∩ Icc (c - R) (c + R)).ncard := by
    rw [← Set.ncard_union_eq hdisj1 hfin1 hfin2,
      ← Set.ncard_union_eq hdisj2 (hfin1.union hfin2) hfin3, hunion]
  have hL_bd : (X ∩ Icc (c - R) (c - y₀)).ncard ≤ (X ∩ Ico (c - R) (c - y₀)).ncard + 1 := by
    have hsub : X ∩ Icc (c - R) (c - y₀) ⊆ insert (c - y₀) (X ∩ Ico (c - R) (c - y₀)) := by
      intro u ⟨hx, h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hx, h1, hlt⟩
    exact (Set.ncard_le_ncard hsub (hfin1.insert _)).trans (Set.ncard_insert_le _ _)
  have hR_bd : (X ∩ Icc c (c + R)).ncard ≤ (X ∩ Ioc c (c + R)).ncard + 1 := by
    have hsub : X ∩ Icc c (c + R) ⊆ insert c (X ∩ Ioc c (c + R)) := by
      intro u ⟨hx, h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hx, hgt, h2⟩
    exact (Set.ncard_le_ncard hsub (hfin3.insert _)).trans (Set.ncard_insert_le _ _)
  have hcast_sum : ((X ∩ Icc (c - R) (c - y₀)).ncard : ℝ) +
      ((X ∩ Icc (c - y₀) c).ncard : ℝ) + ((X ∩ Icc c (c + R)).ncard : ℝ) ≤
      ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) + 2 := by
    exact_mod_cast (by omega :
      (X ∩ Icc (c - R) (c - y₀)).ncard + (X ∩ Icc (c - y₀) c).ncard +
        (X ∩ Icc c (c + R)).ncard ≤ (X ∩ Icc (c - R) (c + R)).ncard + 2)
  have halg : (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * R_new) -
      ((2 * B + ε₀ - (k : ℝ) * step_drop) * (2 * R) -
        (2 * B + 4 * ε₀) * y₀ -
        (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * (R / 2))) =
      3 * ε₀ * y₀ + ((k : ℝ) * step_drop) * y₀ - step_drop * (2 * R - y₀) := by
    dsimp only [R_new]; push_cast; ring
  have hquad : step_drop * (2 * R - y₀) ≤ 3 * ε₀ * y₀ := by
    have h1 : step_drop * (2 * R - y₀) ≤ 2 * (step_drop * R) :=
      by nlinarith only [hy₀_pos, hstep_drop_pos]
    have h2 : step_drop * R = (ε₀ / 4) * (δ_frac * R) := by dsimp only [step_drop]; ring
    have h3 : (ε₀ / 4) * (δ_frac * R) ≤ (ε₀ / 4) * y₀ :=
      mul_le_mul_of_nonneg_left hy₀.1 (by positivity)
    have hy₀_q_nn : 0 ≤ (ε₀ / 4) * y₀ := by positivity
    linarith only [h1, h2, h3, hy₀_q_nn, show 3 * ε₀ * y₀ = 12 * ((ε₀ / 4) * y₀) by ring]
  have hky_nn : 0 ≤ ((k : ℝ) * step_drop) * y₀ :=
    mul_nonneg hk_nn hy₀_pos.le
  dsimp only [step_drop] at halg hquad hky_nn
  linarith only [hcnt, hbad_L, hR_half, hcast_sum, halg, hquad, hky_nn]

private lemma drop_from_heavy_right {B δ ε₀ δ_frac L_min c R y₀ : ℝ} {k N_steps : ℕ}
    (hB : 0 < B) (hε₀ : 0 < ε₀) (hδ_frac_pos : 0 < δ_frac) (hL_min_pos : 0 < L_min)
    {X : Set ℝ} (hδ : Metric.IsUniformlyDiscreteWith δ X)
    (hk_lt_N : k < N_steps)
    (hR_ge : L_min / (ε₀ / (4 * B + 4 * ε₀)) ^ (N_steps - k) ≤ R)
    (hcnt : ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) ≤
      (2 * B + ε₀ - (k : ℝ) * (δ_frac * ε₀ / 4)) * (2 * R))
    (hL_half : (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * (δ_frac * ε₀ / 4)) * (2 * (R / 2)) <
      ((X ∩ Icc (c - R) c).ncard : ℝ))
    (hR_half_le : ((X ∩ Icc c (c + R)).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * R + 1)
    (hy₀ : y₀ ∈ Icc (δ_frac * R) R)
    (hbad_R : (2 * B + 4 * ε₀) * y₀ + 2 < ((X ∩ Icc c (c + y₀)).ncard : ℝ)) :
    ∃ (c' R' : ℝ),
      L_min / (ε₀ / (4 * B + 4 * ε₀)) ^ (N_steps - (k + 1)) ≤ R' ∧
      ((X ∩ Icc (c' - R') (c' + R')).ncard : ℝ) ≤
        (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * (δ_frac * ε₀ / 4)) * (2 * R') := by
  let α₀ : ℝ := ε₀ / (4 * B + 4 * ε₀)
  let step_drop : ℝ := δ_frac * ε₀ / 4
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hstep_drop_pos : 0 < step_drop := by dsimp only [step_drop]; positivity
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos hL_min_pos (pow_pos hα₀_pos _)) hR_ge
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (mul_pos hδ_frac_pos hR_pos) hy₀.1
  have hk_nn : 0 ≤ (k : ℝ) * step_drop := by positivity
  have hsub_R : X ∩ Icc c (c + y₀) ⊆ X ∩ Icc c (c + R) := fun u ⟨hx, h1, h2⟩ ↦
    ⟨hx, h1, by linarith only [h2, hy₀.2]⟩
  have hcnt_R_le : ((X ∩ Icc c (c + y₀)).ncard : ℝ) ≤ ((X ∩ Icc c (c + R)).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub_R (hδ.finite_inter_Icc c (c + R))
  have hRy_gap : 2 * α₀ * R ≤ R - y₀ := by
    have h1 : (2 * B + 4 * ε₀) * y₀ + 2 ≤ (2 * B + 2 * ε₀) * R + 1 := by
      linarith only [hbad_R, hcnt_R_le, hR_half_le]
    dsimp only [α₀]
    rw [show 2 * (ε₀ / (4 * B + 4 * ε₀)) * R = (2 * ε₀ * R) / (4 * B + 4 * ε₀) by ring,
      div_le_iff₀ (by positivity)]
    have h2 : 2 * ε₀ * R ≤ (2 * B + 4 * ε₀) * (R - y₀) := by linarith only [h1]
    have h3 : (2 * B + 4 * ε₀) * (R - y₀) ≤ (R - y₀) * (4 * B + 4 * ε₀) := by
      nlinarith only [hB, hε₀, hy₀.2]
    linarith only [h2, h3]
  let R_new : ℝ := (R - y₀) / 2
  have hR_new_ge : L_min / α₀ ^ (N_steps - (k + 1)) ≤ R_new :=
    half_gap_lower_bound hα₀_pos hk_lt_N hR_ge hRy_gap
  let c_R : ℝ := c + (R + y₀) / 2
  have hI_R : Icc (c_R - R_new) (c_R + R_new) = Icc (c + y₀) (c + R) := by
    dsimp only [c_R, R_new]; ext u; simp only [mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨c_R, R_new, hR_new_ge, ?_⟩
  rw [hI_R]
  have hfin1 : (X ∩ Ico (c - R) c).Finite :=
    (hδ.finite_inter_Icc (c - R) c).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
  have hfin2 : (X ∩ Icc c (c + y₀)).Finite := hδ.finite_inter_Icc _ _
  have hfin3 : (X ∩ Ioc (c + y₀) (c + R)).Finite :=
    (hδ.finite_inter_Icc (c + y₀) (c + R)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
  have hdisj1 : Disjoint (X ∩ Ico (c - R) c) (X ∩ Icc c (c + y₀)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2.1 h1.2.2
  have hdisj2 : Disjoint ((X ∩ Ico (c - R) c) ∪ (X ∩ Icc c (c + y₀)))
      (X ∩ Ioc (c + y₀) (c + R)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> linarith [h1.2.2, h2.2.1, hy₀_pos]
  have hunion : (X ∩ Ico (c - R) c) ∪ (X ∩ Icc c (c + y₀)) ∪
      (X ∩ Ioc (c + y₀) (c + R)) = X ∩ Icc (c - R) (c + R) := by
    ext u; simp only [mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_Ioc]
    refine ⟨?_, fun ⟨hx, hlo, hhi⟩ ↦ ?_⟩
    · rintro ((⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩) | ⟨hx, h1, h2⟩)
      · exact ⟨hx, h1, by linarith only [h2, hR_pos]⟩
      · exact ⟨hx, by linarith only [h1, hR_pos], by linarith only [h2, hy₀.2]⟩
      · exact ⟨hx, by linarith only [h1, hy₀_pos, hR_pos], h2⟩
    · rcases lt_or_ge u c with h1 | h1
      · exact Or.inl (Or.inl ⟨hx, hlo, h1⟩)
      · rcases le_or_gt u (c + y₀) with h2 | h2
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h2, hhi⟩
  have hnc_tot : (X ∩ Ico (c - R) c).ncard + (X ∩ Icc c (c + y₀)).ncard +
      (X ∩ Ioc (c + y₀) (c + R)).ncard = (X ∩ Icc (c - R) (c + R)).ncard := by
    rw [← Set.ncard_union_eq hdisj1 hfin1 hfin2,
      ← Set.ncard_union_eq hdisj2 (hfin1.union hfin2) hfin3, hunion]
  have hL_bd : (X ∩ Icc (c - R) c).ncard ≤ (X ∩ Ico (c - R) c).ncard + 1 := by
    have hsub : X ∩ Icc (c - R) c ⊆ insert c (X ∩ Ico (c - R) c) := by
      intro u ⟨hx, h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hx, h1, hlt⟩
    exact (Set.ncard_le_ncard hsub (hfin1.insert _)).trans (Set.ncard_insert_le _ _)
  have hR_bd : (X ∩ Icc (c + y₀) (c + R)).ncard ≤ (X ∩ Ioc (c + y₀) (c + R)).ncard + 1 := by
    have hsub : X ∩ Icc (c + y₀) (c + R) ⊆ insert (c + y₀) (X ∩ Ioc (c + y₀) (c + R)) := by
      intro u ⟨hx, h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hx, hgt, h2⟩
    exact (Set.ncard_le_ncard hsub (hfin3.insert _)).trans (Set.ncard_insert_le _ _)
  have hcast_sum : ((X ∩ Icc (c - R) c).ncard : ℝ) +
      ((X ∩ Icc c (c + y₀)).ncard : ℝ) + ((X ∩ Icc (c + y₀) (c + R)).ncard : ℝ) ≤
      ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) + 2 := by
    exact_mod_cast (by omega :
      (X ∩ Icc (c - R) c).ncard + (X ∩ Icc c (c + y₀)).ncard +
        (X ∩ Icc (c + y₀) (c + R)).ncard ≤ (X ∩ Icc (c - R) (c + R)).ncard + 2)
  have halg : (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * R_new) -
      ((2 * B + ε₀ - (k : ℝ) * step_drop) * (2 * R) -
        (2 * B + 4 * ε₀) * y₀ -
        (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * (R / 2))) =
      3 * ε₀ * y₀ + ((k : ℝ) * step_drop) * y₀ - step_drop * (2 * R - y₀) := by
    dsimp only [R_new]; push_cast; ring
  have hquad : step_drop * (2 * R - y₀) ≤ 3 * ε₀ * y₀ := by
    have h1 : step_drop * (2 * R - y₀) ≤ 2 * (step_drop * R) :=
      by nlinarith only [hy₀_pos, hstep_drop_pos]
    have h2 : step_drop * R = (ε₀ / 4) * (δ_frac * R) := by dsimp only [step_drop]; ring
    have h3 : (ε₀ / 4) * (δ_frac * R) ≤ (ε₀ / 4) * y₀ :=
      mul_le_mul_of_nonneg_left hy₀.1 (by positivity)
    have hy₀_q_nn : 0 ≤ (ε₀ / 4) * y₀ := by positivity
    linarith only [h1, h2, h3, hy₀_q_nn, show 3 * ε₀ * y₀ = 12 * ((ε₀ / 4) * y₀) by ring]
  have hky_nn : 0 ≤ ((k : ℝ) * step_drop) * y₀ :=
    mul_nonneg hk_nn hy₀_pos.le
  dsimp only [step_drop] at halg hquad hky_nn
  linarith only [hcnt, hbad_R, hL_half, hcast_sum, halg, hquad, hky_nn]

private lemma bisection_density_drop {B δ ε₀ δ_frac L_min : ℝ} (hB : 0 < B) (hε₀ : 0 < ε₀)
    (hδ_frac_pos : 0 < δ_frac) (hδ_frac_le : δ_frac ≤ 1 / 4) (hL_min_pos : 0 < L_min)
    {X : Set ℝ} (hδ : Metric.IsUniformlyDiscreteWith δ X) :
    let α₀ := ε₀ / (4 * B + 4 * ε₀)
    let step_drop := δ_frac * ε₀ / 4
    let N_steps := Nat.ceil ((2 * B + ε₀) / step_drop) + 2
    ∀ (d k : ℕ), N_steps - k = d → k ≤ N_steps →
      (∃ (c R : ℝ), L_min / α₀ ^ (N_steps - k) ≤ R ∧
        ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) ≤
          (2 * B + ε₀ - (k : ℝ) * step_drop) * (2 * R)) →
      ∃ (c₀ R₀ : ℝ), L_min ≤ R₀ ∧
        (∀ y ∈ Icc (δ_frac * R₀) R₀,
          ((X ∩ Icc (c₀ - y) (c₀ + y)).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * (2 * y) + 2) ∧
        ((X ∩ Icc (c₀ - R₀) c₀).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * R₀ + 1 ∧
        ((X ∩ Icc c₀ (c₀ + R₀)).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * R₀ + 1 ∧
        (∀ y ∈ Icc (δ_frac * R₀) R₀,
          ((X ∩ Icc c₀ (c₀ + y)).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + 2) ∧
        (∀ y ∈ Icc (δ_frac * R₀) R₀,
          ((X ∩ Icc (c₀ - y) c₀).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + 2) := by
  intro α₀ step_drop N_steps
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀]; positivity
  have hα₀_lt1 : α₀ < 1 := by
    dsimp only [α₀]; rw [div_lt_one (by positivity)]; linarith
  have hstep_drop_pos : 0 < step_drop := by dsimp only [step_drop]; positivity
  have hN_steps_gt : (2 * B + ε₀) / step_drop < (N_steps : ℝ) := by
    dsimp only [N_steps]; push_cast; linarith [Nat.le_ceil ((2 * B + ε₀) / step_drop)]
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro k rfl hk ⟨c, R, hR_ge, hcnt⟩
    have hR_pos : 0 < R := lt_of_lt_of_le (div_pos hL_min_pos (pow_pos hα₀_pos _)) hR_ge
    by_cases hk_end : k = N_steps
    · exfalso; subst hk_end
      have hneg : 2 * B + ε₀ - (N_steps : ℝ) * step_drop < 0 := by
        have := (div_lt_iff₀ hstep_drop_pos).mp hN_steps_gt; linarith
      have hnn : (0 : ℝ) ≤ ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hk_lt_N : k < N_steps := Nat.lt_of_le_of_ne hk hk_end
      have hd_dec : N_steps - (k + 1) < N_steps - k := by omega
      have hk_nn : 0 ≤ (k : ℝ) * step_drop := by positivity
      have hstepR : 0 ≤ step_drop * R := mul_nonneg hstep_drop_pos.le hR_pos.le
      have hkR : 0 ≤ ((k : ℝ) * step_drop) * R := mul_nonneg hk_nn hR_pos.le
      have hepsR : 0 ≤ ε₀ * R := mul_nonneg hε₀.le hR_pos.le
      have hstep_le_eps : step_drop * R ≤ ε₀ * R :=
        mul_le_mul_of_nonneg_right
          (by dsimp only [step_drop]; nlinarith [hδ_frac_pos, hδ_frac_le, hε₀]) hR_pos.le
      have hR_half_ge : L_min / α₀ ^ (N_steps - (k + 1)) ≤ R / 2 := by
        have hpow_eq : α₀ ^ (N_steps - k) = α₀ * α₀ ^ (N_steps - (k + 1)) := by
          have hsub : N_steps - k = (N_steps - (k + 1)) + 1 := by omega
          rw [hsub, pow_succ']
        have hα_half : α₀ ≤ 1 / 2 := by
          dsimp only [α₀]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        calc L_min / α₀ ^ (N_steps - (k + 1))
            = α₀ * (L_min / α₀ ^ (N_steps - k)) := by rw [hpow_eq]; field_simp [hα₀_pos.ne']
          _ ≤ α₀ * R := mul_le_mul_of_nonneg_left hR_ge hα₀_pos.le
          _ ≤ R / 2 := by nlinarith
      by_cases hL_half : ((X ∩ Icc (c - R) c).ncard : ℝ) ≤
          (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * (R / 2))
      · have hI : Icc ((c - R / 2) - R / 2) ((c - R / 2) + R / 2) = Icc (c - R) c := by
          ext u; simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;>
            exact ⟨by linarith, by linarith⟩
        exact ih (N_steps - (k + 1)) hd_dec (k + 1) rfl hk_lt_N
          ⟨c - R / 2, R / 2, hR_half_ge, by rwa [hI]⟩
      · by_cases hR_half : ((X ∩ Icc c (c + R)).ncard : ℝ) ≤
            (2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * (R / 2))
        · have hI : Icc ((c + R / 2) - R / 2) ((c + R / 2) + R / 2) = Icc c (c + R) := by
            ext u; simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;>
              exact ⟨by linarith, by linarith⟩
          exact ih (N_steps - (k + 1)) hd_dec (k + 1) rfl hk_lt_N
            ⟨c + R / 2, R / 2, hR_half_ge, by rwa [hI]⟩
        · push Not at hL_half hR_half
          have hhalf_sum : ((X ∩ Icc (c - R) c).ncard : ℝ) + ((X ∩ Icc c (c + R)).ncard : ℝ) ≤
              ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) + 1 := by
            have hfin1 : (X ∩ Icc (c - R) c).Finite := hδ.finite_inter_Icc _ _
            have hdisj : Disjoint (X ∩ Icc (c - R) c) (X ∩ Ioc c (c + R)) :=
              Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.2 h2.2.1
            have hfin2o : (X ∩ Ioc c (c + R)).Finite :=
              (hδ.finite_inter_Icc c (c + R)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
            have hunion : (X ∩ Icc (c - R) c) ∪ (X ∩ Ioc c (c + R)) = X ∩ Icc (c - R) (c + R) := by
              ext u; simp only [mem_union, mem_inter_iff, mem_Icc, mem_Ioc]
              refine ⟨fun h ↦ h.elim (fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, by linarith⟩)
                (fun ⟨hx, h1, h2⟩ ↦ ⟨hx, by linarith, h2⟩), fun ⟨hx, h1, h2⟩ ↦ ?_⟩
              rcases le_or_gt u c with huc | huc
              · exact Or.inl ⟨hx, h1, huc⟩
              · exact Or.inr ⟨hx, huc, h2⟩
            have hnc_eq : (X ∩ Icc (c - R) c).ncard + (X ∩ Ioc c (c + R)).ncard =
                (X ∩ Icc (c - R) (c + R)).ncard := by
              rw [← Set.ncard_union_eq hdisj hfin1 hfin2o, hunion]
            have hR_bd : (X ∩ Icc c (c + R)).ncard ≤ (X ∩ Ioc c (c + R)).ncard + 1 := by
              have hsub : X ∩ Icc c (c + R) ⊆ insert c (X ∩ Ioc c (c + R)) := by
                intro u ⟨hx, h1, h2⟩
                rcases eq_or_lt_of_le h1 with rfl | hgt
                · exact mem_insert _ _
                · exact mem_insert_of_mem _ ⟨hx, hgt, h2⟩
              exact (Set.ncard_le_ncard hsub (hfin2o.insert _)).trans (Set.ncard_insert_le _ _)
            exact_mod_cast (by omega :
              (X ∩ Icc (c - R) c).ncard + (X ∩ Icc c (c + R)).ncard ≤
                (X ∩ Icc (c - R) (c + R)).ncard + 1)
          have hcnt_exp : ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) ≤
              4 * (B * R) + 2 * (ε₀ * R) - 2 * (((k : ℝ) * step_drop) * R) := by
            linarith [hcnt, show (2 * B + ε₀ - (k : ℝ) * step_drop) * (2 * R) =
              4 * (B * R) + 2 * (ε₀ * R) - 2 * (((k : ℝ) * step_drop) * R) by ring]
          have hL_half_exp : 2 * (B * R) + ε₀ * R - (((k : ℝ) * step_drop) * R + step_drop * R) <
              ((X ∩ Icc (c - R) c).ncard : ℝ) := by
            push_cast at hL_half
            linarith [hL_half, show (2 * B + ε₀ - ((k : ℝ) + 1) * step_drop) * (2 * (R / 2)) =
              2 * (B * R) + ε₀ * R - (((k : ℝ) * step_drop) * R + step_drop * R) by ring]
          have hR_half_exp : 2 * (B * R) + ε₀ * R - (((k : ℝ) * step_drop) * R + step_drop * R) <
              ((X ∩ Icc c (c + R)).ncard : ℝ) := by
            push_cast at hR_half
            linarith [hR_half, show (2 * B + ε₀ - ((k : ℝ) + 1) * step_drop) * (2 * (R / 2)) =
              2 * (B * R) + ε₀ * R - (((k : ℝ) * step_drop) * R + step_drop * R) by ring]
          have hL_half_le : ((X ∩ Icc (c - R) c).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * R + 1 := by
            linarith only [hcnt_exp, hR_half_exp, hhalf_sum, hstepR, hkR, hepsR, hstep_le_eps,
              show (2 * B + 2 * ε₀) * R = 2 * (B * R) + 2 * (ε₀ * R) by ring]
          have hR_half_le : ((X ∩ Icc c (c + R)).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * R + 1 := by
            linarith only [hcnt_exp, hL_half_exp, hhalf_sum, hstepR, hkR, hepsR, hstep_le_eps,
              show (2 * B + 2 * ε₀) * R = 2 * (B * R) + 2 * (ε₀ * R) by ring]
          by_cases hgood : ∀ y ∈ Icc (δ_frac * R) R,
                ((X ∩ Icc (c - y) (c + y)).ncard : ℝ) ≤ (2 * B + 2 * ε₀) * (2 * y) + 2
          · by_cases hgood_R : ∀ y ∈ Icc (δ_frac * R) R,
                ((X ∩ Icc c (c + y)).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + 2
            · by_cases hgood_L : ∀ y ∈ Icc (δ_frac * R) R,
                  ((X ∩ Icc (c - y) c).ncard : ℝ) ≤ (2 * B + 4 * ε₀) * y + 2
              · refine ⟨c, R, ?_, hgood, hL_half_le, hR_half_le, hgood_R, hgood_L⟩
                have hpow_le1 : α₀ ^ (N_steps - k) ≤ 1 := pow_le_one₀ hα₀_pos.le hα₀_lt1.le
                have hdiv_ge : L_min ≤ L_min / α₀ ^ (N_steps - k) :=
                  (le_div_iff₀ (pow_pos hα₀_pos _)).mpr (by nlinarith)
                exact hdiv_ge.trans hR_ge
              · push Not at hgood_L
                obtain ⟨y₀, hy₀, hbad_L⟩ := hgood_L
                exact ih (N_steps - (k + 1)) hd_dec (k + 1) rfl hk_lt_N
                  (drop_from_heavy_left hB hε₀ hδ_frac_pos hL_min_pos hδ hk_lt_N hR_ge hcnt
                    hR_half hL_half_le hy₀ hbad_L)
            · push Not at hgood_R
              obtain ⟨y₀, hy₀, hbad_R⟩ := hgood_R
              exact ih (N_steps - (k + 1)) hd_dec (k + 1) rfl hk_lt_N
                (drop_from_heavy_right hB hε₀ hδ_frac_pos hL_min_pos hδ hk_lt_N hR_ge hcnt
                  hL_half hR_half_le hy₀ hbad_R)
          · push Not at hgood
            obtain ⟨y₀, hy₀, hbad⟩ := hgood
            have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (mul_pos hδ_frac_pos hR_pos) hy₀.1
            have hy₀_lt_R : y₀ < R := by
              by_contra hge; push Not at hge
              have hy₀_eq : y₀ = R := le_antisymm hy₀.2 hge
              have hbad_exp : 4 * (B * y₀) + 4 * (ε₀ * y₀) + 2 <
                  ((X ∩ Icc (c - y₀) (c + y₀)).ncard : ℝ) := by
                linarith only [hbad,
                  show (2 * B + 2 * ε₀) * (2 * y₀) = 4 * (B * y₀) + 4 * (ε₀ * y₀) by ring]
              subst hy₀_eq
              linarith only [hcnt_exp, hbad_exp, hkR, hepsR]
            have hsub_set : X ∩ Icc (c - y₀) (c + y₀) ⊆ X ∩ Icc (c - R) (c + R) := by
              intro u ⟨huX, h1, h2⟩
              exact ⟨huX, by linarith only [h1, hy₀_lt_R], by linarith only [h2, hy₀_lt_R]⟩
            have hsub_cnt : ((X ∩ Icc (c - y₀) (c + y₀)).ncard : ℝ) ≤
                ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) := by
              exact_mod_cast Set.ncard_le_ncard hsub_set (hδ.finite_inter_Icc (c - R) (c + R))
            have hRy_gap : 2 * α₀ * R ≤ R - y₀ := by
              have hbad_y : 4 * (B * y₀) + 4 * (ε₀ * y₀) + 2 <
                  ((X ∩ Icc (c - y₀) (c + y₀)).ncard : ℝ) := by
                linarith only [hbad,
                  show (2 * B + 2 * ε₀) * (2 * y₀) = 4 * (B * y₀) + 4 * (ε₀ * y₀) by ring]
              have h1 : 4 * (B * y₀) + 4 * (ε₀ * y₀) ≤ 4 * (B * R) + 2 * (ε₀ * R) := by
                linarith only [hcnt_exp, hsub_cnt, hbad_y, hkR]
              dsimp only [α₀]
              have hrew : 2 * (ε₀ / (4 * B + 4 * ε₀)) * R =
                  (2 * ε₀ * R) / (4 * B + 4 * ε₀) := by ring
              rw [hrew, div_le_iff₀ (by positivity)]
              have hdiff_id : (R - y₀) * (4 * B + 4 * ε₀) =
                  (4 * (B * R) + 4 * (ε₀ * R)) - (4 * (B * y₀) + 4 * (ε₀ * y₀)) := by ring
              linarith only [h1, hdiff_id, hepsR,
                show (2 * ε₀) * R = 2 * (ε₀ * R) by ring]
            let R_new : ℝ := (R - y₀) / 2
            have hR_new_ge : L_min / α₀ ^ (N_steps - (k + 1)) ≤ R_new :=
              half_gap_lower_bound hα₀_pos hk_lt_N hR_ge hRy_gap
            let c_L : ℝ := c - (R + y₀) / 2
            let c_R : ℝ := c + (R + y₀) / 2
            have hLR_sum : ((X ∩ Icc (c_L - R_new) (c_L + R_new)).ncard : ℝ) +
                ((X ∩ Icc (c_R - R_new) (c_R + R_new)).ncard : ℝ) ≤
                2 * ((2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * R_new)) := by
              have hI_L : Icc (c_L - R_new) (c_L + R_new) = Icc (c - R) (c - y₀) := by
                dsimp only [c_L, R_new]; ext u; simp only [mem_Icc]
                constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
              have hI_R : Icc (c_R - R_new) (c_R + R_new) = Icc (c + y₀) (c + R) := by
                dsimp only [c_R, R_new]; ext u; simp only [mem_Icc]
                constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
              rw [hI_L, hI_R]
              have hdisj1 : Disjoint (X ∩ Ico (c - R) (c - y₀)) (X ∩ Icc (c - y₀) (c + y₀)) :=
                Set.disjoint_left.mpr fun _ h1' h2' ↦ not_lt_of_ge h2'.2.1 h1'.2.2
              have hdisj2 : Disjoint ((X ∩ Ico (c - R) (c - y₀)) ∪ (X ∩ Icc (c - y₀) (c + y₀)))
                  (X ∩ Ioc (c + y₀) (c + R)) :=
                Set.disjoint_left.mpr fun _ h1' h2' ↦ by
                  rcases h1' with h1' | h1' <;> linarith [h1'.2.2, h2'.2.1, hy₀_pos]
              have hunion_eq : (X ∩ Ico (c - R) (c - y₀)) ∪ (X ∩ Icc (c - y₀) (c + y₀)) ∪
                  (X ∩ Ioc (c + y₀) (c + R)) = X ∩ Icc (c - R) (c + R) := by
                ext u; simp only [mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_Ioc]
                refine ⟨?_, fun ⟨huX, hlo, hhi⟩ ↦ ?_⟩
                · rintro ((⟨huX, h1, h2⟩ | ⟨huX, h1, h2⟩) | ⟨huX, h1, h2⟩) <;>
                    exact ⟨huX, by linarith [hy₀_pos], by linarith [hy₀_pos]⟩
                · rcases lt_or_ge u (c - y₀) with h1 | h1
                  · exact Or.inl (Or.inl ⟨huX, hlo, h1⟩)
                  · rcases le_or_gt u (c + y₀) with h2 | h2
                    · exact Or.inl (Or.inr ⟨huX, h1, h2⟩)
                    · exact Or.inr ⟨huX, h2, hhi⟩
              have hfin1 : (X ∩ Ico (c - R) (c - y₀)).Finite :=
                (hδ.finite_inter_Icc (c - R) (c - y₀)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
              have hfin2 : (X ∩ Icc (c - y₀) (c + y₀)).Finite := hδ.finite_inter_Icc _ _
              have hfin3 : (X ∩ Ioc (c + y₀) (c + R)).Finite :=
                (hδ.finite_inter_Icc (c + y₀) (c + R)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
              have hnc_sum : (X ∩ Ico (c - R) (c - y₀)).ncard + (X ∩ Icc (c - y₀) (c + y₀)).ncard +
                  (X ∩ Ioc (c + y₀) (c + R)).ncard = (X ∩ Icc (c - R) (c + R)).ncard := by
                rw [← Set.ncard_union_eq hdisj1 hfin1 hfin2,
                  ← Set.ncard_union_eq hdisj2 (hfin1.union hfin2) hfin3, hunion_eq]
              have hL_bd :
                  (X ∩ Icc (c - R) (c - y₀)).ncard ≤ (X ∩ Ico (c - R) (c - y₀)).ncard + 1 := by
                have hsub :
                    X ∩ Icc (c - R) (c - y₀) ⊆ insert (c - y₀) (X ∩ Ico (c - R) (c - y₀)) := by
                  intro u ⟨huX, hlo, hhi⟩
                  rcases eq_or_lt_of_le hhi with rfl | hlt
                  · exact mem_insert _ _
                  · exact mem_insert_of_mem _ ⟨huX, hlo, hlt⟩
                exact (Set.ncard_le_ncard hsub (hfin1.insert _)).trans (Set.ncard_insert_le _ _)
              have hR_bd :
                  (X ∩ Icc (c + y₀) (c + R)).ncard ≤ (X ∩ Ioc (c + y₀) (c + R)).ncard + 1 := by
                have hsub :
                    X ∩ Icc (c + y₀) (c + R) ⊆ insert (c + y₀) (X ∩ Ioc (c + y₀) (c + R)) := by
                  intro u ⟨huX, hlo, hhi⟩
                  rcases eq_or_lt_of_le hlo with rfl | hgt
                  · exact mem_insert _ _
                  · exact mem_insert_of_mem _ ⟨huX, hgt, hhi⟩
                exact (Set.ncard_le_ncard hsub (hfin3.insert _)).trans (Set.ncard_insert_le _ _)
              have hcast_sum : ((X ∩ Icc (c - R) (c - y₀)).ncard : ℝ) +
                  ((X ∩ Icc (c + y₀) (c + R)).ncard : ℝ) +
                  ((X ∩ Icc (c - y₀) (c + y₀)).ncard : ℝ) ≤
                  ((X ∩ Icc (c - R) (c + R)).ncard : ℝ) + 2 := by
                exact_mod_cast (by omega :
                  (X ∩ Icc (c - R) (c - y₀)).ncard + (X ∩ Icc (c + y₀) (c + R)).ncard +
                    (X ∩ Icc (c - y₀) (c + y₀)).ncard ≤ (X ∩ Icc (c - R) (c + R)).ncard + 2)
              have halg : 2 * ((2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * R_new)) -
                  ((2 * B + ε₀ - (k : ℝ) * step_drop) * (2 * R) - (2 * B + 2 * ε₀) * (2 * y₀)) =
                  2 * ε₀ * y₀ + 2 * ((k : ℝ) * step_drop) * y₀ -
                    (δ_frac * ε₀ / 2) * (R - y₀) := by
                dsimp only [R_new, step_drop]
                push_cast
                ring
              have hquad : (δ_frac * ε₀ / 2) * (R - y₀) ≤ 2 * ε₀ * y₀ := by
                have h1 : (δ_frac * ε₀ / 2) * (R - y₀) ≤ (δ_frac * ε₀ / 2) * R :=
                  mul_le_mul_of_nonneg_left (by linarith only [hy₀_pos]) (by positivity)
                have h2 : (δ_frac * ε₀ / 2) * R = (ε₀ / 2) * (δ_frac * R) := by ring
                have h3 : (ε₀ / 2) * (δ_frac * R) ≤ (ε₀ / 2) * y₀ :=
                  mul_le_mul_of_nonneg_left hy₀.1 (by positivity)
                have hy₀_half_nn : 0 ≤ ε₀ / 2 * y₀ := by positivity
                linarith only [h1, h2, h3, hy₀_half_nn,
                  show 2 * ε₀ * y₀ = 4 * (ε₀ / 2 * y₀) by ring]
              have hky_nn : 0 ≤ 2 * ((k : ℝ) * step_drop) * y₀ :=
                mul_nonneg (mul_nonneg (by positivity) hk_nn) hy₀_pos.le
              linarith only [hcnt, hbad, hcast_sum, halg, hquad, hky_nn]
            rcases le_or_gt ((X ∩ Icc (c_L - R_new) (c_L + R_new)).ncard : ℝ)
                ((2 * B + ε₀ - ((k + 1 : ℕ) : ℝ) * step_drop) * (2 * R_new)) with hL | hL
            · exact ih (N_steps - (k + 1)) hd_dec (k + 1) rfl hk_lt_N
                ⟨c_L, R_new, hR_new_ge, hL⟩
            · refine ih (N_steps - (k + 1)) hd_dec (k + 1) rfl hk_lt_N
                ⟨c_R, R_new, hR_new_ge, ?_⟩
              linarith

/-- **Sub-Nyquist density-drop and center-shift lemma**: if `X ⊆ ℝ` is uniformly discrete with
separation `δ > 0` and satisfies `lowerUniformDensity X ≤ 2 * B` (`B > 0`), then for any
`ε₀ > 0`, `δ_frac ∈ (0, 1/4]`, and `L_min > 0`, there exist `c' : ℝ` and `L ≥ L_min / 3`
such that `X' := (· - c') '' X` is `δ / 6`-separated from `0` and obeys sub-Nyquist counting
estimates on `[-y, y]` for all `y ∈ [3 * δ_frac * L, 3 * L]` and on the half-intervals
`(-3 * L, 0)` and `(0, 3 * L]`. -/
theorem exists_subnyquist_window {B δ ε₀ δ_frac L_min : ℝ} (hB : 0 < B) (hε₀ : 0 < ε₀)
    (hδ_frac_pos : 0 < δ_frac) (hδ_frac_le : δ_frac ≤ 1 / 4) (hL_min_pos : 0 < L_min)
    {X : Set ℝ} (hδ : Metric.IsUniformlyDiscreteWith δ X) (hD : lowerUniformDensity X ≤ 2 * B) :
    ∃ (c' L : ℝ), L_min / 3 ≤ L ∧
      (∀ x ∈ (fun u : ℝ ↦ u - c') '' X, δ / 6 ≤ |x|) ∧
      (∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
        ((((fun u : ℝ ↦ u - c') '' X) ∩ Icc (-y) y).ncard : ℝ) ≤
          (2 * B + 2 * ε₀) * (2 * y) + ((2 * B + 2 * ε₀) * (2 * δ / 3) + 4)) ∧
      (((((fun u : ℝ ↦ u - c') '' X) ∩ Ioc 0 (3 * L)).ncard : ℝ) ≤
        (2 * B + 2 * ε₀) * (3 * L) + 3) ∧
      (((((fun u : ℝ ↦ u - c') '' X) ∩ Ico (-3 * L) 0).ncard : ℝ) ≤
        (2 * B + 2 * ε₀) * (3 * L) + 3) ∧
      (∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
        ((((fun u : ℝ ↦ u - c') '' X) ∩ Ioc 0 y).ncard : ℝ) ≤
          (2 * B + 4 * ε₀) * y + ((2 * B + 2 * ε₀) * (2 * δ / 3) + 4)) ∧
      (∀ y ∈ Icc (δ_frac * (3 * L)) (3 * L),
        ((((fun u : ℝ ↦ u - c') '' X) ∩ Ico (-y) 0).ncard : ℝ) ≤
          (2 * B + 4 * ε₀) * y + ((2 * B + 2 * ε₀) * (2 * δ / 3) + 4)) := by
  let α₀ : ℝ := ε₀ / (4 * B + 4 * ε₀)
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_lt1 : α₀ < 1 := by
    dsimp only [α₀]; rw [div_lt_one (by positivity)]; linarith
  let step_drop : ℝ := δ_frac * ε₀ / 4
  have hstep_drop_pos : 0 < step_drop := by positivity
  let N_steps : ℕ := Nat.ceil ((2 * B + ε₀) / step_drop) + 2
  have hliminf_lt : Filter.liminf (fun r : ℝ ↦ (minIntervalCard X r : ℝ) / r) atTop < 2 * B + ε₀ :=
    lt_of_le_of_lt hD (by linarith)
  have hev_dens : ∀ᶠ r : ℝ in atTop, (minIntervalCard X r : ℝ) / r < 2 * B + ε₀ :=
    (tendsto_minIntervalCard_div ⟨δ, hδ⟩).eventually (Iio_mem_nhds hliminf_lt)
  obtain ⟨r_big, hr_big_gt, hr_big_dens⟩ :=
    (hev_dens.and (eventually_gt_atTop (2 * (L_min / α₀ ^ (N_steps + 1))))).exists
  have hr_big_pos : 0 < r_big := by
    have : 0 < L_min / α₀ ^ (N_steps + 1) := div_pos hL_min_pos (pow_pos hα₀_pos (N_steps + 1))
    linarith
  have hnot_all : ¬ ∀ t : ℝ, (2 * B + ε₀) * r_big ≤ ((X ∩ Icc t (t + r_big)).ncard : ℝ) := by
    intro hall
    have hceil_le : Nat.ceil (max 0 ((2 * B + ε₀) * r_big)) ≤ minIntervalCard X r_big :=
      le_minIntervalCard_iff.mpr fun t ↦
        Nat.ceil_le.mpr (max_le (Nat.cast_nonneg _) (hall t))
    have hcast_le : (2 * B + ε₀) * r_big ≤ (minIntervalCard X r_big : ℝ) :=
      ((le_max_right 0 _).trans (Nat.le_ceil _)).trans (by exact_mod_cast hceil_le)
    have hdiv_le : 2 * B + ε₀ ≤ (minIntervalCard X r_big : ℝ) / r_big :=
      (le_div_iff₀ hr_big_pos).mpr hcast_le
    linarith
  push Not at hnot_all
  obtain ⟨t_big, ht_big⟩ := hnot_all
  obtain ⟨c₀, R₀, hR₀_ge, hR₀_bal, hR₀_left, hR₀_right, hR₀_good_R, hR₀_good_L⟩ :=
    bisection_density_drop hB hε₀ hδ_frac_pos hδ_frac_le hL_min_pos hδ N_steps 0 rfl (Nat.zero_le _)
      ⟨t_big + r_big / 2, r_big / 2,
        by have hpow : α₀ ^ (N_steps + 1) ≤ α₀ ^ (N_steps - 0) :=
             pow_le_pow_of_le_one hα₀_pos.le hα₀_lt1.le (by omega)
           have hdiv : L_min / α₀ ^ (N_steps - 0) ≤ L_min / α₀ ^ (N_steps + 1) :=
             div_le_div_of_nonneg_left hL_min_pos.le (pow_pos hα₀_pos _) hpow
           change L_min / α₀ ^ (N_steps - 0) ≤ r_big / 2
           linarith [hr_big_dens],
        by have hI : Icc (t_big + r_big / 2 - r_big / 2) (t_big + r_big / 2 + r_big / 2) =
               Icc t_big (t_big + r_big) := by
             ext u; simp only [mem_Icc]
             constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
           rw [hI, Nat.cast_zero, zero_mul, sub_zero, show 2 * (r_big / 2) = r_big by ring]
           exact ht_big.le⟩
  obtain ⟨c', hc'_dist, hc'_away⟩ := exists_shift_away_from_set hδ c₀
  let L : ℝ := R₀ / 3
  have hL_ge : L_min / 3 ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (div_pos hL_min_pos (by norm_num)) hL_ge
  let X' : Set ℝ := (fun u : ℝ ↦ u - c') '' X
  refine ⟨c', L, hL_ge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hc'_away u hu
  · intro y hy
    have hR0_eq : 3 * L = R₀ := by dsimp only [L]; ring
    rw [hR0_eq] at hy
    let y' : ℝ := min R₀ (y + δ / 3)
    have hy'_mem : y' ∈ Icc (δ_frac * R₀) R₀ :=
      ⟨le_min (by nlinarith [hδ_frac_le, hR₀_ge, hL_min_pos]) (by linarith [hy.1, hδ.1]),
        min_le_left _ _⟩
    have hsub : Icc (c' - y) (c' + y) ⊆ Icc (c₀ - y') (c₀ + y') ∪
        Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3) ∪ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀) := by
      have habs := abs_le.mp hc'_dist
      intro u ⟨hlo, hhi⟩
      rcases le_or_gt u (c₀ + R₀) with h1 | h1
      · rcases le_or_gt (c₀ - R₀) u with h2 | h2
        · exact Or.inl (Or.inl ⟨by
              rcases min_cases R₀ (y + δ / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> dsimp only [y'] <;>
                rw [hmin] <;> linarith [habs.1, habs.2], by
              rcases min_cases R₀ (y + δ / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> dsimp only [y'] <;>
                rw [hmin] <;> linarith [habs.1, habs.2]⟩)
        · exact Or.inr ⟨by linarith [habs.1, hy.2], h2⟩
      · exact Or.inl (Or.inr ⟨h1, by linarith [habs.2, hy.2]⟩)
    have himg_eq : (fun u : ℝ ↦ u - c') '' (X ∩ Icc (c' - y) (c' + y)) = X' ∩ Icc (-y) y := by
      ext z; simp only [X', mem_image, mem_inter_iff, mem_Icc]
      refine ⟨fun ⟨u, ⟨huX, hlo, hhi⟩, huz⟩ ↦ ⟨⟨u, huX, huz⟩, by linarith, by linarith⟩,
        fun ⟨⟨u, huX, huz⟩, hlo, hhi⟩ ↦ ⟨u, ⟨huX, by linarith, by linarith⟩, huz⟩⟩
    have hnc1 : (X' ∩ Icc (-y) y).ncard = (X ∩ Icc (c' - y) (c' + y)).ncard := by
      rw [← himg_eq, Set.ncard_image_of_injective _ sub_left_injective]
    have hfinA : (X ∩ Icc (c₀ - y') (c₀ + y')).Finite := hδ.finite_inter_Icc _ _
    have hfinB : (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)).Finite :=
      (hδ.finite_inter_Icc _ _).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
    have hfinC : (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).Finite :=
      (hδ.finite_inter_Icc _ _).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
    have hleft_le : (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinC] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinC.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs : |a - b| < δ := abs_lt.mpr
        ⟨by linarith [ha.2.1, hb.2.2, hδ.1], by linarith [hb.2.1, ha.2.2, hδ.1]⟩
      linarith
    have hright_le : (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinB] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinB.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs : |a - b| < δ := abs_lt.mpr
        ⟨by linarith [ha.2.1, hb.2.2, hδ.1], by linarith [hb.2.1, ha.2.2, hδ.1]⟩
      linarith
    have hnc_le : (X ∩ Icc (c' - y) (c' + y)).ncard ≤
        (X ∩ Icc (c₀ - y') (c₀ + y')).ncard + 2 := by
      have hsubX : X ∩ Icc (c' - y) (c' + y) ⊆
          (X ∩ Icc (c₀ - y') (c₀ + y')) ∪ (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)) ∪
            (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)) := by
        intro u ⟨huX, hlo, hhi⟩
        rcases hsub ⟨hlo, hhi⟩ with (h | h) | h
        · exact Or.inl (Or.inl ⟨huX, h⟩)
        · exact Or.inl (Or.inr ⟨huX, h⟩)
        · exact Or.inr ⟨huX, h⟩
      calc (X ∩ Icc (c' - y) (c' + y)).ncard
          ≤ ((X ∩ Icc (c₀ - y') (c₀ + y')) ∪ (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)) ∪
              (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀))).ncard :=
            Set.ncard_le_ncard hsubX ((hfinA.union hfinB).union hfinC)
        _ ≤ ((X ∩ Icc (c₀ - y') (c₀ + y')) ∪ (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3))).ncard +
              (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).ncard := Set.ncard_union_le _ _
        _ ≤ (X ∩ Icc (c₀ - y') (c₀ + y')).ncard + (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)).ncard +
              (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).ncard :=
            Nat.add_le_add_right (Set.ncard_union_le _ _) _
        _ ≤ (X ∩ Icc (c₀ - y') (c₀ + y')).ncard + 2 := by omega
    have hbal_y' := hR₀_bal y' hy'_mem
    have hy'_le : y' ≤ y + δ / 3 := min_le_right _ _
    have hcast : ((X' ∩ Icc (-y) y).ncard : ℝ) ≤ ((X ∩ Icc (c₀ - y') (c₀ + y')).ncard : ℝ) + 2 := by
      exact_mod_cast hnc1 ▸ hnc_le
    nlinarith [hδ.1, hε₀]
  · have habs := abs_le.mp hc'_dist
    have hR0_eq : 3 * L = R₀ := by dsimp only [L]; ring
    have hfinA : (X ∩ Ico (c₀ - δ / 3) c₀).Finite :=
      (hδ.finite_inter_Icc (c₀ - δ / 3) c₀).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
    have hfinB : (X ∩ Icc c₀ (c₀ + R₀)).Finite := hδ.finite_inter_Icc _ _
    have hfinC : (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)).Finite :=
      (hδ.finite_inter_Icc (c₀ + R₀) (c₀ + R₀ + δ / 3)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
    have hA1 : (X ∩ Ico (c₀ - δ / 3) c₀).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinA] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinA.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hC1 : (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinC] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinC.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hsub : (fun u : ℝ ↦ u + c') '' (X' ∩ Ioc 0 (3 * L)) ⊆
        (X ∩ Ico (c₀ - δ / 3) c₀) ∪ (X ∩ Icc c₀ (c₀ + R₀)) ∪
          (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)) := by
      rintro _ ⟨_, ⟨⟨u, huX, rfl⟩, hlo, hhi⟩, rfl⟩
      dsimp only at hlo hhi ⊢
      rw [sub_add_cancel]
      rcases lt_or_ge u c₀ with h1 | h1
      · exact Or.inl (Or.inl ⟨huX, by linarith [habs.1, hlo], h1⟩)
      · rcases le_or_gt u (c₀ + R₀) with h2 | h2
        · exact Or.inl (Or.inr ⟨huX, h1, h2⟩)
        · exact Or.inr ⟨huX, h2, by linarith [habs.2, hhi, hR0_eq]⟩
    have hcard_le : (X' ∩ Ioc 0 (3 * L)).ncard ≤ (X ∩ Icc c₀ (c₀ + R₀)).ncard + 2 := by
      rw [← Set.ncard_image_of_injective (X' ∩ Ioc 0 (3 * L)) (add_left_injective c')]
      have h2 := Set.ncard_le_ncard hsub ((hfinA.union hfinB).union hfinC)
      have h3 := (Set.ncard_union_le
          ((X ∩ Ico (c₀ - δ / 3) c₀) ∪ (X ∩ Icc c₀ (c₀ + R₀)))
          (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3))).trans
        (Nat.add_le_add_right
          (Set.ncard_union_le (X ∩ Ico (c₀ - δ / 3) c₀) (X ∩ Icc c₀ (c₀ + R₀))) _)
      omega
    have hcast : ((X' ∩ Ioc 0 (3 * L)).ncard : ℝ) ≤ ((X ∩ Icc c₀ (c₀ + R₀)).ncard : ℝ) + 2 := by
      exact_mod_cast hcard_le
    rw [hR0_eq] at hcast ⊢; linarith
  · have habs := abs_le.mp hc'_dist
    have hR0_eq : 3 * L = R₀ := by dsimp only [L]; ring
    have hfinA : (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).Finite :=
      (hδ.finite_inter_Icc (c₀ - R₀ - δ / 3) (c₀ - R₀)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
    have hfinB : (X ∩ Icc (c₀ - R₀) c₀).Finite := hδ.finite_inter_Icc _ _
    have hfinC : (X ∩ Ioc c₀ (c₀ + δ / 3)).Finite :=
      (hδ.finite_inter_Icc c₀ (c₀ + δ / 3)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
    have hA1 : (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinA] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinA.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hC1 : (X ∩ Ioc c₀ (c₀ + δ / 3)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinC] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinC.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hsub : (fun u : ℝ ↦ u + c') '' (X' ∩ Ico (-3 * L) 0) ⊆
        (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)) ∪ (X ∩ Icc (c₀ - R₀) c₀) ∪
          (X ∩ Ioc c₀ (c₀ + δ / 3)) := by
      rintro _ ⟨_, ⟨⟨u, huX, rfl⟩, hlo, hhi⟩, rfl⟩
      dsimp only at hlo hhi ⊢
      rw [sub_add_cancel]
      rcases lt_or_ge u (c₀ - R₀) with h1 | h1
      · exact Or.inl (Or.inl ⟨huX, by linarith [habs.1, hlo, hR0_eq], h1⟩)
      · rcases le_or_gt u c₀ with h2 | h2
        · exact Or.inl (Or.inr ⟨huX, h1, h2⟩)
        · exact Or.inr ⟨huX, h2, by linarith [habs.2, hhi]⟩
    have hcard_le : (X' ∩ Ico (-3 * L) 0).ncard ≤ (X ∩ Icc (c₀ - R₀) c₀).ncard + 2 := by
      rw [← Set.ncard_image_of_injective (X' ∩ Ico (-3 * L) 0) (add_left_injective c')]
      have h2 := Set.ncard_le_ncard hsub ((hfinA.union hfinB).union hfinC)
      have h3 := (Set.ncard_union_le
          ((X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)) ∪ (X ∩ Icc (c₀ - R₀) c₀))
          (X ∩ Ioc c₀ (c₀ + δ / 3))).trans
        (Nat.add_le_add_right
          (Set.ncard_union_le (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)) (X ∩ Icc (c₀ - R₀) c₀)) _)
      omega
    have hcast : ((X' ∩ Ico (-3 * L) 0).ncard : ℝ) ≤ ((X ∩ Icc (c₀ - R₀) c₀).ncard : ℝ) + 2 := by
      exact_mod_cast hcard_le
    rw [show -3 * L = -R₀ by linarith] at hcast ⊢
    rw [hR0_eq]
    linarith
  · intro y hy
    have habs := abs_le.mp hc'_dist
    have hR0_eq : 3 * L = R₀ := by dsimp only [L]; ring
    rw [hR0_eq] at hy
    let y' : ℝ := min R₀ (y + δ / 3)
    have hy'_mem : y' ∈ Icc (δ_frac * R₀) R₀ :=
      ⟨le_min (by nlinarith [hδ_frac_le, hR₀_ge, hL_min_pos]) (by linarith [hy.1, hδ.1]),
        min_le_left _ _⟩
    have hfinA : (X ∩ Ico (c₀ - δ / 3) c₀).Finite :=
      (hδ.finite_inter_Icc (c₀ - δ / 3) c₀).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
    have hfinB : (X ∩ Icc c₀ (c₀ + y')).Finite := hδ.finite_inter_Icc _ _
    have hfinC : (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)).Finite :=
      (hδ.finite_inter_Icc (c₀ + R₀) (c₀ + R₀ + δ / 3)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
    have hA1 : (X ∩ Ico (c₀ - δ / 3) c₀).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinA] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinA.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hC1 : (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinC] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinC.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hsub : (fun u : ℝ ↦ u + c') '' (X' ∩ Ioc 0 y) ⊆
        (X ∩ Ico (c₀ - δ / 3) c₀) ∪ (X ∩ Icc c₀ (c₀ + y')) ∪
          (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3)) := by
      rintro _ ⟨_, ⟨⟨u, huX, rfl⟩, hlo, hhi⟩, rfl⟩
      dsimp only at hlo hhi ⊢
      rw [sub_add_cancel]
      rcases lt_or_ge u c₀ with h1 | h1
      · exact Or.inl (Or.inl ⟨huX, by linarith [habs.1, hlo], h1⟩)
      · rcases le_or_gt u (c₀ + y') with h2 | h2
        · exact Or.inl (Or.inr ⟨huX, h1, h2⟩)
        · have hy'_eq : y' = R₀ := by
            rcases min_cases R₀ (y + δ / 3) with ⟨hmin, _⟩ | ⟨hmin, hle⟩
            · exact hmin
            · exfalso; linarith [habs.2, hhi, h2]
          exact Or.inr ⟨huX, hy'_eq ▸ h2, by linarith [habs.2, hhi, hy.2]⟩
    have hcard_le : (X' ∩ Ioc 0 y).ncard ≤ (X ∩ Icc c₀ (c₀ + y')).ncard + 2 := by
      rw [← Set.ncard_image_of_injective (X' ∩ Ioc 0 y) (add_left_injective c')]
      have h2 := Set.ncard_le_ncard hsub ((hfinA.union hfinB).union hfinC)
      have h3 := (Set.ncard_union_le
          ((X ∩ Ico (c₀ - δ / 3) c₀) ∪ (X ∩ Icc c₀ (c₀ + y')))
          (X ∩ Ioc (c₀ + R₀) (c₀ + R₀ + δ / 3))).trans
        (Nat.add_le_add_right
          (Set.ncard_union_le (X ∩ Ico (c₀ - δ / 3) c₀) (X ∩ Icc c₀ (c₀ + y'))) _)
      omega
    have hgood_y' := hR₀_good_R y' hy'_mem
    have hy'_le : y' ≤ y + δ / 3 := min_le_right _ _
    have hcast : ((X' ∩ Ioc 0 y).ncard : ℝ) ≤ ((X ∩ Icc c₀ (c₀ + y')).ncard : ℝ) + 2 := by
      exact_mod_cast hcard_le
    have hy'_mul : (2 * B + 4 * ε₀) * y' ≤ (2 * B + 4 * ε₀) * (y + δ / 3) :=
      mul_le_mul_of_nonneg_left hy'_le (by positivity)
    have hBδ_nn : 0 ≤ 2 * B * (δ / 3) := mul_nonneg (by positivity) (by linarith [hδ.1])
    have halg_end : (2 * B + 4 * ε₀) * (y + δ / 3) + 4 =
        (2 * B + 4 * ε₀) * y + ((2 * B + 2 * ε₀) * (2 * δ / 3) + 4) - 2 * B * (δ / 3) := by ring
    linarith only [hcast, hgood_y', hy'_mul, hBδ_nn, halg_end]
  · intro y hy
    have habs := abs_le.mp hc'_dist
    have hR0_eq : 3 * L = R₀ := by dsimp only [L]; ring
    rw [hR0_eq] at hy
    let y' : ℝ := min R₀ (y + δ / 3)
    have hy'_mem : y' ∈ Icc (δ_frac * R₀) R₀ :=
      ⟨le_min (by nlinarith [hδ_frac_le, hR₀_ge, hL_min_pos]) (by linarith [hy.1, hδ.1]),
        min_le_left _ _⟩
    have hfinA : (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).Finite :=
      (hδ.finite_inter_Icc (c₀ - R₀ - δ / 3) (c₀ - R₀)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, h2.le⟩
    have hfinB : (X ∩ Icc (c₀ - y') c₀).Finite := hδ.finite_inter_Icc _ _
    have hfinC : (X ∩ Ioc c₀ (c₀ + δ / 3)).Finite :=
      (hδ.finite_inter_Icc c₀ (c₀ + δ / 3)).subset fun _ ⟨hx, h1, h2⟩ ↦ ⟨hx, h1.le, h2⟩
    have hA1 : (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinA] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinA.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hC1 : (X ∩ Ioc c₀ (c₀ + δ / 3)).ncard ≤ 1 := by
      by_contra hgt; push Not at hgt
      rw [Set.ncard_eq_toFinset_card _ hfinC] at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega)
      rw [hfinC.mem_toFinset] at ha hb
      have hsep : δ ≤ |a - b| := by simpa [Real.dist_eq] using hδ.2 ha.1 hb.1 hab
      have habs' : |a - b| < δ :=
        abs_lt.mpr ⟨by linarith [ha.2.1, hb.2.2], by linarith [hb.2.1, ha.2.2]⟩
      linarith
    have hsub : (fun u : ℝ ↦ u + c') '' (X' ∩ Ico (-y) 0) ⊆
        (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)) ∪ (X ∩ Icc (c₀ - y') c₀) ∪
          (X ∩ Ioc c₀ (c₀ + δ / 3)) := by
      rintro _ ⟨_, ⟨⟨u, huX, rfl⟩, hlo, hhi⟩, rfl⟩
      dsimp only at hlo hhi ⊢
      rw [sub_add_cancel]
      rcases lt_or_ge u (c₀ - y') with h1 | h1
      · have hy'_eq : y' = R₀ := by
          rcases min_cases R₀ (y + δ / 3) with ⟨hmin, _⟩ | ⟨hmin, hle⟩
          · exact hmin
          · exfalso; linarith [habs.1, hlo, h1]
        exact Or.inl (Or.inl ⟨huX, by linarith [habs.1, hlo, hy.2], hy'_eq ▸ h1⟩)
      · rcases le_or_gt u c₀ with h2 | h2
        · exact Or.inl (Or.inr ⟨huX, h1, h2⟩)
        · exact Or.inr ⟨huX, h2, by linarith [habs.2, hhi]⟩
    have hcard_le : (X' ∩ Ico (-y) 0).ncard ≤ (X ∩ Icc (c₀ - y') c₀).ncard + 2 := by
      rw [← Set.ncard_image_of_injective (X' ∩ Ico (-y) 0) (add_left_injective c')]
      have h2 := Set.ncard_le_ncard hsub ((hfinA.union hfinB).union hfinC)
      have h3 := (Set.ncard_union_le
          ((X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)) ∪ (X ∩ Icc (c₀ - y') c₀))
          (X ∩ Ioc c₀ (c₀ + δ / 3))).trans
        (Nat.add_le_add_right
          (Set.ncard_union_le (X ∩ Ico (c₀ - R₀ - δ / 3) (c₀ - R₀)) (X ∩ Icc (c₀ - y') c₀)) _)
      omega
    have hgood_y' := hR₀_good_L y' hy'_mem
    have hy'_le : y' ≤ y + δ / 3 := min_le_right _ _
    have hcast : ((X' ∩ Ico (-y) 0).ncard : ℝ) ≤ ((X ∩ Icc (c₀ - y') c₀).ncard : ℝ) + 2 := by
      exact_mod_cast hcard_le
    have hy'_mul : (2 * B + 4 * ε₀) * y' ≤ (2 * B + 4 * ε₀) * (y + δ / 3) :=
      mul_le_mul_of_nonneg_left hy'_le (by positivity)
    have hBδ_nn : 0 ≤ 2 * B * (δ / 3) := mul_nonneg (by positivity) (by linarith [hδ.1])
    have halg_end : (2 * B + 4 * ε₀) * (y + δ / 3) + 4 =
        (2 * B + 4 * ε₀) * y + ((2 * B + 2 * ε₀) * (2 * δ / 3) + 4) - 2 * B * (δ / 3) := by ring
    linarith only [hcast, hgood_y', hy'_mul, hBδ_nn, halg_end]

end SubnyquistWindow

end Real
