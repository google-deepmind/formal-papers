module

public import PaperLib.Dynamics.Semigroup.Persistence

/-!
# Compact-Semiflow Uniform Persistence and Logistic Witnesses

This module establishes uniform $\rho$-persistence criteria from uniform weak $\rho$-persistence
under compactness hypotheses, together with positive and sharpness witnesses on the unit interval:
1. A general compactness-subsequence persistence principle
   (`isUniformlyPersistentOn_of_subseq`, private helper) combining excursion intervals
   from uniform weak persistence with sequential compactness of boundary-crossing states.
2. Compactness-assisted uniform persistence theorems on closed forward-invariant subsets $X$:
   - `Dynamics.Semigroup.isUniformlyPersistentOn_of_compact_closure_image`: when
     $\overline{S_{t_0}(X)}$ is compact for some $t_0 \ge 0$; and
   - `Dynamics.Semigroup.isUniformlyPersistentOn_of_isCompactGlobalAttractorOn`: when $S$ admits
     a compact global attractor relative to $X$.
3. Concrete witnesses on $[0, 1] \subseteq \mathbb{R}$ with $\rho = \mathrm{id}$: the closed-form
   logistic flow `Dynamics.Semigroup.logisticUnitFlow` as a positive witness via
   `Dynamics.Semigroup.isUniformlyPersistentOn_of_compact_closure_image`, and the identity flow
   `expContractionFlow 0` on $[0, 1]$ showing sharpness of uniform weak persistence.

## Main declarations

- `Dynamics.Semigroup.isUniformlyPersistentOn_of_compact_closure_image`: uniform persistence from
  uniform weak persistence and compactness of $\overline{S_{t_0}(X)}$.
- `Dynamics.Semigroup.isUniformlyPersistentOn_of_isCompactGlobalAttractorOn`: uniform persistence
  from uniform weak persistence and a relative compact global attractor.
- `Dynamics.Semigroup.logisticUnitFlow`: explicit logistic flow
  $x / (x + (1 - x) e^{-t})$ on $\mathbb{R}$.
- `Dynamics.Semigroup.isUniformlyPersistentOn_logisticUnitFlow`: positive uniform persistence
  witness for `Dynamics.Semigroup.logisticUnitFlow` on $[0, 1]$.
- `Dynamics.Semigroup.not_isUniformlyPersistentOn_expContractionFlow_zero_unit`: negative
  sharpness witness for `PaperLib.Dynamics.Semigroup.expContractionFlow` at $\gamma = 0$ on
  $[0, 1]$.

## References

* Dawit Denu, Sedar Ngoma, Rachidi B. Salako, *Analysis of a time-delayed HIV/AIDS epidemic
  model with education campaigns*, arXiv:2101.05925 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Compactness-assisted uniform persistence -/

section CompactPersistence

open Set Filter Topology

private lemma isCoboundedUnder_le_of_nonneg {f : ℝ → ℝ} (hf : ∀ᶠ t in atTop, 0 ≤ f t) :
    IsCoboundedUnder (· ≤ ·) atTop f :=
  ⟨0, fun _ ha ↦ let ⟨_, ht0, hta⟩ := (hf.and ha).exists; ht0.trans hta⟩

private lemma isBoundedUnder_le_of_subseq
    {E : Type*} [TopologicalSpace E] {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    (hX_closed : IsClosed X) (hX_inv : IsForwardInvariant S X)
    (hρ_cont : ContinuousOn ρ X) (T₀ : ℕ → ℝ)
    (h_subseq : ∀ (x : ℕ → E) (r : ℕ → ℝ), (∀ n, x n ∈ X) → (∀ n, T₀ n ≤ r n) →
      (∀ n, 0 ≤ r n) →
      ∃ yInf : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ S (r (φ k)) (x (φ k))) atTop (𝓝 yInf))
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ρ (S t x₀)) := by
  by_contra h_unbdd
  have h_ex : ∀ n : ℕ, ∃ t ≥ max (T₀ n) 0, (n : ℝ) < ρ (S t x₀) := by
    intro n
    by_contra h_all
    push Not at h_all
    exact h_unbdd ⟨(n : ℝ), eventually_atTop.mpr ⟨max (T₀ n) 0, h_all⟩⟩
  choose r hr_ge hr_lt using h_ex
  have hr₀ : ∀ n, T₀ n ≤ r n := fun n ↦ (le_max_left _ _).trans (hr_ge n)
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n ↦ (le_max_right _ _).trans (hr_ge n)
  rcases h_subseq (fun _ ↦ x₀) r (fun _ ↦ hx₀) hr₀ hr_nonneg with ⟨yInf, φ, hφ, hy_lim⟩
  have hy_mem : ∀ k, S (r (φ k)) x₀ ∈ X := fun k ↦ hX_inv (hr_nonneg (φ k)) hx₀
  have hyInf_X : yInf ∈ X := hX_closed.mem_of_tendsto hy_lim (Eventually.of_forall hy_mem)
  have hρ_lim : Tendsto (fun k ↦ ρ (S (r (φ k)) x₀)) atTop (𝓝 (ρ yInf)) :=
    (hρ_cont yInf hyInf_X).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall hy_mem))
  rcases (Metric.tendsto_nhds.mp hρ_lim) 1 zero_lt_one |> Eventually.exists_forall_of_atTop with
    ⟨K, hK⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (ρ yInf + 1)
  have h_le := hK (max K N) (le_max_left K N)
  rw [Real.dist_eq, abs_lt] at h_le
  have h_cast : (N : ℝ) ≤ (φ (max K N) : ℝ) := by
    exact_mod_cast (le_max_right K N).trans (hφ.id_le (max K N))
  linarith [hr_lt (φ (max K N))]

private theorem isUniformlyPersistentOn_of_subseq
    {E : Type*} [PseudoMetricSpace E] {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    (hX_closed : IsClosed X) (hX_inv : IsForwardInvariant S X) (hS : IsSemiflowOn S X)
    (hS_joint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ X))
    (hρ_cont : ContinuousOn ρ X)
    (hρ_pos : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ X, 0 < ρ x → 0 < ρ (S t x))
    (hweak : IsUniformlyWeaklyPersistentOn S X ρ)
    (T₀ : ℕ → ℝ)
    (h_subseq : ∀ (x : ℕ → E) (r : ℕ → ℝ), (∀ n, x n ∈ X) → (∀ n, T₀ n ≤ r n) →
      (∀ n, 0 ≤ r n) →
      ∃ yInf : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ S (r (φ k)) (x (φ k))) atTop (𝓝 yInf)) :
    IsUniformlyPersistentOn S X ρ := by
  classical
  by_contra h_not
  rcases isUniformlyWeaklyPersistentOn_iff.mp hweak with ⟨ε₀, hε₀, hweak_lim⟩
  let δ : ℕ → ℝ := fun n ↦ ε₀ / (4 * ((n : ℝ) + 2))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have h2δ_lt : ∀ n : ℕ, 2 * δ n < ε₀ / 2 := fun n ↦ by
    have h_eq : 2 * δ n = ε₀ / (2 * ((n : ℝ) + 2)) := by dsimp only [δ]; field_simp; ring
    rw [h_eq]
    exact div_lt_div_of_pos_left hε₀ zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2δ_lim : Tendsto (fun n : ℕ ↦ 2 * δ n) atTop (𝓝 0) := by
    have h_eq : (fun n : ℕ ↦ 2 * δ n) = fun n ↦ (ε₀ / 2) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      ext n; dsimp only [δ]; push_cast; field_simp; ring
    rw [h_eq, ← mul_zero (ε₀ / 2)]
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_mul (ε₀ / 2)
  have h_ex : ∀ n : ℕ, ∃ x ∈ X, 0 < ρ x ∧ Filter.liminf (fun t ↦ ρ (S t x)) atTop ≤ δ n := by
    intro n; by_contra h_all; push Not at h_all
    exact h_not (isUniformlyPersistentOn_iff.mpr ⟨δ n, hδ_pos n, h_all⟩)
  choose x hx_mem hx_pos hx_liminf using h_ex
  have hx_nonneg : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ ρ (S t (x n)) :=
    fun n _ ht ↦ (hρ_pos ht (x n) (hx_mem n) (hx_pos n)).le
  have hx_cobdd_ge : ∀ n : ℕ, IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ρ (S t (x n))) := fun n ↦
    (isBoundedUnder_le_of_subseq
      hX_closed hX_inv hρ_cont T₀ h_subseq (hx_mem n)).isCoboundedUnder_ge
  have hT_ex : ∀ n : ℕ, ∃ t ≥ max (T₀ n) 0, ε₀ < ρ (S t (x n)) := fun n ↦
    exists_ge_lt_of_lt_trajLimsup
      (isCoboundedUnder_le_of_nonneg ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hx_nonneg n ht))
      (by rw [trajLimsup_def]; exact hweak_lim (x n) (hx_mem n) (hx_pos n)) (max (T₀ n) 0)
  choose T hT_ge hT_gt using hT_ex
  have hT₀_le : ∀ n, T₀ n ≤ T n := fun n ↦ (le_max_left _ _).trans (hT_ge n)
  have hT_nonneg : ∀ n, 0 ≤ T n := fun n ↦ (le_max_right _ _).trans (hT_ge n)
  have hs_ex : ∀ n : ℕ, ∃ s ≥ T n + 1, ρ (S s (x n)) < 2 * δ n := fun n ↦
    frequently_atTop.mp (Filter.frequently_lt_of_liminf_lt (hx_cobdd_ge n)
      ((hx_liminf n).trans_lt (lt_two_mul_self (hδ_pos n)))) (T n + 1)
  choose s hs_ge hs_lt using hs_ex
  have h_traj_cont : ∀ n : ℕ, ContinuousOn (fun t ↦ ρ (S t (x n))) (Ici 0) := fun n ↦
    hρ_cont.comp (hS_joint.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨ht, hx_mem n⟩) fun _ ht ↦ hX_inv ht (hx_mem n)
  let A : ℕ → Set ℝ := fun n ↦ Icc (T n) (s n) ∩ (fun t ↦ ρ (S t (x n))) ⁻¹' Ici (ε₀ / 2)
  let r : ℕ → ℝ := fun n ↦ sSup (A n)
  have hr_mem : ∀ n : ℕ, r n ∈ A n := fun n ↦
    (((h_traj_cont n).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (hT_nonneg n))))
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
      ⟨T n, ⟨le_rfl, by linarith [hs_ge n]⟩, ((half_lt_self hε₀).trans (hT_gt n)).le⟩
      ⟨s n, fun _ ht ↦ ht.1.2⟩
  have hr_ge_T₀ : ∀ n, T₀ n ≤ r n := fun n ↦ (hT₀_le n).trans (hr_mem n).1.1
  have hr_nonneg : ∀ n, 0 ≤ r n := fun n ↦ (hT_nonneg n).trans (hr_mem n).1.1
  have hr_le_s : ∀ n, r n ≤ s n := fun n ↦ (hr_mem n).1.2
  have hs_nonneg : ∀ n, 0 ≤ s n := fun n ↦ (hr_nonneg n).trans (hr_le_s n)
  have hr_lt_s : ∀ n, r n < s n := fun n ↦ lt_of_le_of_ne (hr_le_s n) fun h_eq ↦ by
    have h1 : ε₀ / 2 ≤ ρ (S (s n) (x n)) := h_eq ▸ (hr_mem n).2
    linarith [hs_lt n, h2δ_lt n]
  have hIoc_lt : ∀ n : ℕ, ∀ t ∈ Ioc (r n) (s n), ρ (S t (x n)) < ε₀ / 2 := by
    intro n t ht; by_contra h_not_lt; push Not at h_not_lt
    have ht_mem : t ∈ A n := ⟨⟨(hr_mem n).1.1.trans ht.1.le, ht.2⟩, h_not_lt⟩
    exact not_le_of_gt ht.1 (le_csSup ⟨s n, fun _ hu ↦ hu.1.2⟩ ht_mem)
  have hr_eq : ∀ n : ℕ, ρ (S (r n) (x n)) = ε₀ / 2 := by
    intro n
    refine le_antisymm ?_ (hr_mem n).2
    let u : ℕ → ℝ := fun m ↦ r n + (s n - r n) / ((m : ℝ) + 1)
    have hu_mem : ∀ m : ℕ, u m ∈ Ioc (r n) (s n) := fun m ↦ by
      have hpos : 0 < s n - r n := sub_pos.mpr (hr_lt_s n)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      refine ⟨lt_add_of_pos_right _ (div_pos hpos (by positivity)), ?_⟩
      have hle : (s n - r n) / ((m : ℝ) + 1) ≤ s n - r n := div_le_self hpos.le hm1
      linarith
    have hu_lim : Tendsto u atTop (𝓝 (r n)) := by
      have h0 : Tendsto (fun m : ℕ ↦ (s n - r n) * (1 / ((m : ℝ) + 1)))
          atTop (𝓝 ((s n - r n) * 0)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (s n - r n)
      rw [mul_zero] at h0
      simpa [u, div_eq_mul_inv] using tendsto_const_nhds.add h0
    have hρ_lim : Tendsto (fun m ↦ ρ (S (u m) (x n))) atTop (𝓝 (ρ (S (r n) (x n)))) :=
      ((h_traj_cont n) (r n) (hr_nonneg n)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall fun m ↦ (hr_nonneg n).trans (hu_mem m).1.le))
    exact le_of_tendsto hρ_lim
      (Eventually.of_forall fun m ↦ (hIoc_lt n (u m) (hu_mem m)).le)
  have hIcc_le : ∀ n : ℕ, ∀ t ∈ Icc (r n) (s n), ρ (S t (x n)) ≤ ε₀ / 2 := by
    intro n t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact (hr_eq n).le
    · exact (hIoc_lt n t ⟨hlt, ht.2⟩).le
  rcases h_subseq x r hx_mem hr_ge_T₀ hr_nonneg with ⟨yInf, φ, hφ, hy_lim⟩
  let y : ℕ → E := fun k ↦ S (r (φ k)) (x (φ k))
  have hy_mem : ∀ k, y k ∈ X := fun k ↦ hX_inv (hr_nonneg (φ k)) (hx_mem (φ k))
  have hyInf_X : yInf ∈ X := hX_closed.mem_of_tendsto hy_lim (Eventually.of_forall hy_mem)
  have hρy_lim : Tendsto (fun k ↦ ρ (y k)) atTop (𝓝 (ρ yInf)) :=
    (hρ_cont yInf hyInf_X).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall hy_mem))
  have hρy_eq : ρ yInf = ε₀ / 2 :=
    tendsto_nhds_unique hρy_lim (by simp only [y, hr_eq]; exact tendsto_const_nhds)
  have hyInf_pos : 0 < ρ yInf := by rw [hρy_eq]; exact half_pos hε₀
  let d : ℕ → ℝ := fun k ↦ s (φ k) - r (φ k)
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦ sub_nonneg.mpr (hr_le_s (φ k))
  by_cases h_bdd : ∃ M : ℝ, ∀ N : ℕ, ∃ k ≥ N, d k ≤ M
  · rcases h_bdd with ⟨M, hM⟩
    let ψ : ℕ → ℕ := Nat.rec (hM 0).choose fun _ prev ↦ (hM (prev + 1)).choose
    have hψ_step : ∀ j, ψ j + 1 ≤ ψ (j + 1) := fun j ↦ (hM (ψ j + 1)).choose_spec.1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ hψ_step j
    have hdψ_mem : ∀ j, d (ψ j) ∈ Icc 0 M := fun j ↦ by
      refine ⟨hd_nonneg (ψ j), ?_⟩
      cases j with
      | zero => exact (hM 0).choose_spec.2
      | succ j => exact (hM (ψ j + 1)).choose_spec.2
    rcases isCompact_Icc.isSeqCompact hdψ_mem with ⟨dStar, hdStar_mem, θ, hθ_mono, hdθ_lim⟩
    let χ : ℕ → ℕ := fun i ↦ φ (ψ (θ i))
    have hχ_mono : StrictMono χ := hφ.comp (hψ_mono.comp hθ_mono)
    have h_pair_lim : Tendsto (fun i ↦ (d (ψ (θ i)), y (ψ (θ i)))) atTop (𝓝 (dStar, yInf)) :=
      hdθ_lim.prodMk_nhds (hy_lim.comp (hψ_mono.comp hθ_mono).tendsto_atTop)
    have hS_lim : Tendsto (fun i ↦ S (d (ψ (θ i))) (y (ψ (θ i)))) atTop (𝓝 (S dStar yInf)) :=
      (hS_joint (dStar, yInf) ⟨hdStar_mem.1, hyInf_X⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_pair_lim
          (Eventually.of_forall fun i ↦ ⟨hd_nonneg (ψ (θ i)), hy_mem (ψ (θ i))⟩))
    have hS_eq : ∀ i, S (d (ψ (θ i))) (y (ψ (θ i))) = S (s (χ i)) (x (χ i)) := fun i ↦ by
      dsimp only [d, y, χ]
      rw [← hS.map_add (hd_nonneg (ψ (θ i))) (hr_nonneg (χ i)) (hx_mem (χ i)), sub_add_cancel]
    have hρS_lim :
        Tendsto (fun i ↦ ρ (S (s (χ i)) (x (χ i)))) atTop (𝓝 (ρ (S dStar yInf))) := by
      have h_mem_X : ∀ i, S (s (χ i)) (x (χ i)) ∈ X :=
        fun i ↦ hX_inv (hs_nonneg (χ i)) (hx_mem (χ i))
      exact (hρ_cont (S dStar yInf) (hX_inv hdStar_mem.1 hyInf_X)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hS_lim.congr hS_eq) (Eventually.of_forall h_mem_X))
    have hρS_le : ρ (S dStar yInf) ≤ 0 :=
      le_of_tendsto_of_tendsto' hρS_lim (h2δ_lim.comp hχ_mono.tendsto_atTop)
        fun i ↦ (hs_lt (χ i)).le
    exact not_le_of_gt (hρ_pos hdStar_mem.1 yInf hyInf_X hyInf_pos) hρS_le
  · push Not at h_bdd
    have h_ev_le : ∀ t ≥ 0, ρ (S t yInf) ≤ ε₀ / 2 := by
      intro t ht
      rcases h_bdd t with ⟨N, hN⟩
      have h_k : ∀ k ≥ N, ρ (S t (y k)) ≤ ε₀ / 2 := fun k hk ↦ by
        have ht_le : t ≤ d k := (hN k hk).le
        have h_eq : S t (y k) = S (r (φ k) + t) (x (φ k)) := by
          dsimp only [y]
          rw [← hS.map_add ht (hr_nonneg (φ k)) (hx_mem (φ k)), add_comm]
        rw [h_eq]
        exact hIcc_le (φ k) (r (φ k) + t) ⟨by linarith, by dsimp only [d] at ht_le; linarith⟩
      have hSt_lim : Tendsto (fun k ↦ S t (y k)) atTop (𝓝 (S t yInf)) :=
        ((hS.continuousOn ht) yInf hyInf_X).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
            (Eventually.of_forall hy_mem))
      have hρSt_lim : Tendsto (fun k ↦ ρ (S t (y k))) atTop (𝓝 (ρ (S t yInf))) :=
        (hρ_cont (S t yInf) (hX_inv ht hyInf_X)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSt_lim
            (Eventually.of_forall fun k ↦ hX_inv ht (hy_mem k)))
      exact le_of_tendsto hρSt_lim (eventually_atTop.mpr ⟨N, h_k⟩)
    have h_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ρ (S t yInf)) :=
      isCoboundedUnder_le_of_nonneg
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hρ_pos ht yInf hyInf_X hyInf_pos).le)
    have h_sup_le : Filter.limsup (fun t ↦ ρ (S t yInf)) atTop ≤ ε₀ / 2 :=
      Filter.limsup_le_of_le h_cobdd ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ h_ev_le _ ht)
    linarith [hweak_lim yInf hyInf_X hyInf_pos]

/-- **Compactness-assisted uniform persistence (compact image closure)**: if $X$ is closed and
forward invariant under a jointly continuous semiflow $S$ on $[0, \infty) \times X$,
$\rho$ is continuous on $X$ and preserves strict positivity along forward trajectories,
$\overline{S_{t_0}(X)}$ is compact for some $t_0 \ge 0$, and $S$ is uniformly weakly
$\rho$-persistent on $X$, then $S$ is uniformly $\rho$-persistent on $X$. -/
theorem isUniformlyPersistentOn_of_compact_closure_image
    {E : Type*} [PseudoMetricSpace E] {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    (hX_closed : IsClosed X) (hX_inv : IsForwardInvariant S X) (hS : IsSemiflowOn S X)
    (hS_joint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ X))
    (hρ_cont : ContinuousOn ρ X)
    (hρ_pos : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ X, 0 < ρ x → 0 < ρ (S t x))
    (hcomp : ∃ t₀ ≥ 0, IsCompact (closure (S t₀ '' X)))
    (hweak : IsUniformlyWeaklyPersistentOn S X ρ) :
    IsUniformlyPersistentOn S X ρ := by
  rcases hcomp with ⟨t₀, ht₀, hK⟩
  refine isUniformlyPersistentOn_of_subseq hX_closed hX_inv hS hS_joint hρ_cont hρ_pos hweak
    (fun _ ↦ t₀) fun x r hx hr _ ↦ ?_
  have hy_mem : ∀ n, S (r n) (x n) ∈ closure (S t₀ '' X) := fun n ↦ by
    have h_sub : 0 ≤ r n - t₀ := sub_nonneg.mpr (hr n)
    have h_eq : S (r n) (x n) = S t₀ (S (r n - t₀) (x n)) := by
      rw [← hS.map_add ht₀ h_sub (hx n), add_sub_cancel]
    rw [h_eq]
    exact subset_closure ⟨S (r n - t₀) (x n), hX_inv h_sub (hx n), rfl⟩
  rcases hK.isSeqCompact hy_mem with ⟨yInf, _, φ, hφ, hy_lim⟩
  exact ⟨yInf, φ, hφ, hy_lim⟩

/-- **Compactness-assisted uniform persistence (relative compact global attractor)**: if $X$ is
closed and forward invariant under a jointly continuous semiflow $S$ on $[0, \infty) \times X$,
$\rho$ is continuous on $X$ and preserves strict positivity along forward trajectories, $S$ admits a
compact global attractor relative to $X$, and $S$ is uniformly weakly $\rho$-persistent on $X$, then
$S$ is uniformly $\rho$-persistent on $X$. -/
theorem isUniformlyPersistentOn_of_isCompactGlobalAttractorOn
    {E : Type*} [PseudoMetricSpace E] {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    (hX_closed : IsClosed X) (hX_inv : IsForwardInvariant S X) (hS : IsSemiflowOn S X)
    (hS_joint : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ici 0 ×ˢ X))
    (hρ_cont : ContinuousOn ρ X)
    (hρ_pos : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ X, 0 < ρ x → 0 < ρ (S t x))
    (hattr : ∃ A : Set E, IsCompactGlobalAttractorOn S X A)
    (hweak : IsUniformlyWeaklyPersistentOn S X ρ) :
    IsUniformlyPersistentOn S X ρ := by
  rcases hattr with ⟨A, hA⟩
  have h_unif : ∀ n : ℕ, ∃ T : ℝ,
      ∀ t ≥ T, Metric.hausdorffESemidist (S t '' X) A < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have h_ev := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_zero.mp (uniformlyAttracts_iff.mp hA.uniformlyAttracts))
        (ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1)))) (ENNReal.ofReal_pos.mpr (by positivity)))
    rcases h_ev with ⟨T, hT⟩
    refine ⟨T, fun t ht ↦ (hT t ht).trans_lt ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (div_lt_div_of_pos_left zero_lt_one (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  choose unifTime hunifTime using h_unif
  refine isUniformlyPersistentOn_of_subseq hX_closed hX_inv hS hS_joint hρ_cont hρ_pos hweak
    unifTime fun x r hx hr _ ↦ ?_
  have ha_ex : ∀ n : ℕ, ∃ a ∈ A, dist (S (r n) (x n)) a < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.exists_dist_lt_of_hausdorffESemidist_lt (hunifTime n (r n) (hr n)) ⟨x n, hx n, rfl⟩
  choose a ha_mem ha_dist using ha_ex
  rcases hA.isCompact.isSeqCompact ha_mem with ⟨yInf, _, φ, hφ, ha_lim⟩
  refine ⟨yInf, φ, hφ, ?_⟩
  rw [Metric.tendsto_nhds] at ha_lim ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have h_inv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  filter_upwards [ha_lim (ε / 2) hε2, (Metric.tendsto_nhds.mp h_inv) (ε / 2) hε2] with k hk₁ hk₂
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk₂
  calc
    dist (S (r (φ k)) (x (φ k))) yInf ≤
        dist (S (r (φ k)) (x (φ k))) (a (φ k)) + dist (a (φ k)) yInf := dist_triangle _ _ _
    _ < 1 / ((φ k : ℝ) + 1) + ε / 2 := add_lt_add (ha_dist (φ k)) hk₁
    _ < ε / 2 + ε / 2 := add_lt_add_left hk₂ (ε / 2)
    _ = ε := add_halves ε

end CompactPersistence

/-! ### Domain-authentic persistence and sharpness witnesses on `[0, 1]` -/

section CompactPersistenceWitnesses

open Set Filter Topology

/-- Explicit logistic flow $S_t(x) = x / (x + (1 - x) e^{-t})$ on $\mathbb{R}$. -/
noncomputable def logisticUnitFlow (t x : ℝ) : ℝ :=
  x / (x + (1 - x) * Real.exp (-t))

/-- Function-level definitional equality for `Dynamics.Semigroup.logisticUnitFlow`. -/
lemma logisticUnitFlow_def :
    logisticUnitFlow = fun t x ↦ x / (x + (1 - x) * Real.exp (-t)) :=
  rfl

/-- Pointwise evaluation of `Dynamics.Semigroup.logisticUnitFlow`. -/
@[simp, grind =]
lemma logisticUnitFlow_apply (t x : ℝ) :
    logisticUnitFlow t x = x / (x + (1 - x) * Real.exp (-t)) :=
  rfl

private lemma logisticUnitFlow_denom_pos (t : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < x + (1 - x) * Real.exp (-t) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · simp [Real.exp_pos]
  · have h_nonneg : 0 ≤ (1 - x) * Real.exp (-t) :=
      mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le
    linarith

/-- At time $t = 0$, `Dynamics.Semigroup.logisticUnitFlow` acts as the identity on $\mathbb{R}$. -/
@[grind =]
lemma logisticUnitFlow_zero (x : ℝ) : logisticUnitFlow 0 x = x := by
  simp [logisticUnitFlow_apply]

/-- Semigroup/group law for `Dynamics.Semigroup.logisticUnitFlow` on $[0, 1]$. -/
lemma logisticUnitFlow_add (t s : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    logisticUnitFlow (t + s) x = logisticUnitFlow t (logisticUnitFlow s x) := by
  have hs_pos : 0 < x + (1 - x) * Real.exp (-s) := logisticUnitFlow_denom_pos s hx
  have hexp : Real.exp (-(t + s)) = Real.exp (-t) * Real.exp (-s) := by
    rw [neg_add, Real.exp_add]
  have hts_pos : 0 < x + (1 - x) * (Real.exp (-t) * Real.exp (-s)) := by
    rw [← hexp]; exact logisticUnitFlow_denom_pos (t + s) hx
  simp only [logisticUnitFlow_apply]
  have hy_denom :
      x / (x + (1 - x) * Real.exp (-s)) +
        (1 - x / (x + (1 - x) * Real.exp (-s))) * Real.exp (-t) ≠ 0 := by
    have h_eq : x / (x + (1 - x) * Real.exp (-s)) +
          (1 - x / (x + (1 - x) * Real.exp (-s))) * Real.exp (-t) =
        (x + (1 - x) * (Real.exp (-t) * Real.exp (-s))) / (x + (1 - x) * Real.exp (-s)) := by
      field_simp [hs_pos.ne']; ring
    rw [h_eq]
    exact (div_pos hts_pos hs_pos).ne'
  rw [hexp]
  field_simp [hs_pos.ne', hts_pos.ne', hy_denom]
  ring

/-- Forward invariance of $[0, 1]$ under `Dynamics.Semigroup.logisticUnitFlow`. -/
lemma isForwardInvariant_logisticUnitFlow_unit :
    IsForwardInvariant logisticUnitFlow (Icc (0 : ℝ) 1) := by
  intro t _ x hx
  have hd_pos : 0 < x + (1 - x) * Real.exp (-t) := logisticUnitFlow_denom_pos t hx
  rw [mem_Icc, logisticUnitFlow_apply]
  refine ⟨div_nonneg hx.1 hd_pos.le, div_le_one_of_le₀ ?_ hd_pos.le⟩
  have h_nonneg : 0 ≤ (1 - x) * Real.exp (-t) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le
  linarith

/-- `Dynamics.Semigroup.logisticUnitFlow` is a continuous semiflow on $[0, 1]$. -/
lemma isSemiflowOn_logisticUnitFlow_unit :
    IsSemiflowOn logisticUnitFlow (Icc (0 : ℝ) 1) := by
  refine ⟨fun x _ ↦ logisticUnitFlow_zero x,
    fun t s _ _ x hx ↦ logisticUnitFlow_add t s hx, fun t _ ↦ ?_⟩
  rw [funext (logisticUnitFlow_apply t)]
  refine continuousOn_id.div (continuousOn_id.add
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)) ?_
  intro x hx
  exact (logisticUnitFlow_denom_pos t hx).ne'

/-- Positive witness: `Dynamics.Semigroup.logisticUnitFlow` is uniformly $\mathrm{id}$-persistent
on $[0, 1]$, deduced from
`Dynamics.Semigroup.isUniformlyPersistentOn_of_compact_closure_image`. -/
theorem isUniformlyPersistentOn_logisticUnitFlow :
    IsUniformlyPersistentOn logisticUnitFlow (Icc (0 : ℝ) 1) id := by
  have h_joint : ContinuousOn (fun p : ℝ × ℝ ↦ logisticUnitFlow p.1 p.2)
      (Ici 0 ×ˢ Icc (0 : ℝ) 1) := by
    have h_eq : (fun p : ℝ × ℝ ↦ logisticUnitFlow p.1 p.2) =
        fun p : ℝ × ℝ ↦ p.2 / (p.2 + (1 - p.2) * Real.exp (-p.1)) :=
      funext fun p ↦ logisticUnitFlow_apply p.1 p.2
    rw [h_eq]
    refine continuousOn_snd.div (continuousOn_snd.add
      ((continuousOn_const.sub continuousOn_snd).mul
        (Real.continuous_exp.comp continuous_fst.neg).continuousOn)) ?_
    intro p hp
    exact (logisticUnitFlow_denom_pos p.1 hp.2).ne'
  have h_pos : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1, 0 < id x → 0 < id (logisticUnitFlow t x) :=
    fun t _ x hx hx_pos ↦ by
      rw [id_eq] at hx_pos ⊢
      rw [logisticUnitFlow_apply]
      exact div_pos hx_pos (logisticUnitFlow_denom_pos t hx)
  have h_comp : ∃ t₀ ≥ 0, IsCompact (closure (logisticUnitFlow t₀ '' Icc (0 : ℝ) 1)) := by
    refine ⟨0, le_rfl, ?_⟩
    have himg : logisticUnitFlow 0 '' Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext y; simp
    rw [himg, isClosed_Icc.closure_eq]
    exact isCompact_Icc
  have h_weak : IsUniformlyWeaklyPersistentOn logisticUnitFlow (Icc (0 : ℝ) 1) id := by
    refine isUniformlyWeaklyPersistentOn_iff.mpr ⟨1 / 2, by norm_num, fun x hx hx_pos ↦ ?_⟩
    rw [id_eq] at hx_pos
    have h_den : Tendsto (fun t : ℝ ↦ x + (1 - x) * Real.exp (-t)) atTop (𝓝 x) := by
      have h_exp :
          Tendsto (fun t : ℝ ↦ x + (1 - x) * Real.exp (-t)) atTop (𝓝 (x + (1 - x) * 0)) :=
        tendsto_const_nhds.add
          ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 - x))
      simpa using h_exp
    have h_lim : Tendsto (fun t : ℝ ↦ id (logisticUnitFlow t x)) atTop (𝓝 1) := by
      have h_eq : (fun t : ℝ ↦ id (logisticUnitFlow t x)) =
          fun t : ℝ ↦ x / (x + (1 - x) * Real.exp (-t)) := by
        ext t; simp [logisticUnitFlow_apply]
      rw [h_eq]
      have h_div := (tendsto_const_nhds (x := x)).div h_den hx_pos.ne'
      rwa [div_self hx_pos.ne'] at h_div
    rw [h_lim.limsup_eq]
    norm_num
  exact isUniformlyPersistentOn_of_compact_closure_image isClosed_Icc
    isForwardInvariant_logisticUnitFlow_unit isSemiflowOn_logisticUnitFlow_unit h_joint
    continuousOn_id h_pos h_comp h_weak

/-- Negative sharpness witness: on the compact forward-invariant interval $[0, 1]$, the identity
flow `expContractionFlow 0` satisfies all topological, semiflow, compactness, and positivity
hypotheses of `Dynamics.Semigroup.isUniformlyPersistentOn_of_compact_closure_image` except
uniform weak persistence, and fails uniform $\mathrm{id}$-persistence. -/
theorem not_isUniformlyPersistentOn_expContractionFlow_zero_unit :
    ¬ IsUniformlyPersistentOn (expContractionFlow (E := ℝ) 0) (Icc (0 : ℝ) 1) id := by
  rw [isUniformlyPersistentOn_iff]
  rintro ⟨ε, hε, hlim⟩
  let x : ℝ := min (ε / 2) 1
  have hx_pos : 0 < x := lt_min (half_pos hε) zero_lt_one
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx_pos.le, min_le_right _ _⟩
  have hfun : (fun t ↦ id (expContractionFlow (E := ℝ) 0 t x)) = fun _ ↦ x := by
    ext t; simp [expContractionFlow_apply]
  have hinf : Filter.liminf (fun t ↦ id (expContractionFlow (E := ℝ) 0 t x)) atTop = x := by
    rw [hfun, Filter.liminf_const]
  have hlt := hlim x hx_mem hx_pos
  rw [hinf] at hlt
  linarith [min_le_left (ε / 2) 1]

end CompactPersistenceWitnesses

end Dynamics.Semigroup
