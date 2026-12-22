module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Jacobi's One-Manifold Non-Expansivity Theorem

This module proves Jacobi's theorem prohibiting two-sided expansive homeomorphisms and topological
Anosov homeomorphisms on nonempty compact metric topological `1`-manifolds without boundary.

## Main declarations

- `Dynamics.not_isTwoSidedExpansive_of_chartedSpace_one`: a nonempty compact metric topological
  `1`-manifold without boundary admits no two-sided expansive homeomorphism.
- `Dynamics.not_isTopologicalAnosov_of_chartedSpace_one`: no homeomorphism of a nonempty compact
  metric topological `1`-manifold without boundary is topological Anosov.

## References

* Mayara Antunes, Bernardo Carvalho, Margoth Tacuri, *Sensitivity, local stable/unstable sets
  and shadowing*, arXiv:2012.08894 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Jacobi's one-dimensional non-expansivity theorem -/

section JacobiOneManifold

private lemma exists_dist_lt_zpow_Icc_le {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    (f : M ≃ₜ M) (N : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, δ < α ∧ ∀ u v : M, dist u v < δ →
      ∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) u) ((f ^ k) v) ≤ α := by
  have hV : {q : M × M | dist q.1 q.2 ≤ α} ∈ uniformity M :=
    Metric.mem_uniformity_dist.mpr ⟨α, hα, fun {_ _} h ↦ h.le⟩
  let K_fin : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let W : Set (M × M) :=
    ⋂ k ∈ K_fin, Prod.map ⇑(f ^ k) ⇑(f ^ k) ⁻¹' {q : M × M | dist q.1 q.2 ≤ α}
  have hW : W ∈ uniformity M := (Filter.biInter_finset_mem K_fin).mpr fun k _ ↦
    (CompactSpace.uniformContinuous_of_continuous (f ^ k).continuous) hV
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_uniformity_dist.mp hW
  refine ⟨min δ' (α / 2), lt_min hδ'_pos (half_pos hα),
    (min_le_right _ _).trans_lt (half_lt_self hα), fun u v huv k hk ↦ ?_⟩
  have hmem := hδ'_sub (huv.trans_le (min_le_left _ _))
  simp only [W, Set.mem_iInter, Finset.mem_Icc, K_fin, Set.mem_preimage, Prod.map_apply,
    Set.mem_ofPred_eq] at hmem
  exact hmem k (abs_le.mp hk)

private lemma exists_local_interval_chart {M : Type*} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (x : M) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ : ℝ → M, ContinuousOn φ (Set.Icc (-1 : ℝ) 1) ∧ Set.InjOn φ (Set.Icc (-1 : ℝ) 1) ∧
      (∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (φ '' Set.Ioo a b)) ∧
      φ 0 = x ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, dist (φ t) x < ρ := by
  let e := chartAt (EuclideanSpace ℝ (Fin 1)) x
  let c : EuclideanSpace ℝ (Fin 1) := e x
  let v₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  have hv₁0 : v₁ 0 = 1 := rfl
  have hv₁ : ‖v₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [hv₁0]
  have hpre_nhds : e.symm ⁻¹' Metric.ball x ρ ∩ e.target ∈ nhds c :=
    Filter.inter_mem ((e.continuousAt_symm (mem_chart_target _ x)).preimage_mem_nhds
      ((e.left_inv (mem_chart_source _ x)).symm ▸ Metric.ball_mem_nhds x hρ))
      (e.open_target.mem_nhds (mem_chart_target _ x))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ c + ((r / 2) * t) • v₁
  have hψ_cont : Continuous ψ :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  let L : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := ψ
      invFun := fun u ↦ (u 0 - c 0) / (r / 2)
      left_inv := fun t ↦ by
        dsimp only [ψ]
        rw [PiLp.add_apply, PiLp.smul_apply, hv₁0, smul_eq_mul, mul_one, add_sub_cancel_left]
        exact mul_div_cancel_left₀ t (half_pos hr_pos).ne'
      right_inv := fun u ↦ by
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        dsimp only [ψ]; rw [PiLp.add_apply, PiLp.smul_apply, hv₁0, smul_eq_mul, mul_one]
        linarith [mul_div_cancel₀ (u 0 - c 0) (half_pos hr_pos).ne']
      continuous_toFun := hψ_cont
      continuous_invFun :=
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const).div_const _ }
  have hψ_ball : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ψ t ∈ Metric.ball c r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv₁, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr_pos)]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mpr ht) (half_pos hr_pos).le]
  have hψ_targ : Set.MapsTo ψ (Set.Icc (-1 : ℝ) 1) e.target := fun t ht ↦ (hr_sub (hψ_ball t ht)).2
  refine ⟨e.symm ∘ ψ, e.continuousOn_symm.comp hψ_cont.continuousOn hψ_targ,
    (e.symm.injOn.mono hψ_targ.image_subset).comp L.injective.injOn (Set.mapsTo_image _ _),
    fun a b ha hb ↦ ?_, ?_, fun t ht ↦ (hr_sub (hψ_ball t ht)).1⟩
  · have hsub : Set.Ioo a b ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht ↦ ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
    rw [Set.image_comp]
    exact e.symm.isOpen_image_of_subset_source (L.isOpenMap _ isOpen_Ioo)
      ((Set.image_mono hsub).trans hψ_targ.image_subset)
  · simp only [Function.comp_apply, ψ, mul_zero, zero_smul, add_zero]
    exact e.left_inv (mem_chart_source _ x)

private lemma exists_finite_sentinel_set {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset M, ∀ C : Set M, IsConnected C →
      (∃ p ∈ C, ∃ q ∈ C, η ≤ dist p q) → (C ∩ ↑S).Nonempty := by
  classical
  choose φ hφ_cont _ hφ_open hφ0 hφ_dist using
    fun x : M ↦ exists_local_interval_chart x (by positivity : 0 < η / 3)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun y : M ↦ φ y '' Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (fun y ↦ hφ_open y (-1 / 2) (1 / 2) (by norm_num) (by norm_num))
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 0, ⟨by norm_num, by norm_num⟩, hφ0 x⟩)
  let S : Finset M := F.biUnion fun y ↦ {φ y (-3 / 4), φ y (3 / 4)}
  refine ⟨S, fun C hC ⟨p, hpC, q, hqC, hpq⟩ ↦ ?_⟩
  have hp_mem := hF (Set.mem_univ p); simp only [Set.mem_iUnion] at hp_mem
  obtain ⟨y, hyF, t₀, ht₀, hpt₀⟩ := hp_mem
  let U : Set M := φ y '' Set.Ioo (-3 / 4 : ℝ) (3 / 4)
  let K : Set M := φ y '' Set.Icc (-3 / 4 : ℝ) (3 / 4)
  have hsub34 : Set.Icc (-3 / 4 : ℝ) (3 / 4) ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hU_open : IsOpen U := hφ_open y (-3 / 4) (3 / 4) (by norm_num) (by norm_num)
  have hK_closed : IsClosed K :=
    (isCompact_Icc.image_of_continuousOn ((hφ_cont y).mono hsub34)).isClosed
  have hpU : p ∈ U := ⟨t₀, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, hpt₀⟩
  have hqK : q ∉ K := fun ⟨t₁, ht₁, hqt₁⟩ ↦ by
    linarith [hpt₀ ▸ hφ_dist y t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩,
      hqt₁ ▸ hφ_dist y t₁ (hsub34 ht₁), dist_triangle_right p q y]
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hCUK : C ⊆ U ∪ Kᶜ := fun z hzC ↦ by
    by_cases hzK : z ∈ K
    · obtain ⟨t, ht, rfl⟩ := hzK
      refine Or.inl ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩ <;>
        (rintro rfl; exact Set.eq_empty_iff_forall_notMem.mp hdisj _
          ⟨hzC, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hyF, by simp⟩)⟩)
    · exact Or.inr hzK
  have hUK_disj : C ∩ (U ∩ Kᶜ) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hzU, hzKc⟩ ↦
      hzKc (Set.image_mono Set.Ioo_subset_Icc_self hzU)
  rcases isPreconnected_iff_subset_of_disjoint.mp hC.isPreconnected U Kᶜ
      hU_open hK_closed.isOpen_compl hCUK hUK_disj with hsubU | hsubKc
  · exact hqK (Set.image_mono Set.Ioo_subset_Icc_self (hsubU hqC))
  · exact hsubKc hpC (Set.image_mono Set.Ioo_subset_Icc_self hpU)

private lemma exists_arc_grid {M : Type*} [MetricSpace M]
    (f : M ≃ₜ M) {β : ℝ → M} (hβ_cont : ContinuousOn β (Set.Icc (0 : ℝ) 1))
    (R : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ≤ R, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| < δ → dist ((f ^ (r : ℤ)) (β u)) ((f ^ (r : ℤ)) (β v)) < η := by
  let I01 := Set.Icc (0 : ℝ) 1
  have hV : {q : M × M | dist q.1 q.2 < η} ∈ uniformity M :=
    Metric.mem_uniformity_dist.mpr ⟨η, hη, fun {_ _} h ↦ h⟩
  let W : Set (I01 × I01) := ⋂ r ∈ Finset.range (R + 1),
    Prod.map (fun p : I01 ↦ (f ^ (r : ℤ)) (β p.val)) (fun p : I01 ↦ (f ^ (r : ℤ)) (β p.val)) ⁻¹'
      {q : M × M | dist q.1 q.2 < η}
  have hW : W ∈ uniformity I01 := (Filter.biInter_finset_mem _).mpr fun r _ ↦
    (CompactSpace.uniformContinuous_of_continuous ((f ^ (r : ℤ)).continuous.comp
      (hβ_cont.comp_continuous continuous_subtypeVal fun p ↦ p.property))) hV
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_uniformity_dist.mp hW
  refine ⟨δ, hδ_pos, fun r hr u hu v hv huv ↦ ?_⟩
  have hmem := hδ_sub (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) (by rwa [Subtype.dist_eq, Real.dist_eq])
  simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Prod.map_apply,
    Set.mem_ofPred_eq] at hmem
  exact hmem r (Nat.lt_succ_of_le hr)

private lemma exists_arc_pair_ge_at_future_time {M : Type*} [MetricSpace M]
    {ε₀ δ₀ δStar : ℝ} {f : M ≃ₜ M} {N₁ : ℕ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ / 2 < ε₀)
    (hstep1 : ∀ u v : M, dist u v ≤ δ₀ → dist (f u) (f v) ≤ ε₀)
    (hN₁ : ∀ u v : M,
      (∀ k : ℤ, |k| ≤ (N₁ : ℤ) → dist ((f ^ k) u) ((f ^ k) v) ≤ ε₀) → dist u v < δ₀ / 2)
    (hδStar_step : ∀ u v : M, dist u v < δStar →
      ∀ k : ℤ, |k| ≤ (N₁ : ℤ) → dist ((f ^ k) u) ((f ^ k) v) ≤ δ₀ / 2)
    {γ : ℝ → M} (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hγ_init : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) < δStar)
    (hexp_pos : ∃ n : ℕ, 0 < n ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      δ₀ / 2 < dist ((f ^ (n : ℤ)) (γ s)) ((f ^ (n : ℤ)) (γ t))) :
    ∃ m₁ : ℕ, N₁ < m₁ ∧ ∀ M_time : ℕ, m₁ ≤ M_time →
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        δStar ≤ dist ((f ^ (M_time : ℤ)) (γ s)) ((f ^ (M_time : ℤ)) (γ t)) := by
  classical
  set m₁ : ℕ := Nat.find hexp_pos
  have hm₁_spec := Nat.find_spec hexp_pos
  have hm₁_gt : N₁ < m₁ := by
    by_contra! hle; obtain ⟨_, s, hs, t, ht, hgt⟩ := hm₁_spec
    have habs : |(m₁ : ℤ)| ≤ (N₁ : ℤ) := by rw [abs_of_nonneg (Nat.cast_nonneg m₁)]; omega
    linarith [hδStar_step (γ s) (γ t) (hγ_init s hs t ht) (m₁ : ℤ) habs]
  let β : ℝ → M := fun s ↦ (f ^ (m₁ : ℤ)) (γ s)
  have hβ_cont : ContinuousOn β (Set.Icc (0 : ℝ) 1) :=
    (f ^ (m₁ : ℤ)).continuous.comp_continuousOn hγ_cont
  have hβ_back : ∀ k : ℕ, k ≤ N₁ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist ((f ^ (-(k : ℤ))) (β s)) ((f ^ (-(k : ℤ))) (β t)) ≤ ε₀ := by
    intro k hk s hs t ht
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply, β]
      have hnot := Nat.find_min hexp_pos (Nat.sub_lt hm₁_spec.1 zero_lt_one)
      have hprev_le : dist ((f ^ ((m₁ - 1 : ℕ) : ℤ)) (γ s))
          ((f ^ ((m₁ - 1 : ℕ) : ℤ)) (γ t)) ≤ δ₀ / 2 := by
        rcases Nat.eq_zero_or_pos (m₁ - 1) with h0 | hpos
        · rw [h0, Nat.cast_zero, zpow_zero, Homeomorph.one_apply]
          simpa only [zpow_zero, Homeomorph.one_apply] using
            hδStar_step (γ s) (γ t) (hγ_init s hs t ht) 0 (by simp)
        · by_contra! hlt; exact hnot ⟨hpos, s, hs, t, ht, hlt⟩
      have hstep_m1 : ∀ z : M, (f ^ (m₁ : ℤ)) z = f ((f ^ ((m₁ - 1 : ℕ) : ℤ)) z) := fun z ↦ by
        rw [show (m₁ : ℤ) = 1 + ((m₁ - 1 : ℕ) : ℤ) by omega, homeomorph_zpow_add_apply, zpow_one]
      rw [hstep_m1, hstep_m1]; exact hstep1 _ _ (by linarith)
    · have hnot := Nat.find_min hexp_pos (by omega : m₁ - k < m₁)
      have hle : dist ((f ^ ((m₁ - k : ℕ) : ℤ)) (γ s))
          ((f ^ ((m₁ - k : ℕ) : ℤ)) (γ t)) ≤ δ₀ / 2 := by
        by_contra! hlt; exact hnot ⟨by omega, s, hs, t, ht, hlt⟩
      have hshift : ∀ r : ℝ, (f ^ (-(k : ℤ))) (β r) = (f ^ ((m₁ - k : ℕ) : ℤ)) (γ r) := fun r ↦ by
        dsimp only [β]; rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun q : ℤ ↦ (f ^ q) (γ r)) (by omega)
      rw [hshift, hshift]; linarith
  refine ⟨m₁, hm₁_gt, fun M_time hM_ge ↦ ?_⟩
  set R : ℕ := M_time - m₁
  by_contra! hlt_all
  have hβ_R : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist ((f ^ (R : ℤ)) (β s)) ((f ^ (R : ℤ)) (β t)) < δStar := fun s hs t ht ↦ by
    simpa only [β, ← homeomorph_zpow_add_apply, show (R : ℤ) + (m₁ : ℤ) = (M_time : ℤ) by omega]
      using hlt_all s hs t ht
  let η_gap : ℝ := (ε₀ - δ₀ / 2) / 2
  have hη_gap_pos : 0 < η_gap := by dsimp only [η_gap]; linarith
  obtain ⟨δ_g, hδ_g_pos, hgrid⟩ := exists_arc_grid f hβ_cont R hη_gap_pos
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (1 / δ_g)
  have hL_pos : 0 < L := by exact_mod_cast lt_trans (one_div_pos.mpr hδ_g_pos) hL_gt
  have h1L_lt : (1 : ℝ) / L < δ_g := (one_div_lt (by positivity) hδ_g_pos).mpr hL_gt
  have hex_j : ∃ j : ℕ, j ≤ L ∧ ∃ r ≤ R,
      ∃ u ∈ Set.Icc (0 : ℝ) ((j : ℝ) / L), ∃ v ∈ Set.Icc (0 : ℝ) ((j : ℝ) / L),
        δ₀ / 2 < dist ((f ^ (r : ℤ)) (β u)) ((f ^ (r : ℤ)) (β v)) := by
    obtain ⟨_, s₀, hs₀, t₀, ht₀, hgt₀⟩ := hm₁_spec
    have hdiv1 : ((L : ℝ) / L) = 1 := div_self (by positivity)
    exact ⟨L, le_rfl, 0, Nat.zero_le R, s₀, hdiv1.symm ▸ hs₀, t₀, hdiv1.symm ▸ ht₀,
      by simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply, β] using hgt₀⟩
  set j₀ : ℕ := Nat.find hex_j
  obtain ⟨hj₀_le, r₀, hr₀_le, u₀, hu₀, v₀, hv₀, hgt_r₀⟩ := Nat.find_spec hex_j
  have hj₀_pos : 0 < j₀ := by
    by_contra h0; have hj0_eq : Nat.find hex_j = 0 := Nat.eq_zero_of_not_pos h0
    have hu0_le : u₀ ≤ 0 := by simpa only [hj0_eq, Nat.cast_zero, zero_div] using hu₀.2
    have hv0_le : v₀ ≤ 0 := by simpa only [hj0_eq, Nat.cast_zero, zero_div] using hv₀.2
    rw [le_antisymm hu0_le hu₀.1, le_antisymm hv0_le hv₀.1, dist_self] at hgt_r₀; linarith
  have hprev_j : ∀ r ≤ R, ∀ u ∈ Set.Icc (0 : ℝ) (((j₀ - 1 : ℕ) : ℝ) / L),
      ∀ v ∈ Set.Icc (0 : ℝ) (((j₀ - 1 : ℕ) : ℝ) / L),
        dist ((f ^ (r : ℤ)) (β u)) ((f ^ (r : ℤ)) (β v)) ≤ δ₀ / 2 := fun r hr u hu v hv ↦ by
    by_contra! hlt
    exact Nat.find_min hex_j (Nat.sub_lt hj₀_pos zero_lt_one)
      ⟨(Nat.sub_le j₀ 1).trans hj₀_le, r, hr, u, hu, v, hv, hlt⟩
  have hclamp_prev : ∀ x ∈ Set.Icc (0 : ℝ) ((j₀ : ℝ) / L),
      let x' := min x (((j₀ - 1 : ℕ) : ℝ) / L)
      x' ∈ Set.Icc (0 : ℝ) (((j₀ - 1 : ℕ) : ℝ) / L) ∧
        ∀ r ≤ R, dist ((f ^ (r : ℤ)) (β x)) ((f ^ (r : ℤ)) (β x')) ≤ η_gap := by
    intro x hx; set t_prev : ℝ := ((j₀ - 1 : ℕ) : ℝ) / L
    have hx_I01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hx.1, hx.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hj₀_le))⟩
    have ht_I01 : t_prev ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.sub_le j₀ 1).trans hj₀_le)⟩
    refine ⟨⟨le_min hx.1 (by positivity), min_le_right _ _⟩, fun r hr ↦ ?_⟩
    rcases le_total x t_prev with hle | hge
    · rw [min_eq_left hle, dist_self]; exact hη_gap_pos.le
    · rw [min_eq_right hge]
      have hlen : (j₀ : ℝ) / L - t_prev = (1 : ℝ) / L := by
        have hj_eq : (j₀ : ℝ) = ((j₀ - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hj₀_pos).symm
        dsimp only [t_prev]; rw [hj_eq]; ring
      exact (hgrid r hr x hx_I01 t_prev ht_I01
        (by rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [hx.2])).le
  have hu₀_I01 : u₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hu₀.1, hu₀.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hj₀_le))⟩
  have hv₀_I01 : v₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hv₀.1, hv₀.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hj₀_le))⟩
  have hwin : ∀ k : ℤ, |k| ≤ (N₁ : ℤ) →
      dist ((f ^ k) ((f ^ (r₀ : ℤ)) (β u₀))) ((f ^ k) ((f ^ (r₀ : ℤ)) (β v₀))) ≤ ε₀ := by
    intro k hk; set q : ℤ := k + (r₀ : ℤ)
    have hstep_q : ∀ r : ℝ, (f ^ k) ((f ^ (r₀ : ℤ)) (β r)) = (f ^ q) (β r) := fun r ↦
      (homeomorph_zpow_add_apply f k (r₀ : ℤ) (β r)).symm
    rw [hstep_q u₀, hstep_q v₀]
    have habs := abs_le.mp hk
    by_cases hq_neg : q < 0
    · rw [show q = -(((-q).toNat : ℕ) : ℤ) by omega]
      exact hβ_back (-q).toNat (by omega) u₀ hu₀_I01 v₀ hv₀_I01
    · by_cases hq_le : q ≤ (R : ℤ)
      · set r' : ℕ := q.toNat
        rw [show q = (r' : ℤ) from (Int.toNat_of_nonneg (by omega)).symm]
        have hr'_le : r' ≤ R := by omega
        obtain ⟨hu'_mem, hu'_dist⟩ := hclamp_prev u₀ hu₀
        obtain ⟨hv'_mem, hv'_dist⟩ := hclamp_prev v₀ hv₀
        set u' := min u₀ (((j₀ - 1 : ℕ) : ℝ) / L)
        set v' := min v₀ (((j₀ - 1 : ℕ) : ℝ) / L)
        have hsum : η_gap + δ₀ / 2 + η_gap = ε₀ := by dsimp only [η_gap]; ring
        linarith [hprev_j r' hr'_le u' hu'_mem v' hv'_mem, hu'_dist r' hr'_le, hv'_dist r' hr'_le,
          dist_triangle4 ((f ^ (r' : ℤ)) (β u₀)) ((f ^ (r' : ℤ)) (β u'))
            ((f ^ (r' : ℤ)) (β v')) ((f ^ (r' : ℤ)) (β v₀)),
          dist_comm ((f ^ (r' : ℤ)) (β v₀)) ((f ^ (r' : ℤ)) (β v'))]
      · have hq_split : ∀ x : M, (f ^ q) x = (f ^ (q - (R : ℤ))) ((f ^ (R : ℤ)) x) :=
          fun x ↦ by rw [← homeomorph_zpow_add_apply, sub_add_cancel]
        rw [hq_split (β u₀), hq_split (β v₀)]
        have hqR_abs : |q - (R : ℤ)| ≤ (N₁ : ℤ) := abs_le.mpr (by omega)
        linarith [hδStar_step _ _ (hβ_R u₀ hu₀_I01 v₀ hv₀_I01) (q - (R : ℤ)) hqR_abs]
  linarith [hN₁ _ _ hwin]

/-- **Jacobi's Theorem**: a nonempty compact metric topological `1`-manifold without boundary
(modeled on `EuclideanSpace ℝ (Fin 1)`) admits no two-sided expansive homeomorphism. -/
theorem not_isTwoSidedExpansive_of_chartedSpace_one {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (f : M ≃ₜ M) :
    ¬ IsTwoSidedExpansive f := by
  rintro ⟨c, hfc⟩
  let ε₀ : ℝ := c / 3
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith [hfc.1]
  have hε₀_le : ε₀ ≤ c := by dsimp only [ε₀]; linarith [hfc.1]
  obtain ⟨δ_u, hδ_u_pos, hδ_u_lt, hδ_u⟩ := exists_dist_lt_zpow_Icc_le f 1 hε₀_pos
  let δ₀ : ℝ := δ_u / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ_u_pos
  have hδ₀_lt : δ₀ / 2 < ε₀ := by dsimp only [δ₀]; linarith
  have hstep1 : ∀ u v : M, dist u v ≤ δ₀ →
      dist (f u) (f v) ≤ ε₀ ∧ dist (f.symm u) (f.symm v) ≤ ε₀ := fun u v huv ↦ by
    have huv_lt : dist u v < δ_u := by dsimp only [δ₀] at huv; linarith
    have h1 := hδ_u u v huv_lt 1 (by norm_num)
    have h2 := hδ_u u v huv_lt (-1) (by norm_num)
    rw [zpow_one] at h1
    rw [← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply, zpow_one] at h2
    exact ⟨h1, h2⟩
  obtain ⟨N₁, hN₁⟩ := hfc.exists_dist_lt_of_forall_abs_le hε₀_le (half_pos hδ₀_pos)
  obtain ⟨δStar, hδStar_pos, hδStar_lt, hδStar_step⟩ :=
    exists_dist_lt_zpow_Icc_le f N₁ (half_pos hδ₀_pos)
  obtain ⟨S_sent, hS_sent⟩ := exists_finite_sentinel_set (M := M) hδStar_pos
  let K₀ : ℕ := S_sent.card
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨φ, hφ_cont, hφ_inj, _, _, hφ_dist⟩ :=
    exists_local_interval_chart x₀ (half_pos hδStar_pos)
  let N_arcs : ℕ := 2 * K₀ + 1
  let a_pt (i : Fin N_arcs) : ℝ := ((3 * i.val : ℕ) : ℝ) / (3 * N_arcs : ℕ)
  let b_pt (i : Fin N_arcs) : ℝ := ((3 * i.val + 1 : ℕ) : ℝ) / (3 * N_arcs : ℕ)
  let γ (i : Fin N_arcs) (s : ℝ) : M := φ ((1 - s) * a_pt i + s * b_pt i)
  have hden_pos : (0 : ℝ) < (3 * N_arcs : ℕ) := by dsimp only [N_arcs]; positivity
  have hbounds : ∀ (i : Fin N_arcs) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      a_pt i ≤ (1 - s) * a_pt i + s * b_pt i ∧
        (1 - s) * a_pt i + s * b_pt i ≤ b_pt i := fun i s hs ↦ by
    have hab : a_pt i ≤ b_pt i :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hden_pos.le
    exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hparam_Icc11 : ∀ (i : Fin N_arcs) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      (1 - s) * a_pt i + s * b_pt i ∈ Set.Icc (-1 : ℝ) 1 := fun i s hs ↦ by
    have ha_ge : 0 ≤ a_pt i := by dsimp only [a_pt]; positivity
    have hb_le : b_pt i ≤ 1 :=
      (div_le_one hden_pos).mpr (by exact_mod_cast (by omega : 3 * i.val + 1 ≤ 3 * N_arcs))
    exact ⟨by linarith [(hbounds i s hs).1], (hbounds i s hs).2.trans hb_le⟩
  have hγ_cont : ∀ i : Fin N_arcs, ContinuousOn (γ i) (Set.Icc (0 : ℝ) 1) := fun i ↦
    hφ_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * a_pt i + s * b_pt i).continuousOn
      (hparam_Icc11 i)
  have hγ_init : ∀ i : Fin N_arcs,
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ i s) (γ i t) < δStar :=
    fun i s hs t ht ↦ by
      linarith [hφ_dist _ (hparam_Icc11 i s hs), hφ_dist _ (hparam_Icc11 i t ht),
        dist_triangle_right (γ i s) (γ i t) x₀]
  have hγ_disj : ∀ {i j : Fin N_arcs}, i ≠ j →
      Disjoint (γ i '' Set.Icc (0 : ℝ) 1) (γ j '' Set.Icc (0 : ℝ) 1) := fun {i j} hij ↦
    Set.disjoint_left.mpr fun _ ⟨s, hs, hzs⟩ ⟨t, ht, hzt⟩ ↦ by
      have heq_p := hφ_inj (hparam_Icc11 i s hs) (hparam_Icc11 j t ht) (hzs.trans hzt.symm)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hbi_aj : b_pt i < a_pt j := div_lt_div_of_pos_right
          (Nat.cast_lt.mpr (by omega : 3 * i.val + 1 < 3 * j.val)) hden_pos
        linarith [hbounds i s hs, hbounds j t ht]
      · have hbj_ai : b_pt j < a_pt i := div_lt_div_of_pos_right
          (Nat.cast_lt.mpr (by omega : 3 * j.val + 1 < 3 * i.val)) hden_pos
        linarith [hbounds i s hs, hbounds j t ht]
  have hex_sep : ∀ i : Fin N_arcs,
      (∃ n : ℕ, 0 < n ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        δ₀ / 2 < dist ((f ^ (n : ℤ)) (γ i s)) ((f ^ (n : ℤ)) (γ i t))) ∨
      (∃ n : ℕ, 0 < n ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        δ₀ / 2 < dist ((f.symm ^ (n : ℤ)) (γ i s)) ((f.symm ^ (n : ℤ)) (γ i t))) := fun i ↦ by
    have hne01 : γ i 0 ≠ γ i 1 := fun heq ↦ by
      have hp := hφ_inj (hparam_Icc11 i 0 ⟨le_rfl, zero_le_one⟩)
        (hparam_Icc11 i 1 ⟨zero_le_one, le_rfl⟩) heq
      simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hp
      linarith [div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self (3 * i.val))) hden_pos]
    obtain ⟨n, hn⟩ := (isTwoSidedExpansiveWith_iff_exists_gt.mp hfc).2 hne01
    have hgt_half : δ₀ / 2 < dist ((f ^ n) (γ i 0)) ((f ^ n) (γ i 1)) := by linarith
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · refine Or.inr ⟨(-n).toNat, by omega, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply,
        show -((-n).toNat : ℤ) = n by omega]; exact hgt_half
    · simp only [zpow_zero, Homeomorph.one_apply] at hgt_half
      linarith [hγ_init i 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩]
    · refine Or.inl ⟨n.toNat, by omega, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rwa [Int.toNat_of_nonneg hn_pos.le]
  classical
  let PosSet : Finset (Fin N_arcs) := Finset.univ.filter fun i ↦
    ∃ n : ℕ, 0 < n ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      δ₀ / 2 < dist ((f ^ (n : ℤ)) (γ i s)) ((f ^ (n : ℤ)) (γ i t))
  let NegSet : Finset (Fin N_arcs) := Finset.univ \ PosSet
  have hcard_sum : PosSet.card + NegSet.card = 2 * K₀ + 1 := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ PosSet), Finset.card_fin]
  have hcontradict : ∀ (g_map : M ≃ₜ M) (ArcSet : Finset (Fin N_arcs)), K₀ + 1 ≤ ArcSet.card →
      (∀ u v : M, dist u v ≤ δ₀ → dist (g_map u) (g_map v) ≤ ε₀) →
      (∀ u v : M, (∀ k : ℤ, |k| ≤ (N₁ : ℤ) → dist ((g_map ^ k) u) ((g_map ^ k) v) ≤ ε₀) →
        dist u v < δ₀ / 2) →
      (∀ u v : M, dist u v < δStar →
        ∀ k : ℤ, |k| ≤ (N₁ : ℤ) → dist ((g_map ^ k) u) ((g_map ^ k) v) ≤ δ₀ / 2) →
      (∀ i ∈ ArcSet, ∃ n : ℕ, 0 < n ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        δ₀ / 2 < dist ((g_map ^ (n : ℤ)) (γ i s)) ((g_map ^ (n : ℤ)) (γ i t))) → False := by
    intro g_map ArcSet hcard hg_step1 hg_N₁ hg_δStar hArc_exp
    choose m_fn _ hm_spec using fun i : ArcSet ↦
      exists_arc_pair_ge_at_future_time hδ₀_pos hδ₀_lt hg_step1 hg_N₁ hg_δStar
        (hγ_cont i.val) (hγ_init i.val) (hArc_exp i.val i.property)
    let M_star : ℕ := ArcSet.attach.sup m_fn
    have hhit : ∀ i : ArcSet,
        ((g_map ^ (M_star : ℤ)) '' (γ i.val '' Set.Icc (0 : ℝ) 1) ∩ ↑S_sent).Nonempty := fun i ↦ by
      obtain ⟨s, hs, t, ht, hdist_ge⟩ :=
        hm_spec i M_star (Finset.le_sup (Finset.mem_attach ArcSet i))
      have hconn_img : IsConnected ((g_map ^ (M_star : ℤ)) '' (γ i.val '' Set.Icc (0 : ℝ) 1)) :=
        ((isConnected_Icc zero_le_one).image (γ i.val) (hγ_cont i.val)).image _
          (g_map ^ (M_star : ℤ)).continuous.continuousOn
      exact hS_sent _ hconn_img ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hdist_ge⟩
    choose sentPt hsentPt using hhit
    let toSent : ArcSet → S_sent := fun i ↦ ⟨sentPt i, Finset.mem_coe.mp (hsentPt i).2⟩
    have hinj : Function.Injective toSent := fun i j hij ↦ Subtype.ext <| by
      by_contra hne
      obtain ⟨wi, hwi, hsent_i⟩ := (hsentPt i).1
      obtain ⟨wj, hwj, hsent_j⟩ := (hsentPt j).1
      have hw_eq : wi = wj := (g_map ^ (M_star : ℤ)).injective
        (hsent_i.trans ((congrArg Subtype.val hij).trans hsent_j.symm))
      exact Set.disjoint_left.mp (hγ_disj hne) hwi (hw_eq ▸ hwj)
    have hcard_le := Fintype.card_le_of_injective toSent hinj
    simp only [Fintype.card_coe] at hcard_le; omega
  rcases (by omega : K₀ + 1 ≤ PosSet.card ∨ K₀ + 1 ≤ NegSet.card) with hpos_card | hneg_card
  · exact hcontradict f PosSet hpos_card (fun u v huv ↦ (hstep1 u v huv).1) hN₁ hδStar_step
      fun i hi ↦ (Finset.mem_filter.mp hi).2
  · refine hcontradict f.symm NegSet hneg_card (fun u v huv ↦ (hstep1 u v huv).2)
      (fun u v hwin ↦ hN₁ u v fun k hk ↦ ?_) (fun u v huv k hk ↦ ?_) (fun i hi ↦ ?_)
    · have hsymm := hwin (-k) (by rwa [abs_neg])
      rwa [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply, neg_neg] at hsymm
    · rw [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply]
      exact hδStar_step u v huv (-k) (by rwa [abs_neg])
    · rcases hex_sep i with hp | hn
      · exact ((Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)).elim
      · exact hn

/-- **Jacobi's Corollary for Topological Anosov Homeomorphisms**: no homeomorphism of a nonempty
compact metric topological `1`-manifold without boundary is topological Anosov. -/
theorem not_isTopologicalAnosov_of_chartedSpace_one {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (f : M ≃ₜ M) :
    ¬ IsTopologicalAnosov f :=
  fun hf ↦ not_isTwoSidedExpansive_of_chartedSpace_one f hf.isTwoSidedExpansive

end JacobiOneManifold

end Dynamics
