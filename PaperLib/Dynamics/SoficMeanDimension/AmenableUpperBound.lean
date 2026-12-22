module

public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Dynamics.Amenable.MeanDimension
public import PaperLib.Dynamics.SoficMeanDimension.Defs
public import PaperLib.Dynamics.SoficMeanDimension.Quasitiling
public import PaperLib.Dynamics.SoficMeanDimension.SparseCone
public import PaperLib.Topology.Dimension.ProductDimension

/-!
# Amenable Upper Bound for Sofic Mean Dimension

This module proves Hanfeng Li's general amenable upper bound: for every continuous action of a
countable discrete amenable group $G$ (finite or infinite) on a nonempty compact metrizable space
$X$ and every sequential sofic approximation $\Sigma = ((d_i), (\sigma_i))$ of $G$,
$$\mathrm{mdim}_\Sigma(X, G) \le \mathrm{mdim}(X, G).$$

## Main declarations

- `Dynamics.exists_lebesgue_number_finset_cover`: Lebesgue number lemma for finite open covers of
  nonempty compact metric spaces.
- `Dynamics.geometric_series_finset_le`: finite geometric-series bound for the multiscale
  quasitiling base $1 + 3\delta / 4$.
- `Dynamics.hasFoelnerSets_of_amenable`: bridge from `TauCeti.Amenable G` to
  `TauCeti.HasFoelnerSets G`.
- `Dynamics.soficMeanDim_le_meanDim`: general amenable upper bound
  $\mathrm{mdim}_\Sigma(X, G) \le \mathrm{mdim}(X, G)$.

## References

* Lei Jin, Yixiao Qiao, *Mean dimension of product spaces: a fundamental formula*,
  arXiv:2102.10358 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Pointwise symmDiff Topology

namespace Dynamics

section CompactMetricCovers

variable {X : Type*} [TopologicalSpace X]

private lemma isOpen_ball_of_isCompatibleMetric {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) (x : X) (r : ℝ) :
    IsOpen {y : X | ρ y x < r} := by
  rw [hρ.isOpen_iff]
  intro y hy
  change ρ y x < r at hy
  refine ⟨r - ρ y x, sub_pos.mpr hy, fun z hz ↦ ?_⟩
  change ρ z y < r - ρ y x at hz
  change ρ z x < r
  have htri := hρ.dist_triangle z y x
  linarith

private lemma exists_finset_open_cover_diam_lt [CompactSpace X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ (⋃ U ∈ 𝒰, U) = Set.univ ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, ρ x y < ε := by
  classical
  let B : X → Set X := fun x ↦ {y : X | ρ y x < ε / 3}
  have hB_open : ∀ x : X, IsOpen (B x) := fun x ↦ isOpen_ball_of_isCompatibleMetric hρ x (ε / 3)
  have hB_cov : Set.univ ⊆ ⋃ x : X, B x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by change ρ x x < ε / 3; rw [hρ.dist_self]; positivity⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover B hB_open hB_cov
  refine ⟨S.image B, ?_, ?_, ?_⟩
  · rintro U hU
    rcases Finset.mem_image.mp hU with ⟨x, _, rfl⟩
    exact hB_open x
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
    exact Set.mem_iUnion₂.mpr ⟨B x, Finset.mem_image_of_mem B hxS, hyx⟩
  · rintro U hU x hx y hy
    rcases Finset.mem_image.mp hU with ⟨z, _, rfl⟩
    have hxz : ρ x z < ε / 3 := hx
    have hyz : ρ y z < ε / 3 := hy
    have hzy : ρ z y < ε / 3 := by rwa [hρ.dist_comm]
    linarith [hρ.dist_triangle x z y]

/-- Existence of a positive Lebesgue number for any finite open cover of a nonempty compact space
equipped with a compatible metric `ρ`. -/
theorem exists_lebesgue_number_finset_cover [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ ε > 0, ∀ x : X, ∃ U ∈ 𝒰, ∀ y : X, ρ y x < ε → y ∈ U := by
  classical
  have hex : ∀ x : X, ∃ (U : Set X) (r : ℝ), U ∈ 𝒰 ∧ 0 < r ∧ ∀ y : X, ρ y x < r → y ∈ U := by
    intro x
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰_cov ▸ Set.mem_univ x)
    obtain ⟨r, hr, hball⟩ := (hρ.isOpen_iff U).mp (h𝒰_open U hU) x hxU
    exact ⟨U, r, hU, hr, hball⟩
  choose U_of r_of hU_mem hr_pos hr_sub using hex
  let B : X → Set X := fun x ↦ {y : X | ρ y x < r_of x / 2}
  have hB_open : ∀ x : X, IsOpen (B x) := fun x ↦
    isOpen_ball_of_isCompatibleMetric hρ x (r_of x / 2)
  have hB_cov : Set.univ ⊆ ⋃ x : X, B x := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by change ρ x x < r_of x / 2; rw [hρ.dist_self]; linarith [hr_pos x]⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover B hB_open hB_cov
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have hmem := hS (Set.mem_univ ‹Nonempty X›.some)
      simp at hmem
    · exact hne
  let ε : ℝ := (S.inf' hSne r_of) / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [div_pos_iff_of_pos_right zero_lt_two, Finset.lt_inf'_iff]
    exact fun x _ ↦ hr_pos x
  refine ⟨ε, hε_pos, fun z ↦ ?_⟩
  obtain ⟨x, hxS, hzx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ z))
  refine ⟨U_of x, hU_mem x, fun y hyz ↦ hr_sub x y ?_⟩
  have hε_le : ε ≤ r_of x / 2 :=
    div_le_div_of_nonneg_right (Finset.inf'_le r_of hxS) zero_le_two
  have hzx' : ρ z x < r_of x / 2 := hzx
  linarith [hρ.dist_triangle y z x]

private lemma exists_isFolnerInvariant_widimWith_le {G : Type*} [Group G]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {M : ℝ} (hM : MulAction.HasMeanDimLT G X M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : ℝ) (K₀ : Finset G) (θ₀ : ℝ), 0 < γ ∧ 0 < θ₀ ∧
      ∀ S : Finset G, S.Nonempty → Group.IsFolnerInvariant K₀ θ₀ S →
        0 < M - γ ∧
        widimWith (groupDynDist G ρ S) ε ≤ (Nat.floor ((M - γ) * (S.card : ℝ)) : ℕ∞) ∧
        ((widimWith (groupDynDist G ρ S) ε).toNat : ℝ) ≤ (M - γ) * (S.card : ℝ) := by
  obtain ⟨𝒰, h𝒰_open, h𝒰_cov, hmesh⟩ := exists_finset_open_cover_diam_lt hρ hε
  rcases hM with ⟨_, γ, hγ, hspec⟩
  obtain ⟨K₀, θ₀, hθ₀, hF⟩ := hspec 𝒰 h𝒰_open h𝒰_cov
  refine ⟨γ, K₀, θ₀, hγ, hθ₀, fun S hSne hinv ↦ ?_⟩
  have hdim_lt : (coverDim (finsetCoverJoin G S 𝒰) : ℝ) < (M - γ) * (S.card : ℝ) :=
    hF S hSne ((Group.isFolnerInvariant_iff.mp hinv).2)
  have hdim_nn : (0 : ℝ) ≤ (coverDim (finsetCoverJoin G S 𝒰) : ℝ) := Nat.cast_nonneg _
  have hprod_pos : 0 < (M - γ) * (S.card : ℝ) := hdim_nn.trans_lt hdim_lt
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hMγ_pos : 0 < M - γ := (mul_pos_iff_of_pos_right hScard_pos).mp hprod_pos
  have hdim_le_floor : coverDim (finsetCoverJoin G S 𝒰) ≤ Nat.floor ((M - γ) * (S.card : ℝ)) :=
    Nat.le_floor hdim_lt.le
  have hwidim_le : widimWith (groupDynDist G ρ S) ε ≤ (Nat.floor ((M - γ) * (S.card : ℝ)) : ℕ∞) :=
    (widimWith_groupDynDist_le_coverDim_finsetCoverJoin hρ h𝒰_open h𝒰_cov hmesh hSne).trans
      (ENat.natCast_le_natCast.mpr hdim_le_floor)
  have htoNat_le : (widimWith (groupDynDist G ρ S) ε).toNat ≤ Nat.floor ((M - γ) * (S.card : ℝ)) :=
    (ENat.toNat_le_toNat hwidim_le (by simp)).trans_eq (ENat.toNat_natCast _)
  have hreal_le : ((widimWith (groupDynDist G ρ S) ε).toNat : ℝ) ≤ (M - γ) * (S.card : ℝ) :=
    (Nat.cast_le.mpr htoNat_le).trans (Nat.floor_le hprod_pos.le)
  exact ⟨hMγ_pos, hwidim_le, hreal_le⟩

end CompactMetricCovers

section AmenableUpperBound

/-- Partial geometric-series bound $\sum_{s < k} (1 + 3\delta / 4)^{-s} \le (1 + 3\delta / 4) /
(3\delta / 4)$ for $\delta > 0$. -/
theorem geometric_series_finset_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) ≤ (1 + 3 * δ / 4) / (3 * δ / 4) := by
  let q : ℝ := 1 + 3 * δ / 4
  let r : ℝ := 1 / q
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt_one : r < 1 := by
    dsimp [r, q]
    rw [div_lt_one hq_pos]
    dsimp [q]
    linarith
  have hrew : (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) = ∑ s ∈ Finset.range k, r ^ s :=
    Finset.sum_congr rfl fun s _ ↦ by dsimp [r, q]; rw [one_div_pow]
  rw [hrew]
  refine ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).sum_le_tsum (Finset.range k)
    fun s _ ↦ pow_nonneg hr_nonneg s).trans_eq ?_
  rw [tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
  dsimp [r, q]
  field_simp [hq_pos.ne', (show (3 * δ / 4 : ℝ) ≠ 0 by positivity)]
  ring

/-- Every discrete amenable group (`TauCeti.Amenable G`) admits Følner sets in the sense of
`TauCeti.HasFoelnerSets G`. -/
theorem hasFoelnerSets_of_amenable (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G] :
    TauCeti.HasFoelnerSets G := by
  classical
  rw [TauCeti.hasFoelnerSets_iff]
  intro K ε hε
  obtain ⟨S, hinv⟩ :=
    Group.Amenable.exists_isFolnerInvariant (G := G) (insert 1 K) (half_pos hε)
  refine ⟨S, (Group.isFolnerInvariant_iff.mp hinv).1, fun g hg ↦ ?_⟩
  have h1 := hinv.ncard_sdiff_lt (Finset.mem_insert_self 1 K) (Finset.mem_insert_of_mem hg)
  rw [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset] at h1
  have hcard_smul : (g • S).card = S.card :=
    Finset.card_image_of_injective S (MulAction.injective g)
  have h2 : ((g • S) \ S).card = (S \ (g • S)).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, hcard_smul, Finset.inter_comm]
  have hsymm : ((g • S) ∆ S).card = ((g • S) \ S).card + (S \ (g • S)).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hcast : (((g • S) ∆ S).card : ℝ) =
      (((g • S) \ S).card : ℝ) + ((S \ (g • S)).card : ℝ) := by exact_mod_cast hsymm
  have hcast2 : (((g • S) \ S).card : ℝ) = ((S \ (g • S)).card : ℝ) := by exact_mod_cast h2
  linarith

private lemma soficMeanDimWith_le_ofReal_of_hasMeanDimLT {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (hσ : Group.IsSoficApproxSeq d σ)
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {M : ℝ} (hM_pos : 0 < M)
    (hM : MulAction.HasMeanDimLT G X M) :
    soficMeanDimWith G d σ ρ ≤ (ENNReal.ofReal M : WithBot ℝ≥0∞) := by
  classical
  have hG_folner : TauCeti.HasFoelnerSets G := hasFoelnerSets_of_amenable G
  refine iSup_le fun ε ↦ ?_
  have hε_pos : 0 < ε.val := ε.property
  let N : ℕ := (widimWith ρ (ε.val / 2)).toNat
  have hwidim_N : widimWith ρ (ε.val / 2) ≤ (N : ℕ∞) :=
    (ENat.natCast_toNat (widimWith_lt_top hρ (half_pos hε_pos)).ne).symm.le
  obtain ⟨rQ, hQ_ne, gQ, hgQ⟩ := exists_isEpsEmbeddingWith_polyhedralSkeleton hρ hwidim_N
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨γ, K₀, θ₀, hγ, hθ₀, hFolner_bound⟩ :=
    exists_isFolnerInvariant_widimWith_le hρ hM (half_pos hε_pos)
  have hMγ_pos : 0 < M - γ := by
    obtain ⟨S₁, hS₁⟩ := Group.Amenable.exists_isFolnerInvariant (G := G) K₀ hθ₀
    exact (hFolner_bound S₁ (Group.isFolnerInvariant_iff.mp hS₁).1 hS₁).1
  let δ₀ : ℝ := min (1 / 8) (min (γ / (2 * M)) (γ / (32 * ((N : ℝ) + 1))))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₀_le_8 : δ₀ ≤ 1 / 8 := min_le_left _ _
  have hδ₀_le_M : δ₀ ≤ γ / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_le_N : δ₀ ≤ γ / (32 * ((N : ℝ) + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hMγ_div_le : (M - γ) / (1 - δ₀) ≤ M - γ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have hmul : δ₀ * M ≤ γ / 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp hδ₀_le_M
      linarith
    nlinarith
  let q_base : ℝ := 1 + 3 * δ₀ / 4
  have hq_gt_one : 1 < q_base := by dsimp [q_base]; linarith
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < γ / 8) hN_pos)
      (inv_lt_one_of_one_lt₀ hq_gt_one)
  let η_cov : ℝ := 1 / q_base ^ k + 2 * δ₀ ^ 2 * ∑ s ∈ Finset.range k, 1 / q_base ^ s
  have hη_cov_bound : η_cov * ((N : ℝ) + 1) ≤ γ / 4 := by
    have hterm1 : (1 / q_base ^ k) * ((N : ℝ) + 1) ≤ γ / 8 := by
      have h1 := (lt_div_iff₀ hN_pos).mp hk
      rw [← one_div, one_div_pow] at h1
      exact h1.le
    have hgeom := geometric_series_finset_le hδ₀_pos k
    have hsum_le : 2 * δ₀ ^ 2 * (∑ s ∈ Finset.range k, 1 / q_base ^ s) ≤ 4 * δ₀ := by
      have h1 : 2 * δ₀ ^ 2 * (∑ s ∈ Finset.range k, 1 / q_base ^ s) ≤
          2 * δ₀ ^ 2 * (q_base / (3 * δ₀ / 4)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      have hq_le : q_base ≤ 3 / 2 := by dsimp [q_base]; linarith
      have h2 : 2 * δ₀ ^ 2 * (q_base / (3 * δ₀ / 4)) = (8 / 3) * q_base * δ₀ := by
        field_simp [hδ₀_pos.ne']; ring
      nlinarith
    have hterm2 : (2 * δ₀ ^ 2 * ∑ s ∈ Finset.range k, 1 / q_base ^ s) * ((N : ℝ) + 1) ≤ γ / 8 := by
      have hδN : δ₀ * ((N : ℝ) + 1) ≤ γ / 32 := by
        have := (le_div_iff₀ (by positivity : 0 < 32 * ((N : ℝ) + 1))).mp hδ₀_le_N
        linarith
      nlinarith
    dsimp [η_cov]
    linarith
  obtain ⟨E, hE_inv, _, hE_nest⟩ :=
    Group.exists_nested_isFolnerInvariant hG_folner K₀ ∅ hθ₀ (by positivity : 0 < δ₀ ^ 2 / 2) k
  let F : Finset G := Finset.univ.biUnion E
  have hEF : ∀ r : Fin k, E r ⊆ F := fun r ↦ Finset.subset_biUnion_of_mem E (Finset.mem_univ r)
  let sumE : ℝ := ∑ r : Fin k, ((E r).card : ℝ)
  have hsumE_nonneg : 0 ≤ sumE := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let τ : ℝ := (ε.val / 4) * √(γ / (4 * ((N : ℝ) + 1) * (sumE + 1)))
  have hτ_pos : 0 < τ := by positivity
  refine (iInf₂_le F ⟨τ, hτ_pos⟩).trans ?_
  have h_ev_good : ∀ᶠ i in atTop,
      ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ) ≤ δ₀ ^ 2 * (d i : ℝ) := by
    have hlim := tendsto_card_sdiff_soficGoodSet_div E F hσ
    filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hδ₀_pos))] with i hi
    have hdi_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hσ.pos i)
    exact ((div_lt_iff₀ hdi_pos).mp hi).le
  have h_ev_le : ∀ᶠ i in atTop,
      divNatWithBot
        (widimWithBot (fun a b : ↥(soficMapSet G ρ F τ (σ i)) ↦ prodDistInfty ρ a.val b.val) ε.val)
        (d i) ≤ (ENNReal.ofReal M : WithBot ℝ≥0∞) := by
    filter_upwards [h_ev_good] with i hgood_i
    rcases isEmpty_or_nonempty ↥(soficMapSet G ρ F τ (σ i)) with hemp | hne_map
    · simp
    · obtain ⟨W, m, idx, c, D', hQ, hW_D, _, hW_bound⟩ :=
        exists_isSoficQuasitiling E F hδ₀_pos hδ₀_le_8
          (fun r ↦ (Group.isFolnerInvariant_iff.mp (hE_inv r)).1) hE_nest (σ i)
      have hW_compl : ((Finset.univ \ W).card : ℝ) ≤ η_cov * (d i : ℝ) := by
        have hsum_nn : 0 ≤ ∑ s ∈ Finset.range k, 1 / q_base ^ s :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hstep : (∑ s ∈ Finset.range k, 1 / q_base ^ s) *
              (δ₀ ^ 2 * (d i : ℝ) + ((Finset.univ \ soficGoodSet E F (σ i)).card : ℝ)) ≤
            (∑ s ∈ Finset.range k, 1 / q_base ^ s) * (2 * δ₀ ^ 2 * (d i : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hsum_nn
        have hdiv_eq : (d i : ℝ) / q_base ^ k = (1 / q_base ^ k) * (d i : ℝ) := by ring
        dsimp [η_cov] at *
        linarith
      choose rP hP_ne fP hfP using fun r : Fin k ↦
        exists_isEpsEmbeddingWith_polyhedralSkeleton
          (hρ.groupDynDist (Group.isFolnerInvariant_iff.mp (hE_inv r)).1)
          (hFolner_bound (E r) (Group.isFolnerInvariant_iff.mp (hE_inv r)).1 (hE_inv r)).2.1
      let d_r : Fin k → ℕ := fun r ↦ Nat.floor ((M - γ) * ((E r).card : ℝ))
      have hP_dim : ∀ r : Fin k, HasCoveringDimLE (PolyhedralSkeleton (d_r r) (rP r)) (d_r r) :=
        fun r ↦ (isCompact_and_hasCoveringDimLE_polyhedralSkeleton (d_r r) (rP r)).2
      have hP_comp : ∀ r : Fin k, CompactSpace (PolyhedralSkeleton (d_r r) (rP r)) :=
        fun r ↦ isCompact_iff_compactSpace.mp
          (isCompact_and_hasCoveringDimLE_polyhedralSkeleton (d_r r) (rP r)).1
      let P_prod := ∀ t : Fin m, PolyhedralSkeleton (d_r (idx t)) (rP (idx t))
      let D_i : ℕ := ∑ t : Fin m, d_r (idx t)
      have hP_prod_dim : HasCoveringDimLE P_prod D_i := by
        simpa [P_prod, D_i] using PaperLib.HasCoveringDimLE.pi_of_compact_metrizable
          (ι := Fin m) (X := fun t : Fin m ↦ PolyhedralSkeleton (d_r (idx t)) (rP (idx t)))
          (d := fun t ↦ d_r (idx t)) (fun t ↦ hP_dim (idx t))
      let L_i : ℕ := Nat.floor ((η_cov + ((N : ℝ) + 1)⁻¹ * (γ / 4)) * (d i : ℝ))
      let w_fn : ↥(soficMapSet G ρ F τ (σ i)) → Fin (d i) → Set.Icc (0 : ℝ) 1 := fun φ v ↦
        if hv : ∃ (t : Fin m) (s : G), s ∈ D' t ∧ σ i s (c t) = v then
          ⟨min 1 (max 0 (ρ (φ.val v) (hv.choose_spec.choose • φ.val (c hv.choose)) - ε.val / 4)),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
        else ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      have hw_cont : ∀ v : Fin (d i),
          Continuous (fun φ : ↥(soficMapSet G ρ F τ (σ i)) ↦ w_fn φ v) := fun v ↦ by
        by_cases hv : ∃ (t : Fin m) (s : G), s ∈ D' t ∧ σ i s (c t) = v
        · have heq : (fun φ : ↥(soficMapSet G ρ F τ (σ i)) ↦ w_fn φ v) = fun φ ↦
              ⟨min 1 (max 0 (ρ (φ.val v) (hv.choose_spec.choose • φ.val (c hv.choose)) -
                  ε.val / 4)),
                ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ :=
            funext fun _ ↦ dite_eq_left hv
          rw [heq]
          let valSub : ↥(soficMapSet G ρ F τ (σ i)) → Fin (d i) → X := Subtype.val
          have hvalSub : Continuous valSub := continuous_subtypeVal
          have hcont_val : Continuous fun φ : ↥(soficMapSet G ρ F τ (σ i)) ↦
              ρ (φ.val v) (hv.choose_spec.choose • φ.val (c hv.choose)) - ε.val / 4 :=
            (hρ.continuous.comp
              (((continuous_apply v).comp hvalSub).prodMk
                ((continuous_const_smul (hv.choose_spec.choose : G)).comp
                  ((continuous_apply (c hv.choose)).comp hvalSub)))).sub continuous_const
          exact (continuous_const.min (continuous_const.max hcont_val)).subtype_mk _
        · have heq : (fun φ : ↥(soficMapSet G ρ F τ (σ i)) ↦ w_fn φ v) =
              fun _ ↦ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := funext fun _ ↦ dite_eq_right hv
          rw [heq]; exact continuous_const
      have hw_pos_sub : ∀ φ : ↥(soficMapSet G ρ F τ (σ i)),
          {v : Fin (d i) | (w_fn φ v).val ≠ 0} ⊆
            ((Finset.univ \ W ∪ hQ.badCoordFinset ρ φ.val (ε.val / 4) : Finset (Fin (d i))) :
              Set (Fin (d i))) := fun φ v hv ↦ by
        simp only [Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_sdiff, Finset.coe_univ,
          Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe] at hv ⊢
        by_cases hvW : v ∈ W
        · right
          rw [hW_D] at hvW
          rcases Finset.mem_biUnion.mp hvW with ⟨t, _, himg⟩
          rcases Finset.mem_image.mp himg with ⟨s, hsD, rfl⟩
          have hex_v : ∃ (t' : Fin m) (s' : G), s' ∈ D' t' ∧ σ i s' (c t') = σ i s (c t) :=
            ⟨t, s, hsD, rfl⟩
          have heq_ts := hQ.eq_and_eq_of_tile_eq hex_v.choose_spec.choose_spec.1 hsD
            hex_v.choose_spec.choose_spec.2
          have hval : (w_fn φ (σ i s (c t))).val =
              min 1 (max 0 (ρ (φ.val (σ i s (c t))) (s • φ.val (c t)) - ε.val / 4)) := by
            dsimp [w_fn]
            rw [dite_eq_left hex_v, heq_ts.2, heq_ts.1]
          have hpos_w : 0 < (w_fn φ (σ i s (c t))).val :=
            lt_of_le_of_ne (w_fn φ (σ i s (c t))).property.1 (Ne.symm hv)
          rw [hval, lt_min_iff, lt_max_iff] at hpos_w
          rcases hpos_w.2 with h0 | hdiff
          · exact False.elim (lt_irrefl 0 h0)
          · by_contra hnot
            linarith [hQ.lt_of_notMem_badCoordFinset hsD hnot]
        · exact Or.inl hvW
      have hbad_card : ∀ φ : ↥(soficMapSet G ρ F τ (σ i)),
          ((hQ.badCoordFinset ρ φ.val (ε.val / 4)).card : ℝ) ≤
            ((N : ℝ) + 1)⁻¹ * (γ / 4) * (d i : ℝ) := fun φ ↦ by
        have hmarkov :=
            hQ.card_badCoordFinset_le hEF (hσ.pos i) (by positivity : 0 < ε.val / 4) φ.property
        have hτ_sq : τ ^ 2 = (ε.val / 4) ^ 2 * (γ / (4 * ((N : ℝ) + 1) * (sumE + 1))) := by
          dsimp [τ]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hratio : τ ^ 2 / (ε.val / 4) ^ 2 = γ / (4 * ((N : ℝ) + 1) * (sumE + 1)) := by
          rw [hτ_sq]; field_simp [(show (ε.val / 4 : ℝ) ≠ 0 by positivity)]
        have hcoeff : sumE * (γ / (4 * ((N : ℝ) + 1) * (sumE + 1))) ≤
            ((N : ℝ) + 1)⁻¹ * (γ / 4) := by
          have hrew : ((N : ℝ) + 1)⁻¹ * (γ / 4) = γ / (4 * ((N : ℝ) + 1)) := by
            rw [inv_mul_eq_div, div_div]
          rw [hrew, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc ((hQ.badCoordFinset ρ φ.val (ε.val / 4)).card : ℝ)
            ≤ sumE * (τ ^ 2 / (ε.val / 4) ^ 2) * (d i : ℝ) := hmarkov
          _ = sumE * (γ / (4 * ((N : ℝ) + 1) * (sumE + 1))) * (d i : ℝ) := by rw [hratio]
          _ ≤ ((N : ℝ) + 1)⁻¹ * (γ / 4) * (d i : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
      have h_in_sparse : ∀ φ : ↥(soficMapSet G ρ F τ (σ i)),
          (fun v : Fin (d i) ↦ conePt N rQ (gQ (φ.val v)) (w_fn φ v)) ∈
            SparseCone (d i) L_i N rQ hQ_ne := fun φ ↦ by
        rw [mem_sparseCone_iff]
        have hsub_ne : {v : Fin (d i) | conePt N rQ (gQ (φ.val v))
            (w_fn φ v) ≠ coneApex N rQ hQ_ne} ⊆
            {v : Fin (d i) | (w_fn φ v).val ≠ 0} := fun v hv h0 ↦ hv <| by
          have hw0 : w_fn φ v = 0 := Subtype.ext h0
          rw [hw0, conePt_zero]
        have hncard_le : {v : Fin (d i) | conePt N rQ (gQ (φ.val v)) (w_fn φ v) ≠
              coneApex N rQ hQ_ne}.ncard ≤
            (Finset.univ \ W ∪ hQ.badCoordFinset ρ φ.val (ε.val / 4)).card := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (hsub_ne.trans (hw_pos_sub φ)) (Finset.finite_toSet _)
        refine hncard_le.trans (Nat.le_floor ?_)
        have hcard_union : ((Finset.univ \ W ∪ hQ.badCoordFinset ρ φ.val (ε.val / 4)).card : ℝ) ≤
            ((Finset.univ \ W).card : ℝ) + ((hQ.badCoordFinset ρ φ.val (ε.val / 4)).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        linarith [hbad_card φ]
      let Ψ : ↥(soficMapSet G ρ F τ (σ i)) → P_prod × SparseCone (d i) L_i N rQ hQ_ne :=
        fun φ ↦ Prod.mk (fun t ↦ fP (idx t) (φ.val (c t)))
          ⟨fun v ↦ conePt N rQ (gQ (φ.val v)) (w_fn φ v), h_in_sparse φ⟩
      have hΨ_cont : Continuous Ψ :=
        (continuous_pi fun t ↦ (hfP (idx t)).1.comp
          ((continuous_apply (c t)).comp continuous_subtypeVal)).prodMk
          ((continuous_pi fun v ↦ (continuous_conePt N rQ).comp
            (((hgQ.1.comp ((continuous_apply v).comp continuous_subtypeVal))).prodMk
              (hw_cont v))).subtype_mk _)
      have hΨ_eps : IsEpsEmbeddingWith
          (fun a b : ↥(soficMapSet G ρ F τ (σ i)) ↦ prodDistInfty ρ a.val b.val) ε.val Ψ := by
        refine ⟨hΨ_cont, fun a b hab ↦ ?_⟩
        rw [prodDistInfty_lt_iff (hσ.pos i)]
        intro v
        have hcone_eq : conePt N rQ (gQ (a.val v)) (w_fn a v) =
            conePt N rQ (gQ (b.val v)) (w_fn b v) :=
          congr_fun (congr_arg Subtype.val (congr_arg Prod.snd hab)) v
        obtain ⟨hw_eq, hq_eq⟩ := conePt_eq_iff N rQ _ _ _ _ hcone_eq
        by_cases hw_pos : 0 < (w_fn a v).val
        · have hg_eq : gQ (a.val v) = gQ (b.val v) := hq_eq hw_pos
          exact (hgQ.2 (a.val v) (b.val v) hg_eq).trans (half_lt_self hε_pos)
        · have hw0 : (w_fn a v).val = 0 := le_antisymm (not_lt.mp hw_pos) (w_fn a v).property.1
          have hw0b : (w_fn b v).val = 0 := (congr_arg Subtype.val hw_eq).symm.trans hw0
          have hv_ex : ∃ (t : Fin m) (s : G), s ∈ D' t ∧ σ i s (c t) = v := by
            by_contra hnot
            have h1 : (w_fn a v).val = 1 := congrArg Subtype.val (dite_eq_right hnot)
            linarith
          rcases hv_ex with ⟨t, s, hsD, rfl⟩
          have hex_v : ∃ (t' : Fin m) (s' : G), s' ∈ D' t' ∧ σ i s' (c t') = σ i s (c t) :=
            ⟨t, s, hsD, rfl⟩
          have heq_ts := hQ.eq_and_eq_of_tile_eq hex_v.choose_spec.choose_spec.1 hsD
            hex_v.choose_spec.choose_spec.2
          have ha_val : min 1 (max 0 (ρ (a.val (σ i s (c t))) (s • a.val (c t)) - ε.val / 4)) =
              0 := by
            have hd : (w_fn a (σ i s (c t))).val =
                min 1 (max 0 (ρ (a.val (σ i s (c t))) (s • a.val (c t)) - ε.val / 4)) := by
              dsimp [w_fn]; rw [dite_eq_left hex_v, heq_ts.2, heq_ts.1]
            exact hd.symm.trans hw0
          have hb_val : min 1 (max 0 (ρ (b.val (σ i s (c t))) (s • b.val (c t)) - ε.val / 4)) =
              0 := by
            have hd : (w_fn b (σ i s (c t))).val =
                min 1 (max 0 (ρ (b.val (σ i s (c t))) (s • b.val (c t)) - ε.val / 4)) := by
              dsimp [w_fn]; rw [dite_eq_left hex_v, heq_ts.2, heq_ts.1]
            exact hd.symm.trans hw0b
          have ha_close : ρ (a.val (σ i s (c t))) (s • a.val (c t)) ≤ ε.val / 4 := by
            rw [min_eq_iff] at ha_val
            rcases ha_val with ⟨h1, _⟩ | ⟨h2, _⟩
            · linarith
            · rw [max_eq_iff] at h2
              rcases h2 with ⟨_, hle⟩ | ⟨h3, _⟩ <;> linarith
          have hb_close : ρ (b.val (σ i s (c t))) (s • b.val (c t)) ≤ ε.val / 4 := by
            rw [min_eq_iff] at hb_val
            rcases hb_val with ⟨h1, _⟩ | ⟨h2, _⟩
            · linarith
            · rw [max_eq_iff] at h2
              rcases h2 with ⟨_, hle⟩ | ⟨h3, _⟩ <;> linarith
          have hf_eq : fP (idx t) (a.val (c t)) = fP (idx t) (b.val (c t)) :=
            congr_fun (congr_arg Prod.fst hab) t
          have hdyn_lt : groupDynDist G ρ (E (idx t)) (a.val (c t)) (b.val (c t)) < ε.val / 2 :=
            (hfP (idx t)).2 _ _ hf_eq
          have hs_lt : ρ (s • a.val (c t)) (s • b.val (c t)) < ε.val / 2 :=
            (le_groupDynDist_of_mem ρ (hQ.2.2.1 t hsD) _ _).trans_lt hdyn_lt
          have hb_comm : ρ (s • b.val (c t)) (b.val (σ i s (c t))) ≤ ε.val / 4 := by
            rwa [hρ.dist_comm]
          have htri1 := hρ.dist_triangle (a.val (σ i s (c t))) (s • a.val (c t)) (b.val (σ i s
              (c t)))
          have htri2 := hρ.dist_triangle (s • a.val (c t)) (s • b.val (c t)) (b.val (σ i s (c t)))
          linarith
      have htot_dim : HasCoveringDimLE (P_prod × SparseCone (d i) L_i N rQ hQ_ne)
          (D_i + L_i * (N + 1)) :=
        hasCoveringDimLE_prod_sparseCone hP_prod_dim (d i) L_i N rQ hQ_ne
      have hwidim_bot_le :
          widimWithBot (fun a b : ↥(soficMapSet G ρ F τ
              (σ i)) ↦ prodDistInfty ρ a.val b.val) ε.val ≤
            ((D_i + L_i * (N + 1) : ℕ) : WithBot ℕ∞) := by
        have hcomp_pi : CompactSpace (∀ t : Fin m, PolyhedralSkeleton (d_r (idx t)) (rP (idx t))) :=
          Pi.compactSpace
        have hcomp_sc : CompactSpace (SparseCone (d i) L_i N rQ hQ_ne) :=
          isCompact_iff_compactSpace.mp
            (isCompact_and_hasCoveringDimLE_sparseCone (d i) L_i N rQ hQ_ne).1
        have hcomp_prod : CompactSpace (P_prod × SparseCone (d i) L_i N rQ hQ_ne) := inferInstance
        have hmetr_pi :
            TopologicalSpace.MetrizableSpace
              (∀ t : Fin m, PolyhedralSkeleton (d_r (idx t)) (rP (idx t))) := inferInstance
        have hmetr_sc :
            TopologicalSpace.MetrizableSpace (SparseCone (d i) L_i N rQ hQ_ne) := inferInstance
        have hmetr_prod :
            TopologicalSpace.MetrizableSpace (P_prod × SparseCone (d i) L_i N rQ hQ_ne) :=
          inferInstance
        rcases hcov : coveringDim (P_prod × SparseCone (d i) L_i N rQ hQ_ne) with _ | d_cov
        · exact False.elim ((coveringDim_eq_bot_iff.mp hcov).false
            ⟨fun t ↦ (hP_ne (idx t)).some,
              ⟨fun _ ↦ coneApex N rQ hQ_ne, by simp [mem_sparseCone_iff]⟩⟩)
        · have hmem_sInf : ((d_cov : ℕ∞) : WithBot ℕ∞) ∈
              {dimP : WithBot ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
                (_ : TopologicalSpace.MetrizableSpace P) (f : ↥(soficMapSet G ρ F τ (σ i)) → P),
                IsEpsEmbeddingWith
                  (fun a b : ↥(soficMapSet G ρ F τ (σ i)) ↦ prodDistInfty ρ a.val b.val) ε.val f ∧
                  coveringDim P = dimP} :=
            ⟨P_prod × SparseCone (d i) L_i N rQ hQ_ne, inferInstance, hcomp_prod,
              hmetr_prod, Ψ, hΨ_eps, hcov⟩
          exact (sInf_le hmem_sInf).trans (hcov.symm.trans_le (coveringDim_le_iff.mpr htot_dim))
      have hdim_real : ((D_i + L_i * (N + 1) : ℕ) : ℝ) ≤ M * (d i : ℝ) := by
        have hsum_E : (1 - δ₀) * ∑ t : Fin m, ((E (idx t)).card : ℝ) ≤ (d i : ℝ) := by
          have h1 : (1 - δ₀) * ∑ t : Fin m, ((E (idx t)).card : ℝ) ≤
              (hQ.coveredFinset.card : ℝ) := by
            rw [Finset.mul_sum, hQ.card_coveredFinset, Nat.cast_sum]
            exact Finset.sum_le_sum fun t _ ↦ hQ.2.2.2.1 t
          have h2 : (hQ.coveredFinset.card : ℝ) ≤ (d i : ℝ) := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (d i))
          exact h1.trans h2
        have hD_le : (D_i : ℝ) ≤ (M - γ / 2) * (d i : ℝ) := by
          have hD1 : (D_i : ℝ) ≤ (M - γ) * ∑ t : Fin m, ((E (idx t)).card : ℝ) := by
            dsimp [D_i]; rw [Nat.cast_sum, Finset.mul_sum]
            exact Finset.sum_le_sum fun t _ ↦ Nat.floor_le (by positivity)
          have hD2 : (M - γ) * ∑ t : Fin m, ((E (idx t)).card : ℝ) ≤
              ((M - γ) / (1 - δ₀)) * (d i : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
            calc ((M - γ) * ∑ t : Fin m, ((E (idx t)).card : ℝ)) * (1 - δ₀)
                = (M - γ) * ((1 - δ₀) * ∑ t : Fin m, ((E (idx t)).card : ℝ)) := by ring
              _ ≤ (M - γ) * (d i : ℝ) := mul_le_mul_of_nonneg_left hsum_E hMγ_pos.le
          exact hD1.trans (hD2.trans (mul_le_mul_of_nonneg_right hMγ_div_le (Nat.cast_nonneg _)))
        have hL_le : ((L_i * (N + 1) : ℕ) : ℝ) ≤ (γ / 2) * (d i : ℝ) := by
          have hη_nonneg : 0 ≤ η_cov := by
            dsimp [η_cov, q_base]
            exact add_nonneg (by positivity)
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
          have hL1 : (L_i : ℝ) ≤ (η_cov + ((N : ℝ) + 1)⁻¹ * (γ / 4)) * (d i : ℝ) :=
            Nat.floor_le (by positivity)
          have hL2 : ((L_i * (N + 1) : ℕ) : ℝ) ≤
              (η_cov * ((N : ℝ) + 1) + γ / 4) * (d i : ℝ) := by
            push_cast
            calc (L_i : ℝ) * ((N : ℝ) + 1)
                ≤ (η_cov + ((N : ℝ) + 1)⁻¹ * (γ / 4)) * (d i : ℝ) * ((N : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right hL1 hN_pos.le
              _ = (η_cov * ((N : ℝ) + 1) + ((N : ℝ) + 1) * ((N : ℝ) + 1)⁻¹ * (γ / 4)) *
                    (d i : ℝ) := by ring
              _ = (η_cov * ((N : ℝ) + 1) + γ / 4) * (d i : ℝ) := by
                  rw [mul_inv_cancel₀ hN_pos.ne', one_mul]
          exact hL2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        push_cast at hL_le ⊢
        linarith
      refine (divNatWithBot_mono_left hwidim_bot_le (d i)).trans ?_
      change divNatWithBot (((D_i + L_i * (N + 1) : ℕ) : ℕ∞) : WithBot ℕ∞) (d i) ≤ _
      rw [divNatWithBot_coe]
      change (((D_i + L_i * (N + 1) : ℕ) : ℝ≥0∞) / (d i : ℝ≥0∞) : WithBot ℝ≥0∞) ≤ _
      refine WithBot.coe_le_coe.mpr ?_
      have hcast_eq : ((D_i + L_i * (N + 1) : ℕ) : ℝ≥0∞) =
          ENNReal.ofReal ((D_i + L_i * (N + 1) : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
      have hd_eq : ((d i : ℕ) : ℝ≥0∞) = ENNReal.ofReal (d i : ℝ) := (ENNReal.ofReal_natCast _).symm
      rw [hcast_eq, hd_eq, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hσ.pos i))]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Nat.cast_pos.mpr (hσ.pos i))).mpr hdim_real)
  exact Filter.limsup_le_of_le (by isBoundedDefault) h_ev_le

/-- **General amenable upper bound**: for any discrete amenable group `G` (finite or
infinite) acting continuously on a nonempty compact metrizable space `X` and any sequential sofic
approximation `(d, σ)` of `G`,
$$\mathrm{mdim}_\Sigma(X, G) \le \mathrm{mdim}(X, G).$$ -/
theorem soficMeanDim_le_meanDim (G X : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))}
    (hσ : Group.IsSoficApproxSeq d σ) :
    soficMeanDim G X d σ ≤ (MulAction.meanDim G X : WithBot ℝ≥0∞) := by
  obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric X
  rw [soficMeanDim_eq_soficMeanDimWith G d σ hρ]
  rcases eq_top_or_lt_top (MulAction.meanDim G X) with htop | hlt_top
  · rw [htop]; exact le_top
  · cases hval : soficMeanDimWith G d σ ρ with
    | bot => exact bot_le
    | coe r =>
      refine WithBot.coe_le_coe.mpr (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      let M : ℝ := (MulAction.meanDim G X).toReal + (ε : ℝ)
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos
      have hlt_M : MulAction.meanDim G X < ENNReal.ofReal M := by
        rw [ENNReal.lt_ofReal_iff_toReal_lt hlt_top.ne]
        dsimp [M]; linarith
      have hhas : MulAction.HasMeanDimLT G X M :=
        (MulAction.meanDim_lt_ofReal_iff_of_pos hM_pos).mp hlt_M
      have hle_M := hval ▸ soficMeanDimWith_le_ofReal_of_hasMeanDimLT hσ hρ hM_pos hhas
      have hofReal : ENNReal.ofReal M = MulAction.meanDim G X + (ε : ℝ≥0∞) := by
        dsimp [M]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε_pos.le,
          ENNReal.ofReal_toReal hlt_top.ne, ENNReal.ofReal_coe_nnreal]
      exact hofReal ▸ WithBot.coe_le_coe.mp hle_M

end AmenableUpperBound

end Dynamics
