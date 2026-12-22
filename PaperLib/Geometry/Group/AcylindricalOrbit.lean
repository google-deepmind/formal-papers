module

public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

import PaperLib.Topology.MetricSpace.GromovBoundary.IdealTriangle

/-!
# Acylindrical Orbital Dichotomy, Fixed-Point Disjointness, and Pair Stabilizers

This module establishes the orbital and subgroup classification theorems of Bowditch and Osin for
acylindrical isometric group actions on arbitrary (possibly non-proper) Gromov hyperbolic geodesic
pseudometric spaces $(X, d)$:

- **Bowditch Lemma 2.2** (`MulAction.IsAcylindrical.isBounded_orbit_or_isLoxodromic`): every
  element of $G$ either has bounded cyclic orbits or is loxodromic.
- **Osin Lemma 6.5** (`MulAction.IsAcylindrical.isBounded_orbit_of_forall_not_isLoxodromic`,
  `MulAction.IsAcylindrical.exists_isLoxodromic_of_unbounded_orbit`): if an acylindrical action
  has no loxodromic elements, then every group orbit $G \cdot o$ is bounded.
- **Loxodromic Commensurability and Fixed-Point Dichotomy**
  (`MulAction.IsAcylindrical.exists_zpow_eq_of_mem_boundaryFixSet`,
  `MulAction.IsAcylindrical.boundaryFixSet_disjoint_or_eq`): two loxodromic elements sharing a
  boundary fixed point have a common nonzero power, and consequently their fixed-point sets
  $\mathrm{Fix}_\partial(g), \mathrm{Fix}_\partial(h) \subseteq \partial_\infty X$ are either
  disjoint or equal.
- **Pair Stabilizer Classification** (`MulAction.pairStabilizer`,
  `MulAction.IsAcylindrical.pairStabilizer_virtuallyCyclic_or_finite`): for any two distinct
  boundary points $p \neq q$, the setwise stabilizer $\mathrm{Stab}_G(\{p, q\})$ is either
  virtually cyclic containing a loxodromic element or finite.

## Main declarations

- `MulAction.IsAcylindrical.isBounded_orbit_or_isLoxodromic`
- `MulAction.IsAcylindrical.isBounded_orbit_of_forall_not_isLoxodromic`,
  `MulAction.IsAcylindrical.exists_isLoxodromic_of_unbounded_orbit`
- `MulAction.IsAcylindrical.exists_zpow_eq_of_mem_boundaryFixSet`,
  `MulAction.IsAcylindrical.boundaryFixSet_disjoint_or_eq`
- `MulAction.pairStabilizer`, `MulAction.pairStabilizer_def`, `MulAction.mem_pairStabilizer_iff`,
  `MulAction.mem_pairStabilizer_iff_or`, `MulAction.pairStabilizer_comm`,
  `MulAction.pairStabilizer_self`, `MulAction.isLoxodromic_mem_pairStabilizer`,
  `MulAction.IsAcylindrical.pairStabilizer_virtuallyCyclic_or_finite`
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace MulAction

section AcylindricalOrbits

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

omit [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] [MulAction G X]
  [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X] in
private lemma exists_lt_eq_of_ncard_le {α : Type*} {S : Set α} (hS : S.Finite) {N : ℕ}
    (hcard : S.ncard ≤ N) (f : ℕ → α) (hf : ∀ k ∈ Finset.range (N + 1), f k ∈ S) :
    ∃ i j : ℕ, i < j ∧ j < N + 1 ∧ f i = f j := by
  classical
  have hinj : ¬ Set.InjOn f (Finset.range (N + 1) : Set ℕ) := fun hinj ↦ by
    have hle : N + 1 ≤ hS.toFinset.card := by
      rw [← Finset.card_range (N + 1)]
      exact Finset.card_le_card_of_injOn f (fun k hk ↦ hS.mem_toFinset.mpr (hf k hk)) hinj
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset] at hle; omega
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hinj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hinj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hj, heq⟩
  · exact ⟨j, i, hji, hi, heq.symm⟩

omit [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X] in
private lemma isGeodesicSegment_smul {g : G} {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    TauCeti.IsGeodesicSegment (fun t ↦ g • γ t) (g • x) (g • y) :=
  TauCeti.isGeodesicSegment_of_dist_le (by simp [hγ.source]) (by simp [hγ.target])
    fun s hs t ht hst ↦ by
      rw [dist_smul, hγ.dist_eq s hs t ht, dist_smul, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hst)]

omit [Group G] [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X] in
private lemma dist_geodesic_point_le_of_gromovProduct {δ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) {x y z : X} {γxy γxz : ℝ → X}
    (hxy : TauCeti.IsGeodesicSegment γxy x y) (hxz : TauCeti.IsGeodesicSegment γxz x z)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hle : dist x (γxy s) ≤ Metric.gromovProduct x y z) :
    ∃ t ∈ Icc (0 : ℝ) 1, dist (γxy s) (γxz t) ≤ 4 * δ ∧ dist x (γxz t) = dist x (γxy s) := by
  obtain ⟨γyz, hyz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
  have hthin := (Metric.isDeltaHyperbolic_iff.mpr
    (Metric.isGromovHyperbolicWith_iff.mp hδ)).isThinGeodesicTriangle hxy hyz hxz
  obtain ⟨t, ht, hdt, _⟩ := Metric.exists_mem_Icc_dist_source_eq hxz
    ⟨dist_nonneg, hle.trans (Metric.gromovProduct_le_dist_right x y z)⟩
  exact ⟨t, ht, hthin.2.1 s hs t ht hdt.symm hle, hdt⟩

omit [Metric.IsGromovHyperbolic X] in
private lemma exists_midpoint_dist_smul_le {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o : X) {g : G} (hnlox : ¬ IsLoxodromic X g) :
    ∃ m : X, dist o m = dist o (g • o) / 2 ∧ dist m (g • o) = dist o (g • o) / 2 ∧
      Metric.gromovProduct m o (g • o) = 0 ∧ dist m (g • m) ≤ 6 * δ := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o (g • o)
  set d : ℝ := dist o (g • o)
  obtain ⟨sm, hsm, hdm, hdm2⟩ := Metric.exists_mem_Icc_dist_source_eq hγ
    ⟨by positivity, half_le_self dist_nonneg⟩
  have hm_tgt : dist (γ sm) (g • o) = d / 2 := by rw [hdm2]; ring
  have hgp_m : Metric.gromovProduct (γ sm) o (g • o) = 0 := by
    rw [Metric.gromovProduct_eq, dist_comm (γ sm) o, hdm, hm_tgt]; ring
  have hsq_le : dist o ((g ^ 2) • o) ≤ d + 2 * δ := by
    by_contra! hgt; exact hnlox (isLoxodromic_of_dist_sq_gt_two_mul hδ o g hgt)
  let u : ℝ := max 0 (d / 2 - δ)
  have hu_le : u ≤ Metric.gromovProduct (g • o) o (g • (g • o)) := by
    have h2 : g • (g • o) = (g ^ 2) • o := by rw [← mul_smul, ← sq]
    have hsq : dist (g • o) ((g ^ 2) • o) = d := by rw [← h2, dist_smul]
    have hgp_eq := Metric.gromovProduct_eq (g • o) o ((g ^ 2) • o)
    rw [dist_comm (g • o) o, hsq] at hgp_eq
    rw [h2]
    exact max_le (Metric.gromovProduct_nonneg _ _ _) (by linarith)
  obtain ⟨t₁, ht₁, hdt₁, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγ.reverse
    (show u ∈ Icc 0 (dist (g • o) o) from ⟨le_max_left _ _, by
      rw [dist_comm]
      exact max_le dist_nonneg (by linarith [hδ.nonneg, half_le_self (dist_nonneg : 0 ≤ d)])⟩)
  obtain ⟨t₂, ht₂, hdt₂, hd2q⟩ := dist_geodesic_point_le_of_gromovProduct hδ hγ.reverse
    (isGeodesicSegment_smul hγ) ht₁ (by rwa [hdt₁])
  have ht2d : dist o (γ t₂) = u := by rw [← dist_smul g o (γ t₂), hd2q, hdt₁]
  have hu_abs : |u - d / 2| ≤ δ := by
    have hδ0 : 0 ≤ δ := hδ.nonneg; have hd0 : 0 ≤ d := dist_nonneg
    rw [abs_le]; dsimp only [u]
    rcases le_total 0 (d / 2 - δ) with h | h
    · rw [max_eq_right h]; constructor <;> linarith
    · rw [max_eq_left h]; constructor <;> linarith
  have hmp1 : dist (γ sm) (γ (1 - t₁)) ≤ δ := by
    have hm_eq : γ sm = γ (1 - (1 - sm)) := by simp
    rw [hm_eq, Metric.dist_geodesicSegment_eq_abs_sub_source hγ.reverse
      ⟨sub_nonneg.mpr hsm.2, sub_le_self _ hsm.1⟩ ht₁, hdt₁,
      show dist (g • o) (γ (1 - (1 - sm))) = d / 2 by
        rw [sub_sub_cancel, dist_comm (g • o), hm_tgt], abs_sub_comm]
    exact hu_abs
  have hgp_sm : dist (g • γ sm) (g • γ t₂) ≤ δ := by
    rw [dist_smul, Metric.dist_geodesicSegment_eq_abs_sub_source hγ hsm ht₂,
      hdm, ht2d, abs_sub_comm]
    exact hu_abs
  refine ⟨γ sm, hdm, hm_tgt, hgp_m, ?_⟩
  linarith [dist_triangle4 (γ sm) (γ (1 - t₁)) (g • γ t₂) (g • γ sm),
    dist_comm (g • γ sm) (g • γ t₂)]

omit [Metric.IsGromovHyperbolic X] in
private lemma dist_smul_subseg_shift_le {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    (o z : X) (g : G) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ o z)
    {t : ℝ} (ht_lo : 2 * max (dist o (g • o)) (dist z (g • z)) ≤ t)
    (ht_hi : t ≤ dist o z - 2 * max (dist o (g • o)) (dist z (g • z))) :
    ∀ s₁ s₂ : ℝ, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 →
      dist o (γ s₁) = t → dist o (γ s₂) = t + (dist o z - dist o (g • z)) →
      dist (γ s₁) (g • γ s₂) ≤ 8 * δ := by
  intro s₁ s₂ hs₁ hs₂ hdt₁ hdt₂
  set d₁ : ℝ := max (dist o (g • o)) (dist z (g • z))
  have hd1_nn : 0 ≤ d₁ := le_max_of_le_left dist_nonneg
  have ho_gp : t ≤ Metric.gromovProduct o z (g • z) := by
    rw [Metric.gromovProduct_eq]
    linarith [le_max_right (dist o (g • o)) (dist z (g • z)), dist_triangle o (g • z) z,
      dist_comm (g • z) z]
  obtain ⟨γoz, hoz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o (g • z)
  obtain ⟨q, hq, hdq, hdoq⟩ :=
    dist_geodesic_point_le_of_gromovProduct hδ hγ hoz hs₁ (by rwa [hdt₁])
  have hsum : dist o (γoz q) + dist (γoz q) (g • z) = dist o (g • z) := by
    rw [hoz.dist_source_apply hq, hoz.dist_apply_target hq]; ring
  have hgz_gp : dist (g • z) (γoz q) ≤ Metric.gromovProduct (g • z) o (g • o) := by
    rw [Metric.gromovProduct_eq]
    have hdg : dist (g • z) (g • o) = dist o z := by rw [dist_smul, dist_comm]
    linarith [hdoq, hdt₁, dist_comm (g • z) o, dist_comm (g • z) (γoz q),
      le_max_left (dist o (g • o)) (dist z (g • z)), dist_triangle o z (g • z),
      le_max_right (dist o (g • o)) (dist z (g • z))]
  have hrev_s2 : 1 - s₂ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs₂.2, sub_le_self _ hs₂.1⟩
  have hgs2 : dist (g • z) ((fun u ↦ g • γ (1 - u)) (1 - s₂)) = dist (g • z) (γoz q) := by
    have hsum_oz : dist o (γ s₂) + dist (γ s₂) z = dist o z := by
      rw [hγ.dist_source_apply hs₂, hγ.dist_apply_target hs₂]; ring
    dsimp only; rw [sub_sub_cancel, dist_smul, dist_comm z (γ s₂), dist_comm (g • z) (γoz q)]
    linarith [hdoq, hdt₁, hdt₂]
  obtain ⟨γ_gz, hgz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o (g • o)
  have hthin := (Metric.isDeltaHyperbolic_iff.mpr
    (Metric.isGromovHyperbolicWith_iff.mp hδ)).isThinGeodesicTriangle
    hoz.reverse hgz (isGeodesicSegment_smul hγ.reverse)
  have hdt_q := hthin.2.1 (1 - q) ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩ (1 - s₂) hrev_s2
    (by simpa [TauCeti.IsGeodesicSegment.reverse] using hgs2.symm)
    (by simpa [TauCeti.IsGeodesicSegment.reverse] using hgz_gp)
  change dist (γoz (1 - (1 - q))) (g • γ (1 - (1 - s₂))) ≤ 4 * δ at hdt_q
  rw [sub_sub_cancel, sub_sub_cancel] at hdt_q
  exact (dist_triangle (γ s₁) (γoz q) (g • γ s₂)).trans (by linarith)

omit [Metric.IsGromovHyperbolic X] in
private lemma dist_smul_subseg_le_of_not_isLoxodromic {δ d₁ : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (o z : X) {g : G} (hnlox : ¬ IsLoxodromic X g)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ o z)
    (hd1_ge : max (dist o (g • o)) (dist z (g • z)) ≤ d₁)
    (hd_big : 8 * d₁ + 60 * δ ≤ dist o z)
    {t : ℝ} (ht_lo : 2 * d₁ + 28 * δ ≤ t) (ht_hi : t ≤ dist o z - 2 * d₁ - 28 * δ) :
    ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → dist o (γ s) = t → dist (γ s) (g • γ s) ≤ 36 * δ := by
  intro s hs hdt
  have hδ0 : 0 ≤ δ := hδ.nonneg
  set Cg : ℝ := dist o z - dist o (g • z)
  have hd1_nn : 0 ≤ d₁ := (le_max_of_le_left dist_nonneg).trans hd1_ge
  obtain ⟨hCg1_lo, hCg1_hi⟩ := abs_le.mp (show |Cg| ≤ d₁ from abs_le.mpr ⟨by
    linarith [dist_triangle o z (g • z),
      (le_max_right (dist o (g • o)) (dist z (g • z))).trans hd1_ge],
    by linarith [dist_triangle o (g • z) z, dist_comm (g • z) z,
      (le_max_right (dist o (g • o)) (dist z (g • z))).trans hd1_ge]⟩)
  have hCg_le : |Cg| ≤ 28 * δ := by
    by_contra! hbig
    obtain ⟨s₀, hs₀, hds₀, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγ
      (u := dist o z / 2 - Cg) ⟨by linarith, by linarith⟩
    obtain ⟨s₁, hs₁, hds₁, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγ
      (u := dist o z / 2) ⟨by positivity, half_le_self dist_nonneg⟩
    obtain ⟨s₂, hs₂, hds₂, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγ
      (u := dist o z / 2 - 2 * Cg) ⟨by linarith, by linarith⟩
    have h01 := dist_smul_subseg_shift_le hδ o z g hγ
      (by linarith) (by linarith) s₀ s₁ hs₀ hs₁ hds₀ (by linarith)
    have h20 := dist_smul_subseg_shift_le hδ o z g hγ
      (by linarith) (by linarith) s₂ s₀ hs₂ hs₀ hds₂ (by linarith)
    have hd_10 : dist (γ s₁) (γ s₀) = |Cg| := by
      rw [Metric.dist_geodesicSegment_eq_abs_sub_source hγ hs₁ hs₀, hds₁, hds₀]; simp
    have hd_12 : dist (γ s₁) (γ s₂) = 2 * |Cg| := by
      rw [Metric.dist_geodesicSegment_eq_abs_sub_source hγ hs₁ hs₂, hds₁, hds₂,
        show dist o z / 2 - (dist o z / 2 - 2 * Cg) = 2 * Cg by ring, abs_mul, abs_two]
    have hg1 : dist (γ s₁) (g • γ s₁) ≤ |Cg| + 8 * δ :=
      by linarith [dist_triangle (γ s₁) (γ s₀) (g • γ s₁)]
    have hg2 : 2 * |Cg| - 16 * δ ≤ dist (γ s₁) ((g ^ 2) • γ s₁) := by
      have hsq : dist ((g ^ 2) • γ s₁) (γ s₂) ≤ 16 * δ := by
        rw [sq, mul_smul]
        linarith [dist_triangle (g • (g • γ s₁)) (g • γ s₀) (γ s₂), dist_comm (γ s₂) (g • γ s₀),
          show dist (g • (g • γ s₁)) (g • γ s₀) ≤ 8 * δ by rw [dist_smul, dist_comm]; exact h01]
      linarith [dist_triangle (γ s₁) ((g ^ 2) • γ s₁) (γ s₂),
        dist_comm ((g ^ 2) • γ s₁) (γ s₂)]
    exact hnlox (isLoxodromic_of_dist_sq_gt hδ (γ s₁) g (by linarith))
  obtain ⟨hCg_lo, hCg_hi⟩ := abs_le.mp hCg_le
  obtain ⟨s', hs', hds', _⟩ := Metric.exists_mem_Icc_dist_source_eq hγ (u := t - Cg)
    ⟨by linarith, by linarith⟩
  have hshift := dist_smul_subseg_shift_le hδ o z g hγ
    (by linarith) (by linarith) s' s hs' hs hds' (by linarith)
  have hss' : dist (γ s) (γ s') ≤ |Cg| := by
    rw [Metric.dist_geodesicSegment_eq_abs_sub_source hγ hs hs', hdt, hds',
      show t - (t - Cg) = Cg by ring]
  exact (dist_triangle (γ s) (γ s') (g • γ s)).trans (by linarith)

/-- **Bowditch Lemma 2.2**: for an acylindrical isometric action on a Gromov hyperbolic
geodesic space, every element either has bounded cyclic orbits (is elliptic) or is
loxodromic. -/
theorem IsAcylindrical.isBounded_orbit_or_isLoxodromic [IsAcylindrical G X] (o : X) (g : G) :
    Bornology.IsBounded (orbit (Subgroup.zpowers g) o) ∨ IsLoxodromic X g := by
  by_cases hlox : IsLoxodromic X g
  · exact Or.inr hlox
  · left
    obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
    have hδ0 : 0 ≤ δ := hδ.nonneg
    obtain ⟨R, hR, N, hbound⟩ := IsAcylindrical.acylindrical (G := G) (X := X) (36 * δ)
      (by linarith)
    by_cases hM :
        ∀ n : ℕ, dist o ((g ^ n) • o) ≤ 8 * ((N : ℝ) * dist o (g • o)) + R + 60 * δ + 2
    · refine (Metric.isBounded_iff_subset_closedBall o).mpr
        ⟨8 * ((N : ℝ) * dist o (g • o)) + R + 60 * δ + 2, fun x hx ↦ ?_⟩
      rcases hx with ⟨⟨a, ha⟩, rfl⟩; change dist (a • o) o ≤ _
      rw [dist_comm]; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg k
      · rw [hn, zpow_natCast]; exact hM n
      · rw [hn, zpow_neg, zpow_natCast, ← dist_smul (g ^ n) _ _, smul_inv_smul, dist_comm]
        exact hM n
    · push Not at hM; obtain ⟨n, hn⟩ := hM
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o ((g ^ n) • o)
      set D : ℝ := (N : ℝ) * dist o (g • o)
      have hD_nn : 0 ≤ D := mul_nonneg (Nat.cast_nonneg N) dist_nonneg
      obtain ⟨s₁, hs₁, hds₁, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγ
        (u := 2 * D + 28 * δ) ⟨by linarith, by linarith⟩
      obtain ⟨s₂, hs₂, hds₂, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγ
        (u := 2 * D + 28 * δ + R) ⟨by linarith, by linarith⟩
      have hdist_xy : R ≤ dist (γ s₁) (γ s₂) := by
        rw [Metric.dist_geodesicSegment_eq_abs_sub_source hγ hs₁ hs₂, hds₁, hds₂,
          show 2 * D + 28 * δ - (2 * D + 28 * δ + R) = -R by ring, abs_neg, abs_of_nonneg hR]
      obtain ⟨hfin, hcard⟩ := hbound (γ s₁) (γ s₂) hdist_xy
      have hsub : ∀ k ∈ Finset.range (N + 1),
          (g ^ k) ∈ coarseDoubleStabilizer G (36 * δ) (γ s₁) (γ s₂) := fun k hk ↦ by
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnlox_k : ¬ IsLoxodromic X (g ^ k) := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp [not_isLoxodromic_one]
          · intro hl; apply hlox; rw [← zpow_natCast] at hl; obtain ⟨x₀, hx₀⟩ := hl
            refine ⟨x₀, ?_⟩
            have hpos_k : (0 : ℝ) < ((k : ℤ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
            rw [stableTranslationLength_zpow, abs_of_pos hpos_k] at hx₀
            exact pos_of_mul_pos_right hx₀ (by positivity)
        have hmax_le : max (dist o ((g ^ k) • o))
            (dist ((g ^ n) • o) ((g ^ k) • ((g ^ n) • o))) ≤ D := by
          have heq : dist ((g ^ n) • o) ((g ^ k) • ((g ^ n) • o)) = dist o ((g ^ k) • o) := by
            rw [← mul_smul, ← pow_add, add_comm k n, pow_add, mul_smul, dist_smul]
          rw [heq, max_self]
          exact (dist_pow_smul_le_mul_dist o g k).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) dist_nonneg)
        exact ⟨dist_smul_subseg_le_of_not_isLoxodromic hδ o ((g ^ n) • o) hnlox_k hγ hmax_le
            (by linarith) (by linarith) (by linarith) s₁ hs₁ hds₁,
          dist_smul_subseg_le_of_not_isLoxodromic hδ o ((g ^ n) • o) hnlox_k hγ hmax_le
            (by linarith) (by linarith) (by linarith) s₂ hs₂ hds₂⟩
      obtain ⟨i, j, hij, _, heq⟩ := exists_lt_eq_of_ncard_le hfin hcard (fun k ↦ g ^ k) hsub
      set m : ℕ := j - i
      have hm : 0 < m := Nat.sub_pos_of_lt hij
      have hgm : g ^ m = 1 := by
        rw [← mul_left_cancel_iff (a := g ^ i), ← pow_add, Nat.add_sub_cancel' hij.le,
          mul_one, heq]
      refine (Metric.isBounded_iff_subset_closedBall o).mpr ⟨(m : ℝ) * dist o (g • o),
        fun x hx ↦ ?_⟩
      rcases hx with ⟨⟨a, ha⟩, rfl⟩; change dist (a • o) o ≤ _
      rw [dist_comm]; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      have hmod : g ^ k = g ^ (k % (m : ℤ)).toNat := by
        have hdiv : (m : ℤ) * (k / m) + k % m = k := Int.mul_ediv_add_emod k m
        have hr0 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg _ (by omega)
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, hgm, one_zpow, one_mul,
          ← Int.toNat_of_nonneg hr0, zpow_natCast]
      rw [hmod]
      have hlt : (k % (m : ℤ)).toNat ≤ m := by
        have heq_lt := Int.emod_lt_of_pos k (by exact_mod_cast hm : (0 : ℤ) < m); omega
      exact (dist_pow_smul_le_mul_dist o g _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) dist_nonneg)

omit [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X] in
private lemma isLoxodromic_mul_of_gromovProduct_le {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    {x y : X} {a b : G} {C : ℝ} (hC : 0 ≤ C) (ha : dist x (a • x) ≤ C) (hb : dist y (b • y) ≤ C)
    (hL : 4 * C + 8 * δ < dist x y)
    (hgpa : Metric.gromovProduct x y (a • y) ≤ dist x y / 4)
    (hgpb : Metric.gromovProduct y x (b • x) ≤ dist x y / 4) : IsLoxodromic X (a * b) := by
  set L : ℝ := dist x y
  have hdx_binv : dist x (b⁻¹ • x) = dist x (b • x) := by
    rw [← dist_smul b x (b⁻¹ • x), smul_inv_smul, dist_comm]
  have hdy_binv : dist y (b⁻¹ • x) ≤ L + C := by
    have heq : dist y (b⁻¹ • x) = dist (b • y) x := by
      rw [← dist_smul b y (b⁻¹ • x), smul_inv_smul]
    linarith [dist_triangle (b • y) y x, dist_comm (b • y) y, dist_comm y x]
  have hbyx : L - C ≤ dist y (b • x) := by
    have h6 : dist (b • y) (b • x) = L := by rw [dist_smul, dist_comm]
    linarith [dist_triangle (b • y) y (b • x), dist_comm (b • y) y]
  have hdy_bx : dist y (b • x) ≤ L + C := by
    have h6 : dist (b • y) (b • x) = L := by rw [dist_smul, dist_comm]
    linarith [dist_triangle y (b • y) (b • x)]
  have hgp_binv : Metric.gromovProduct y x (b⁻¹ • x) ≤ L / 4 + C := by
    have h1 := Metric.gromovProduct_eq y x (b • x)
    rw [Metric.gromovProduct_eq y x (b⁻¹ • x)]
    dsimp only [L] at *
    linarith [dist_comm y x, dist_comm y (b⁻¹ • x), dist_comm y (b • x), dist_comm x (b • x)]
  have hxy_binv : 3 * L / 4 - C ≤ Metric.gromovProduct x y (b⁻¹ • x) := by
    have hsum := Metric.gromovProduct_add_gromovProduct₁₂ x y (b⁻¹ • x)
    rw [Metric.gromovProduct_comm x y, Metric.gromovProduct_comm x (b⁻¹ • x) y] at hsum; linarith
  have hxy_abinv : 3 * L / 4 - 2 * C ≤ Metric.gromovProduct x y ((a * b)⁻¹ • x) := by
    have hd : dist (b⁻¹ • x) ((a * b)⁻¹ • x) ≤ C := by
      rw [mul_inv_rev, mul_smul, dist_smul, ← dist_smul a x (a⁻¹ • x), smul_inv_smul, dist_comm]
      exact ha
    linarith [Metric.gromovProduct_eq x y (b⁻¹ • x), Metric.gromovProduct_eq x y ((a * b)⁻¹ • x),
      dist_triangle x ((a * b)⁻¹ • x) (b⁻¹ • x), dist_comm ((a * b)⁻¹ • x) (b⁻¹ • x),
      dist_triangle y (b⁻¹ • x) ((a * b)⁻¹ • x)]
  have hxa_ab : 3 * L / 4 - C ≤ Metric.gromovProduct x (a • y) ((a * b) • x) := by
    have hsum := Metric.gromovProduct_add_gromovProduct₁₂ x y (b • x)
    have h1 : Metric.gromovProduct x y (b • x) - dist x (a • x) ≤
        Metric.gromovProduct x (a • y) (a • (b • x)) := by
      have ht1 := dist_triangle (a • x) x (a • y); rw [dist_smul, dist_comm (a • x) x] at ht1
      have ht2 := dist_triangle (a • x) x (a • (b • x)); rw [dist_smul, dist_comm (a • x) x] at ht2
      have hxy := dist_smul a y (b • x)
      linarith [Metric.gromovProduct_eq x y (b • x),
        Metric.gromovProduct_eq x (a • y) (a • (b • x))]
    rw [← mul_smul] at h1; linarith
  have hxy_ab : Metric.gromovProduct x y ((a * b) • x) ≤ L / 4 + δ := by
    have htri := hδ.le_gromovProduct x y ((a * b) • x) (a • y)
    rw [Metric.gromovProduct_comm x ((a * b) • x) (a • y)] at htri
    rcases min_le_iff.mp (by linarith :
        min (Metric.gromovProduct x y ((a * b) • x))
          (Metric.gromovProduct x (a • y) ((a * b) • x)) ≤ L / 4 + δ) with h1 | h2
    · exact h1
    · exfalso; linarith [hC, hδ.nonneg]
  have hgp_ab : Metric.gromovProduct x ((a * b) • x) ((a * b)⁻¹ • x) ≤ L / 4 + 2 * δ := by
    have htri := hδ.le_gromovProduct x ((a * b) • x) ((a * b)⁻¹ • x) y
    rw [Metric.gromovProduct_comm x ((a * b) • x) y,
      Metric.gromovProduct_comm x ((a * b)⁻¹ • x) y] at htri
    rcases min_le_iff.mp (by linarith :
        min (Metric.gromovProduct x ((a * b) • x) ((a * b)⁻¹ • x))
          (Metric.gromovProduct x y ((a * b)⁻¹ • x)) ≤ L / 4 + 2 * δ) with h1 | h2
    · exact h1
    · exfalso; linarith [hC, hδ.nonneg]
  have hd_ab : 3 * L / 2 - 2 * C ≤ dist x ((a * b) • x) := by
    have h1 := Metric.gromovProduct_eq y x (b • x)
    have htri := dist_triangle (a • x) x ((a * b) • x)
    have heq : dist (a • x) ((a * b) • x) = dist x (b • x) := by rw [mul_smul, dist_smul]
    dsimp only [L] at *
    linarith [dist_comm y x, dist_comm (a • x) x]
  have hsq : dist x (((a * b) ^ 2) • x) =
      2 * dist x ((a * b) • x) - 2 * Metric.gromovProduct x ((a * b) • x) ((a * b)⁻¹ • x) := by
    have hd1 : dist x (((a * b) ^ 2) • x) = dist ((a * b) • x) ((a * b)⁻¹ • x) := by
      rw [sq, mul_smul, ← dist_smul (a * b)⁻¹ x _, inv_smul_smul, dist_comm]
    have hd2 : dist x ((a * b)⁻¹ • x) = dist x ((a * b) • x) := by
      rw [← dist_smul (a * b) x _, smul_inv_smul, dist_comm]
    rw [hd1, Metric.gromovProduct_eq, hd2]; ring
  exact isLoxodromic_of_dist_sq_gt hδ x (a * b) (by linarith)

omit [Metric.IsGromovHyperbolic X] in
private lemma dist_geodesic_smul_le_of_gp {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    {x y : X} {a : G} (ha : dist x (a • x) ≤ 6 * δ)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hle : dist x (γ s) ≤ Metric.gromovProduct x y (a • y)) :
    dist (γ s) (a • γ s) ≤ 18 * δ := by
  set u : ℝ := dist x (γ s)
  by_cases hu : u ≤ 6 * δ
  · linarith [dist_triangle (γ s) x (a • γ s), dist_triangle x (a • x) (a • γ s),
      show dist (a • x) (a • γ s) = u by rw [dist_smul], dist_comm (γ s) x]
  · push Not at hu
    obtain ⟨γxay, hxay⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (a • y)
    obtain ⟨q, hq, hdq, hdoq⟩ := dist_geodesic_point_le_of_gromovProduct hδ hγ hxay hs hle
    have hsum : dist x (γxay q) + dist (γxay q) (a • y) = dist x (a • y) := by
      rw [hxay.dist_source_apply hq, hxay.dist_apply_target hq]; ring
    have h3 : dist x (a • y) ≤ dist x y + 6 * δ :=
      (dist_triangle x (a • x) (a • y)).trans (by linarith [dist_smul a x y])
    have hgp : dist (a • y) (γxay q) ≤ Metric.gromovProduct (a • y) x (a • x) := by
      have h1 := Metric.gromovProduct_eq (a • y) x (a • x)
      have h2 : dist (a • y) (a • x) = dist x y := by rw [dist_smul, dist_comm]
      linarith [dist_comm (a • y) (γxay q), dist_comm (a • y) x, dist_comm (a • x) x]
    have hv_mem : dist (a • y) (γxay q) ∈ Icc 0 (dist x y) := by
      have h2 : dist (a • y) (a • x) = dist x y := by rw [dist_smul, dist_comm]
      have hgp_le := Metric.gromovProduct_le_dist_right (a • y) x (a • x)
      exact ⟨dist_nonneg, by linarith⟩
    obtain ⟨s', hs', hds', _⟩ := Metric.exists_mem_Icc_dist_target_eq hγ hv_mem
    obtain ⟨γxax, hxax⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (a • x)
    have hthin := (Metric.isDeltaHyperbolic_iff.mpr
      (Metric.isGromovHyperbolicWith_iff.mp hδ)).isThinGeodesicTriangle
      hxay.reverse hxax (isGeodesicSegment_smul hγ.reverse)
    have heq_t : dist (a • y) ((fun t ↦ γxay (1 - t)) (1 - q)) =
        dist (a • y) ((fun t ↦ a • γ (1 - t)) (1 - s')) := by
      change dist (a • y) (γxay (1 - (1 - q))) = dist (a • y) (a • γ (1 - (1 - s')))
      rw [sub_sub_cancel, sub_sub_cancel, dist_smul, hds']
    have hdt_q := hthin.2.1 (1 - q) ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
      (1 - s') ⟨sub_nonneg.mpr hs'.2, sub_le_self _ hs'.1⟩ heq_t
      (by simpa [TauCeti.IsGeodesicSegment.reverse] using hgp)
    change dist (γxay (1 - (1 - q))) (a • γ (1 - (1 - s'))) ≤ 4 * δ at hdt_q
    rw [sub_sub_cancel, sub_sub_cancel] at hdt_q
    have hss' : dist (γ s) (γ s') ≤ 6 * δ := by
      rw [Metric.dist_geodesicSegment_eq_abs_sub_source hγ hs hs']
      have hsum' : dist x (γ s') + dist (γ s') y = dist x y := by
        rw [hγ.dist_source_apply hs', hγ.dist_apply_target hs']; ring
      have hdsy : dist (γ s') y = dist y (γ s') := dist_comm _ _
      have h4 : dist x y ≤ dist x (a • y) + 6 * δ := by
        have ht := dist_triangle (a • y) x (a • x)
        have hd : dist (a • y) (a • x) = dist x y := by rw [dist_smul, dist_comm]
        linarith [dist_comm (a • x) x, dist_comm (a • y) x]
      rw [abs_le]
      exact ⟨by linarith [dist_comm (a • y) (γxay q)], by linarith [dist_comm (a • y) (γxay q)]⟩
    have has : dist (a • γ s') (a • γ s) ≤ 6 * δ := by rwa [dist_smul, dist_comm]
    linarith [dist_triangle4 (γ s) (γxay q) (a • γ s') (a • γ s),
      dist_comm (γxay q) (a • γ s'), dist_comm (γ s) (γxay q), hδ.nonneg]

/-- **Osin Lemma 6.5**: if an acylindrical isometric action on a Gromov hyperbolic geodesic space
has no loxodromic elements, then all group orbits are bounded. -/
theorem IsAcylindrical.isBounded_orbit_of_forall_not_isLoxodromic [IsAcylindrical G X] (o : X)
    (hnlox : ∀ g : G, ¬ IsLoxodromic X g) : Bornology.IsBounded (orbit G o) := by
  by_contra hunb
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨R, hR, N, hbound⟩ := IsAcylindrical.acylindrical (G := G) (X := X) (26 * δ)
    (by linarith [hδ.nonneg])
  have hunb_dist : ∀ M : ℝ, ∃ g : G, M < dist o (g • o) := fun M ↦ by
    by_contra! hle
    exact hunb ((Metric.isBounded_iff_subset_closedBall o).mpr ⟨M, by
      rintro _ ⟨a, rfl⟩; simpa [Metric.mem_closedBall, dist_comm] using hle a⟩)
  let seq : ℕ → Σ g : G, {x : X // dist o x = dist o (g • o) / 2 ∧
      dist x (g • o) = dist o (g • o) / 2 ∧
      Metric.gromovProduct x o (g • o) = 0 ∧ dist x (g • x) ≤ 6 * δ} :=
    Nat.rec
      (let g₀ := (hunb_dist (8 * R + 200 * δ + 8)).choose
       ⟨g₀, (exists_midpoint_dist_smul_le hδ o (hnlox g₀)).choose,
         (exists_midpoint_dist_smul_le hδ o (hnlox g₀)).choose_spec⟩)
      (fun _ prev ↦
        let g := (hunb_dist (20 * dist o (prev.1 • o) + 8 * R + 200 * δ + 8)).choose
        ⟨g, (exists_midpoint_dist_smul_le hδ o (hnlox g)).choose,
          (exists_midpoint_dist_smul_le hδ o (hnlox g)).choose_spec⟩)
  have hseq_mono : ∀ k : ℕ, 20 * dist o ((seq k).1 • o) + 8 * R + 200 * δ + 8 <
      dist o ((seq (k + 1)).1 • o) := fun k ↦
    (hunb_dist (20 * dist o ((seq k).1 • o) + 8 * R + 200 * δ + 8)).choose_spec
  have hseq_lt : ∀ i j : ℕ, i < j →
      20 * dist o ((seq i).1 • o) + 8 * R + 200 * δ + 8 <
        dist o ((seq j).1 • o) := fun i j hij ↦ by
    induction j with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · linarith [ih hlt, hseq_mono k, dist_nonneg (x := o) (y := (seq k).1 • o), hR, hδ.nonneg]
      · exact hseq_mono i
  let z : X := (seq (N + 1)).2.val
  let g_top : G := (seq (N + 1)).1
  have hz_dist : dist o z = dist o (g_top • o) / 2 := (seq (N + 1)).2.property.1
  have hz_tgt : dist z (g_top • o) = dist o (g_top • o) / 2 := (seq (N + 1)).2.property.2.1
  have hz_gp : Metric.gromovProduct z o (g_top • o) = 0 := (seq (N + 1)).2.property.2.2.1
  have hz_fix : dist z (g_top • z) ≤ 6 * δ := (seq (N + 1)).2.property.2.2.2
  obtain ⟨γtop, hγtop⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o z
  let t₁ : ℝ := dist o ((seq N).1 • o) + 4 * δ + 1
  let t₂ : ℝ := t₁ + R
  have ht_hi : 4 * t₂ + 5 * dist o ((seq N).1 • o) ≤ dist o z := by
    have hgt := hseq_lt N (N + 1) (Nat.lt_succ_self N)
    dsimp only [t₂, t₁]; linarith [hR, hδ.nonneg, dist_nonneg (x := o) (y := (seq N).1 • o)]
  obtain ⟨s₁, hs₁, hds₁, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγtop (u := t₁)
    ⟨by dsimp only [t₁]; linarith [dist_nonneg (x := o) (y := (seq N).1 • o), hδ.nonneg],
     by dsimp only [t₁, t₂] at *;
        linarith [hR, hδ.nonneg, dist_nonneg (x := o) (y := (seq N).1 • o)]⟩
  obtain ⟨s₂, hs₂, hds₂, _⟩ := Metric.exists_mem_Icc_dist_source_eq hγtop (u := t₂)
    ⟨by dsimp only [t₂, t₁]; linarith [dist_nonneg (x := o) (y := (seq N).1 • o), hR, hδ.nonneg],
     by dsimp only [t₂, t₁] at *;
        linarith [hR, hδ.nonneg, dist_nonneg (x := o) (y := (seq N).1 • o)]⟩
  have hdist_p : R ≤ dist (γtop s₁) (γtop s₂) := by
    rw [Metric.dist_geodesicSegment_eq_abs_sub_source hγtop hs₁ hs₂, hds₁, hds₂,
      show t₁ - (t₁ + R) = -R by ring, abs_neg, abs_of_nonneg hR]
  obtain ⟨hfin, hcard⟩ := hbound (γtop s₁) (γtop s₂) hdist_p
  have hsub : ∀ k ∈ Finset.range (N + 1),
      (seq k).1 ∈ coarseDoubleStabilizer G (26 * δ) (γtop s₁) (γtop s₂) := fun k hk ↦ by
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set a : G := (seq k).1
    set xk : X := (seq k).2.val
    have hxk_d : dist o xk = dist o (a • o) / 2 := (seq k).2.property.1
    have hxk_fix : dist xk (a • xk) ≤ 6 * δ := (seq k).2.property.2.2.2
    have ha_le_N : dist o (a • o) ≤ dist o ((seq N).1 • o) := by
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · exact le_rfl
      · linarith [hseq_lt k N hlt, hR, hδ.nonneg, dist_nonneg (x := o) (y := a • o)]
    have hd_ak_top : 20 * dist o (a • o) + 8 * R + 200 * δ + 8 < dist o (g_top • o) :=
      hseq_lt k (N + 1) (Nat.lt_succ_of_le hk_le)
    have hL : 4 * (6 * δ) + 8 * δ < dist xk z := by
      linarith [dist_triangle o xk z, dist_nonneg (x := o) (y := a • o), hR, hδ.nonneg]
    have hgp_top : Metric.gromovProduct z xk (g_top • xk) ≤ dist xk z / 4 := by
      have hgp1 : dist o z - dist o xk ≤ Metric.gromovProduct z xk o := by
        rw [Metric.gromovProduct_eq]; linarith [dist_triangle z xk o, dist_comm xk o, dist_comm z o]
      have hgp2 : dist z (g_top • o) - dist o xk ≤
          Metric.gromovProduct z (g_top • xk) (g_top • o) := by
        rw [Metric.gromovProduct_eq]
        have hdx : dist (g_top • xk) (g_top • o) = dist o xk := by rw [dist_smul, dist_comm]
        linarith [dist_triangle z (g_top • xk) (g_top • o), dist_comm (g_top • o) (g_top • xk)]
      have h4 := hδ.le_gromovProduct z o xk (g_top • o)
      have h5 := hδ.le_gromovProduct z xk (g_top • xk) (g_top • o)
      have hmin1 : Metric.gromovProduct z xk (g_top • o) ≤ δ := by
        rcases min_le_iff.mp (by linarith :
            min (Metric.gromovProduct z o xk) (Metric.gromovProduct z xk (g_top • o)) ≤
              δ) with hA | hB
        · rw [Metric.gromovProduct_comm] at hA
          exfalso; linarith [dist_nonneg (x := o) (y := a • o), hR, hδ.nonneg]
        · exact hB
      have hle_2d : Metric.gromovProduct z xk (g_top • xk) ≤ 2 * δ := by
        rcases min_le_iff.mp (by linarith :
            min (Metric.gromovProduct z xk (g_top • xk))
              (Metric.gromovProduct z (g_top • xk) (g_top • o)) ≤ 2 * δ) with hA | hB
        · exact hA
        · exfalso; linarith [dist_nonneg (x := o) (y := a • o), hR, hδ.nonneg]
      linarith [hδ.nonneg]
    have hgp_ak : dist xk z / 4 < Metric.gromovProduct xk z (a • z) := by
      by_contra! hle
      exact hnlox (a * g_top) (isLoxodromic_mul_of_gromovProduct_le hδ (by linarith [hδ.nonneg])
        hxk_fix hz_fix hL hle hgp_top)
    have h_step : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → dist o (γtop s) ∈ Icc t₁ t₂ →
        dist (γtop s) (a • γtop s) ≤ 26 * δ := fun s hs hdt ↦ by
      obtain ⟨γxz, hxz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment xk z
      have hrev_s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
      have hgp_zoxk : dist z ((fun t ↦ γtop (1 - t)) (1 - s)) ≤ Metric.gromovProduct z o xk := by
        dsimp only; rw [sub_sub_cancel]
        have hsum : dist o (γtop s) + dist (γtop s) z = dist o z := by
          rw [hγtop.dist_source_apply hs, hγtop.dist_apply_target hs]; ring
        have hgp := Metric.gromovProduct_eq z o xk; have hdxz := dist_triangle z xk o
        rw [dist_comm z (γtop s), dist_comm z o, dist_comm xk o] at *
        linarith [hdt.1, dist_nonneg (x := o) (y := a • o), hδ.nonneg]
      obtain ⟨r, hr, hdr, hdr_eq⟩ := dist_geodesic_point_le_of_gromovProduct hδ hγtop.reverse
        hxz.reverse hrev_s hgp_zoxk
      rw [sub_sub_cancel] at hdr hdr_eq
      have h1r : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
      have hgp_p' : dist xk (γxz (1 - r)) ≤ Metric.gromovProduct xk z (a • z) := by
        have hsum_xz : dist xk (γxz (1 - r)) + dist (γxz (1 - r)) z = dist xk z := by
          rw [hxz.dist_source_apply h1r, hxz.dist_apply_target h1r]; ring
        have hsum_oz : dist o (γtop s) + dist (γtop s) z = dist o z := by
          rw [hγtop.dist_source_apply hs, hγtop.dist_apply_target hs]; ring
        have hdxz : dist xk z ≤ dist o z + dist o xk := by
          linarith [dist_triangle xk o z, dist_comm xk o]
        have hdz_eq : dist (γxz (1 - r)) z = dist (γtop s) z := by
          rw [dist_comm (γxz (1 - r)) z, hdr_eq, dist_comm z (γtop s)]
        have hle4 : dist xk (γxz (1 - r)) ≤ dist xk z / 4 := by
          linarith [hdt.2, hxk_d, ha_le_N, ht_hi, dist_nonneg (x := o) (y := (seq N).1 • o)]
        exact hle4.trans hgp_ak.le
      have hfix' := dist_geodesic_smul_le_of_gp hδ hxk_fix hxz h1r hgp_p'
      have has : dist (a • γtop s) (a • γxz (1 - r)) ≤ 4 * δ := by rw [dist_smul]; exact hdr
      linarith [dist_triangle4 (γtop s) (γxz (1 - r)) (a • γxz (1 - r)) (a • γtop s),
        dist_comm (γtop s) (γxz (1 - r)), dist_comm (a • γtop s) (a • γxz (1 - r))]
    exact ⟨h_step s₁ hs₁ ⟨by linarith, by linarith [hR]⟩,
      h_step s₂ hs₂ ⟨by linarith [hR], by linarith⟩⟩
  obtain ⟨i, j, hij, _, heq⟩ := exists_lt_eq_of_ncard_le hfin hcard (fun k ↦ (seq k).1) hsub
  have hlt := hseq_lt i j hij
  rw [heq] at hlt
  linarith [dist_nonneg (x := o) (y := (seq j).1 • o), hR, hδ.nonneg]

/-- If an acylindrical isometric action on a Gromov hyperbolic geodesic space has an unbounded
orbit, then $G$ contains a loxodromic element. -/
theorem IsAcylindrical.exists_isLoxodromic_of_unbounded_orbit [IsAcylindrical G X] {o : X}
    (hunb : ¬ Bornology.IsBounded (orbit G o)) : ∃ g : G, IsLoxodromic X g := by
  by_contra! hnlox
  exact hunb (IsAcylindrical.isBounded_orbit_of_forall_not_isLoxodromic o hnlox)

end AcylindricalOrbits

/-! ### Quasi-Geodesic Line Shifts, Loxodromic Commensurability, and Pair Stabilizers -/

section LineShiftAndPairStabilizers

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

omit [Group G] [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]
  [TauCeti.IsGeodesicSpace X] in
private lemma gromovProduct_line_neg_pos_le {C : ℝ} {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicLine 1 C ℓ) {u v : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v) :
    Metric.gromovProduct (ℓ 0) (ℓ u) (ℓ v) ≤ 3 * C / 2 := by
  have h0u := hℓ.dist_le 0 u; have h0v := hℓ.dist_le 0 v; have huv := hℓ.le_dist u v
  rw [zero_sub, abs_neg, abs_of_nonpos hu] at h0u
  rw [zero_sub, abs_neg, abs_of_nonneg hv] at h0v
  rw [inv_one, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.trans hv))] at huv
  rw [Metric.gromovProduct_eq]; linarith

omit [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X] in
private lemma isQuasiGeodesicLine_smul {lam c : ℝ} (g : G) {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicLine lam c ℓ) :
    Metric.IsQuasiGeodesicLine lam c (fun t ↦ g • ℓ t) :=
  ⟨hℓ.1, hℓ.2.1, fun s t ↦ by simpa only [dist_smul] using hℓ.2.2 s t⟩

omit [Group G] [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]
  [TauCeti.IsGeodesicSpace X] in
private lemma tendsto_atTop_of_line_close {C C' : ℝ} {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicLine 1 C ℓ) {x₀ : X} {u : ℕ → X}
    (heq : Metric.GromovSeqEquiv x₀ u (fun n : ℕ ↦ ℓ (n : ℝ)))
    {w : ℕ → ℝ} (hw : ∀ n : ℕ, dist (u n) (ℓ (w n)) ≤ C') :
    Tendsto w atTop atTop := by
  have hC : 0 ≤ C := hℓ.nonneg
  have hgp_sub : ∀ (a b c : X),
      Metric.gromovProduct (ℓ 0) a c - Metric.gromovProduct (ℓ 0) b c ≤ dist a b := fun a b c ↦ by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
    linarith [dist_triangle (ℓ 0) b a, dist_triangle b a c, dist_comm b a]
  have heq₀ : Metric.GromovSeqEquiv (ℓ 0) u (fun n : ℕ ↦ ℓ (n : ℝ)) := fun M ↦
    let ⟨N, hN⟩ := heq (M + dist x₀ (ℓ 0))
    ⟨N, fun m hm n hn ↦ by
      have habs : Metric.gromovProduct x₀ (u m) (ℓ (n : ℝ)) - dist x₀ (ℓ 0) ≤
          Metric.gromovProduct (ℓ 0) (u m) (ℓ (n : ℝ)) := by
        rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
        linarith [dist_triangle x₀ (ℓ 0) (u m), dist_triangle x₀ (ℓ 0) (ℓ (n : ℝ))]
      linarith [hN m hm n hn]⟩
  obtain ⟨N₁, hN₁⟩ := heq₀ (C' + 3 * C / 2 + 1)
  have hw_pos : ∀ n ≥ N₁, 0 < w n := fun n hn ↦ by
    by_contra! hle
    have h1 := gromovProduct_line_neg_pos_le hℓ hle (Nat.cast_nonneg N₁)
    have h2 := hgp_sub (u n) (ℓ (w n)) (ℓ (N₁ : ℝ))
    have h3 := hN₁ n hn N₁ le_rfl; dsimp only at h3
    linarith [hw n]
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨N₂, hN₂⟩ := heq₀ (B + C + C')
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hpos := hw_pos n ((le_max_left _ _).trans hn)
  have hgp := hN₂ n ((le_max_right _ _).trans hn) N₂ le_rfl; dsimp only at hgp
  have h2 := hgp_sub (u n) (ℓ (w n)) (ℓ (N₂ : ℝ))
  have hle_left := Metric.gromovProduct_le_dist_left (ℓ 0) (ℓ (w n)) (ℓ (N₂ : ℝ))
  have hdist := hℓ.dist_le 0 (w n)
  rw [zero_sub, abs_neg, abs_of_pos hpos, one_mul] at hdist
  linarith [hw n]

private lemma exists_lineShift {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) :
    ∃ C ≥ 0, ∀ (o : X) (ℓ : ℝ → X) (hℓ : Metric.IsQuasiGeodesicLine 1 (20 * δ) ℓ)
      (g : G), g • hℓ.posLimit o = hℓ.posLimit o → g • hℓ.negLimit o = hℓ.negLimit o →
      ∃ s : ℝ, ∀ t : ℝ, dist (g • ℓ t) (ℓ (s + t)) ≤ C := by
  have hc20 : 0 ≤ 20 * δ := by linarith [hδ.nonneg]
  obtain ⟨μ, hμ, hmorse⟩ := hδ.morse_stability_line le_rfl hc20
  refine ⟨5 * μ + 100 * δ, by linarith [hδ.nonneg], fun o ℓ hℓ g hpos hneg ↦ ?_⟩
  obtain ⟨hf, _⟩ := hmorse o (fun t ↦ g • ℓ t) ℓ (isQuasiGeodesicLine_smul g hℓ) hℓ hpos hneg
  choose f hf using hf
  set D₀ : ℝ := 2 * μ + 40 * δ
  have hf_step : ∀ a b : ℝ, abs (|f a - f b| - |a - b|) ≤ D₀ := fun a b ↦ by
    have h1 := hℓ.le_dist (f a) (f b); have h2 := hℓ.dist_le (f a) (f b)
    have h3 := hℓ.le_dist a b; have h4 := hℓ.dist_le a b
    have hd_ab : dist (g • ℓ a) (g • ℓ b) = dist (ℓ a) (ℓ b) := dist_smul g (ℓ a) (ℓ b)
    have ht1 : dist (ℓ (f a)) (ℓ (f b)) ≤ dist (ℓ a) (ℓ b) + 2 * μ := by
      linarith [dist_triangle4 (ℓ (f a)) (g • ℓ a) (g • ℓ b) (ℓ (f b)),
        dist_comm (g • ℓ a) (ℓ (f a)), dist_comm (g • ℓ b) (ℓ (f b)), hf a, hf b]
    have ht2 : dist (ℓ a) (ℓ b) ≤ dist (ℓ (f a)) (ℓ (f b)) + 2 * μ := by
      linarith [dist_triangle4 (g • ℓ a) (ℓ (f a)) (ℓ (f b)) (g • ℓ b),
        dist_comm (g • ℓ b) (ℓ (f b)), hf a, hf b]
    rw [inv_one, one_mul] at h1 h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq_pos : Metric.GromovSeqEquiv o
      (fun n : ℕ ↦ g • ℓ (n : ℝ)) (fun n : ℕ ↦ ℓ (n : ℝ)) := by
    have hmk := (Metric.GromovBoundary.mk_eq_mk_iff _ _).mp hpos
    simpa only [zero_add] using hmk
  have hf_top : Tendsto f atTop atTop := by
    have hnat := tendsto_atTop_of_line_close hℓ heq_pos (w := fun n : ℕ ↦ f (n : ℝ)) fun n ↦ hf n
    rw [tendsto_atTop_atTop]; intro B; obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnat (B + 1 + D₀)
    refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
    set n : ℕ := ⌊t⌋₊
    have h0t : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) N, ht]
    have hfl_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hfl_le : (n : ℝ) ≤ t := Nat.floor_le h0t
    have htn_abs : |t - (n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff : |f t - f (n : ℝ)| ≤ 1 + D₀ := by
      have hs := (abs_le.mp (hf_step t (n : ℝ))).2; linarith
    linarith [hN n (Nat.le_floor ht), (abs_le.mp hdiff).1]
  refine ⟨f 0, fun t ↦ ?_⟩
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp hf_top) (max (f t) (f 0))
  set K : ℝ := max M (max t 0)
  have hKt : t ≤ K := (le_max_left t 0).trans (le_max_right M _)
  have hK0 : 0 ≤ K := (le_max_right t 0).trans (le_max_right M _)
  have hfKt : f t ≤ f K := (le_max_left (f t) (f 0)).trans (hM K (le_max_left M _))
  have hfK0 : f 0 ≤ f K := (le_max_right (f t) (f 0)).trans (hM K (le_max_left M _))
  have hs1 := hf_step K t; have hs2 := hf_step K 0
  rw [abs_of_nonneg (sub_nonneg.mpr hfKt), abs_of_nonneg (sub_nonneg.mpr hKt)] at hs1
  rw [abs_of_nonneg (sub_nonneg.mpr hfK0), abs_of_nonneg (sub_nonneg.mpr hK0)] at hs2
  simp only [sub_zero] at hs2
  have hshift_le : |f t - (f 0 + t)| ≤ 2 * D₀ := abs_le.mpr
    ⟨by linarith [(abs_le.mp hs1).2, (abs_le.mp hs2).1],
     by linarith [(abs_le.mp hs1).1, (abs_le.mp hs2).2]⟩
  have hdist_ℓ := hℓ.dist_le (f t) (f 0 + t)
  linarith [dist_triangle (g • ℓ t) (ℓ (f t)) (ℓ (f 0 + t)), hf t]

omit [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X] in
private lemma dist_lineShift_mul_le {C δ : ℝ} {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicLine 1 (20 * δ) ℓ) {g₁ g₂ : G} {s₁ s₂ : ℝ} (s₁₂ : ℝ)
    (h₁ : ∀ t : ℝ, dist (g₁ • ℓ t) (ℓ (s₁ + t)) ≤ C)
    (h₂ : ∀ t : ℝ, dist (g₂ • ℓ t) (ℓ (s₂ + t)) ≤ C)
    (h₁₂ : ∀ t : ℝ, dist ((g₁ * g₂) • ℓ t) (ℓ (s₁₂ + t)) ≤ C) :
    |s₁₂ - (s₁ + s₂)| ≤ 3 * C + 20 * δ := by
  have ht1 := h₁₂ 0; rw [add_zero] at ht1
  have ht2 := h₂ 0; rw [add_zero] at ht2
  have ht3 := h₁ s₂
  have hd_mul : dist ((g₁ * g₂) • ℓ 0) (g₁ • ℓ s₂) ≤ C := by rw [mul_smul, dist_smul]; exact ht2
  have hd_ℓ : dist (ℓ s₁₂) (ℓ (s₁ + s₂)) ≤ 3 * C := by
    linarith [dist_triangle4 (ℓ s₁₂) ((g₁ * g₂) • ℓ 0) (g₁ • ℓ s₂) (ℓ (s₁ + s₂)),
      dist_comm ((g₁ * g₂) • ℓ 0) (ℓ s₁₂)]
  have hlo := hℓ.le_dist s₁₂ (s₁ + s₂); rw [inv_one, one_mul] at hlo; linarith

omit [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X] in
private lemma dist_smul_line_le_of_not_isLoxodromic {δ C : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicLine 1 (20 * δ) ℓ) {h : G} (hnlox : ¬ IsLoxodromic X h)
    {s s₂ : ℝ} (hs : ∀ t : ℝ, dist (h • ℓ t) (ℓ (s + t)) ≤ C)
    (hs₂ : ∀ t : ℝ, dist ((h ^ 2) • ℓ t) (ℓ (s₂ + t)) ≤ C) :
    ∀ t : ℝ, dist (ℓ t) (h • ℓ t) ≤ 6 * C + 84 * δ := by
  have hadd : |s₂ - (s + s)| ≤ 3 * C + 20 * δ := by
    rw [sq] at hs₂; exact dist_lineShift_mul_le hℓ s₂ hs hs hs₂
  have hs_le : |s| ≤ 5 * C + 64 * δ := by
    by_contra! hgt
    have h1 : dist (ℓ 0) (h • ℓ 0) ≤ |s| + 20 * δ + C := by
      have hd := hℓ.dist_le 0 s; rw [zero_sub, abs_neg] at hd
      linarith [dist_triangle (ℓ 0) (ℓ s) (h • ℓ 0), dist_comm (h • ℓ 0) (ℓ s),
        (by simpa only [add_zero] using hs 0 : dist (h • ℓ 0) (ℓ s) ≤ C)]
    have h2 : |s₂| - 20 * δ - C ≤ dist (ℓ 0) ((h ^ 2) • ℓ 0) := by
      have hd := hℓ.le_dist 0 s₂; rw [inv_one, one_mul, zero_sub, abs_neg] at hd
      linarith [dist_triangle (ℓ 0) ((h ^ 2) • ℓ 0) (ℓ s₂),
        dist_comm ((h ^ 2) • ℓ 0) (ℓ s₂),
        (by simpa only [add_zero] using hs₂ 0 : dist ((h ^ 2) • ℓ 0) (ℓ s₂) ≤ C)]
    have hs2_ge : 2 * |s| - (3 * C + 20 * δ) ≤ |s₂| := by
      have htri : 2 * |s| - |s₂| ≤ |s₂ - (s + s)| := by
        rw [show s + s = 2 * s by ring]
        calc 2 * |s| - |s₂| = |2 * s| - |s₂| := by rw [abs_mul, abs_two]
          _ ≤ |2 * s - s₂| := abs_sub_abs_le_abs_sub _ _
          _ = |s₂ - 2 * s| := abs_sub_comm _ _
      linarith
    exact hnlox (isLoxodromic_of_dist_sq_gt hδ (ℓ 0) h (by linarith))
  intro t
  have hd := hℓ.dist_le t (s + t)
  rw [show t - (s + t) = -s by ring, abs_neg] at hd
  linarith [dist_triangle (ℓ t) (ℓ (s + t)) (h • ℓ t), dist_comm (h • ℓ t) (ℓ (s + t)), hs t]

private lemma exists_zpow_lineShift_of_isLoxodromic {δ C : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (hC : 0 ≤ C) {o : X} {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicLine 1 (20 * δ) ℓ) {g : G} (hg : IsLoxodromic X g)
    (hpos : hg.posFix o = hℓ.posLimit o) (hneg : hg.negFix o = hℓ.negLimit o)
    (hshift : ∀ (h : G), h • hℓ.posLimit o = hℓ.posLimit o →
      h • hℓ.negLimit o = hℓ.negLimit o → ∃ s : ℝ, ∀ t : ℝ, dist (h • ℓ t) (ℓ (s + t)) ≤ C) :
    ∃ (w : ℤ → ℝ) (Step : ℝ), 0 ≤ Step ∧
      (∀ (m : ℤ) (t : ℝ), dist ((g ^ m) • ℓ t) (ℓ (w m + t)) ≤ C) ∧
      (∀ m : ℤ, |w (m + 1) - w m| ≤ Step) ∧
      Tendsto (fun n : ℕ ↦ w (n : ℤ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ w (-(n : ℤ))) atTop atBot := by
  have hfix : ∀ m : ℤ, (g ^ m) • hℓ.posLimit o = hℓ.posLimit o ∧
      (g ^ m) • hℓ.negLimit o = hℓ.negLimit o := fun m ↦ by
    rw [← hpos, ← hneg]
    exact ⟨boundaryFixSet_subset_boundaryFixSet_zpow o g m (hg.smul_posFix o),
      boundaryFixSet_subset_boundaryFixSet_zpow o g m (hg.smul_negFix o)⟩
  choose w hw using fun m : ℤ ↦ hshift (g ^ m) (hfix m).1 (hfix m).2
  set Step : ℝ := |w 1| + 3 * C + 20 * δ
  have hStep_nn : 0 ≤ Step := by dsimp only [Step]; linarith [abs_nonneg (w 1), hδ.nonneg]
  have hstep : ∀ m : ℤ, |w (m + 1) - w m| ≤ Step := fun m ↦ by
    have hmul := dist_lineShift_mul_le hℓ (w (m + 1)) (hw m) (hw 1)
      (fun t ↦ by rw [← zpow_add]; exact hw (m + 1) t)
    calc |w (m + 1) - w m| = |(w (m + 1) - (w m + w 1)) + w 1| := by ring_nf
      _ ≤ |w (m + 1) - (w m + w 1)| + |w 1| := abs_add_le _ _
      _ ≤ Step := by dsimp only [Step]; linarith
  have heq_dir : ∀ (g' : G) (hg' : IsLoxodromic X g') (p' : Metric.GromovBoundary o),
      hg'.posFix o = p' → Tendsto (fun n : ℕ ↦ Metric.GromovCompactification.inl o ((g' ^ n) • ℓ 0))
        atTop (𝓝 (Metric.GromovCompactification.inr o p')) := fun g' hg' p' hp' ↦ by
    rw [← hp', Metric.tendsto_inr_iff]
    refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun B ↦ ?_
    let dNN : NNReal := ⟨dist o (ℓ 0), dist_nonneg⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_top_iff_nnreal.mp
        (Metric.tendsto_inr_iff.mp (hg'.tendsto_pow_smul o))) (B + dNN))
    refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    have hle := Metric.extGromovProduct_inl_le_add_dist o ((g' ^ n) • o) ((g' ^ n) • ℓ 0)
      (Metric.GromovCompactification.inr o (hg'.posFix o))
    rw [dist_smul] at hle
    have hlt : (B : ℝ≥0∞) + ENNReal.ofReal (dist o (ℓ 0)) <
        Metric.extGromovProduct o (Metric.GromovCompactification.inl o ((g' ^ n) • o))
          (Metric.GromovCompactification.inr o (hg'.posFix o)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ← ENNReal.coe_add]; exact hN₁ n hn
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp (lt_of_lt_of_le hlt hle)
  have heq_fwd : Metric.GromovSeqEquiv o
      (fun n : ℕ ↦ (g ^ (n : ℤ)) • ℓ 0) (fun n : ℕ ↦ ℓ (n : ℝ)) := by
    obtain ⟨_, heq⟩ := Metric.tendsto_inl_inr_iff.mp (heq_dir g hg (hℓ.posLimit o) hpos)
    simpa only [zpow_natCast, zero_add] using (Metric.GromovBoundary.mk_eq_mk_iff _ _).mp heq
  have heq_bwd : Metric.GromovSeqEquiv o
      (fun n : ℕ ↦ (g ^ (-(n : ℤ))) • ℓ 0) (fun n : ℕ ↦ ℓ (-(n : ℝ))) := by
    obtain ⟨_, heq⟩ := Metric.tendsto_inl_inr_iff.mp
      (heq_dir g⁻¹ hg.inv (hℓ.negLimit o) (by rw [hg.posFix_inv, hneg]))
    have hfun : (fun n : ℕ ↦ (g⁻¹ ^ n) • ℓ 0) = (fun n : ℕ ↦ (g ^ (-(n : ℤ))) • ℓ 0) :=
      funext fun n ↦ by rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    have heq' := (Metric.GromovBoundary.mk_eq_mk_iff _ _).mp heq
    rw [hfun] at heq'; simpa only [zero_sub] using heq'
  exact ⟨w, Step, hStep_nn, hw, hstep,
    tendsto_atTop_of_line_close hℓ heq_fwd (fun n ↦ by simpa only [add_zero] using hw (n : ℤ) 0),
    tendsto_neg_atTop_iff.mp (tendsto_atTop_of_line_close hℓ.reverse heq_bwd
      (w := fun n : ℕ ↦ -w (-(n : ℤ))) fun n ↦
        by simpa only [neg_neg, add_zero] using hw (-(n : ℤ)) 0)⟩

omit [Group G] [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]
  [TauCeti.IsGeodesicSpace X] in
private lemma exists_int_shift_close {w : ℤ → ℝ} {Step : ℝ} (hStep : 0 ≤ Step)
    (hstep : ∀ m : ℤ, |w (m + 1) - w m| ≤ Step)
    (htop : Tendsto (fun n : ℕ ↦ w (n : ℤ)) atTop atTop)
    (hbot : Tendsto (fun n : ℕ ↦ w (-(n : ℤ))) atTop atBot)
    (y : ℝ) : ∃ m : ℤ, |w m - y| ≤ Step := by
  classical
  obtain ⟨n₀, hn₀⟩ := tendsto_atTop_atBot.mp hbot y
  obtain ⟨n₁, hn₁⟩ := tendsto_atTop_atTop.mp htop y
  have hex : ∃ j : ℕ, y ≤ w (-(n₀ : ℤ) + (j : ℤ)) :=
    ⟨n₀ + n₁, by
      have hidx : -(n₀ : ℤ) + ((n₀ + n₁ : ℕ) : ℤ) = (n₁ : ℤ) := by omega
      rw [hidx]; exact hn₁ n₁ le_rfl⟩
  set j : ℕ := Nat.find hex
  have hj_ge : y ≤ w (-(n₀ : ℤ) + (j : ℤ)) := Nat.find_spec hex
  have hj_min : ∀ m < j, ¬ (y ≤ w (-(n₀ : ℤ) + (m : ℤ))) := fun m hm ↦ Nat.find_min hex hm
  rcases j with _ | k
  · have hle : w (-(n₀ : ℤ)) ≤ y := hn₀ n₀ le_rfl
    have hj0 : y ≤ w (-(n₀ : ℤ)) := by simpa using hj_ge
    exact ⟨-(n₀ : ℤ), by rw [show w (-(n₀ : ℤ)) - y = 0 by linarith, abs_zero]; exact hStep⟩
  · have hk_lt : w (-(n₀ : ℤ) + (k : ℤ)) < y := not_le.mp (hj_min k (Nat.lt_succ_self k))
    have hstep_k := (abs_le.mp (hstep (-(n₀ : ℤ) + (k : ℤ)))).2
    have hsub_nn : 0 ≤ w (-(n₀ : ℤ) + ((k + 1 : ℕ) : ℤ)) - y := sub_nonneg.mpr hj_ge
    refine ⟨-(n₀ : ℤ) + ((k + 1 : ℕ) : ℤ), ?_⟩
    rw [abs_of_nonneg hsub_nn]
    rw [show -(n₀ : ℤ) + ((k + 1 : ℕ) : ℤ) = (-(n₀ : ℤ) + (k : ℤ)) + 1 by omega] at hsub_nn ⊢
    linarith

private lemma ray_close_to_line_of_posLimit_eq {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    {o : X} {p : Metric.GromovBoundary o} {r ℓ : ℝ → X}
    (hr : Metric.IsQuasiGeodesicRay 1 (20 * δ) r) (hr_lim : hr.limit o = p)
    (hℓ : Metric.IsQuasiGeodesicLine 1 (20 * δ) ℓ) (hℓ_lim : hℓ.posLimit o = p) :
    ∃ (B T₀ u₀ : ℝ), 0 ≤ B ∧ 0 ≤ T₀ ∧ 0 ≤ u₀ ∧
      ∀ t ≥ T₀, dist (r t) (ℓ (u₀ + (t - T₀))) ≤ B := by
  have hc20 : 0 ≤ 20 * δ := by linarith [hδ.nonneg]
  obtain ⟨δ_tri, hδ_tri, htri⟩ := hδ.isSlim_idealQuasiGeodesicTriangle_oneIdeal le_rfl hc20
  obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (r 0) (ℓ 0)
  set L : ℝ := dist (r 0) (ℓ 0)
  let γ : ℝ → X := fun t ↦ if L = 0 then ℓ 0 else σ (t / L)
  let r' : ℝ → X := fun t ↦ if t = 0 ∧ L = 0 then γ 0 else r t
  have hrr'_self : ∀ t : ℝ, dist (r t) (r' t) = 0 := fun t ↦ by
    by_cases hL0 : L = 0 <;> by_cases ht0 : t = 0 <;>
      simp only [r', γ, hL0, ht0, and_true, and_false, ↓reduceIte, dist_self]
    subst ht0; exact hL0
  have hr'_dist : ∀ s t : ℝ, dist (r' s) (r' t) = dist (r s) (r t) := fun s t ↦ le_antisymm
    (by linarith [dist_triangle4 (r' s) (r s) (r t) (r' t), dist_comm (r' s) (r s),
      hrr'_self s, hrr'_self t])
    (by linarith [dist_triangle4 (r s) (r' s) (r' t) (r t), dist_comm (r t) (r' t),
      hrr'_self s, hrr'_self t])
  have hr' : Metric.IsQuasiGeodesicRay 1 (20 * δ) r' :=
    ⟨hr.1, hr.2.1, fun s hs t ht ↦ by rw [hr'_dist s t]; exact hr.2.2 s hs t ht⟩
  have hr'_lim : hr'.limit o = p := by
    rw [← hr_lim, Metric.IsQuasiGeodesicRay.limit_def, Metric.IsQuasiGeodesicRay.limit_def,
      Metric.GromovBoundary.mk_eq_mk_iff]
    intro M; obtain ⟨N, hN⟩ := (hr.isGromovSeq o) M
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h0 : dist o (r' (m : ℝ)) = dist o (r (m : ℝ)) := le_antisymm
      (by linarith [dist_triangle o (r (m : ℝ)) (r' (m : ℝ)), hrr'_self (m : ℝ)])
      (by linarith [dist_triangle o (r' (m : ℝ)) (r (m : ℝ)), dist_comm (r' (m : ℝ)) (r (m : ℝ)),
        hrr'_self (m : ℝ)])
    have h12 : dist (r' (m : ℝ)) (r (n : ℝ)) = dist (r (m : ℝ)) (r (n : ℝ)) := le_antisymm
      (by linarith [dist_triangle (r' (m : ℝ)) (r (m : ℝ)) (r (n : ℝ)),
        dist_comm (r' (m : ℝ)) (r (m : ℝ)), hrr'_self (m : ℝ)])
      (by linarith [dist_triangle (r (m : ℝ)) (r' (m : ℝ)) (r (n : ℝ)), hrr'_self (m : ℝ)])
    have hnm := hN m hm n hn
    simp only [Metric.gromovProduct_eq] at hnm ⊢
    rw [h0, h12]
    exact hnm
  have hγ : Metric.IsQuasiGeodesic 1 (20 * δ) γ 0 L := by
    refine ⟨dist_nonneg, le_rfl, hc20, fun s hs t ht ↦ ?_⟩
    rw [inv_one, one_mul]
    by_cases hL0 : L = 0
    · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 :=
        ⟨le_antisymm (hL0 ▸ hs.2) hs.1, le_antisymm (hL0 ▸ ht.2) ht.1⟩
      simp only [γ, hL0, ↓reduceIte, dist_self, sub_self, abs_zero]
      exact ⟨by linarith [hδ.nonneg], by linarith [hδ.nonneg]⟩
    · have hL_pos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hL0)
      simp only [γ, hL0, ↓reduceIte]
      rw [hσ.dist_eq (s / L) ⟨div_nonneg hs.1 dist_nonneg, (div_le_one hL_pos).mpr hs.2⟩
        (t / L) ⟨div_nonneg ht.1 dist_nonneg, (div_le_one hL_pos).mpr ht.2⟩,
        show s / L - t / L = (s - t) / L by ring, abs_div, abs_of_pos hL_pos,
        div_mul_cancel₀ _ hL0]
      exact ⟨by linarith [hδ.nonneg], by linarith [hδ.nonneg]⟩
  have hγ0 : γ 0 = r' 0 := by by_cases hL0 : L = 0 <;> simp [r', γ, hL0, zero_div, hσ.source]
  have hside := (htri o (r' 0) (ℓ 0) p γ r' (fun t ↦ ℓ (0 + t)) 0 L hγ hγ0
    (by by_cases hL0 : L = 0 <;> simp [γ, hL0, hσ.target])
    hr' rfl hr'_lim (hℓ.isQuasiGeodesicRay_pos 0) (by simp) hℓ_lim).2.1
  set T₁ : ℝ := L + 40 * δ + δ_tri + 1
  have hT1_nn : 0 ≤ T₁ := by dsimp only [T₁]; linarith [dist_nonneg (x := r 0) (y := ℓ 0),
    hδ.nonneg, hδ_tri]
  have hnear : ∀ t ≥ T₁, ∃ u ≥ 0, dist (r t) (ℓ u) ≤ δ_tri := fun t ht ↦ by
    have ht_nn : 0 ≤ t := hT1_nn.trans ht
    obtain ⟨q, hq, hdq⟩ := hside t ht_nn
    rcases hq with ⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩
    · exfalso
      have hd1 : t - 20 * δ ≤ dist (r 0) (r t) := by
        have hlo := (hr.2.2 0 le_rfl t ht_nn).1
        rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg ht_nn] at hlo; linarith
      have hd2 : dist (r' 0) (γ s) ≤ s + 20 * δ := by
        have hhi := (hγ.2.2.2 0 ⟨le_rfl, dist_nonneg⟩ s hs).2
        rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at hhi; linarith
      dsimp only [T₁] at ht
      linarith [dist_triangle4 (r 0) (r' 0) (γ s) (r' t), dist_triangle (r 0) (r' t) (r t),
        dist_comm (r t) (r' t), dist_comm (γ s) (r' t), hrr'_self 0, hrr'_self t, hs.2]
    · dsimp only at hdq; rw [zero_add] at hdq
      exact ⟨u, hu, by linarith [dist_triangle (r t) (r' t) (ℓ u), hrr'_self t]⟩
  obtain ⟨u₁, hu₁, hdu₁⟩ := hnear T₁ le_rfl
  set T₀ : ℝ := T₁ + u₁ + 40 * δ + 2 * δ_tri + 1
  set u₀ : ℝ := u₁ + (T₀ - T₁)
  refine ⟨60 * δ + 3 * δ_tri, T₀, u₀, by linarith [hδ.nonneg, hδ_tri],
    by dsimp only [T₀]; linarith [hT1_nn, hu₁, hδ.nonneg, hδ_tri],
    by dsimp only [u₀, T₀]; linarith, fun t ht ↦ ?_⟩
  have htT1 : T₁ ≤ t := by dsimp only [T₀] at ht; linarith
  obtain ⟨u, hu, hdu⟩ := hnear t htT1
  have hdr := hr.2.2 T₁ hT1_nn t (hT1_nn.trans htT1)
  rw [inv_one, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htT1)] at hdr
  have hdℓ_lo : dist (r T₁) (r t) - 2 * δ_tri ≤ dist (ℓ u₁) (ℓ u) :=
    by linarith [dist_triangle4 (r T₁) (ℓ u₁) (ℓ u) (r t), dist_comm (r t) (ℓ u)]
  have hdℓ_hi : dist (ℓ u₁) (ℓ u) ≤ dist (r T₁) (r t) + 2 * δ_tri :=
    by linarith [dist_triangle4 (ℓ u₁) (r T₁) (r t) (ℓ u), dist_comm (r T₁) (ℓ u₁)]
  have hℓ_qi := hℓ.2.2 u₁ u; rw [inv_one, one_mul, abs_sub_comm] at hℓ_qi
  have hu_gt : u₁ < u := by
    by_contra! hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hℓ_qi
    dsimp only [T₀] at ht; linarith
  rw [abs_of_pos (sub_pos.mpr hu_gt)] at hℓ_qi
  have hu_abs : |u - (u₀ + (t - T₀))| ≤ 40 * δ + 2 * δ_tri := by
    rw [show u - (u₀ + (t - T₀)) = (u - u₁) - (t - T₁) by dsimp only [u₀]; ring, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hd_shift := hℓ.dist_le u (u₀ + (t - T₀))
  linarith [dist_triangle (r t) (ℓ u) (ℓ (u₀ + (t - T₀)))]

/-- **Loxodromic Commensurability**: if two loxodromic elements $g, h \in G$ under an
acylindrical isometric action on a Gromov hyperbolic geodesic space share a boundary fixed
point $p \in \partial_\infty X$, then there exist nonzero integers $m, n \in \mathbb{Z} \setminus
\{0\}$ such that $g^m = h^n$. -/
theorem IsAcylindrical.exists_zpow_eq_of_mem_boundaryFixSet [IsAcylindrical G X] {o : X}
    {g h : G} (hg : IsLoxodromic X g) (hh : IsLoxodromic X h)
    {p : Metric.GromovBoundary o} (hpg : p ∈ boundaryFixSet o g) (hph : p ∈ boundaryFixSet o h) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ g ^ m = h ^ n := by
  classical
  suffices hpos : ∀ {g' h' : G} (hg' : IsLoxodromic X g') (hh' : IsLoxodromic X h'),
      hg'.posFix o = p → hh'.posFix o = p → ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ g' ^ m = h' ^ n by
    rcases (hg.boundaryFixSet_eq_pair o).subset hpg with hg1 | hg2 <;>
      rcases (hh.boundaryFixSet_eq_pair o).subset hph with hh1 | hh2
    · exact hpos hg hh hg1.symm hh1.symm
    · obtain ⟨m, n, hm, hn, heq⟩ := hpos hg hh.inv hg1.symm hh2.symm
      exact ⟨m, -n, hm, neg_ne_zero.mpr hn, by rwa [inv_zpow, ← zpow_neg] at heq⟩
    · obtain ⟨m, n, hm, hn, heq⟩ := hpos hg.inv hh hg2.symm hh1.symm
      exact ⟨-m, n, neg_ne_zero.mpr hm, hn, by rwa [inv_zpow, ← zpow_neg] at heq⟩
    · obtain ⟨m, n, hm, hn, heq⟩ := hpos hg.inv hh.inv hg2.symm hh2.symm
      exact ⟨-m, -n, neg_ne_zero.mpr hm, neg_ne_zero.mpr hn,
        by rwa [inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg] at heq⟩
  intro g h hg hh hgp hhp
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨C, hC, hshift⟩ := exists_lineShift (G := G) hδ
  obtain ⟨r, hr, _, hr_lim⟩ := hδ.exists_quasiGeodesicRay_to o p
  obtain ⟨ℓg, hℓg, hℓg_pos, hℓg_neg⟩ :=
    hδ.exists_quasiGeodesicLine_between (hgp ▸ hg.posFix_ne_negFix o)
  obtain ⟨ℓh, hℓh, hℓh_pos, hℓh_neg⟩ :=
    hδ.exists_quasiGeodesicLine_between (hhp ▸ hh.posFix_ne_negFix o)
  obtain ⟨Bg, Tg, ug, hBg, hTg, _, hrg⟩ :=
    ray_close_to_line_of_posLimit_eq hδ hr hr_lim hℓg hℓg_pos
  obtain ⟨Bh, Th, uh, hBh, hTh, _, hrh⟩ :=
    ray_close_to_line_of_posLimit_eq hδ hr hr_lim hℓh hℓh_pos
  obtain ⟨wg, Step_g, _, hwg_dist, _, hwg_top, _⟩ :=
    exists_zpow_lineShift_of_isLoxodromic hδ hC hℓg hg (hgp.trans hℓg_pos.symm) hℓg_neg.symm
      (hshift o ℓg hℓg)
  obtain ⟨wh, Step_h, hStep_h, hwh_dist, hwh_step, hwh_top, hwh_bot⟩ :=
    exists_zpow_lineShift_of_isLoxodromic hδ hC hℓh hh (hhp.trans hℓh_pos.symm) hℓh_neg.symm
      (hshift o ℓh hℓh)
  set T : ℝ := max Tg Th
  set ag : ℝ := ug + (T - Tg); set ah : ℝ := uh + (T - Th)
  set ε : ℝ := 2 * Bg + 2 * Bh + 2 * C + Step_h + 20 * δ
  have hε : 0 ≤ ε := by dsimp only [ε]; linarith [hBg, hBh, hC, hStep_h, hδ.nonneg]
  obtain ⟨R, hR, N, hbound⟩ := IsAcylindrical.acylindrical (G := G) (X := X) ε hε
  obtain ⟨M₀, hM₀⟩ := (tendsto_atTop_atTop.mp hwg_top) 0
  choose n_of hn_of using fun m : ℕ ↦
    exists_int_shift_close hStep_h hwh_step hwh_top hwh_bot (wg (m : ℤ))
  have hdist_xy : R ≤ dist (r T) (r (T + R + 20 * δ)) := by
    have hlo := (hr.2.2 T (hTg.trans (le_max_left Tg Th))
      (T + R + 20 * δ) (by linarith [hTg, le_max_left Tg Th, hR, hδ.nonneg])).1
    rw [inv_one, one_mul, show T - (T + R + 20 * δ) = -(R + 20 * δ) by ring, abs_neg,
      abs_of_nonneg (by linarith [hR, hδ.nonneg])] at hlo
    linarith
  obtain ⟨hfin, hcard⟩ := hbound (r T) (r (T + R + 20 * δ)) hdist_xy
  have hmem_stab : ∀ (m : ℕ) (n : ℤ) (hm : M₀ ≤ m) (hwn : |wh n - wg (m : ℤ)| ≤ Step_h)
      (t : ℝ) (ht : T ≤ t),
      dist (r t) (((g ^ (m : ℤ))⁻¹ * h ^ n) • r t) ≤ ε := fun m n hm hwn t ht ↦ by
    have ht_w : T ≤ t + wg (m : ℤ) := by linarith [hM₀ m hm]
    have h1 : dist ((g ^ (m : ℤ)) • r t) ((g ^ (m : ℤ)) • ℓg (ag + (t - T))) ≤ Bg := by
      rw [dist_smul, show ag + (t - T) = ug + (t - Tg) by dsimp only [ag]; ring]
      exact hrg t ((le_max_left Tg Th).trans ht)
    have h2 : dist ((g ^ (m : ℤ)) • ℓg (ag + (t - T))) (ℓg (ag + (t - T) + wg (m : ℤ))) ≤ C := by
      rw [add_comm (ag + (t - T)) (wg (m : ℤ))]; exact hwg_dist (m : ℤ) (ag + (t - T))
    have h3 : dist (ℓg (ag + (t - T) + wg (m : ℤ))) (r (t + wg (m : ℤ))) ≤ Bg := by
      rw [dist_comm, show ag + (t - T) + wg (m : ℤ) = ug + ((t + wg (m : ℤ)) - Tg) by
        dsimp only [ag]; ring]
      exact hrg (t + wg (m : ℤ)) ((le_max_left Tg Th).trans ht_w)
    have h4 : dist (r (t + wg (m : ℤ))) (ℓh (ah + (t - T) + wg (m : ℤ))) ≤ Bh := by
      rw [show ah + (t - T) + wg (m : ℤ) = uh + ((t + wg (m : ℤ)) - Th) by
        dsimp only [ah]; ring]
      exact hrh (t + wg (m : ℤ)) ((le_max_right Tg Th).trans ht_w)
    have h5 : dist (ℓh (ah + (t - T) + wg (m : ℤ))) (ℓh (ah + (t - T) + wh n)) ≤
        Step_h + 20 * δ := by
      have hd := hℓh.dist_le (ah + (t - T) + wg (m : ℤ)) (ah + (t - T) + wh n)
      rw [show ah + (t - T) + wg (m : ℤ) - (ah + (t - T) + wh n) =
        -(wh n - wg (m : ℤ)) by ring, abs_neg] at hd; linarith
    have h6 : dist (ℓh (ah + (t - T) + wh n)) ((h ^ n) • ℓh (ah + (t - T))) ≤ C := by
      rw [dist_comm, add_comm (ah + (t - T)) (wh n)]; exact hwh_dist n (ah + (t - T))
    have h7 : dist ((h ^ n) • ℓh (ah + (t - T))) ((h ^ n) • r t) ≤ Bh := by
      rw [dist_smul, dist_comm, show ah + (t - T) = uh + (t - Th) by dsimp only [ah]; ring]
      exact hrh t ((le_max_right Tg Th).trans ht)
    have hcomb : dist ((g ^ (m : ℤ)) • r t) ((h ^ n) • r t) ≤ ε := by
      have ha1 := dist_triangle4 ((g ^ (m : ℤ)) • r t) ((g ^ (m : ℤ)) • ℓg (ag + (t - T)))
        (ℓg (ag + (t - T) + wg (m : ℤ))) (r (t + wg (m : ℤ)))
      have ha2 := dist_triangle4 (r (t + wg (m : ℤ))) (ℓh (ah + (t - T) + wg (m : ℤ)))
        (ℓh (ah + (t - T) + wh n)) ((h ^ n) • ℓh (ah + (t - T)))
      have ha3 := dist_triangle ((g ^ (m : ℤ)) • r t) (r (t + wg (m : ℤ)))
        ((h ^ n) • ℓh (ah + (t - T)))
      have ha4 := dist_triangle ((g ^ (m : ℤ)) • r t) ((h ^ n) • ℓh (ah + (t - T)))
        ((h ^ n) • r t)
      dsimp only [ε]; linarith
    rwa [mul_smul, ← dist_smul (g ^ (m : ℤ)), smul_inv_smul]
  let seqG : ℕ → G := fun k ↦ (g ^ ((M₀ + k : ℕ) : ℤ))⁻¹ * h ^ n_of (M₀ + k)
  obtain ⟨i, j, hij, _, heq⟩ := exists_lt_eq_of_ncard_le hfin hcard seqG fun k _ ↦
    ⟨hmem_stab (M₀ + k) (n_of (M₀ + k)) (by omega) (hn_of (M₀ + k)) T le_rfl,
      hmem_stab (M₀ + k) (n_of (M₀ + k)) (by omega) (hn_of (M₀ + k))
        (T + R + 20 * δ) (by linarith [hR, hδ.nonneg])⟩
  set m₁ : ℤ := ((M₀ + i : ℕ) : ℤ); set m₂ : ℤ := ((M₀ + j : ℕ) : ℤ)
  set n₁ : ℤ := n_of (M₀ + i); set n₂ : ℤ := n_of (M₀ + j)
  have hpow_eq : g ^ (m₂ - m₁) = h ^ (n₂ - n₁) := by
    have h1 : (g ^ m₁)⁻¹ * h ^ n₁ = (g ^ m₂)⁻¹ * h ^ n₂ := heq
    rw [zpow_sub, zpow_sub]
    calc g ^ m₂ * (g ^ m₁)⁻¹
        = g ^ m₂ * ((g ^ m₁)⁻¹ * h ^ n₁) * (h ^ n₁)⁻¹ := by group
      _ = g ^ m₂ * ((g ^ m₂)⁻¹ * h ^ n₂) * (h ^ n₁)⁻¹ := by rw [h1]
      _ = h ^ n₂ * (h ^ n₁)⁻¹ := by group
  have hm_ne : m₂ - m₁ ≠ 0 := by omega
  have hn_ne : n₂ - n₁ ≠ 0 := fun hn0 ↦ by
    rw [hn0, zpow_zero] at hpow_eq
    exact hg.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.mpr ⟨m₂ - m₁, hm_ne, hpow_eq⟩)
  exact ⟨m₂ - m₁, n₂ - n₁, hm_ne, hn_ne, hpow_eq⟩

/-- **Loxodromic Fixed-Point Dichotomy**: for an acylindrical isometric action on a Gromov
hyperbolic geodesic space, the boundary fixed-point sets $\mathrm{Fix}_\partial(g)$ and
$\mathrm{Fix}_\partial(h)$ of any two loxodromic elements are either disjoint or equal. -/
theorem IsAcylindrical.boundaryFixSet_disjoint_or_eq [IsAcylindrical G X] (o : X) {g h : G}
    (hg : IsLoxodromic X g) (hh : IsLoxodromic X h) :
    Disjoint (boundaryFixSet o g) (boundaryFixSet o h) ∨
      boundaryFixSet o g = boundaryFixSet o h := by
  by_cases hdisj : Disjoint (boundaryFixSet o g) (boundaryFixSet o h)
  · exact Or.inl hdisj
  · right
    rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨p, hpg, hph⟩ := hdisj
    obtain ⟨m, n, hm, hn, heq⟩ :=
      IsAcylindrical.exists_zpow_eq_of_mem_boundaryFixSet hg hh hpg hph
    rw [← boundaryFixSet_zpow_of_ne_zero hg o hm, ← boundaryFixSet_zpow_of_ne_zero hh o hn, heq]

end LineShiftAndPairStabilizers

/-! ### Pair Stabilizers and Virtual Cyclicity -/

section PairStabilizer

variable {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]

/-- Setwise stabilizer subgroup
$\mathrm{Stab}_G(\{p, q\}) = \{g \in G \mid g \cdot \{p, q\} = \{p, q\}\}$
of an unordered pair $\{p, q\} \subseteq \partial_\infty X$. -/
def pairStabilizer (G : Type*) [Group G] [MulAction G X] [IsIsometricSMul G X]
    (o : X) (p q : Metric.GromovBoundary o) : Subgroup G where
  carrier := {g : G | g • ({p, q} : Set (Metric.GromovBoundary o)) = {p, q}}
  mul_mem' {a b} ha hb := by
    change (a * b) • ({p, q} : Set (Metric.GromovBoundary o)) = {p, q}
    rw [mul_smul, hb, ha]
  one_mem' := one_smul _ _
  inv_mem' {a} ha := by
    change a⁻¹ • ({p, q} : Set (Metric.GromovBoundary o)) = {p, q}
    conv_lhs => rw [← ha]
    exact inv_smul_smul a _

/-- Definitional unfolding of `MulAction.pairStabilizer`. -/
theorem pairStabilizer_def (G : Type*) [Group G] [MulAction G X] [IsIsometricSMul G X]
    (o : X) (p q : Metric.GromovBoundary o) :
    (pairStabilizer G o p q : Set G) =
      {g : G | g • ({p, q} : Set (Metric.GromovBoundary o)) = {p, q}} := rfl

section

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- Membership characterization for `MulAction.pairStabilizer`. -/
@[simp, grind =]
theorem mem_pairStabilizer_iff {o : X} {p q : Metric.GromovBoundary o} {g : G} :
    g ∈ pairStabilizer G o p q ↔
      g • ({p, q} : Set (Metric.GromovBoundary o)) = {p, q} := Iff.rfl

/-- Coordinate-wise characterization of membership in `MulAction.pairStabilizer`. -/
theorem mem_pairStabilizer_iff_or {o : X} {p q : Metric.GromovBoundary o} {g : G} :
    g ∈ pairStabilizer G o p q ↔ (g • p = p ∧ g • q = q) ∨ (g • p = q ∧ g • q = p) := by
  rw [mem_pairStabilizer_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp : g • p = p ∨ g • p = q := by
      have hm : g • p ∈ ({p, q} : Set (Metric.GromovBoundary o)) :=
        h ▸ Set.smul_mem_smul_set (by simp)
      simpa using hm
    have hq : g • q = p ∨ g • q = q := by
      have hm : g • q ∈ ({p, q} : Set (Metric.GromovBoundary o)) :=
        h ▸ Set.smul_mem_smul_set (by simp)
      simpa using hm
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · have hpq : p = q := smul_left_cancel g (hp.trans hq.symm); subst hpq; exact Or.inl ⟨hp, hq⟩
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hq⟩
    · have hpq : p = q := smul_left_cancel g (hp.trans hq.symm); subst hpq; exact Or.inl ⟨hp, hq⟩
  · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩) <;>
      · ext x
        simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
        aesop

/-- Symmetry `pairStabilizer G o p q = pairStabilizer G o q p`. -/
theorem pairStabilizer_comm (o : X) (p q : Metric.GromovBoundary o) :
    pairStabilizer G o p q = pairStabilizer G o q p := by
  ext g; simp only [mem_pairStabilizer_iff, Set.pair_comm]

/-- On a diagonal pair `{p, p}`, `MulAction.pairStabilizer` reduces to `MulAction.stabilizer`. -/
@[simp]
theorem pairStabilizer_self (o : X) (p : Metric.GromovBoundary o) :
    pairStabilizer G o p p = MulAction.stabilizer G p := by
  ext g
  simp only [mem_pairStabilizer_iff_or, and_self, or_self, MulAction.mem_stabilizer_iff]

/-- Every loxodromic element $g$ lies in the pair stabilizer of its endpoints
$\{g^\infty, g^{-\infty}\}$. -/
theorem isLoxodromic_mem_pairStabilizer [TauCeti.IsGeodesicSpace X] {o : X} {g : G}
    (hg : IsLoxodromic X g) :
    g ∈ pairStabilizer G o (hg.posFix o) (hg.negFix o) :=
  mem_pairStabilizer_iff_or.mpr (Or.inl ⟨hg.smul_posFix o, hg.smul_negFix o⟩)

end

end PairStabilizer

section PairStabilizerClassification

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

/-- **Pair Stabilizer Classification**: for any acylindrical isometric action on a Gromov
hyperbolic geodesic space and any two distinct boundary points $p \neq q$, the setwise pair
stabilizer `MulAction.pairStabilizer G o p q` is either virtually cyclic (and contains a
loxodromic element) or finite. -/
theorem IsAcylindrical.pairStabilizer_virtuallyCyclic_or_finite [IsAcylindrical G X] {o : X}
    {p q : Metric.GromovBoundary o} (hpq : p ≠ q) :
    (Group.IsVirtuallyCyclic (pairStabilizer G o p q) ∧
        ∃ g : pairStabilizer G o p q, IsLoxodromic X g.val) ∨
      Finite (pairStabilizer G o p q) := by
  classical
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨C, hC, hshift⟩ := exists_lineShift (G := G) hδ
  obtain ⟨ℓ, hℓ, hℓp, hℓq⟩ := hδ.exists_quasiGeodesicLine_between hpq
  let H₀ : Subgroup (pairStabilizer G o p q) :=
    { carrier := {h : pairStabilizer G o p q | h.val • p = p ∧ h.val • q = q}
      mul_mem' := fun {a b} ha hb ↦
        ⟨by simp [mul_smul, ha.1, hb.1], by simp [mul_smul, ha.2, hb.2]⟩
      one_mem' := ⟨one_smul G p, one_smul G q⟩
      inv_mem' := fun {a} ha ↦
        ⟨inv_smul_eq_iff.mpr ha.1.symm, inv_smul_eq_iff.mpr ha.2.symm⟩ }
  have hcoset : ∀ x y : pairStabilizer G o p q, x ∉ H₀ → y ∉ H₀ → x⁻¹ * y ∈ H₀ := by
    intro x y hx hy
    rcases mem_pairStabilizer_iff_or.mp x.property with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact absurd ⟨hx1, hx2⟩ hx
    · rcases mem_pairStabilizer_iff_or.mp y.property with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact absurd ⟨hy1, hy2⟩ hy
      · change (x⁻¹ * y).val • p = p ∧ (x⁻¹ * y).val • q = q
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, mul_smul, hy1, hy2]
        exact ⟨inv_smul_eq_iff.mpr hx1.symm, inv_smul_eq_iff.mpr hx2.symm⟩
  have hcoset_set : ∀ (S : Set H₀), S.Finite →
      ((Subtype.val '' S : Set (pairStabilizer G o p q)) ∪
        if h : ∃ x₀ : pairStabilizer G o p q, x₀ ∉ H₀ then
          (fun b : H₀ ↦ h.choose * b.val) '' S
        else ∅).Finite := fun S hS ↦ by
    refine (hS.image Subtype.val).union ?_
    split_ifs <;> [exact hS.image _; exact Set.finite_empty]
  have hH₀_shift : ∀ h : H₀, ∃ s : ℝ, ∀ t : ℝ, dist (h.val.val • ℓ t) (ℓ (s + t)) ≤ C :=
    fun h ↦ hshift o ℓ hℓ h.val.val (by rw [hℓp]; exact h.property.1)
        (by rw [hℓq]; exact h.property.2)
  have hinj_H₀ : Function.Injective (fun b : H₀ ↦ b.val.val) :=
    fun _ _ hab ↦ Subtype.ext (Subtype.ext hab)
  by_cases hlox : ∃ g₀ : H₀, IsLoxodromic X g₀.val.val
  · left
    obtain ⟨g', hg'⟩ := hlox
    have hdir : ∃ g₀ : H₀, ∃ hg₀ : IsLoxodromic X g₀.val.val,
        hg₀.posFix o = p ∧ hg₀.negFix o = q := by
      have hp_fix : p ∈ boundaryFixSet o g'.val.val := g'.property.1
      have hq_fix : q ∈ boundaryFixSet o g'.val.val := g'.property.2
      rw [hg'.boundaryFixSet_eq_pair o] at hp_fix hq_fix
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_fix hq_fix
      rcases hp_fix with hgp | hgp <;> rcases hq_fix with hgq | hgq
      · exact absurd (hgp.trans hgq.symm) hpq
      · exact ⟨g', hg', hgp.symm, hgq.symm⟩
      · exact ⟨g'⁻¹, hg'.inv, (hg'.posFix_inv o).trans hgp.symm, (hg'.negFix_inv o).trans hgq.symm⟩
      · exact absurd (hgp.trans hgq.symm) hpq
    obtain ⟨g₀, hg₀, hg₀_pos, hg₀_neg⟩ := hdir
    refine ⟨?_, ⟨g₀.val, hg₀⟩⟩
    obtain ⟨w, Step, hStep, hw_dist, hw_step, hw_top, hw_bot⟩ :=
      exists_zpow_lineShift_of_isLoxodromic hδ hC hℓ hg₀
        (hg₀_pos.trans hℓp.symm) (hg₀_neg.trans hℓq.symm) (hshift o ℓ hℓ)
    set C_unif : ℝ := 2 * C + Step + 20 * δ
    have hC_unif : 0 ≤ C_unif := by dsimp only [C_unif]; linarith [hC, hStep, hδ.nonneg]
    obtain ⟨R, hR, _, hbound⟩ := IsAcylindrical.acylindrical (G := G) (X := X) C_unif hC_unif
    have hdist_xy : R ≤ dist (ℓ 0) (ℓ (R + 20 * δ)) := by
      have hlo := hℓ.le_dist 0 (R + 20 * δ)
      rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg (by linarith [hδ.nonneg])] at hlo
      linarith
    obtain ⟨hfin, _⟩ := hbound (ℓ 0) (ℓ (R + 20 * δ)) hdist_xy
    let S : Set H₀ := {b : H₀ | b.val.val ∈ coarseDoubleStabilizer G C_unif (ℓ 0) (ℓ (R + 20 * δ))}
    have hS_fin : S.Finite := hfin.preimage hinj_H₀.injOn
    have hH₀_cov : ∀ h : H₀, ∃ b ∈ S, ∃ m : ℤ, h = b * (g₀ ^ m) := fun h ↦ by
      obtain ⟨sh, hsh⟩ := hH₀_shift h⁻¹
      obtain ⟨m, hm⟩ := exists_int_shift_close hStep hw_step hw_top hw_bot sh
      let b : H₀ := h * (g₀ ^ m)
      have hb_line : ∀ t : ℝ, dist (b.val.val • ℓ t) (ℓ t) ≤ C_unif := fun t ↦ by
        have h1 : dist (h.val.val⁻¹ • ℓ t) (ℓ (sh + t)) ≤ C := hsh t
        have h2 : dist (ℓ (sh + t)) (ℓ (w m + t)) ≤ Step + 20 * δ := by
          have hd := hℓ.dist_le (sh + t) (w m + t)
          rw [show (sh + t) - (w m + t) = -(w m - sh) by ring, abs_neg, one_mul] at hd; linarith
        have h3 : dist ((g₀ ^ m).val.val • ℓ t) (ℓ (w m + t)) ≤ C := hw_dist m t
        have heq_dist : dist (b.val.val • ℓ t) (ℓ t) =
            dist ((g₀ ^ m).val.val • ℓ t) (h.val.val⁻¹ • ℓ t) := by
          have heq_b : b.val.val = h.val.val * (g₀ ^ m).val.val := rfl
          rw [heq_b, mul_smul, ← dist_smul h.val.val⁻¹ _ _, inv_smul_smul, dist_comm]
        rw [heq_dist]; dsimp only [C_unif]
        linarith [dist_triangle4 ((g₀ ^ m).val.val • ℓ t) (ℓ (w m + t)) (ℓ (sh + t))
          (h.val.val⁻¹ • ℓ t), dist_comm (ℓ (w m + t)) (ℓ (sh + t)),
          dist_comm (h.val.val⁻¹ • ℓ t) (ℓ (sh + t))]
      exact ⟨b, ⟨by simpa only [dist_comm] using hb_line 0,
          by simpa only [dist_comm] using hb_line (R + 20 * δ)⟩,
        -m, by simp only [b, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩
    let g₁ : pairStabilizer G o p q := g₀.val
    let F : Set (pairStabilizer G o p q) :=
      (Subtype.val '' S) ∪ if h : ∃ x₀ : pairStabilizer G o p q, x₀ ∉ H₀ then
        (fun b : H₀ ↦ h.choose * b.val) '' S else ∅
    have hquot_fin : Finite (pairStabilizer G o p q ⧸ Subgroup.zpowers g₁) := by
      have huniv : (Set.univ : Set (pairStabilizer G o p q ⧸ Subgroup.zpowers g₁)) ⊆
          QuotientGroup.mk '' F := fun q' _ ↦ by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q'
        by_cases hu : u ∈ H₀
        · obtain ⟨b, hbS, m, hm⟩ := hH₀_cov ⟨u, hu⟩
          have heq_u : u = b.val * g₁ ^ m := by
            simpa only [g₁, Subgroup.coe_mul, Subgroup.coe_zpow] using congrArg Subtype.val hm
          exact ⟨b.val, Or.inl ⟨b, hbS, rfl⟩, QuotientGroup.eq.mpr
            ⟨m, by simp only [heq_u, inv_mul_cancel_left]⟩⟩
        · have hex0 : ∃ x₀ : pairStabilizer G o p q, x₀ ∉ H₀ := ⟨u, hu⟩
          obtain ⟨b, hbS, m, hm⟩ :=
            hH₀_cov ⟨hex0.choose⁻¹ * u, hcoset hex0.choose u hex0.choose_spec hu⟩
          have heq_u : u = (hex0.choose * b.val) * g₁ ^ m := by
            have hmul : hex0.choose⁻¹ * u = b.val * g₁ ^ m := by
              simpa only [g₁, Subgroup.coe_mul, Subgroup.coe_zpow] using congrArg Subtype.val hm
            calc u = hex0.choose * (hex0.choose⁻¹ * u) := (mul_inv_cancel_left hex0.choose u).symm
              _ = hex0.choose * (b.val * g₁ ^ m) := by rw [hmul]
              _ = (hex0.choose * b.val) * g₁ ^ m := (mul_assoc _ _ _).symm
          exact ⟨hex0.choose * b.val,
            Or.inr (by simp only [hex0, ↓reduceDIte]; exact ⟨b, hbS, rfl⟩),
            QuotientGroup.eq.mpr ⟨m, by simp only [heq_u, inv_mul_cancel_left]⟩⟩
      exact Set.finite_univ_iff.mp (((hcoset_set S hS_fin).image QuotientGroup.mk).subset huniv)
    have hfi : (Subgroup.zpowers g₁).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact ⟨⟨Subgroup.zpowers g₁, inferInstance, hfi⟩⟩
  · right
    push Not at hlox
    set C_nonlox : ℝ := 6 * C + 84 * δ
    have hC_nonlox : 0 ≤ C_nonlox := by dsimp only [C_nonlox]; linarith [hC, hδ.nonneg]
    obtain ⟨R, hR, _, hbound⟩ := IsAcylindrical.acylindrical (G := G) (X := X) C_nonlox hC_nonlox
    have hdist_xy : R ≤ dist (ℓ 0) (ℓ (R + 20 * δ)) := by
      have hlo := hℓ.le_dist 0 (R + 20 * δ)
      rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg (by linarith [hδ.nonneg])] at hlo
      linarith
    obtain ⟨hfin, _⟩ := hbound (ℓ 0) (ℓ (R + 20 * δ)) hdist_xy
    have hH₀_fin : (Set.univ : Set H₀).Finite := by
      refine (hfin.preimage hinj_H₀.injOn).subset fun h _ ↦ ?_
      obtain ⟨s, hs⟩ := hH₀_shift h
      obtain ⟨s₂, hs₂⟩ := hH₀_shift (h ^ 2)
      have hbound_h := dist_smul_line_le_of_not_isLoxodromic hδ hℓ (hlox h) hs
        (by simpa only [Subgroup.coe_pow] using hs₂)
      exact ⟨by simpa only [dist_comm] using hbound_h 0,
        by simpa only [dist_comm] using hbound_h (R + 20 * δ)⟩
    have huniv : (Set.univ : Set (pairStabilizer G o p q)) ⊆
        (Subtype.val '' (Set.univ : Set H₀)) ∪
          if h : ∃ x₀ : pairStabilizer G o p q, x₀ ∉ H₀ then
            (fun b : H₀ ↦ h.choose * b.val) '' (Set.univ : Set H₀) else ∅ := fun u _ ↦ by
      by_cases hu : u ∈ H₀
      · exact Or.inl ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩
      · have hex0 : ∃ x₀ : pairStabilizer G o p q, x₀ ∉ H₀ := ⟨u, hu⟩
        refine Or.inr ?_
        simp only [hex0, ↓reduceDIte]
        exact ⟨⟨hex0.choose⁻¹ * u, hcoset hex0.choose u hex0.choose_spec hu⟩,
          Set.mem_univ _, mul_inv_cancel_left _ _⟩
    exact Set.finite_univ_iff.mp ((hcoset_set Set.univ hH₀_fin).subset huniv)

end PairStabilizerClassification

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

open scoped IntTranslationReal

/-- Positive witness for `MulAction.pairStabilizer`: under integer translations of
$\mathrm{Multiplicative}(\mathbb{Z})$ on $\mathbb{R}$, every element stabilizes the endpoint
pair of $\mathrm{ofAdd}(1)$, so the pair stabilizer is the entire infinite virtually cyclic
group and contains a loxodromic element. -/
theorem pairStabilizer_int_real_eq_top :
    pairStabilizer (Multiplicative ℤ) (0 : ℝ)
      (isLoxodromic_ofAdd_one_real.posFix 0)
      (isLoxodromic_ofAdd_one_real.negFix 0) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = Multiplicative.ofAdd (1 : ℤ) ^ k :=
    ⟨Multiplicative.toAdd g, by rw [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]⟩
  rw [hk]
  exact mem_pairStabilizer_iff_or.mpr (Or.inl
    ⟨boundaryFixSet_subset_boundaryFixSet_zpow 0 _ k
       (isLoxodromic_ofAdd_one_real.smul_posFix 0),
     boundaryFixSet_subset_boundaryFixSet_zpow 0 _ k
       (isLoxodromic_ofAdd_one_real.smul_negFix 0)⟩)

/-- Negative / second-branch witness for `pairStabilizer_virtuallyCyclic_or_finite`:
any finite group acting isometrically on a Gromov hyperbolic space has finite pair stabilizers
containing no loxodromic elements. -/
theorem finite_pairStabilizer_of_finite {G X : Type*} [Group G] [Finite G]
    [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]
    (o : X) (p q : Metric.GromovBoundary o) :
    Finite (pairStabilizer G o p q) ∧
      ¬ ∃ g : pairStabilizer G o p q, IsLoxodromic X g.val :=
  ⟨Subtype.finite, fun ⟨⟨g, _⟩, hg⟩ ↦ hg.not_isOfFinOrder (isOfFinOrder_of_finite g)⟩

/-- Explicit non-vacuous second-branch witness on $\mathbb{R}$: under the trivial isometric action
of the nontrivial finite group `Equiv.Perm (Fin 2)` on $\mathbb{R}$, there exist distinct boundary
points $p \neq q$ whose pair stabilizer is finite and contains no loxodromic element. -/
theorem exists_dist_pair_finite_pairStabilizer_real :
    ∃ (G : Type) (_ : Group G) (_ : MulAction G ℝ) (_ : IsIsometricSMul G ℝ)
      (p q : Metric.GromovBoundary (0 : ℝ)), p ≠ q ∧
      Finite (pairStabilizer G (0 : ℝ) p q) ∧
      ¬ ∃ g : pairStabilizer G (0 : ℝ) p q, IsLoxodromic ℝ g.val := by
  let instMA : MulAction (Equiv.Perm (Fin 2)) ℝ :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let instIso : IsIsometricSMul (Equiv.Perm (Fin 2)) ℝ :=
    { isometry_smul := fun _ ↦ Isometry.of_dist_eq fun _ _ ↦ rfl }
  obtain ⟨p, q, hpq⟩ := Metric.nontrivial_gromovBoundary_real.exists_pair_ne
  exact ⟨Equiv.Perm (Fin 2), inferInstance, instMA, instIso, p, q, hpq,
    @finite_pairStabilizer_of_finite (Equiv.Perm (Fin 2)) ℝ _ _ _ instMA instIso _ (0 : ℝ) p q⟩

end Witnesses

end MulAction

end
