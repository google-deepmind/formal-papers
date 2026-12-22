module

public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.Topology.MetricSpace.GromovBoundary.IdealTriangle
public import Mathlib.Topology.DiscreteSubset

import Mathlib.Topology.LocallyFinite

/-!
# Acylindrical Actions on Gromov Boundaries, Quasi-Fixing Rays, and Bounded Elliptic Order

This module develops ray-level coarse geometry for isometric and acylindrical group actions on
arbitrary (possibly non-proper) Gromov $\delta$-hyperbolic geodesic spaces:

- Quasi-fixing along rays: if an isometry $g$ fixes $p \in \partial_\infty X$ and moves $x \in X$
  by at most $K$, then $g$ moves every point of any $(\lambda, c)$-quasi-geodesic ray from $x$ to
  $p$ by at most $M(\delta, \lambda, c, K)$.
- Local finiteness of boundary fixed-point sets: for an acylindrical action $G \curvearrowright X$
  and any subset $B \subseteq G$ with bounded orbit $B \cdot x$, there is a uniform
  $N \in \mathbb{N}$ such that every $p \in \partial_\infty X$ has an open neighborhood meeting at
  most $N$ sets $\mathrm{Fix}_\partial(b)$ ($b \in B$); consequently the family is locally finite,
  and if each $\mathrm{Fix}_\partial(b)$ is discrete then so is
  $\bigcup_{b \in B} \mathrm{Fix}_\partial(b)$.
- Almost-circumcenters and bounded elliptic order: any nonempty bounded set in a
  $\delta$-hyperbolic geodesic space admits $(4\delta + \varepsilon)$-quasi-fixed points for every
  isometry preserving it, yielding a uniform finite bound $N \ge 1$ on the cardinality of
  bounded-orbit subgroups fixing a boundary point and on the order of elliptic elements fixing a
  boundary point.

## Main declarations

- `MulAction.isQuasiGeodesicRay_smul`, `MulAction.limit_smul_ray`:
  isometric group actions preserve quasi-geodesic rays and act equivariantly on their boundary
  limits.
- `Metric.IsGromovHyperbolicWith.dist_smul_le_of_mem_ray`,
  `Metric.IsGromovHyperbolic.exists_dist_smul_le_of_mem_ray`:
  uniform displacement bound along a $(\lambda, c)$-quasi-geodesic ray toward a boundary fixed
  point.
- `MulAction.IsAcylindrical.exists_nhds_ncard_boundaryFixSet_inter_le_of_dist_le`,
  `MulAction.IsAcylindrical.exists_nhds_ncard_boundaryFixSet_inter_le`,
  `MulAction.IsAcylindrical.finite_boundaryFixSet_inter_nhds`,
  `MulAction.IsAcylindrical.locallyFinite_boundaryFixSet`,
  `MulAction.IsAcylindrical.discrete_iUnion_boundaryFixSet`:
  uniform local-intersection finiteness, local finiteness, and discreteness of unions of boundary
  fixed-point sets for subsets $B \subseteq G$ with bounded orbit.
- `Metric.IsGromovHyperbolicWith.exists_dist_smul_le_of_isBounded_invariant`,
  `Metric.IsGromovHyperbolicWith.exists_dist_smul_le_of_isBounded_orbit`,
  `MulAction.IsAcylindrical.exists_ncard_le_of_isBounded_orbit`,
  `MulAction.IsAcylindrical.exists_orderOf_le_of_isBounded_orbit`:
  almost-circumcenter displacement bounds for bounded invariant sets and bounded-orbit subgroups,
  and uniform finiteness / bounded order of elliptic elements with nonempty boundary fixed set.
-/

public section

open Filter Set Topology
open TauCeti.IsGeodesicSpace (exists_isGeodesicSegment)
open scoped Pointwise

namespace MulAction

/-! ### 1. Isometric Actions on Quasi-Geodesic Rays and Quasi-Fixing Along Rays -/

section QuasiFixingRay

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]

/-- Translating a $(\lambda, c)$-quasi-geodesic ray by an isometry $g \in G$ yields a
$(\lambda, c)$-quasi-geodesic ray. -/
theorem isQuasiGeodesicRay_smul (g : G) {lam c : ℝ} {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicRay lam c ℓ) :
    Metric.IsQuasiGeodesicRay lam c (fun t ↦ g • ℓ t) :=
  Metric.isQuasiGeodesicRay_iff.mpr ⟨hℓ.one_le, hℓ.nonneg, fun _ hs _ ht ↦
    ⟨by rw [dist_smul]; exact hℓ.le_dist hs ht, by rw [dist_smul]; exact hℓ.dist_le hs ht⟩⟩

private lemma isQuasiGeodesic_unitSpeed_of_geodesicSegment {x y : X} {σ : ℝ → X}
    (hσ : TauCeti.IsGeodesicSegment σ x y) (hpos : 0 < dist x y) :
    Metric.IsQuasiGeodesic 1 0 (fun u ↦ σ (u / dist x y)) 0 (dist x y) := by
  refine Metric.isQuasiGeodesic_iff.mpr ⟨hpos.le, le_rfl, le_rfl, fun s hs t ht ↦ ?_⟩
  have hs' : s / dist x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
  have ht' : t / dist x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩
  have hdeq : dist (σ (s / dist x y)) (σ (t / dist x y)) = |s - t| := by
    rw [hσ.dist_eq (s / dist x y) hs' (t / dist x y) ht', ← sub_div, abs_div, abs_of_pos hpos,
      div_mul_cancel₀ _ hpos.ne']
  rw [hdeq, inv_one, one_mul, sub_zero, add_zero]
  exact ⟨le_rfl, le_rfl⟩

variable [TauCeti.IsGeodesicSpace X]

private lemma dist_smul_ray_le_of_close {lam c K D μ : ℝ} {x : X} {g : G} {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicRay lam c ℓ) (hℓ0 : ℓ 0 = x) (hgx : dist x (g • x) ≤ K)
    (hmorse : ∀ (a b : ℝ) (q σ : ℝ → X), Metric.IsQuasiGeodesic lam c q a b →
      TauCeti.IsGeodesicSegment σ (q a) (q b) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (σ t) (q s) ≤ μ) ∧
      (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (σ t) ≤ μ))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hclose : dist (g • ℓ t) (ℓ s) ≤ D) :
    dist (ℓ t) (g • ℓ t) ≤ K + 2 * D + 2 * μ := by
  have hgt_gx : dist (g • x) (g • ℓ t) = dist x (ℓ t) := dist_smul g x (ℓ t)
  have hdist_ts : dist (ℓ t) (ℓ s) ≤ K + D + 2 * μ := by
    rcases le_total t s with hts | hst
    · obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment x (ℓ s)
      obtain ⟨u, hu, hdu⟩ := (hmorse 0 s ℓ σ (hℓ.isQuasiGeodesic le_rfl hs)
        (hℓ0.symm ▸ hσ)).2 t ⟨ht, hts⟩
      have hsum : dist x (σ u) + dist (σ u) (ℓ s) = dist x (ℓ s) := by
        rw [hσ.dist_source_apply hu, hσ.dist_apply_target hu]; ring
      have h1 := dist_triangle x (σ u) (ℓ t)
      have h2 := dist_triangle (ℓ t) (σ u) (ℓ s)
      rw [dist_comm (σ u) (ℓ t)] at h1
      have h3 := dist_triangle4 x (g • x) (g • ℓ t) (ℓ s)
      linarith
    · obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment x (ℓ t)
      obtain ⟨u, hu, hdu⟩ := (hmorse 0 t ℓ σ (hℓ.isQuasiGeodesic le_rfl ht)
        (hℓ0.symm ▸ hσ)).2 s ⟨hs, hst⟩
      have hsum : dist x (σ u) + dist (σ u) (ℓ t) = dist x (ℓ t) := by
        rw [hσ.dist_source_apply hu, hσ.dist_apply_target hu]; ring
      have h1 := dist_triangle x (σ u) (ℓ s)
      have h2 := dist_triangle (ℓ s) (σ u) (ℓ t)
      rw [dist_comm (σ u) (ℓ s)] at h1
      have h3 := dist_triangle4 (g • x) x (ℓ s) (g • ℓ t)
      rw [dist_comm (g • x) x, dist_comm (ℓ s) (g • ℓ t)] at h3
      rw [dist_comm (ℓ s) (ℓ t)] at h2
      linarith
  have htri := dist_triangle (ℓ t) (ℓ s) (g • ℓ t)
  rw [dist_comm (ℓ s) (g • ℓ t)] at htri
  linarith

variable [Metric.IsGromovHyperbolic X]

/-- The Gromov boundary limit of a translated quasi-geodesic ray $t \mapsto g \cdot \ell(t)$ is
$g \cdot \ell(\infty)$. -/
theorem limit_smul_ray (o : X) (g : G) {lam c : ℝ} {ℓ : ℝ → X}
    (hℓ : Metric.IsQuasiGeodesicRay lam c ℓ) :
    (isQuasiGeodesicRay_smul g hℓ).limit o = g • hℓ.limit o := by
  rw [Metric.IsQuasiGeodesicRay.limit_def, Metric.IsQuasiGeodesicRay.limit_def,
    smul_gromovBoundary_mk]

/-- **Quasi-Fixing Along Rays**: in a $\delta$-hyperbolic geodesic space, for any $\lambda \ge 1$,
$c \ge 0$, and $K \ge 0$, there exists $M \ge 0$ depending only on $\delta, \lambda, c, K$ such that
whenever $g \in G$ moves $x \in X$ by at most $K$ and fixes $p \in \partial_\infty X$, every
$(\lambda, c)$-quasi-geodesic ray $\ell$ from $x$ to $p$ satisfies
$\mathrm{dist}(\ell(t), g \cdot \ell(t)) \le M$ for all $t \ge 0$. -/
theorem _root_.Metric.IsGromovHyperbolicWith.dist_smul_le_of_mem_ray
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    {lam c K : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    ∃ M ≥ 0, ∀ (o x : X) (g : G), dist x (g • x) ≤ K →
      ∀ (p : Metric.GromovBoundary o), p ∈ boundaryFixSet o g →
      ∀ (ℓ : ℝ → X) (hℓ : Metric.IsQuasiGeodesicRay lam c ℓ),
        ℓ 0 = x → hℓ.limit o = p → ∀ t ≥ 0, dist (ℓ t) (g • ℓ t) ≤ M := by
  obtain ⟨δ', hδ', hslim⟩ := hδ.isSlim_idealQuasiGeodesicTriangle_oneIdeal hlam hc
  obtain ⟨μ, hμ, hmorse⟩ := hδ.morse_stability_continuous hlam hc
  obtain ⟨μ_ray, hμ_ray, hray_morse⟩ := hδ.morse_stability_ray hlam hc
  let D : ℝ := max δ' μ_ray
  have hD : 0 ≤ D := le_trans hδ' (le_max_left _ _)
  let M : ℝ := max (3 * K + 2 * D) (K + 2 * D + 2 * μ)
  have hM : 0 ≤ M := le_trans (by linarith) (le_max_left _ _)
  refine ⟨M, hM, fun o x g hgx p hp ℓ hℓ hℓ0 hℓ_lim t ht ↦ ?_⟩
  have hgp : g • p = p := mem_boundaryFixSet_iff.mp hp
  have hgl : Metric.IsQuasiGeodesicRay lam c (fun s ↦ g • ℓ s) := isQuasiGeodesicRay_smul g hℓ
  have hgl_lim : hgl.limit o = p := by rw [limit_smul_ray o g hℓ, hℓ_lim, hgp]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := g • x)) with hd0 | hd_pos
  · have hdist0 : dist x (g • x) = 0 := hd0.symm
    let ℓ' : ℝ → X := fun s ↦ if s = 0 then x else g • ℓ s
    have hℓ'_dist : ∀ s : ℝ, dist (ℓ' s) (g • ℓ s) = 0 := fun s ↦ by
      by_cases hs0 : s = 0
      · subst hs0; simp [ℓ', hℓ0, hdist0]
      · simp [ℓ', hs0]
    have hℓ'_pair : ∀ u v : ℝ, dist (ℓ' u) (ℓ' v) = dist (g • ℓ u) (g • ℓ v) := fun u v ↦ by
      have h1 := dist_triangle4 (ℓ' u) (g • ℓ u) (g • ℓ v) (ℓ' v)
      have h2 := dist_triangle4 (g • ℓ u) (ℓ' u) (ℓ' v) (g • ℓ v)
      rw [hℓ'_dist u, dist_comm (g • ℓ v) (ℓ' v), hℓ'_dist v] at h1
      rw [dist_comm (g • ℓ u) (ℓ' u), hℓ'_dist u, hℓ'_dist v] at h2
      linarith
    have hℓ'_ray : Metric.IsQuasiGeodesicRay lam c ℓ' :=
      Metric.isQuasiGeodesicRay_iff.mpr ⟨hlam, hc, fun u hu v hv ↦ by
        rw [hℓ'_pair u v]; exact ⟨hgl.le_dist hu hv, hgl.dist_le hu hv⟩⟩
    have hℓ'_lim : hℓ'_ray.limit o = p := by
      rw [← hgl_lim, Metric.IsQuasiGeodesicRay.limit_def, Metric.IsQuasiGeodesicRay.limit_def,
        Metric.GromovBoundary.mk_eq_mk_iff]
      intro R
      obtain ⟨N, hN⟩ := (hgl.isGromovSeq o) R
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := Metric.gromovProduct_sub_le_dist o (g • ℓ (m : ℝ)) (ℓ' (m : ℝ)) (g • ℓ (n : ℝ))
      rw [dist_comm (g • ℓ (m : ℝ)) (ℓ' (m : ℝ)), hℓ'_dist (m : ℝ)] at h1
      linarith [hN m hm n hn]
    obtain ⟨_, hback⟩ :=
      hray_morse o ℓ ℓ' hℓ hℓ'_ray (by simp [ℓ', hℓ0]) (hℓ_lim.trans hℓ'_lim.symm)
    obtain ⟨s, hs, hds⟩ := hback t ht
    have hclose : dist (g • ℓ t) (ℓ s) ≤ D := by
      have htri := dist_triangle (g • ℓ t) (ℓ' t) (ℓ s)
      rw [dist_comm (g • ℓ t) (ℓ' t), hℓ'_dist t] at htri
      exact (by linarith : dist (g • ℓ t) (ℓ s) ≤ μ_ray).trans (le_max_right _ _)
    exact (dist_smul_ray_le_of_close hℓ hℓ0 hgx hmorse ht hs hclose).trans (le_max_right _ _)
  · obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment x (g • x)
    let γ : ℝ → X := fun u ↦ σ (u / dist x (g • x))
    have hγ : Metric.IsQuasiGeodesic lam c γ 0 (dist x (g • x)) :=
      (isQuasiGeodesic_unitSpeed_of_geodesicSegment hσ hd_pos).mono hlam hc
    have hγ0 : γ 0 = x := by simp [γ, hσ.source]
    have hγ1 : γ (dist x (g • x)) = g • x := by simp [γ, div_self hd_pos.ne', hσ.target]
    obtain ⟨_, _, hside⟩ := hslim o x (g • x) p γ ℓ (fun s ↦ g • ℓ s) 0 (dist x (g • x))
      hγ hγ0 hγ1 hℓ hℓ0 hℓ_lim hgl (by simp [hℓ0]) hgl_lim
    obtain ⟨q, ⟨u, hu, rfl⟩ | ⟨s, hs, rfl⟩, hq⟩ := hside t ht
    · have hu' : u / dist x (g • x) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu.1 hd_pos.le, (div_le_one hd_pos).mpr hu.2⟩
      have hxu : dist x (γ u) ≤ K := by
        dsimp only [γ]
        rw [hσ.dist_source_apply hu', div_mul_cancel₀ _ hd_pos.ne']
        exact hu.2.trans hgx
      have hxgt : dist x (g • ℓ t) ≤ K + D := by
        have htri := dist_triangle x (γ u) (g • ℓ t)
        rw [dist_comm (γ u) (g • ℓ t)] at htri
        linarith [le_max_left δ' μ_ray]
      have hxt : dist x (ℓ t) ≤ 2 * K + D := by
        have h1 : dist (g • x) (g • ℓ t) = dist x (ℓ t) := dist_smul g x (ℓ t)
        have htri := dist_triangle (g • x) x (g • ℓ t)
        rw [dist_comm (g • x) x] at htri
        linarith
      have hfin := dist_triangle (ℓ t) x (g • ℓ t)
      rw [dist_comm (ℓ t) x] at hfin
      exact (by linarith : dist (ℓ t) (g • ℓ t) ≤ 3 * K + 2 * D).trans (le_max_left _ _)
    · have hclose : dist (g • ℓ t) (ℓ s) ≤ D := hq.trans (le_max_left _ _)
      exact (dist_smul_ray_le_of_close hℓ hℓ0 hgx hmorse ht hs hclose).trans (le_max_right _ _)

/-- **Quasi-Fixing Along Rays (hyperbolic-class form)**: in any Gromov hyperbolic geodesic space,
for any $\lambda \ge 1$, $c \ge 0$, and $K \ge 0$, there exists $M \ge 0$ such that any isometry
$g \in G$ moving $x \in X$ by at most $K$ and fixing $p \in \partial_\infty X$ moves every point of
any $(\lambda, c)$-quasi-geodesic ray from $x$ to $p$ by at most $M$. -/
theorem _root_.Metric.IsGromovHyperbolic.exists_dist_smul_le_of_mem_ray
    {lam c K : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) (hK : 0 ≤ K) :
    ∃ M ≥ 0, ∀ (o x : X) (g : G), dist x (g • x) ≤ K →
      ∀ (p : Metric.GromovBoundary o), p ∈ boundaryFixSet o g →
      ∀ (ℓ : ℝ → X) (hℓ : Metric.IsQuasiGeodesicRay lam c ℓ),
        ℓ 0 = x → hℓ.limit o = p → ∀ t ≥ 0, dist (ℓ t) (g • ℓ t) ≤ M :=
  let ⟨_, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  hδ.dist_smul_le_of_mem_ray hlam hc hK

end QuasiFixingRay

/-! ### 2. Local Finiteness and Discreteness of Boundary Fixed-Point Sets -/

section LocalFiniteness

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

/-- **Uniform Local-Intersection Bound for Boundary Fixed Sets**: for an acylindrical isometric
action on a Gromov hyperbolic geodesic space and any displacement bound $K \ge 0$, there exists
$N \in \mathbb{N}$ (depending only on $K$ and the action) such that for any basepoint $o \in X$,
reference point $x \in X$, subset $B \subseteq G$ moving $x$ by at most $K$, and boundary point
$p \in \partial_\infty X$, some open neighborhood $U$ of $p$ meets $\mathrm{Fix}_\partial(b)$ for
at most $N$ elements $b \in B$. -/
theorem IsAcylindrical.exists_nhds_ncard_boundaryFixSet_inter_le_of_dist_le [IsAcylindrical G X]
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ N : ℕ, ∀ (o x : X) (B : Set G), (∀ b ∈ B, dist x (b • x) ≤ K) →
      ∀ p : Metric.GromovBoundary o,
        ∃ U : Set (Metric.GromovBoundary o), IsOpen U ∧ p ∈ U ∧
          {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty}.Finite ∧
          {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty}.ncard ≤ N := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hc20 : 0 ≤ 20 * δ := by linarith [hδ.nonneg]
  obtain ⟨M, hM, hray⟩ := hδ.dist_smul_le_of_mem_ray (G := G) le_rfl hc20 hK
  obtain ⟨C, hC, hclose⟩ := hδ.exists_nhds_ray_initial_close
  let ε : ℝ := max K (M + 2 * C)
  have hε : 0 ≤ ε := le_trans hK (le_max_left _ _)
  obtain ⟨R, hR, N, hacyl⟩ := IsAcylindrical.acylindrical (G := G) (X := X) ε hε
  refine ⟨N, fun o x B hB p ↦ ?_⟩
  obtain ⟨ℓ, hℓ, hℓ0, hℓ_lim⟩ := hδ.exists_quasiGeodesicRay_to x p
  let t₀ : ℝ := R + 20 * δ
  have ht₀ : 0 ≤ t₀ := by linarith [hδ.nonneg]
  have hdist_lo : R ≤ dist x (ℓ t₀) := by
    have h := hℓ.le_dist le_rfl ht₀
    rw [hℓ0, zero_sub, abs_neg, abs_of_nonneg ht₀, inv_one, one_mul] at h
    dsimp only [t₀] at h; linarith
  let R' : ℝ := R + 20 * δ
  have hdist_hi : dist x (ℓ t₀) ≤ 2 * R' := by
    have h := hℓ.dist_le le_rfl ht₀
    rw [hℓ0, zero_sub, abs_neg, abs_of_nonneg ht₀, one_mul] at h
    dsimp only [t₀, R'] at h ⊢; linarith
  obtain ⟨U, hU_open, hpU, hU_close⟩ := hclose o x p R' ℓ hℓ hℓ0 hℓ_lim
  have hsub : {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty} ⊆
      coarseDoubleStabilizer G ε x (ℓ t₀) := by
    rintro b ⟨hbB, q, hqb, hqU⟩
    obtain ⟨ℓ', hℓ', hℓ'0, hℓ'_lim⟩ := hδ.exists_quasiGeodesicRay_to x q
    obtain ⟨s, hs, hds, _⟩ := hU_close q hqU ℓ' hℓ' hℓ'0 hℓ'_lim t₀ ht₀ hdist_hi
    have hmove : dist (ℓ' s) (b • ℓ' s) ≤ M := hray o x b (hB b hbB) q hqb ℓ' hℓ' hℓ'0 hℓ'_lim s hs
    have htri := dist_triangle4 (ℓ t₀) (ℓ' s) (b • ℓ' s) (b • ℓ t₀)
    have hiso : dist (b • ℓ' s) (b • ℓ t₀) = dist (ℓ t₀) (ℓ' s) := by
      rw [dist_smul, dist_comm]
    refine mem_coarseDoubleStabilizer_iff.mpr ⟨(hB b hbB).trans (le_max_left _ _), ?_⟩
    exact (by linarith : dist (ℓ t₀) (b • ℓ t₀) ≤ M + 2 * C).trans (le_max_right _ _)
  obtain ⟨hfin, hcard⟩ := hacyl x (ℓ t₀) hdist_lo
  exact ⟨U, hU_open, hpU, hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hcard⟩

/-- **Bounded-Orbit Local-Intersection Bound**: for an acylindrical isometric action on a Gromov
hyperbolic geodesic space and any subset $B \subseteq G$ with bounded orbit $B \cdot x$, there
exists $N \in \mathbb{N}$ such that every $p \in \partial_\infty X$ has an open neighborhood $U$
with $\{b \in B \mid \mathrm{Fix}_\partial(b) \cap U \neq \emptyset\}$ finite of cardinality at
most $N$. -/
theorem IsAcylindrical.exists_nhds_ncard_boundaryFixSet_inter_le [IsAcylindrical G X]
    (o x : X) {B : Set G} (hB : Bornology.IsBounded ((fun b : G ↦ b • x) '' B)) :
    ∃ N : ℕ, ∀ p : Metric.GromovBoundary o,
      ∃ U : Set (Metric.GromovBoundary o), IsOpen U ∧ p ∈ U ∧
        {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty}.Finite ∧
        {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty}.ncard ≤ N := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall x
  let K : ℝ := max r 0
  have hBK : ∀ b ∈ B, dist x (b • x) ≤ K := fun b hb ↦ by
    have hmem : b • x ∈ Metric.closedBall x r := hr ⟨b, hb, rfl⟩
    rw [Metric.mem_closedBall, dist_comm] at hmem
    exact hmem.trans (le_max_left _ _)
  obtain ⟨N, hN⟩ :=
    IsAcylindrical.exists_nhds_ncard_boundaryFixSet_inter_le_of_dist_le (G := G) (X := X)
      (le_max_right r 0)
  exact ⟨N, hN o x B hBK⟩

/-- Pointwise neighborhood finiteness: under an acylindrical isometric action on a Gromov
hyperbolic geodesic space, for any $B \subseteq G$ with bounded orbit $B \cdot x$ and any
$p \in \partial_\infty X$, some open neighborhood $U$ of $p$ meets $\mathrm{Fix}_\partial(b)$ for
only finitely many $b \in B$. -/
theorem IsAcylindrical.finite_boundaryFixSet_inter_nhds [IsAcylindrical G X]
    (o x : X) {B : Set G} (hB : Bornology.IsBounded ((fun b : G ↦ b • x) '' B))
    (p : Metric.GromovBoundary o) :
    ∃ U : Set (Metric.GromovBoundary o), IsOpen U ∧ p ∈ U ∧
      {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty}.Finite := by
  obtain ⟨_, hN⟩ := IsAcylindrical.exists_nhds_ncard_boundaryFixSet_inter_le o x hB
  obtain ⟨U, hUo, hpU, hfin, _⟩ := hN p
  exact ⟨U, hUo, hpU, hfin⟩

/-- Under an acylindrical isometric action on a Gromov hyperbolic geodesic space, if $B \subseteq G$
has bounded orbit $B \cdot x$, then the family $\{\mathrm{Fix}_\partial(b)\}_{b \in B}$ is locally
finite in $\partial_\infty X$. -/
theorem IsAcylindrical.locallyFinite_boundaryFixSet [IsAcylindrical G X]
    (o x : X) {B : Set G} (hB : Bornology.IsBounded ((fun b : G ↦ b • x) '' B)) :
    LocallyFinite (fun b : B ↦ boundaryFixSet o b.val) := fun p ↦ by
  obtain ⟨U, hUo, hpU, hfin⟩ := IsAcylindrical.finite_boundaryFixSet_inter_nhds o x hB p
  refine ⟨U, hUo.mem_nhds hpU, ?_⟩
  have himg : Subtype.val '' {b : B | (boundaryFixSet o b.val ∩ U).Nonempty} ⊆
      {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty} := by
    rintro _ ⟨⟨b, hb⟩, hne, rfl⟩; exact ⟨hb, hne⟩
  exact (hfin.subset himg).of_finite_image Subtype.val_injective.injOn

/-- **Discrete Union of Boundary Fixed Sets**: under an acylindrical isometric action on a Gromov
hyperbolic geodesic space, if $B \subseteq G$ has bounded orbit $B \cdot x$ and
$\mathrm{Fix}_\partial(b)$ is discrete for every $b \in B$, then
$\bigcup_{b \in B} \mathrm{Fix}_\partial(b)$ is discrete in $\partial_\infty X$. -/
theorem IsAcylindrical.discrete_iUnion_boundaryFixSet [IsAcylindrical G X]
    (o x : X) {B : Set G} (hB : Bornology.IsBounded ((fun b : G ↦ b • x) '' B))
    (hdisc : ∀ b ∈ B, IsDiscrete (boundaryFixSet o b)) :
    IsDiscrete (⋃ b ∈ B, boundaryFixSet o b) := by
  classical
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  obtain ⟨U, hUo, hpU, hfin⟩ := IsAcylindrical.finite_boundaryFixSet_inter_nhds o x hB p
  let F : Set G := {b ∈ B | (boundaryFixSet o b ∩ U).Nonempty}
  have hchoose : ∀ b : G, b ∈ F →
      ∃ V : Set (Metric.GromovBoundary o), IsOpen V ∧ p ∈ V ∧
        V ∩ boundaryFixSet o b ⊆ {p} := fun b hbF ↦ by
    by_cases hpb : p ∈ boundaryFixSet o b
    · obtain ⟨V, hVo, hVp⟩ := (isDiscrete_iff_forall_mem_exists_isOpen.mp (hdisc b hbF.1)) p hpb
      have hpV : p ∈ V := (hVp.symm ▸ mem_singleton p).1
      exact ⟨V, hVo, hpV, hVp.subset⟩
    · refine ⟨(boundaryFixSet o b)ᶜ, (isClosed_boundaryFixSet o b).isOpen_compl, hpb, ?_⟩
      simp
  choose V hV using fun b : F ↦ hchoose b.val b.property
  refine ⟨U ∩ ⋂ b : F, V b, ?_, ?_⟩
  · have : Finite F := hfin.to_subtype
    exact hUo.inter (isOpen_iInter_of_finite fun b ↦ (hV b).1)
  · ext q
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hqU, hqV⟩, b, hbB, hqb⟩
      have hbF : b ∈ F := ⟨hbB, q, hqb, hqU⟩
      exact (hV ⟨b, hbF⟩).2.2 ⟨hqV ⟨b, hbF⟩, hqb⟩
    · rintro rfl
      exact ⟨⟨hpU, fun b ↦ (hV b).2.1⟩, mem_iUnion₂.mp hp⟩

end LocalFiniteness

/-! ### 3. Almost-Circumcenters and Uniform Bounded Order of Elliptic Elements -/

section AlmostCircumcenterAndEllipticOrder

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
  [MulAction G X] [IsIsometricSMul G X]

/-- **Almost-Circumcenter Lemma in $\delta$-Hyperbolic Geodesic Spaces**: for any nonempty bounded
subset $S \subseteq X$ and any $\varepsilon > 0$, there exists $y \in X$ such that every isometry
$g \in G$ preserving $S$ ($g \cdot S = S$) satisfies $\mathrm{dist}(y, g \cdot y) \le 4\delta +
\varepsilon$. -/
theorem _root_.Metric.IsGromovHyperbolicWith.exists_dist_smul_le_of_isBounded_invariant
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) {S : Set X} (hSne : S.Nonempty)
    (hSbd : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X, ∀ g : G, g • S = S → dist y (g • y) ≤ 4 * δ + ε := by
  let r : X → ℝ := fun z ↦ sSup (dist z '' S)
  have hbdd : ∀ z : X, BddAbove (dist z '' S) := fun z ↦ by
    obtain ⟨C, hC⟩ := hSbd.subset_closedBall z
    refine ⟨C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hC hs)
  have hr_nn : ∀ z : X, 0 ≤ r z := fun z ↦ by
    obtain ⟨s₀, hs₀⟩ := hSne
    exact dist_nonneg.trans (le_csSup (hbdd z) ⟨s₀, hs₀, rfl⟩)
  have hr_smul : ∀ (g : G) (z : X), g • S = S → r (g • z) = r z := fun g z hgS ↦ by
    dsimp only [r]
    congr 1
    conv_lhs => rw [← hgS]
    change dist (g • z) '' ((g • ·) '' S) = dist z '' S
    rw [image_image]
    simp only [dist_smul]
  have hXne : Nonempty X := ⟨hSne.some⟩
  let R₀ : ℝ := sInf (range r)
  have hR₀_le : ∀ z : X, R₀ ≤ r z := fun z ↦
    csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact hr_nn w⟩ ⟨z, rfl⟩
  have hlt : R₀ < R₀ + ε / 4 := by linarith
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (range_nonempty r) hlt
  refine ⟨y, fun g hgS ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_isGeodesicSegment y (g • y)
  let m : X := σ (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hmy : dist m y = (1 / 2 : ℝ) * dist y (g • y) := by
    rw [dist_comm, hσ.dist_source_apply hhalf]
  have hmgy : dist m (g • y) = (1 / 2 : ℝ) * dist y (g • y) := by
    rw [hσ.dist_apply_target hhalf]; ring
  have hgp0 : Metric.gromovProduct m y (g • y) = 0 := by
    rw [Metric.gromovProduct_eq, hmy, hmgy]; ring
  have hrm : R₀ - ε / 4 < r m := by linarith [hR₀_le m]
  obtain ⟨_, ⟨s, hs, rfl⟩, hms⟩ := exists_lt_of_lt_csSup (hSne.image (dist m)) hrm
  have hys : dist y s ≤ r y := le_csSup (hbdd y) ⟨s, hs, rfl⟩
  have hgys : dist (g • y) s ≤ r y := by
    rw [← hr_smul g y hgS]
    exact le_csSup (hbdd (g • y)) ⟨s, hs, rfl⟩
  have hhyp := hδ.le_gromovProduct m y s (g • y)
  rw [hgp0] at hhyp
  rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with h1 | h2
  · have hgp1 := Metric.gromovProduct_eq m y s
    linarith
  · have hgp2 := Metric.gromovProduct_eq m s (g • y)
    rw [dist_comm s (g • y)] at hgp2
    linarith

/-- **Bounded-Orbit Quasi-Fixed Point**: in a $\delta$-hyperbolic geodesic space, if a subgroup
$H \le G$ has a bounded orbit $H \cdot x$, then for every $\varepsilon > 0$ there exists $y \in X$
with $\mathrm{dist}(y, h \cdot y) \le 4\delta + \varepsilon$ for all $h \in H$. -/
theorem _root_.Metric.IsGromovHyperbolicWith.exists_dist_smul_le_of_isBounded_orbit
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) (H : Subgroup G) (x : X)
    (hbd : Bornology.IsBounded (MulAction.orbit H x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X, ∀ h ∈ H, dist y (h • y) ≤ 4 * δ + ε := by
  obtain ⟨y, hy⟩ := hδ.exists_dist_smul_le_of_isBounded_invariant (G := G)
    ⟨x, MulAction.mem_orbit_self x⟩ hbd hε
  refine ⟨y, fun h hh ↦ hy h ?_⟩
  ext z
  simp only [mem_smul_set_iff_inv_smul_mem, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨h, hh⟩ * k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨⟨h, hh⟩⁻¹ * k, ?_⟩⟩
  · change (h * k.val) • x = z
    rw [mul_smul, show k.val • x = h⁻¹ • z from hk, smul_inv_smul]
  · change (h⁻¹ * k.val) • x = h⁻¹ • z
    rw [mul_smul, show k.val • x = z from hk]

variable [Metric.IsGromovHyperbolic X]

/-- **Uniform Cardinality Bound for Bounded-Orbit Boundary-Fixing Subgroups**: for an acylindrical
isometric action on a Gromov hyperbolic geodesic space, there exists $N \ge 1$ such that every
subgroup $H \le G$ having a bounded orbit and fixing some point $p \in \partial_\infty X$ is finite
with $|H| \le N$. -/
theorem IsAcylindrical.exists_ncard_le_of_isBounded_orbit [IsAcylindrical G X] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (o x : X) (H : Subgroup G),
      Bornology.IsBounded (MulAction.orbit H x) →
      (∃ p : Metric.GromovBoundary o, ∀ h ∈ H, p ∈ boundaryFixSet o h) →
      (H : Set G).Finite ∧ (H : Set G).ncard ≤ N := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hK : 0 ≤ 4 * δ + 1 := by linarith [hδ.nonneg]
  obtain ⟨N, hN⟩ :=
    IsAcylindrical.exists_nhds_ncard_boundaryFixSet_inter_le_of_dist_le (G := G) (X := X) hK
  refine ⟨max N 1, le_max_right N 1, fun o x H hbd ⟨p, hp⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := hδ.exists_dist_smul_le_of_isBounded_orbit H x hbd zero_lt_one
  obtain ⟨U, _, hpU, hfin, hcard⟩ := hN o y (H : Set G) hy p
  have hsub : (H : Set G) ⊆ {b ∈ (H : Set G) | (boundaryFixSet o b ∩ U).Nonempty} :=
    fun h hh ↦ ⟨hh, p, hp h hh, hpU⟩
  exact ⟨hfin.subset hsub, ((ncard_le_ncard hsub hfin).trans hcard).trans (le_max_left N 1)⟩

/-- **Bounded Order of Elliptic Elements Fixing a Boundary Point**: for an acylindrical isometric
action on a Gromov hyperbolic geodesic space, there exists $N \ge 1$ such that every elliptic
element $g \in G$ (meaning $\langle g \rangle \cdot x$ is bounded for some $x \in X$) with
$\mathrm{Fix}_\partial(g) \neq \emptyset$ has finite order at most $N$. -/
theorem IsAcylindrical.exists_orderOf_le_of_isBounded_orbit [IsAcylindrical G X] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (o x : X) (g : G),
      Bornology.IsBounded (MulAction.orbit (Subgroup.zpowers g) x) →
      (boundaryFixSet o g).Nonempty →
      IsOfFinOrder g ∧ orderOf g ≤ N := by
  obtain ⟨N, hN1, hN⟩ := IsAcylindrical.exists_ncard_le_of_isBounded_orbit (G := G) (X := X)
  refine ⟨N, hN1, fun o x g hbd ⟨p, hp⟩ ↦ ?_⟩
  have hfix : ∀ h ∈ Subgroup.zpowers g, p ∈ boundaryFixSet o h := by
    rintro h ⟨k, rfl⟩
    exact boundaryFixSet_subset_boundaryFixSet_zpow o g k hp
  obtain ⟨hfin, hcard⟩ := hN o x (Subgroup.zpowers g) hbd ⟨p, hfix⟩
  have hfin_sub : Finite (Subgroup.zpowers g) := hfin.to_subtype
  have hfinOrd : IsOfFinOrder g := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg Subtype.val hpow⟩
  have hle : orderOf g ≤ N := by
    have h1 := Subgroup.orderOf_le_card (Subgroup.zpowers g) hfin (Subgroup.mem_zpowers g)
    have hcard_eq : Nat.card (Subgroup.zpowers g) = (Subgroup.zpowers g : Set G).ncard :=
      Nat.card_coe_set_eq (Subgroup.zpowers g : Set G)
    exact (hcard_eq ▸ h1).trans hcard
  exact ⟨hfinOrd, hle⟩

end AlmostCircumcenterAndEllipticOrder

end MulAction
