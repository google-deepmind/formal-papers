/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.Topology.MetricSpace.PorousCovering.DyadicCube
public import PaperLib.Topology.MetricSpace.UniformPorosity

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume Porosity, Subcritical Dyadic Covering, and Hole-Ball Extraction

This module defines Lebesgue-volume porosity `Metric.IsVolumePorous` on `EuclideanSpace ℝ (Fin d)`,
establishes its closure invariance and equivalence with `Metric.IsUniformlyPorous`, deduces
volume porosity from bounded Ahlfors--David $\theta$-regularity for $\theta < d$
(`MeasureTheory.IsAhlforsDavidRegularSet.isVolumePorous`), and proves the subcritical dyadic
covering lemma (`Metric.IsVolumePorous.exists_dyadicCoverFinset_card_le`), uniform interior
hole-ball extraction (`Metric.IsVolumePorous.exists_hole_ball_axisCube`,
`Metric.IsVolumePorous.exists_hole_ball_gridCube`), local porous ball-counting estimates
(`Metric.IsVolumePorous.card_gridCube_ball_le`,
`Metric.IsVolumePorous.card_gridCube_neighbor_ball_le`), and positive/sharpness witnesses,
all proved under standard Lean axioms.

## Main definitions

- `Metric.IsVolumePorous`: Lebesgue-volume porosity of a subset of `EuclideanSpace ℝ (Fin d)`.

## Main results

- `Metric.isVolumePorous_def`, `Metric.IsVolumePorous.subset`,
  `Metric.isVolumePorous_closure_iff`, `Metric.isVolumePorous_empty`,
  `Metric.not_isVolumePorous_univ`, `Metric.isVolumePorous_iff_isUniformlyPorous`:
  basic calculus, closure invariance, and equivalence with uniform metric porosity.
- `MeasureTheory.IsAhlforsDavidRegularSet.isVolumePorous`: volume porosity of bounded
  Ahlfors--David $\theta$-regular sets with $\theta < d$.
- `Metric.IsVolumePorous.exists_dyadicCoverFinset_card_le`,
  `Metric.IsVolumePorous.exists_hole_ball_axisCube`,
  `Metric.IsVolumePorous.exists_hole_ball_gridCube`,
  `Metric.IsVolumePorous.card_gridCube_ball_le`,
  `Metric.IsVolumePorous.card_gridCube_neighbor_ball_le`:
  subcritical dyadic covering, interior hole-ball extraction, and porous grid-cube ball counting.
- `Metric.isVolumePorous_singleton`, `Submodule.isVolumePorous_iff`,
  `Metric.not_isVolumePorous_unitClosedCube`: positive and sharpness witnesses.

## References

- J. Väisälä, "Porous Sets and Quasisymmetric Maps", *Trans. Amer. Math. Soc.* (1987),
  `doi:10.1090/s0002-9947-1987-0869219-8`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press
  (1995), `doi:10.1017/cbo9780511623813`.
- G. David and S. Semmes, *Fractured Fractals and Broken Dreams*, Oxford University Press (1997),
  `doi:10.1093/oso/9780198501664.001.0001`.
- J. Luukkainen, "Assouad dimension: antifractal metrization, porous sets, and homogeneous
  measures", *J. Korean Math. Soc.* (1998).
* Nikolai A. Shirokov, Andrei V. Vasin, *On harmonic approximation of Lipschitz functions on
  compacts in $\mathbb{R}^d$*, arXiv:2508.02798 (2025) (source licensed under CC BY 4.0).

## Tags

volume porosity, uniform porosity, dyadic covering, Ahlfors--David regularity
-/

public section

noncomputable section

open Set

namespace Metric

/-! ### Euclidean Ball Volume and Distance Helpers -/

section Helpers

private lemma dist_lt_sqrt_mul_of_coord_lt {d : ℕ} [NeZero d] {x y : EuclideanSpace ℝ (Fin d)}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |x i - y i| < C) : dist x y < Real.sqrt d * C := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 < (d : ℝ) * C ^ 2 := by
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
    calc
      ∑ i : Fin d, dist (x i) (y i) ^ 2
        < ∑ _i : Fin d, C ^ 2 := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨hne.choose, Finset.mem_univ _, ?_⟩
          · rw [Real.dist_eq, sq_abs]
            exact sq_le_sq' (by linarith [abs_lt.mp (h i)]) (abs_lt.mp (h i)).2.le
          · rw [Real.dist_eq, sq_abs]
            exact sq_lt_sq' (by linarith [abs_lt.mp (h hne.choose)])
              (abs_lt.mp (h hne.choose)).2
      _ = (d : ℝ) * C ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
      < Real.sqrt ((d : ℝ) * C ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
    _ = Real.sqrt d * C := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC]

private lemma volume_real_unitBall_pos (d : ℕ) :
    0 < MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one).ne'
    MeasureTheory.measure_ball_lt_top.ne

private lemma volume_real_ball_eq {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    MeasureTheory.volume.real (Metric.ball x r) =
      r ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_ball MeasureTheory.volume x hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]
  rfl

private lemma rpow_inv_dim_mul_le_of_mul_volume_real_le {d : ℕ} [NeZero d] {c r r' : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) (hr' : 0 ≤ r') {x y : EuclideanSpace ℝ (Fin d)}
    (hvol : c * MeasureTheory.volume.real (Metric.ball x r) ≤
      MeasureTheory.volume.real (Metric.ball y r')) :
    c ^ (1 / (d : ℝ)) * r ≤ r' := by
  have hω : 0 < MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_unitBall_pos d
  rw [volume_real_ball_eq x hr.le, volume_real_ball_eq y hr'] at hvol
  have hpow : c * r ^ d ≤ r' ^ d := by
    have hmul : (c * r ^ d) *
        MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        r' ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      linarith
    exact le_of_mul_le_mul_right hmul hω
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have h_rpow := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / d)
  rw [Real.mul_rpow hc (pow_nonneg hr.le d), ← Real.rpow_natCast r d,
    ← Real.rpow_natCast r' d, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr',
    mul_one_div_cancel hd_pos.ne', Real.rpow_one, Real.rpow_one] at h_rpow
  exact h_rpow

end Helpers

/-! ### Volume Porosity and Equivalence with Uniform Porosity -/

section VolumePorosity

/-- A subset $K \subseteq \mathbb{R}^d$ is **volume porous** if there exists $c \in (0, 1)$ such
that every open Euclidean ball $B(x, r)$ ($x \in \mathbb{R}^d$, $r > 0$) contains an open
Euclidean ball $B(y, r') \subseteq B(x, r) \setminus K$ with
$\mathcal{L}^d(B(y, r')) \ge c\,\mathcal{L}^d(B(x, r))$. -/
@[expose]
def IsVolumePorous {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
    ∃ (y : EuclideanSpace ℝ (Fin d)) (r' : ℝ),
      0 < r' ∧ Metric.ball y r' ⊆ Metric.ball x r ∧ Disjoint (Metric.ball y r') K ∧
        c * MeasureTheory.volume.real (Metric.ball x r) ≤
          MeasureTheory.volume.real (Metric.ball y r')

/-- Definitional unfolding of `Metric.IsVolumePorous`. -/
theorem isVolumePorous_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsVolumePorous K ↔
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
        ∃ (y : EuclideanSpace ℝ (Fin d)) (r' : ℝ),
          0 < r' ∧ Metric.ball y r' ⊆ Metric.ball x r ∧ Disjoint (Metric.ball y r') K ∧
            c * MeasureTheory.volume.real (Metric.ball x r) ≤
              MeasureTheory.volume.real (Metric.ball y r') :=
  Iff.rfl

/-- `Metric.IsVolumePorous` is hereditary under subset inclusion. -/
theorem IsVolumePorous.subset {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsVolumePorous B) (hAB : A ⊆ B) : IsVolumePorous A := by
  rcases hB with ⟨c, hc, h⟩
  refine ⟨c, hc, fun x r hr ↦ ?_⟩
  obtain ⟨y, r', hr', hsub, hdisj, hvol⟩ := h x hr
  exact ⟨y, r', hr', hsub, hdisj.mono_right hAB, hvol⟩

/-- A subset $K \subseteq \mathbb{R}^d$ is volume porous if and only if its topological closure
`closure K` is volume porous. -/
@[simp, grind =]
theorem isVolumePorous_closure_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsVolumePorous (closure K) ↔ IsVolumePorous K := by
  refine ⟨fun h ↦ h.subset subset_closure, ?_⟩
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, fun x r hr ↦ ?_⟩
  obtain ⟨y, r', hr', hsub, hdisj, hvol⟩ := h x hr
  exact ⟨y, r', hr', hsub, hdisj.closure_right isOpen_ball, hvol⟩

/-- The empty subset of $\mathbb{R}^d$ is volume porous. -/
@[simp]
theorem isVolumePorous_empty (d : ℕ) :
    IsVolumePorous (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun x r hr ↦ ⟨x, r, hr, Subset.rfl, disjoint_empty _,
    mul_le_of_le_one_left MeasureTheory.measureReal_nonneg (by norm_num)⟩⟩

/-- The whole space $\mathbb{R}^d$ is never volume porous. -/
@[simp]
theorem not_isVolumePorous_univ (d : ℕ) :
    ¬ IsVolumePorous (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro ⟨c, -, h⟩
  obtain ⟨y, r', hr', -, hdisj, -⟩ := h (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
  exact Set.disjoint_left.mp hdisj (mem_ball_self hr') (mem_univ y)

/-- A subset $K \subseteq \mathbb{R}^d$ is volume porous if and only if it is uniformly porous
(`Metric.IsUniformlyPorous`) in $\mathbb{R}^d$. -/
theorem isVolumePorous_iff_isUniformlyPorous {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsVolumePorous K ↔ IsUniformlyPorous K := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases eq_empty_or_nonempty K with rfl | hne
    · exact iff_of_true (isVolumePorous_empty 0) isUniformlyPorous_empty
    · have huniv : K = Set.univ := Subsingleton.eq_univ_of_nonempty hne
      subst huniv
      exact iff_of_false (not_isVolumePorous_univ 0) not_isUniformlyPorous_univ
  · have : NeZero d := ⟨hd.ne'⟩
    constructor
    · rintro ⟨c, hc, h⟩
      rw [isUniformlyPorous_iff_exists_pos]
      refine ⟨c ^ (1 / (d : ℝ)), Real.rpow_pos_of_pos hc.1 _, fun x _ r hr ↦ ?_⟩
      obtain ⟨y, r', hr', hsub, hdisj, hvol⟩ := h x hr
      exact ⟨y, hsub (mem_ball_self hr'), hdisj.mono_left (Metric.ball_subset_ball
        (rpow_inv_dim_mul_le_of_mul_volume_real_le hc.1.le hr hr'.le hvol))⟩
    · intro hup
      rw [isUniformlyPorous_iff] at hup
      obtain ⟨α, hα, h⟩ := hup
      have hα4_pos : 0 < α / 4 := by linarith [hα.1]
      have hα4_lt : α / 4 < 1 := by linarith [hα.2]
      refine ⟨(α / 4) ^ d, ⟨pow_pos hα4_pos d, pow_lt_one₀ hα4_pos.le hα4_lt hd.ne'⟩,
        fun x r hr ↦ ?_⟩
      by_cases hdisj : Disjoint (Metric.ball x (r / 2)) K
      · refine ⟨x, r / 2, half_pos hr, Metric.ball_subset_ball (by linarith), hdisj, ?_⟩
        rw [volume_real_ball_eq x hr.le, volume_real_ball_eq x (half_pos hr).le, ← mul_assoc]
        have hle : (α / 4) ^ d * r ^ d ≤ (r / 2) ^ d := by
          simpa only [mul_pow] using
            pow_le_pow_left₀ (by positivity) (by nlinarith [hα.2] : (α / 4) * r ≤ r / 2) d
        exact mul_le_mul_of_nonneg_right hle MeasureTheory.measureReal_nonneg
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨z, hz_ball, hzK⟩ := hdisj
        obtain ⟨y, hy_ball, hy_disj⟩ := h z hzK (r / 4) (by positivity)
        have hr'_pos : 0 < α * (r / 4) := mul_pos hα.1 (by positivity)
        have hsub : Metric.ball y (α * (r / 4)) ⊆ Metric.ball x r := fun w hw ↦ by
          rw [mem_ball] at hw hy_ball hz_ball ⊢
          have h78 : α * (r / 4) + r / 4 + r / 2 < r := by nlinarith [hα.2]
          exact (dist_triangle4 w y z x).trans_lt (by linarith)
        refine ⟨y, α * (r / 4), hr'_pos, hsub, hy_disj, ?_⟩
        rw [volume_real_ball_eq x hr.le, volume_real_ball_eq y hr'_pos.le,
          show α * (r / 4) = (α / 4) * r by ring, mul_pow, mul_assoc]

end VolumePorosity

end Metric

namespace MeasureTheory

/-- Any bounded Ahlfors--David $\theta$-regular subset $K \subseteq \mathbb{R}^d$ with
$\theta < d$ ($d \ge 1$) is volume porous. -/
theorem IsAhlforsDavidRegularSet.isVolumePorous {d : ℕ} [NeZero d] {θ : ℝ} (hθ : θ < d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded K)
    (hK : IsAhlforsDavidRegularSet θ K) : Metric.IsVolumePorous K := by
  rw [Metric.isVolumePorous_iff_isUniformlyPorous,
    Metric.isUniformlyPorous_iff_assouadDim_lt_euclideanSpace]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rcases Set.eq_empty_or_nonempty K with rfl | hne
  · simpa using hd_pos
  · rw [(hK.dimensions_eq_of_isBounded hne hbdd).2.2.2, ← ENNReal.ofReal_natCast d]
    exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hθ

end MeasureTheory

namespace Metric

/-! ### Dyadic Covering Lemma, Hole-Ball Extraction, and Porous Ball Counting -/

section PorousCovering

private lemma exists_dyadicCoverFinset_erase_of_isVolumePorous {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsVolumePorous K) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}, 0 < ℓ →
      (dyadicCoverFinset a ℓ k₀ K).card ≤ 2 ^ (k₀ * d) - 1 := by
  obtain ⟨c, hc, hpor⟩ := hK
  have hc_rpow : 0 < c ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hc.1 _
  let M : ℕ := ⌈2 * Real.sqrt d / c ^ (1 / (d : ℝ))⌉₊
  let k₀ : ℕ := max (Nat.clog 2 M) 2
  have h2k₀_ge : 2 * Real.sqrt d / c ^ (1 / (d : ℝ)) ≤ (2 : ℝ) ^ k₀ := by
    have h1 : 2 * Real.sqrt d / c ^ (1 / (d : ℝ)) ≤ (M : ℝ) := Nat.le_ceil _
    have h2 : M ≤ 2 ^ k₀ :=
      (Nat.le_pow_clog one_lt_two M).trans (Nat.pow_le_pow_right zero_lt_two (le_max_left _ _))
    exact h1.trans (by exact_mod_cast h2)
  refine ⟨k₀, le_max_right _ _, fun a ℓ hℓ ↦ ?_⟩
  obtain ⟨y, r', hr', hsub, hdisj, hvol⟩ := hpor (cubeCenter a ℓ) (half_pos hℓ)
  have hr'_ge : c ^ (1 / (d : ℝ)) * (ℓ / 2) ≤ r' :=
    rpow_inv_dim_mul_le_of_mul_volume_real_le hc.1.le (half_pos hℓ) hr'.le hvol
  have hy_axis : y ∈ axisCube a ℓ :=
    interior_subset (ball_cubeCenter_subset_interior_axisCube a le_rfl (hsub (mem_ball_self hr')))
  obtain ⟨m₀, hym₀⟩ := mem_iUnion.mp ((iUnion_dyadicSubcube a hℓ.le k₀).symm ▸ hy_axis)
  have hm₀_disj : Disjoint (dyadicSubcube a ℓ k₀ m₀) K := by
    refine hdisj.mono_left fun z hz ↦ ?_
    rw [mem_ball]
    have hdist_lt : dist z y < Real.sqrt d * (ℓ / (2 : ℝ) ^ k₀) :=
      dist_lt_sqrt_mul_of_coord_lt (by positivity) fun i ↦ by
        obtain ⟨hz1, hz2⟩ := mem_dyadicSubcube.mp hz i
        obtain ⟨hy1, hy2⟩ := mem_dyadicSubcube.mp hym₀ i
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiv : Real.sqrt d / (2 : ℝ) ^ k₀ ≤ c ^ (1 / (d : ℝ)) / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      rw [div_le_iff₀ hc_rpow] at h2k₀_ge
      linarith
    have hrad_le : Real.sqrt d * (ℓ / (2 : ℝ) ^ k₀) ≤ r' := by
      calc
        Real.sqrt d * (ℓ / (2 : ℝ) ^ k₀) = (Real.sqrt d / (2 : ℝ) ^ k₀) * ℓ := by ring
        _ ≤ (c ^ (1 / (d : ℝ)) / 2) * ℓ := by gcongr
        _ = c ^ (1 / (d : ℝ)) * (ℓ / 2) := by ring
        _ ≤ r' := hr'_ge
    exact hdist_lt.trans_le hrad_le
  have hm₀_not : m₀ ∉ dyadicCoverFinset a ℓ k₀ K := by
    rw [mem_dyadicCoverFinset, Set.not_nonempty_iff_eq_empty]
    exact hm₀_disj.inter_eq
  have hsub_erase : dyadicCoverFinset a ℓ k₀ K ⊆ Finset.univ.erase m₀ := fun m hm ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hm₀_not (h ▸ hm), Finset.mem_univ m⟩
  calc
    (dyadicCoverFinset a ℓ k₀ K).card
      ≤ (Finset.univ.erase m₀).card := Finset.card_le_card hsub_erase
    _ = (Fintype.card (Fin d → Fin (2 ^ k₀))) - 1 := Finset.card_erase_of_mem (Finset.mem_univ m₀)
    _ = 2 ^ (k₀ * d) - 1 := by simp [Fintype.card_pi, Finset.prod_const, ← pow_mul]

/-- **Dyadic porous covering lemma**: if $K \subseteq \mathbb{R}^d$ ($d \ge 1$) is volume
porous, there exist $\lambda \in (0, d)$ and $C_\lambda > 0$ such that for every half-open cube
`Metric.axisCube a ℓ` ($\ell > 0$) and every dyadic refinement depth $j \in \mathbb{N}$, at most
$C_\lambda \, 2^{j\lambda}$ of its $2^{jd}$ level-$j$ dyadic subcubes intersect $K$. -/
theorem IsVolumePorous.exists_dyadicCoverFinset_card_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsVolumePorous K) :
    ∃ lam C : ℝ, 0 < lam ∧ lam < d ∧ 0 < C ∧
      ∀ (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}, 0 < ℓ → ∀ j : ℕ,
        ((dyadicCoverFinset a ℓ j K).card : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * lam) := by
  -- Step 1: Extract a base refinement scale `k₀` eliminating at least one subcube.
  obtain ⟨k₀, hk₀_ge2, hbase⟩ := exists_dyadicCoverFinset_erase_of_isVolumePorous hK
  let N : ℕ := 2 ^ (k₀ * d) - 1
  have hk₀_pos : 0 < k₀ := by omega
  have hpow_ge4 : 4 ≤ 2 ^ (k₀ * d) := by
    have : 2 ≤ k₀ * d := by nlinarith [NeZero.pos d]
    exact (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right zero_lt_two this)
  have hN_ge3 : 3 ≤ N := by dsimp [N]; omega
  have h2k₀_gt1 : (1 : ℝ) < (2 : ℝ) ^ k₀ := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ k₀ := by
      exact_mod_cast (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right zero_lt_two hk₀_ge2)
    linarith
  have hlog2k₀_pos : 0 < Real.log ((2 : ℝ) ^ k₀) := Real.log_pos h2k₀_gt1
  -- Step 2: Set `lam = log N / log (2 ^ k₀) ∈ (0, d)` and prove the `n * k₀` inductive bound.
  let lam : ℝ := Real.log N / Real.log ((2 : ℝ) ^ k₀)
  have hlam_pos : 0 < lam :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) hlog2k₀_pos
  have hlam_lt : lam < d := by
    rw [div_lt_iff₀ hlog2k₀_pos]
    have hlog_lt : Real.log N < Real.log ((2 : ℝ) ^ (k₀ * d)) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : N < 2 ^ (k₀ * d)))
    have hlog_eq : Real.log ((2 : ℝ) ^ (k₀ * d)) = (d : ℝ) * Real.log ((2 : ℝ) ^ k₀) := by
      rw [pow_mul, Real.log_pow]
    linarith
  have hpow_N : (2 : ℝ) ^ ((k₀ : ℝ) * lam) = N := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
      mul_comm, div_mul_cancel₀ _ hlog2k₀_pos.ne', Real.exp_log (by positivity)]
  have hind : ∀ n : ℕ, ∀ (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}, 0 < ℓ →
      ((dyadicCoverFinset a ℓ (n * k₀) K).card : ℝ) ≤ (N : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro a ℓ _
      have hle : (dyadicCoverFinset a ℓ (0 * k₀) K).card ≤ 1 := by
        calc
          (dyadicCoverFinset a ℓ (0 * k₀) K).card
            ≤ Fintype.card (Fin d → Fin (2 ^ (0 * k₀))) := Finset.card_le_univ _
          _ = 1 := by simp
      simpa using (by exact_mod_cast hle : ((dyadicCoverFinset a ℓ (0 * k₀) K).card : ℝ) ≤ 1)
    | succ n ih =>
      intro a ℓ hℓ
      rw [add_mul, one_mul]
      have hstep : ((dyadicCoverFinset a ℓ (n * k₀ + k₀) K).card : ℝ) ≤
          ((dyadicCoverFinset a ℓ (n * k₀) K).card : ℝ) * N := by
        exact_mod_cast card_dyadicCoverFinset_add_le a hℓ (n * k₀) k₀ N (fun b _ hs ↦ hbase b hs)
      calc
        ((dyadicCoverFinset a ℓ (n * k₀ + k₀) K).card : ℝ)
          ≤ ((dyadicCoverFinset a ℓ (n * k₀) K).card : ℝ) * N := hstep
        _ ≤ (N : ℝ) ^ n * N := by gcongr; exact ih a hℓ
        _ = (N : ℝ) ^ (n + 1) := by rw [pow_succ]
  -- Step 3: Interpolate arbitrary `j : ℕ` between `n * k₀` and `(n + 1) * k₀`.
  refine ⟨lam, (N : ℝ), hlam_pos, hlam_lt, by positivity, fun a ℓ hℓ j ↦ ?_⟩
  let n : ℕ := j / k₀
  have hle_j : j ≤ (n + 1) * k₀ := by
    dsimp [n]; rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hk₀_pos).le
  have hj_le_sum : (n + 1) * k₀ ≤ j + k₀ := by
    have : n * k₀ ≤ j := Nat.div_mul_le_self j k₀
    linarith
  have hmono : (dyadicCoverFinset a ℓ j K).card ≤ (dyadicCoverFinset a ℓ ((n + 1) * k₀) K).card :=
    dyadicCoverFinset_card_mono a hℓ.le K hle_j
  have hN_pow : (N : ℝ) ^ (n + 1) = (2 : ℝ) ^ ((((n + 1) * k₀ : ℕ) : ℝ) * lam) := by
    rw [← hpow_N, ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul two_pos.le]
    push_cast; ring_nf
  calc
    ((dyadicCoverFinset a ℓ j K).card : ℝ)
      ≤ ((dyadicCoverFinset a ℓ ((n + 1) * k₀) K).card : ℝ) := by exact_mod_cast hmono
    _ ≤ (N : ℝ) ^ (n + 1) := hind (n + 1) a hℓ
    _ = (2 : ℝ) ^ ((((n + 1) * k₀ : ℕ) : ℝ) * lam) := hN_pow
    _ ≤ (2 : ℝ) ^ (((j + k₀ : ℕ) : ℝ) * lam) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le_sum) hlam_pos.le)
    _ = (N : ℝ) * (2 : ℝ) ^ ((j : ℝ) * lam) := by
        push_cast; rw [add_mul, Real.rpow_add two_pos, mul_comm ((2 : ℝ) ^ ((j : ℝ) * lam)) _,
          hpow_N]

/-- Uniform interior hole-ball extraction on coordinate cubes: if $K \subseteq \mathbb{R}^d$
($d \ge 1$) is volume porous, there exists $c_{\mathrm{lin}} \in (0, 1/4)$ such that every
positive cube `Metric.axisCube a ℓ` contains a ball `Metric.ball c_B (3 * r)` disjoint from $K$
with $r \ge c_{\mathrm{lin}} \, \ell$. -/
theorem IsVolumePorous.exists_hole_ball_axisCube {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsVolumePorous K) :
    ∃ c_lin ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ}, 0 < ℓ →
        ∃ (c_B : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          c_lin * ℓ ≤ r ∧ Metric.ball c_B (3 * r) ⊆ interior (axisCube a ℓ) ∧
            Disjoint (Metric.ball c_B (3 * r)) K := by
  obtain ⟨c, hc, hpor⟩ := hK
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hc_rpow_pos : 0 < c ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hc.1 _
  have hc_rpow_lt : c ^ (1 / (d : ℝ)) < 1 := Real.rpow_lt_one hc.1.le hc.2 (by positivity)
  let c_lin : ℝ := c ^ (1 / (d : ℝ)) / 6
  refine ⟨c_lin, ⟨by positivity, by dsimp [c_lin]; linarith⟩, fun a ℓ hℓ ↦ ?_⟩
  obtain ⟨y, R', hR', hsub, hdisj, hvol⟩ := hpor (cubeCenter a ℓ) (half_pos hℓ)
  have hR'_ge : c ^ (1 / (d : ℝ)) * (ℓ / 2) ≤ R' :=
    rpow_inv_dim_mul_le_of_mul_volume_real_le hc.1.le (half_pos hℓ) hR'.le hvol
  refine ⟨y, R' / 3, ?_, ?_, ?_⟩
  · dsimp [c_lin]; linarith
  · rw [show 3 * (R' / 3) = R' by ring]
    exact hsub.trans (ball_cubeCenter_subset_interior_axisCube a le_rfl)
  · rwa [show 3 * (R' / 3) = R' by ring]

/-- Specialization of `Metric.IsVolumePorous.exists_hole_ball_axisCube` to level-$j$ grid cubes. -/
theorem IsVolumePorous.exists_hole_ball_gridCube {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsVolumePorous K) :
    ∃ c_lin ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ (j : ℕ) (a : Fin d → ℤ),
        ∃ (c_B : EuclideanSpace ℝ (Fin d)) (r : ℝ),
          c_lin * 2⁻¹ ^ j ≤ r ∧ Metric.ball c_B (3 * r) ⊆ interior (gridCube j a) ∧
            Disjoint (Metric.ball c_B (3 * r)) K := by
  obtain ⟨c_lin, hc_lin, h⟩ := hK.exists_hole_ball_axisCube
  exact ⟨c_lin, hc_lin, fun j a ↦ h _ (by positivity)⟩

/-- **Porous grid-cube ball-counting lemma**: if $K \subseteq \mathbb{R}^d$ ($d \ge 1$) is volume
porous, there exist $\lambda \in (0, d)$ and $C > 0$ such that for every scale $j \in \mathbb{N}$,
point $t \in \mathbb{R}^d$, and radius factor $M \ge 1$, the number of level-$j$ grid cubes meeting
$K$ whose closures meet $\overline{B}(t, M \cdot 2^{-j})$ is at most $C M^\lambda$. -/
theorem IsVolumePorous.card_gridCube_ball_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsVolumePorous K) :
    ∃ lam C : ℝ, 0 < lam ∧ lam < d ∧ 0 < C ∧
      ∀ (j : ℕ) (t : EuclideanSpace ℝ (Fin d)) {M : ℝ}, 1 ≤ M →
        ∀ S : Finset (Fin d → ℤ),
          (∀ a ∈ S, (gridCube j a ∩ K).Nonempty ∧
            (closure (gridCube j a) ∩ Metric.closedBall t (M * 2⁻¹ ^ j)).Nonempty) →
          (S.card : ℝ) ≤ C * M ^ lam := by
  obtain ⟨lam, C₀, hlam0, hlamd, hC₀, hcov⟩ := hK.exists_dyadicCoverFinset_card_le
  refine ⟨lam, C₀ * (16 : ℝ) ^ lam, hlam0, hlamd, by positivity, fun j t M hM S hS ↦ ?_⟩
  obtain ⟨b, L, N, φ, hL, h2N_lt, hcube_eq, hinj⟩ :=
    exists_axisCube_dyadicSubcube_eq_gridCube_of_closedBall j t hM
  have hmaps : Set.MapsTo φ (S : Set _) (dyadicCoverFinset b L N K : Set _) := fun a ha ↦ by
    rw [Finset.mem_coe, mem_dyadicCoverFinset, hcube_eq a (hS a ha).2]
    exact (hS a ha).1
  have hinjOn : Set.InjOn φ (S : Set _) := fun a₁ ha₁ a₂ ha₂ heq ↦
    hinj a₁ a₂ (hS a₁ ha₁).2 (hS a₂ ha₂).2 heq
  have hcard : S.card ≤ (dyadicCoverFinset b L N K).card :=
    Finset.card_le_card_of_injOn φ hmaps hinjOn
  calc
    (S.card : ℝ)
      ≤ ((dyadicCoverFinset b L N K).card : ℝ) := by exact_mod_cast hcard
    _ ≤ C₀ * (2 : ℝ) ^ ((N : ℝ) * lam) := hcov b hL N
    _ = C₀ * ((2 : ℝ) ^ N) ^ lam := by
        rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num)]
    _ ≤ C₀ * (16 * M) ^ lam := by gcongr
    _ = (C₀ * (16 : ℝ) ^ lam) * M ^ lam := by
        rw [Real.mul_rpow (by norm_num) (by linarith), mul_assoc]

/-- Neighbor-enlarged version of `Metric.IsVolumePorous.card_gridCube_ball_le`, bounding
$\mathcal{D}'_{j, K}$ cubes whose closures meet $\overline{B}(t, M \cdot 2^{-j})$. -/
theorem IsVolumePorous.card_gridCube_neighbor_ball_le {d : ℕ} [NeZero d]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsVolumePorous K) :
    ∃ lam C : ℝ, 0 < lam ∧ lam < d ∧ 0 < C ∧
      ∀ (j : ℕ) (t : EuclideanSpace ℝ (Fin d)) {M : ℝ}, 1 ≤ M →
        ∀ S : Finset (Fin d → ℤ),
          (∀ b ∈ S, (∃ a, (gridCube j a ∩ K).Nonempty ∧ b ∈ gridCubeNeighbors a) ∧
            (closure (gridCube j b) ∩ Metric.closedBall t (M * 2⁻¹ ^ j)).Nonempty) →
          (S.card : ℝ) ≤ C * M ^ lam := by
  classical
  obtain ⟨lam, C₀, hlam0, hlamd, hC₀, hbound⟩ := hK.card_gridCube_ball_le
  let C : ℝ := 3 ^ d * C₀ * (1 + Real.sqrt d) ^ lam
  refine ⟨lam, C, hlam0, hlamd, by positivity, fun j t M hM S hS ↦ ?_⟩
  -- Step 1: Map each `b ∈ S` to a neighbor `a` meeting `K` and enlarge the ball radius factor.
  let A : Finset (Fin d → ℤ) := S.attach.image fun b ↦ (hS b.val b.property).1.choose
  have hS_sub : S ⊆ A.biUnion gridCubeNeighbors := fun b hb ↦ by
    have hEx := (hS b hb).1
    exact Finset.mem_biUnion.mpr ⟨hEx.choose,
      Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach S ⟨b, hb⟩, rfl⟩, hEx.choose_spec.2⟩
  have hA_cond : ∀ a ∈ A, (gridCube j a ∩ K).Nonempty ∧
      (closure (gridCube j a) ∩
        Metric.closedBall t (((1 + Real.sqrt d) * M) * 2⁻¹ ^ j)).Nonempty := by
    intro a ha
    obtain ⟨⟨b, hbS⟩, _, rfl⟩ := Finset.mem_image.mp ha
    have hEx := (hS b hbS).1
    refine ⟨hEx.choose_spec.1, ?_⟩
    obtain ⟨x, hxb, hxt⟩ := (hS b hbS).2
    obtain ⟨z, hza, hzb⟩ :=
      (mem_gridCubeNeighbors_iff_closure_inter_nonempty j).mp hEx.choose_spec.2
    refine ⟨z, hza, mem_closedBall.mpr ?_⟩
    have hzx : dist z x ≤ Real.sqrt d * 2⁻¹ ^ j :=
      dist_le_sqrt_mul_of_mem_closure_gridCube hzb hxb
    calc
      dist z t ≤ dist z x + dist x t := dist_triangle z x t
      _ ≤ Real.sqrt d * 2⁻¹ ^ j + M * 2⁻¹ ^ j := add_le_add hzx (mem_closedBall.mp hxt)
      _ = (M + Real.sqrt d) * 2⁻¹ ^ j := by ring
      _ ≤ ((1 + Real.sqrt d) * M) * 2⁻¹ ^ j := by gcongr; nlinarith [Real.sqrt_nonneg d]
  -- Step 2: Apply `card_gridCube_ball_le` to `A` and bound `S.card ≤ 3 ^ d * A.card`.
  have hA_le : (A.card : ℝ) ≤ C₀ * ((1 + Real.sqrt d) * M) ^ lam :=
    hbound j t (by nlinarith [Real.sqrt_nonneg d]) A hA_cond
  have hS_nat : S.card ≤ A.card * 3 ^ d :=
    (Finset.card_le_card hS_sub).trans
      (Finset.card_biUnion_le.trans (by simp [card_gridCubeNeighbors]))
  have hS_real : (S.card : ℝ) ≤ (3 : ℝ) ^ d * (A.card : ℝ) := by
    have : (S.card : ℝ) ≤ (A.card : ℝ) * (3 : ℝ) ^ d := by exact_mod_cast hS_nat
    linarith
  calc
    (S.card : ℝ) ≤ (3 : ℝ) ^ d * (A.card : ℝ) := hS_real
    _ ≤ (3 : ℝ) ^ d * (C₀ * ((1 + Real.sqrt d) * M) ^ lam) := by gcongr
    _ = (3 : ℝ) ^ d * C₀ * ((1 + Real.sqrt d) ^ lam * M ^ lam) := by
        rw [Real.mul_rpow (by positivity) (by linarith), mul_assoc]
    _ = C * M ^ lam := by dsimp [C]; ring

end PorousCovering

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Every singleton `{x}` in `EuclideanSpace ℝ (Fin d)` ($d \ge 1$) is volume porous. -/
theorem isVolumePorous_singleton {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    IsVolumePorous ({x} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isVolumePorous_iff_isUniformlyPorous]
  exact isUniformlyPorous_singleton x

/-- The closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ ($d \ge 1$) is Ahlfors--David
$d$-regular and compact, yet is not volume porous (showing sharpness of $\theta < d$ in
`MeasureTheory.IsAhlforsDavidRegularSet.isVolumePorous`). -/
theorem not_isVolumePorous_unitClosedCube {d : ℕ} [NeZero d] :
    ¬ IsVolumePorous {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  rw [isVolumePorous_iff_isUniformlyPorous, isUniformlyPorous_iff_assouadDim_lt_euclideanSpace,
    MeasureTheory.assouadDim_euclideanUnitCube d]
  exact lt_irrefl _

end Witnesses

end Metric

namespace Submodule

/-- A linear subspace $V$ of `EuclideanSpace ℝ (Fin d)` is volume porous if and only if it is
proper ($V < \top$). -/
theorem isVolumePorous_iff {d : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Metric.IsVolumePorous (V : Set (EuclideanSpace ℝ (Fin d))) ↔ V < ⊤ := by
  rw [Metric.isVolumePorous_iff_isUniformlyPorous, Submodule.isUniformlyPorous_iff]

end Submodule
