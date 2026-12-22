module

public import PaperLib.MeasureTheory.Geometric.EuclideanSchmidtGame
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Hyperplane Absolute Game and Hyperplane Diffuse Sets

Develops codimension-$1$ affine hyperplanes and their closed $\varepsilon$-neighborhoods in
$\mathbb{R}^d$, the hyperplane absolute winning (HAW) game and hyperplane diffuse sets, the transfer
from HAW sets to Schmidt winning sets on hyperplane diffuse sets, subset monotonicity, countable
intersection closure, and concrete positive and negative witnesses.

## Main declarations
- `EuclideanSchmidtGame.IsCodimOneHyperplane`, `EuclideanSchmidtGame.hyperplaneOfNormal`,
  `EuclideanSchmidtGame.isCodimOneHyperplane_iff_exists_unit_normal`,
  `EuclideanSchmidtGame.infDist_hyperplaneOfNormal`,
  `EuclideanSchmidtGame.mem_cthickening_hyperplaneOfNormal_iff`,
  `EuclideanSchmidtGame.isCodimOneHyperplane_fin_one_iff`.
- `EuclideanSchmidtGame.HyperplaneMove`, `EuclideanSchmidtGame.IsLegalHyperplaneMove`,
  `EuclideanSchmidtGame.IsLegalHyperplaneBobMove`, `EuclideanSchmidtGame.HyperplaneAliceStrategy`,
  `EuclideanSchmidtGame.IsLegalHyperplanePlay`, `EuclideanSchmidtGame.IsHyperplaneAbsWinningOn`,
  `EuclideanSchmidtGame.IsHAWOn`, `EuclideanSchmidtGame.IsHyperplaneDiffuseWith`,
  `EuclideanSchmidtGame.IsHyperplaneDiffuse`.
- `EuclideanSchmidtGame.IsHAWOn.isWinningOn`, `EuclideanSchmidtGame.IsHAWOn.mono_support`,
  `EuclideanSchmidtGame.isHyperplaneAbsWinningOn_iInter_nat`,
  `EuclideanSchmidtGame.IsHAWOn.iInter_nat`, `EuclideanSchmidtGame.IsHAWOn.iInter`,
  `EuclideanSchmidtGame.IsHAWOn.inter`.
- `EuclideanSchmidtGame.isHyperplaneDiffuse_univ`,
  `EuclideanSchmidtGame.isHyperplaneDiffuse_euclideanUnitCube`,
  `EuclideanSchmidtGame.not_isHyperplaneDiffuse_of_subset_hyperplane`,
  `EuclideanSchmidtGame.exists_not_isHyperplaneDiffuse`,
  `EuclideanSchmidtGame.not_isHAWOn_univ_empty`.

## References

* Yongtao Wang, *Tangent measures of self-similar sets satisfying the strong separation
  condition*, arXiv:2603.16467 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace EuclideanSchmidtGame

/-! ### Codimension-1 affine hyperplanes and closed $\varepsilon$-neighborhoods -/

section AffineHyperplanes
variable {d : ℕ}

/-- An `AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))` is a codimension-$1$ affine hyperplane if it
is nonempty and `Module.finrank ℝ L.direction + 1 = d`. -/
def IsCodimOneHyperplane (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ L.direction + 1 = d

@[simp, grind =] theorem isCodimOneHyperplane_iff
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : IsCodimOneHyperplane L ↔
      (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ L.direction + 1 = d := .rfl

/-- Every codimension-$1$ affine hyperplane is nonempty. -/
theorem IsCodimOneHyperplane.nonempty {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hL : IsCodimOneHyperplane L) : (L : Set (EuclideanSpace ℝ (Fin d))).Nonempty := hL.1

/-- The direction of a codimension-$1$ affine hyperplane satisfies $\dim L_{\mathrm{dir}} + 1 = d$.
-/
theorem IsCodimOneHyperplane.finrank_direction_add_one
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hL : IsCodimOneHyperplane L) :
    Module.finrank ℝ L.direction + 1 = d := hL.2

/-- A codimension-$1$ affine hyperplane in $\mathbb{R}^d$ exists only when $d > 0$. -/
theorem IsCodimOneHyperplane.pos_dim {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hL : IsCodimOneHyperplane L) : 0 < d := by have := hL.2; omega

/-- The affine hyperplane $\{x \in \mathbb{R}^d \mid \langle u, x \rangle = c\}$ (exact whenever
$\|u\| = 1$). -/
noncomputable def hyperplaneOfNormal (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' (c • u) (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ

theorem hyperplaneOfNormal_def (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    hyperplaneOfNormal u c =
      AffineSubspace.mk' (c • u) (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := rfl

/-- When $\|u\| = 1$, $x \in \mathrm{hyperplaneOfNormal}\,u\,c$ iff $\langle u, x \rangle = c$. -/
@[simp, grind =] theorem mem_hyperplaneOfNormal_iff {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : x ∈ hyperplaneOfNormal u c ↔ inner ℝ u x = c := by
  rw [hyperplaneOfNormal_def, AffineSubspace.mem_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_eq_zero]

/-- Set-level equation for `hyperplaneOfNormal u c` when $\|u\| = 1$. -/
theorem coe_hyperplaneOfNormal {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (c : ℝ) :
    (hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) = {x | inner ℝ u x = c} := by
  ext x; exact mem_hyperplaneOfNormal_iff hu c x

/-- For any unit vector $u \in \mathbb{R}^d$ and $c \in \mathbb{R}$, `hyperplaneOfNormal u c` is a
codimension-$1$ affine hyperplane. -/
theorem isCodimOneHyperplane_hyperplaneOfNormal {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (c : ℝ) : IsCodimOneHyperplane (hyperplaneOfNormal u c) := by
  refine ⟨⟨c • u, AffineSubspace.self_mem_mk' (c • u) _⟩, ?_⟩
  rw [hyperplaneOfNormal_def, AffineSubspace.direction_mk']
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hsum := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))
  rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at hsum; omega

/-- Characterization of codimension-$1$ affine hyperplanes via unit normal vectors. -/
theorem isCodimOneHyperplane_iff_exists_unit_normal
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : IsCodimOneHyperplane L ↔
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ∃ c : ℝ, L = hyperplaneOfNormal u c := by
  refine ⟨fun hL ↦ ?_, fun ⟨u, hu, c, hEq⟩ ↦ hEq ▸ isCodimOneHyperplane_hyperplaneOfNormal hu c⟩
  have hsum := Submodule.finrank_add_finrank_orthogonal L.direction
  rw [finrank_euclideanSpace_fin] at hsum
  have horth : Module.finrank ℝ (L.directionᗮ) = 1 := by have := hL.2; omega
  have hne_bot : L.directionᗮ ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at horth; exact Nat.zero_ne_one horth
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hv0).ne']
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hdir_eq : L.direction = (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
    rw [Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (L.directionᗮ.smul_mem _ hv_mem)))
      (by rw [finrank_span_singleton hu0, horth]), Submodule.orthogonal_orthogonal]
  obtain ⟨p, hp⟩ := hL.1; refine ⟨u, hu_norm, inner ℝ u p, ?_⟩
  ext x; rw [mem_hyperplaneOfNormal_iff hu_norm]
  have hmem_iff : x ∈ L ↔ x -ᵥ p ∈ L.direction :=
    ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx hp, fun hx ↦ by
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hx hp⟩
  rw [hmem_iff, hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
    inner_sub_right, sub_eq_zero]

/-- Extract a unit normal $u$ and offset $c$ for any codimension-$1$ affine hyperplane $L$. -/
theorem IsCodimOneHyperplane.exists_unit_normal
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hL : IsCodimOneHyperplane L) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), ‖u‖ = 1 ∧ L = hyperplaneOfNormal u c :=
  let ⟨u, hu, c, hEq⟩ := (isCodimOneHyperplane_iff_exists_unit_normal L).mp hL; ⟨u, c, hu, hEq⟩

/-- Exact Euclidean point-to-hyperplane distance formula for $\|u\| = 1$. -/
theorem infDist_hyperplaneOfNormal {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) =
      |inner ℝ u x - c| := by
  have hne := (isCodimOneHyperplane_hyperplaneOfNormal hu c).nonempty
  refine le_antisymm ?_ ?_
  · let y : EuclideanSpace ℝ (Fin d) := x - (inner ℝ u x - c) • u
    have hy : y ∈ (hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) := by
      change y ∈ hyperplaneOfNormal u c; rw [mem_hyperplaneOfNormal_iff hu]
      simp [y, inner_sub_right, inner_smul_right, hu]
    exact (Metric.infDist_le_dist_of_mem hy).trans_eq (by
      dsimp only [y]; rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hu, mul_one])
  · rw [Metric.le_infDist hne]; intro y hy
    calc |inner ℝ u x - c| = |inner ℝ u (x - y)| := by
          rw [inner_sub_right, (mem_hyperplaneOfNormal_iff hu c y).mp hy]
      _ ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
      _ = dist x y := by rw [hu, one_mul, dist_eq_norm]

/-- Exact characterization of the closed $\varepsilon$-thickening of `hyperplaneOfNormal u c`. -/
theorem mem_cthickening_hyperplaneOfNormal_iff {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (c : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ Metric.cthickening ε (hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) ↔
      |inner ℝ u x - c| ≤ ε := by
  have hne := (isCodimOneHyperplane_hyperplaneOfNormal hu c).nonempty
  rw [Metric.mem_cthickening_iff, ← infDist_hyperplaneOfNormal hu c x, Metric.infDist,
    ← ENNReal.ofReal_le_ofReal_iff hε, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]

private lemma mem_cthickening_iff_infDist_le {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Metric.cthickening ε s ↔ Metric.infDist x s ≤ ε := by
  rw [Metric.mem_cthickening_iff, Metric.infDist, ← ENNReal.ofReal_le_ofReal_iff hε,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hs)]

private lemma disjoint_closedBall_cthickening_of_notMem {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : s.Nonempty) {y : EuclideanSpace ℝ (Fin d)} {δ ε ρ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hy : y ∉ Metric.cthickening δ s) (hsum : ε + ρ ≤ δ) :
    Disjoint (Metric.closedBall y ρ) (Metric.cthickening ε s) := by
  rw [Set.disjoint_left]; intro z hzB hzT
  rw [mem_cthickening_iff_infDist_le hs hδ, not_le] at hy
  rw [mem_cthickening_iff_infDist_le hs hε] at hzT; rw [Metric.mem_closedBall, dist_comm] at hzB
  linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := s)]

/-- In dimension $d = 1$, codimension-$1$ affine hyperplanes are precisely singletons. -/
theorem isCodimOneHyperplane_fin_one_iff (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 1))) :
    IsCodimOneHyperplane L ↔ ∃ y : EuclideanSpace ℝ (Fin 1), (L : Set _) = {y} := by
  refine ⟨fun hL ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hbot : L.direction = ⊥ := Submodule.finrank_eq_zero.mp (by have := hL.2; omega)
    obtain ⟨y, hy⟩ := hL.1; refine ⟨y, ?_⟩; ext x
    simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hy⟩
    have hv := AffineSubspace.vsub_mem_direction hx hy
    rwa [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
  · refine ⟨⟨y, hy ▸ Set.mem_singleton y⟩, ?_⟩
    have hbot : L.direction = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv
      have hyv : v +ᵥ y ∈ (L : Set _) :=
        AffineSubspace.vadd_mem_of_mem_direction hv (by change y ∈ (L : Set _); rw [hy]; rfl)
      rwa [hy, Set.mem_singleton_iff, vadd_eq_add, add_eq_right] at hyv
    rw [hbot, finrank_bot]

private noncomputable def firstUnitVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 0)

private lemma norm_firstUnitVec (hd : 0 < d) : ‖firstUnitVec d‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hd⟩]
  · simp [firstUnitVec]
  · intro b _ hb; have hne : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0); simp [firstUnitVec, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma two_mul_radius_lt_of_subset_diff_central_hyperplane
    {B Q : ClosedBall d} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hL : IsCodimOneHyperplane L) (hBc : B.center ∈ L) (hε : 0 ≤ ε) (hQ : 0 ≤ Q.radius)
    (hsub : Q.toSet ⊆ B.toSet \ Metric.cthickening ε (L : Set (EuclideanSpace ℝ (Fin d)))) :
    2 * Q.radius < B.radius - ε := by
  obtain ⟨u₀, c₀, hu₀, rfl⟩ := hL.exists_unit_normal
  have hc₀ : inner ℝ u₀ B.center = c₀ := (mem_hyperplaneOfNormal_iff hu₀ c₀ B.center).mp hBc
  have horient : ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖u‖ = 1 ∧ inner ℝ u B.center = c ∧ 0 ≤ inner ℝ u Q.center - c ∧
      (hyperplaneOfNormal u₀ c₀ : Set (EuclideanSpace ℝ (Fin d))) =
        (hyperplaneOfNormal u c : Set (EuclideanSpace ℝ (Fin d))) := by
    by_cases hpos : 0 ≤ inner ℝ u₀ Q.center - c₀
    · exact ⟨u₀, c₀, hu₀, hc₀, hpos, rfl⟩
    · refine ⟨-u₀, -c₀, by rw [norm_neg, hu₀], by rw [inner_neg_left, hc₀],
        by rw [inner_neg_left]; linarith, ?_⟩
      ext x; simp only [SetLike.mem_coe, mem_hyperplaneOfNormal_iff hu₀,
        mem_hyperplaneOfNormal_iff (by rw [norm_neg, hu₀] : ‖-u₀‖ = 1), inner_neg_left, neg_inj]
  obtain ⟨u, c, hu, hcB, hsign, hsetEq⟩ := horient; rw [hsetEq] at hsub
  set t : ℝ := inner ℝ u Q.center - c
  have hQ_lt_t : Q.radius < t := by
    by_contra hle; push Not at hle
    have hz₀_Q : Q.center - t • u ∈ Q.toSet := by
      rw [ClosedBall.mem_toSet_iff, dist_eq_norm, show Q.center - t • u - Q.center = -(t • u)
          by abel, norm_neg, norm_smul, Real.norm_of_nonneg hsign, hu, mul_one]; exact hle
    have hz₀_T : Q.center - t • u ∈ Metric.cthickening ε (hyperplaneOfNormal u c : Set _) := by
      rw [mem_cthickening_hyperplaneOfNormal_iff hu c hε]
      simp [t, inner_sub_right, inner_smul_right, hu, hε]
    exact (hsub hz₀_Q).2 hz₀_T
  have htop : t + Q.radius ≤ B.radius := by
    have hz₁_Q : Q.center + Q.radius • u ∈ Q.toSet := by
      rw [ClosedBall.mem_toSet_iff, dist_eq_norm, show Q.center + Q.radius • u - Q.center =
          Q.radius • u by abel, norm_smul, Real.norm_of_nonneg hQ, hu, mul_one]
    have hinner : inner ℝ u (Q.center + Q.radius • u - B.center) = t + Q.radius := by
      simp [t, inner_sub_right, inner_add_right, inner_smul_right, hu, hcB]; ring
    calc t + Q.radius = inner ℝ u (Q.center + Q.radius • u - B.center) := hinner.symm
      _ ≤ |inner ℝ u (Q.center + Q.radius • u - B.center)| := le_abs_self _
      _ ≤ ‖u‖ * ‖Q.center + Q.radius • u - B.center‖ := abs_real_inner_le_norm _ _
      _ = dist (Q.center + Q.radius • u) B.center := by rw [hu, one_mul, dist_eq_norm]
      _ ≤ B.radius := ClosedBall.mem_toSet_iff.mp (hsub hz₁_Q).1
  have hbot : ε < t - Q.radius := by
    have hz₂_Q : Q.center - Q.radius • u ∈ Q.toSet := by
      rw [ClosedBall.mem_toSet_iff, dist_eq_norm, show Q.center - Q.radius • u - Q.center =
          -(Q.radius • u) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hQ, hu, mul_one]
    have hz₂_notT := (hsub hz₂_Q).2
    rw [mem_cthickening_hyperplaneOfNormal_iff hu c hε, not_le] at hz₂_notT
    have hinner : inner ℝ u (Q.center - Q.radius • u) - c = t - Q.radius := by
      simp [t, inner_sub_right, inner_smul_right, hu]; ring
    rwa [hinner, abs_of_pos (sub_pos.mpr hQ_lt_t)] at hz₂_notT
  linarith

/-- Positive witness: in every positive dimension $d > 0$, there exists a codimension-$1$ affine
hyperplane in $\mathbb{R}^d$. -/
theorem exists_isCodimOneHyperplane (hd : 0 < d) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), IsCodimOneHyperplane L :=
  ⟨hyperplaneOfNormal (firstUnitVec d) 0,
    isCodimOneHyperplane_hyperplaneOfNormal (norm_firstUnitVec hd) 0⟩

/-- Negative witness: in every dimension $d$, the empty affine subspace $\bot$ is not a
codimension-$1$ affine hyperplane. -/
theorem exists_not_isCodimOneHyperplane (d : ℕ) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), ¬ IsCodimOneHyperplane L :=
  ⟨⊥, fun h ↦ by obtain ⟨x, hx⟩ := h.nonempty; exact hx⟩

end AffineHyperplanes

/-! ### Hyperplane absolute game and hyperplane diffuse sets -/

section HyperplaneGameDefs

/-- A move for Alice in the hyperplane absolute game on $\mathbb{R}^d$ (without `Prop` fields). -/
@[ext] structure HyperplaneMove (d : ℕ) where
  /-- The affine subspace chosen by Alice. -/
  subspace : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))
  /-- The thickening radius around `subspace`. -/
  width : ℝ

/-- `HyperplaneMove d` is nontrivial, witnessed by width `0` and width `1` on `⊥`. -/
instance instNontrivialHyperplaneMove (d : ℕ) : Nontrivial (HyperplaneMove d) :=
  ⟨⟨⟨⊥, 0⟩, ⟨⊥, 1⟩, fun h ↦ by have := congrArg HyperplaneMove.width h; norm_num at this⟩⟩

namespace HyperplaneMove
variable {d : ℕ} (A : HyperplaneMove d)
/-- The underlying closed thickening `Metric.cthickening A.width (A.subspace : Set _)`. -/
noncomputable def toSet : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.cthickening A.width (A.subspace : Set (EuclideanSpace ℝ (Fin d)))

theorem toSet_def : A.toSet = Metric.cthickening A.width (A.subspace : Set _) := rfl

@[simp, grind =] theorem mem_toSet_iff {A : HyperplaneMove d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ A.toSet ↔ x ∈ Metric.cthickening A.width (A.subspace : Set _) := .rfl

/-- Every hyperplane move represents a closed subset of $\mathbb{R}^d$. -/
theorem isClosed_toSet : IsClosed A.toSet := Metric.isClosed_cthickening
end HyperplaneMove

variable {d : ℕ}

/-- Alice's move `A` is a legal $\gamma$-hyperplane move inside Bob's ball `B`. -/
def IsLegalHyperplaneMove (γ : ℝ) (B : ClosedBall d) (A : HyperplaneMove d) : Prop :=
  IsCodimOneHyperplane A.subspace ∧ 0 < A.width ∧ A.width ≤ γ * B.radius

@[simp, grind =] theorem isLegalHyperplaneMove_iff (γ : ℝ) (B : ClosedBall d)
    (A : HyperplaneMove d) : IsLegalHyperplaneMove γ B A ↔
      IsCodimOneHyperplane A.subspace ∧ 0 < A.width ∧ A.width ≤ γ * B.radius := .rfl

/-- Bob's move `B'` is a legal $\gamma$-hyperplane reply on $K$ to `(B, A)`. -/
def IsLegalHyperplaneBobMove (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (B : ClosedBall d) (A : HyperplaneMove d) (B' : ClosedBall d) : Prop :=
  IsPosBall B' ∧ B'.center ∈ K ∧ B'.toSet ⊆ B.toSet \ A.toSet ∧ γ * B.radius ≤ B'.radius

@[simp, grind =] theorem isLegalHyperplaneBobMove_iff (K : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (B : ClosedBall d) (A : HyperplaneMove d) (B' : ClosedBall d) :
    IsLegalHyperplaneBobMove K γ B A B' ↔ IsPosBall B' ∧ B'.center ∈ K ∧
      B'.toSet ⊆ B.toSet \ A.toSet ∧ γ * B.radius ≤ B'.radius := .rfl

/-- Full-history strategy for Alice in the hyperplane absolute game on $\mathbb{R}^d$. -/
abbrev HyperplaneAliceStrategy (d : ℕ) :=
  ∀ n : ℕ, (Fin (n + 1) → ClosedBall d) → HyperplaneMove d

/-- Sequence of Alice's responses under `τ` against Bob's sequence `B`. -/
def playHyperplaneAlice (τ : HyperplaneAliceStrategy d) (B : ℕ → ClosedBall d) (n : ℕ) :
    HyperplaneMove d := τ n (fun i : Fin (n + 1) ↦ B i.val)

@[simp, grind =] theorem playHyperplaneAlice_apply (τ : HyperplaneAliceStrategy d)
    (B : ℕ → ClosedBall d) (n : ℕ) :
    playHyperplaneAlice τ B n = τ n (fun i : Fin (n + 1) ↦ B i.val) := rfl

/-- Finite prefix of Alice's responses under `τ` to Bob's length-`(n + 1)` prefix `B`. -/
def prefixHyperplaneAlice (τ : HyperplaneAliceStrategy d) {n : ℕ}
    (B : Fin (n + 1) → ClosedBall d) (k : Fin n) : HyperplaneMove d :=
  τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩)

@[simp, grind =] theorem prefixHyperplaneAlice_apply (τ : HyperplaneAliceStrategy d) {n : ℕ}
    (B : Fin (n + 1) → ClosedBall d) (k : Fin n) :
    prefixHyperplaneAlice τ B k = τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := rfl

section Preds
variable (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
/-- Legality of a finite prefix `(B 0, A 0, ..., A (n - 1), B n)` in the $\gamma$-HAW game. -/
def IsLegalHyperplaneBobPrefix (n : ℕ) (B : Fin (n + 1) → ClosedBall d)
    (A : Fin n → HyperplaneMove d) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ k : Fin n, IsLegalHyperplaneMove γ (B k.castSucc) (A k)) ∧
    (∀ k : Fin n, IsLegalHyperplaneBobMove K γ (B k.castSucc) (A k) (B k.succ))

@[simp, grind =] theorem isLegalHyperplaneBobPrefix_iff (n : ℕ) (B : Fin (n + 1) → ClosedBall d)
    (A : Fin n → HyperplaneMove d) : IsLegalHyperplaneBobPrefix K γ n B A ↔
      IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
        (∀ k : Fin n, IsLegalHyperplaneMove γ (B k.castSucc) (A k)) ∧
        (∀ k : Fin n, IsLegalHyperplaneBobMove K γ (B k.castSucc) (A k) (B k.succ)) := .rfl

/-- Legality of an infinite play `(B, A)` in the $\gamma$-hyperplane absolute game on $K$. -/
def IsLegalHyperplanePlay (B : ℕ → ClosedBall d) (A : ℕ → HyperplaneMove d) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ n : ℕ, IsLegalHyperplaneMove γ (B n) (A n)) ∧
    (∀ n : ℕ, IsLegalHyperplaneBobMove K γ (B n) (A n) (B (n + 1)))

@[simp, grind =] theorem isLegalHyperplanePlay_iff (B : ℕ → ClosedBall d)
    (A : ℕ → HyperplaneMove d) : IsLegalHyperplanePlay K γ B A ↔
      IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ n : ℕ, IsLegalHyperplaneMove γ (B n) (A n)) ∧
        (∀ n : ℕ, IsLegalHyperplaneBobMove K γ (B n) (A n) (B (n + 1))) := .rfl

/-- Alice strategy `τ` is legal for the $\gamma$-hyperplane absolute game on $K$. -/
def IsLegalHyperplaneAliceStrategy (τ : HyperplaneAliceStrategy d) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall d),
    IsLegalHyperplaneBobPrefix K γ n B (prefixHyperplaneAlice τ B) →
      IsLegalHyperplaneMove γ (B (Fin.last n)) (τ n B)

@[simp, grind =] theorem isLegalHyperplaneAliceStrategy_iff (τ : HyperplaneAliceStrategy d) :
    IsLegalHyperplaneAliceStrategy K γ τ ↔ ∀ n B,
      IsLegalHyperplaneBobPrefix K γ n B (prefixHyperplaneAlice τ B) →
        IsLegalHyperplaneMove γ (B (Fin.last n)) (τ n B) := .rfl

/-- Alice strategy `τ` is winning for `(K, γ, S)` in the hyperplane absolute game. -/
def IsWinningHyperplaneAliceStrategy (S : Set (EuclideanSpace ℝ (Fin d)))
    (τ : HyperplaneAliceStrategy d) : Prop :=
  IsLegalHyperplaneAliceStrategy K γ τ ∧ ∀ B : ℕ → ClosedBall d,
    IsLegalHyperplanePlay K γ B (playHyperplaneAlice τ B) → ((⋂ n, (B n).toSet) ∩ S).Nonempty

@[simp, grind =] theorem isWinningHyperplaneAliceStrategy_iff
    (S : Set (EuclideanSpace ℝ (Fin d))) (τ : HyperplaneAliceStrategy d) :
    IsWinningHyperplaneAliceStrategy K γ S τ ↔ IsLegalHyperplaneAliceStrategy K γ τ ∧ ∀ B,
      IsLegalHyperplanePlay K γ B (playHyperplaneAlice τ B) →
        ((⋂ n, (B n).toSet) ∩ S).Nonempty := .rfl
end Preds

/-- `S` is $\gamma$-hyperplane absolute winning on $K$. -/
def IsHyperplaneAbsWinningOn (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ τ : HyperplaneAliceStrategy d, IsWinningHyperplaneAliceStrategy K γ S τ

@[simp, grind =] theorem isHyperplaneAbsWinningOn_iff (K : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) : IsHyperplaneAbsWinningOn K γ S ↔
      ∃ τ : HyperplaneAliceStrategy d, IsWinningHyperplaneAliceStrategy K γ S τ := .rfl

/-- `S` is hyperplane absolute winning (HAW) on $K$ if there exists $\gamma_0 > 0$ such that `S`
is $\gamma$-HAW on $K$ for every $0 < \gamma \le \gamma_0$. -/
def IsHAWOn (K S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → IsHyperplaneAbsWinningOn K γ S

@[simp, grind =] theorem isHAWOn_iff (K S : Set (EuclideanSpace ℝ (Fin d))) : IsHAWOn K S ↔
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → IsHyperplaneAbsWinningOn K γ S := .rfl

/-- A set $E \subseteq \mathbb{R}^d$ is $\gamma$-hyperplane diffuse if $\gamma > 0$ and there
exists $r_0 > 0$ such that $E \cap (B(x, r) \setminus \mathrm{cthickening}\,(\gamma r)\,L) \neq
\varnothing$ for all $x \in E$, $0 < r \le r_0$, and codimension-$1$ hyperplanes $L$. -/
def IsHyperplaneDiffuseWith (γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < γ ∧ ∃ r₀ > 0, ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ E → ∀ ⦃r : ℝ⦄, 0 < r → r ≤ r₀ →
    ∀ ⦃L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))⦄, IsCodimOneHyperplane L →
      (E ∩ (Metric.ball x r \ Metric.cthickening (γ * r) (L : Set _))).Nonempty

@[simp, grind =] theorem isHyperplaneDiffuseWith_iff (γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsHyperplaneDiffuseWith γ E ↔ 0 < γ ∧ ∃ r₀ > 0, ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ E →
      ∀ ⦃r : ℝ⦄, 0 < r → r ≤ r₀ → ∀ ⦃L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))⦄,
        IsCodimOneHyperplane L →
        (E ∩ (Metric.ball x r \ Metric.cthickening (γ * r) (L : Set _))).Nonempty := .rfl

/-- A set $E \subseteq \mathbb{R}^d$ is hyperplane diffuse if it is $\gamma$-hyperplane diffuse
for some $\gamma > 0$. -/
def IsHyperplaneDiffuse (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ γ : ℝ, IsHyperplaneDiffuseWith γ E

@[simp, grind =] theorem isHyperplaneDiffuse_iff (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsHyperplaneDiffuse E ↔ ∃ γ : ℝ, IsHyperplaneDiffuseWith γ E := .rfl

end HyperplaneGameDefs

/-! ### Basic properties of the hyperplane absolute game -/

section BasicHyperplaneGameProps
variable {d : ℕ} {K L E F : Set (EuclideanSpace ℝ (Fin d))} {γ γ' : ℝ}

private lemma isPosBall_hyperplane_prefix {n : ℕ} {B : Fin (n + 1) → ClosedBall d}
    {A : Fin n → HyperplaneMove d} (hpre : IsLegalHyperplaneBobPrefix K γ n B A)
    (i : Fin (n + 1)) : IsPosBall (B i) := by
  cases i using Fin.cases with | zero => exact hpre.1 | succ k => exact (hpre.2.2.2 k).1

private lemma center_hyperplane_prefix_mem {n : ℕ} {B : Fin (n + 1) → ClosedBall d}
    {A : Fin n → HyperplaneMove d} (hpre : IsLegalHyperplaneBobPrefix K γ n B A)
    (i : Fin (n + 1)) : (B i).center ∈ K := by
  cases i using Fin.cases with | zero => exact hpre.2.1 | succ k => exact (hpre.2.2.2 k).2.1

private lemma isPosBall_hyperplane_play {B : ℕ → ClosedBall d} {A : ℕ → HyperplaneMove d}
    (hplay : IsLegalHyperplanePlay K γ B A) : ∀ n, IsPosBall (B n)
  | 0 => hplay.1 | n + 1 => (hplay.2.2.2 n).1

private lemma antitone_hyperplane_play {B : ℕ → ClosedBall d} {A : ℕ → HyperplaneMove d}
    (hplay : IsLegalHyperplanePlay K γ B A) : Antitone (fun n ↦ (B n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (hplay.2.2.2 n).2.2.1.trans Set.sdiff_subset

private lemma nonempty_iInter_hyperplane_play {B : ℕ → ClosedBall d} {A : ℕ → HyperplaneMove d}
    (hplay : IsLegalHyperplanePlay K γ B A) : (⋂ n, (B n).toSet).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ (B n).toSet)
    (fun n ↦ (hplay.2.2.2 n).2.2.1.trans Set.sdiff_subset)
    (fun n ↦ (isPosBall_hyperplane_play hplay n).nonempty_toSet)
    (B 0).isCompact_toSet (fun n ↦ (B n).isClosed_toSet)

private lemma isLegalHyperplaneBobPrefix_of_play {σ : HyperplaneAliceStrategy d}
    {B : ℕ → ClosedBall d} (hplay : IsLegalHyperplanePlay K γ B (playHyperplaneAlice σ B))
    (n : ℕ) : IsLegalHyperplaneBobPrefix K γ n (fun i : Fin (n + 1) ↦ B i.val)
      (prefixHyperplaneAlice σ (fun i : Fin (n + 1) ↦ B i.val)) :=
  ⟨hplay.1, hplay.2.1, fun j ↦ hplay.2.2.1 j.val, fun j ↦ hplay.2.2.2 j.val⟩

private lemma isLegalHyperplanePlay_of_prefixes {σ : HyperplaneAliceStrategy d}
    {B : ℕ → ClosedBall d}
    (hpref : ∀ m : ℕ, IsLegalHyperplaneBobPrefix K γ m (fun i : Fin (m + 1) ↦ B i.val)
      (prefixHyperplaneAlice σ (fun i : Fin (m + 1) ↦ B i.val))) :
    IsLegalHyperplanePlay K γ B (playHyperplaneAlice σ B) :=
  ⟨(hpref 0).1, (hpref 0).2.1, fun m ↦ (hpref (m + 1)).2.2.1 (Fin.last m),
    fun m ↦ (hpref (m + 1)).2.2.2 (Fin.last m)⟩

/-- $\gamma$-hyperplane absolute winning is upward-closed under target set inclusion. -/
theorem IsHyperplaneAbsWinningOn.mono_set (hE : IsHyperplaneAbsWinningOn K γ E) (hEF : E ⊆ F) :
    IsHyperplaneAbsWinningOn K γ F :=
  let ⟨τ, hleg, hwin⟩ := hE
  ⟨τ, hleg, fun B hplay ↦ (hwin B hplay).mono (Set.inter_subset_inter_right _ hEF)⟩

/-- Hyperplane absolute winning is upward-closed under target set inclusion. -/
theorem IsHAWOn.mono_set (hE : IsHAWOn K E) (hEF : E ⊆ F) : IsHAWOn K F :=
  let ⟨γ₀, hγ₀, h⟩ := hE; ⟨γ₀, hγ₀, fun γ hγ0 hγγ₀ ↦ (h γ hγ0 hγγ₀).mono_set hEF⟩

/-- **Monotonicity in $\gamma$**: increasing $\gamma' \le \gamma$ preserves $\gamma$-HAW. -/
theorem IsHyperplaneAbsWinningOn.mono_gamma (hle : γ' ≤ γ)
    (hE : IsHyperplaneAbsWinningOn K γ' E) : IsHyperplaneAbsWinningOn K γ E := by
  obtain ⟨τ, hleg, hwin⟩ := hE
  have hpref_down : ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall d),
      IsLegalHyperplaneBobPrefix K γ n B (prefixHyperplaneAlice τ B) →
      IsLegalHyperplaneBobPrefix K γ' n B (prefixHyperplaneAlice τ B) := by
    intro n; induction n with
    | zero => intro B hpre; exact ⟨hpre.1, hpre.2.1, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    | succ n ih =>
      intro B hpre; let Binit : Fin (n + 1) → ClosedBall d := fun i ↦ B i.castSucc
      have hpre'_init := ih Binit
        ⟨hpre.1, hpre.2.1, fun k ↦ hpre.2.2.1 k.castSucc, fun k ↦ hpre.2.2.2 k.castSucc⟩
      have hAn := hleg n Binit hpre'_init; have hBn1_γ := hpre.2.2.2 (Fin.last n)
      have hBn1 : IsLegalHyperplaneBobMove K γ' (Binit (Fin.last n)) (τ n Binit)
          (B (Fin.last n).succ) :=
        ⟨hBn1_γ.1, hBn1_γ.2.1, hBn1_γ.2.2.1, (mul_le_mul_of_nonneg_right hle
          (isPosBall_hyperplane_prefix hpre'_init (Fin.last n)).radius_nonneg).trans hBn1_γ.2.2.2⟩
      refine ⟨hpre.1, hpre.2.1, fun k ↦ ?_, fun k ↦ ?_⟩
      · cases k using Fin.lastCases with | last => exact hAn | cast j => exact hpre'_init.2.2.1 j
      · cases k using Fin.lastCases with | last => exact hBn1 | cast j => exact hpre'_init.2.2.2 j
  refine ⟨τ, fun n B hpre ↦ ?_, fun B hplay ↦ ?_⟩
  · have hm := hleg n B (hpref_down n B hpre)
    exact ⟨hm.1, hm.2.1, hm.2.2.trans (mul_le_mul_of_nonneg_right hle
      (isPosBall_hyperplane_prefix hpre (Fin.last n)).radius_nonneg)⟩
  · exact hwin B (isLegalHyperplanePlay_of_prefixes fun n ↦
      hpref_down n _ (isLegalHyperplaneBobPrefix_of_play hplay n))

/-- `E` is hyperplane absolute winning on $K$ iff it is $\gamma$-HAW on $K$ for every $\gamma > 0$.
-/
theorem isHAWOn_iff_forall :
    IsHAWOn K E ↔ ∀ γ : ℝ, 0 < γ → IsHyperplaneAbsWinningOn K γ E := by
  refine ⟨fun ⟨γ₀, hγ₀, h⟩ γ hγ0 ↦ ?_, fun h ↦ ⟨1 / 4, by norm_num, fun γ hγ0 _ ↦ h γ hγ0⟩⟩
  exact (h (min γ γ₀) (lt_min hγ0 hγ₀) (min_le_right γ γ₀)).mono_gamma (min_le_left γ γ₀)

/-- **Subset transfer of $\gamma$-HAW**: if $K \subseteq L$ and $E$ is $\gamma$-HAW on $L$, then
$E$ is $\gamma$-HAW on $K$. -/
theorem IsHyperplaneAbsWinningOn.mono_support (hKL : K ⊆ L)
    (hE : IsHyperplaneAbsWinningOn L γ E) : IsHyperplaneAbsWinningOn K γ E := by
  obtain ⟨τ, hleg, hwin⟩ := hE
  refine ⟨τ, fun n B hpre ↦ hleg n B ⟨hpre.1, hKL hpre.2.1, hpre.2.2.1, fun k ↦
      let hBk := hpre.2.2.2 k; ⟨hBk.1, hKL hBk.2.1, hBk.2.2.1, hBk.2.2.2⟩⟩,
    fun B hplay ↦ hwin B ⟨hplay.1, hKL hplay.2.1, hplay.2.2.1, fun n ↦
      let hBn := hplay.2.2.2 n; ⟨hBn.1, hKL hBn.2.1, hBn.2.2.1, hBn.2.2.2⟩⟩⟩

/-- **Subset transfer of HAW**: if $K \subseteq L$ and $E$ is hyperplane absolute winning on $L$,
then $E$ is hyperplane absolute winning on $K$. -/
theorem IsHAWOn.mono_support (hKL : K ⊆ L) (hE : IsHAWOn L E) : IsHAWOn K E :=
  let ⟨γ₀, hγ₀, h⟩ := hE; ⟨γ₀, hγ₀, fun γ hγ0 hγγ₀ ↦ (h γ hγ0 hγγ₀).mono_support hKL⟩

/-- In every positive dimension $d > 0$, `Set.univ` is hyperplane absolute winning on any set $K$.
-/
theorem isHAWOn_univ (hd : 0 < d) (K : Set (EuclideanSpace ℝ (Fin d))) : IsHAWOn K Set.univ := by
  rw [isHAWOn_iff_forall]; intro γ hγ0
  refine ⟨fun n B ↦ ⟨hyperplaneOfNormal (firstUnitVec d) 0, γ * (B (Fin.last n)).radius⟩,
    fun n B hpre ↦ ⟨isCodimOneHyperplane_hyperplaneOfNormal (norm_firstUnitVec hd) 0,
      mul_pos hγ0 (isPosBall_hyperplane_prefix hpre (Fin.last n)).radius_pos, le_rfl⟩,
    fun B hplay ↦ ?_⟩
  simpa only [Set.inter_univ] using nonempty_iInter_hyperplane_play hplay

end BasicHyperplaneGameProps

/-! ### Transfer from HAW to Schmidt winning on hyperplane diffuse sets -/

section HAWToSchmidt

private lemma hyperplaneStrategy_congr {d : ℕ} (τ : HyperplaneAliceStrategy d)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {B₁ : Fin (m₁ + 1) → ClosedBall d} {B₂ : Fin (m₂ + 1) → ClosedBall d}
    (hB : ∀ i : ℕ, (h1 : i < m₁ + 1) → (h2 : i < m₂ + 1) → B₁ ⟨i, h1⟩ = B₂ ⟨i, h2⟩) :
    τ m₁ B₁ = τ m₂ B₂ := by subst hm; congr 1; funext i; exact hB i.val i.isLt i.isLt

private lemma isLegalHyperplaneBobPrefix_congr {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ} (τ : HyperplaneAliceStrategy d)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {B₁ : Fin (m₁ + 1) → ClosedBall d} {B₂ : Fin (m₂ + 1) → ClosedBall d}
    (hB : ∀ i : ℕ, (h1 : i < m₁ + 1) → (h2 : i < m₂ + 1) → B₁ ⟨i, h1⟩ = B₂ ⟨i, h2⟩)
    (h1 : IsLegalHyperplaneBobPrefix K γ m₁ B₁ (prefixHyperplaneAlice τ B₁)) :
    IsLegalHyperplaneBobPrefix K γ m₂ B₂ (prefixHyperplaneAlice τ B₂) := by
  subst hm; have hEq : B₁ = B₂ := funext fun i ↦ hB i.val i.isLt i.isLt; exact hEq ▸ h1

private lemma radius_of_isLegalBobPrefix {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall d} {A : Fin n → ClosedBall d}
    (hpre : IsLegalBobPrefix K α β n B A) (i : Fin (n + 1)) :
    (B i).radius = (α * β) ^ i.val * (B 0).radius := by
  rcases i with ⟨v, hv⟩; induction v with
  | zero => simp
  | succ j ih =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hv
    change (B (⟨j, hj⟩ : Fin n).succ).radius = _
    rw [(hpre.2.2.2 ⟨j, hj⟩).2.2.2, (hpre.2.2.1 ⟨j, hj⟩).2.2.2,
      show (⟨j, hj⟩ : Fin n).castSucc = ⟨j, lt_trans (Nat.lt_succ_self j) hv⟩ from rfl,
      ih (lt_trans (Nat.lt_succ_self j) hv), pow_succ]; ring

/-- **BFKRW transfer theorem**: if $K \subseteq \mathbb{R}^d$ is hyperplane diffuse and $E$ is
hyperplane absolute winning on $K$, then $E$ is winning on $K$. -/
theorem IsHAWOn.isWinningOn {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK_diff : IsHyperplaneDiffuse K) (hE : IsHAWOn K E) : IsWinningOn K E := by
  classical
  obtain ⟨γK, hγK0, r₀, hr₀, hdiff⟩ := hK_diff
  let α : ℝ := min (γK / 4) (1 / 4)
  have hα0 : 0 < α := lt_min (by positivity) (by norm_num)
  have hα_le_γK : α ≤ γK / 4 := min_le_left _ _; have hα_le_q : α ≤ 1 / 4 := min_le_right _ _
  have hα1 : α < 1 := by linarith
  refine ⟨α, hα0, hα1, fun β hβ0 hβ1 ↦ ?_⟩
  let γ : ℝ := α * β; have hγ0 : 0 < γ := mul_pos hα0 hβ0
  have hγ1 : γ < 1 := (mul_lt_of_lt_one_left hβ0 hα1).trans hβ1
  obtain ⟨τH, hτH_leg, hτH_win⟩ := (isHAWOn_iff_forall.mp hE) γ hγ0
  have hexN : ∀ r : ℝ, ∃ N : ℕ, γ ^ N * r ≤ r₀ := fun r ↦ by
    have htend : Tendsto (fun N : ℕ ↦ γ ^ N * r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const r
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hr₀)).exists; exact ⟨N, hN.le⟩
  let startRound : ℝ → ℕ := fun r ↦ Nat.find (hexN r)
  have hstart_spec : ∀ r : ℝ, γ ^ (startRound r) * r ≤ r₀ := fun r ↦ Nat.find_spec (hexN r)
  let shiftPrefix : ∀ {n : ℕ} (N : ℕ) (hNn : N ≤ n),
      (Fin (n + 1) → ClosedBall d) → (Fin (n - N + 1) → ClosedBall d) :=
    fun N hNn B i ↦ B ⟨N + i.val, by omega⟩
  have hr_pos : ∀ {Bcur : ClosedBall d}, IsPosBall Bcur → 0 < (1 - α) * Bcur.radius :=
    fun h ↦ mul_pos (by linarith) h.radius_pos
  have hr_le : ∀ {Bcur : ClosedBall d}, IsPosBall Bcur → Bcur.radius ≤ r₀ →
      (1 - α) * Bcur.radius ≤ r₀ := fun h1 h2 ↦ by nlinarith [h1.radius_pos]
  let diffuseChoice : ClosedBall d → HyperplaneMove d → ClosedBall d := fun Bcur H ↦
    if hcond : IsPosBall Bcur ∧ Bcur.center ∈ K ∧ Bcur.radius ≤ r₀ ∧
        IsLegalHyperplaneMove γ Bcur H then
      ⟨(hdiff hcond.2.1 (hr_pos hcond.1) (hr_le hcond.1 hcond.2.2.1) hcond.2.2.2.1).choose,
        α * Bcur.radius⟩
    else ⟨Bcur.center, α * Bcur.radius⟩
  have hdiffuse_spec : ∀ (Bcur : ClosedBall d) (H : HyperplaneMove d),
      IsPosBall Bcur → Bcur.center ∈ K → Bcur.radius ≤ r₀ → IsLegalHyperplaneMove γ Bcur H →
      IsLegalMove K α Bcur (diffuseChoice Bcur H) ∧ Disjoint (diffuseChoice Bcur H).toSet H.toSet :=
    fun Bcur H hpos hmem hrad hH ↦ by
      have hcond : IsPosBall Bcur ∧ Bcur.center ∈ K ∧ Bcur.radius ≤ r₀ ∧
          IsLegalHyperplaneMove γ Bcur H := ⟨hpos, hmem, hrad, hH⟩
      rw [show diffuseChoice Bcur H =
        ⟨(hdiff hcond.2.1 (hr_pos hcond.1) (hr_le hcond.1 hcond.2.2.1) hcond.2.2.2.1).choose,
          α * Bcur.radius⟩ from dite_eq_left hcond]
      have hy := (hdiff hcond.2.1 (hr_pos hcond.1) (hr_le hcond.1 hcond.2.2.1)
        hcond.2.2.2.1).choose_spec
      refine ⟨⟨mul_pos hα0 hpos.radius_pos, hy.1,
        ClosedBall.toSet_subset_toSet_of_dist_add_le (by
          have := Metric.mem_ball.mp hy.2.1; change dist _ Bcur.center + α * Bcur.radius ≤ _
          linarith), rfl⟩, ?_⟩
      have hε_le : H.width ≤ α * Bcur.radius := hH.2.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα0.le hβ1.le) hpos.radius_nonneg)
      have h2 : α * Bcur.radius ≤ (γK / 4) * Bcur.radius :=
        mul_le_mul_of_nonneg_right hα_le_γK hpos.radius_nonneg
      have h3 : (γK / 2) * Bcur.radius ≤ γK * ((1 - α) * Bcur.radius) :=
        (mul_le_mul_of_nonneg_right (by nlinarith : γK / 2 ≤ γK * (1 - α))
          hpos.radius_nonneg).trans_eq (mul_assoc _ _ _)
      exact disjoint_closedBall_cthickening_of_notMem hH.1.nonempty
        (mul_nonneg hγK0.le (hr_pos hpos).le) hH.2.1.le hy.2.2 (by linarith)
  let τS : AliceStrategy d := fun n B ↦
    let N := startRound (B 0).radius
    if hNn : N ≤ n then diffuseChoice (B (Fin.last n)) (τH (n - N) (shiftPrefix N hNn B))
    else ⟨(B (Fin.last n)).center, α * (B (Fin.last n)).radius⟩
  have hconcentric : ∀ {P : ClosedBall d}, IsPosBall P → P.center ∈ K →
      IsLegalMove K α P ⟨P.center, α * P.radius⟩ := fun hP hK ↦
    ⟨mul_pos hα0 hP.radius_pos, hK,
      Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hP.radius_nonneg hα1.le), rfl⟩
  have hinv : ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall d),
      IsLegalBobPrefix K α β n B (prefixAlice τS B) →
      (∀ (hNn : startRound (B 0).radius ≤ n),
        IsLegalHyperplaneBobPrefix K γ (n - startRound (B 0).radius)
          (shiftPrefix (startRound (B 0).radius) hNn B)
          (prefixHyperplaneAlice τH (shiftPrefix (startRound (B 0).radius) hNn B))) ∧
      IsLegalMove K α (B (Fin.last n)) (τS n B) ∧
      (∀ (hNn : startRound (B 0).radius ≤ n),
        Disjoint (τS n B).toSet (τH (n - startRound (B 0).radius)
          (shiftPrefix (startRound (B 0).radius) hNn B)).toSet) := by
    intro n; induction n with
    | zero =>
      intro B hpre
      by_cases hN0 : startRound (B 0).radius ≤ 0
      · have hN_eq : startRound (B 0).radius = 0 := Nat.le_zero.mp hN0
        have hrad_le : (B 0).radius ≤ r₀ := by
          have := hstart_spec (B 0).radius; rwa [hN_eq, pow_zero, one_mul] at this
        have hpreH : IsLegalHyperplaneBobPrefix K γ (0 - startRound (B 0).radius)
            (shiftPrefix (startRound (B 0).radius) hN0 B)
            (prefixHyperplaneAlice τH (shiftPrefix (startRound (B 0).radius) hN0 B)) :=
          ⟨by dsimp [shiftPrefix]; simp only [hN_eq]; exact hpre.1,
           by dsimp [shiftPrefix]; simp only [hN_eq]; exact hpre.2.1,
           fun k ↦ absurd k.isLt (by omega), fun k ↦ absurd k.isLt (by omega)⟩
        have hH_leg := hτH_leg (0 - startRound (B 0).radius) _ hpreH
        rw [show shiftPrefix (startRound (B 0).radius) hN0 B
            (Fin.last (0 - startRound (B 0).radius)) = B (Fin.last 0) by
          dsimp only [shiftPrefix]; congr 1; ext; simp [hN_eq]] at hH_leg
        have hstep := hdiffuse_spec (B (Fin.last 0)) _ hpre.1 hpre.2.1 hrad_le hH_leg
        have hτS_eq : τS 0 B = diffuseChoice (B (Fin.last 0))
            (τH (0 - startRound (B 0).radius) (shiftPrefix (startRound (B 0).radius) hN0 B)) :=
          dite_eq_left hN0
        exact ⟨fun _ ↦ hpreH, hτS_eq ▸ hstep.1, fun _ ↦ hτS_eq ▸ hstep.2⟩
      · refine ⟨fun h ↦ absurd h hN0, ?_, fun h ↦ absurd h hN0⟩
        rw [show τS 0 B = ⟨(B (Fin.last 0)).center, α * (B (Fin.last 0)).radius⟩ from
          dite_eq_right hN0]; exact hconcentric hpre.1 hpre.2.1
    | succ n ih =>
      intro B hpre; let Binit : Fin (n + 1) → ClosedBall d := fun i ↦ B i.castSucc
      obtain ⟨hpreH_prev, hA_prev, hdisj_prev⟩ := ih Binit
        ⟨hpre.1, hpre.2.1, fun k ↦ hpre.2.2.1 k.castSucc, fun k ↦ hpre.2.2.2 k.castSucc⟩
      have hBcur_pos : IsPosBall (B (Fin.last (n + 1))) := (hpre.2.2.2 (Fin.last n)).1
      have hBcur_mem : (B (Fin.last (n + 1))).center ∈ K := (hpre.2.2.2 (Fin.last n)).2.1
      by_cases hNn1 : startRound (B 0).radius ≤ n + 1
      · have hrad_le : (B (Fin.last (n + 1))).radius ≤ r₀ := by
          rw [radius_of_isLegalBobPrefix hpre (Fin.last (n + 1)), Fin.val_last]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ0.le hγ1.le hNn1)
            hpre.1.radius_nonneg).trans (hstart_spec (B 0).radius)
        have hpreH : IsLegalHyperplaneBobPrefix K γ (n + 1 - startRound (B 0).radius)
            (shiftPrefix (startRound (B 0).radius) hNn1 B)
            (prefixHyperplaneAlice τH (shiftPrefix (startRound (B 0).radius) hNn1 B)) := by
          by_cases hNn : startRound (B 0).radius ≤ n
          · have hprev := hpreH_prev hNn; let m := n - startRound (B 0).radius
            have hH_prev_leg := hτH_leg m (shiftPrefix (startRound (B 0).radius) hNn Binit) hprev
            have hdisj_n := hdisj_prev hNn; have hBn1_S := hpre.2.2.2 (Fin.last n)
            change IsLegalMove K β (τS n Binit) (B (Fin.last (n + 1))) at hBn1_S
            refine ⟨hprev.1, hprev.2.1, fun k ↦ ?_, fun k ↦ ?_⟩
            · by_cases hk : k.val < m
              · exact hprev.2.2.1 ⟨k.val, hk⟩
              · have hkm : k.val = m := by have := k.isLt; omega
                rw [prefixHyperplaneAlice_apply, hyperplaneStrategy_congr τH hkm
                    (B₂ := shiftPrefix (startRound (B 0).radius) hNn Binit) fun _ _ _ ↦ rfl,
                  show shiftPrefix (startRound (B 0).radius) hNn1 B k.castSucc =
                    shiftPrefix (startRound (B 0).radius) hNn Binit (Fin.last m) by
                    dsimp only [shiftPrefix, Binit]; congr 1; ext; simp [hkm]]
                exact hH_prev_leg
            · by_cases hk : k.val < m
              · exact hprev.2.2.2 ⟨k.val, hk⟩
              · have hkm : k.val = m := by have := k.isLt; omega
                rw [prefixHyperplaneAlice_apply, hyperplaneStrategy_congr τH hkm
                    (B₂ := shiftPrefix (startRound (B 0).radius) hNn Binit) fun _ _ _ ↦ rfl,
                  show shiftPrefix (startRound (B 0).radius) hNn1 B k.castSucc = Binit (Fin.last n)
                    by dsimp only [shiftPrefix, Binit]; congr 1; ext; simp [hkm, m]; omega,
                  show shiftPrefix (startRound (B 0).radius) hNn1 B k.succ = B (Fin.last (n + 1))
                    by dsimp only [shiftPrefix]; congr 1; ext; simp [hkm, m]; omega]
                refine ⟨hBn1_S.1, hBn1_S.2.1, fun z hz ↦
                  ⟨hA_prev.2.2.1 (hBn1_S.2.2.1 hz),
                    Set.disjoint_left.mp hdisj_n (hBn1_S.2.2.1 hz)⟩, ?_⟩
                rw [hBn1_S.2.2.2, hA_prev.2.2.2]; dsimp only [γ]; linarith
          · have hNeq : startRound (B 0).radius = n + 1 := by omega
            have hidx : (⟨startRound (B 0).radius +
                (0 : Fin (n + 1 - startRound (B 0).radius + 1)).val, by omega⟩ : Fin (n + 2)) =
                Fin.last (n + 1) := by ext; simp [hNeq]
            refine ⟨by dsimp only [shiftPrefix]; rw [hidx]; exact hBcur_pos,
              by dsimp only [shiftPrefix]; rw [hidx]; exact hBcur_mem,
              fun k ↦ absurd k.isLt (by omega), fun k ↦ absurd k.isLt (by omega)⟩
        have hH_leg := hτH_leg (n + 1 - startRound (B 0).radius) _ hpreH
        rw [show shiftPrefix (startRound (B 0).radius) hNn1 B
            (Fin.last (n + 1 - startRound (B 0).radius)) = B (Fin.last (n + 1)) by
          dsimp only [shiftPrefix]; congr 1; ext; simp; omega] at hH_leg
        have hstep := hdiffuse_spec (B (Fin.last (n + 1))) _ hBcur_pos hBcur_mem hrad_le hH_leg
        have hτS_eq : τS (n + 1) B = diffuseChoice (B (Fin.last (n + 1)))
            (τH (n + 1 - startRound (B 0).radius)
              (shiftPrefix (startRound (B 0).radius) hNn1 B)) := dite_eq_left hNn1
        exact ⟨fun _ ↦ hpreH, hτS_eq ▸ hstep.1, fun _ ↦ hτS_eq ▸ hstep.2⟩
      · refine ⟨fun h ↦ absurd h hNn1, ?_, fun h ↦ absurd h hNn1⟩
        rw [show τS (n + 1) B = ⟨(B (Fin.last (n + 1))).center, α * (B (Fin.last (n + 1))).radius⟩
          from dite_eq_right hNn1]; exact hconcentric hBcur_pos hBcur_mem
  refine ⟨τS, fun n B hpre ↦ (hinv n B hpre).2.1, fun B hplay ↦ ?_⟩
  let N := startRound (B 0).radius; let Btail : ℕ → ClosedBall d := fun m ↦ B (N + m)
  have hpref_all : ∀ m : ℕ, IsLegalHyperplaneBobPrefix K γ m (fun i : Fin (m + 1) ↦ Btail i.val)
      (prefixHyperplaneAlice τH (fun i : Fin (m + 1) ↦ Btail i.val)) := fun m ↦
    isLegalHyperplaneBobPrefix_congr τH (Nat.add_sub_cancel_left N m) (fun _ _ _ ↦ rfl)
      ((hinv (N + m) (fun i : Fin (N + m + 1) ↦ B i.val)
        ⟨hplay.1, hplay.2.1, fun k ↦ hplay.2.2.1 k.val, fun k ↦ hplay.2.2.2 k.val⟩).1
        (Nat.le_add_right N m))
  obtain ⟨x, hx_inter, hxE⟩ := hτH_win Btail (isLegalHyperplanePlay_of_prefixes hpref_all)
  have hinter_eq : (⋂ m, (Btail m).toSet) = ⋂ n, (B n).toSet := by
    ext z; simp only [Set.mem_iInter, Btail]
    exact ⟨fun h n ↦ hplay.antitone_bob (Nat.le_add_left n N) (by simpa [add_comm] using h n),
      fun h m ↦ h (N + m)⟩
  rw [hinter_eq, hplay.iInter_bob_eq_singleton hγ1] at hx_inter
  rw [hplay.iInter_bob_eq_singleton hγ1, Set.singleton_subset_iff]
  exact Set.mem_singleton_iff.mp hx_inter ▸ hxE

/-- On any nonempty hyperplane diffuse set $K$, the empty set is never hyperplane absolute winning.
-/
theorem IsHyperplaneDiffuse.not_isHAWOn_empty {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_diff : IsHyperplaneDiffuse K) : ¬ IsHAWOn K ∅ :=
  fun hHAW ↦ not_isWinningOn_empty hK_ne (hHAW.isWinningOn hK_diff)

end HAWToSchmidt

/-! ### Countable intersection of hyperplane absolute winning sets -/

section HAWCountableIntersection

private def hypScheduleIdx (k m : ℕ) : ℕ := 2 ^ k * (2 * m + 1) - 1

private lemma hypScheduleIdx_add_one (k m : ℕ) : hypScheduleIdx k m + 1 = 2 ^ k * (2 * m + 1) := by
  have : 1 ≤ 2 ^ k * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos _)
  dsimp [hypScheduleIdx]; omega

private lemma hypScheduleIdx_succ (k m : ℕ) :
    hypScheduleIdx k (m + 1) = hypScheduleIdx k m + 2 ^ (k + 1) := by
  have h1 := hypScheduleIdx_add_one k (m + 1); have h2 := hypScheduleIdx_add_one k m
  have : 2 ^ k * (2 * (m + 1) + 1) = 2 ^ k * (2 * m + 1) + 2 ^ (k + 1) := by ring
  omega

private lemma hypScheduleIdx_strictMono (k : ℕ) : StrictMono (hypScheduleIdx k) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [hypScheduleIdx_succ]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos (k + 1))

private lemma hypScheduleIdx_zero (m : ℕ) : hypScheduleIdx 0 m = 2 * m := by
  dsimp [hypScheduleIdx]; omega

private def hypTwoAdicSplit : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then let p := hypTwoAdicSplit ((n + 1) / 2); (p.1 + 1, p.2) else (0, n / 2)

private lemma hypTwoAdicSplit_spec (N : ℕ) (hN : 0 < N) :
    2 ^ (hypTwoAdicSplit N).1 * (2 * (hypTwoAdicSplit N).2 + 1) = N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ n =>
      rw [hypTwoAdicSplit]; by_cases he : (n + 1) % 2 = 0
      · simp only [he, ↓reduceIte]
        have hih := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by decide)) (by omega)
        rw [pow_succ', mul_assoc, hih]; omega
      · simp only [he, ↓reduceIte, pow_zero, one_mul]; omega

private lemma hypTwoAdicSplit_mul_odd (k m : ℕ) :
    hypTwoAdicSplit (2 ^ k * (2 * m + 1)) = (k, m) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul, hypTwoAdicSplit]
    simp only [show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte]; ext <;> simp
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have hev : (2 ^ (k + 1) * (2 * m + 1)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : 2 ^ (k + 1) * (2 * m + 1) / 2 = 2 ^ k * (2 * m + 1) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by decide)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hpos
    rw [show 2 ^ (k + 1) * (2 * m + 1) = n + 1 by omega, hypTwoAdicSplit,
      show n + 1 = 2 ^ (k + 1) * (2 * m + 1) by omega]; simp only [hev, ↓reduceIte, hdiv, ih]

private def hypSched (n : ℕ) : ℕ × ℕ := hypTwoAdicSplit (n + 1)

private lemma hypScheduleIdx_sched (n : ℕ) : hypScheduleIdx (hypSched n).1 (hypSched n).2 = n := by
  have := hypScheduleIdx_add_one (hypSched n).1 (hypSched n).2
  have := hypTwoAdicSplit_spec (n + 1) (Nat.succ_pos n); dsimp [hypSched] at *; omega

private lemma hypSched_scheduleIdx (k m : ℕ) : hypSched (hypScheduleIdx k m) = (k, m) := by
  dsimp [hypSched]; rw [hypScheduleIdx_add_one]; exact hypTwoAdicSplit_mul_odd k m

private lemma hyperplane_prefix_subset_of_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall d} {A : Fin n → HyperplaneMove d}
    (hpre : IsLegalHyperplaneBobPrefix K γ n B A) {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    (B j).toSet ⊆ (B i).toSet := by
  rcases i with ⟨u, hu⟩; rcases j with ⟨v, hv⟩; dsimp only at hij
  induction v, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m hm ih =>
    exact ((hpre.2.2.2 ⟨m, Nat.lt_of_succ_lt_succ hv⟩).2.2.1.trans Set.sdiff_subset).trans
      (ih (lt_trans (Nat.lt_succ_self m) hv))

private lemma hyperplane_prefix_radius_ge {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ}
    (hγ0 : 0 ≤ γ) {n : ℕ} {B : Fin (n + 1) → ClosedBall d} {A : Fin n → HyperplaneMove d}
    (hpre : IsLegalHyperplaneBobPrefix K γ n B A) {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    γ ^ (j.val - i.val) * (B i).radius ≤ (B j).radius := by
  rcases i with ⟨u, hu⟩; rcases j with ⟨v, hv⟩; dsimp only at hij ⊢
  induction v, hij using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show m + 1 - u = (m - u) + 1 by omega, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (lt_trans (Nat.lt_succ_self m) hv)) hγ0).trans
      (hpre.2.2.2 ⟨m, Nat.lt_of_succ_lt_succ hv⟩).2.2.2

private noncomputable def interleaveHyperplaneStrategy {d : ℕ} (γ : ℝ)
    (τ : ℕ → HyperplaneAliceStrategy d) : HyperplaneAliceStrategy d := fun n B ↦
  match h : (hypSched n).1 with
  | 0 =>
    ⟨hyperplaneOfNormal (firstUnitVec d) (inner ℝ (firstUnitVec d) (B (Fin.last n)).center),
      γ * (B (Fin.last n)).radius⟩
  | k + 1 =>
    τ k (hypSched n).2 fun i : Fin ((hypSched n).2 + 1) ↦
      B ⟨hypScheduleIdx (k + 1) i.val, Nat.lt_succ_of_le (by
        have hle := (hypScheduleIdx_strictMono (k + 1)).monotone (Nat.lt_succ_iff.mp i.isLt)
        have hEq := hypScheduleIdx_sched n; rw [h] at hEq; exact hle.trans_eq hEq)⟩

private lemma hyperplaneStrategy_eval_eq {d : ℕ} (τ : ℕ → HyperplaneAliceStrategy d)
    {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    {B₁ : Fin (m₁ + 1) → ClosedBall d} {B₂ : Fin (m₂ + 1) → ClosedBall d}
    (hB : ∀ i : ℕ, (h1 : i < m₁ + 1) → (h2 : i < m₂ + 1) → B₁ ⟨i, h1⟩ = B₂ ⟨i, h2⟩) :
    τ k₁ m₁ B₁ = τ k₂ m₂ B₂ := by
  subst hk; subst hm; congr 1; funext i; exact hB i.val i.isLt i.isLt

private lemma interleaveHyperplaneStrategy_at_zero {d : ℕ} (γ : ℝ)
    (τ : ℕ → HyperplaneAliceStrategy d) (m : ℕ)
    (B : Fin (hypScheduleIdx 0 m + 1) → ClosedBall d) :
    interleaveHyperplaneStrategy γ τ (hypScheduleIdx 0 m) B =
      ⟨hyperplaneOfNormal (firstUnitVec d)
        (inner ℝ (firstUnitVec d) (B (Fin.last (hypScheduleIdx 0 m))).center),
        γ * (B (Fin.last (hypScheduleIdx 0 m))).radius⟩ := by
  dsimp only [interleaveHyperplaneStrategy]
  have hk : (hypSched (hypScheduleIdx 0 m)).1 = 0 := congrArg Prod.fst (hypSched_scheduleIdx 0 m)
  split
  · rfl
  · rename_i k hk'; exact absurd (hk.symm.trans hk') (Nat.zero_ne_add_one k)

private lemma playHyperplaneAlice_interleave_even {d : ℕ} (γ : ℝ)
    (τ : ℕ → HyperplaneAliceStrategy d) (B : ℕ → ClosedBall d) (m : ℕ) :
    playHyperplaneAlice (interleaveHyperplaneStrategy γ τ) B (2 * m) =
      ⟨hyperplaneOfNormal (firstUnitVec d) (inner ℝ (firstUnitVec d) (B (2 * m)).center),
        γ * (B (2 * m)).radius⟩ := by
  rw [playHyperplaneAlice_apply,
    hyperplaneStrategy_congr (interleaveHyperplaneStrategy γ τ) (hypScheduleIdx_zero m).symm
      (B₂ := fun i : Fin (hypScheduleIdx 0 m + 1) ↦ B i.val) (fun _ _ _ ↦ rfl),
    interleaveHyperplaneStrategy_at_zero]
  simp only [Fin.val_last, hypScheduleIdx_zero]

private lemma interleaveHyperplaneStrategy_at_succ {d : ℕ} (γ : ℝ)
    (τ : ℕ → HyperplaneAliceStrategy d) (k m : ℕ)
    (B : Fin (hypScheduleIdx (k + 1) m + 1) → ClosedBall d) :
    interleaveHyperplaneStrategy γ τ (hypScheduleIdx (k + 1) m) B =
      τ k m (fun i : Fin (m + 1) ↦ B ⟨hypScheduleIdx (k + 1) i.val,
        Nat.lt_succ_of_le ((hypScheduleIdx_strictMono (k + 1)).monotone
          (Nat.lt_succ_iff.mp i.isLt))⟩) := by
  dsimp only [interleaveHyperplaneStrategy]
  have hs := hypSched_scheduleIdx (k + 1) m
  have hk : (hypSched (hypScheduleIdx (k + 1) m)).1 = k + 1 := congrArg Prod.fst hs
  split
  · rename_i h0; exact absurd (hk.symm.trans h0) (Nat.succ_ne_zero k)
  · rename_i k' hk'; have hkk : k' = k := Nat.succ.inj (hk'.symm.trans hk)
    exact hyperplaneStrategy_eval_eq τ hkk (congrArg Prod.snd hs) fun i _ _ ↦ by
      congr 1; ext; dsimp only; rw [hkk]

private lemma interleave_subprefix_legal {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ} (hγ0 : 0 < γ)
    {τ : ℕ → HyperplaneAliceStrategy d}
    (hτ_leg : ∀ k, IsLegalHyperplaneAliceStrategy K (γ ^ (2 ^ (k + 2))) (τ k))
    {n : ℕ} {B : Fin (n + 1) → ClosedBall d}
    (hpre : IsLegalHyperplaneBobPrefix K γ n B
      (prefixHyperplaneAlice (interleaveHyperplaneStrategy γ τ) B))
    (k m : ℕ) (hkm : hypScheduleIdx (k + 1) m = n) :
    IsLegalHyperplaneBobPrefix K (γ ^ (2 ^ (k + 2))) m
      (fun i : Fin (m + 1) ↦ B ⟨hypScheduleIdx (k + 1) i.val, Nat.lt_succ_of_le
        (((hypScheduleIdx_strictMono (k + 1)).monotone (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)
      (prefixHyperplaneAlice (τ k) (fun i : Fin (m + 1) ↦ B ⟨hypScheduleIdx (k + 1) i.val,
        Nat.lt_succ_of_le (((hypScheduleIdx_strictMono (k + 1)).monotone
          (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)) := by
  let Bsub : Fin (m + 1) → ClosedBall d := fun i ↦ B ⟨hypScheduleIdx (k + 1) i.val,
    Nat.lt_succ_of_le (((hypScheduleIdx_strictMono (k + 1)).monotone
      (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩
  have hjlt : ∀ j : Fin m, hypScheduleIdx (k + 1) j.val < n :=
    fun j ↦ hkm ▸ hypScheduleIdx_strictMono (k + 1) j.isLt
  have hAeq : ∀ j : Fin m, prefixHyperplaneAlice (τ k) Bsub j =
      prefixHyperplaneAlice (interleaveHyperplaneStrategy γ τ) B
        ⟨hypScheduleIdx (k + 1) j.val, hjlt j⟩ := fun j ↦ by
    rw [prefixHyperplaneAlice_apply, prefixHyperplaneAlice_apply]
    exact (interleaveHyperplaneStrategy_at_succ γ τ k j.val fun i ↦
      B ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ (hjlt j))⟩).symm
  suffices ∀ (r : ℕ) (hr : r ≤ m),
      IsLegalHyperplaneBobPrefix K (γ ^ (2 ^ (k + 2))) r
        (fun i : Fin (r + 1) ↦ Bsub ⟨i.val, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hr)⟩)
        (prefixHyperplaneAlice (τ k) (fun i : Fin (r + 1) ↦ Bsub ⟨i.val, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hr)⟩)) from this m le_rfl
  intro r; induction r with
  | zero => intro _; exact ⟨isPosBall_hyperplane_prefix hpre _, center_hyperplane_prefix_mem hpre _,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ r ihr =>
    intro hr; have hprev := ihr (Nat.le_of_succ_le hr); have hA_r := hτ_leg k r _ hprev
    refine ⟨isPosBall_hyperplane_prefix hpre _, center_hyperplane_prefix_mem hpre _,
      fun j ↦ ?_, fun j ↦ ?_⟩
    · cases j using Fin.lastCases with | last => exact hA_r | cast j' => exact hprev.2.2.1 j'
    · cases j using Fin.lastCases with
      | cast j' => exact hprev.2.2.2 j'
      | last =>
        have hrlt : r < m := hr
        rw [show prefixHyperplaneAlice (τ k) (fun i : Fin (r + 2) ↦
            Bsub ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hr)⟩)
            (Fin.last r) = prefixHyperplaneAlice (interleaveHyperplaneStrategy γ τ) B
            ⟨hypScheduleIdx (k + 1) r, hjlt ⟨r, hrlt⟩⟩ by
          simpa [prefixHyperplaneAlice_apply] using hAeq ⟨r, hrlt⟩]
        have hsub_le : hypScheduleIdx (k + 1) r + 1 ≤ hypScheduleIdx (k + 1) (r + 1) := by
          rw [hypScheduleIdx_succ]; exact Nat.add_le_add_left Nat.one_le_two_pow _
        have hrad := hyperplane_prefix_radius_ge hγ0.le hpre
          (i := (⟨hypScheduleIdx (k + 1) r, hjlt ⟨r, hrlt⟩⟩ : Fin n).castSucc)
          (j := ⟨hypScheduleIdx (k + 1) (r + 1), Nat.lt_succ_of_le
            (((hypScheduleIdx_strictMono (k + 1)).monotone hrlt).trans_eq hkm)⟩)
          (Nat.le_of_succ_le hsub_le)
        have hdiff : hypScheduleIdx (k + 1) (r + 1) - hypScheduleIdx (k + 1) r = 2 ^ (k + 2) := by
          rw [hypScheduleIdx_succ, Nat.add_sub_cancel_left]
        dsimp only [Fin.val_castSucc] at hrad; rw [hdiff] at hrad
        exact ⟨isPosBall_hyperplane_prefix hpre _, center_hyperplane_prefix_mem hpre _,
          (hyperplane_prefix_subset_of_le hpre
            (i := (⟨hypScheduleIdx (k + 1) r, hjlt ⟨r, hrlt⟩⟩ : Fin n).succ)
            (j := ⟨hypScheduleIdx (k + 1) (r + 1), Nat.lt_succ_of_le
              (((hypScheduleIdx_strictMono (k + 1)).monotone hrlt).trans_eq hkm)⟩) hsub_le).trans
            (hpre.2.2.2 ⟨hypScheduleIdx (k + 1) r, hjlt ⟨r, hrlt⟩⟩).2.2.1, hrad⟩

/-- **Countable intersection of $\gamma$-HAW sets**: if $d > 0$ and for every $n \in \mathbb{N}$
and $0 < \gamma \le \gamma_0$, $E_n$ is $\gamma$-HAW on $K$, then $\bigcap_{n=0}^{\infty} E_n$ is
$\gamma$-HAW on $K$ for all $0 < \gamma \le \gamma_0$. -/
theorem isHyperplaneAbsWinningOn_iInter_nat {d : ℕ} (hd : 0 < d)
    {K : Set (EuclideanSpace ℝ (Fin d))} {E : ℕ → Set (EuclideanSpace ℝ (Fin d))} {γ₀ : ℝ}
    (hE : ∀ n : ℕ, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → IsHyperplaneAbsWinningOn K γ (E n)) :
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → IsHyperplaneAbsWinningOn K γ (⋂ n, E n) := by
  classical
  intro γ hγ0 hγγ₀
  by_cases hγ_third : γ < 1 / 3
  · have hγ1 : γ < 1 := by linarith
    have hγEff_le : ∀ k : ℕ, γ ^ (2 ^ (k + 2)) ≤ γ := fun k ↦
      (pow_le_pow_of_le_one hγ0.le hγ1.le Nat.one_le_two_pow).trans_eq (pow_one γ)
    have hwin_k : ∀ k : ℕ, ∃ σ : HyperplaneAliceStrategy d,
        IsWinningHyperplaneAliceStrategy K (γ ^ (2 ^ (k + 2))) (E k) σ := fun k ↦
      hE k (γ ^ (2 ^ (k + 2))) (pow_pos hγ0 _) ((hγEff_le k).trans hγγ₀)
    let τ : ℕ → HyperplaneAliceStrategy d := fun k ↦ (hwin_k k).choose
    have hτ : ∀ k, IsWinningHyperplaneAliceStrategy K (γ ^ (2 ^ (k + 2))) (E k) (τ k) :=
      fun k ↦ (hwin_k k).choose_spec
    let τC : HyperplaneAliceStrategy d := interleaveHyperplaneStrategy γ τ
    refine ⟨τC, fun n B hpre ↦ ?_, fun B hplay ↦ ?_⟩
    · dsimp only [τC, interleaveHyperplaneStrategy]; split
      · exact ⟨isCodimOneHyperplane_hyperplaneOfNormal (norm_firstUnitVec hd) _,
          mul_pos hγ0 (isPosBall_hyperplane_prefix hpre (Fin.last n)).radius_pos, le_rfl⟩
      · rename_i k hk
        have hkm : hypScheduleIdx (k + 1) (hypSched n).2 = n := by
          have := hypScheduleIdx_sched n; rwa [hk] at this
        have hmove := (hτ k).1 (hypSched n).2 _
          (interleave_subprefix_legal hγ0 (fun j ↦ (hτ j).1) hpre k (hypSched n).2 hkm)
        rw [show (⟨hypScheduleIdx (k + 1) (Fin.last (hypSched n).2).val,
            Nat.lt_succ_of_le (((hypScheduleIdx_strictMono (k + 1)).monotone
              (Nat.lt_succ_iff.mp (Fin.last (hypSched n).2).isLt)).trans_eq hkm)⟩ : Fin (n + 1)) =
            Fin.last n by ext; exact hkm] at hmove
        exact ⟨hmove.1, hmove.2.1, hmove.2.2.trans (mul_le_mul_of_nonneg_right (hγEff_le k)
          (isPosBall_hyperplane_prefix hpre (Fin.last n)).radius_nonneg)⟩
    · have hrad_anti : ∀ n, (B (n + 1)).radius ≤ (B n).radius := fun n ↦ by
        have hineq := (ClosedBall.toSet_subset_toSet_iff hd
          (isPosBall_hyperplane_play hplay (n + 1)).radius_nonneg).mp
          ((hplay.2.2.2 n).2.2.1.trans Set.sdiff_subset)
        linarith [dist_nonneg (x := (B (n + 1)).center) (y := (B n).center)]
      have hrad_even : ∀ m, (B (2 * m)).radius ≤ (1 / 2 : ℝ) ^ m * (B 0).radius := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hBnext := hplay.2.2.2 (2 * m)
          rw [show playHyperplaneAlice τC B (2 * m) =
              ⟨hyperplaneOfNormal (firstUnitVec d)
                (inner ℝ (firstUnitVec d) (B (2 * m)).center), γ * (B (2 * m)).radius⟩ from
            playHyperplaneAlice_interleave_even γ τ B m] at hBnext
          have hcut := two_mul_radius_lt_of_subset_diff_central_hyperplane
            (isCodimOneHyperplane_hyperplaneOfNormal (norm_firstUnitVec hd) _)
            ((mem_hyperplaneOfNormal_iff (norm_firstUnitVec hd) _ _).mpr rfl)
            (mul_nonneg hγ0.le (isPosBall_hyperplane_play hplay (2 * m)).radius_nonneg)
            (isPosBall_hyperplane_play hplay (2 * m + 1)).radius_nonneg hBnext.2.2.1
          have hhalf : (B (2 * m + 1)).radius ≤ (1 / 2 : ℝ) * (B (2 * m)).radius := by
            nlinarith [(isPosBall_hyperplane_play hplay (2 * m)).radius_pos]
          calc (B (2 * (m + 1))).radius ≤ (B (2 * m + 1)).radius := by
                simpa [Nat.mul_succ] using hrad_anti (2 * m + 1)
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (B 0).radius) :=
                hhalf.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
            _ = (1 / 2 : ℝ) ^ (m + 1) * (B 0).radius := by rw [pow_succ']; ring
      obtain ⟨x₀, hx₀⟩ := nonempty_iInter_hyperplane_play hplay
      have huniq : ∀ y ∈ ⋂ n, (B n).toSet, y = x₀ := fun y hy ↦ by
        have htend : Tendsto (fun m : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ m * (B 0).radius)) atTop (𝓝 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
            (1 / 2 : ℝ) < 1)).mul_const (B 0).radius).const_mul 2
        refine dist_eq_zero.mp (le_antisymm
          (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦ ?_) dist_nonneg)
        have hx := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hx₀ (2 * m))
        have hy' := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hy (2 * m))
        have htri := dist_triangle y (B (2 * m)).center x₀
        rw [dist_comm (B (2 * m)).center x₀] at htri; linarith [hrad_even m]
      refine ⟨x₀, hx₀, Set.mem_iInter.mpr fun k ↦ ?_⟩
      let Bsub : ℕ → ClosedBall d := fun m ↦ B (hypScheduleIdx (k + 1) m)
      have hpref_k : ∀ m : ℕ,
          IsLegalHyperplaneBobPrefix K (γ ^ (2 ^ (k + 2))) m (fun i : Fin (m + 1) ↦ Bsub i.val)
            (prefixHyperplaneAlice (τ k) (fun i : Fin (m + 1) ↦ Bsub i.val)) := fun m ↦
        interleave_subprefix_legal hγ0 (fun j ↦ (hτ j).1)
          (isLegalHyperplaneBobPrefix_of_play hplay (hypScheduleIdx (k + 1) m)) k m rfl
      obtain ⟨y, hy_sub, hyEk⟩ := (hτ k).2 Bsub (isLegalHyperplanePlay_of_prefixes hpref_k)
      exact huniq y (Set.mem_iInter.mpr fun n ↦
        antitone_hyperplane_play hplay ((hypScheduleIdx_strictMono (k + 1)).id_le n)
          (Set.mem_iInter.mp hy_sub n)) ▸ hyEk
  · push Not at hγ_third
    refine ⟨fun n B ↦
      ⟨hyperplaneOfNormal (firstUnitVec d) (inner ℝ (firstUnitVec d) (B (Fin.last n)).center),
        γ * (B (Fin.last n)).radius⟩,
      fun n B hpre ↦ ⟨isCodimOneHyperplane_hyperplaneOfNormal (norm_firstUnitVec hd) _,
        mul_pos hγ0 (isPosBall_hyperplane_prefix hpre (Fin.last n)).radius_pos, le_rfl⟩,
      fun B hplay ↦ ?_⟩
    have hB1 := hplay.2.2.2 0
    have hcut := two_mul_radius_lt_of_subset_diff_central_hyperplane
      (isCodimOneHyperplane_hyperplaneOfNormal (norm_firstUnitVec hd) _)
      ((mem_hyperplaneOfNormal_iff (norm_firstUnitVec hd) _ _).mpr rfl)
      (mul_nonneg hγ0.le hplay.1.radius_nonneg) hB1.1.radius_nonneg hB1.2.2.1
    exfalso; nlinarith [hplay.1.radius_pos, hB1.2.2.2]

/-- **Countable intersection of HAW sets (`ℕ`-indexed)**. -/
theorem IsHAWOn.iInter_nat {d : ℕ} (hd : 0 < d) {K : Set (EuclideanSpace ℝ (Fin d))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hE : ∀ n : ℕ, IsHAWOn K (E n)) :
    IsHAWOn K (⋂ n, E n) := by
  rw [isHAWOn_iff_forall]; intro γ hγ0
  exact isHyperplaneAbsWinningOn_iInter_nat hd (γ₀ := γ)
    (fun n γ' hγ'0 _ ↦ (isHAWOn_iff_forall.mp (hE n)) γ' hγ'0) γ hγ0 le_rfl

/-- **Countable intersection of HAW sets (arbitrary countable index type)**. -/
theorem IsHAWOn.iInter {d : ℕ} (hd : 0 < d) {ι : Type*} [Countable ι]
    {K : Set (EuclideanSpace ℝ (Fin d))} {E : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hE : ∀ i : ι, IsHAWOn K (E i)) : IsHAWOn K (⋂ i, E i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Set.iInter_of_empty]; exact isHAWOn_univ hd K
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have hEq : (⋂ i, E i) = ⋂ n, E (f n) := by
      ext x; simp only [Set.mem_iInter]
      exact ⟨fun h n ↦ h (f n), fun h i ↦ let ⟨n, hn⟩ := hf i; hn ▸ h n⟩
    rw [hEq]; exact IsHAWOn.iInter_nat hd fun n ↦ hE (f n)

/-- Binary intersection of HAW sets on $K$ for $d > 0$. -/
theorem IsHAWOn.inter {d : ℕ} (hd : 0 < d) {K E F : Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsHAWOn K E) (hF : IsHAWOn K F) : IsHAWOn K (E ∩ F) := by
  rw [Set.inter_eq_iInter]; exact IsHAWOn.iInter hd fun b ↦ by cases b <;> assumption

end HAWCountableIntersection

/-! ### Examples and non-vacuity witnesses for hyperplane diffuse sets -/

section HyperplaneDiffuseExamples

/-- The full Euclidean space $\mathbb{R}^d$ is hyperplane diffuse in every dimension $d$. -/
theorem isHyperplaneDiffuse_univ (d : ℕ) :
    IsHyperplaneDiffuse (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨1 / 8, by norm_num, 1, zero_lt_one, fun x _ r hr0 _ L hL ↦ ?_⟩
  obtain ⟨u, c, hu, rfl⟩ := hL.exists_unit_normal
  let y : EuclideanSpace ℝ (Fin d) := x + (r / 2) • u
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = (r / 2) • u by dsimp [y]; abel,
      norm_smul, Real.norm_of_nonneg (half_pos hr0).le, hu, mul_one]; linarith
  have hsum : r / 2 ≤ |inner ℝ u x - c| + |inner ℝ u y - c| := by
    have h1 := abs_sub (inner ℝ u y - c) (inner ℝ u x - c)
    have h2 : (inner ℝ u y - c) - (inner ℝ u x - c) = r / 2 := by
      simp [y, inner_add_right, inner_smul_right, hu]
    rw [h2, abs_of_pos (half_pos hr0)] at h1; linarith
  by_cases hx : (1 / 8 : ℝ) * r < |inner ℝ u x - c|
  · exact ⟨x, Set.mem_univ _, Metric.mem_ball_self hr0, by
      rw [mem_cthickening_hyperplaneOfNormal_iff hu c (by positivity)]; linarith⟩
  · exact ⟨y, Set.mem_univ _, hy_ball, by
      rw [mem_cthickening_hyperplaneOfNormal_iff hu c (by positivity)]; linarith⟩

/-- The unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ ($d > 0$) is hyperplane diffuse. -/
theorem isHyperplaneDiffuse_euclideanUnitCube {d : ℕ} (hd : 0 < d) :
    IsHyperplaneDiffuse {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  refine ⟨1 / (8 * Real.sqrt d), by positivity, 1, zero_lt_one, fun x hx r hr0 _ L hL ↦ ?_⟩
  obtain ⟨u, c, hu, rfl⟩ := hL.exists_unit_normal
  have hsum_sq : ∑ i : Fin d, (u i) ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) (hu ▸ EuclideanSpace.norm_eq u).symm
    rw [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hex_i : ∃ i₀ : Fin d, (1 : ℝ) / d ≤ (u i₀) ^ 2 := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) fun i _ ↦ hall i
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne', hsum_sq]
      at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨i₀, hi₀⟩ := hex_i
  have habs_i₀ : 1 / Real.sqrt d ≤ |u i₀| := by
    have h1 := Real.sqrt_le_sqrt hi₀
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq_eq_abs] at h1
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ if j = i₀ then (1 : ℝ) else 0)
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i₀]
    · simp [e]
    · intro b _ hb; simp [e, hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hinner_ue : inner ℝ u e = u i₀ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single i₀]
    · simp [e]
    · intro b _ hb; simp [e, hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  let s : ℝ := if x i₀ ≤ 1 / 2 then r / 2 else -(r / 2)
  have habs_s : |s| = r / 2 := by
    dsimp only [s]; split_ifs <;> simp [abs_of_pos (half_pos hr0)]
  let y : EuclideanSpace ℝ (Fin d) := x + s • e
  have hy_cube : y ∈ {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1} := fun j ↦ by
    change x j + s * (if j = i₀ then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
    by_cases hj : j = i₀
    · subst hj; simp only [↓reduceIte, mul_one, Set.mem_Icc]
      have hxj := hx j; dsimp only [s]; split_ifs <;> constructor <;> linarith [hxj.1, hxj.2]
    · simp only [hj, ↓reduceIte, mul_zero, add_zero]; exact hx j
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = s • e by dsimp [y]; abel,
      norm_smul, Real.norm_eq_abs, habs_s, he_norm, mul_one]; linarith
  have hgap : r / (2 * Real.sqrt d) ≤ |inner ℝ u x - c| + |inner ℝ u y - c| := by
    have htri := abs_sub (inner ℝ u y - c) (inner ℝ u x - c)
    rw [show (inner ℝ u y - c) - (inner ℝ u x - c) = s * u i₀ by
        dsimp only [y]; rw [inner_add_right, inner_smul_right, hinner_ue]; ring,
      abs_mul, habs_s] at htri
    calc r / (2 * Real.sqrt d) = (r / 2) * (1 / Real.sqrt d) := by ring
      _ ≤ (r / 2) * |u i₀| := mul_le_mul_of_nonneg_left habs_i₀ (half_pos hr0).le
      _ ≤ |inner ℝ u x - c| + |inner ℝ u y - c| := by linarith
  by_cases hxc : (1 / (8 * Real.sqrt d)) * r < |inner ℝ u x - c|
  · exact ⟨x, hx, Metric.mem_ball_self hr0, by
      rw [mem_cthickening_hyperplaneOfNormal_iff hu c (by positivity)]; linarith⟩
  · refine ⟨y, hy_cube, hy_ball, ?_⟩
    rw [mem_cthickening_hyperplaneOfNormal_iff hu c (by positivity), not_le]
    have h1 : (1 / (8 * Real.sqrt d)) * r = r / (8 * Real.sqrt d) := by ring
    have h2 : r / (8 * Real.sqrt d) < r / (4 * Real.sqrt d) :=
      div_lt_div_of_pos_left hr0 (by positivity) (by nlinarith)
    have h3 : r / (2 * Real.sqrt d) = 2 * (r / (4 * Real.sqrt d)) := by ring
    linarith

/-- Any nonempty subset contained in a codimension-$1$ affine hyperplane is not hyperplane diffuse.
-/
theorem not_isHyperplaneDiffuse_of_subset_hyperplane {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hE : E.Nonempty) (hL : IsCodimOneHyperplane L) (hEL : E ⊆ (L : Set _)) :
    ¬ IsHyperplaneDiffuse E := by
  rintro ⟨γ, hγ0, r₀, hr₀, hdiff⟩
  obtain ⟨x, hx⟩ := hE; obtain ⟨y, hyE, _, hy_notT⟩ := hdiff hx hr₀ le_rfl hL
  exact hy_notT (Metric.mem_cthickening_of_dist_le y y (γ * r₀) (L : Set _) (hEL hyE)
    (by rw [dist_self]; exact mul_nonneg hγ0.le hr₀.le))

/-- Negative witness for `IsHyperplaneDiffuse`: for $d > 0$, a codimension-$1$ hyperplane is not
hyperplane diffuse. -/
theorem exists_not_isHyperplaneDiffuse {d : ℕ} (hd : 0 < d) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), E.Nonempty ∧ ¬ IsHyperplaneDiffuse E :=
  let L := hyperplaneOfNormal (firstUnitVec d) 0
  have hL := isCodimOneHyperplane_hyperplaneOfNormal (norm_firstUnitVec hd) 0
  ⟨(L : Set _), hL.nonempty, not_isHyperplaneDiffuse_of_subset_hyperplane hL.nonempty hL Subset.rfl⟩

/-- Negative witness for `IsHAWOn`: the empty set is not HAW on `Set.univ`. -/
theorem not_isHAWOn_univ_empty (d : ℕ) :
    ¬ IsHAWOn (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∅ :=
  (isHyperplaneDiffuse_univ d).not_isHAWOn_empty Set.univ_nonempty

end HyperplaneDiffuseExamples
end EuclideanSchmidtGame

end
