/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfinityCalculus
public import Mathlib.Topology.Algebra.AsymptoticCone

/-!
# Asymptotic Cones, Directional Neighborhoods at Infinity, and Directional Normal Cones

Finite-dimensional variational geometry at infinity on top of Mathlib's `asymptoticCone`,
`NormalIntersection`, and `InfinityCalculus`:

1. **Sequential asymptotic-cone characterizations**: sequence criteria for `asymptoticCone ℝ Ω`,
   boundedness characterization `Bornology.IsBounded Ω ↔ asymptoticCone ℝ Ω ⊆ {0}` in finite
   dimensions, and intersection monotonicity.
2. **Directional neighborhoods and cones at infinity**: `dirTendstoAtInf`, `dirInfNhds`, and
   `dirCone`, including stability under bounded perturbations, interiority, and convexity of
   `dirCone δ u` for `‖u‖ = 1` and `δ ≤ Real.sqrt 2`.
3. **Boundary normals**: nonzero limiting normals lie on `frontier Ω`, and every frontier point
   of a closed set admits a unit limiting normal.
4. **Directional normal cones at infinity**: `innerDirInfNormalCone`, its union relation with
   `normalConeAtInfinity`, limiting-normal equivalence, nontriviality characterization on closed
   sets, and the directional intersection rule at infinity.
5. **Witnesses**: planar wedge directional normal cones and product-rule sharpness witnesses.

## Main declarations

- `VariationalAnalysis.mem_asymptoticCone_iff_exists_seq`,
  `VariationalAnalysis.mem_asymptoticCone_iff_exists_seq_of_norm_eq_one`,
  `VariationalAnalysis.isBounded_iff_asymptoticCone_subset_singleton_zero`.
- `VariationalAnalysis.dirTendstoAtInf`, `VariationalAnalysis.dirInfNhds`,
  `VariationalAnalysis.dirCone`, `VariationalAnalysis.convex_dirCone`.
- `VariationalAnalysis.mem_frontier_of_ne_zero_mem_innerLimitingNormalCone`,
  `VariationalAnalysis.exists_unit_mem_innerLimitingNormalCone_of_mem_frontier`.
- `VariationalAnalysis.innerDirInfNormalCone`,
  `VariationalAnalysis.innerDirInfNormalCone_subset_normalConeAtInfinity`,
  `VariationalAnalysis.normalConeAtInfinity_eq_iUnion_innerDirInfNormalCone`,
  `VariationalAnalysis.mem_innerDirInfNormalCone_iff_exists_seq_limiting`,
  `VariationalAnalysis.innerDirInfNormalCone_ne_singleton_zero_iff`,
  `VariationalAnalysis.innerDirInfNormalCone_inter_subset_of_isLocallyClosed`,
  `VariationalAnalysis.innerDirInfNormalCone_inter_subset`.

## References

* Le Ngoc Kien, Nguyen Van Tuyen, Tran Van Nghi, *Directional Subdifferentials at Infinity and
  Its Applications*, arXiv:2510.09179 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_nat_add_one : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop

/-! ### Sequential Asymptotic Cones -/

section AsymptoticConeSeq

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential characterization of `asymptoticCone ℝ Ω` in a seminormed real vector space:
`u ∈ asymptoticCone ℝ Ω` iff there exist `t k → +∞` (`0 < t k`) and `x k ∈ Ω` with
`(t k)⁻¹ • x k → u`. -/
theorem mem_asymptoticCone_iff_exists_seq {Ω : Set E} {u : E} :
    u ∈ asymptoticCone ℝ Ω ↔
      ∃ (t : ℕ → ℝ) (x : ℕ → E), Tendsto t atTop atTop ∧ (∀ k, 0 < t k) ∧
        (∀ k, x k ∈ Ω) ∧ Tendsto (fun k ↦ (t k)⁻¹ • x k) atTop (𝓝 u) := by
  rw [mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul, ← map₂_smul,
    ← map_prod_eq_map₂, frequently_map]
  constructor
  · intro h
    have hex : ∀ k : ℕ, ∃ p : ℝ × E,
        ((k : ℝ) + 1 < p.1 ∧ p.2 ∈ Metric.ball u ((1 : ℝ) / ((k : ℝ) + 1))) ∧ p.1 • p.2 ∈ Ω :=
      fun k ↦ (h.and_eventually ((tendsto_fst.eventually (eventually_gt_atTop ((k : ℝ) + 1))).and
        (tendsto_snd.eventually (Metric.ball_mem_nhds u (inv_nat_pos k))))).exists.imp
        fun p ⟨hp1, hp2⟩ ↦ ⟨hp2, hp1⟩
    choose p hp_spec hp_mem using hex
    refine ⟨fun k ↦ (p k).1, fun k ↦ (p k).1 • (p k).2, ?_,
      fun k ↦ lt_trans (by positivity) (hp_spec k).1, hp_mem, ?_⟩
    · exact tendsto_atTop_mono (fun k ↦ (hp_spec k).1.le) tendsto_nat_add_one
    · have hinv : Tendsto (fun k ↦ (p k).2) atTop (𝓝 u) := tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (Metric.mem_ball.1 (hp_spec k).2).le)
          tendsto_inv_nat)
      refine hinv.congr fun k ↦ ?_
      have hpos : (p k).1 ≠ 0 := (lt_trans (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        (hp_spec k).1).ne'
      rw [inv_smul_smul₀ hpos]
  · rintro ⟨t, x, ht_lim, ht_pos, hx_mem, hlim⟩
    rw [frequently_iff]
    intro U hU
    rw [mem_prod_iff] at hU
    obtain ⟨A, hA, B, hB, hAB⟩ := hU
    rw [mem_atTop_sets] at hA
    obtain ⟨M, hM⟩ := hA
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ht_lim.eventually (eventually_ge_atTop M))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlim.eventually hB)
    let k : ℕ := max N₁ N₂
    refine ⟨(t k, (t k)⁻¹ • x k), hAB ⟨hM _ (hN₁ k (le_max_left _ _)),
      hN₂ k (le_max_right _ _)⟩, ?_⟩
    rw [smul_inv_smul₀ (ht_pos k).ne']
    exact hx_mem k

/-- Unit-direction sequential characterization of `asymptoticCone ℝ Ω` when `‖u‖ = 1`:
`u ∈ asymptoticCone ℝ Ω` iff there exists a sequence `x k ∈ Ω` with `‖x k‖ → +∞` and
`‖x k‖⁻¹ • x k → u`. -/
theorem mem_asymptoticCone_iff_exists_seq_of_norm_eq_one {Ω : Set E} {u : E} (hu : ‖u‖ = 1) :
    u ∈ asymptoticCone ℝ Ω ↔
      ∃ x : ℕ → E, (∀ k, x k ∈ Ω) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 u) := by
  rw [mem_asymptoticCone_iff_exists_seq]
  constructor
  · rintro ⟨t, x, ht_lim, ht_pos, hx_mem, hlim⟩
    have hnorm_lim : Tendsto (fun k ↦ (t k)⁻¹ * ‖x k‖) atTop (𝓝 1) := by
      have h1 := (continuous_norm.tendsto u).comp hlim
      rw [hu] at h1
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
    have hx_norm : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
      have hmul : Tendsto (fun k ↦ ((t k)⁻¹ * ‖x k‖) * t k) atTop atTop :=
        hnorm_lim.pos_mul_atTop zero_lt_one ht_lim
      refine hmul.congr' ?_
      filter_upwards with k
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (ht_pos k).ne', one_mul]
    have hunit : Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 u) := by
      have hinv := hnorm_lim.inv₀ one_ne_zero
      rw [inv_one] at hinv
      have hmul := hinv.smul hlim
      rw [one_smul] at hmul
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hnorm_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      refine hmul.congr' (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)
      have hpos_ratio : 0 < (t k)⁻¹ * ‖x k‖ := lt_trans (by norm_num) (hN k hk)
      have hxk_pos : ‖x k‖ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpos_ratio; exact lt_irrefl 0 hpos_ratio
      rw [smul_smul]
      congr 1
      field_simp [(ht_pos k).ne', hxk_pos]
    exact ⟨x, hx_mem, hx_norm, hunit⟩
  · rintro ⟨x, hx_mem, hx_norm, hunit⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_norm.eventually (eventually_gt_atTop (0 : ℝ)))
    refine ⟨fun k ↦ ‖x (k + N)‖, fun k ↦ x (k + N),
      hx_norm.comp (tendsto_add_atTop_nat N),
      fun k ↦ hN (k + N) (Nat.le_add_left N k), fun k ↦ hx_mem (k + N),
      hunit.comp (tendsto_add_atTop_nat N)⟩

/-- Monotonicity of `asymptoticCone` for intersections:
`asymptoticCone ℝ (Ω₁ ∩ Ω₂) ⊆ asymptoticCone ℝ Ω₁ ∩ asymptoticCone ℝ Ω₂`. -/
theorem asymptoticCone_inter_subset (Ω₁ Ω₂ : Set E) :
    asymptoticCone ℝ (Ω₁ ∩ Ω₂) ⊆ asymptoticCone ℝ Ω₁ ∩ asymptoticCone ℝ Ω₂ :=
  subset_inter (asymptoticCone_mono inter_subset_left) (asymptoticCone_mono inter_subset_right)

end AsymptoticConeSeq

section AsymptoticConeFinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subset `Ω` of a finite-dimensional real normed space is bounded iff
`asymptoticCone ℝ Ω ⊆ {0}`. -/
theorem isBounded_iff_asymptoticCone_subset_singleton_zero (Ω : Set E) :
    Bornology.IsBounded Ω ↔ asymptoticCone ℝ Ω ⊆ {0} := by
  constructor
  · intro hbd u hu
    rw [mem_singleton_iff]
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : E)
    obtain ⟨t, x, ht_lim, ht_pos, hx_mem, hlim⟩ := mem_asymptoticCone_iff_exists_seq.1 hu
    have hnorm_bd : Tendsto (fun k ↦ ‖(t k)⁻¹ • x k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_inv_atTop_zero.comp ht_lim).mul_const (max R 0))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le)]
      have hxk : ‖x k‖ ≤ max R 0 := by
        have := Metric.mem_closedBall.1 (hR (hx_mem k))
        rw [dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hxk (inv_nonneg.2 (ht_pos k).le)
    have hnorm_u : Tendsto (fun k ↦ ‖(t k)⁻¹ • x k‖) atTop (𝓝 ‖u‖) :=
      (continuous_norm.tendsto u).comp hlim
    exact norm_eq_zero.1 (tendsto_nhds_unique hnorm_u hnorm_bd)
  · intro hsub
    by_contra hunb
    rw [isBounded_iff_forall_norm_le] at hunb
    push Not at hunb
    choose x hx_mem hx_norm using fun k : ℕ ↦ hunb ((k : ℝ) + 1)
    let y : ℕ → E := fun k ↦ ‖x k‖⁻¹ • x k
    have hy_sph : ∀ k, y k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
      have hpos : (0 : ℝ) < ‖x k‖ := lt_trans (by positivity) (hx_norm k)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨u, hu_sph, φ, hφ, hu_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hy_sph
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hu_cone : u ∈ asymptoticCone ℝ Ω :=
      (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
        ⟨fun k ↦ x (φ k), fun k ↦ hx_mem (φ k),
          tendsto_atTop_mono (fun k ↦ (hx_norm (φ k)).le)
            (tendsto_nat_add_one.comp hφ.tendsto_atTop), hu_lim⟩
    have hu0 : u = 0 := mem_singleton_iff.1 (hsub hu_cone)
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm

/-- A nonempty subset `Ω` of a finite-dimensional real normed space is bounded iff
`asymptoticCone ℝ Ω = {0}`. -/
theorem isBounded_iff_asymptoticCone_eq_singleton_zero {Ω : Set E} (hne : Ω.Nonempty) :
    Bornology.IsBounded Ω ↔ asymptoticCone ℝ Ω = {0} := by
  rw [isBounded_iff_asymptoticCone_subset_singleton_zero]
  exact ⟨fun hsub ↦ Subset.antisymm hsub (singleton_subset_iff.2 (zero_mem_asymptoticCone.2 hne)),
    fun heq ↦ heq.subset⟩

end AsymptoticConeFinite

/-! ### Directional Neighborhoods and Cones at Infinity -/

section DirectionalNeighborhoods

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional convergence at infinity: `‖x k‖ → +∞` and `‖x k‖⁻¹ • x k → u`. -/
@[expose] def dirTendstoAtInf (x : ℕ → E) (u : E) : Prop :=
  Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 u)

theorem dirTendstoAtInf_def (x : ℕ → E) (u : E) :
    dirTendstoAtInf x u ↔
      Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧ Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 u) :=
  Iff.rfl

/-- Directional neighborhood at infinity `V_{R, δ}(∞; u)`: points `z` with `R < ‖z‖` and
`‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖`. -/
@[expose] def dirInfNhds (R δ : ℝ) (u : E) : Set E :=
  {z : E | R < ‖z‖ ∧ ‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖}

theorem dirInfNhds_def (R δ : ℝ) (u : E) :
    dirInfNhds R δ u = {z : E | R < ‖z‖ ∧ ‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖} := rfl

@[simp, grind =]
theorem mem_dirInfNhds_iff {R δ : ℝ} {u z : E} :
    z ∈ dirInfNhds R δ u ↔ R < ‖z‖ ∧ ‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖ := Iff.rfl

/-- Directional cone `V_δ(u)`: all `z` satisfying `‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖`. -/
@[expose] def dirCone (δ : ℝ) (u : E) : Set E :=
  {z : E | ‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖}

theorem dirCone_def (δ : ℝ) (u : E) :
    dirCone δ u = {z : E | ‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖} := rfl

@[simp, grind =]
theorem mem_dirCone_iff {δ : ℝ} {u z : E} :
    z ∈ dirCone δ u ↔ ‖‖u‖ • z - ‖z‖ • u‖ ≤ δ * ‖z‖ * ‖u‖ := Iff.rfl

theorem dirInfNhds_subset_dirCone (R δ : ℝ) (u : E) : dirInfNhds R δ u ⊆ dirCone δ u :=
  fun _ hz ↦ hz.2

theorem dirInfNhds_mono {R₁ R₂ δ₁ δ₂ : ℝ} {u : E} (hR : R₂ ≤ R₁) (hδ : δ₁ ≤ δ₂) :
    dirInfNhds R₁ δ₁ u ⊆ dirInfNhds R₂ δ₂ u := fun _ ⟨hzR, hzδ⟩ ↦
  ⟨lt_of_le_of_lt hR hzR, hzδ.trans (by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
      (norm_nonneg _))⟩

theorem mem_dirInfNhds_of_norm_eq_one_iff {R δ : ℝ} {u z : E} (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    z ∈ dirInfNhds R δ u ↔ R < ‖z‖ ∧ ‖‖z‖⁻¹ • z - u‖ ≤ δ := by
  simp only [mem_dirInfNhds_iff, hu, one_smul, mul_one]
  refine and_congr_right fun hz ↦ ?_
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR hz
  have h1 : ‖z - ‖z‖ • u‖ = ‖z‖ * ‖‖z‖⁻¹ • z - u‖ := by
    calc ‖z - ‖z‖ • u‖
        = ‖(‖z‖ * ‖z‖⁻¹) • z - ‖z‖ • u‖ := by rw [mul_inv_cancel₀ hz_pos.ne', one_smul]
      _ = ‖‖z‖ • (‖z‖⁻¹ • z - u)‖ := by rw [smul_sub, smul_smul]
      _ = ‖z‖ * ‖‖z‖⁻¹ • z - u‖ := by rw [norm_smul, Real.norm_of_nonneg hz_pos.le]
  rw [h1, mul_comm δ ‖z‖]
  exact mul_le_mul_iff_right₀ hz_pos

/-- Characterization of `dirTendstoAtInf x u` (`‖u‖ = 1`) via directional neighborhoods
`dirInfNhds R δ u`. -/
theorem dirTendstoAtInf_iff_forall_dirInfNhds {x : ℕ → E} {u : E} (hu : ‖u‖ = 1) :
    dirTendstoAtInf x u ↔
      ∀ R δ : ℝ, 0 < R → 0 < δ → ∀ᶠ k in atTop, x k ∈ dirInfNhds R δ u := by
  constructor
  · rintro ⟨hx_inf, hx_dir⟩ R δ hR hδ
    filter_upwards [hx_inf.eventually (eventually_gt_atTop R),
      hx_dir.eventually (Metric.closedBall_mem_nhds u hδ)] with k hkR hkdir
    rw [mem_dirInfNhds_of_norm_eq_one_iff hu hR.le]
    exact ⟨hkR, by simpa [Metric.mem_closedBall, dist_eq_norm] using hkdir⟩
  · intro h
    refine ⟨tendsto_atTop.2 fun R ↦ ?_, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
    · let R' : ℝ := max R 1
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h R' 1 (by positivity) zero_lt_one)
      exact eventually_atTop.2 ⟨N, fun k hk ↦ (le_max_left R 1).trans (hN k hk).1.le⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (h 1 (δ / 2) zero_lt_one (half_pos hδ))
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 := (mem_dirInfNhds_of_norm_eq_one_iff hu zero_le_one).1 (hN k hk)
      rw [dist_eq_norm]
      exact h1.2.trans_lt (half_lt_self hδ)

/-- Directional convergence at infinity is preserved under perturbations `z k - x k → 0`. -/
theorem dirTendstoAtInf_of_sub_tendsto_zero {x z : ℕ → E} {u : E}
    (hx : dirTendstoAtInf x u) (hzx : Tendsto (fun k ↦ ‖z k - x k‖) atTop (𝓝 0)) :
    dirTendstoAtInf z u := by
  have hz_inf : Tendsto (fun k ↦ ‖z k‖) atTop atTop := by
    have hlow : ∀ᶠ k in atTop, ‖x k‖ - 1 ≤ ‖z k‖ := by
      filter_upwards [hzx.eventually (Iio_mem_nhds zero_lt_one)] with k hk
      linarith [norm_sub_norm_le (x k) (z k), norm_sub_rev (z k) (x k)]
    exact tendsto_atTop_mono' atTop hlow
      (tendsto_atTop.2 fun M ↦ (hx.1.eventually (eventually_ge_atTop (M + 1))).mono fun _ hk ↦ by
        linarith)
  refine ⟨hz_inf, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff : Tendsto (fun k ↦ ‖‖z k‖⁻¹ • z k - ‖x k‖⁻¹ • x k‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hzx.const_mul 2)
    filter_upwards [hx.1.eventually (eventually_gt_atTop (0 : ℝ)),
      hz_inf.eventually (eventually_ge_atTop (1 : ℝ))] with k hxk_pos hzk_ge
    have hzk_pos : 0 < ‖z k‖ := lt_of_lt_of_le zero_lt_one hzk_ge
    have hsplit : ‖z k‖⁻¹ • z k - ‖x k‖⁻¹ • x k =
        (‖z k‖⁻¹ • (z k - x k)) + (‖z k‖⁻¹ - ‖x k‖⁻¹) • x k := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    calc ‖‖z k‖⁻¹ • (z k - x k) + (‖z k‖⁻¹ - ‖x k‖⁻¹) • x k‖
        ≤ ‖‖z k‖⁻¹ • (z k - x k)‖ + ‖(‖z k‖⁻¹ - ‖x k‖⁻¹) • x k‖ := norm_add_le _ _
      _ = ‖z k‖⁻¹ * ‖z k - x k‖ + |‖z k‖⁻¹ - ‖x k‖⁻¹| * ‖x k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hzk_pos.le), norm_smul, Real.norm_eq_abs]
      _ = ‖z k‖⁻¹ * ‖z k - x k‖ + ‖z k‖⁻¹ * |‖x k‖ - ‖z k‖| := by
          congr 1
          have heq : ‖z k‖⁻¹ - ‖x k‖⁻¹ = (‖x k‖ - ‖z k‖) / (‖z k‖ * ‖x k‖) := by
            field_simp [hzk_pos.ne', hxk_pos.ne']
          rw [heq, abs_div, abs_of_pos (mul_pos hzk_pos hxk_pos), div_mul_eq_mul_div,
            mul_div_mul_right _ _ hxk_pos.ne', div_eq_inv_mul]
      _ ≤ ‖z k‖⁻¹ * ‖z k - x k‖ + ‖z k‖⁻¹ * ‖z k - x k‖ := by
          gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le (z k) (x k)
      _ = 2 * (‖z k‖⁻¹ * ‖z k - x k‖) := by ring
      _ ≤ 2 * (1 * ‖z k - x k‖) := by
          gcongr
          exact inv_le_one_of_one_le₀ hzk_ge
      _ = 2 * ‖z k - x k‖ := by ring
  have heq : (fun k ↦ ‖z k‖⁻¹ • z k - u) =
      fun k ↦ (‖z k‖⁻¹ • z k - ‖x k‖⁻¹ • x k) + (‖x k‖⁻¹ • x k - u) := by
    ext k; abel
  rw [← tendsto_zero_iff_norm_tendsto_zero, heq]
  have hdiff0 : Tendsto (fun k ↦ ‖z k‖⁻¹ • z k - ‖x k‖⁻¹ • x k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hdiff
  have hx0 : Tendsto (fun k ↦ ‖x k‖⁻¹ • x k - u) atTop (𝓝 0) := by
    simpa only [sub_self] using hx.2.sub (tendsto_const_nhds : Tendsto (fun _ ↦ u) atTop (𝓝 u))
  simpa only [add_zero] using hdiff0.add hx0

theorem mem_dirInfNhds_interior_of_lt {R₁ R₂ δ₁ δ₂ : ℝ} {u x : E}
    (hR : 0 ≤ R₁) (hRlt : R₁ < R₂) (hδlt : δ₁ < δ₂) (hu : ‖u‖ = 1)
    (hx : x ∈ dirInfNhds R₂ δ₁ u) :
    x ∈ interior (dirInfNhds R₁ δ₂ u) := by
  have hxR : R₂ < ‖x‖ := hx.1
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (hRlt.trans hxR)
  have hxδ : ‖‖x‖⁻¹ • x - u‖ ≤ δ₁ :=
    ((mem_dirInfNhds_of_norm_eq_one_iff hu (hR.trans hRlt.le)).1 hx).2
  have hcont : ContinuousAt (fun z : E ↦ ‖z‖⁻¹ • z - u) x :=
    ((continuousAt_id.norm.inv₀ hx_pos.ne').smul continuousAt_id).sub continuousAt_const
  have h1 : ∀ᶠ z in 𝓝 x, R₁ < ‖z‖ :=
    (continuous_norm.continuousAt.tendsto).eventually (Ioi_mem_nhds (hRlt.trans hxR))
  have h2 : ∀ᶠ z in 𝓝 x, ‖‖z‖⁻¹ • z - u‖ < δ₂ :=
    (continuous_norm.continuousAt.comp hcont).tendsto.eventually
      (Iio_mem_nhds (hxδ.trans_lt hδlt))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h1, h2] with z hz1 hz2
  exact (mem_dirInfNhds_of_norm_eq_one_iff hu hR).2 ⟨hz1, hz2.le⟩

/-- Convexity of the directional cone `dirCone δ u` in an inner product space whenever `‖u‖ = 1`
and `δ ≤ Real.sqrt 2`. -/
theorem convex_dirCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H} {δ : ℝ} (hu : ‖u‖ = 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.sqrt 2) :
    Convex ℝ (dirCone δ u) := by
  have hchar : ∀ z : H, z ∈ dirCone δ u ↔
      (1 - δ ^ 2 / 2) * ‖z‖ ≤ ⟪z, u⟫_ℝ := by
    intro z
    rw [mem_dirCone_iff, hu, one_smul, mul_one]
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hsq_eq : ‖z - ‖z‖ • u‖ ^ 2 ≤ (δ * ‖z‖) ^ 2 ↔ ‖z - ‖z‖ • u‖ ≤ δ * ‖z‖ :=
        sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ0 (norm_nonneg _))
      rw [← hsq_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hu, mul_one,
        real_inner_smul_right]
      have hsq_pos : 0 < 2 * ‖z‖ := by positivity
      have heq : ‖z‖ ^ 2 - 2 * (‖z‖ * ⟪z, u⟫_ℝ) + ‖z‖ ^ 2 ≤ (δ * ‖z‖) ^ 2 ↔
          (2 * ‖z‖) * ((1 - δ ^ 2 / 2) * ‖z‖) ≤ (2 * ‖z‖) * ⟪z, u⟫_ℝ := by
        constructor <;> intro h <;> nlinarith
      rw [heq]
      exact mul_le_mul_iff_right₀ hsq_pos
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [hchar] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hcoeff : 0 ≤ 1 - δ ^ 2 / 2 := by
    have hsq : δ ^ 2 ≤ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hδ
      simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using this
    linarith
  calc (1 - δ ^ 2 / 2) * ‖a • x + b • y‖
      ≤ (1 - δ ^ 2 / 2) * (‖a • x‖ + ‖b • y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hcoeff
    _ = a * ((1 - δ ^ 2 / 2) * ‖x‖) + b * ((1 - δ ^ 2 / 2) * ‖y‖) := by
        rw [norm_smul, Real.norm_of_nonneg ha, norm_smul, Real.norm_of_nonneg hb]; ring
    _ ≤ a * ⟪x, u⟫_ℝ + b * ⟪y, u⟫_ℝ := by gcongr

end DirectionalNeighborhoods

/-! ### Frontier Normals and Unit Normal Existence -/

section BoundaryNormals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Any nonzero limiting normal vector to `Ω` at `x` forces `x ∈ frontier Ω`. -/
theorem mem_frontier_of_ne_zero_mem_innerLimitingNormalCone {Ω : Set H} {x v : H}
    (hv : v ∈ innerLimitingNormalCone Ω x) (hv0 : v ≠ 0) :
    x ∈ frontier Ω := by
  obtain ⟨u₀, _, hu₀Ω, hu₀_lim, _, _⟩ := mem_innerLimitingNormalCone_iff_exists_seq.1 hv
  have hx_cl : x ∈ closure Ω := mem_closure_of_tendsto hu₀_lim (Eventually.of_forall hu₀Ω)
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, closure_compl, mem_compl_iff]
  refine ⟨hx_cl, fun hx_int ↦ ?_⟩
  have hzero : innerLimitingNormalCone Ω x = {0} := by
    rw [eq_singleton_iff_unique_mem]
    refine ⟨mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨u₀, fun _ ↦ 0, hu₀Ω, hu₀_lim,
      tendsto_const_nhds, fun k ↦ zero_mem_innerFrechetNormalCone_iff.2 (hu₀Ω k)⟩,
      fun w hw ↦ ?_⟩
    obtain ⟨u, d, _, hu_lim, hd_lim, hd⟩ := mem_innerLimitingNormalCone_iff_exists_seq.1 hw
    have hd0 : ∀ᶠ k in atTop, d k = 0 := by
      filter_upwards [hu_lim.eventually (isOpen_interior.mem_nhds hx_int)] with k hk
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior (u k) hk
      have hd' := hd k
      rw [mem_innerFrechetNormalCone_iff_exists_pos] at hd'
      by_contra hdk0
      obtain ⟨δ, hδ, hline⟩ := hd'.2 (‖d k‖ / 2) (half_pos (norm_pos_iff.2 hdk0))
      let t : ℝ := min (r / (2 * ‖d k‖)) (δ / (2 * ‖d k‖))
      have hdk_pos : 0 < ‖d k‖ := norm_pos_iff.2 hdk0
      have ht : 0 < t := by positivity
      let y : H := u k + t • d k
      have hy_r : y ∈ Metric.ball (u k) r := by
        rw [Metric.mem_ball, dist_eq_norm, show y - u k = t • d k by dsimp [y]; abel,
          norm_smul, Real.norm_of_nonneg ht.le]
        calc t * ‖d k‖ ≤ (r / (2 * ‖d k‖)) * ‖d k‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hdk_pos.le
          _ = r / 2 := by field_simp [hdk_pos.ne']
          _ < r := half_lt_self hr
      have hyΩ : y ∈ Ω := interior_subset (hball hy_r)
      have hy_δ : ‖y - u k‖ < δ := by
        rw [show y - u k = t • d k by dsimp [y]; abel, norm_smul, Real.norm_of_nonneg ht.le]
        calc t * ‖d k‖ ≤ (δ / (2 * ‖d k‖)) * ‖d k‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hdk_pos.le
          _ = δ / 2 := by field_simp [hdk_pos.ne']
          _ < δ := half_lt_self hδ
      have hineq := hline y hyΩ hy_δ
      rw [show y - u k = t • d k by dsimp [y]; abel, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht.le] at hineq
      have hsq : t * ‖d k‖ * ‖d k‖ ≤ t * ‖d k‖ * (‖d k‖ / 2) := by linarith
      have hle : ‖d k‖ ≤ ‖d k‖ / 2 := (mul_le_mul_iff_right₀ (by positivity)).1 hsq
      linarith
    have hlim0 : Tendsto d atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hd0.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique hd_lim hlim0
  exact hv0 (mem_singleton_iff.1 (hzero ▸ hv))

/-- Every boundary point of a nonempty closed subset `Ω` of a finite-dimensional real Hilbert
space admits a unit limiting normal vector (Mordukhovich Prop. 1.2). -/
theorem exists_unit_mem_innerLimitingNormalCone_of_mem_frontier {Ω : Set H} (hΩ : IsClosed Ω)
    (hne : Ω.Nonempty) {x : H} (hx : x ∈ frontier Ω) :
    ∃ v ∈ innerLimitingNormalCone Ω x, ‖v‖ = 1 := by
  have hxΩ : x ∈ Ω := frontier_subset_iff_isClosed.2 hΩ hx
  have hnot_int : x ∉ interior Ω := hx.2
  have hex_seq : ∃ y : ℕ → H, (∀ k, y k ∉ Ω) ∧ Tendsto y atTop (𝓝 x) := by
    have hx_cl : x ∈ closure Ωᶜ := by
      rwa [closure_compl, mem_compl_iff]
    rw [Metric.mem_closure_iff] at hx_cl
    choose y hy_not hy_dist using fun k : ℕ ↦ hx_cl ((1 : ℝ) / ((k : ℝ) + 1)) (inv_nat_pos k)
    exact ⟨y, hy_not, tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by rw [dist_comm]; exact (hy_dist k).le)
        tendsto_inv_nat)⟩
  obtain ⟨y, hy_not, hy_lim⟩ := hex_seq
  have hex_near : ∀ k : ℕ, ∃ w : H, w ∈ Ω ∧ dist (y k) w = Metric.infDist (y k) Ω := fun k ↦ by
    obtain ⟨w, hw, hwd⟩ := hΩ.exists_infDist_eq_dist hne (y k)
    exact ⟨w, hw, hwd.symm⟩
  choose w hwΩ hwd using hex_near
  let v : ℕ → H := fun k ↦ (Metric.infDist (y k) Ω)⁻¹ • (y k - w k)
  have hv_norm : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    have hd_pos : 0 < Metric.infDist (y k) Ω := (hΩ.notMem_iff_infDist_pos hne).1 (hy_not k)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), ← dist_eq_norm, hwd k,
      inv_mul_cancel₀ hd_pos.ne']
  have hv_frechet : ∀ k, v k ∈ innerFrechetNormalCone Ω (w k) := fun k ↦ by
    have hd_pos : 0 < Metric.infDist (y k) Ω := (hΩ.notMem_iff_infDist_pos hne).1 (hy_not k)
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hwΩ k, fun ε hε ↦ ⟨2 * ε * Metric.infDist (y k) Ω, by positivity,
      fun z hzΩ hzw ↦ ?_⟩⟩
    have hle_dist : dist (y k) (w k) ≤ dist (y k) z :=
      (hwd k).trans_le (Metric.infDist_le_dist_of_mem hzΩ)
    have hsq : ‖y k - w k‖ ^ 2 ≤ ‖y k - z‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg hle_dist 2
    have hident : ‖y k - z‖ ^ 2 =
        ‖y k - w k‖ ^ 2 - 2 * ⟪y k - w k, z - w k⟫_ℝ + ‖z - w k‖ ^ 2 := by
      have heq : y k - z = (y k - w k) - (z - w k) := by abel
      rw [heq, norm_sub_sq_real]
    have hsub_inner : 2 * ⟪y k - w k, z - w k⟫_ℝ ≤ ‖z - w k‖ ^ 2 := by linarith
    dsimp [v]
    rw [real_inner_smul_left]
    have h1 : (Metric.infDist (y k) Ω)⁻¹ * ⟪y k - w k, z - w k⟫_ℝ ≤
        (Metric.infDist (y k) Ω)⁻¹ * ((1 / 2 : ℝ) * ‖z - w k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hd_pos.le)
    have h2 : (Metric.infDist (y k) Ω)⁻¹ * ((1 / 2 : ℝ) * ‖z - w k‖ ^ 2) ≤ ε * ‖z - w k‖ := by
      have hzw2 : ‖z - w k‖ ^ 2 ≤ (2 * ε * Metric.infDist (y k) Ω) * ‖z - w k‖ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hzw.le (norm_nonneg _)
      calc (Metric.infDist (y k) Ω)⁻¹ * ((1 / 2 : ℝ) * ‖z - w k‖ ^ 2)
          ≤ (Metric.infDist (y k) Ω)⁻¹ *
              ((1 / 2 : ℝ) * (2 * ε * Metric.infDist (y k) Ω * ‖z - w k‖)) := by gcongr
        _ = ε * ‖z - w k‖ := by field_simp [hd_pos.ne']
    exact h1.trans h2
  have hw_lim : Tendsto w atTop (𝓝 x) := by
    have hdw : Tendsto (fun k ↦ dist (y k) (w k)) atTop (𝓝 0) := by
      have hinf : Tendsto (fun k ↦ Metric.infDist (y k) Ω) atTop (𝓝 0) := by
        have hc := (Metric.continuous_infDist_pt Ω).tendsto x
        rw [Metric.infDist_zero_of_mem hxΩ] at hc
        exact hc.comp hy_lim
      exact hinf.congr fun k ↦ (hwd k).symm
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      (by simpa using (tendsto_iff_dist_tendsto_zero.1 hy_lim).add hdw)
    calc dist (w k) x ≤ dist (w k) (y k) + dist (y k) x := dist_triangle _ _ _
      _ = dist (y k) x + dist (y k) (w k) := by rw [dist_comm (w k) (y k), add_comm]
  have hv_sph : ∀ k, v k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hv_norm k
  obtain ⟨vBar, hvBar_sph, φ, hφ, hv_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hv_sph
  refine ⟨vBar, (mem_innerLimitingNormalCone_iff_exists_seq (S := Ω)).2
    ⟨fun k ↦ w (φ k), fun k ↦ v (φ k), fun k ↦ hwΩ (φ k),
      hw_lim.comp hφ.tendsto_atTop, hv_lim, fun k ↦ hv_frechet (φ k)⟩,
    by simpa [Metric.mem_sphere, dist_zero_right] using hvBar_sph⟩

end BoundaryNormals

/-! ### Normal Cones at Infinity and Directional Normal Cones at Infinity -/

section DirectionalNormalCones

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Directional normal cone to `Ω` in direction `u` at infinity:
`ξ ∈ innerDirInfNormalCone Ω u` iff there exist `x k ∈ Ω` with `‖x k‖ → +∞`, `‖x k‖⁻¹ • x k → u`,
and `ξ k ∈ innerFrechetNormalCone Ω (x k)` converging to `ξ`. -/
@[expose] def innerDirInfNormalCone (Ω : Set H) (u : H) : Set H :=
  {ξ : H | ∃ (x d : ℕ → H), (∀ k, d k ∈ innerFrechetNormalCone Ω (x k)) ∧
    dirTendstoAtInf x u ∧ Tendsto d atTop (𝓝 ξ)}

theorem innerDirInfNormalCone_def (Ω : Set H) (u : H) :
    innerDirInfNormalCone Ω u = {ξ : H | ∃ (x d : ℕ → H),
      (∀ k, d k ∈ innerFrechetNormalCone Ω (x k)) ∧ dirTendstoAtInf x u ∧ Tendsto d atTop (𝓝 ξ)} :=
  rfl

theorem innerDirInfNormalCone_subset_normalConeAtInfinity (Ω : Set H) (u : H) :
    innerDirInfNormalCone Ω u ⊆ normalConeAtInfinity Ω :=
  fun _ ⟨x, d, hd, hdir, hlim⟩ ↦ ⟨x, d, fun k ↦ (hd k).1, hdir.1, hd, hlim⟩

theorem innerDirInfNormalCone_eq_empty_of_notMem_asymptoticCone {Ω : Set H} {u : H}
    (hu : ‖u‖ = 1) (hnot : u ∉ asymptoticCone ℝ Ω) :
    innerDirInfNormalCone Ω u = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ξ ⟨x, d, hd, hdir, _⟩
  exact hnot ((mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu).2
    ⟨x, fun k ↦ (hd k).1, hdir.1, hdir.2⟩)

theorem zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone {Ω : Set H} {u : H}
    (hu : ‖u‖ = 1) (huΩ : u ∈ asymptoticCone ℝ Ω) :
    (0 : H) ∈ innerDirInfNormalCone Ω u := by
  obtain ⟨x, hxΩ, hx_inf, hx_dir⟩ := (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu).1 huΩ
  exact ⟨x, fun _ ↦ 0, fun k ↦ zero_mem_innerFrechetNormalCone_iff.2 (hxΩ k),
    ⟨hx_inf, hx_dir⟩, tendsto_const_nhds⟩

theorem smul_mem_innerDirInfNormalCone {Ω : Set H} {u ξ : H} {t : ℝ} (ht : 0 ≤ t)
    (hξ : ξ ∈ innerDirInfNormalCone Ω u) :
    t • ξ ∈ innerDirInfNormalCone Ω u := by
  obtain ⟨x, d, hd, hdir, hd_lim⟩ := hξ
  exact ⟨x, fun k ↦ t • d k, fun k ↦ smul_mem_innerFrechetNormalCone ht (hd k), hdir,
    hd_lim.const_smul t⟩

theorem innerDirInfNormalCone_univ {u : H} (hu : ‖u‖ = 1) :
    innerDirInfNormalCone (Set.univ : Set H) u = {0} := by
  ext ξ
  constructor
  · rintro ⟨x, d, hd, _, hd_lim⟩
    have hd0 : d = fun _ ↦ 0 := funext fun k ↦ by
      have hk := hd k
      rw [innerFrechetNormalCone_univ] at hk
      exact mem_singleton_iff.1 hk
    rw [hd0] at hd_lim
    exact mem_singleton_iff.1 (tendsto_nhds_unique hd_lim tendsto_const_nhds)
  · rintro rfl
    refine zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu ?_
    rw [mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu]
    refine ⟨fun k ↦ ((k : ℝ) + 1) • u, fun _ ↦ mem_univ _, ?_, ?_⟩
    · refine tendsto_nat_add_one.congr fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_smul, Real.norm_of_nonneg hpos.le, hu, mul_one, inv_smul_smul₀ hpos.ne']

/-- **Limiting-normal characterization**: the directional normal cone at infinity can
equivalently be defined as the outer limit of limiting normal cones
`innerLimitingNormalCone Ω (x k)` along `x k → ∞` in direction `u`. -/
theorem mem_innerDirInfNormalCone_iff_exists_seq_limiting [CompleteSpace H] {Ω : Set H}
    {u ξ : H} :
    ξ ∈ innerDirInfNormalCone Ω u ↔
      ∃ (x d : ℕ → H), (∀ k, d k ∈ innerLimitingNormalCone Ω (x k)) ∧
        dirTendstoAtInf x u ∧ Tendsto d atTop (𝓝 ξ) := by
  constructor
  · rintro ⟨x, d, hd, hdir, hd_lim⟩
    exact ⟨x, d, fun k ↦ innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ (hd k),
      hdir, hd_lim⟩
  · rintro ⟨x, d, hd, hdir, hd_lim⟩
    have hstep : ∀ k : ℕ, ∃ (z η : H), η ∈ innerFrechetNormalCone Ω z ∧
        ‖z - x k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧ ‖η - d k‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨x', d', _, hx'_lim, hd'_lim, hd'⟩ :=
        mem_innerLimitingNormalCone_iff_exists_seq.1 (hd k)
      obtain ⟨m, hm1, hm2⟩ := ((hx'_lim.eventually (Metric.ball_mem_nhds (x k) (inv_nat_pos k))).and
        (hd'_lim.eventually (Metric.ball_mem_nhds (d k) (inv_nat_pos k)))).exists
      exact ⟨x' m, d' m, hd' m, le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm1),
        le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.1 hm2)⟩
    choose z η hη_mem hzx hηd using hstep
    have hz_dir : dirTendstoAtInf z u :=
      dirTendstoAtInf_of_sub_tendsto_zero hdir
        (squeeze_zero (fun _ ↦ norm_nonneg _) hzx tendsto_inv_nat)
    have hη_lim : Tendsto η atTop (𝓝 ξ) := by
      have h0 : Tendsto (fun k ↦ η k - d k) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hηd tendsto_inv_nat)
      simpa using h0.add hd_lim
    exact ⟨z, η, hη_mem, hz_dir, hη_lim⟩

end DirectionalNormalCones

section DirectionalNormalConesFinite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma unbounded_subseq_norm_aux {v : ℕ → H}
    (hunb : ¬ ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖v (ψ k)‖ := by
  have htail : ∀ (N : ℕ) (C : ℝ), ∃ n ≥ N, C ≤ ‖v n‖ := fun N C ↦ by
    by_contra h
    push Not at h
    let M : ℝ := (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ (fun i ↦ ‖v i‖)
    refine hunb ⟨max C M, fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact le_max_of_le_right (Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_range.2 hn))
    · exact le_max_of_le_left (h n (by omega)).le
  choose next hnext_ge hnext_norm using fun (k : ℕ) (prev : ℕ) ↦ htail (prev + 1) ((k : ℝ) + 1)
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (htail 0 1)) fun k pk ↦ next (k + 1) pk
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (hnext_ge (k + 1) (ψ k)), fun k ↦ ?_⟩
  cases k with
  | zero => simpa [ψ] using (Classical.choose_spec (htail 0 1)).2
  | succ k => simpa [ψ] using hnext_norm (k + 1) (ψ k)

/-- **Sphere-union decomposition**: the normal cone at infinity is the union of directional
normal cones at infinity over unit asymptotic directions
`u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1`. -/
theorem normalConeAtInfinity_eq_iUnion_innerDirInfNormalCone (Ω : Set H) :
    normalConeAtInfinity Ω =
      ⋃ u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere (0 : H) 1, innerDirInfNormalCone Ω u := by
  ext ξ
  constructor
  · rintro ⟨x, d, hxΩ, hx_inf, hd, hd_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_inf.eventually (eventually_gt_atTop (0 : ℝ)))
    let y : ℕ → H := fun k ↦ ‖x (k + N)‖⁻¹ • x (k + N)
    have hy_sph : ∀ k, y k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      have hpos : 0 < ‖x (k + N)‖ := hN (k + N) (Nat.le_add_left N k)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨u, hu_sph, φ, hφ, hu_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hy_sph
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have hx_sub_inf : Tendsto (fun k ↦ ‖x (φ k + N)‖) atTop atTop :=
      hx_inf.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    have hu_cone : u ∈ asymptoticCone ℝ Ω :=
      (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
        ⟨fun k ↦ x (φ k + N), fun k ↦ hxΩ (φ k + N), hx_sub_inf, hu_lim⟩
    refine mem_iUnion₂.2 ⟨u, ⟨hu_cone, hu_sph⟩, fun k ↦ x (φ k + N), fun k ↦ d (φ k + N),
      fun k ↦ hd (φ k + N), ⟨hx_sub_inf, hu_lim⟩,
      hd_lim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)⟩
  · intro h
    obtain ⟨u, _, hξ⟩ := mem_iUnion₂.1 h
    exact innerDirInfNormalCone_subset_normalConeAtInfinity Ω u hξ

/-- **Boundary nontriviality characterization**: when `Ω` is closed and
`u ∈ asymptoticCone ℝ Ω ∩ Metric.sphere 0 1`, `innerDirInfNormalCone Ω u ≠ {0}` if and only if
`u ∈ asymptoticCone ℝ (frontier Ω)`. -/
theorem innerDirInfNormalCone_ne_singleton_zero_iff {Ω : Set H} (hΩ : IsClosed Ω) {u : H}
    (hu_sph : u ∈ Metric.sphere (0 : H) 1) (hu_cone : u ∈ asymptoticCone ℝ Ω) :
    innerDirInfNormalCone Ω u ≠ {0} ↔ u ∈ asymptoticCone ℝ (frontier Ω) := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
  constructor
  · intro hne
    have h0 : (0 : H) ∈ innerDirInfNormalCone Ω u :=
      zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone hu_norm hu_cone
    have hex : ∃ ξ ∈ innerDirInfNormalCone Ω u, ξ ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (eq_singleton_iff_unique_mem.2 ⟨h0, h⟩)
    obtain ⟨ξ, hξ, hξ0⟩ := hex
    obtain ⟨x, d, hd, hdir, hd_lim⟩ :=
      mem_innerDirInfNormalCone_iff_exists_seq_limiting.1 hξ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hd_lim.eventually (isOpen_ne.mem_nhds hξ0))
    have hbd : ∀ k, x (k + N) ∈ frontier Ω := fun k ↦
      mem_frontier_of_ne_zero_mem_innerLimitingNormalCone (hd (k + N))
        (hN (k + N) (Nat.le_add_left N k))
    exact (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).2
      ⟨fun k ↦ x (k + N), hbd, hdir.1.comp (tendsto_add_atTop_nat N),
        hdir.2.comp (tendsto_add_atTop_nat N)⟩
  · intro hu_bd
    obtain ⟨x, hx_bd, hx_inf, hx_dir⟩ :=
      (mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm).1 hu_bd
    have hxΩ : ∀ k, x k ∈ Ω := fun k ↦ (frontier_subset_iff_isClosed.2 hΩ) (hx_bd k)
    have hneΩ : Ω.Nonempty := ⟨x 0, hxΩ 0⟩
    choose v hv_mem hv_norm using fun k ↦
      exists_unit_mem_innerLimitingNormalCone_of_mem_frontier hΩ hneΩ (hx_bd k)
    have hv_sph : ∀ k, v k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      simpa [Metric.mem_sphere, dist_zero_right] using hv_norm k
    obtain ⟨vBar, hvBar_sph, φ, hφ, hv_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hv_sph
    have hvBar_mem : vBar ∈ innerDirInfNormalCone Ω u :=
      mem_innerDirInfNormalCone_iff_exists_seq_limiting.2
        ⟨fun k ↦ x (φ k), fun k ↦ v (φ k), fun k ↦ hv_mem (φ k),
          ⟨hx_inf.comp hφ.tendsto_atTop, hx_dir.comp hφ.tendsto_atTop⟩, hv_lim⟩
    have hvBar0 : vBar ≠ 0 := by
      have hn : ‖vBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvBar_sph
      intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    intro heq
    rw [heq, mem_singleton_iff] at hvBar_mem
    exact hvBar0 hvBar_mem

/-- **Directional normal cone intersection rule (locally closed sets)**: under local closedness
of `Ω₁` and `Ω₂` around `Ω₁ ∩ Ω₂` and the directional qualification
`innerDirInfNormalCone Ω₁ u ∩ (-innerDirInfNormalCone Ω₂ u) ⊆ {0}`, the directional normal
cone to `Ω₁ ∩ Ω₂` at infinity in unit direction `u` is contained in the Minkowski sum. -/
theorem innerDirInfNormalCone_inter_subset_of_isLocallyClosed {Ω₁ Ω₂ : Set H}
    (h₁ : ∀ x ∈ Ω₁ ∩ Ω₂, ∃ r > (0 : ℝ), IsClosed (Ω₁ ∩ Metric.closedBall x r))
    (h₂ : ∀ x ∈ Ω₁ ∩ Ω₂, ∃ r > (0 : ℝ), IsClosed (Ω₂ ∩ Metric.closedBall x r))
    {u : H} (hu : ‖u‖ = 1)
    (hqual : innerDirInfNormalCone Ω₁ u ∩ (-innerDirInfNormalCone Ω₂ u) ⊆ {0}) :
    innerDirInfNormalCone (Ω₁ ∩ Ω₂) u ⊆
      innerDirInfNormalCone Ω₁ u + innerDirInfNormalCone Ω₂ u := by
  have hloc : ∃ R > (0 : ℝ), ∀ x ∈ (Ω₁ ∩ Ω₂) ∩ dirInfNhds R (1 / R) u,
      innerLimitingNormalCone Ω₁ x ∩ (-innerLimitingNormalCone Ω₂ x) ⊆ {0} := by
    by_contra h
    push Not at h
    choose x hx_mem hneq using fun k : ℕ ↦ h ((k : ℝ) + 1) (by positivity)
    have hex_w : ∀ k : ℕ, ∃ w : H,
        w ∈ innerLimitingNormalCone Ω₁ (x k) ∩ (-innerLimitingNormalCone Ω₂ (x k)) ∧ w ≠ 0 := by
      intro k
      by_contra hnone
      push Not at hnone
      exact hneq k fun w hw ↦ hnone w hw
    choose w hw_mem hw0 using hex_w
    let η : ℕ → H := fun k ↦ (‖w k‖)⁻¹ • w k
    have hη_sph : ∀ k, η k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      have hpos : 0 < ‖w k‖ := norm_pos_iff.2 (hw0 k)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨ηBar, hηBar_sph, φ, hφ, hη_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hη_sph
    have hx_dir : dirTendstoAtInf x u := by
      rw [dirTendstoAtInf_iff_forall_dirInfNhds hu]
      intro R δ hR hδ
      obtain ⟨N, hN⟩ : ∃ N : ℕ, R ≤ (N : ℝ) + 1 ∧ 1 / ((N : ℝ) + 1) ≤ δ := by
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt R
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
        refine ⟨max N₁ N₂, ?_, ?_⟩
        · have hle : (N₁ : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left N₁ N₂
          linarith
        · have hpos : (0 : ℝ) < ((max N₁ N₂ : ℕ) : ℝ) + 1 := by positivity
          have hle : (N₂ : ℝ) ≤ ((max N₁ N₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right N₁ N₂
          have h1 : 1 / δ < ((max N₁ N₂ : ℕ) : ℝ) + 1 := by linarith
          rw [div_le_iff₀ hpos]
          have := (div_lt_iff₀ hδ).1 h1
          linarith
      filter_upwards [eventually_ge_atTop N] with k hk
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      refine dirInfNhds_mono (by linarith) ?_ (hx_mem k).2
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) := by gcongr
        _ ≤ δ := hN.2
    have hη_mem₁ : ηBar ∈ innerDirInfNormalCone Ω₁ u :=
      mem_innerDirInfNormalCone_iff_exists_seq_limiting.2
        ⟨fun k ↦ x (φ k), fun k ↦ η (φ k), fun k ↦
          smul_mem_innerLimitingNormalCone (inv_nonneg.2 (norm_nonneg _)) (hw_mem (φ k)).1,
          ⟨hx_dir.1.comp hφ.tendsto_atTop, hx_dir.2.comp hφ.tendsto_atTop⟩, hη_lim⟩
    have hη_mem₂ : -ηBar ∈ innerDirInfNormalCone Ω₂ u :=
      mem_innerDirInfNormalCone_iff_exists_seq_limiting.2
        ⟨fun k ↦ x (φ k), fun k ↦ (‖w (φ k)‖)⁻¹ • (-w (φ k)), fun k ↦
          smul_mem_innerLimitingNormalCone (inv_nonneg.2 (norm_nonneg _))
            (by simpa [Set.mem_neg] using (hw_mem (φ k)).2),
          ⟨hx_dir.1.comp hφ.tendsto_atTop, hx_dir.2.comp hφ.tendsto_atTop⟩,
          by simpa [smul_neg] using hη_lim.neg⟩
    have hη0 : ηBar = 0 := mem_singleton_iff.1 (hqual ⟨hη_mem₁, by simpa using hη_mem₂⟩)
    have h1 : ‖ηBar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hηBar_sph
    rw [hη0, norm_zero] at h1
    norm_num at h1
  obtain ⟨R, hR, hR_qual⟩ := hloc
  intro ξ hξ
  obtain ⟨x, d, hd_mem, hx_dir, hd_lim⟩ := hξ
  have hx_ev : ∀ᶠ k in atTop, x k ∈ dirInfNhds R (1 / R) u :=
    (dirTendstoAtInf_iff_forall_dirInfNhds hu).1 hx_dir R (1 / R) hR (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx_ev
  have hex_split : ∀ k : ℕ, ∃ v₁ v₂ : H,
      v₁ ∈ innerLimitingNormalCone Ω₁ (x (k + N)) ∧
      v₂ ∈ innerLimitingNormalCone Ω₂ (x (k + N)) ∧
      d (k + N) = v₁ + v₂ := fun k ↦ by
    have hxk_inter : x (k + N) ∈ Ω₁ ∩ Ω₂ := (hd_mem (k + N)).1
    have hxk_qual := hR_qual (x (k + N)) ⟨hxk_inter, hN (k + N) (Nat.le_add_left N k)⟩
    have hsub := innerLimitingNormalCone_inter_subset
      (h₁ (x (k + N)) hxk_inter) (h₂ (x (k + N)) hxk_inter) hxk_qual
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ :=
      hsub (innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ (hd_mem (k + N)))
    exact ⟨v₁, v₂, hv₁, hv₂, hv_eq.symm⟩
  choose v₁ v₂ hv₁ hv₂ hv_eq using hex_split
  have hv₁_bdd : ∃ C : ℝ, ∀ k, ‖v₁ k‖ ≤ C := by
    by_contra hunb
    obtain ⟨ψ, hψ, hψ_norm⟩ := unbounded_subseq_norm_aux hunb
    let s : ℕ → H := fun m ↦ (‖v₁ (ψ m)‖)⁻¹ • v₁ (ψ m)
    have hs_mem : ∀ m, s m ∈ Metric.sphere (0 : H) 1 := fun m ↦ by
      have hpos : 0 < ‖v₁ (ψ m)‖ := lt_of_lt_of_le (by positivity) (hψ_norm m)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨w, hw_sph, θ, hθ, hw_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hs_mem
    have hinv_lim : Tendsto (fun m ↦ (‖v₁ (ψ (θ m))‖)⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ inv_nonneg.2 (norm_nonneg _)) (fun m ↦ by
        rw [inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) (hψ_norm (θ m)))]
        have h1 : (1 : ℝ) = ((θ m : ℝ) + 1) * (1 / ((θ m : ℝ) + 1)) := by field_simp
        calc (1 : ℝ) = ((θ m : ℝ) + 1) * (1 / ((θ m : ℝ) + 1)) := h1
          _ ≤ ‖v₁ (ψ (θ m))‖ * (1 / ((θ m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (hψ_norm (θ m)) (by positivity)
          _ = 1 / ((θ m : ℝ) + 1) * ‖v₁ (ψ (θ m))‖ := mul_comm _ _)
        (tendsto_inv_nat.comp hθ.tendsto_atTop)
    have hsum_lim : Tendsto (fun m ↦ v₁ (ψ (θ m)) + v₂ (ψ (θ m))) atTop (𝓝 ξ) :=
      ((hd_lim.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop).comp hθ.tendsto_atTop
        |>.congr fun m ↦ hv_eq (ψ (θ m))
    have hscaled : Tendsto (fun m ↦ (‖v₁ (ψ (θ m))‖)⁻¹ • (v₁ (ψ (θ m)) + v₂ (ψ (θ m))))
        atTop (𝓝 0) := by
      simpa [zero_smul] using hinv_lim.smul hsum_lim
    have hv₂_lim : Tendsto (fun m ↦ (‖v₁ (ψ (θ m))‖)⁻¹ • v₂ (ψ (θ m))) atTop (𝓝 (-w)) := by
      have heq : (fun m ↦ (‖v₁ (ψ (θ m))‖)⁻¹ • v₂ (ψ (θ m))) =
          fun m ↦ (‖v₁ (ψ (θ m))‖)⁻¹ • (v₁ (ψ (θ m)) + v₂ (ψ (θ m))) - s (θ m) := by
        ext m; dsimp [s]; rw [smul_add]; abel
      rw [heq]
      simpa [zero_sub] using hscaled.sub hw_lim
    have hx_sub : dirTendstoAtInf (fun m ↦ x (ψ (θ m) + N)) u :=
      ⟨(hx_dir.1.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).comp hθ.tendsto_atTop,
        (hx_dir.2.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).comp hθ.tendsto_atTop⟩
    have hw₁_cone : w ∈ innerDirInfNormalCone Ω₁ u :=
      mem_innerDirInfNormalCone_iff_exists_seq_limiting.2
        ⟨fun m ↦ x (ψ (θ m) + N), fun m ↦ s (θ m),
          fun m ↦ smul_mem_innerLimitingNormalCone (inv_nonneg.2 (norm_nonneg _)) (hv₁ (ψ (θ m))),
          hx_sub, hw_lim⟩
    have hw₂_cone : -w ∈ innerDirInfNormalCone Ω₂ u :=
      mem_innerDirInfNormalCone_iff_exists_seq_limiting.2
        ⟨fun m ↦ x (ψ (θ m) + N), fun m ↦ (‖v₁ (ψ (θ m))‖)⁻¹ • v₂ (ψ (θ m)),
          fun m ↦ smul_mem_innerLimitingNormalCone (inv_nonneg.2 (norm_nonneg _)) (hv₂ (ψ (θ m))),
          hx_sub, hv₂_lim⟩
    have hw0 : w = 0 := mem_singleton_iff.1 (hqual ⟨hw₁_cone, by simpa using hw₂_cone⟩)
    have hnorm1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    rw [hw0, norm_zero] at hnorm1
    norm_num at hnorm1
  obtain ⟨C, hC⟩ := hv₁_bdd
  have hv₁_cb : ∀ k, v₁ k ∈ Metric.closedBall (0 : H) C := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC k
  obtain ⟨w₁, _, ψ, hψ, hw₁_lim⟩ := (isCompact_closedBall (0 : H) C).tendsto_subseq hv₁_cb
  have hw₂_lim : Tendsto (fun m ↦ v₂ (ψ m)) atTop (𝓝 (ξ - w₁)) := by
    have heq : (fun m ↦ v₂ (ψ m)) = fun m ↦ d (ψ m + N) - v₁ (ψ m) := by
      ext m; rw [hv_eq (ψ m)]; abel
    rw [heq]
    exact ((hd_lim.comp (tendsto_add_atTop_nat N)).comp hψ.tendsto_atTop).sub hw₁_lim
  have hx_sub : dirTendstoAtInf (fun m ↦ x (ψ m + N)) u :=
    ⟨hx_dir.1.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop),
      hx_dir.2.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)⟩
  have hw₁_cone : w₁ ∈ innerDirInfNormalCone Ω₁ u :=
    mem_innerDirInfNormalCone_iff_exists_seq_limiting.2
      ⟨fun m ↦ x (ψ m + N), fun m ↦ v₁ (ψ m), fun m ↦ hv₁ (ψ m), hx_sub, hw₁_lim⟩
  have hw₂_cone : ξ - w₁ ∈ innerDirInfNormalCone Ω₂ u :=
    mem_innerDirInfNormalCone_iff_exists_seq_limiting.2
      ⟨fun m ↦ x (ψ m + N), fun m ↦ v₂ (ψ m), fun m ↦ hv₂ (ψ m), hx_sub, hw₂_lim⟩
  exact ⟨w₁, hw₁_cone, ξ - w₁, hw₂_cone, add_sub_cancel w₁ ξ⟩

/-- **Directional normal cone intersection rule (closed sets)**: for closed sets `Ω₁` and `Ω₂`,
the directional normal cone to `Ω₁ ∩ Ω₂` at infinity in unit direction `u` is contained in the
Minkowski sum under `innerDirInfNormalCone Ω₁ u ∩ (-innerDirInfNormalCone Ω₂ u) ⊆ {0}`. -/
theorem innerDirInfNormalCone_inter_subset {Ω₁ Ω₂ : Set H}
    (h₁ : IsClosed Ω₁) (h₂ : IsClosed Ω₂) {u : H} (hu : ‖u‖ = 1)
    (hqual : innerDirInfNormalCone Ω₁ u ∩ (-innerDirInfNormalCone Ω₂ u) ⊆ {0}) :
    innerDirInfNormalCone (Ω₁ ∩ Ω₂) u ⊆
      innerDirInfNormalCone Ω₁ u + innerDirInfNormalCone Ω₂ u :=
  innerDirInfNormalCone_inter_subset_of_isLocallyClosed
    (fun _ _ ↦ ⟨1, zero_lt_one, h₁.inter Metric.isClosed_closedBall⟩)
    (fun _ _ ↦ ⟨1, zero_lt_one, h₂.inter Metric.isClosed_closedBall⟩) hu hqual

end DirectionalNormalConesFinite

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def wedgeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≥ 0 ∧ (1 / 2 : ℝ) * x 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0}

private lemma isClosed_wedgeSet : IsClosed wedgeSet := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) ≤ x 0} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * x 0 ≤ x 1} :=
    isClosed_le (continuous_const.mul (PiLp.continuous_apply 2 _ 0)) (PiLp.continuous_apply 2 _ 1)
  have h3 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 2 * x 0} :=
    isClosed_le (PiLp.continuous_apply 2 _ 1) (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
  exact h1.inter (h2.inter h3)

private lemma frechetNormal_wedge_of_pos {x v : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hv : v ∈ innerFrechetNormalCone wedgeSet x) :
    ((1 / 2 : ℝ) * x 0 < x 1 → v 0 + 2 * v 1 ≤ 0) ∧
      (x 1 < 2 * x 0 → 0 ≤ v 0 ∧ v 1 = -2 * v 0) ∧
      (x 1 < 2 * x 0 ∧ (1 / 2 : ℝ) * x 0 < x 1 → v = 0) := by
  rw [mem_innerFrechetNormalCone_iff_exists_pos] at hv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hdir : ∀ d : EuclideanSpace ℝ (Fin 2),
      (∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀, x + t • d ∈ wedgeSet) → ⟪v, d⟫_ℝ ≤ 0 := by
    rintro d ⟨δ₀, hδ₀, hd⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hv.2 (ε / ‖d‖) (div_pos hε hd_pos)
      let t : ℝ := min (δ₀ / 2) (δ / (2 * ‖d‖))
      have ht : 0 < t := by positivity
      have ht_δ₀ : t ∈ Ioo 0 δ₀ := ⟨ht, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩
      have hlt : ‖(x + t • d) - x‖ < δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        calc t * ‖d‖ ≤ (δ / (2 * ‖d‖)) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le
          _ = δ / 2 := by field_simp [hd_pos.ne']
          _ < δ := half_lt_self hδ
      have hineq := hball (x + t • d) (hd t ht_δ₀) hlt
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le]
        at hineq
      have h1 : t * ⟪v, d⟫_ℝ ≤ t * ε := by
        have heq : (ε / ‖d‖) * (t * ‖d‖) = t * ε := by field_simp [hd_pos.ne']
        linarith
      have h2 := (mul_le_mul_iff_right₀ ht).1 h1
      linarith
  refine ⟨fun hlow ↦ ?_, fun hhigh ↦ ?_, fun ⟨hhigh, hlow⟩ ↦ ?_⟩
  · have h_ray : ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀,
        x + t • (e₀ + (2 : ℝ) • e₁) ∈ wedgeSet := by
      let δ₀ : ℝ := min ((2 / 3 : ℝ) * (x 1 - (1 / 2 : ℝ) * x 0)) 1
      have hδ₀ : 0 < δ₀ := by positivity
      refine ⟨δ₀, hδ₀, fun t ⟨ht0, ht⟩ ↦ ?_⟩
      have hx_w := hv.1
      have h0 : (x + t • (e₀ + (2 : ℝ) • e₁)) 0 = x 0 + t := by simp [e₀, e₁]
      have h1 : (x + t • (e₀ + (2 : ℝ) • e₁)) 1 = x 1 + 2 * t := by simp [e₀, e₁]; ring
      refine ⟨by linarith, ?_, ?_⟩ <;> simp only [h0, h1]
      · have hle : t ≤ (2 / 3 : ℝ) * (x 1 - (1 / 2 : ℝ) * x 0) :=
          ht.le.trans (min_le_left _ _)
        linarith
      · linarith [hx_w.2.2]
    have hle := hdir (e₀ + (2 : ℝ) • e₁) h_ray
    rw [inner_add_right, real_inner_smul_right] at hle
    simp only [e₀, e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hle
    linarith
  · have h_ray_neg : ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀,
        x + t • (-e₀ + (-(1 / 2 : ℝ)) • e₁) ∈ wedgeSet := by
      let δ₀ : ℝ := min (min (x 0 / 2) ((2 / 3 : ℝ) * (2 * x 0 - x 1))) 1
      have hδ₀ : 0 < δ₀ := by positivity
      refine ⟨δ₀, hδ₀, fun t ⟨ht0, ht⟩ ↦ ?_⟩
      have hx_w := hv.1
      have h0 : (x + t • (-e₀ + (-(1 / 2 : ℝ)) • e₁)) 0 = x 0 - t := by simp [e₀, e₁]; ring
      have h1 : (x + t • (-e₀ + (-(1 / 2 : ℝ)) • e₁)) 1 = x 1 - (1 / 2 : ℝ) * t := by
        simp [e₀, e₁]; ring
      refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1]
      · have hle : t ≤ x 0 / 2 := ht.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        linarith
      · linarith [hx_w.2.1]
      · have hle : t ≤ (2 / 3 : ℝ) * (2 * x 0 - x 1) :=
          ht.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith
    have hle_neg := hdir (-e₀ + (-(1 / 2 : ℝ)) • e₁) h_ray_neg
    rw [inner_add_right, inner_neg_right, real_inner_smul_right] at hle_neg
    simp only [e₀, e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hle_neg
    have h_ray_pos : ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀,
        x + t • (e₀ + (1 / 2 : ℝ) • e₁) ∈ wedgeSet := by
      refine ⟨1, zero_lt_one, fun t ⟨ht0, _⟩ ↦ ?_⟩
      have hx_w := hv.1
      have h0 : (x + t • (e₀ + (1 / 2 : ℝ) • e₁)) 0 = x 0 + t := by simp [e₀, e₁]
      have h1 : (x + t • (e₀ + (1 / 2 : ℝ) • e₁)) 1 = x 1 + (1 / 2 : ℝ) * t := by
        simp [e₀, e₁]; ring
      refine ⟨by linarith, ?_, ?_⟩ <;> simp only [h0, h1]
      · linarith [hx_w.2.1]
      · linarith
    have hle_pos := hdir (e₀ + (1 / 2 : ℝ) • e₁) h_ray_pos
    rw [inner_add_right, real_inner_smul_right] at hle_pos
    simp only [e₀, e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hle_pos
    have h_ray_up : ∃ δ₀ > (0 : ℝ), ∀ t ∈ Ioo 0 δ₀, x + t • e₁ ∈ wedgeSet := by
      refine ⟨2 * x 0 - x 1, by linarith, fun t ⟨ht0, ht⟩ ↦ ?_⟩
      have hx_w := hv.1
      have h0 : (x + t • e₁) 0 = x 0 := by simp [e₁]
      have h1 : (x + t • e₁) 1 = x 1 + t := by simp [e₁]
      refine ⟨by linarith, ?_, ?_⟩ <;> simp only [h0, h1]
      · linarith [hx_w.2.1]
      · linarith
    have hle_up := hdir e₁ h_ray_up
    simp only [e₁, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hle_up
    exact ⟨by linarith, by linarith⟩
  · have h_int : x ∈ interior wedgeSet := by
      have hx0_open : IsOpen {z : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < z 0} :=
        isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
      have h1_open : IsOpen {z : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) * z 0 < z 1} :=
        isOpen_lt (continuous_const.mul (PiLp.continuous_apply 2 _ 0)) (PiLp.continuous_apply 2 _ 1)
      have h2_open : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 < 2 * z 0} :=
        isOpen_lt (PiLp.continuous_apply 2 _ 1) (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
      refine mem_interior.2 ⟨{z | 0 < z 0} ∩ ({z | (1 / 2 : ℝ) * z 0 < z 1} ∩
        {z | z 1 < 2 * z 0}), ?_, hx0_open.inter (h1_open.inter h2_open), ⟨hx0, hlow, hhigh⟩⟩
      intro z ⟨hz0, hz1, hz2⟩
      exact ⟨hz0.le, hz1.le, hz2.le⟩
    by_contra hv0
    have hfr := mem_frontier_of_ne_zero_mem_innerLimitingNormalCone
      (innerFrechetNormalCone_subset_innerLimitingNormalCone wedgeSet x
        (mem_innerFrechetNormalCone_iff_exists_pos.2 hv)) hv0
    exact hfr.2 h_int

/-- Positive `[Nontrivial]` witness for the directional normal cone at infinity on the planar
wedge `{x ∈ ℝ² | x₀ ≥ 0, (1/2)x₀ ≤ x₁ ≤ 2x₀}`: in direction `u = (2/√5, 1/√5)`, the
directional normal cone equals `{(a, -2a) | a ≥ 0}` and omits `{0}`-orthogonal rays along the
upper edge. -/
theorem exists_nontrivial_innerDirInfNormalCone_wedge :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2)),
      IsClosed Ω ∧ ‖u‖ = 1 ∧ u ∈ asymptoticCone ℝ Ω ∧
        innerDirInfNormalCone Ω u =
          {ξ : EuclideanSpace ℝ (Fin 2) | 0 ≤ ξ 0 ∧ ξ 1 = -2 * ξ 0} := by
  let u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) / Real.sqrt 5 else 1 / Real.sqrt 5)
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [u, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (Real.sqrt_nonneg 5), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_one]
    field_simp
    linarith [hsq5]
  have hu_cone : u ∈ asymptoticCone ℝ wedgeSet := by
    rw [mem_asymptoticCone_iff_exists_seq_of_norm_eq_one hu_norm]
    refine ⟨fun k ↦ ((k : ℝ) + 1) • u, fun k ↦ ?_, ?_, ?_⟩
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h0 : (((k : ℝ) + 1) • u) 0 = ((k : ℝ) + 1) * (2 / Real.sqrt 5) := by
        simp [u, smul_eq_mul]
      have h1 : (((k : ℝ) + 1) • u) 1 = ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by
        simp [u, smul_eq_mul]
      have hnn : 0 ≤ ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by positivity
      have hmul : 2 * (((k : ℝ) + 1) * (2 / Real.sqrt 5)) =
          4 * (((k : ℝ) + 1) * (1 / Real.sqrt 5)) := by ring
      refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1]
      · positivity
      · exact le_of_eq (by ring)
      · linarith
    · refine tendsto_nat_add_one.congr fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [norm_smul, Real.norm_of_nonneg hpos.le, hu_norm, mul_one, inv_smul_smul₀ hpos.ne']
  refine ⟨wedgeSet, u, isClosed_wedgeSet, hu_norm, hu_cone, ?_⟩
  ext ξ
  constructor
  · rintro ⟨x, d, hd, hdir, hd_lim⟩
    have hx_dir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 (2 / Real.sqrt 5)) :=
      ((PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
        simp [smul_eq_mul]
    have hx_dir1 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 1) atTop (𝓝 (1 / Real.sqrt 5)) :=
      ((PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hdir.2).congr fun k ↦ by
        simp [smul_eq_mul]
    have hgap : Tendsto (fun k ↦ ‖x k‖⁻¹ * (2 * x k 0 - x k 1)) atTop
        (𝓝 (3 / Real.sqrt 5)) := by
      have h := (hx_dir0.const_mul 2).sub hx_dir1
      have hlim_eq : 2 * (2 / Real.sqrt 5) - 1 / Real.sqrt 5 = 3 / Real.sqrt 5 := by ring
      rw [hlim_eq] at h
      exact h.congr fun k ↦ by ring
    have hev0 : ∀ᶠ k in atTop, 0 < x k 0 := by
      filter_upwards [hx_dir0.eventually
          (Ioi_mem_nhds (show (1 : ℝ) / Real.sqrt 5 < 2 / Real.sqrt 5 by gcongr; norm_num)),
        hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk_norm
      have hk_inv : 0 < ‖x k‖⁻¹ := inv_pos.2 hk_norm
      have hk_mul : 0 < ‖x k‖⁻¹ * x k 0 := lt_trans (by positivity) hk1
      exact (mul_pos_iff_of_pos_left hk_inv).1 hk_mul
    have hev_high : ∀ᶠ k in atTop, x k 1 < 2 * x k 0 := by
      filter_upwards [hgap.eventually
          (Ioi_mem_nhds (show (1 : ℝ) / Real.sqrt 5 < 3 / Real.sqrt 5 by gcongr; norm_num)),
        hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk_norm
      have hk_inv : 0 < ‖x k‖⁻¹ := inv_pos.2 hk_norm
      have hk_mul : 0 < ‖x k‖⁻¹ * (2 * x k 0 - x k 1) := lt_trans (by positivity) hk1
      linarith [(mul_pos_iff_of_pos_left hk_inv).1 hk_mul]
    have hlin : ∀ᶠ k in atTop, d k 0 ≥ 0 ∧ d k 1 = -2 * d k 0 := by
      filter_upwards [hev0, hev_high] with k hk0 hkhigh
      exact (frechetNormal_wedge_of_pos hk0 (hd k)).2.1 hkhigh
    have hd0_lim : Tendsto (fun k ↦ d k 0) atTop (𝓝 (ξ 0)) :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hd_lim
    have hd1_lim : Tendsto (fun k ↦ d k 1) atTop (𝓝 (ξ 1)) :=
      (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hd_lim
    refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hd0_lim (hlin.mono fun _ hk ↦ hk.1), ?_⟩
    have heq_lim : Tendsto (fun k ↦ d k 1 + 2 * d k 0) atTop (𝓝 (ξ 1 + 2 * ξ 0)) :=
      hd1_lim.add (hd0_lim.const_mul 2)
    have hzero : Tendsto (fun k ↦ d k 1 + 2 * d k 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hlin.mono fun _ hk ↦ by linarith [hk.2])
    linarith [tendsto_nhds_unique heq_lim hzero]
  · rintro ⟨hξ0, hξ1⟩
    refine ⟨fun k ↦ ((k : ℝ) + 1) • u, fun _ ↦ ξ, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
    · rw [mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨?_, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
      · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h0 : (((k : ℝ) + 1) • u) 0 = ((k : ℝ) + 1) * (2 / Real.sqrt 5) := by
          simp [u, smul_eq_mul]
        have h1 : (((k : ℝ) + 1) • u) 1 = ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by
          simp [u, smul_eq_mul]
        have hnn : 0 ≤ ((k : ℝ) + 1) * (1 / Real.sqrt 5) := by positivity
        have hmul : 2 * (((k : ℝ) + 1) * (2 / Real.sqrt 5)) =
            4 * (((k : ℝ) + 1) * (1 / Real.sqrt 5)) := by ring
        refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1]
        · positivity
        · exact le_of_eq (by ring)
        · linarith
      · have hy_low : (1 / 2 : ℝ) * y 0 ≤ y 1 := hy.2.1
        have hinner : ⟪ξ, y - ((k : ℝ) + 1) • u⟫_ℝ ≤ 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, Fin.isValue, ↓reduceIte,
            one_ne_zero, RCLike.inner_apply, conj_trivial]
          have hsub : y 0 - ((k : ℝ) + 1) * (2 / Real.sqrt 5) -
              2 * (y 1 - ((k : ℝ) + 1) * (1 / Real.sqrt 5)) = y 0 - 2 * y 1 := by ring
          calc (y 0 - ((k : ℝ) + 1) * (2 / Real.sqrt 5)) * ξ 0 +
                (y 1 - ((k : ℝ) + 1) * (1 / Real.sqrt 5)) * ξ 1
              = ξ 0 * (y 0 - ((k : ℝ) + 1) * (2 / Real.sqrt 5) -
                  2 * (y 1 - ((k : ℝ) + 1) * (1 / Real.sqrt 5))) := by rw [hξ1]; ring
            _ = ξ 0 * (y 0 - 2 * y 1) := by rw [hsub]
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ0 (by linarith)
        exact hinner.trans (mul_nonneg hε.le (norm_nonneg _))
    · refine ⟨tendsto_nat_add_one.congr fun k ↦ ?_,
        tendsto_const_nhds.congr fun k ↦ ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
      · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [norm_smul, Real.norm_of_nonneg hpos.le, hu_norm, mul_one, inv_smul_smul₀ hpos.ne']

private lemma isClosed_range_mul_two_pow (c : ℝ) (hc : 0 < c) :
    IsClosed (Set.range (fun n : ℕ ↦ c * (2 : ℝ) ^ n)) := by
  refine isSeqClosed_iff_isClosed.1 fun a x ha hx ↦ ?_
  choose n hn using ha
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hx.eventually (Metric.ball_mem_nhds x one_pos))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|x| + 1) / c)
  let F : Set ℝ := ((Finset.range N₀).image (fun m : ℕ ↦ c * (2 : ℝ) ^ m) : Finset ℝ)
  have hF_closed : IsClosed F := Finset.finite_toSet _ |>.isClosed
  have hx_mem : ∀ k ≥ K₀, a k ∈ F := fun k hk ↦ by
    have hlt : a k < |x| + 1 := by
      have hdist : |a k - x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 (hK₀ k hk)
      linarith [(abs_lt.1 hdist).2, le_abs_self x]
    have hpow : (n k : ℝ) < (2 : ℝ) ^ (n k) := by
      exact_mod_cast Nat.lt_two_pow_self (n := n k)
    have hlt' : c * (n k : ℝ) < c * (N₀ : ℝ) := by
      calc c * (n k : ℝ) < c * (2 : ℝ) ^ (n k) := mul_lt_mul_of_pos_left hpow hc
        _ = a k := hn k
        _ < |x| + 1 := hlt
        _ < c * (N₀ : ℝ) := (div_lt_iff₀' hc).1 hN₀
    have hn_lt : n k < N₀ := by
      exact_mod_cast lt_of_mul_lt_mul_left hlt' hc.le
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨n k, Finset.mem_range.2 hn_lt, hn k⟩)
  have hxF : x ∈ F := hF_closed.mem_of_tendsto hx (eventually_atTop.2 ⟨K₀, hx_mem⟩)
  obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hxF)
  exact ⟨m, hm⟩

private lemma one_mem_innerDirInfNormalCone_mul_two_pow (c : ℝ) (hc : 0 < c) :
    (1 : ℝ) ∈ innerDirInfNormalCone (Set.range (fun n : ℕ ↦ c * (2 : ℝ) ^ n)) 1 := by
  let S : Set ℝ := Set.range (fun n : ℕ ↦ c * (2 : ℝ) ^ n)
  let x : ℕ → ℝ := fun k ↦ c * (2 : ℝ) ^ k
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by positivity
  refine ⟨x, fun _ ↦ (1 : ℝ), fun k ↦ ?_, ?_, tendsto_const_nhds⟩
  · rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨⟨k, rfl⟩, fun ε hε ↦ ⟨c / 2, half_pos hc, fun y hy hlt ↦ ?_⟩⟩
    obtain ⟨m, rfl⟩ := hy
    have hmk : m = k := by
      by_contra hne
      have hdiff : (1 : ℝ) ≤ |(2 : ℝ) ^ m - (2 : ℝ) ^ k| := by
        rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
        · have hpow : (2 : ℕ) ^ m + 1 ≤ 2 ^ k := Nat.pow_lt_pow_right one_lt_two hlt'
          have hreal : (2 : ℝ) ^ m + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hpow
          rw [abs_of_neg (by linarith)]
          linarith
        · have hpow : (2 : ℕ) ^ k + 1 ≤ 2 ^ m := Nat.pow_lt_pow_right one_lt_two hgt'
          have hreal : (2 : ℝ) ^ k + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
          rw [abs_of_pos (by linarith)]
          linarith
      rw [Real.norm_eq_abs, show c * (2 : ℝ) ^ m - x k = c * ((2 : ℝ) ^ m - (2 : ℝ) ^ k) by
        dsimp [x]; ring, abs_mul, abs_of_pos hc] at hlt
      have hle : c ≤ c * |(2 : ℝ) ^ m - (2 : ℝ) ^ k| := by
        simpa using mul_le_mul_of_nonneg_left hdiff hc.le
      linarith
    subst hmk
    simp [x]
  · refine ⟨?_, ?_⟩
    · refine ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hc).congr
        fun k ↦ by dsimp [x]; rw [abs_of_pos (by positivity)]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (hx_pos k).le, smul_eq_mul, inv_mul_cancel₀ (hx_pos k).ne']

/-- Negative `[Nontrivial]` witness for Cartesian products: neither inclusion holds in general
between `innerDirInfNormalCone (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) u` and the product of directional
normal cones on `WithLp 2 (ℝ × ℝ)`: for `Ω₁ = Ω₂ = Ici 0` in direction `(1, 0)`, `(0, -1)` lies
in the product cone while `Ici 0` has no `0`-asymptotic direction; for `Ω₁ = {2^n}` and
`Ω₂ = {3 * 2^n}` in direction `(1/√2, 1/√2)`, each factor cone in direction `1` is `Set.univ`
while the product directional normal cone is `∅`. -/
theorem exists_nontrivial_innerDirInfNormalCone_prod_ne :
    (∃ (Ω₁ Ω₂ : Set ℝ) (u : WithLp 2 (ℝ × ℝ)),
      IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ ‖u‖ = 1 ∧
        ¬ (innerDirInfNormalCone (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) u ⊆
          WithLp.ofLp ⁻¹' (innerDirInfNormalCone Ω₁ u.ofLp.1 ×ˢ
            innerDirInfNormalCone Ω₂ u.ofLp.2))) ∧
    (∃ (Ω₁ Ω₂ : Set ℝ) (u₁ u₂ : ℝ) (u : WithLp 2 (ℝ × ℝ)),
      IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
        u = ‖WithLp.toLp 2 (u₁, u₂)‖⁻¹ • WithLp.toLp 2 (u₁, u₂) ∧
        ¬ (WithLp.ofLp ⁻¹' (innerDirInfNormalCone Ω₁ u₁ ×ˢ innerDirInfNormalCone Ω₂ u₂) ⊆
          innerDirInfNormalCone (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) u)) := by
  constructor
  · let u : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
    have hu_norm : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      simp [u]
    refine ⟨Set.Ici 0, Set.Ici 0, u, isClosed_Ici, isClosed_Ici, hu_norm, fun hsub ↦ ?_⟩
    let v : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (-1 : ℝ))
    have hmem : v ∈ innerDirInfNormalCone
        (WithLp.ofLp ⁻¹' (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) u := by
      let x : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦ WithLp.toLp 2 ((k : ℝ) + 1, (0 : ℝ))
      refine ⟨x, fun _ ↦ v, fun k ↦ ?_, ⟨?_, ?_⟩, tendsto_const_nhds⟩
      · rw [mem_innerFrechetNormalCone_iff_exists_pos]
        refine ⟨⟨by change (0 : ℝ) ≤ (k : ℝ) + 1; positivity,
            by change (0 : ℝ) ≤ (0 : ℝ); exact le_rfl⟩,
          fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
        have hy2 : 0 ≤ y.ofLp.2 := hy.2
        have hinner : ⟪v, y - x k⟫_ℝ = -y.ofLp.2 := by
          rw [WithLp.prod_inner_apply]
          simp [v, x]
        exact (hinner ▸ neg_nonpos.2 hy2).trans (mul_nonneg hε.le (norm_nonneg _))
      · refine tendsto_nat_add_one.congr fun k ↦ ?_
        rw [← sq_eq_sq₀ (by positivity) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp [x, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      · refine tendsto_const_nhds.congr fun k ↦ ?_
        have hx_norm : ‖x k‖ = (k : ℝ) + 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
          simp [x, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        apply (WithLp.equiv 2 (ℝ × ℝ)).injective
        rw [hx_norm]
        exact Prod.ext (by simp [x, u, smul_eq_mul, inv_mul_cancel₀ hk_pos.ne'])
          (by simp [x, u, smul_eq_mul])
    have hv_prod := hsub hmem
    obtain ⟨y, e, _, hdir, _⟩ := hv_prod.2
    have hnorm_one : ∀ᶠ k in atTop, ‖‖y k‖⁻¹ • y k‖ = (1 : ℝ) := by
      filter_upwards [hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le), inv_mul_cancel₀ hk.ne']
    have hnorm_lim : Tendsto (fun k ↦ ‖‖y k‖⁻¹ • y k‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hnorm_one.mono fun _ h ↦ h.symm)
    have hnorm_zero : Tendsto (fun k ↦ ‖‖y k‖⁻¹ • y k‖) atTop (𝓝 (0 : ℝ)) := by
      have h := (continuous_norm.tendsto u.ofLp.2).comp hdir.2
      simp only [u, norm_zero] at h
      exact h
    linarith [tendsto_nhds_unique hnorm_lim hnorm_zero]
  · let Ω₁ : Set ℝ := Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n)
    let Ω₂ : Set ℝ := Set.range (fun n : ℕ ↦ 3 * (2 : ℝ) ^ n)
    let p₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
    have hp₁_pos : 0 < ‖p₁‖ := norm_pos_iff.2 fun h ↦ by
      have := congrArg (fun q : WithLp 2 (ℝ × ℝ) ↦ q.ofLp.1) h
      simp [p₁] at this
    let u : WithLp 2 (ℝ × ℝ) := ‖p₁‖⁻¹ • p₁
    refine ⟨Ω₁, Ω₂, 1, 1, u,
      by simpa only [Ω₁, one_mul] using isClosed_range_mul_two_pow 1 zero_lt_one,
      isClosed_range_mul_two_pow 3 (by norm_num),
      by norm_num, by norm_num, rfl, fun hsub ↦ ?_⟩
    have hmem₁ : (1 : ℝ) ∈ innerDirInfNormalCone Ω₁ 1 := by
      simpa only [Ω₁, one_mul] using one_mem_innerDirInfNormalCone_mul_two_pow 1 zero_lt_one
    have hmem₂ : (1 : ℝ) ∈ innerDirInfNormalCone Ω₂ 1 :=
      one_mem_innerDirInfNormalCone_mul_two_pow 3 (by norm_num)
    have hp₁_mem : p₁ ∈ innerDirInfNormalCone (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) u :=
      hsub ⟨hmem₁, hmem₂⟩
    obtain ⟨x, d, hd_mem, hdir, _⟩ := hp₁_mem
    have hx_mem : ∀ k, (x k).ofLp.1 ∈ Ω₁ ∧ (x k).ofLp.2 ∈ Ω₂ := fun k ↦ (hd_mem k).1
    choose n hn using fun k ↦ (hx_mem k).1
    choose m hm using fun k ↦ (hx_mem k).2
    have hc_pos : 0 < ‖p₁‖⁻¹ := inv_pos.2 hp₁_pos
    have hlim1 : Tendsto (fun k ↦ ‖x k‖⁻¹ * (x k).ofLp.1) atTop (𝓝 ‖p₁‖⁻¹) := by
      have h := ((continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous).tendsto u).comp hdir.2
      have heq : (Prod.fst ∘ ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)) u = ‖p₁‖⁻¹ := by
        simp [u, p₁, smul_eq_mul]
      rw [heq] at h
      refine h.congr fun k ↦ ?_
      simp [smul_eq_mul]
    have hlim2 : Tendsto (fun k ↦ ‖x k‖⁻¹ * (x k).ofLp.2) atTop (𝓝 ‖p₁‖⁻¹) := by
      have h := ((continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous).tendsto u).comp hdir.2
      have heq : (Prod.snd ∘ ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)) u = ‖p₁‖⁻¹ := by
        simp [u, p₁, smul_eq_mul]
      rw [heq] at h
      refine h.congr fun k ↦ ?_
      simp [smul_eq_mul]
    have hratio : Tendsto (fun k ↦ (x k).ofLp.2 / (x k).ofLp.1) atTop (𝓝 1) := by
      have hdiv := hlim2.div hlim1 hc_pos.ne'
      rw [div_self hc_pos.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hxk_pos
      have hx1_ne : (x k).ofLp.1 ≠ 0 := by rw [← hn k]; positivity
      have hxk_ne : ‖x k‖⁻¹ ≠ 0 := inv_ne_zero hxk_pos.ne'
      dsimp only [Pi.div_apply]
      field_simp [hx1_ne, hxk_ne]
    obtain ⟨k, hk⟩ := eventually_atTop.1
      (hratio.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)))
    specialize hk k le_rfl
    rw [Real.dist_eq, ← hm k, ← hn k] at hk
    have hgap : (1 / 4 : ℝ) ≤ |3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k - 1| := by
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m k := by positivity
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n k := by positivity
      rcases le_or_gt (n k) (m k) with hnm | hmn
      · have hle : (2 : ℝ) ^ n k ≤ (2 : ℝ) ^ m k := by gcongr; norm_num
        have h3 : (3 : ℝ) ≤ 3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k := by
          rw [le_div_iff₀ h2n_pos]; linarith
        linarith [le_abs_self (3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k - 1)]
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmn) with heq | hlt2
        · have hdiv : 3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k = 3 / 2 := by
            rw [← heq, pow_succ]
            field_simp [h2m_pos.ne']
          rw [hdiv]; norm_num
        · have hle_nat : m k + 2 ≤ n k := hlt2
          have hpow : (2 : ℝ) ^ (m k + 2) ≤ (2 : ℝ) ^ n k := by gcongr; norm_num
          rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
          have hle : 3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k ≤ 3 / 4 := by
            rw [div_le_div_iff₀ h2n_pos (by norm_num : (0 : ℝ) < 4)]
            linarith
          have hneg : 1 / 4 ≤ -(3 * (2 : ℝ) ^ m k / (2 : ℝ) ^ n k - 1) := by linarith
          exact hneg.trans (neg_le_abs _)
    exact absurd hk (not_lt.2 hgap)

end Witnesses

end VariationalAnalysis
