module

public import PaperLib.Topology.MetricSpace.RoundMetric.Defs

import Mathlib.Analysis.Convex.Topology

/-!
# Linear Metric Spaces, Radial Monotonicity, and Strict Convexity Theorems

This module develops the foundational theory of real linear pseudometric spaces
(`[PseudoMetricSpace X] [AddCommGroup X] [IsIsometricVAdd X X]`, with `Module ℝ X` and
`ContinuousSMul ℝ X`):
1. **Linear metric utilities**: translation-invariant distance identities, uniform/topological
   additivity, and radial distance continuity.
2. **Sastry--Naidu radial strict monotonicity**: `Metric.strictMonoOn_dist_zero_smul`.
3. **Ball convexity, Vasil'ev's theorem, and Singh--Narang's theorem**: convexity of open and closed
   balls, and equivalence of strict convexity with strict ball convexity in round and sleek linear
   metric spaces.

## Main declarations

- `Metric.dist_eq_dist_zero_sub`, `Metric.dist_zero_neg`,
  `Metric.isUniformAddGroup_of_isIsometricVAdd`, `Metric.isTopologicalAddGroup_of_isIsometricVAdd`,
  `Metric.continuous_dist_zero_smul`.
- `Metric.strictMonoOn_dist_zero_smul`.
- `Metric.convex_closedBall_of_isBallConvexLinearMetric`,
  `Metric.convex_ball_of_isBallConvexLinearMetric`,
  `Metric.isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isRound`,
  `Metric.isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isSleek`.

## References

* Jitender Singh, T. D. Narang, *Round and sleek subspaces of linear metric spaces and metric
  spaces*, arXiv:2209.03101 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Pointwise Topology

/-! ### 1. Foundational Linear Metric Lemmas -/

namespace Metric

section LinearMetricBasic

variable {X : Type*} [PseudoMetricSpace X] [AddCommGroup X] [IsIsometricVAdd X X]

/-- In a translation-invariant additive group pseudometric space,
$\mathrm{dist}(x, y) = \mathrm{dist}(0, x - y)$. -/
theorem dist_eq_dist_zero_sub (x y : X) : dist x y = dist (0 : X) (x - y) := by
  rw [← dist_sub_right x y y, sub_self, dist_comm]

/-- In a translation-invariant additive group pseudometric space,
$\mathrm{dist}(0, -x) = \mathrm{dist}(0, x)$. -/
theorem dist_zero_neg (x : X) : dist (0 : X) (-x) = dist (0 : X) x := by
  rw [← dist_add_right 0 (-x) x, zero_add, neg_add_cancel, dist_comm]

/-- Every additive commutative group equipped with a translation-invariant pseudometric is a
uniform additive group. -/
theorem isUniformAddGroup_of_isIsometricVAdd : IsUniformAddGroup X := by
  refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {p q} hpq ↦ ?_⟩⟩
  have h1 : dist p.1 q.1 < ε / 2 := (le_max_left _ _).trans_lt hpq
  have h2 : dist p.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt hpq
  calc dist (p.1 - p.2) (q.1 - q.2)
      ≤ dist (p.1 - p.2) (q.1 - p.2) + dist (q.1 - p.2) (q.1 - q.2) := dist_triangle _ _ _
    _ = dist p.1 q.1 + dist p.2 q.2 := by
        rw [dist_sub_right, sub_eq_add_neg, sub_eq_add_neg, dist_add_left, dist_neg_neg]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Every additive commutative group equipped with a translation-invariant pseudometric is a
topological additive group. -/
theorem isTopologicalAddGroup_of_isIsometricVAdd : IsTopologicalAddGroup X :=
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_isIsometricVAdd
  inferInstance

end LinearMetricBasic

/-- Continuity of $t \mapsto \mathrm{dist}(0, t \cdot x)$ under continuous scalar multiplication. -/
theorem continuous_dist_zero_smul {X : Type*} [PseudoMetricSpace X] [Zero X] [SMul ℝ X]
    [ContinuousSMul ℝ X] (x : X) : Continuous (fun t : ℝ ↦ dist (0 : X) (t • x)) :=
  continuous_const.dist (continuous_id.smul continuous_const)

/-! ### 2. Sastry--Naidu Radial Strict Monotonicity -/

/-- **Sastry--Naidu Radial Strict Monotonicity Theorem**: in a strictly convex real metric module
with continuous scalar multiplication, $t \mapsto \mathrm{dist}(0, t \cdot x)$ is strictly
increasing on $[0, \infty)$ for $x \neq 0$. -/
theorem strictMonoOn_dist_zero_smul {X : Type*} [MetricSpace X] [AddCommGroup X] [Module ℝ X]
    [ContinuousSMul ℝ X] [IsStrictlyConvexLinearMetric X] {x : X} (hx : x ≠ 0) :
    StrictMonoOn (fun t : ℝ ↦ dist (0 : X) (t • x)) (Ici 0) := by
  let f : ℝ → ℝ := fun t ↦ dist (0 : X) (t • x)
  have hf_cont : Continuous f := continuous_dist_zero_smul x
  have hf0 : f 0 = 0 := by simp [f]
  have hf_pos : ∀ {t : ℝ}, 0 < t → 0 < f t := fun {t} ht ↦
    dist_pos.mpr (smul_ne_zero ht.ne' hx).symm
  have hf_mid : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≠ b → f ((a + b) / 2) < max (f a) (f b) := by
    intro a b ha hb hab
    let r : ℝ := max (f a) (f b)
    have hr : 0 < r := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · exact (hf_pos (hb.lt_of_ne hab)).trans_le (le_max_right _ _)
      · exact (hf_pos ha_pos).trans_le (le_max_left _ _)
    have ha_cb : a • x ∈ closedBall (0 : X) r := by
      rw [mem_closedBall, dist_comm]; exact le_max_left _ _
    have hb_cb : b • x ∈ closedBall (0 : X) r := by
      rw [mem_closedBall, dist_comm]; exact le_max_right _ _
    have hab_x : a • x ≠ b • x := fun h ↦
      smul_ne_zero (sub_ne_zero.mpr hab) hx (by rw [sub_smul, h, sub_self])
    have hball := isStrictlyConvexLinearMetric_iff.mp ‹_› hr ha_cb hb_cb hab_x
    have hmid_eq : (2⁻¹ : ℝ) • (a • x + b • x) = ((a + b) / 2) • x := by
      rw [← add_smul, smul_smul]; ring_nf
    rwa [hmid_eq, mem_ball, dist_comm] at hball
  intro s hs t ht hst
  change f s < f t
  rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
  · rw [hf0]; exact hf_pos hst
  have ht_pos : 0 < t := hs_pos.trans hst
  by_contra! hle
  have hno_int : ∀ u ∈ Ioo 0 t, ¬ IsMaxOn f (Icc 0 t) u := by
    intro u ⟨hu0, hut⟩ hmax
    let δ : ℝ := min u (t - u) / 2
    have hδ : 0 < δ := half_pos (lt_min hu0 (sub_pos.mpr hut))
    have hδu : δ ≤ u :=
      (half_le_self (le_min hu0.le (sub_nonneg.mpr hut.le))).trans (min_le_left _ _)
    have hδt : δ ≤ t - u :=
      (half_le_self (le_min hu0.le (sub_nonneg.mpr hut.le))).trans (min_le_right _ _)
    have h1 : u - δ ∈ Icc 0 t := ⟨by linarith, by linarith⟩
    have h2 : u + δ ∈ Icc 0 t := ⟨by linarith, by linarith⟩
    have hmid_lt := hf_mid h1.1 h2.1 (by linarith)
    rw [show (u - δ + (u + δ)) / 2 = u by ring] at hmid_lt
    exact hmid_lt.not_ge (max_le (isMaxOn_iff.mp hmax _ h1) (isMaxOn_iff.mp hmax _ h2))
  obtain ⟨m, hm_mem, hm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht_pos.le⟩ hf_cont.continuousOn
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
    linarith [hf_pos hs_pos, hm0 ▸ isMaxOn_iff.mp hm_max s ⟨hs_pos.le, hst.le⟩]
  have hm_eq_t : m = t := hm_mem.2.eq_or_lt.resolve_right fun hmt ↦
    hno_int m ⟨hm_mem.1.lt_of_ne hm_ne0.symm, hmt⟩ hm_max
  exact hno_int s ⟨hs_pos, hst⟩
    (isMaxOn_iff.mpr fun v hv ↦ (isMaxOn_iff.mp hm_max v hv).trans (hm_eq_t ▸ hle))

/-! ### 3. Ball Convexity, Vasil'ev's Theorem, and Singh--Narang's Theorem -/

section BallConvexity

variable {X : Type*} [PseudoMetricSpace X] [AddCommGroup X] [Module ℝ X]
  [IsIsometricVAdd X X] [ContinuousSMul ℝ X]

private lemma convex_of_isClosed_of_midpoint_mem {s : Set X} (hs : IsClosed s)
    (hmid : ∀ ⦃x y : X⦄, x ∈ s → y ∈ s → (2⁻¹ : ℝ) • (x + y) ∈ s) : Convex ℝ s := by
  intro x hx y hy a b ha hb hab
  rw [eq_sub_of_add_eq hab]
  let g : ℝ → X := fun t ↦ (1 - t) • x + t • y
  have hg_eq : g = fun t ↦ x + t • (y - x) := by
    ext t; simp only [g, sub_smul, one_smul, smul_sub]; abel
  have hg_cont : Continuous g := by
    rw [hg_eq]; exact (continuous_const_vadd x).comp (continuous_id.smul continuous_const)
  have hg_mid : ∀ u v : ℝ, (2⁻¹ : ℝ) • (g u + g v) = g ((u + v) / 2) := by
    intro u v
    simp only [hg_eq, smul_add, smul_smul]
    rw [show (2⁻¹ : ℝ) • x + (2⁻¹ * u) • (y - x) + ((2⁻¹ : ℝ) • x + (2⁻¹ * v) • (y - x)) =
      ((2⁻¹ : ℝ) + 2⁻¹) • x + (2⁻¹ * u + 2⁻¹ * v) • (y - x) by rw [add_smul, add_smul]; abel,
      show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, one_smul,
      show (2⁻¹ : ℝ) * u + 2⁻¹ * v = (u + v) / 2 by ring]
  let A : Set ℝ := Icc 0 1 ∩ g ⁻¹' s
  have hA_cpt : IsCompact A := isCompact_Icc.inter_right (hs.preimage hg_cont)
  have hb_Icc : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  suffices hbA_mem : b ∈ A from hbA_mem.2
  by_contra hbA
  obtain ⟨u, ⟨huA, hub⟩, hu_max⟩ := (hA_cpt.inter_right isClosed_Iic).exists_isMaxOn
    ⟨0, ⟨left_mem_Icc.mpr zero_le_one, by simpa [g] using hx⟩, hb⟩ continuousOn_id
  obtain ⟨v, ⟨hvA, hbv⟩, hv_min⟩ := (hA_cpt.inter_right isClosed_Ici).exists_isMinOn
    ⟨1, ⟨right_mem_Icc.mpr zero_le_one, by simpa [g] using hy⟩, hb_Icc.2⟩ continuousOn_id
  have huA' : u ∈ Icc 0 1 ∧ g u ∈ s := huA
  have hvA' : v ∈ Icc 0 1 ∧ g v ∈ s := hvA
  have hub_lt : u < b := hub.lt_of_ne fun h ↦ hbA (h ▸ huA)
  have hbv_lt : b < v := hbv.lt_of_ne fun h ↦ hbA (h.symm ▸ hvA)
  have hmA : (u + v) / 2 ∈ A :=
    ⟨⟨by linarith [huA'.1.1, hvA'.1.1], by linarith [huA'.1.2, hvA'.1.2]⟩,
      by rw [mem_preimage, ← hg_mid]; exact hmid huA'.2 hvA'.2⟩
  rcases le_total ((u + v) / 2) b with hmb | hbm
  · have hle : (u + v) / 2 ≤ u := isMaxOn_iff.mp hu_max _ ⟨hmA, hmb⟩; linarith
  · have hge : v ≤ (u + v) / 2 := isMinOn_iff.mp hv_min _ ⟨hmA, hbm⟩; linarith

/-- In a ball-convex linear pseudometric space, every closed ball is convex. -/
theorem convex_closedBall_of_isBallConvexLinearMetric [IsBallConvexLinearMetric X]
    (x : X) (r : ℝ) : Convex ℝ (closedBall x r) := by
  have hpos : ∀ {s : ℝ}, 0 < s → Convex ℝ (closedBall x s) := by
    intro s hs
    have h0 : Convex ℝ (closedBall (0 : X) s) :=
      convex_of_isClosed_of_midpoint_mem isClosed_closedBall
        (isBallConvexLinearMetric_iff.mp ‹_› hs)
    have hv : x +ᵥ closedBall (0 : X) s = closedBall x s := by
      ext y; simp only [mem_vadd_set, vadd_eq_add, mem_closedBall]
      refine ⟨by
          rintro ⟨z, hz, rfl⟩
          rw [dist_eq_dist_zero_sub, add_sub_cancel_left, dist_comm]; exact hz,
        fun hy ↦ ⟨y - x, ?_, add_sub_cancel x y⟩⟩
      rwa [dist_comm, ← dist_eq_dist_zero_sub]
    exact hv ▸ h0.vadd x
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [closedBall_eq_empty.mpr hr]; exact convex_empty
  · have h_inter : closedBall x 0 = ⋂ n : ℕ, closedBall x (1 / ((n : ℝ) + 1)) := by
      ext y; simp only [mem_closedBall, mem_iInter]
      refine ⟨fun hy n ↦ hy.trans (by positivity), fun hy ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; linarith [hy n]
    exact h_inter ▸ convex_iInter fun n ↦ hpos (by positivity)
  · exact hpos hr

/-- In a ball-convex linear pseudometric space, every open ball is convex. -/
theorem convex_ball_of_isBallConvexLinearMetric [IsBallConvexLinearMetric X]
    (x : X) (r : ℝ) : Convex ℝ (ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr]; exact convex_empty
  · intro u hu v hv a b ha hb hab
    rw [mem_ball] at hu hv ⊢
    let s : ℝ := (max (dist u x) (dist v x) + r) / 2
    have hmax : max (dist u x) (dist v x) < r := max_lt hu hv
    have hu_cb : u ∈ closedBall x s :=
      mem_closedBall.mpr (by dsimp only [s]; linarith [le_max_left (dist u x) (dist v x)])
    have hv_cb : v ∈ closedBall x s :=
      mem_closedBall.mpr (by dsimp only [s]; linarith [le_max_right (dist u x) (dist v x)])
    exact (mem_closedBall.mp (convex_closedBall_of_isBallConvexLinearMetric x s
      hu_cb hv_cb ha hb hab)).trans_lt (by dsimp only [s]; linarith)

/-- **Vasil'ev's Theorem**: every round strictly ball-convex linear pseudometric space is strictly
convex. -/
theorem isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isRound
    [IsStrictlyBallConvexLinearMetric X] [IsRoundMetricSpace X] :
    IsStrictlyConvexLinearMetric X := by
  refine isStrictlyConvexLinearMetric_iff.mpr fun r hr x y hx hy hxy ↦ ?_
  have hmem := isStrictlyBallConvexLinearMetric_iff.mp ‹_› hr hx hy hxy
    (show (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← smul_add,
    ← closure_ball_eq_closedBall (0 : X) hr] at hmem
  have hconv : Convex ℝ (ball (0 : X) r) := convex_ball_of_isBallConvexLinearMetric 0 r
  have hne : (interior (ball (0 : X) r)).Nonempty :=
    ⟨0, by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr⟩
  have _ : IsTopologicalAddGroup X := isTopologicalAddGroup_of_isIsometricVAdd
  rwa [hconv.interior_closure_eq_interior_of_nonempty_interior hne,
    isOpen_ball.interior_eq] at hmem

end BallConvexity

/-- **Singh--Narang's Theorem**: every sleek strictly ball-convex real module pseudometric space is
strictly convex. -/
theorem isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isSleek
    {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    [IsStrictlyBallConvexLinearMetric X] [IsSleekMetricSpace X] :
    IsStrictlyConvexLinearMetric X := by
  refine isStrictlyConvexLinearMetric_iff.mpr fun r hr x y hx hy hxy ↦ ?_
  have hmem := isStrictlyBallConvexLinearMetric_iff.mp ‹_› hr hx hy hxy
    (show (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  rwa [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← smul_add,
    interior_closedBall_eq_ball (0 : X) hr] at hmem

end Metric
