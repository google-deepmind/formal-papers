module

public import PaperLib.Dynamics.Meromorphic.LogarithmicTree
public import Mathlib.MeasureTheory.Measure.Prokhorov

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Frostman Cut Packing, Weak-* Limit Coding, and Antichain Measure Bounds

This module provides the geometric packing, weak-$*$ probability limit, and two-antichain Frostman
mass-counting estimates on branching trees of univalent logarithmic branches (`LogarithmicTree`):

1. **Planar area packing and coding convergence**:
   `Dynamics.LogarithmicTree.disjoint_balls_card_le` (Euclidean area bound for disjoint planar
   disks), `Dynamics.LogarithmicTree.geometric_limit_estimate` (Cauchy and tail error estimates for
   `3/2 * (1/4)^n * s_init` steps),
   `Dynamics.LogarithmicTree.mem_meromorphicEscapingSet_of_orbit_exp` (escaping-set membership from
   lifted right-half-plane orbits), `Dynamics.LogarithmicTree.measure_clopen_le_of_clusterPt`
   (clopen mass upper bound under weak-$*$ cluster points), and
   `Dynamics.LogarithmicTree.measure_finset_sum_apply`.
2. **Tree indexing, strict prefixes, and antichain cut bounds**:
   `Dynamics.LogarithmicTree.TreeIdx`, `Dynamics.LogarithmicTree.isStrictPrefix`,
   `Dynamics.LogarithmicTree.parentOf`, `Dynamics.LogarithmicTree.antichain_ball_card_le` (at most
   `432^2` incomparable nodes meeting a ball of radius `r`),
   `Dynamics.LogarithmicTree.two_antichain_parents_card_le` (at most `2 * 432^2` parent nodes of
   cut edges via absence of `3`-chains), `Dynamics.LogarithmicTree.parent_fiber_card_le`, and
   `Dynamics.LogarithmicTree.parent_fiber_weight_le`.

## Main declarations

* `Dynamics.LogarithmicTree.TreeIdx`, `Dynamics.LogarithmicTree.isStrictPrefix`,
  `Dynamics.LogarithmicTree.parentOf`
* `Dynamics.LogarithmicTree.disjoint_balls_card_le`,
  `Dynamics.LogarithmicTree.geometric_limit_estimate`,
  `Dynamics.LogarithmicTree.mem_meromorphicEscapingSet_of_orbit_exp`,
  `Dynamics.LogarithmicTree.measure_clopen_le_of_clusterPt`,
  `Dynamics.LogarithmicTree.measure_finset_sum_apply`
* `Dynamics.LogarithmicTree.antichain_ball_card_le`,
  `Dynamics.LogarithmicTree.two_antichain_parents_card_le`,
  `Dynamics.LogarithmicTree.parent_fiber_card_le`,
  `Dynamics.LogarithmicTree.parent_fiber_weight_le`

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Dynamics.LogarithmicTree

open Filter MeasureTheory Metric OnePoint Real Set Topology ValueDistribution
open scoped ENNReal NNReal

/-! ### Section 1: Area Packing, Geometric Limits, and Weak-* Coding Helpers -/

section AreaPackingAndCoding

/-- Euclidean planar area bound: if `S` indexes pairwise disjoint open disks `ball (c i) ρ` all
contained in `ball x R`, then `(S.card : ℝ) * ρ ^ 2 ≤ R ^ 2`. -/
theorem disjoint_balls_card_le {α : Type*} (S : Finset α) (c : α → ℂ) {ρ R : ℝ}
    {x : ℂ} (hρ : 0 < ρ) (hR : 0 < R)
    (hdisj : (S : Set α).PairwiseDisjoint fun i ↦ Metric.ball (c i) ρ)
    (hsub : ∀ i ∈ S, Metric.ball (c i) ρ ⊆ Metric.ball x R) :
    (S.card : ℝ) * ρ ^ 2 ≤ R ^ 2 := by
  have hunit_pos : 0 < volume (Metric.ball (0 : ℂ) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hunit_top : volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (x := (0 : ℂ)) (r := 1)).ne
  have hvol_eq : ∀ (y : ℂ) {r : ℝ}, 0 ≤ r →
      volume (Metric.ball y r) = ENNReal.ofReal (r ^ 2) * volume (Metric.ball (0 : ℂ) 1) :=
    fun y {r} hr ↦ by
      simpa [Complex.finrank_real_complex] using volume.addHaar_ball y hr
  have hsum_le : (S.card : ℝ≥0∞) * (ENNReal.ofReal (ρ ^ 2) * volume (Metric.ball (0 : ℂ) 1)) ≤
      ENNReal.ofReal (R ^ 2) * volume (Metric.ball (0 : ℂ) 1) := by
    calc (S.card : ℝ≥0∞) * (ENNReal.ofReal (ρ ^ 2) * volume (Metric.ball (0 : ℂ) 1))
        = ∑ _i ∈ S, ENNReal.ofReal (ρ ^ 2) * volume (Metric.ball (0 : ℂ) 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ S, volume (Metric.ball (c i) ρ) := by
            refine Finset.sum_congr rfl fun i _ ↦ (hvol_eq (c i) hρ.le).symm
      _ = volume (⋃ i ∈ S, Metric.ball (c i) ρ) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_ball.measurableSet).symm
      _ ≤ volume (Metric.ball x R) := measure_mono (Set.iUnion₂_subset hsub)
      _ = ENNReal.ofReal (R ^ 2) * volume (Metric.ball (0 : ℂ) 1) := hvol_eq x hR.le
  rw [← mul_assoc] at hsum_le
  have hcancel := (ENNReal.mul_le_mul_iff_left hunit_pos.ne' hunit_top).mp hsum_le
  rw [← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg R)).mp hcancel

/-- Cauchy convergence and `1/4`-geometric tail estimate for `3/2 * ((1/4)^n * s_init)` steps. -/
theorem geometric_limit_estimate {X : Type*} {x : ℕ → X → ℂ} {s_init : ℝ}
    (hs_init_nn : 0 ≤ s_init)
    (hstep : ∀ n : ℕ, ∀ σ : X, ‖x (n + 1) σ - x n σ‖ ≤ (3 / 2 : ℝ) * ((1 / 4 : ℝ) ^ n * s_init))
    (σ : X) :
    CauchySeq (fun n ↦ x n σ) ∧
      ∀ n m : ℕ, n ≤ m → ‖x m σ - x n σ‖ ≤ 2 * s_init * (1 / 4 : ℝ) ^ n := by
  have hc : CauchySeq (fun n ↦ x n σ) :=
    cauchySeq_of_le_geometric (1 / 4 : ℝ) ((3 / 2 : ℝ) * s_init) (by norm_num) fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      exact (hstep n σ).trans_eq (by ring)
  refine ⟨hc, fun n m hnm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hsum : ∀ j : ℕ, ‖x (n + j) σ - x n σ‖ ≤
      ∑ i ∈ Finset.range j, ‖x (n + i + 1) σ - x (n + i) σ‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, show n + (j + 1) = (n + j) + 1 by omega]
      have htri := norm_add_le (x (n + j + 1) σ - x (n + j) σ) (x (n + j) σ - x n σ)
      rw [show x (n + j + 1) σ - x (n + j) σ + (x (n + j) σ - x n σ) =
        x (n + j + 1) σ - x n σ by ring] at htri
      linarith
  have hgeom : ∑ i ∈ Finset.range k, ‖x (n + i + 1) σ - x (n + i) σ‖ ≤
      (3 / 2 : ℝ) * s_init * (1 / 4 : ℝ) ^ n * ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ‖x (n + i + 1) σ - x (n + i) σ‖
        ≤ (3 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (n + i) * s_init) := hstep (n + i) σ
      _ = (3 / 2 : ℝ) * s_init * (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ i := by
          rw [pow_add]; ring
  have hgeom_sum : ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) k]
    have hpow_nn : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
    calc ((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1)
        = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) := by ring
      _ ≤ (4 / 3 : ℝ) * 1 := by linarith
      _ = 4 / 3 := mul_one _
  calc ‖x (n + k) σ - x n σ‖
      ≤ ∑ i ∈ Finset.range k, ‖x (n + i + 1) σ - x (n + i) σ‖ := hsum k
    _ ≤ (3 / 2 : ℝ) * s_init * (1 / 4 : ℝ) ^ n * ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i := hgeom
    _ ≤ (3 / 2 : ℝ) * s_init * (1 / 4 : ℝ) ^ n * (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = 2 * s_init * (1 / 4 : ℝ) ^ n := by ring

/-- Lifted right-half-plane `G`-orbit criterion for membership in `meromorphicEscapingSet f`. -/
theorem mem_meromorphicEscapingSet_of_orbit_exp {f : ℂ → ℂ} {z_ref : ℂ} {a : ℝ}
    {G : ℂ → ℂ} (hG_f : ∀ w : ℂ, a < w.re →
      poleMultiplicity f (z_ref + Complex.exp (G w)) = 0 ∧
      meroEval f (z_ref + Complex.exp (G w)) = z_ref + Complex.exp w)
    {y : ℕ → ℂ} {k : ℕ → ℤ}
    (hy_re : ∀ n : ℕ, a < (y n).re)
    (hy_step : ∀ n : ℕ, y n = G (y (n + 1)) + (k n : ℂ) * (2 * Real.pi * Complex.I))
    (hy_tend : Tendsto (fun n : ℕ ↦ (y n).re) atTop atTop) :
    z_ref + Complex.exp (y 0) ∈ meromorphicEscapingSet f := by
  have horb_eq : ∀ n : ℕ,
      (meroEval f)^[n] (z_ref + Complex.exp (y 0)) = z_ref + Complex.exp (y n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hy_step n, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact (hG_f (y (n + 1)) (hy_re (n + 1))).2
  rw [mem_meromorphicEscapingSet_iff, hasInfiniteMeromorphicOrbit_iff]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [horb_eq n, hy_step n, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact (hG_f (y (n + 1)) (hy_re (n + 1))).1
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (Real.tendsto_exp_atTop.comp hy_tend))
      (B + ‖z_ref‖)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [horb_eq n]
    have htri : ‖Complex.exp (y n)‖ - ‖z_ref‖ ≤ ‖z_ref + Complex.exp (y n)‖ := by
      have h := norm_sub_le_norm_add (Complex.exp (y n)) z_ref
      rw [add_comm] at h
      simpa [sub_eq_add_neg] using h
    have hexp : B + ‖z_ref‖ ≤ ‖Complex.exp (y n)‖ := by
      rw [Complex.norm_exp]
      exact hN n hn
    linarith

/-- Portmanteau upper bound for clopen sets at a weak-$*$ cluster point of probability
measures. -/
theorem measure_clopen_le_of_clusterPt {Sym : Type*} [TopologicalSpace Sym]
    [MeasurableSpace Sym] [BorelSpace Sym]
    {PN : ℕ → ProbabilityMeasure Sym} {P : ProbabilityMeasure Sym}
    (hP : ClusterPt P (Filter.map PN Filter.atTop)) {E : Set Sym} (hE : IsClopen E)
    {B : ℝ} (hB_nn : 0 ≤ B) {N₁ : ℕ}
    (hbound : ∀ N ≥ N₁, ((PN N : Measure Sym) E) ≤ ENNReal.ofReal B) :
    ((P : Measure Sym) E) ≤ ENNReal.ofReal B := by
  let g : BoundedContinuousFunction Sym ℝ :=
    ⟨⟨E.indicator (1 : Sym → ℝ), hE.continuous_indicator continuous_const⟩, 1, fun x y ↦ by
      by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx, hy]⟩
  have hint : ∀ Q : ProbabilityMeasure Sym,
      ∫ x, g x ∂(Q : Measure Sym) = (Q : Measure Sym).real E :=
    fun Q ↦ MeasureTheory.integral_indicator_one hE.isOpen.measurableSet
  let L : Filter (ProbabilityMeasure Sym) := 𝓝 P ⊓ Filter.map PN Filter.atTop
  have _ : L.NeBot := hP
  have htend_int : Filter.Tendsto (fun Q : ProbabilityMeasure Sym ↦ (Q : Measure Sym).real E) L
      (𝓝 ((P : Measure Sym).real E)) := by
    have hid : Filter.Tendsto id L (𝓝 P) := tendsto_id.mono_left inf_le_left
    have ht0 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hid g
    rw [hint P] at ht0
    exact ht0.congr fun Q ↦ hint Q
  have hev_le : ∀ᶠ Q : ProbabilityMeasure Sym in L, (Q : Measure Sym).real E ≤ B :=
    Filter.mem_inf_of_right <| Filter.eventually_map.mpr <|
      (Filter.eventually_ge_atTop N₁).mono fun N hN ↦
        MeasureTheory.measureReal_def _ _ ▸ ENNReal.toReal_le_of_le_ofReal hB_nn (hbound N hN)
  have hreal_le : (P : Measure Sym).real E ≤ B := le_of_tendsto htend_int hev_le
  rw [MeasureTheory.measureReal_def] at hreal_le
  exact (ENNReal.ofReal_toReal (measure_ne_top (P : Measure Sym) E)) ▸
    ENNReal.ofReal_le_ofReal hreal_le

/-- Pointwise evaluation of a finite sum of measures on a set. -/
theorem measure_finset_sum_apply {X α : Type*} [MeasurableSpace X] (s : Finset α)
    (μ : α → Measure X) (S : Set X) : (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert hat]

end AreaPackingAndCoding

/-! ### Section 2: Tree Nodes, Prefix Antichains, and Parent-Fiber Frostman Bounds -/

section FrostmanPackingHelpers

/-- Node index `(n, u)` in the finite-branching tree `validWords children s_init`. -/
abbrev TreeIdx (children : ℝ → Finset (ℝ × ℤ)) (s_init : ℝ) : Type :=
  Σ n : ℕ, ↥(validWords children s_init n)

/-- Strict prefix relation on tree nodes `TreeIdx children s_init`. -/
def isStrictPrefix {children : ℝ → Finset (ℝ × ℤ)} {s_init : ℝ}
    (u₁ u₂ : TreeIdx children s_init) : Prop :=
  ∃ h : u₁.1 < u₂.1, truncWord h.le u₂.2.val = u₁.2.val

/-- Definitional formula for `isStrictPrefix`. -/
theorem isStrictPrefix_def {children : ℝ → Finset (ℝ × ℤ)} {s_init : ℝ}
    (u₁ u₂ : TreeIdx children s_init) :
    isStrictPrefix u₁ u₂ = (∃ h : u₁.1 < u₂.1, truncWord h.le u₂.2.val = u₁.2.val) := rfl

/-- Equivalent characterization of `isStrictPrefix`. -/
@[simp]
theorem isStrictPrefix_iff {children : ℝ → Finset (ℝ × ℤ)} {s_init : ℝ}
    {u₁ u₂ : TreeIdx children s_init} :
    isStrictPrefix u₁ u₂ ↔ ∃ h : u₁.1 < u₂.1, truncWord h.le u₂.2.val = u₁.2.val := Iff.rfl

/-- Strict prefixes are irreflexive. -/
theorem not_isStrictPrefix_self {children : ℝ → Finset (ℝ × ℤ)} {s_init : ℝ}
    (u : TreeIdx children s_init) : ¬ isStrictPrefix u u := fun ⟨h, _⟩ ↦ lt_irrefl _ h

/-- Parent of a tree node `TreeIdx children s_init` (fixing length `0`). -/
def parentOf {children : ℝ → Finset (ℝ × ℤ)} {s_init : ℝ}
    (w : TreeIdx children s_init) : TreeIdx children s_init :=
  match w with
  | ⟨0, u⟩ => ⟨0, u⟩
  | ⟨n + 1, u⟩ => ⟨n, ⟨Fin.init u.val, (mem_validWords_succ.mp u.property).1⟩⟩

/-- Value of `parentOf` on length-`0` nodes. -/
@[simp]
theorem parentOf_zero {children : ℝ → Finset (ℝ × ℤ)} {s_init : ℝ}
    (u : ↥(validWords children s_init 0)) :
    parentOf (⟨0, u⟩ : TreeIdx children s_init) = ⟨0, u⟩ := rfl

/-- Step formula for `parentOf` on positive-length nodes. -/
@[simp]
theorem parentOf_succ {children : ℝ → Finset (ℝ × ℤ)} {s_init : ℝ} {n : ℕ}
    (u : ↥(validWords children s_init (n + 1))) :
    parentOf (⟨n + 1, u⟩ : TreeIdx children s_init) =
      ⟨n, ⟨Fin.init u.val, (mem_validWords_succ.mp u.property).1⟩⟩ := rfl

/-- Witness check: `parentOf` drops one coordinate while `isStrictPrefix` detects strict
ancestors on a concrete single-child tree. -/
theorem parentOf_and_isStrictPrefix_witness :
    let ch : ℝ → Finset (ℝ × ℤ) := fun _ ↦ {(2, 0)}
    let u₀ : TreeIdx ch 1 := ⟨0, ⟨Fin.elim0, by simp⟩⟩
    let u₁ : TreeIdx ch 1 :=
      ⟨1, ⟨Fin.snoc Fin.elim0 (2, 0), snoc_mem_validWords.mpr ⟨by simp, by simp [ch]⟩⟩⟩
    parentOf u₁ = u₀ ∧ isStrictPrefix u₀ u₁ ∧ ¬ isStrictPrefix u₁ u₀ := by
  intro ch u₀ u₁
  refine ⟨?_, ?_, ?_⟩
  · simp [u₀, u₁, Fin.init_snoc (α := fun _ ↦ ℝ × ℤ)]
  · exact ⟨Nat.zero_lt_one, funext fun i ↦ Fin.elim0 i⟩
  · rintro ⟨hlt, _⟩; exact Nat.not_lt_zero 1 hlt

/-- Any prefix-antichain of valid nodes with `r ≤ scaleRadius u` whose `closedBall (s_u/8)` images
intersect `ball x r` has cardinality at most `432 ^ 2`. -/
theorem antichain_ball_card_le {a : ℝ} {G : ℂ → ℂ} {children : ℝ → Finset (ℝ × ℤ)}
    {s₀ s_init : ℝ} (hs₀_gt : 4 * a + 2 < s₀) (ha_pos : 0 < a) (hs₀_le : s₀ ≤ s_init)
    (hinit_pos : 0 < s_init)
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_inj : InjOn G {w : ℂ | a < w.re})
    (hch_maps : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8)))
    (hch_disj : ∀ s : ℝ, s₀ ≤ s → (children s : Set (ℝ × ℤ)).PairwiseDisjoint
      fun p ↦ branchMap G p '' Metric.ball (p.1 : ℂ) (p.1 / 2))
    {x : ℂ} {r : ℝ} (hr_pos : 0 < r) (A : Finset (TreeIdx children s_init))
    (hA_spec : ∀ u ∈ A, r ≤ scaleRadius G s_init u.2.val ∧
      (compMap G u.2.val ''
        Metric.closedBall (wordScale s_init u.2.val : ℂ) (wordScale s_init u.2.val / 8) ∩
        Metric.ball x r).Nonempty)
    (hA_anti : ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → ¬ isStrictPrefix u₁ u₂) :
    (A.card : ℝ) ≤ (432 : ℝ) ^ 2 := by
  classical
  have hch_pair : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s, 2 * s ≤ p.1 ∧ s₀ ≤ p.1 :=
    fun s hs p hp ↦ ⟨(hch_maps s hs p hp).1, (hch_maps s hs p hp).2.1⟩
  have hex_pt : ∀ u ∈ A, ∃ ζ : ℂ,
      ζ ∈ Metric.closedBall (wordScale s_init u.2.val : ℂ) (wordScale s_init u.2.val / 8) ∧
      compMap G u.2.val ζ ∈ Metric.ball x r := fun u hu ↦ by
    obtain ⟨y, ⟨ζ, hζ, rfl⟩, hy_ball⟩ := (hA_spec u hu).2
    exact ⟨ζ, hζ, hy_ball⟩
  choose ζ_pt hζ_ball hζ_im using fun u : ↥A ↦ hex_pt u.val u.property
  let c_pt : TreeIdx children s_init → ℂ := fun u ↦
    if hu : u ∈ A then compMap G u.2.val (ζ_pt ⟨u, hu⟩) else 0
  have hsub_u : ∀ u ∈ A, Metric.ball (c_pt u) (r / 216) ⊆
      compMap G u.2.val ''
        Metric.ball (wordScale s_init u.2.val : ℂ) (wordScale s_init u.2.val / 4) := fun u hu ↦ by
    have hsu_pos : 0 < wordScale s_init u.2.val :=
      lt_of_lt_of_le hinit_pos (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u.2.property).2.2
    have hcomp_props :=
        compMap_props hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj hch_maps u.2.property
    have hkoebe := koebe_quarter_concentric_bounds hsu_pos hcomp_props.1 hcomp_props.2.1
    have hbuf := hkoebe.2.2.2.1 (ζ_pt ⟨u, hu⟩) (hζ_ball ⟨u, hu⟩)
    have hrad : r / 216 ≤ scaleRadius G s_init u.2.val / 216 :=
      div_le_div_of_nonneg_right (hA_spec u hu).1 (by norm_num)
    rw [scaleRadius_def] at hrad
    have hc_eq : c_pt u = compMap G u.2.val (ζ_pt ⟨u, hu⟩) := by
      dsimp [c_pt]; simp only [hu, ↓reduceDIte]
    rw [hc_eq]
    exact (Metric.ball_subset_ball hrad).trans hbuf
  have hdisj_A : (A : Set (TreeIdx children s_init)).PairwiseDisjoint
      fun u ↦ Metric.ball (c_pt u) (r / 216) := by
    rw [PairwiseDisjoint]
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp [Function.onFun]
    have hincomp₁ : ∀ h : u₁.1 ≤ u₂.1, truncWord h u₂.2.val ≠ u₁.2.val := fun h heq ↦ by
      rcases eq_or_lt_of_le h with h_eq | h_lt
      · apply hne
        rcases u₁ with ⟨n₁, ⟨w₁, hw₁⟩⟩
        rcases u₂ with ⟨n₂, ⟨w₂, hw₂⟩⟩
        dsimp at h_eq heq
        subst h_eq
        simp only [truncWord_rfl] at heq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext heq.symm))
      · exact hA_anti u₁ hu₁ u₂ hu₂ hne ⟨h_lt, heq⟩
    have hincomp₂ : ∀ h : u₂.1 ≤ u₁.1, truncWord h u₁.2.val ≠ u₂.2.val := fun h heq ↦ by
      rcases eq_or_lt_of_le h with h_eq | h_lt
      · apply hne.symm
        rcases u₁ with ⟨n₁, ⟨w₁, hw₁⟩⟩
        rcases u₂ with ⟨n₂, ⟨w₂, hw₂⟩⟩
        dsimp at h_eq heq
        subst h_eq
        simp only [truncWord_rfl] at heq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext heq.symm))
      · exact hA_anti u₂ hu₂ u₁ hu₁ hne.symm ⟨h_lt, heq⟩
    have hdisj_big := pairwiseDisjoint_incomparable_images hs₀_gt ha_pos hs₀_le hinit_pos
      hG_an hG_inj hch_maps hch_disj u₁.2.property u₂.2.property hincomp₁ hincomp₂
    have hpos₁ : 0 < wordScale s_init u₁.2.val := lt_of_lt_of_le hinit_pos
      (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u₁.2.property).2.2
    have hpos₂ : 0 < wordScale s_init u₂.2.val := lt_of_lt_of_le hinit_pos
      (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u₂.2.property).2.2
    have h4_to_2_1 := (hsub_u u₁ hu₁).trans (Set.image_mono (Metric.ball_subset_ball
      (show wordScale s_init u₁.2.val / 4 ≤ wordScale s_init u₁.2.val / 2 by linarith)))
    have h4_to_2_2 := (hsub_u u₂ hu₂).trans (Set.image_mono (Metric.ball_subset_ball
      (show wordScale s_init u₂.2.val / 4 ≤ wordScale s_init u₂.2.val / 2 by linarith)))
    exact hdisj_big.mono h4_to_2_1 h4_to_2_2
  have hsub_big : ∀ u ∈ A, Metric.ball (c_pt u) (r / 216) ⊆ Metric.ball x (2 * r) :=
    fun u hu z hz ↦ by
    have hc_eq : c_pt u = compMap G u.2.val (ζ_pt ⟨u, hu⟩) := by
      dsimp [c_pt]; simp only [hu, ↓reduceDIte]
    have hz1 : dist z (c_pt u) < r / 216 := Metric.mem_ball.mp hz
    have hz2 : dist (c_pt u) x < r := by rw [hc_eq]; exact Metric.mem_ball.mp (hζ_im ⟨u, hu⟩)
    rw [Metric.mem_ball]
    linarith [dist_triangle z (c_pt u) x]
  have harea := disjoint_balls_card_le A c_pt (by positivity : 0 < r / 216)
    (by positivity : 0 < 2 * r) hdisj_A hsub_big
  have hr_sq_pos : 0 < (r / 216) ^ 2 := by positivity
  rw [← le_div_iff₀ hr_sq_pos] at harea
  refine harea.trans_eq ?_
  field_simp [hr_pos.ne']
  norm_num

private lemma ch_maps_of_step {c_min s₀ : ℝ} {G : ℂ → ℂ} {children : ℝ → Finset (ℝ × ℤ)}
    (hch_step : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧ c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧
        p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8))) :
    ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8)) :=
  fun s hs p hp ↦ ⟨(hch_step s hs p hp).1, (hch_step s hs p hp).2.1,
    (hch_step s hs p hp).2.2.2.2⟩

private lemma ch_pair_of_maps {G : ℂ → ℂ} {children : ℝ → Finset (ℝ × ℤ)} {s₀ : ℝ}
    (hch_maps : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8))) :
    ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s, 2 * s ≤ p.1 ∧ s₀ ≤ p.1 :=
  fun s hs p hp ↦ ⟨(hch_maps s hs p hp).1, (hch_maps s hs p hp).2.1⟩

/-- Two-antichain decomposition of cut-node parents: under `4 * c_hi * (1 + K_sib) < s_init`,
parent nodes of a cut cannot contain a prefix chain of length `3`, hence have total cardinality at
most `2 * 432 ^ 2`. -/
theorem two_antichain_parents_card_le {a c_min : ℝ} {G : ℂ → ℂ}
    {children : ℝ → Finset (ℝ × ℤ)} {s₀ s_init : ℝ}
    (hs₀_gt : 4 * a + 2 < s₀) (ha_pos : 0 < a) (hs₀_le : s₀ ≤ s_init)
    (hinit_pos : 0 < s_init) (hc_min_pos : 0 < c_min)
    (hs_init_chi : 4 * (96 * (Real.pi + 1)) *
      (1 + (96 * (Real.pi + 1)) / ((4 / 27 : ℝ) * c_min)) < s_init)
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_inj : InjOn G {w : ℂ | a < w.re})
    (hch_step : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧
        p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8)))
    (hch_disj : ∀ s : ℝ, s₀ ≤ s → (children s : Set (ℝ × ℤ)).PairwiseDisjoint
      fun p ↦ branchMap G p '' Metric.ball (p.1 : ℂ) (p.1 / 2))
    {x : ℂ} {r : ℝ} (hr_pos : 0 < r)
    (parents : Finset (TreeIdx children s_init))
    (hparents_spec : ∀ u ∈ parents, r ≤ scaleRadius G s_init u.2.val ∧
      (compMap G u.2.val ''
        Metric.closedBall (wordScale s_init u.2.val : ℂ) (wordScale s_init u.2.val / 8) ∩
        Metric.ball x r).Nonempty ∧
      ∃ p ∈ children (wordScale s_init u.2.val),
        scaleRadius G s_init (Fin.snoc u.2.val p) < r) :
    (parents.card : ℝ) ≤ 2 * (432 : ℝ) ^ 2 := by
  classical
  let c_lo : ℝ := (4 / 27 : ℝ) * c_min
  let c_hi : ℝ := 96 * (Real.pi + 1)
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hc_hi_pos : 0 < c_hi := by dsimp [c_hi]; positivity
  let K_sib : ℝ := c_hi / c_lo
  have hK_sib_pos : 0 < K_sib := div_pos hc_hi_pos hc_lo_pos
  have hch_maps := ch_maps_of_step hch_step
  have hch_pair := ch_pair_of_maps hch_maps
  have hscale_pos : ∀ {n : ℕ} {u : Fin n → ℝ × ℤ}, u ∈ validWords children s_init n →
      0 < scaleRadius G s_init u := fun hu ↦ by
    have hsu_pos := lt_of_lt_of_le hinit_pos (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu).2.2
    have hprops := compMap_props hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj hch_maps hu
    have hd_ne := TauCeti.deriv_ne_zero_of_injOn hprops.1 isOpen_ball hprops.2.1
      (Metric.mem_ball_self (by positivity))
    rw [scaleRadius_def]
    exact mul_pos (norm_pos_iff.mpr hd_ne) hsu_pos
  have hcontr_step : ∀ {n : ℕ} {u : Fin n → ℝ × ℤ} (hu : u ∈ validWords children s_init n)
      {p : ℝ × ℤ} (hp : p ∈ children (wordScale s_init u)),
      scaleRadius G s_init (Fin.snoc u p) ≤ (1 / 4 : ℝ) * scaleRadius G s_init u :=
    fun {n} {u} hu {p} hp ↦ by
    have hup := (scaleRadius_step_bounds hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
      hG_an hG_inj hch_step hu hp).2
    have hsu_ge := (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair hu).2.2
    have hdiv_le : c_hi / wordScale s_init u ≤ 1 / 4 := by
      rw [div_le_iff₀ (lt_of_lt_of_le hinit_pos hsu_ge)]
      have : 4 * c_hi ≤ s_init := by nlinarith
      linarith
    exact hup.trans (mul_le_mul_of_nonneg_right hdiv_le (hscale_pos hu).le)
  have hno_chain3 : ∀ u₁ ∈ parents, ∀ u₂ ∈ parents, isStrictPrefix u₁ u₂ →
      u₂.1 = u₁.1 + 1 := by
    intro u₁ hu₁ u₂ hu₂ ⟨h12, htr⟩
    by_contra hne_succ
    have h2_ge : u₁.1 + 2 ≤ u₂.1 := by omega
    let w₂ : Fin (u₁.1 + 2) → ℝ × ℤ := truncWord h2_ge u₂.2.val
    have hw₂_mem : w₂ ∈ validWords children s_init (u₁.1 + 2) :=
      truncWord_mem_validWords h2_ge u₂.2.property
    obtain ⟨hw₂_init_mem, hp₃_mem⟩ := mem_validWords_succ.mp hw₂_mem
    obtain ⟨_, hp₂_mem⟩ := mem_validWords_succ.mp hw₂_init_mem
    have hinit₂_eq : Fin.init (Fin.init w₂) = u₁.2.val := by
      dsimp [w₂]
      rw [← truncWord_succ_eq_init, ← truncWord_succ_eq_init, truncWord_trans, truncWord_trans]
      exact htr
    obtain ⟨p₁, hp₁_mem, hp₁_lt⟩ := (hparents_spec u₁ hu₁).2.2
    have hR₁_lo := (scaleRadius_step_bounds hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
      hG_an hG_inj hch_step u₁.2.property hp₁_mem).1
    have hs₁_pos : 0 < wordScale s_init u₁.2.val :=
      lt_of_lt_of_le hinit_pos (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u₁.2.property).2.2
    have hR₁_lt : scaleRadius G s_init u₁.2.val < (wordScale s_init u₁.2.val / c_lo) * r := by
      have h1 : scaleRadius G s_init u₁.2.val * (c_lo / wordScale s_init u₁.2.val) < r := by
        simpa [c_lo, mul_comm] using hR₁_lo.trans_lt hp₁_lt
      calc scaleRadius G s_init u₁.2.val
          = (scaleRadius G s_init u₁.2.val * (c_lo / wordScale s_init u₁.2.val)) *
              (wordScale s_init u₁.2.val / c_lo) := by
              field_simp [hc_lo_pos.ne', hs₁_pos.ne']
        _ < r * (wordScale s_init u₁.2.val / c_lo) :=
              mul_lt_mul_of_pos_right h1 (div_pos hs₁_pos hc_lo_pos)
        _ = (wordScale s_init u₁.2.val / c_lo) * r := mul_comm _ _
    have hp₂_mem' : Fin.init w₂ (Fin.last u₁.1) ∈ children (wordScale s_init u₁.2.val) := by
      rwa [hinit₂_eq] at hp₂_mem
    have hR₂_hi := (scaleRadius_step_bounds hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
      hG_an hG_inj hch_step u₁.2.property hp₂_mem').2
    have hR₂_eq : scaleRadius G s_init (Fin.init w₂) =
        scaleRadius G s_init (Fin.snoc u₁.2.val (Fin.init w₂ (Fin.last u₁.1))) := by
      congr 1; rw [← hinit₂_eq]; exact (Fin.snoc_init_self (Fin.init w₂)).symm
    have hR₂_lt : scaleRadius G s_init (Fin.init w₂) < K_sib * r := by
      rw [hR₂_eq]
      calc scaleRadius G s_init (Fin.snoc u₁.2.val (Fin.init w₂ (Fin.last u₁.1)))
          ≤ (c_hi / wordScale s_init u₁.2.val) * scaleRadius G s_init u₁.2.val := hR₂_hi
        _ < (c_hi / wordScale s_init u₁.2.val) * ((wordScale s_init u₁.2.val / c_lo) * r) :=
            mul_lt_mul_of_pos_left hR₁_lt (div_pos hc_hi_pos hs₁_pos)
        _ = K_sib * r := by
            dsimp [K_sib]; field_simp [hs₁_pos.ne', hc_lo_pos.ne']
    have hR₃_hi := (scaleRadius_step_bounds hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
      hG_an hG_inj hch_step hw₂_init_mem hp₃_mem).2
    rw [Fin.snoc_init_self w₂] at hR₃_hi
    have hs₂_ge : 2 * s_init ≤ wordScale s_init (Fin.init w₂) := by
      have h1 := (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u₁.2.property).2.2
      have h2 := (wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u₁.2.property).2.1
      have h3 := (hch_pair _ h2 _ hp₂_mem').1
      have h4 : wordScale s_init (Fin.init w₂) = (Fin.init w₂ (Fin.last u₁.1)).1 :=
        wordScale_succ s_init (Fin.init w₂)
      linarith
    have hs₂_pos : 0 < wordScale s_init (Fin.init w₂) := by linarith
    have hdiv_le : c_hi / wordScale s_init (Fin.init w₂) ≤ 1 / (2 * K_sib) := by
      rw [div_le_div_iff₀ hs₂_pos (by positivity), one_mul]
      have : 2 * c_hi * K_sib ≤ 2 * s_init := by dsimp [c_hi, K_sib, c_lo]; nlinarith
      linarith
    have hR₃_lt : scaleRadius G s_init w₂ < r := by
      calc scaleRadius G s_init w₂
          ≤ (c_hi / wordScale s_init (Fin.init w₂)) *
              scaleRadius G s_init (Fin.init w₂) := hR₃_hi
        _ ≤ (1 / (2 * K_sib)) * scaleRadius G s_init (Fin.init w₂) :=
            mul_le_mul_of_nonneg_right hdiv_le (hscale_pos hw₂_init_mem).le
        _ < (1 / (2 * K_sib)) * (K_sib * r) :=
            mul_lt_mul_of_pos_left hR₂_lt (by positivity)
        _ = r / 2 := by field_simp [hK_sib_pos.ne']
        _ < r := by linarith
    have hdesc_le : ∀ {k : ℕ} {v : Fin (u₁.1 + 2 + k) → ℝ × ℤ},
        v ∈ validWords children s_init (u₁.1 + 2 + k) →
        truncWord (Nat.le_add_right (u₁.1 + 2) k) v = w₂ →
        scaleRadius G s_init v ≤ scaleRadius G s_init w₂ := by
      intro k
      induction k with
      | zero =>
        intro v _ hv
        simp only [Nat.add_zero, truncWord_rfl] at hv
        rw [hv]
      | succ k ih =>
        intro v hv htr_v
        obtain ⟨hv_init, hv_last⟩ := mem_validWords_succ.mp hv
        have hstep_le := (hcontr_step hv_init hv_last).trans (mul_le_of_le_one_left
          (hscale_pos hv_init).le (by norm_num))
        rw [Fin.snoc_init_self v] at hstep_le
        have htr_init : truncWord (Nat.le_add_right (u₁.1 + 2) k) (Fin.init v) = w₂ := by
          rw [← truncWord_succ_eq_init v, truncWord_trans]
          exact htr_v
        exact hstep_le.trans (ih hv_init htr_init)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2_ge
    let v : Fin (u₁.1 + 2 + k) → ℝ × ℤ := fun i ↦ u₂.2.val (Fin.cast hk.symm i)
    have hv_mem : v ∈ validWords children s_init (u₁.1 + 2 + k) := by
      rcases u₂ with ⟨n₂, ⟨u₂_fn, hu₂_valid⟩⟩
      dsimp at hk
      subst hk
      exact hu₂_valid
    have hv_tr : truncWord (Nat.le_add_right (u₁.1 + 2) k) v = w₂ := by
      ext i <;> rfl
    have hRu₂_eq : scaleRadius G s_init u₂.2.val = scaleRadius G s_init v := by
      rcases u₂ with ⟨n₂, ⟨u₂_fn, hu₂_valid⟩⟩
      dsimp at hk
      subst hk
      rfl
    have hRu₂_lt : scaleRadius G s_init u₂.2.val < r :=
      hRu₂_eq.symm ▸ (hdesc_le hv_mem hv_tr).trans_lt hR₃_lt
    exact hRu₂_lt.not_ge (hparents_spec u₂ hu₂).1
  let minP : Finset (TreeIdx children s_init) :=
    parents.filter fun u ↦ ∀ v ∈ parents, ¬ isStrictPrefix v u
  let nonMinP : Finset (TreeIdx children s_init) :=
    parents.filter fun u ↦ ¬ ∀ v ∈ parents, ¬ isStrictPrefix v u
  have hparents_sub : parents ⊆ minP ∪ nonMinP := fun u hu ↦ by
    by_cases hmin : ∀ v ∈ parents, ¬ isStrictPrefix v u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hmin⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hmin⟩)
  have hminP_anti : ∀ u₁ ∈ minP, ∀ u₂ ∈ minP, u₁ ≠ u₂ → ¬ isStrictPrefix u₁ u₂ :=
    fun u₁ hu₁ u₂ hu₂ _ hpre ↦ (Finset.mem_filter.mp hu₂).2 u₁ (Finset.mem_filter.mp hu₁).1 hpre
  have hnonMinP_anti : ∀ u₁ ∈ nonMinP, ∀ u₂ ∈ nonMinP, u₁ ≠ u₂ → ¬ isStrictPrefix u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ _ h₂₃
    have h1 := (Finset.mem_filter.mp hu₁).2
    push Not at h1
    obtain ⟨u₀, hu₀, h₁₂⟩ := h1
    have hu₁p := (Finset.mem_filter.mp hu₁).1
    have hu₂p := (Finset.mem_filter.mp hu₂).1
    have h_02 := hno_chain3 u₀ hu₀ u₁ hu₁p h₁₂
    have h_13 := hno_chain3 u₁ hu₁p u₂ hu₂p h₂₃
    have h03 : isStrictPrefix u₀ u₂ := ⟨lt_trans h₁₂.1 h₂₃.1, by
      rw [← h₁₂.2, ← h₂₃.2, truncWord_trans]⟩
    have h_03 := hno_chain3 u₀ hu₀ u₂ hu₂p h03
    omega
  have h1 : (parents.card : ℝ) ≤ (minP.card : ℝ) + (nonMinP.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hparents_sub).trans (Finset.card_union_le _ _)
  have hmin_c := antichain_ball_card_le hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj
    hch_maps hch_disj hr_pos minP (fun u hu ↦
      ⟨(hparents_spec u (Finset.mem_filter.mp hu).1).1,
       (hparents_spec u (Finset.mem_filter.mp hu).1).2.1⟩) hminP_anti
  have hnon_c := antichain_ball_card_le hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj
    hch_maps hch_disj hr_pos nonMinP (fun u hu ↦
      ⟨(hparents_spec u (Finset.mem_filter.mp hu).1).1,
       (hparents_spec u (Finset.mem_filter.mp hu).1).2.1⟩) hnonMinP_anti
  linarith

/-- Planar area-packing bound on the number of cut children sharing a parent `u`. -/
theorem parent_fiber_card_le {a c_min : ℝ} {G : ℂ → ℂ}
    {children : ℝ → Finset (ℝ × ℤ)} {s₀ s_init : ℝ}
    (hs₀_gt : 4 * a + 2 < s₀) (ha_pos : 0 < a) (hs₀_le : s₀ ≤ s_init)
    (hinit_pos : 0 < s_init) (hc_min_pos : 0 < c_min)
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_inj : InjOn G {w : ℂ | a < w.re})
    (hch_step : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧
        p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8)))
    (hch_disj : ∀ s : ℝ, s₀ ≤ s → (children s : Set (ℝ × ℤ)).PairwiseDisjoint
      fun p ↦ branchMap G p '' Metric.ball (p.1 : ℂ) (p.1 / 2))
    {x : ℂ} {r : ℝ} (hr_pos : 0 < r)
    {u : TreeIdx children s_init} (hu_ge : r ≤ scaleRadius G s_init u.2.val)
    {fib : Finset (TreeIdx children s_init)} (hfib_ne : fib.Nonempty)
    (hfib_spec : ∀ w ∈ fib, 1 ≤ w.1 ∧ parentOf w = u ∧
      scaleRadius G s_init w.2.val < r ∧
      (compMap G w.2.val ''
        Metric.closedBall (wordScale s_init w.2.val : ℂ) (wordScale s_init w.2.val / 8) ∩
        Metric.ball x r).Nonempty) :
    let ρ_child := c_min / 216
    let K_ball := 2 * (75 / 2 : ℝ) ^ 2 / ρ_child ^ 2 + 2
    let s_u := wordScale s_init u.2.val
    (fib.card : ℝ) ≤ K_ball * ((r / scaleRadius G s_init u.2.val * s_u) ^ 2 + 1) ∧
      ∃ p ∈ children s_u, scaleRadius G s_init (Fin.snoc u.2.val p) < r := by
  classical
  intro ρ_child K_ball s_u
  have hρ_child_pos : 0 < ρ_child := by dsimp [ρ_child]; positivity
  have hru_pos : 0 < scaleRadius G s_init u.2.val := hr_pos.trans_le hu_ge
  have hch_maps := ch_maps_of_step hch_step
  have hch_pair := ch_pair_of_maps hch_maps
  have hs_u_ge := wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u.2.property
  have hs_u_pos : 0 < s_u := lt_of_lt_of_le hinit_pos hs_u_ge.2.2
  have hcomp_u := compMap_props hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj hch_maps u.2.property
  have hk_u := koebe_quarter_concentric_bounds hs_u_pos hcomp_u.1 hcomp_u.2.1
  let lastOf : TreeIdx children s_init → ℝ × ℤ := fun w ↦
    if h : w.1 = u.1 + 1 then w.2.val ⟨u.1, by omega⟩ else (0, 0)
  have hfib_len : ∀ w ∈ fib, w.1 = u.1 + 1 := fun w hw ↦ by
    have hw_1 := (hfib_spec w hw).1
    have hpar_eq := (hfib_spec w hw).2.1
    rcases w with ⟨m, ⟨f, hf⟩⟩
    dsimp at hw_1
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst hk
    rw [parentOf_succ] at hpar_eq
    have hpar_fst : k = u.1 := congrArg Sigma.fst hpar_eq
    dsimp; exact congrArg (· + 1) hpar_fst
  have hfib_inj : Set.InjOn lastOf fib := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hm₁ := hfib_len w₁ hw₁
    have hm₂ := hfib_len w₂ hw₂
    have hp₁ := (hfib_spec w₁ hw₁).2.1
    have hp₂ := (hfib_spec w₂ hw₂).2.1
    rcases w₁ with ⟨m₁, ⟨f₁, hf₁⟩⟩
    rcases w₂ with ⟨m₂, ⟨f₂, hf₂⟩⟩
    dsimp at hm₁ hm₂
    subst hm₁
    have hm : m₂ = u.1 + 1 := hm₂
    subst hm
    rw [parentOf_succ] at hp₁ hp₂
    have hinit_eq : Fin.init f₁ = Fin.init f₂ :=
      congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp (hp₁.trans hp₂.symm)).2)
    have hlast_eq : f₁ (Fin.last u.1) = f₂ (Fin.last u.1) := by
      have heq1 : lastOf ⟨u.1 + 1, ⟨f₁, hf₁⟩⟩ = f₁ ⟨u.1, Nat.lt_succ_self u.1⟩ := by
        dsimp [lastOf]; simp
      have heq2 : lastOf ⟨u.1 + 1, ⟨f₂, hf₂⟩⟩ = f₂ ⟨u.1, Nat.lt_succ_self u.1⟩ := by
        dsimp [lastOf]; simp
      change f₁ ⟨u.1, Nat.lt_succ_self u.1⟩ = f₂ ⟨u.1, Nat.lt_succ_self u.1⟩
      rw [← heq1, ← heq2, heq]
    have hf_eq : f₁ = f₂ := by
      rw [← Fin.snoc_init_self f₁, ← Fin.snoc_init_self f₂, hinit_eq, hlast_eq]
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hf_eq))
  let Ch_set : Finset (ℝ × ℤ) := fib.image lastOf
  have hCh_sub : Ch_set ⊆ children s_u := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    have hm := hfib_len w hw
    have hpar := (hfib_spec w hw).2.1
    rcases w with ⟨m, ⟨f, hf⟩⟩
    dsimp at hm
    subst hm
    have hp_last : lastOf ⟨u.1 + 1, ⟨f, hf⟩⟩ = f (Fin.last u.1) := by
      dsimp [lastOf]; simp only [↓reduceDIte]; rfl
    rw [hp_last]
    have hmem := (mem_validWords_succ.mp hf).2
    rw [parentOf_succ] at hpar
    have hinit_eq : Fin.init f = u.2.val :=
      congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp hpar).2)
    rwa [hinit_eq] at hmem
  have hCh_card : fib.card = Ch_set.card := (Finset.card_image_of_injOn hfib_inj).symm
  obtain ⟨w₀, hw₀⟩ := hfib_ne
  have hCh_ne : Ch_set.Nonempty := ⟨lastOf w₀, Finset.mem_image_of_mem _ hw₀⟩
  have hex_ch_pt : ∀ p ∈ Ch_set, ∃ ζ : ℂ,
      ζ ∈ Metric.closedBall (p.1 : ℂ) (p.1 / 8) ∧
      branchMap G p ζ ∈ Metric.closedBall (s_u : ℂ) (s_u / 8) ∧
      compMap G u.2.val (branchMap G p ζ) ∈ Metric.ball x r ∧
      scaleRadius G s_init (Fin.snoc u.2.val p) < r := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    have hm := hfib_len w hw
    have hw_spec := hfib_spec w hw
    rcases w with ⟨m, ⟨f, hf⟩⟩
    dsimp at hm
    subst hm
    have hpar := hw_spec.2.1
    rw [parentOf_succ] at hpar
    have hinit_eq : Fin.init f = u.2.val :=
      congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp hpar).2)
    have hp_last : lastOf ⟨u.1 + 1, ⟨f, hf⟩⟩ = f (Fin.last u.1) := by
      dsimp [lastOf]; simp only [↓reduceDIte]; rfl
    have hf_eq : f = Fin.snoc u.2.val (f (Fin.last u.1)) := by
      rw [← hinit_eq]; exact (Fin.snoc_init_self f).symm
    obtain ⟨y, ⟨ζ, hζ, rfl⟩, hy_ball⟩ := hw_spec.2.2.2
    rw [hp_last]
    have hws : wordScale s_init f = (f (Fin.last u.1)).1 := wordScale_succ s_init f
    rw [hws] at hζ
    have hp_mem : f (Fin.last u.1) ∈ children s_u := by
      have h := (mem_validWords_succ.mp hf).2; rwa [hinit_eq] at h
    have hζ_open : ζ ∈ Metric.ball ((f (Fin.last u.1)).1 : ℂ) ((f (Fin.last u.1)).1 / 2) :=
      Metric.closedBall_subset_ball (by
        have h := (hch_pair _ hs_u_ge.2.1 _ hp_mem).1; linarith) hζ
    have hbp_in : branchMap G (f (Fin.last u.1)) ζ ∈
        Metric.closedBall (s_u : ℂ) (s_u / 8) :=
      Metric.ball_subset_closedBall ((hch_maps _ hs_u_ge.2.1 _ hp_mem).2.2 hζ_open)
    have hcomp_eq : compMap G u.2.val (branchMap G (f (Fin.last u.1)) ζ) = compMap G f ζ := by
      conv_rhs => rw [hf_eq, compMap_snoc]
      rfl
    have hsr_lt : scaleRadius G s_init (Fin.snoc u.2.val (f (Fin.last u.1))) < r := by
      rw [← hf_eq]; exact hw_spec.2.2.1
    exact ⟨ζ, hζ, hbp_in, hcomp_eq.symm ▸ hy_ball, hsr_lt⟩
  choose ζ_ch hζ_ch_ball hbp_ch_ball hbp_im hbp_sr using fun p : ↥Ch_set ↦ hex_ch_pt p.val
      p.property
  obtain ⟨p_ref, hp_ref⟩ := hCh_ne
  let ζ_star : ℂ := branchMap G p_ref (ζ_ch ⟨p_ref, hp_ref⟩)
  have hζ_star_ball : ζ_star ∈ Metric.closedBall (s_u : ℂ) (s_u / 8) :=
    hbp_ch_ball ⟨p_ref, hp_ref⟩
  have hζ_star_im : compMap G u.2.val ζ_star ∈ Metric.ball x r := hbp_im ⟨p_ref, hp_ref⟩
  let c_ch : ℝ × ℤ → ℂ := fun p ↦
    if hp : p ∈ Ch_set then branchMap G p (ζ_ch ⟨p, hp⟩) else 0
  let R_pack : ℝ := (75 / 2 : ℝ) * (r / scaleRadius G s_init u.2.val) * s_u + ρ_child
  have hR_pack_pos : 0 < R_pack := by dsimp [R_pack]; positivity
  have hch_sub_big : ∀ p ∈ Ch_set, Metric.ball (c_ch p) ρ_child ⊆ Metric.ball ζ_star R_pack :=
    fun p hp z hz ↦ by
    have hc_eq : c_ch p = branchMap G p (ζ_ch ⟨p, hp⟩) := by
      dsimp [c_ch]; simp only [hp, ↓reduceDIte]
    have hz1 : ‖z - c_ch p‖ < ρ_child := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hbp_in := hbp_ch_ball ⟨p, hp⟩
    have him_p := hbp_im ⟨p, hp⟩
    have him_dist : ‖compMap G u.2.val (branchMap G p (ζ_ch ⟨p, hp⟩)) -
        compMap G u.2.val ζ_star‖ < 2 * r := by
      have h1 : dist (compMap G u.2.val (branchMap G p (ζ_ch ⟨p, hp⟩))) x < r := him_p
      have h2 : dist x (compMap G u.2.val ζ_star) < r := by rw [dist_comm]; exact hζ_star_im
      rw [← dist_eq_norm]
      linarith [dist_triangle (compMap G u.2.val (branchMap G p (ζ_ch ⟨p, hp⟩))) x
        (compMap G u.2.val ζ_star)]
    have hbi := (hk_u.2.2.2.2 _ hζ_star_ball _ hbp_in).1
    have hd_ne := TauCeti.deriv_ne_zero_of_injOn hcomp_u.1 isOpen_ball hcomp_u.2.1
      (Metric.mem_ball_self (by positivity))
    have hd_pos : 0 < ‖deriv (compMap G u.2.val) (s_u : ℂ)‖ := norm_pos_iff.mpr hd_ne
    have hnorm_diff : ‖branchMap G p (ζ_ch ⟨p, hp⟩) - ζ_star‖ ≤
        (75 / 2 : ℝ) * (r / scaleRadius G s_init u.2.val) * s_u := by
      have h1 : (4 / 75 : ℝ) * ‖deriv (compMap G u.2.val) (s_u : ℂ)‖ *
          ‖branchMap G p (ζ_ch ⟨p, hp⟩) - ζ_star‖ ≤ 2 * r := hbi.trans him_dist.le
      rw [mul_comm _ ‖branchMap G p (ζ_ch ⟨p, hp⟩) - ζ_star‖,
        ← le_div_iff₀ (mul_pos (by norm_num) hd_pos)] at h1
      refine h1.trans_eq ?_
      rw [scaleRadius_def]
      have hsu_ne : wordScale s_init u.2.val ≠ 0 := hs_u_pos.ne'
      have hdu_ne : ‖deriv (compMap G u.2.val) (wordScale s_init u.2.val : ℂ)‖ ≠ 0 := hd_pos.ne'
      dsimp [s_u]
      field_simp [hdu_ne, hsu_ne]
      ring
    rw [Metric.mem_ball, dist_eq_norm]
    have htri := norm_add_le (z - c_ch p) (c_ch p - ζ_star)
    rw [sub_add_sub_cancel, hc_eq] at htri
    rw [hc_eq] at hz1
    dsimp [R_pack]
    linarith
  have hch_disj_ball : (Ch_set : Set (ℝ × ℤ)).PairwiseDisjoint
      fun p ↦ Metric.ball (c_ch p) ρ_child := by
    rw [PairwiseDisjoint]
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp [Function.onFun]
    have hp₁_ch := hCh_sub hp₁
    have hp₂_ch := hCh_sub hp₂
    have hp₁_step := hch_step _ hs_u_ge.2.1 _ hp₁_ch
    have hp₂_step := hch_step _ hs_u_ge.2.1 _ hp₂_ch
    have hp₁_pos : 0 < p₁.1 := by linarith
    have hp₂_pos : 0 < p₂.1 := by linarith
    have ha_sub₁ : Metric.ball (p₁.1 : ℂ) (p₁.1 / 2) ⊆ {w : ℂ | a < w.re} := fun z hz ↦ by
      have h1 := (Complex.abs_re_le_norm (z - (p₁.1 : ℂ))).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - (p₁.1 : ℂ)‖ < p₁.1 / 2)
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      change a < z.re; linarith [(abs_lt.mp h1).1, hs₀_gt.trans_le hp₁_step.2.1]
    have ha_sub₂ : Metric.ball (p₂.1 : ℂ) (p₂.1 / 2) ⊆ {w : ℂ | a < w.re} := fun z hz ↦ by
      have h1 := (Complex.abs_re_le_norm (z - (p₂.1 : ℂ))).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - (p₂.1 : ℂ)‖ < p₂.1 / 2)
      simp only [Complex.sub_re, Complex.ofReal_re] at h1
      change a < z.re; linarith [(abs_lt.mp h1).1, hs₀_gt.trans_le hp₂_step.2.1]
    have hk₁ := koebe_quarter_concentric_bounds hp₁_pos
      (fun z hz ↦
        (hasDerivAt_branchMap hG_an p₁ (ha_sub₁ hz)).differentiableAt.differentiableWithinAt)
      (fun z₁ hz₁ z₂ hz₂ heq ↦
        hG_inj (ha_sub₁ hz₁) (ha_sub₁ hz₂) (by simpa [branchMap_apply] using heq))
    have hk₂ := koebe_quarter_concentric_bounds hp₂_pos
      (fun z hz ↦
        (hasDerivAt_branchMap hG_an p₂ (ha_sub₂ hz)).differentiableAt.differentiableWithinAt)
      (fun z₁ hz₁ z₂ hz₂ heq ↦
        hG_inj (ha_sub₂ hz₁) (ha_sub₂ hz₂) (by simpa [branchMap_apply] using heq))
    have hderiv₁ : deriv (branchMap G p₁) (p₁.1 : ℂ) = deriv G (p₁.1 : ℂ) :=
      (hasDerivAt_branchMap hG_an p₁ (ha_sub₁ (Metric.mem_ball_self (by positivity)))).deriv
    have hderiv₂ : deriv (branchMap G p₂) (p₂.1 : ℂ) = deriv G (p₂.1 : ℂ) :=
      (hasDerivAt_branchMap hG_an p₂ (ha_sub₂ (Metric.mem_ball_self (by positivity)))).deriv
    have hbuf₁ : Metric.ball (c_ch p₁) ρ_child ⊆
        branchMap G p₁ '' Metric.ball (p₁.1 : ℂ) (p₁.1 / 2) := by
      have hc1 : c_ch p₁ = branchMap G p₁ (ζ_ch ⟨p₁, hp₁⟩) := by
        dsimp [c_ch]; simp only [Finset.mem_coe.mp hp₁, ↓reduceDIte]
      rw [hc1]
      have hrad : ρ_child ≤ ‖deriv (branchMap G p₁) (p₁.1 : ℂ)‖ * p₁.1 / 216 := by
        rw [hderiv₁, mul_comm ‖deriv G (p₁.1 : ℂ)‖ p₁.1]
        exact div_le_div_of_nonneg_right hp₁_step.2.2.1 (by norm_num)
      exact (Metric.ball_subset_ball hrad).trans
        ((hk₁.2.2.2.1 _ (hζ_ch_ball ⟨p₁, hp₁⟩)).trans
          (Set.image_mono (Metric.ball_subset_ball (by linarith))))
    have hbuf₂ : Metric.ball (c_ch p₂) ρ_child ⊆
        branchMap G p₂ '' Metric.ball (p₂.1 : ℂ) (p₂.1 / 2) := by
      have hc2 : c_ch p₂ = branchMap G p₂ (ζ_ch ⟨p₂, hp₂⟩) := by
        dsimp [c_ch]; simp only [Finset.mem_coe.mp hp₂, ↓reduceDIte]
      rw [hc2]
      have hrad : ρ_child ≤ ‖deriv (branchMap G p₂) (p₂.1 : ℂ)‖ * p₂.1 / 216 := by
        rw [hderiv₂, mul_comm ‖deriv G (p₂.1 : ℂ)‖ p₂.1]
        exact div_le_div_of_nonneg_right hp₂_step.2.2.1 (by norm_num)
      exact (Metric.ball_subset_ball hrad).trans
        ((hk₂.2.2.2.1 _ (hζ_ch_ball ⟨p₂, hp₂⟩)).trans
          (Set.image_mono (Metric.ball_subset_ball (by linarith))))
    exact (hch_disj _ hs_u_ge.2.1 hp₁_ch hp₂_ch hne).mono hbuf₁ hbuf₂
  have hCh_area := disjoint_balls_card_le Ch_set c_ch hρ_child_pos hR_pack_pos
    hch_disj_ball hch_sub_big
  have hsq_add : R_pack ^ 2 ≤
      2 * ((75 / 2 : ℝ) * (r / scaleRadius G s_init u.2.val * s_u)) ^ 2 +
        2 * ρ_child ^ 2 := by
    dsimp [R_pack]
    nlinarith [sq_nonneg ((75 / 2 : ℝ) * (r / scaleRadius G s_init u.2.val * s_u) - ρ_child)]
  have hdiv_area : (Ch_set.card : ℝ) ≤ R_pack ^ 2 / ρ_child ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hρ_child_pos)).mpr hCh_area
  refine ⟨?_, p_ref, hCh_sub hp_ref, hbp_sr ⟨p_ref, hp_ref⟩⟩
  rw [hCh_card]
  calc (Ch_set.card : ℝ) ≤ R_pack ^ 2 / ρ_child ^ 2 := hdiv_area
    _ ≤ (2 * ((75 / 2 : ℝ) * (r / scaleRadius G s_init u.2.val * s_u)) ^ 2 +
          2 * ρ_child ^ 2) / ρ_child ^ 2 :=
        div_le_div_of_nonneg_right hsq_add (sq_nonneg ρ_child)
    _ = (2 * (75 / 2 : ℝ) ^ 2 / ρ_child ^ 2) *
          (r / scaleRadius G s_init u.2.val * s_u) ^ 2 + 2 := by
        rw [add_div, mul_div_cancel_right₀ _ (sq_pos_of_pos hρ_child_pos).ne']
        ring
    _ ≤ K_ball * ((r / scaleRadius G s_init u.2.val * s_u) ^ 2 + 1) := by
        have hA_nn : 0 ≤ 2 * (75 / 2 : ℝ) ^ 2 / ρ_child ^ 2 := by positivity
        dsimp [K_ball]
        nlinarith [sq_nonneg (r / scaleRadius G s_init u.2.val * s_u), hA_nn]

/-- Frostman parent-fiber weight bound: the total weight of all cut children of `u` is bounded by
`ENNReal.ofReal (C_par * r ^ t)`. -/
theorem parent_fiber_weight_le {a c_min c_card t : ℝ} {G : ℂ → ℂ}
    {children : ℝ → Finset (ℝ × ℤ)} {s₀ s_init : ℝ}
    (hs₀_gt : 4 * a + 2 < s₀) (ha_pos : 0 < a) (hs₀_le : s₀ ≤ s_init)
    (hinit_pos : 0 < s_init) (hc_min_pos : 0 < c_min) (hc_card_pos : 0 < c_card)
    (ht_pos : 0 < t) (ht_lt : t < 2)
    (hcap : 1 ≤ c_card * ((4 / 27 : ℝ) * c_min) ^ t * s_init ^ (2 - t))
    (hG_an : AnalyticOnNhd ℂ G {w : ℂ | a < w.re})
    (hG_inj : InjOn G {w : ℂ | a < w.re})
    (hch_card : ∀ s : ℝ, s₀ ≤ s → c_card * s ^ 2 ≤ ((children s).card : ℝ))
    (hch_step : ∀ s : ℝ, s₀ ≤ s → ∀ p ∈ children s,
      2 * s ≤ p.1 ∧ s₀ ≤ p.1 ∧
        c_min ≤ p.1 * ‖deriv G (p.1 : ℂ)‖ ∧
        p.1 * ‖deriv G (p.1 : ℂ)‖ ≤ 8 * (Real.pi + 1) ∧
        MapsTo (branchMap G p) (Metric.ball (p.1 : ℂ) (p.1 / 2)) (Metric.ball (s : ℂ) (s / 8)))
    (hch_disj : ∀ s : ℝ, s₀ ≤ s → (children s : Set (ℝ × ℤ)).PairwiseDisjoint
      fun p ↦ branchMap G p '' Metric.ball (p.1 : ℂ) (p.1 / 2))
    {x : ℂ} {r : ℝ} (hr_pos : 0 < r)
    {u : TreeIdx children s_init} (hu_ge : r ≤ scaleRadius G s_init u.2.val)
    (fib : Finset (TreeIdx children s_init))
    (hfib_spec : ∀ w ∈ fib, 1 ≤ w.1 ∧ parentOf w = u ∧
      scaleRadius G s_init w.2.val < r ∧
      (compMap G w.2.val ''
        Metric.closedBall (wordScale s_init w.2.val : ℂ) (wordScale s_init w.2.val / 8) ∩
        Metric.ball x r).Nonempty) :
    let c_lo := (4 / 27 : ℝ) * c_min
    let ρ_child := c_min / 216
    let K_ball := 2 * (75 / 2 : ℝ) ^ 2 / ρ_child ^ 2 + 2
    let C_par := K_ball * s_init ^ (-t) / c_card * (1 + c_lo ^ (-t))
    ∑ w ∈ fib, ENNReal.ofReal (wordWeight children s_init w.2.val) ≤
      ENNReal.ofReal (C_par * r ^ t) := by
  intro c_lo ρ_child K_ball C_par
  rcases fib.eq_empty_or_nonempty with hemp | hfib_ne
  · rw [hemp, Finset.sum_empty]; exact zero_le
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hK_ball_pos : 0 < K_ball := by dsimp [K_ball, ρ_child]; positivity
  have hch_maps := ch_maps_of_step hch_step
  have hch_pair := ch_pair_of_maps hch_maps
  let s_u := wordScale s_init u.2.val
  have hs_u_ge := wordScale_ge_of_mem hs₀_le hinit_pos hch_pair u.2.property
  have hs_u_pos : 0 < s_u := lt_of_lt_of_le hinit_pos hs_u_ge.2.2
  have hs_u_ge1 : 1 ≤ s_u := by linarith [hs₀_gt.trans_le hs_u_ge.2.1, ha_pos]
  have hcomp_u := compMap_props hs₀_gt ha_pos hs₀_le hinit_pos hG_an hG_inj hch_maps u.2.property
  have hRu_pos : 0 < scaleRadius G s_init u.2.val := hr_pos.trans_le hu_ge
  obtain ⟨hfib_card, p_ref, hp_ref_ch, hp_ref_sr⟩ :=
    parent_fiber_card_le hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos hG_an hG_inj hch_step
      hch_disj hr_pos hu_ge hfib_ne hfib_spec
  have hRu_lt : scaleRadius G s_init u.2.val < (s_u / c_lo) * r := by
    have hlo := (scaleRadius_step_bounds hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
      hG_an hG_inj hch_step u.2.property hp_ref_ch).1
    have h1 : scaleRadius G s_init u.2.val * (c_lo / s_u) < r := by
      simpa [c_lo, s_u, mul_comm] using hlo.trans_lt hp_ref_sr
    calc scaleRadius G s_init u.2.val
        = (scaleRadius G s_init u.2.val * (c_lo / s_u)) * (s_u / c_lo) := by
            field_simp [hc_lo_pos.ne', hs_u_pos.ne']
      _ < r * (s_u / c_lo) := mul_lt_mul_of_pos_right h1 (div_pos hs_u_pos hc_lo_pos)
      _ = (s_u / c_lo) * r := mul_comm _ _
  have hw_each : ∀ w ∈ fib,
      wordWeight children s_init w.2.val ≤
        s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2) := by
    intro w hw
    have hw_1 := (hfib_spec w hw).1
    have hpar := (hfib_spec w hw).2.1
    rcases w with ⟨m, ⟨f, hf⟩⟩
    dsimp at hw_1
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    subst hk
    rw [parentOf_succ] at hpar
    have hk_u : k = u.1 := congrArg Sigma.fst hpar
    subst hk_u
    have hinit_eq : Fin.init f = u.2.val :=
      congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp hpar).2)
    have hwf : wordWeight children s_init f =
        wordWeight children s_init u.2.val / ((children s_u).card : ℝ) := by
      rw [wordWeight_succ, hinit_eq]
    rw [hwf]
    have hw_u := wordWeight_le_scaleRadius_rpow hs₀_gt ha_pos hs₀_le hinit_pos hc_min_pos
      hc_card_pos ht_pos.le ht_lt hcap hG_an hG_inj hch_card hch_step u.2.property
    exact div_le_div₀ (by positivity) hw_u
      (mul_pos hc_card_pos (sq_pos_of_pos hs_u_pos)) (hch_card s_u hs_u_ge.2.1)
  have hterm1 : (r / scaleRadius G s_init u.2.val * s_u) ^ 2 *
      (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)) ≤
      s_init ^ (-t) / c_card * r ^ t := by
    have hR_split : scaleRadius G s_init u.2.val ^ (t - 2) ≤ r ^ (t - 2) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hu_ge (sub_nonpos.mpr ht_lt.le)
    have heq1 : (r / scaleRadius G s_init u.2.val * s_u) ^ 2 *
        (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)) =
        s_init ^ (-t) / c_card * r ^ (2 : ℝ) * scaleRadius G s_init u.2.val ^ (t - 2) := by
      rw [Real.rpow_sub hRu_pos, Real.rpow_two, Real.rpow_two]
      field_simp [hRu_pos.ne', hs_u_pos.ne', hc_card_pos.ne']
    have heq2 : s_init ^ (-t) / c_card * r ^ (2 : ℝ) * r ^ (t - 2) =
        s_init ^ (-t) / c_card * r ^ t := by
      rw [mul_assoc, ← Real.rpow_add hr_pos, show (2 : ℝ) + (t - 2) = t by ring]
    rw [heq1, ← heq2]
    exact mul_le_mul_of_nonneg_left hR_split (by positivity)
  have hterm2 : s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2) ≤
      s_init ^ (-t) / c_card * c_lo ^ (-t) * r ^ t := by
    have hrpow_u : scaleRadius G s_init u.2.val ^ t ≤ ((s_u / c_lo) * r) ^ t :=
      Real.rpow_le_rpow hRu_pos.le hRu_lt.le ht_pos.le
    have hsu_ge1_pow : 1 ≤ s_u ^ (2 - t) := Real.one_le_rpow hs_u_ge1 (sub_pos.mpr ht_lt).le
    have hsu_neg_le : s_u ^ (t - 2) ≤ 1 := by
      rw [show t - 2 = -(2 - t) by ring, Real.rpow_neg hs_u_pos.le]
      exact inv_le_one_of_one_le₀ hsu_ge1_pow
    calc s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)
        ≤ s_init ^ (-t) * ((s_u / c_lo) * r) ^ t / (c_card * s_u ^ 2) := by gcongr
      _ = s_init ^ (-t) / c_card * c_lo ^ (-t) * r ^ t * s_u ^ (t - 2) := by
          rw [Real.mul_rpow (div_nonneg hs_u_pos.le hc_lo_pos.le) hr_pos.le,
            Real.div_rpow hs_u_pos.le hc_lo_pos.le,
            Real.rpow_neg hc_lo_pos.le, Real.rpow_sub hs_u_pos, Real.rpow_two]
          field_simp [hs_u_pos.ne', hc_card_pos.ne']
      _ ≤ s_init ^ (-t) / c_card * c_lo ^ (-t) * r ^ t * 1 :=
          mul_le_mul_of_nonneg_left hsu_neg_le (by positivity)
      _ = s_init ^ (-t) / c_card * c_lo ^ (-t) * r ^ t := mul_one _
  have hsum_real : (fib.card : ℝ) *
      (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)) ≤ C_par * r ^ t := by
    calc (fib.card : ℝ) *
          (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2))
        ≤ K_ball * ((r / scaleRadius G s_init u.2.val * s_u) ^ 2 + 1) *
            (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)) :=
          mul_le_mul_of_nonneg_right hfib_card (by positivity)
      _ = K_ball * ((r / scaleRadius G s_init u.2.val * s_u) ^ 2 *
            (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)) +
            (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2))) := by ring
      _ ≤ K_ball * (s_init ^ (-t) / c_card * r ^ t +
            s_init ^ (-t) / c_card * c_lo ^ (-t) * r ^ t) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hK_ball_pos.le
      _ = C_par * r ^ t := by dsimp [C_par]; ring
  calc ∑ w ∈ fib, ENNReal.ofReal (wordWeight children s_init w.2.val)
      ≤ ∑ _w ∈ fib, ENNReal.ofReal
          (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)) :=
        Finset.sum_le_sum fun w hw ↦ ENNReal.ofReal_le_ofReal (hw_each w hw)
    _ = (fib.card : ℝ≥0∞) * ENNReal.ofReal
          (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((fib.card : ℝ) *
          (s_init ^ (-t) * scaleRadius G s_init u.2.val ^ t / (c_card * s_u ^ 2))) := by
        rw [← ENNReal.ofReal_natCast fib.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C_par * r ^ t) := ENNReal.ofReal_le_ofReal hsum_real

end FrostmanPackingHelpers

end Dynamics.LogarithmicTree
