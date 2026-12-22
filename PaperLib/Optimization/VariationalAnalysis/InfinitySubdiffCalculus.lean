/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfinityCalculus

/-!
# Subdifferential Calculus at Infinity: Lipschitz and Sum Rules

This module establishes the foundational first-order subdifferential calculus at infinity for
lower semicontinuous functions in real inner product spaces:

1. **Lipschitz continuity at infinity (`VariationalAnalysis.IsLipschitzAtInfinity`)**:
   local Lipschitzness outside a bounded ball, vanishing of the singular subdifferential at
   infinity `horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0}`, nonemptiness and norm
   compactness of `limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))` in finite dimensions, and
   preservation under finite pointwise maxima.
2. **Sum rules at infinity**:
   - `limitingSubdiffAtInfinity_sum_ereal_subset` and `horizonSubdiffAtInfinity_sum_ereal_subset`
     under the singular qualification condition at infinity, together with automatic qualification
     when all but one summand are Lipschitz at infinity;
   - `limitingSubdiffAtInfinity_add_subset` and `horizonSubdiffAtInfinity_add_subset` for binary
     sums.

## Main declarations

- `VariationalAnalysis.IsLipschitzAtInfinity.isLocallyLipschitzAt_of_norm_gt`,
  `VariationalAnalysis.horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity`,
  `VariationalAnalysis.limitingSubdiffAtInfinity_coe_subset_closedBall_of_isLipschitzAtInfinity`,
  `VariationalAnalysis.nonempty_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity`,
  `VariationalAnalysis.isCompact_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity`,
  `VariationalAnalysis.isLipschitzAtInfinity_finset_sup'`.
- `VariationalAnalysis.limitingSubdiffAtInfinity_sum_ereal_subset`,
  `VariationalAnalysis.horizonSubdiffAtInfinity_sum_ereal_subset`,
  `VariationalAnalysis.limitingSubdiffAtInfinity_add_subset`,
  `VariationalAnalysis.horizonSubdiffAtInfinity_add_subset`,
  `VariationalAnalysis.singularQualificationAtInfinity_of_isLipschitzAtInfinity`.
- Non-vacuity witness `VariationalAnalysis.exists_nonempty_compact_limitingSubdiffAtInfinity`.

## References

* Nguyen Van Tuyen, *On error bounds and optimality conditions at infinity*, arXiv:2311.01758
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_nat.add (tendsto_iff_dist_tendsto_zero.1 hbc))

private lemma tendsto_finset_sum' {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x t hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_norm_atTop_of_ge {H : Type*} [SeminormedAddCommGroup H]
    {x : ℕ → H} (hx : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖x k‖) :
    Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
  tendsto_atTop_mono hx (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_norm_atTop_of_dist_lt_one {H : Type*} [SeminormedAddCommGroup H]
    {x y : ℕ → H} (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    (hyx : ∀ k : ℕ, ‖y k - x k‖ < 1) :
    Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) (hx_inf.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have htri : ‖x k‖ ≤ ‖y k‖ + ‖y k - x k‖ := by
    calc ‖x k‖ = ‖y k - (y k - x k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y k‖ + ‖y k - x k‖ := norm_sub_le _ _
  linarith [hyx k]

private lemma exists_infinite_fiber_fin {ι : Type*} [Finite ι] (a : ℕ → ι) :
    ∃ i₀ : ι, ∀ N : ℕ, ∃ k ≥ N, a k = i₀ := by
  by_contra h
  push Not at h
  choose N hN using h
  cases nonempty_fintype ι
  let M : ℕ := Finset.univ.sup N
  have hM : N (a M) ≤ M := Finset.le_sup (Finset.mem_univ (a M))
  exact hN (a M) M hM rfl

private lemma extract_subseq_of_frequently {P : ℕ → Prop} (hP : ∀ N : ℕ, ∃ k ≥ N, P k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, P (φ n) := by
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hP 0))
    fun _ prev ↦ Classical.choose (hP (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · have hspec : φ n + 1 ≤ Classical.choose (hP (φ n + 1)) :=
      (Classical.choose_spec (hP (φ n + 1))).1
    change φ n < Classical.choose (hP (φ n + 1))
    omega
  · induction n with
    | zero => exact (Classical.choose_spec (hP 0)).2
    | succ n _ => exact (Classical.choose_spec (hP (φ n + 1))).2

private lemma lsc_add_ereal {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hbot_f : ∀ z, f z ≠ ⊥) (hbot_g : ∀ z, g z ≠ ⊥) :
    LowerSemicontinuous (fun z ↦ f z + g z) := by
  intro x a ha
  dsimp at ha ⊢
  cases a with
  | bot =>
    exact Filter.Eventually.of_forall fun z ↦
      bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hbot_f z, hbot_g z⟩)
  | top =>
    exact absurd ha (not_lt_of_ge le_top)
  | coe a₀ =>
    cases hfx : f x with
    | bot => exact absurd hfx (hbot_f x)
    | top =>
      cases hgx : g x with
      | bot => exact absurd hgx (hbot_g x)
      | top =>
        filter_upwards [hf x a₀ (by dsimp; rw [hfx]; exact EReal.coe_lt_top a₀),
          hg x 0 (by dsimp; rw [hgx]; exact EReal.coe_lt_top 0)] with z hfz hgz
        have h1 : (a₀ : EReal) = (a₀ : EReal) + (0 : EReal) := by simp
        rw [h1]
        exact EReal.add_lt_add hfz hgz
      | coe s =>
        filter_upwards [hf x (a₀ - s + 1) (by dsimp; rw [hfx]; exact EReal.coe_lt_top _),
          hg x (s - 1) (by
            dsimp; rw [hgx, gt_iff_lt, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
            linarith)] with z hfz hgz
        have h1 : (a₀ : EReal) = ((a₀ - s + 1 : ℝ) : EReal) + ((s - 1 : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        rw [h1]
        exact EReal.add_lt_add hfz hgz
    | coe r =>
      cases hgx : g x with
      | bot => exact absurd hgx (hbot_g x)
      | top =>
        filter_upwards [hf x (r - 1) (by
            dsimp; rw [hfx, gt_iff_lt, ← EReal.coe_one, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
            linarith),
          hg x (a₀ - r + 1) (by dsimp; rw [hgx]; exact EReal.coe_lt_top _)] with z hfz hgz
        have h1 : (a₀ : EReal) = ((r - 1 : ℝ) : EReal) + ((a₀ - r + 1 : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
        rw [h1]
        exact EReal.add_lt_add hfz hgz
      | coe s =>
        rw [hfx, hgx, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at ha
        let δ : ℝ := (r + s - a₀) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        filter_upwards [hf x (r - δ) (by
            dsimp; rw [hfx, gt_iff_lt, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith),
          hg x (s - δ) (by
            dsimp; rw [hgx, gt_iff_lt, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith)] with
            z hfz hgz
        have h1 : (a₀ : EReal) = ((r - δ : ℝ) : EReal) + ((s - δ : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; dsimp [δ]; ring
        rw [h1]
        exact EReal.add_lt_add hfz hgz

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb]
    exact EReal.add_ne_bot_iff.2 ⟨ha b (Finset.mem_insert_self b t),
      ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)⟩

private lemma lsc_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → EReal} (hf : ∀ i ∈ s, LowerSemicontinuous (f i))
    (hbot : ∀ i ∈ s, ∀ z, f i z ≠ ⊥) :
    LowerSemicontinuous (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | @insert a s ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [heq]
    exact lsc_add_ereal (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi z ↦ hbot i (Finset.mem_insert_of_mem hi) z))
      (hbot a (Finset.mem_insert_self a s))
      (fun z ↦ finset_sum_ereal_ne_bot s fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi) z)

private lemma finset_sum_ereal_ne_top {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊤) : (∑ i ∈ s, a i) ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb]
    have hb_top := ha b (Finset.mem_insert_self b t)
    have ht_top := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    cases h1 : a b <;> cases h2 : ∑ i ∈ t, a i <;> simp_all

private lemma finset_sum_ereal_eq_top_of_mem {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    {a : ι → EReal} (hbot : ∀ j ∈ s, a j ≠ ⊥) (htop : a i = ⊤) :
    (∑ j ∈ s, a j) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s a hi, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ereal_ne_bot _ fun j hj ↦ hbot j (Finset.mem_of_mem_erase hj))

private lemma mem_finset_sum_iff {ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (S : ι → Set M) (x : M) :
    x ∈ ∑ i ∈ s, S i ↔ ∃ a : ι → M, (∀ i ∈ s, a i ∈ S i) ∧ ∑ i ∈ s, a i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, exists_const]
    exact eq_comm
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Set.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (ih v).1 hv
      refine ⟨fun i ↦ if i = b then u else a i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hit
        · simpa using hu
        · have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simpa [hne] using ha i hit
      · rw [Finset.sum_insert hb]
        simp only [↓reduceIte]
        congr 1
        exact Finset.sum_congr rfl fun i hit ↦ by
          have hne : i ≠ b := fun h ↦ hb (h ▸ hit)
          simp [hne]
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.sum_insert hb]
      exact ⟨a b, ha b (Finset.mem_insert_self b t), ∑ i ∈ t, a i,
        (ih _).2 ⟨a, fun i hit ↦ ha i (Finset.mem_insert_of_mem hit), rfl⟩, rfl⟩

/-! ### Lipschitz Continuity at Infinity -/

section LipschitzAtInfinity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- If `f : H → ℝ` is Lipschitz at infinity with threshold `R`, then `f` is locally Lipschitz at
every point `x` with `R < ‖x‖`. -/
theorem IsLipschitzAtInfinity.isLocallyLipschitzAt_of_norm_gt {f : H → ℝ}
    (hf : IsLipschitzAtInfinity f) :
    ∃ L > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x : H, R < ‖x‖ →
      IsLocallyLipschitzAt f x ∧
        ∀ y ∈ Metric.ball x (‖x‖ - R), ∀ z ∈ Metric.ball x (‖x‖ - R),
          |f y - f z| ≤ L * ‖y - z‖ := by
  obtain ⟨L, hL, R, hR, hlip⟩ := hf
  refine ⟨L, hL, R, hR, fun x hx ↦ ?_⟩
  have hrad : 0 < ‖x‖ - R := sub_pos.2 hx
  have hball_lip : ∀ y ∈ Metric.ball x (‖x‖ - R), ∀ z ∈ Metric.ball x (‖x‖ - R),
      |f y - f z| ≤ L * ‖y - z‖ := by
    intro y hy z hz
    rw [Metric.mem_ball, dist_eq_norm] at hy hz
    have hy_norm : R < ‖y‖ := by
      have htri : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
        calc ‖x‖ = ‖y - (y - x)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
      linarith
    have hz_norm : R < ‖z‖ := by
      have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
        calc ‖x‖ = ‖z - (z - x)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖z‖ + ‖z - x‖ := norm_sub_le _ _
      linarith
    exact hlip y z hy_norm hz_norm
  exact ⟨⟨L, hL.le, Metric.ball x (‖x‖ - R), Metric.ball_mem_nhds x hrad, hball_lip⟩, hball_lip⟩

/-- In a complete nontrivial inner product space, if `f : H → ℝ` is Lipschitz at infinity, then its
singular subdifferential at infinity vanishes:
`horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0}`. -/
theorem horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity
    [CompleteSpace H] [Nontrivial H] {f : H → ℝ} (hf : IsLipschitzAtInfinity f) :
    horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0} := by
  obtain ⟨L, hL, R, _, hloc⟩ := hf.isLocallyLipschitzAt_of_norm_gt
  ext u
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨x, w, _, hx_inf, hw, hw1, hw2⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 2))
    have hinner_le : ∀ v : H, ⟪u, v⟫_ℝ ≤ 0 := by
      intro v
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      by_cases hv0 : v = 0
      · subst hv0; simp [hε.le]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
        have hpos_k : ∀ k : ℕ, (0 : ℝ) < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := fun _ ↦ by positivity
        have happrox : ∀ k : ℕ, ∃ (q ζ : WithLp 2 (H × ℝ)),
            f q.fst ≤ q.snd ∧ ‖q.fst - x (N₀ + k)‖ < 1 ∧
            ζ ∈ innerFrechetNormalCone (WithLp.ofLp ⁻¹' epigraph (fun z ↦ (f z : EReal))) q ∧
            dist ζ.fst (w (N₀ + k)).fst < (1 : ℝ) / ((k : ℝ) + 1) ∧
            dist ζ.snd (w (N₀ + k)).snd < (1 : ℝ) / ((k : ℝ) + 1) := by
          intro k
          obtain ⟨p, η, hp_epi, hp_lim, hη_lim, hη⟩ :=
            mem_innerLimitingNormalCone_iff_exists_seq.1 (hw (N₀ + k))
          obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
            (tendsto_iff_dist_tendsto_zero.1 hp_lim |>.eventually (Iio_mem_nhds zero_lt_one))
          obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
            (tendsto_iff_dist_tendsto_zero.1 hη_lim |>.eventually (Iio_mem_nhds (hpos_k k)))
          let m : ℕ := max N₁ N₂
          refine ⟨p m, η m, EReal.coe_le_coe_iff.1 (hp_epi m), ?_, hη m, ?_, ?_⟩
          · have h1 : dist (p m) (WithLp.toLp 2 (x (N₀ + k), f (x (N₀ + k)))) < 1 := by
              simpa using hN₁ m (le_max_left _ _)
            rw [dist_eq_norm] at h1
            have hfst : ‖(p m - WithLp.toLp 2 (x (N₀ + k), f (x (N₀ + k)))).fst‖ ≤
                ‖p m - WithLp.toLp 2 (x (N₀ + k), f (x (N₀ + k)))‖ := by
              refine le_of_sq_le_sq ?_ (norm_nonneg _)
              rw [WithLp.prod_norm_sq_eq_of_L2]
              linarith [sq_nonneg ‖(p m - WithLp.toLp 2 (x (N₀ + k), f (x (N₀ + k)))).snd‖]
            exact lt_of_le_of_lt hfst h1
          · have h1 : dist (η m) (w (N₀ + k)) < (1 : ℝ) / ((k : ℝ) + 1) :=
              lt_trans (hN₂ m (le_max_right _ _)) (by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                linarith)
            rw [dist_eq_norm] at h1 ⊢
            refine lt_of_le_of_lt ?_ h1
            refine le_of_sq_le_sq ?_ (norm_nonneg _)
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖(η m - w (N₀ + k)).fst‖ ^ 2 ≤
              ‖(η m - w (N₀ + k)).fst‖ ^ 2 + ‖(η m - w (N₀ + k)).snd‖ ^ 2
            linarith [sq_nonneg ‖(η m - w (N₀ + k)).snd‖]
          · have h1 : dist (η m) (w (N₀ + k)) < (1 : ℝ) / ((k : ℝ) + 1) :=
              lt_trans (hN₂ m (le_max_right _ _)) (by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                linarith)
            rw [dist_eq_norm] at h1 ⊢
            refine lt_of_le_of_lt ?_ h1
            refine le_of_sq_le_sq ?_ (norm_nonneg _)
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖(η m - w (N₀ + k)).snd‖ ^ 2 ≤
              ‖(η m - w (N₀ + k)).fst‖ ^ 2 + ‖(η m - w (N₀ + k)).snd‖ ^ 2
            linarith [sq_nonneg ‖(η m - w (N₀ + k)).fst‖]
        choose q ζ hq_epi hq_dist hζ_fre hζ1 hζ2 using happrox
        have hstep : ∀ k : ℕ, ⟪(ζ k).fst, v⟫_ℝ ≤ (L * |(ζ k).snd| + ε / (2 * ‖v‖)) * ‖v‖ := by
          intro k
          have hq_norm : R < ‖(q k).fst‖ := by
            have hx_ge : R + 2 ≤ ‖x (N₀ + k)‖ := hN₀ (N₀ + k) (Nat.le_add_right _ _)
            have htri : ‖x (N₀ + k)‖ ≤ ‖(q k).fst‖ + ‖(q k).fst - x (N₀ + k)‖ := by
              calc ‖x (N₀ + k)‖ = ‖(q k).fst - ((q k).fst - x (N₀ + k))‖ := by rw [sub_sub_cancel]
                _ ≤ ‖(q k).fst‖ + ‖(q k).fst - x (N₀ + k)‖ := norm_sub_le _ _
            linarith [hq_dist k]
          obtain ⟨_, hball_lip⟩ := hloc (q k).fst hq_norm
          obtain ⟨_, hball_fre⟩ := mem_innerFrechetNormalCone_iff_exists_pos.1 (hζ_fre k)
          have hε' : 0 < ε / (2 * (L + 1) * ‖v‖) := by positivity
          obtain ⟨δ, hδ, hδ_ball⟩ := hball_fre (ε / (2 * (L + 1) * ‖v‖)) hε'
          let r_rad : ℝ := min (‖(q k).fst‖ - R) (δ / (L + 1))
          have hr_pos : 0 < r_rad := lt_min (sub_pos.2 hq_norm) (div_pos hδ (by positivity))
          let t : ℝ := r_rad / (2 * ‖v‖)
          have ht_pos : 0 < t := by positivity
          let y : H := (q k).fst + t • v
          have hy_dist : ‖y - (q k).fst‖ = r_rad / 2 := by
            have hsub : y - (q k).fst = t • v := add_sub_cancel_left _ _
            rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
            dsimp [t]
            field_simp [hv_pos.ne']
          have hy_ball : y ∈ Metric.ball (q k).fst (‖(q k).fst‖ - R) := by
            rw [Metric.mem_ball, dist_eq_norm, hy_dist]
            exact lt_of_lt_of_le (half_lt_self hr_pos) (min_le_left _ _)
          have hself_ball : (q k).fst ∈ Metric.ball (q k).fst (‖(q k).fst‖ - R) :=
            Metric.mem_ball_self (sub_pos.2 hq_norm)
          have hfy : f y ≤ (q k).snd + L * (t * ‖v‖) := by
            have h1 := hball_lip y hy_ball (q k).fst hself_ball
            have h2 := (abs_le.1 h1).2
            have h3 : ‖y - (q k).fst‖ = t * ‖v‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
            rw [h3] at h2
            linarith [hq_epi k]
          let p' : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y, (q k).snd + L * (t * ‖v‖))
          have hp'_epi : p' ∈ WithLp.ofLp ⁻¹' epigraph (fun z ↦ (f z : EReal)) :=
            EReal.coe_le_coe_iff.2 hfy
          have hp'_norm : ‖p' - q k‖ ≤ (L + 1) * (t * ‖v‖) := by
            refine le_of_sq_le_sq ?_ (by positivity)
            rw [WithLp.prod_norm_sq_eq_of_L2]
            change ‖y - (q k).fst‖ ^ 2 + ‖(q k).snd + L * (t * ‖v‖) - (q k).snd‖ ^ 2 ≤
              ((L + 1) * (t * ‖v‖)) ^ 2
            have hy_n : ‖y - (q k).fst‖ = t * ‖v‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
            have hs_n : ‖(q k).snd + L * (t * ‖v‖) - (q k).snd‖ = L * (t * ‖v‖) := by
              rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity)]
            rw [hy_n, hs_n]
            nlinarith [sq_nonneg (t * ‖v‖)]
          have hp'_lt_δ : ‖p' - q k‖ < δ := by
            have htv : t * ‖v‖ = r_rad / 2 := by
              dsimp [t]; field_simp [hv_pos.ne']
            have hr2 : r_rad / 2 < δ / (L + 1) :=
              lt_of_lt_of_le (half_lt_self hr_pos) (min_le_right _ _)
            calc ‖p' - q k‖ ≤ (L + 1) * (t * ‖v‖) := hp'_norm
              _ = (L + 1) * (r_rad / 2) := by rw [htv]
              _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hr2 (by positivity)
              _ = δ := mul_div_cancel₀ _ (by positivity)
          have hineq := hδ_ball p' hp'_epi hp'_lt_δ
          have hinner : ⟪ζ k, p' - q k⟫_ℝ = t * (⟪(ζ k).fst, v⟫_ℝ + L * ‖v‖ * (ζ k).snd) := by
            rw [WithLp.prod_inner_apply]
            simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply,
              conj_trivial]
            change ⟪(ζ k).fst, y - (q k).fst⟫_ℝ +
              ((q k).snd + L * (t * ‖v‖) - (q k).snd) * (ζ k).snd =
              t * (⟪(ζ k).fst, v⟫_ℝ + L * ‖v‖ * (ζ k).snd)
            rw [add_sub_cancel_left, add_sub_cancel_left, inner_smul_right]
            ring
          rw [hinner] at hineq
          have hrhs_le : (ε / (2 * (L + 1) * ‖v‖)) * ‖p' - q k‖ ≤
              t * ((ε / (2 * ‖v‖)) * ‖v‖) := by
            calc (ε / (2 * (L + 1) * ‖v‖)) * ‖p' - q k‖
                ≤ (ε / (2 * (L + 1) * ‖v‖)) * ((L + 1) * (t * ‖v‖)) :=
                    mul_le_mul_of_nonneg_left hp'_norm (by positivity)
              _ = t * ((ε / (2 * ‖v‖)) * ‖v‖) := by
                  field_simp [show L + 1 ≠ 0 by positivity, hv_pos.ne']
          have hcomb : t * (⟪(ζ k).fst, v⟫_ℝ + L * ‖v‖ * (ζ k).snd) ≤
              t * ((ε / (2 * ‖v‖)) * ‖v‖) := hineq.trans hrhs_le
          have hcomb' := (mul_le_mul_iff_right₀ ht_pos).1 hcomb
          have hsnd_bound : -(L * ‖v‖ * (ζ k).snd) ≤ L * |(ζ k).snd| * ‖v‖ := by
            have h1 : -(L * ‖v‖ * (ζ k).snd) ≤ |-(L * ‖v‖ * (ζ k).snd)| := le_abs_self _
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos hL, abs_of_pos hv_pos] at h1
            linarith
          linarith
        let ρ : ℕ → ℕ := fun k ↦ N₀ + k
        have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left hij N₀
        have hζ1_lim : Tendsto (fun k ↦ (ζ k).fst) atTop (𝓝 u) :=
          tendsto_of_dist_lt_one_div hζ1 (hw1.comp hρ_mono.tendsto_atTop)
        have hζ2_lim : Tendsto (fun k ↦ (ζ k).snd) atTop (𝓝 0) :=
          tendsto_of_dist_lt_one_div hζ2 (hw2.comp hρ_mono.tendsto_atTop)
        have hlhs_lim : Tendsto (fun k ↦ ⟪(ζ k).fst, v⟫_ℝ) atTop (𝓝 ⟪u, v⟫_ℝ) :=
          hζ1_lim.inner tendsto_const_nhds
        have hrhs_lim : Tendsto (fun k ↦ (L * |(ζ k).snd| + ε / (2 * ‖v‖)) * ‖v‖) atTop
            (𝓝 ((L * |(0 : ℝ)| + ε / (2 * ‖v‖)) * ‖v‖)) :=
          ((tendsto_const_nhds.mul hζ2_lim.abs).add tendsto_const_nhds).mul tendsto_const_nhds
        have hlim := le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim hstep
        simp only [abs_zero, mul_zero, zero_add] at hlim
        have hε_small : (ε / (2 * ‖v‖)) * ‖v‖ ≤ 0 + ε := by
          have hdiv : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp [hv_pos.ne']
          linarith
        exact hlim.trans hε_small
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_zero_left]
    have h1 := hinner_le v
    have h2 := hinner_le (-v)
    rw [inner_neg_right] at h2
    linarith
  · rintro rfl
    obtain ⟨e, he⟩ := exists_ne (0 : H)
    have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
    let x : ℕ → H := fun k ↦ (((k : ℝ) + 1) / ‖e‖) • e
    have hx_norm : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖x k‖ := fun k ↦ by
      dsimp [x]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ he_pos.ne']
    refine ⟨x, fun _ ↦ 0, fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      tendsto_norm_atTop_of_ge hx_norm, fun k ↦ ?_, tendsto_const_nhds, tendsto_const_nhds⟩
    exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (zero_mem_innerFrechetNormalCone_iff.2
        (by change (f (x k) : EReal) ≤ (((f (x k) : EReal)).toReal : EReal); simp))

private lemma norm_le_of_mem_innerFrechetSubdiff_lipschitzOn {f : H → ℝ} {L r : ℝ} {x₀ y g : H}
    (hL : 0 < L)
    (hlip : ∀ z₁ ∈ Metric.ball x₀ r, ∀ z₂ ∈ Metric.ball x₀ r, |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖)
    (hy : y ∈ Metric.ball x₀ r)
    (hg : g ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) y) :
    ‖g‖ ≤ L := by
  by_cases hg0 : g = 0
  · subst hg0
    rw [norm_zero]
    exact hL.le
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, _, hball⟩ := mem_innerFrechetSubdiff_iff_exists_pos.1 hg
    obtain ⟨δ, hδ, hδ_ball⟩ := hball ε hε
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let ρ : ℝ := min ((r - ‖y - x₀‖) / 2) (δ / 2)
    have hρ : 0 < ρ := lt_min (half_pos (sub_pos.2 hy)) (half_pos hδ)
    let t : ℝ := ρ / ‖g‖
    have ht : 0 < t := div_pos hρ hg_pos
    let z : H := y + t • g
    have hzy : ‖z - y‖ = ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; field_simp [hg_pos.ne']
    have hz_ball : z ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖z - x₀‖ ≤ ‖z - y‖ + ‖y - x₀‖ := by
        calc ‖z - x₀‖ = ‖(z - y) + (y - x₀)‖ := by abel_nf
          _ ≤ ‖z - y‖ + ‖y - x₀‖ := norm_add_le _ _
      linarith [hzy, min_le_left ((r - ‖y - x₀‖) / 2) (δ / 2), half_lt_self (sub_pos.2 hy)]
    have hy_ball : y ∈ Metric.ball x₀ r := by rwa [Metric.mem_ball, dist_eq_norm]
    have h1 := EReal.coe_le_coe_iff.1 (hδ_ball z (hzy.symm ▸
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)))
    simp only [EReal.toReal_coe] at h1
    have h2 := (abs_le.1 (hlip z hz_ball y hy_ball)).2
    rw [hzy] at h2
    have hinner : ⟪g, z - y⟫_ℝ = t * ‖g‖ ^ 2 := by
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hinner, hzy] at h1
    have h3 : t * ‖g‖ ^ 2 ≤ (L + ε) * ρ := by linarith
    have h4 : t * ‖g‖ ^ 2 = ρ * ‖g‖ := by
      dsimp [t]; field_simp [hg_pos.ne']
    rw [h4, mul_comm (L + ε) ρ] at h3
    exact (mul_le_mul_iff_right₀ hρ).1 h3

/-- If `f : H → ℝ` is Lipschitz at infinity with constant `L > 0`, then in a complete inner
product space `limitingSubdiffAtInfinity (fun x ↦ (f x : EReal)) ⊆ Metric.closedBall 0 L`. -/
theorem limitingSubdiffAtInfinity_coe_subset_closedBall_of_isLipschitzAtInfinity [CompleteSpace H]
    {f : H → ℝ} {L R : ℝ} (hL : 0 < L)
    (hlip : ∀ x x' : H, R < ‖x‖ → R < ‖x'‖ → |f x - f x'| ≤ L * ‖x - x'‖) :
    limitingSubdiffAtInfinity (fun x ↦ (f x : EReal)) ⊆ Metric.closedBall (0 : H) L := by
  intro u hu
  rw [mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff] at hu
  obtain ⟨x, d, hd, hx_inf, hd_lim⟩ := hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
  have hd_le : ∀ k ≥ N, ‖d k‖ ≤ L := fun k hk ↦ by
    have hx_gt : R < ‖x k‖ := lt_of_lt_of_le (lt_add_one R) (hN k hk)
    refine norm_le_of_mem_innerFrechetSubdiff_lipschitzOn hL
      (fun z₁ hz₁ z₂ hz₂ ↦ ?_) (Metric.mem_ball_self (sub_pos.2 hx_gt)) (hd k)
    rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
    have hz₁_gt : R < ‖z₁‖ := by
      have htri : ‖x k‖ ≤ ‖z₁‖ + ‖z₁ - x k‖ := by
        calc ‖x k‖ = ‖z₁ - (z₁ - x k)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖z₁‖ + ‖z₁ - x k‖ := norm_sub_le _ _
      linarith
    have hz₂_gt : R < ‖z₂‖ := by
      have htri : ‖x k‖ ≤ ‖z₂‖ + ‖z₂ - x k‖ := by
        calc ‖x k‖ = ‖z₂ - (z₂ - x k)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖z₂‖ + ‖z₂ - x k‖ := norm_sub_le _ _
      linarith
    exact hlip z₁ z₂ hz₁_gt hz₂_gt
  rw [mem_closedBall_zero_iff]
  exact le_of_tendsto' (hd_lim.comp (tendsto_add_atTop_nat N)).norm
    fun k ↦ hd_le (k + N) (Nat.le_add_left N k)

/-- In a nontrivial finite-dimensional inner product space, every function `f : H → ℝ` that is
Lipschitz at infinity has nonempty limiting subdifferential at infinity. -/
theorem nonempty_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity
    [FiniteDimensional ℝ H] [Nontrivial H] {f : H → ℝ} (hf : IsLipschitzAtInfinity f) :
    (limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))).Nonempty := by
  obtain ⟨L, hL, R, _, hlip⟩ := hf
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
  let x : ℕ → H := fun k ↦ (((max R 0 + (k : ℝ) + 1) / ‖e‖) • e)
  have hx_ge : ∀ k : ℕ, max R 0 + (k : ℝ) + 1 ≤ ‖x k‖ := fun k ↦ by
    dsimp [x]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ he_pos.ne']
  have hx_gt : ∀ k : ℕ, R < ‖x k‖ := fun k ↦ by
    linarith [hx_ge k, le_max_left R 0]
  have hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop :=
    tendsto_norm_atTop_of_ge fun k ↦ by linarith [hx_ge k, le_max_right R 0]
  have hex : ∀ k : ℕ, ∃ y : H, ‖y - x k‖ < min ((‖x k‖ - R) / 2) 1 ∧
      ∃ g ∈ innerFrechetSubdiff (fun z ↦ (f z : EReal)) y, ‖g‖ ≤ L := by
    intro k
    have hball_lip : ∀ z₁ ∈ Metric.ball (x k) (‖x k‖ - R),
        ∀ z₂ ∈ Metric.ball (x k) (‖x k‖ - R), |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖ := by
      intro z₁ hz₁ z₂ hz₂
      rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
      have hz₁_gt : R < ‖z₁‖ := by
        have htri : ‖x k‖ ≤ ‖z₁‖ + ‖z₁ - x k‖ := by
          calc ‖x k‖ = ‖z₁ - (z₁ - x k)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖z₁‖ + ‖z₁ - x k‖ := norm_sub_le _ _
        linarith
      have hz₂_gt : R < ‖z₂‖ := by
        have htri : ‖x k‖ ≤ ‖z₂‖ + ‖z₂ - x k‖ := by
          calc ‖x k‖ = ‖z₂ - (z₂ - x k)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖z₂‖ + ‖z₂ - x k‖ := norm_sub_le _ _
        linarith
      exact hlip z₁ z₂ hz₁_gt hz₂_gt
    have hloc_lip : IsLocallyLipschitzAt f (x k) :=
      ⟨L, hL.le, Metric.ball (x k) (‖x k‖ - R),
        Metric.ball_mem_nhds (x k) (sub_pos.2 (hx_gt k)), hball_lip⟩
    obtain ⟨d, hd⟩ := nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hloc_lip
    obtain ⟨_, _, u, g, hg, hu_lim, _, _⟩ := mem_innerLimitingSubdiff_iff_exists_seq.1 hd
    have hrad_pos : 0 < min ((‖x k‖ - R) / 2) 1 :=
      lt_min (half_pos (sub_pos.2 (hx_gt k))) zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (tendsto_iff_dist_tendsto_zero.1 hu_lim |>.eventually (Iio_mem_nhds hrad_pos))
    have huN : ‖u N - x k‖ < min ((‖x k‖ - R) / 2) 1 := by
      simpa [dist_eq_norm] using hN N le_rfl
    have hu_ball : u N ∈ Metric.ball (x k) (‖x k‖ - R) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le (lt_of_lt_of_le huN (min_le_left _ _))
        (half_le_self (sub_pos.2 (hx_gt k)).le)
    exact ⟨u N, huN, g N, hg N,
      norm_le_of_mem_innerFrechetSubdiff_lipschitzOn hL hball_lip hu_ball (hg N)⟩
  choose y hyx g hg hg_norm using hex
  have hg_ball : ∀ k : ℕ, g k ∈ Metric.closedBall (0 : H) L := fun k ↦ by
    rw [mem_closedBall_zero_iff]; exact hg_norm k
  obtain ⟨u, _, φ, hφ_mono, hg_lim⟩ := (isCompact_closedBall (0 : H) L).tendsto_subseq hg_ball
  refine ⟨u, mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff.2
    ⟨y ∘ φ, g ∘ φ, fun n ↦ hg (φ n), ?_, hg_lim⟩⟩
  exact (tendsto_norm_atTop_of_dist_lt_one hx_inf
    fun k ↦ lt_of_lt_of_le (hyx k) (min_le_right _ _)).comp hφ_mono.tendsto_atTop

/-- In a finite-dimensional inner product space, every function `f : H → ℝ` that is Lipschitz at
infinity has norm-compact limiting subdifferential at infinity. -/
theorem isCompact_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity
    [FiniteDimensional ℝ H] {f : H → ℝ} (hf : IsLipschitzAtInfinity f) :
    IsCompact (limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))) := by
  obtain ⟨L, hL, _, _, hlip⟩ := hf
  exact (isCompact_closedBall (0 : H) L).of_isClosed_subset
    (isClosed_limitingSubdiffAtInfinity _)
    (limitingSubdiffAtInfinity_coe_subset_closedBall_of_isLipschitzAtInfinity hL hlip)

omit [InnerProductSpace ℝ H] in
/-- A finite pointwise maximum of functions Lipschitz at infinity is Lipschitz at infinity. -/
theorem isLipschitzAtInfinity_finset_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → H → ℝ} (hf : ∀ i : ι, IsLipschitzAtInfinity (f i)) :
    IsLipschitzAtInfinity (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x)) := by
  choose L hL R hR hlip using hf
  let L₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty R
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hL₀ : 0 < L₀ := lt_of_lt_of_le (hL i₀) (Finset.le_sup' L (Finset.mem_univ i₀))
  have hR₀ : 0 < R₀ := lt_of_lt_of_le (hR i₀) (Finset.le_sup' R (Finset.mem_univ i₀))
  refine ⟨L₀, hL₀, R₀, hR₀, fun x x' hx hx' ↦ ?_⟩
  have hle_one : ∀ y y' : H, R₀ < ‖y‖ → R₀ < ‖y'‖ →
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i y) -
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i y') ≤ L₀ * ‖y - y'‖ := by
    intro y y' hy hy'
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i _
    have hyi : R i < ‖y‖ := lt_of_le_of_lt (Finset.le_sup' R (Finset.mem_univ i)) hy
    have hy'i : R i < ‖y'‖ := lt_of_le_of_lt (Finset.le_sup' R (Finset.mem_univ i)) hy'
    have hdiff := (abs_le.1 (hlip i y y' hyi hy'i)).2
    have hLi : L i * ‖y - y'‖ ≤ L₀ * ‖y - y'‖ :=
      mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _)
    have hsup_i : f i y' ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f j y') :=
      Finset.le_sup' (fun j ↦ f j y') (Finset.mem_univ i)
    linarith
  have h1 := hle_one x' x hx' hx
  rw [norm_sub_rev] at h1
  exact abs_le.2 ⟨by linarith, hle_one x x' hx hx'⟩

end LipschitzAtInfinity

/-! ### Sum Rules at Infinity -/

section SumRuleAtInfinity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_norm_gt_local_singular_qualification {ι : Type*} [Fintype ι]
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0) :
    ∃ R > (0 : ℝ), ∀ x : H, R < ‖x‖ →
      ∀ u : ι → H, (∀ i : ι, u i ∈ innerHorizonSubdiff (f i) x) →
        ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0 := by
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ x : H, (k : ℝ) + 1 < ‖x‖ ∧
      ∃ u : ι → H, (∀ i : ι, u i ∈ innerHorizonSubdiff (f i) x) ∧
        ∑ i : ι, u i = 0 ∧ ∃ i₀ : ι, u i₀ ≠ 0 := by
    intro k
    obtain ⟨x, hx, u, hu, hsum, hex0⟩ := hno ((k : ℝ) + 1) (by positivity)
    exact ⟨x, hx, u, hu, hsum, hex0⟩
  choose x hx u hu hsum hi₀ using hex
  let M : ℕ → ℝ := fun k ↦ ∑ i : ι, ‖u k i‖
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦ by
    obtain ⟨i₀, hi₀_ne⟩ := hi₀ k
    exact lt_of_lt_of_le (norm_pos_iff.2 hi₀_ne)
      (Finset.single_le_sum (fun i _ ↦ norm_nonneg (u k i)) (Finset.mem_univ i₀))
  let e : ℕ → ι → H := fun k i ↦ (M k)⁻¹ • u k i
  have he_ball : ∀ k : ℕ, e k ∈ {g : ι → H | ∀ i : ι, g i ∈ Metric.closedBall (0 : H) 1} := by
    intro k i
    rw [mem_closedBall_zero_iff]
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos k).le)]
    have hle : ‖u k i‖ ≤ M k :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (u k j)) (Finset.mem_univ i)
    calc (M k)⁻¹ * ‖u k i‖ ≤ (M k)⁻¹ * M k :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hM_pos k).le)
      _ = 1 := inv_mul_cancel₀ (hM_pos k).ne'
  obtain ⟨e₀, _, φ, hφ_mono, he_lim⟩ :=
    (isCompact_pi_infinite fun _ : ι ↦ isCompact_closedBall (0 : H) 1).tendsto_subseq he_ball
  have he_lim_i : ∀ i : ι, Tendsto (fun n ↦ e (φ n) i) atTop (𝓝 (e₀ i)) := fun i ↦
    ((continuous_apply i).tendsto e₀).comp he_lim
  have he₀_sum : ∑ i : ι, e₀ i = 0 := by
    have hlim_sum : Tendsto (fun n ↦ ∑ i : ι, e (φ n) i) atTop (𝓝 (∑ i : ι, e₀ i)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ he_lim_i i
    have hzero : (fun n ↦ ∑ i : ι, e (φ n) i) = fun _ ↦ 0 := funext fun n ↦ by
      dsimp [e]
      rw [← Finset.smul_sum, hsum (φ n), smul_zero]
    rw [hzero] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have he₀_norm_sum : ∑ i : ι, ‖e₀ i‖ = 1 := by
    have hlim_norm : Tendsto (fun n ↦ ∑ i : ι, ‖e (φ n) i‖) atTop (𝓝 (∑ i : ι, ‖e₀ i‖)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ (he_lim_i i).norm
    have hone : (fun n ↦ ∑ i : ι, ‖e (φ n) i‖) = fun _ ↦ 1 := funext fun n ↦ by
      dsimp [e]
      simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos (φ n)).le)]
      rw [← Finset.mul_sum, inv_mul_cancel₀ (hM_pos (φ n)).ne']
    rw [hone] at hlim_norm
    exact tendsto_nhds_unique hlim_norm tendsto_const_nhds
  have he₀_hor : ∀ i : ι, e₀ i ∈ horizonSubdiffAtInfinity (f i) := by
    intro i
    have happrox : ∀ n : ℕ, ∃ (y d : H) (r : ℝ),
        0 < r ∧ r < (1 : ℝ) / ((n : ℝ) + 1) ∧
        d ∈ innerLimitingSubdiff (f i) y ∧
        ‖y - x (φ n)‖ < 1 ∧
        dist (r • d) (e (φ n) i) < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      have hmem : e (φ n) i ∈ innerHorizonSubdiff (f i) (x (φ n)) :=
        smul_mem_innerHorizonSubdiff (inv_pos.2 (hM_pos (φ n))) (hu (φ n) i)
      obtain ⟨_, _, z, d, r, hr_pos, hr_lim, hd_fre, hz_lim, _, hrd_lim⟩ :=
        mem_innerHorizonSubdiff_iff_exists_seq.1 hmem
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hz_lim |>.eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hr_lim.eventually (Iio_mem_nhds (inv_nat_pos n)))
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hrd_lim |>.eventually (Iio_mem_nhds (inv_nat_pos n)))
      let m : ℕ := max N₁ (max N₂ N₃)
      refine ⟨z m, d m, r m, hr_pos m, hN₂ m (le_trans (le_max_left _ _) (le_max_right _ _)),
        innerFrechetSubdiff_subset_innerLimitingSubdiff (f i) _ (hd_fre m), ?_,
        hN₃ m (le_trans (le_max_right _ _) (le_max_right _ _))⟩
      simpa [dist_eq_norm] using hN₁ m (le_max_left _ _)
    choose y d r hr_pos hr_lt hd hyx hrd using happrox
    refine (mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff (hf i) (hbot i)).2
      ⟨y, d, r, hr_pos,
        squeeze_zero (fun n ↦ (hr_pos n).le) (fun n ↦ (hr_lt n).le) tendsto_inv_nat, hd,
        tendsto_norm_atTop_of_dist_lt_one
          ((tendsto_norm_atTop_of_ge fun k ↦ (hx k).le).comp hφ_mono.tendsto_atTop) hyx,
        tendsto_of_dist_lt_one_div hrd (he_lim_i i)⟩
  have hall_zero := hcq e₀ he₀_hor he₀_sum
  simp [hall_zero] at he₀_norm_sum

private lemma zero_mem_innerHorizonSubdiff_of_lsc {f : H → EReal} {x : H}
    (hf : LowerSemicontinuous f) (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    (0 : H) ∈ innerHorizonSubdiff f x := by
  rw [mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    (hf.isLocallyLowerSemicontinuousAt hbot htop)]
  refine innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ ?_
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨by change f x ≤ ((f x).toReal : EReal); rw [EReal.coe_toReal htop hbot],
    fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, WithLp.ofLp_fst,
        inner_zero_left, Prod.snd_sub, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
        mul_zero, add_zero]
      exact mul_nonneg hε.le (norm_nonneg _)⟩⟩

private lemma innerHorizonSubdiff_finset_sum_subset {ι : Type*}
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (s : Finset ι) {x : H} (htop : ∀ i ∈ s, f i x ≠ ⊤)
    (hcq : ∀ u : ι → H, (∀ i ∈ s, u i ∈ innerHorizonSubdiff (f i) x) →
      ∑ i ∈ s, u i = 0 → ∀ i ∈ s, u i = 0) :
    innerHorizonSubdiff (fun z ↦ ∑ i ∈ s, f i z) x ⊆
      ∑ i ∈ s, innerHorizonSubdiff (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    simp only [Finset.sum_empty] at hv ⊢
    have h0 : v = 0 := by
      rw [mem_innerHorizonSubdiff_iff, mem_horizonSubdiff_iff] at hv
      obtain ⟨_, _, u, η, t, ht_pos, ht_lim, hη, _, _, hlim⟩ := hv
      have hη0 : ∀ n : ℕ, η n = 0 := fun n ↦ by
        obtain ⟨_, _, hball⟩ := mem_frechetSubdiff_iff_exists_pos.1 (hη n)
        refine ContinuousLinearMap.ext fun w ↦ ?_
        have hw_le : ∀ w' : H, η n w' ≤ 0 := fun w' ↦ by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          by_cases hw0 : w' = 0
          · subst hw0; simp [hε.le]
          · have hw_pos : 0 < ‖w'‖ := norm_pos_iff.2 hw0
            obtain ⟨δ, hδ, hδ_ball⟩ := hball (ε / ‖w'‖) (by positivity)
            let r : ℝ := δ / (2 * ‖w'‖)
            have hr : 0 < r := by positivity
            have hlt : δ / 2 < δ := half_lt_self hδ
            have h1 := EReal.coe_le_coe_iff.1 (hδ_ball (u n + r • w') (by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
              exact lt_of_eq_of_lt (by dsimp [r]; field_simp [hw_pos.ne']) hlt))
            simp only [EReal.toReal_zero, add_sub_cancel_left, map_smul,
              smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le, zero_add] at h1
            have h2 : r * η n w' ≤ r * ε := by
              calc r * η n w' ≤ ε / ‖w'‖ * (r * ‖w'‖) := by linarith
                _ = r * ε := by field_simp [hw_pos.ne']
            linarith [(mul_le_mul_iff_right₀ hr).1 h2]
        exact le_antisymm (hw_le w) (by simpa using hw_le (-w))
      have hlim0 : Tendsto (fun n ↦ t n • η n) atTop (𝓝 0) := by
        have heq : (fun n ↦ t n • η n) = fun _ ↦ 0 := funext fun n ↦ by simp [hη0 n]
        rw [heq]; exact tendsto_const_nhds
      have hinner0 : innerSL ℝ v = 0 := tendsto_nhds_unique hlim hlim0
      exact ext_inner_right ℝ fun w ↦ by simpa using DFunLike.congr_fun hinner0 w
    simp [h0]
  | @insert a s ha ih =>
    have hf_s_lsc : LowerSemicontinuous (fun z ↦ ∑ i ∈ s, f i z) :=
      lsc_finset_sum s (fun i _ ↦ hf i) (fun i _ z ↦ hbot i z)
    have hf_s_bot : ∀ z : H, (∑ i ∈ s, f i z) ≠ ⊥ := fun z ↦
      finset_sum_ereal_ne_bot s fun i _ ↦ hbot i z
    have hf_s_top : (∑ i ∈ s, f i x) ≠ ⊤ :=
      finset_sum_ereal_ne_top s fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    have htop_s : ∀ i ∈ s, f i x ≠ ⊤ := fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    have hcq_s : ∀ u : ι → H, (∀ i ∈ s, u i ∈ innerHorizonSubdiff (f i) x) →
        ∑ i ∈ s, u i = 0 → ∀ i ∈ s, u i = 0 := by
      intro u hu hsum
      let u' : ι → H := fun i ↦ if i = a then 0 else u i
      have hu'_mem : ∀ i ∈ insert a s, u' i ∈ innerHorizonSubdiff (f i) x := by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | his
        · simp [u', zero_mem_innerHorizonSubdiff_of_lsc (hf i) (hbot i x) (htop i hi)]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [u', hne, hu i his]
      have hsum' : ∑ i ∈ insert a s, u' i = 0 := by
        rw [Finset.sum_insert ha]
        simp only [u', ↓reduceIte, zero_add]
        have heq : ∑ i ∈ s, (if i = a then 0 else u i) = ∑ i ∈ s, u i :=
          Finset.sum_congr rfl fun i his ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ his)
            simp [hne]
        rw [heq, hsum]
      intro i his
      have hne : i ≠ a := fun h ↦ ha (h ▸ his)
      have h0 := hcq u' hu'_mem hsum' i (Finset.mem_insert_of_mem his)
      simpa [u', hne] using h0
    have hcq_bin : innerHorizonSubdiff (f a) x ∩
        (-innerHorizonSubdiff (fun z ↦ ∑ i ∈ s, f i z) x) ⊆ {0} := by
      intro w ⟨hwa, hws⟩
      rw [Set.mem_neg] at hws
      obtain ⟨u, hu, hsum_u⟩ := (mem_finset_sum_iff s _ _).1 (ih htop_s hcq_s hws)
      let u' : ι → H := fun i ↦ if i = a then w else u i
      have hu'_mem : ∀ i ∈ insert a s, u' i ∈ innerHorizonSubdiff (f i) x := by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | his
        · simp [u', hwa]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [u', hne, hu i his]
      have hsum' : ∑ i ∈ insert a s, u' i = 0 := by
        rw [Finset.sum_insert ha]
        simp only [u', ↓reduceIte]
        have heq : ∑ i ∈ s, (if i = a then w else u i) = ∑ i ∈ s, u i :=
          Finset.sum_congr rfl fun i his ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ his)
            simp [hne]
        rw [heq, hsum_u, add_neg_cancel]
      have h0 := hcq u' hu'_mem hsum' a (Finset.mem_insert_self a s)
      simpa [u'] using h0
    intro v hv
    have hv_eq : (fun z ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := funext fun z ↦ Finset.sum_insert ha
    rw [hv_eq] at hv
    obtain ⟨va, hva, vs, hvs, hsum_v⟩ :=
      innerHorizonSubdiff_add_subset_of_lowerSemicontinuous
        (hf a) (hbot a x) (htop a (Finset.mem_insert_self a s))
        hf_s_lsc (hf_s_bot x) hf_s_top hcq_bin hv
    rw [Finset.sum_insert ha]
    have hsum_mem := Set.add_mem_add hva (ih htop_s hcq_s hvs)
    rwa [← hsum_v]

private lemma innerLimitingSubdiff_finset_sum_subset {ι : Type*}
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (s : Finset ι) {x : H} (htop : ∀ i ∈ s, f i x ≠ ⊤)
    (hcq : ∀ u : ι → H, (∀ i ∈ s, u i ∈ innerHorizonSubdiff (f i) x) →
      ∑ i ∈ s, u i = 0 → ∀ i ∈ s, u i = 0) :
    innerLimitingSubdiff (fun z ↦ ∑ i ∈ s, f i z) x ⊆
      ∑ i ∈ s, innerLimitingSubdiff (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    simp only [Finset.sum_empty] at hv ⊢
    have h0 : v = 0 := by
      rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hv
      obtain ⟨_, _, u, η, hη, _, _, hlim⟩ := hv
      have hη0 : ∀ n : ℕ, η n = 0 := fun n ↦ by
        obtain ⟨_, _, hball⟩ := mem_frechetSubdiff_iff_exists_pos.1 (hη n)
        refine ContinuousLinearMap.ext fun w ↦ ?_
        have hw_le : ∀ w' : H, η n w' ≤ 0 := fun w' ↦ by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          by_cases hw0 : w' = 0
          · subst hw0; simp [hε.le]
          · have hw_pos : 0 < ‖w'‖ := norm_pos_iff.2 hw0
            obtain ⟨δ, hδ, hδ_ball⟩ := hball (ε / ‖w'‖) (by positivity)
            let r : ℝ := δ / (2 * ‖w'‖)
            have hr : 0 < r := by positivity
            have hlt : δ / 2 < δ := half_lt_self hδ
            have h1 := EReal.coe_le_coe_iff.1 (hδ_ball (u n + r • w') (by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
              exact lt_of_eq_of_lt (by dsimp [r]; field_simp [hw_pos.ne']) hlt))
            simp only [EReal.toReal_zero, add_sub_cancel_left, map_smul,
              smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le, zero_add] at h1
            have h2 : r * η n w' ≤ r * ε := by
              calc r * η n w' ≤ ε / ‖w'‖ * (r * ‖w'‖) := by linarith
                _ = r * ε := by field_simp [hw_pos.ne']
            linarith [(mul_le_mul_iff_right₀ hr).1 h2]
        exact le_antisymm (hw_le w) (by simpa using hw_le (-w))
      have hlim0 : Tendsto η atTop (𝓝 0) := by
        have heq : η = fun _ ↦ 0 := funext hη0
        rw [heq]; exact tendsto_const_nhds
      have hinner0 : innerSL ℝ v = 0 := tendsto_nhds_unique hlim hlim0
      exact ext_inner_right ℝ fun w ↦ by simpa using DFunLike.congr_fun hinner0 w
    simp [h0]
  | @insert a s ha ih =>
    have hf_s_lsc : LowerSemicontinuous (fun z ↦ ∑ i ∈ s, f i z) :=
      lsc_finset_sum s (fun i _ ↦ hf i) (fun i _ z ↦ hbot i z)
    have hf_s_bot : ∀ z : H, (∑ i ∈ s, f i z) ≠ ⊥ := fun z ↦
      finset_sum_ereal_ne_bot s fun i _ ↦ hbot i z
    have hf_s_top : (∑ i ∈ s, f i x) ≠ ⊤ :=
      finset_sum_ereal_ne_top s fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    have htop_s : ∀ i ∈ s, f i x ≠ ⊤ := fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    have hcq_s : ∀ u : ι → H, (∀ i ∈ s, u i ∈ innerHorizonSubdiff (f i) x) →
        ∑ i ∈ s, u i = 0 → ∀ i ∈ s, u i = 0 := by
      intro u hu hsum
      let u' : ι → H := fun i ↦ if i = a then 0 else u i
      have hu'_mem : ∀ i ∈ insert a s, u' i ∈ innerHorizonSubdiff (f i) x := by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | his
        · simp [u', zero_mem_innerHorizonSubdiff_of_lsc (hf i) (hbot i x) (htop i hi)]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [u', hne, hu i his]
      have hsum' : ∑ i ∈ insert a s, u' i = 0 := by
        rw [Finset.sum_insert ha]
        simp only [u', ↓reduceIte, zero_add]
        have heq : ∑ i ∈ s, (if i = a then 0 else u i) = ∑ i ∈ s, u i :=
          Finset.sum_congr rfl fun i his ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ his)
            simp [hne]
        rw [heq, hsum]
      intro i his
      have hne : i ≠ a := fun h ↦ ha (h ▸ his)
      have h0 := hcq u' hu'_mem hsum' i (Finset.mem_insert_of_mem his)
      simpa [u', hne] using h0
    have hcq_bin : innerHorizonSubdiff (f a) x ∩
        (-innerHorizonSubdiff (fun z ↦ ∑ i ∈ s, f i z) x) ⊆ {0} := by
      intro w ⟨hwa, hws⟩
      rw [Set.mem_neg] at hws
      obtain ⟨u, hu, hsum_u⟩ := (mem_finset_sum_iff s _ _).1
        (innerHorizonSubdiff_finset_sum_subset hf hbot s htop_s hcq_s hws)
      let u' : ι → H := fun i ↦ if i = a then w else u i
      have hu'_mem : ∀ i ∈ insert a s, u' i ∈ innerHorizonSubdiff (f i) x := by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | his
        · simp [u', hwa]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simp [u', hne, hu i his]
      have hsum' : ∑ i ∈ insert a s, u' i = 0 := by
        rw [Finset.sum_insert ha]
        simp only [u', ↓reduceIte]
        have heq : ∑ i ∈ s, (if i = a then w else u i) = ∑ i ∈ s, u i :=
          Finset.sum_congr rfl fun i his ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ his)
            simp [hne]
        rw [heq, hsum_u, add_neg_cancel]
      have h0 := hcq u' hu'_mem hsum' a (Finset.mem_insert_self a s)
      simpa [u'] using h0
    intro v hv
    have hv_eq : (fun z ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := funext fun z ↦ Finset.sum_insert ha
    rw [hv_eq] at hv
    obtain ⟨va, hva, vs, hvs, hsum_v⟩ :=
      innerLimitingSubdiff_add_subset_of_lowerSemicontinuous
        (hf a) (hbot a x) (htop a (Finset.mem_insert_self a s))
        hf_s_lsc (hf_s_bot x) hf_s_top hcq_bin hv
    rw [Finset.sum_insert ha]
    have hsum_mem := Set.add_mem_add hva (ih htop_s hcq_s hvs)
    rwa [← hsum_v]

/-- **Finite sum rule for `limitingSubdiffAtInfinity`** in finite dimensions: if `f i : H → EReal`
are lower semicontinuous with `f i z ≠ ⊥` and satisfy the singular qualification condition at
infinity, then
`limitingSubdiffAtInfinity (fun z ↦ ∑ i, f i z) ⊆ ∑ i, limitingSubdiffAtInfinity (f i)`. -/
theorem limitingSubdiffAtInfinity_sum_ereal_subset {ι : Type*} [Fintype ι]
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0) :
    limitingSubdiffAtInfinity (fun z ↦ ∑ i : ι, f i z) ⊆
      ∑ i : ι, limitingSubdiffAtInfinity (f i) := by
  classical
  obtain ⟨R, _, hR⟩ := exists_norm_gt_local_singular_qualification hf hbot hcq
  intro u hu
  obtain ⟨x, d, hd, hx_inf, hd_lim⟩ :=
    mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.1 hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
  have hsplit : ∀ k : ℕ, ∃ a : ι → H,
      N₀ ≤ k → (∀ i : ι, a i ∈ innerLimitingSubdiff (f i) (x k)) ∧ ∑ i : ι, a i = d k := by
    intro k
    by_cases hk : N₀ ≤ k
    · have hsum_ne_top : (∑ i : ι, f i (x k)) ≠ ⊤ := by
        have hdk := hd k
        rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hdk
        exact hdk.2.1
      have htop_i : ∀ i ∈ (Finset.univ : Finset ι), f i (x k) ≠ ⊤ := fun i _ htop ↦
        hsum_ne_top (finset_sum_ereal_eq_top_of_mem (Finset.mem_univ i)
          (fun j _ ↦ hbot j (x k)) htop)
      have hmem := innerLimitingSubdiff_finset_sum_subset hf hbot Finset.univ htop_i
        (fun w hw hsum_w i _ ↦
          hR (x k) (lt_of_lt_of_le (lt_add_one R) (hN₀ k hk)) w
            (fun j ↦ hw j (Finset.mem_univ j)) hsum_w i) (hd k)
      obtain ⟨a, ha, ha_sum⟩ := (mem_finset_sum_iff Finset.univ _ _).1 hmem
      exact ⟨a, fun _ ↦ ⟨fun i ↦ ha i (Finset.mem_univ i), ha_sum⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hk⟩
  choose a ha using hsplit
  let M : ℕ → ℝ := fun k ↦ ∑ i : ι, ‖a k i‖
  by_cases hM_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, ∃ k ≥ N, N₀ ≤ k ∧ M k ≤ B
  · obtain ⟨B, _, hB⟩ := hM_bdd
    obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extract_subseq_of_frequently hB
    have ha_ball : ∀ n : ℕ, a (ψ n) ∈ {g : ι → H | ∀ i : ι, g i ∈ Metric.closedBall (0 : H) B} := by
      intro n i
      rw [mem_closedBall_zero_iff]
      exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (a (ψ n) j))
        (Finset.mem_univ i)).trans (hψ_prop n).2
    obtain ⟨a₀, _, φ, hφ_mono, ha_lim⟩ :=
      (isCompact_pi_infinite fun _ : ι ↦ isCompact_closedBall (0 : H) B).tendsto_subseq ha_ball
    let ρ : ℕ → ℕ := ψ ∘ φ
    have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
    have ha_lim_i : ∀ i : ι, Tendsto (fun n ↦ a (ρ n) i) atTop (𝓝 (a₀ i)) := fun i ↦
      ((continuous_apply i).tendsto a₀).comp ha_lim
    refine (mem_finset_sum_iff Finset.univ _ _).2 ⟨a₀, fun i _ ↦ ?_, ?_⟩
    · exact mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2
        ⟨x ∘ ρ, fun n ↦ a (ρ n) i, fun n ↦ (ha (ρ n) (hψ_prop (φ n)).1).1 i,
          hx_inf.comp hρ_mono.tendsto_atTop, ha_lim_i i⟩
    · have hsum_lim : Tendsto (fun n ↦ ∑ i : ι, a (ρ n) i) atTop (𝓝 (∑ i : ι, a₀ i)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ ha_lim_i i
      have heq : (fun n ↦ ∑ i : ι, a (ρ n) i) = d ∘ ρ :=
        funext fun n ↦ (ha (ρ n) (hψ_prop (φ n)).1).2
      rw [heq] at hsum_lim
      exact tendsto_nhds_unique hsum_lim (hd_lim.comp hρ_mono.tendsto_atTop)
  · push Not at hM_bdd
    have hM_inf : Tendsto M atTop atTop := by
      refine tendsto_atTop.2 fun B ↦ ?_
      obtain ⟨N, hN⟩ := hM_bdd (max B 1) (by positivity)
      refine eventually_atTop.2 ⟨max N N₀, fun k hk ↦ ?_⟩
      have h1 := hN k (le_trans (le_max_left _ _) hk) (le_trans (le_max_right _ _) hk)
      linarith [le_max_left B 1]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hM_inf 1)
    let N₂ : ℕ := max N₀ N₁
    have hM_pos : ∀ k : ℕ, 0 < M (N₂ + k) := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₁ (N₂ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    let e : ℕ → ι → H := fun k i ↦ (M (N₂ + k))⁻¹ • a (N₂ + k) i
    have he_ball : ∀ k : ℕ, e k ∈ {g : ι → H | ∀ i : ι, g i ∈ Metric.closedBall (0 : H) 1} := by
      intro k i
      rw [mem_closedBall_zero_iff]
      dsimp [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos k).le)]
      have hle : ‖a (N₂ + k) i‖ ≤ M (N₂ + k) :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (a (N₂ + k) j)) (Finset.mem_univ i)
      calc (M (N₂ + k))⁻¹ * ‖a (N₂ + k) i‖ ≤ (M (N₂ + k))⁻¹ * M (N₂ + k) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hM_pos k).le)
        _ = 1 := inv_mul_cancel₀ (hM_pos k).ne'
    obtain ⟨e₀, _, φ, hφ_mono, he_lim⟩ :=
      (isCompact_pi_infinite fun _ : ι ↦ isCompact_closedBall (0 : H) 1).tendsto_subseq he_ball
    let ρ : ℕ → ℕ := fun k ↦ N₂ + φ k
    have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left (hφ_mono hij) N₂
    have he_lim_i : ∀ i : ι, Tendsto (fun k ↦ e (φ k) i) atTop (𝓝 (e₀ i)) := fun i ↦
      ((continuous_apply i).tendsto e₀).comp he_lim
    have he₀_sum : ∑ i : ι, e₀ i = 0 := by
      have hlim_sum : Tendsto (fun k ↦ ∑ i : ι, e (φ k) i) atTop (𝓝 (∑ i : ι, e₀ i)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ he_lim_i i
      have heq : (fun k ↦ ∑ i : ι, e (φ k) i) = fun k ↦ (M (ρ k))⁻¹ • d (ρ k) :=
        funext fun k ↦ by
          dsimp [e, ρ]
          rw [← Finset.smul_sum, (ha (N₂ + φ k)
            (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).2]
      have hinv0 : Tendsto (fun k ↦ (M (ρ k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hM_inf.comp hρ_mono.tendsto_atTop)
      have hd0 : Tendsto (fun k ↦ (M (ρ k))⁻¹ • d (ρ k)) atTop (𝓝 0) := by
        simpa using hinv0.smul (hd_lim.comp hρ_mono.tendsto_atTop)
      rw [heq] at hlim_sum
      exact tendsto_nhds_unique hlim_sum hd0
    have he₀_norm_sum : ∑ i : ι, ‖e₀ i‖ = 1 := by
      have hlim_norm : Tendsto (fun k ↦ ∑ i : ι, ‖e (φ k) i‖) atTop (𝓝 (∑ i : ι, ‖e₀ i‖)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ (he_lim_i i).norm
      have hone : (fun k ↦ ∑ i : ι, ‖e (φ k) i‖) = fun _ ↦ 1 := funext fun k ↦ by
        dsimp [e]
        simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos (φ k)).le)]
        rw [← Finset.mul_sum, inv_mul_cancel₀ (hM_pos (φ k)).ne']
      rw [hone] at hlim_norm
      exact tendsto_nhds_unique hlim_norm tendsto_const_nhds
    have he₀_hor : ∀ i : ι, e₀ i ∈ horizonSubdiffAtInfinity (f i) := fun i ↦
      (mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff (hf i) (hbot i)).2
        ⟨x ∘ ρ, fun k ↦ a (ρ k) i, fun k ↦ (M (ρ k))⁻¹,
          fun k ↦ inv_pos.2 (hM_pos (φ k)),
          tendsto_inv_atTop_zero.comp (hM_inf.comp hρ_mono.tendsto_atTop),
          fun k ↦ (ha (ρ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).1 i,
          hx_inf.comp hρ_mono.tendsto_atTop, he_lim_i i⟩
    have hall_zero := hcq e₀ he₀_hor he₀_sum
    simp [hall_zero] at he₀_norm_sum

/-- **Finite sum rule for `horizonSubdiffAtInfinity`** in finite dimensions: if `f i : H → EReal`
are lower semicontinuous with `f i z ≠ ⊥` and satisfy the singular qualification condition at
infinity, then
`horizonSubdiffAtInfinity (fun z ↦ ∑ i, f i z) ⊆ ∑ i, horizonSubdiffAtInfinity (f i)`. -/
theorem horizonSubdiffAtInfinity_sum_ereal_subset {ι : Type*} [Fintype ι]
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0) :
    horizonSubdiffAtInfinity (fun z ↦ ∑ i : ι, f i z) ⊆
      ∑ i : ι, horizonSubdiffAtInfinity (f i) := by
  classical
  obtain ⟨R, _, hR⟩ := exists_norm_gt_local_singular_qualification hf hbot hcq
  have hsum_lsc : LowerSemicontinuous (fun z ↦ ∑ i : ι, f i z) :=
    lsc_finset_sum Finset.univ (fun i _ ↦ hf i) (fun i _ z ↦ hbot i z)
  have hsum_bot : ∀ z : H, (∑ i : ι, f i z) ≠ ⊥ := fun z ↦
    finset_sum_ereal_ne_bot Finset.univ fun i _ ↦ hbot i z
  intro u hu
  obtain ⟨x, d, r, hr_pos, hr0, hd, hx_inf, hrd_lim⟩ :=
    (mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff hsum_lsc hsum_bot).1 hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
  have hsplit : ∀ k : ℕ, ∃ a : ι → H,
      N₀ ≤ k → (∀ i : ι, a i ∈ innerLimitingSubdiff (f i) (x k)) ∧ ∑ i : ι, a i = d k := by
    intro k
    by_cases hk : N₀ ≤ k
    · have hsum_ne_top : (∑ i : ι, f i (x k)) ≠ ⊤ := by
        have hdk := hd k
        rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hdk
        exact hdk.2.1
      have htop_i : ∀ i ∈ (Finset.univ : Finset ι), f i (x k) ≠ ⊤ := fun i _ htop ↦
        hsum_ne_top (finset_sum_ereal_eq_top_of_mem (Finset.mem_univ i)
          (fun j _ ↦ hbot j (x k)) htop)
      have hmem := innerLimitingSubdiff_finset_sum_subset hf hbot Finset.univ htop_i
        (fun w hw hsum_w i _ ↦
          hR (x k) (lt_of_lt_of_le (lt_add_one R) (hN₀ k hk)) w
            (fun j ↦ hw j (Finset.mem_univ j)) hsum_w i) (hd k)
      obtain ⟨a, ha, ha_sum⟩ := (mem_finset_sum_iff Finset.univ _ _).1 hmem
      exact ⟨a, fun _ ↦ ⟨fun i ↦ ha i (Finset.mem_univ i), ha_sum⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hk⟩
  choose a ha using hsplit
  let b : ℕ → ι → H := fun k i ↦ r k • a k i
  let M : ℕ → ℝ := fun k ↦ ∑ i : ι, ‖b k i‖
  by_cases hM_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, ∃ k ≥ N, N₀ ≤ k ∧ M k ≤ B
  · obtain ⟨B, _, hB⟩ := hM_bdd
    obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extract_subseq_of_frequently hB
    have hb_ball : ∀ n : ℕ, b (ψ n) ∈ {g : ι → H | ∀ i : ι, g i ∈ Metric.closedBall (0 : H) B} := by
      intro n i
      rw [mem_closedBall_zero_iff]
      exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (b (ψ n) j))
        (Finset.mem_univ i)).trans (hψ_prop n).2
    obtain ⟨b₀, _, φ, hφ_mono, hb_lim⟩ :=
      (isCompact_pi_infinite fun _ : ι ↦ isCompact_closedBall (0 : H) B).tendsto_subseq hb_ball
    let ρ : ℕ → ℕ := ψ ∘ φ
    have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
    have hb_lim_i : ∀ i : ι, Tendsto (fun n ↦ b (ρ n) i) atTop (𝓝 (b₀ i)) := fun i ↦
      ((continuous_apply i).tendsto b₀).comp hb_lim
    refine (mem_finset_sum_iff Finset.univ _ _).2 ⟨b₀, fun i _ ↦ ?_, ?_⟩
    · exact (mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff (hf i) (hbot i)).2
        ⟨x ∘ ρ, fun n ↦ a (ρ n) i, r ∘ ρ,
          fun n ↦ hr_pos (ρ n), hr0.comp hρ_mono.tendsto_atTop,
          fun n ↦ (ha (ρ n) (hψ_prop (φ n)).1).1 i,
          hx_inf.comp hρ_mono.tendsto_atTop, hb_lim_i i⟩
    · have hsum_lim : Tendsto (fun n ↦ ∑ i : ι, b (ρ n) i) atTop (𝓝 (∑ i : ι, b₀ i)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ hb_lim_i i
      have heq : (fun n ↦ ∑ i : ι, b (ρ n) i) = fun n ↦ r (ρ n) • d (ρ n) :=
        funext fun n ↦ by
          dsimp [b]
          rw [← Finset.smul_sum, (ha (ρ n) (hψ_prop (φ n)).1).2]
      rw [heq] at hsum_lim
      exact tendsto_nhds_unique hsum_lim (hrd_lim.comp hρ_mono.tendsto_atTop)
  · push Not at hM_bdd
    have hM_inf : Tendsto M atTop atTop := by
      refine tendsto_atTop.2 fun B ↦ ?_
      obtain ⟨N, hN⟩ := hM_bdd (max B 1) (by positivity)
      refine eventually_atTop.2 ⟨max N N₀, fun k hk ↦ ?_⟩
      have h1 := hN k (le_trans (le_max_left _ _) hk) (le_trans (le_max_right _ _) hk)
      linarith [le_max_left B 1]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hM_inf 1)
    let N₂ : ℕ := max N₀ N₁
    have hM_pos : ∀ k : ℕ, 0 < M (N₂ + k) := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₁ (N₂ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    let e : ℕ → ι → H := fun k i ↦ (M (N₂ + k))⁻¹ • b (N₂ + k) i
    have he_ball : ∀ k : ℕ, e k ∈ {g : ι → H | ∀ i : ι, g i ∈ Metric.closedBall (0 : H) 1} := by
      intro k i
      rw [mem_closedBall_zero_iff]
      dsimp [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos k).le)]
      have hle : ‖b (N₂ + k) i‖ ≤ M (N₂ + k) :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (b (N₂ + k) j)) (Finset.mem_univ i)
      calc (M (N₂ + k))⁻¹ * ‖b (N₂ + k) i‖ ≤ (M (N₂ + k))⁻¹ * M (N₂ + k) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 (hM_pos k).le)
        _ = 1 := inv_mul_cancel₀ (hM_pos k).ne'
    obtain ⟨e₀, _, φ, hφ_mono, he_lim⟩ :=
      (isCompact_pi_infinite fun _ : ι ↦ isCompact_closedBall (0 : H) 1).tendsto_subseq he_ball
    let ρ : ℕ → ℕ := fun k ↦ N₂ + φ k
    have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left (hφ_mono hij) N₂
    have he_lim_i : ∀ i : ι, Tendsto (fun k ↦ e (φ k) i) atTop (𝓝 (e₀ i)) := fun i ↦
      ((continuous_apply i).tendsto e₀).comp he_lim
    have he₀_sum : ∑ i : ι, e₀ i = 0 := by
      have hlim_sum : Tendsto (fun k ↦ ∑ i : ι, e (φ k) i) atTop (𝓝 (∑ i : ι, e₀ i)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ he_lim_i i
      have heq : (fun k ↦ ∑ i : ι, e (φ k) i) =
          fun k ↦ (M (ρ k))⁻¹ • (r (ρ k) • d (ρ k)) :=
        funext fun k ↦ by
          dsimp [e, b, ρ]
          rw [← Finset.smul_sum, ← Finset.smul_sum,
            (ha (N₂ + φ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).2]
      have hinv0 : Tendsto (fun k ↦ (M (ρ k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hM_inf.comp hρ_mono.tendsto_atTop)
      have hrd0 : Tendsto (fun k ↦ (M (ρ k))⁻¹ • (r (ρ k) • d (ρ k))) atTop (𝓝 0) := by
        simpa using hinv0.smul (hrd_lim.comp hρ_mono.tendsto_atTop)
      rw [heq] at hlim_sum
      exact tendsto_nhds_unique hlim_sum hrd0
    have he₀_norm_sum : ∑ i : ι, ‖e₀ i‖ = 1 := by
      have hlim_norm : Tendsto (fun k ↦ ∑ i : ι, ‖e (φ k) i‖) atTop (𝓝 (∑ i : ι, ‖e₀ i‖)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ (he_lim_i i).norm
      have hone : (fun k ↦ ∑ i : ι, ‖e (φ k) i‖) = fun _ ↦ 1 := funext fun k ↦ by
        dsimp [e]
        simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos (φ k)).le)]
        rw [← Finset.mul_sum, inv_mul_cancel₀ (hM_pos (φ k)).ne']
      rw [hone] at hlim_norm
      exact tendsto_nhds_unique hlim_norm tendsto_const_nhds
    have he₀_hor : ∀ i : ι, e₀ i ∈ horizonSubdiffAtInfinity (f i) := fun i ↦ by
      refine (mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff (hf i) (hbot i)).2
        ⟨x ∘ ρ, fun k ↦ a (ρ k) i, fun k ↦ (M (ρ k))⁻¹ * r (ρ k),
          fun k ↦ mul_pos (inv_pos.2 (hM_pos (φ k))) (hr_pos (ρ k)),
          by simpa [Function.comp_apply] using
            (tendsto_inv_atTop_zero.comp (hM_inf.comp hρ_mono.tendsto_atTop)).mul
              (hr0.comp hρ_mono.tendsto_atTop),
          fun k ↦ (ha (ρ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).1 i,
          hx_inf.comp hρ_mono.tendsto_atTop, ?_⟩
      have heq : (fun k ↦ ((M (ρ k))⁻¹ * r (ρ k)) • a (ρ k) i) = fun k ↦ e (φ k) i :=
        funext fun k ↦ by dsimp [e, b, ρ]; rw [mul_smul]
      rw [heq]
      exact he_lim_i i
    have hall_zero := hcq e₀ he₀_hor he₀_sum
    simp [hall_zero] at he₀_norm_sum

/-- **Binary sum rule for `limitingSubdiffAtInfinity`**: if `f₁, f₂ : H → EReal` are lower
semicontinuous with `f₁ z ≠ ⊥`, `f₂ z ≠ ⊥`, and `horizonSubdiffAtInfinity f₁ ∩
(-horizonSubdiffAtInfinity f₂) ⊆ {0}`, then
`limitingSubdiffAtInfinity (fun z ↦ f₁ z + f₂ z) ⊆ limitingSubdiffAtInfinity f₁ +
limitingSubdiffAtInfinity f₂`. -/
theorem limitingSubdiffAtInfinity_add_subset {f₁ f₂ : H → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hbot₁ : ∀ z : H, f₁ z ≠ ⊥)
    (hf₂ : LowerSemicontinuous f₂) (hbot₂ : ∀ z : H, f₂ z ≠ ⊥)
    (hcq : horizonSubdiffAtInfinity f₁ ∩ (-horizonSubdiffAtInfinity f₂) ⊆ {0}) :
    limitingSubdiffAtInfinity (fun z ↦ f₁ z + f₂ z) ⊆
      limitingSubdiffAtInfinity f₁ + limitingSubdiffAtInfinity f₂ := by
  let f : Bool → H → EReal := fun b ↦ bif b then f₁ else f₂
  have hcq' : ∀ u : Bool → H, (∀ b : Bool, u b ∈ horizonSubdiffAtInfinity (f b)) →
      ∑ b : Bool, u b = 0 → ∀ b : Bool, u b = 0 := by
    intro u hu hsum b
    rw [Fintype.sum_bool] at hsum
    have hu1 : u true = -u false := eq_neg_of_add_eq_zero_left hsum
    have hfalse0 : u false = 0 := by
      have hmem : u true ∈ horizonSubdiffAtInfinity f₁ ∩ (-horizonSubdiffAtInfinity f₂) :=
        ⟨hu true, by rw [hu1, Set.mem_neg, neg_neg]; exact hu false⟩
      have ht0 : u true = 0 := hcq hmem
      rw [ht0] at hu1
      exact neg_eq_zero.1 hu1.symm
    cases b
    · exact hfalse0
    · rw [hu1, hfalse0, neg_zero]
  have hsub := limitingSubdiffAtInfinity_sum_ereal_subset
    (fun b ↦ by cases b <;> assumption) (fun b ↦ by cases b <;> assumption) hcq'
  simpa [f, Fintype.sum_bool] using hsub

/-- **Binary sum rule for `horizonSubdiffAtInfinity`**. -/
theorem horizonSubdiffAtInfinity_add_subset {f₁ f₂ : H → EReal}
    (hf₁ : LowerSemicontinuous f₁) (hbot₁ : ∀ z : H, f₁ z ≠ ⊥)
    (hf₂ : LowerSemicontinuous f₂) (hbot₂ : ∀ z : H, f₂ z ≠ ⊥)
    (hcq : horizonSubdiffAtInfinity f₁ ∩ (-horizonSubdiffAtInfinity f₂) ⊆ {0}) :
    horizonSubdiffAtInfinity (fun z ↦ f₁ z + f₂ z) ⊆
      horizonSubdiffAtInfinity f₁ + horizonSubdiffAtInfinity f₂ := by
  let f : Bool → H → EReal := fun b ↦ bif b then f₁ else f₂
  have hcq' : ∀ u : Bool → H, (∀ b : Bool, u b ∈ horizonSubdiffAtInfinity (f b)) →
      ∑ b : Bool, u b = 0 → ∀ b : Bool, u b = 0 := by
    intro u hu hsum b
    rw [Fintype.sum_bool] at hsum
    have hu1 : u true = -u false := eq_neg_of_add_eq_zero_left hsum
    have hfalse0 : u false = 0 := by
      have hmem : u true ∈ horizonSubdiffAtInfinity f₁ ∩ (-horizonSubdiffAtInfinity f₂) :=
        ⟨hu true, by rw [hu1, Set.mem_neg, neg_neg]; exact hu false⟩
      have ht0 : u true = 0 := hcq hmem
      rw [ht0] at hu1
      exact neg_eq_zero.1 hu1.symm
    cases b
    · exact hfalse0
    · rw [hu1, hfalse0, neg_zero]
  have hsub := horizonSubdiffAtInfinity_sum_ereal_subset
    (fun b ↦ by cases b <;> assumption) (fun b ↦ by cases b <;> assumption) hcq'
  simpa [f, Fintype.sum_bool] using hsub

omit [FiniteDimensional ℝ H] in
/-- **Automatic singular qualification at infinity**: if all summands `f i` (`i ≠ i₀`) are
Lipschitz at infinity, then `(∀ i, u i ∈ horizonSubdiffAtInfinity (f i))` and `∑ i, u i = 0`
force `∀ i, u i = 0`. -/
theorem singularQualificationAtInfinity_of_isLipschitzAtInfinity [CompleteSpace H] [Nontrivial H]
    {ι : Type*} [Fintype ι] (i₀ : ι) {f : ι → H → EReal}
    (hf_lip : ∀ i ≠ i₀, ∃ g : H → ℝ, IsLipschitzAtInfinity g ∧ f i = fun z ↦ (g z : EReal)) :
    ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0 := by
  classical
  intro u hu hsum
  have hne0 : ∀ i ≠ i₀, u i = 0 := fun i hi ↦ by
    obtain ⟨g, hlip, hfi⟩ := hf_lip i hi
    have h1 := hu i
    rw [hfi, horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity hlip,
      mem_singleton_iff] at h1
    exact h1
  have hi0 : u i₀ = 0 := by
    rw [← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i₀)] at hsum
    have herase : ∑ i ∈ Finset.univ.erase i₀, u i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hne0 i (Finset.ne_of_mem_erase hi)
    rw [herase, add_zero] at hsum
    exact hsum
  intro i
  by_cases h : i = i₀
  · exact h ▸ hi0
  · exact hne0 i h

end SumRuleAtInfinity

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- `[Nontrivial]` witness for Lipschitz continuity at infinity on `ℝ`: `x ↦ |x|` is Lipschitz at
infinity with `horizonSubdiffAtInfinity (fun x ↦ (|x| : EReal)) = {0}` and nonempty compact
limiting subdifferential at infinity. -/
theorem exists_nonempty_compact_limitingSubdiffAtInfinity :
    ∃ f : ℝ → ℝ, IsLipschitzAtInfinity f ∧
      horizonSubdiffAtInfinity (fun x ↦ (f x : EReal)) = {0} ∧
      (limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))).Nonempty ∧
      IsCompact (limitingSubdiffAtInfinity (fun x ↦ (f x : EReal))) := by
  have hlip : IsLipschitzAtInfinity (abs : ℝ → ℝ) :=
    ⟨1, zero_lt_one, 1, zero_lt_one, fun x x' _ _ ↦ by
      rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub x x'⟩
  exact ⟨abs, hlip,
    horizonSubdiffAtInfinity_coe_eq_singleton_zero_of_isLipschitzAtInfinity hlip,
    nonempty_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity hlip,
    isCompact_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity hlip⟩

end Witnesses

end VariationalAnalysis
