/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiffCalculus

/-!
# Extremal Subdifferential Rules and Necessary Optimality at Infinity

This module establishes pointwise maximum and minimum subdifferential rules at infinity,
distance normal-cone estimates at infinity, and necessary optimality conditions at infinity for
lower semicontinuous functions in real inner product spaces:

1. **Pointwise maximum and minimum rules at infinity**:
   - `limitingSubdiffAtInfinity_finset_sup'_subset` and
     `horizonSubdiffAtInfinity_finset_sup'_subset` expressed via the recession-scaled action
     `infConeAction` over standard simplex weights `IsSimplexWeight`;
   - `limitingSubdiffAtInfinity_finset_inf'_subset` for finite pointwise minima.
2. **Distance normal-cone estimate and necessary optimality at infinity**:
   - `normalConeAtInfinity_subset_nonneg_smul_limitingSubdiffAtInfinity_infDist`:
     `N(∞; S) ⊆ ℝ₊ · ∂d_S(∞)` for nonempty closed subsets `S`;
   - `zero_mem_limitingSubdiffAtInfinity_add_normalConeAtInfinity_of_not_attain_inf`:
     if `f : H → (-∞, +∞]` is lower semicontinuous, bounded below on a closed set `S` with
     `dom f ∩ S` unbounded, fails to attain its infimum on `S`, and satisfies
     `(-∂^∞ f(∞)) ∩ N(∞; S) ⊆ {0}`, then `0 ∈ ∂f(∞) + N(∞; S)`.

## Main declarations

- `VariationalAnalysis.infConeAction`, `VariationalAnalysis.IsSimplexWeight`,
  `VariationalAnalysis.limitingSubdiffAtInfinity_finset_sup'_subset`,
  `VariationalAnalysis.horizonSubdiffAtInfinity_finset_sup'_subset`,
  `VariationalAnalysis.limitingSubdiffAtInfinity_finset_inf'_subset`.
- VariationalAnalysis.normalConeAtInfinity_subset_nonneg_smul_limitingSubdiffAtInfinity_infDist,
  VariationalAnalysis.zero_mem_limitingSubdiffAtInfinity_add_normalConeAtInfinity_of_not_attain_inf
  (necessary optimality at infinity).
- Non-attainment optimality witness
  `VariationalAnalysis.exists_not_attain_inf_zero_mem_limitingSubdiffAtInfinity`.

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

private lemma exists_norm_gt_local_singular_qualification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι]
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0) :
    ∃ R > (0 : ℝ), ∀ x : H, R < ‖x‖ →
      ∀ u : ι → H, (∀ i : ι, u i ∈ innerHorizonSubdiff (f i) x) →
        ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ (x : H) (u : ι → H),
      (k : ℝ) + 1 < ‖x‖ ∧ (∀ i : ι, u i ∈ innerHorizonSubdiff (f i) x) ∧
      ∑ i : ι, u i = 0 ∧ ∃ i₀ : ι, u i₀ ≠ 0 := by
    intro k
    obtain ⟨x, hx, u, hu, hsum, hex0⟩ := hno ((k : ℝ) + 1) (by positivity)
    exact ⟨x, u, hx, hu, hsum, hex0⟩
  choose x u hx hu hsum hi₀ using hex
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
      dsimp [e]; rw [← Finset.smul_sum, hsum (φ n), smul_zero]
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

private lemma prodLp_sum_fst {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} (s : Finset ι) (g : ι → WithLp 2 (H × ℝ)) :
    (∑ i ∈ s, g i).fst = ∑ i ∈ s, (g i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma prodLp_sum_snd {H : Type*} [NormedAddCommGroup H]
    {ι : Type*} (s : Finset ι) (g : ι → WithLp 2 (H × ℝ)) :
    (∑ i ∈ s, g i).snd = ∑ i ∈ s, (g i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Pointwise Maximum and Minimum Rules at Infinity -/

section SupInfRulesAtInfinity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Recession-scaled action `c ∘ ∂f(∞)` equal to `c • limitingSubdiffAtInfinity f` when `c > 0`
and `horizonSubdiffAtInfinity f` when `c ≤ 0`. -/
noncomputable def infConeAction (c : ℝ) (f : H → EReal) : Set H :=
  if 0 < c then c • limitingSubdiffAtInfinity f else horizonSubdiffAtInfinity f

/-- Definitional unfolding of `VariationalAnalysis.infConeAction`. -/
theorem infConeAction_def (c : ℝ) (f : H → EReal) :
    infConeAction c f =
      if 0 < c then c • limitingSubdiffAtInfinity f else horizonSubdiffAtInfinity f :=
  rfl

/-- For `c > 0`, `infConeAction c f = c • limitingSubdiffAtInfinity f`. -/
@[simp]
theorem infConeAction_of_pos {c : ℝ} (hc : 0 < c) (f : H → EReal) :
    infConeAction c f = c • limitingSubdiffAtInfinity f := by
  simp [infConeAction, hc]

/-- For `c ≤ 0`, `infConeAction c f = horizonSubdiffAtInfinity f`. -/
@[simp]
theorem infConeAction_of_nonpos {c : ℝ} (hc : c ≤ 0) (f : H → EReal) :
    infConeAction c f = horizonSubdiffAtInfinity f := by
  simp [infConeAction, not_lt_of_ge hc]

/-- A weight family `lam : ι → ℝ` lies in the standard unit simplex. -/
def IsSimplexWeight {ι : Type*} [Fintype ι] (lam : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ lam i) ∧ ∑ i : ι, lam i = 1

private lemma isClosed_epigraph_prodLp {f : H → EReal} (hf : LowerSemicontinuous f) :
    IsClosed (WithLp.ofLp ⁻¹' epigraph f : Set (WithLp 2 (H × ℝ))) := by
  have hcl : IsClosed (epigraph f) :=
    (lowerSemicontinuous_iff_isClosed_epigraph.1 hf).preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  exact hcl.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous

private lemma snd_nonpos_of_mem_innerLimitingNormalCone_epigraph
    {f : H → EReal} {p w : WithLp 2 (H × ℝ)}
    (hw : w ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f) p) :
    w.snd ≤ 0 := by
  obtain ⟨p_u, η, hη, _, hη_lim⟩ :=
    mem_limitingNormalCone_iff.1 (mem_innerLimitingNormalCone_iff.1 hw)
  let e₂ : WithLp 2 (H × ℝ) := WithLp.toLp 2 ((0 : H), (1 : ℝ))
  have he₂_norm : ‖e₂‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [e₂]
  have hη_snd : ∀ n : ℕ, η n e₂ ≤ 0 := fun n ↦ by
    obtain ⟨hp_n, hball⟩ := mem_frechetNormalCone_iff_exists_pos.1 (hη n)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_ball⟩ := hball ε hε
    let s : ℝ := δ / 2
    have hs : 0 < s := half_pos hδ
    let q_u : WithLp 2 (H × ℝ) := WithLp.toLp 2 ((p_u n).fst, (p_u n).snd + s)
    have hq_epi : q_u ∈ WithLp.ofLp ⁻¹' epigraph f := by
      change f (p_u n).fst ≤ (((p_u n).snd + s : ℝ) : EReal)
      have hp_f : f (p_u n).fst ≤ ((p_u n).snd : EReal) := hp_n
      exact hp_f.trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hdiff : q_u - p_u n = s • e₂ := by
      apply WithLp.ofLp_injective
      ext <;> simp [q_u, e₂]
    have hnorm : ‖q_u - p_u n‖ = s := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hs.le, he₂_norm, mul_one]
    have hineq := hδ_ball q_u hq_epi (by rw [hnorm]; exact half_lt_self hδ)
    rw [hdiff, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs.le, he₂_norm,
      mul_one] at hineq
    linarith [(mul_le_mul_iff_right₀ hs).1 (by linarith : s * η n e₂ ≤ s * ε)]
  have hlim : Tendsto (fun n ↦ η n e₂) atTop (𝓝 (innerSL ℝ w e₂)) :=
    (ContinuousLinearMap.apply ℝ ℝ e₂).continuous.tendsto _ |>.comp hη_lim
  have hval : innerSL ℝ w e₂ = w.snd := by
    simp [e₂, WithLp.prod_inner_apply]
  rw [hval] at hlim
  exact le_of_tendsto' hlim hη_snd

private lemma epigraphNormal_scaled_limit_mem_horizonSubdiffAtInfinity [FiniteDimensional ℝ H]
    {f : H → EReal} (hbot : ∀ z : H, f z ≠ ⊥)
    {x : ℕ → H} (hx_inf : Tendsto (fun k ↦ ‖x k‖) atTop atTop)
    {p_r : ℕ → ℝ} {η : ℕ → WithLp 2 (H × ℝ)}
    (hη : ∀ k : ℕ, η k ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f)
      (WithLp.toLp 2 (x k, p_r k)))
    {r : ℕ → ℝ} (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    {u : H} (hu1 : Tendsto (fun k ↦ r k • (η k).fst) atTop (𝓝 u))
    (hu2 : Tendsto (fun k ↦ r k * (η k).snd) atTop (𝓝 0)) :
    u ∈ horizonSubdiffAtInfinity f := by
  let E : Set (WithLp 2 (H × ℝ)) := WithLp.ofLp ⁻¹' epigraph f
  have happrox : ∀ k : ℕ, ∃ (q ζ : WithLp 2 (H × ℝ)),
      q ∈ E ∧ ‖q - WithLp.toLp 2 (x k, p_r k)‖ < 1 ∧
      ζ ∈ innerFrechetNormalCone E q ∧
      dist ζ (r k • η k) < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hscaled : r k • η k ∈ innerLimitingNormalCone E (WithLp.toLp 2 (x k, p_r k)) :=
      smul_mem_innerLimitingNormalCone (hr_nonneg k) (hη k)
    obtain ⟨p, ζ, hp_E, hp_lim, hζ_lim, hζ⟩ :=
      mem_innerLimitingNormalCone_iff_exists_seq.1 hscaled
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (tendsto_iff_dist_tendsto_zero.1 hp_lim |>.eventually (Iio_mem_nhds zero_lt_one))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (tendsto_iff_dist_tendsto_zero.1 hζ_lim |>.eventually (Iio_mem_nhds (inv_nat_pos k)))
    let m : ℕ := max N₁ N₂
    exact ⟨p m, ζ m, hp_E m, by simpa [dist_eq_norm] using hN₁ m (le_max_left _ _),
      hζ m, hN₂ m (le_max_right _ _)⟩
  choose q ζ hq_E hq_dist hζ_fre hζ_dist using happrox
  have hq_fin : ∀ k : ℕ, f (q k).fst ≠ ⊥ ∧ f (q k).fst ≠ ⊤ := fun k ↦
    ⟨hbot (q k).fst, fun htop ↦ by
      have h1 : f (q k).fst ≤ ((q k).snd : EReal) := hq_E k
      rw [htop] at h1
      exact not_lt_of_ge h1 (EReal.coe_lt_top _)⟩
  have hζ_lower : ∀ k : ℕ, ζ k ∈ innerLimitingNormalCone E
      (WithLp.toLp 2 ((q k).fst, (f (q k).fst).toReal)) := by
    intro k
    refine innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ ?_
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨by
      change f (q k).fst ≤ ((f (q k).fst).toReal : EReal)
      rw [EReal.coe_toReal (hq_fin k).2 (hq_fin k).1], fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetNormalCone_iff_exists_pos.1 (hζ_fre k)).2 ε hε
    have hq_le : (f (q k).fst).toReal ≤ (q k).snd := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hq_fin k).2 (hq_fin k).1]
      exact hq_E k
    refine ⟨δ, hδ, fun p' hp' hdist ↦ ?_⟩
    let p'' : WithLp 2 (H × ℝ) :=
      WithLp.toLp 2 (p'.fst, p'.snd + ((q k).snd - (f (q k).fst).toReal))
    have hp''_E : p'' ∈ E := by
      change f p'.fst ≤ ((p'.snd + ((q k).snd - (f (q k).fst).toReal) : ℝ) : EReal)
      have h1 : f p'.fst ≤ (p'.snd : EReal) := hp'
      exact h1.trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hdiff_eq : p'' - q k = p' - WithLp.toLp 2 ((q k).fst, (f (q k).fst).toReal) :=
      congrArg (WithLp.toLp 2) (Prod.ext rfl (by
        change p'.snd + ((q k).snd - (f (q k).fst).toReal) - (q k).snd =
          p'.snd - (f (q k).fst).toReal
        ring))
    have h1 := hball p'' hp''_E (by rwa [hdiff_eq])
    rwa [hdiff_eq] at h1
  have hq_fst_dist : ∀ k : ℕ, ‖(q k).fst - x k‖ < 1 := fun k ↦ by
    refine lt_of_le_of_lt ?_ (hq_dist k)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(q k).fst - x k‖ ^ 2 ≤ ‖(q k).fst - x k‖ ^ 2 + ‖(q k).snd - p_r k‖ ^ 2
    linarith [sq_nonneg ‖(q k).snd - p_r k‖]
  have hζ1_dist : ∀ k : ℕ, dist (ζ k).fst (r k • (η k).fst) < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hd := hζ_dist k
    rw [dist_eq_norm] at hd ⊢
    refine lt_of_le_of_lt ?_ hd
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(ζ k - r k • η k).fst‖ ^ 2 ≤ ‖(ζ k - r k • η k).fst‖ ^ 2 + ‖(ζ k - r k • η k).snd‖ ^ 2
    linarith [sq_nonneg ‖(ζ k - r k • η k).snd‖]
  have hζ2_dist : ∀ k : ℕ, dist (ζ k).snd (r k * (η k).snd) < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hd := hζ_dist k
    rw [dist_eq_norm] at hd ⊢
    refine lt_of_le_of_lt ?_ hd
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(ζ k - r k • η k).snd‖ ^ 2 ≤ ‖(ζ k - r k • η k).fst‖ ^ 2 + ‖(ζ k - r k • η k).snd‖ ^ 2
    linarith [sq_nonneg ‖(ζ k - r k • η k).fst‖]
  exact mem_horizonSubdiffAtInfinity_iff.2
    ⟨fun k ↦ (q k).fst, ζ, hq_fin, tendsto_norm_atTop_of_dist_lt_one hx_inf hq_fst_dist,
      hζ_lower, tendsto_of_dist_lt_one_div hζ1_dist hu1, tendsto_of_dist_lt_one_div hζ2_dist hu2⟩

private lemma epigraphNormalSetAtInfinity_finset_sup'_subset [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0)
    {u : H} {s : ℝ}
    (hu : (u, s) ∈ epigraphNormalSetAtInfinity
      (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z))) :
    ∃ (a : ι → H) (t : ι → ℝ), (∀ i : ι, 0 ≤ t i) ∧ ∑ i : ι, t i = -s ∧
      ∑ i : ι, a i = u ∧ ∀ i : ι, a i ∈ infConeAction (t i) (f i) := by
  classical
  have hcont_fst : Continuous (fun p : WithLp 2 (H × ℝ) ↦ p.fst) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous
  have hcont_snd : Continuous (fun p : WithLp 2 (H × ℝ) ↦ p.snd) :=
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).continuous
  let g : H → EReal := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z)
  let E : ι → Set (WithLp 2 (H × ℝ)) := fun i ↦ WithLp.ofLp ⁻¹' epigraph (f i)
  have hE_cl : ∀ i : ι, IsClosed (E i) := fun i ↦ isClosed_epigraph_prodLp (hf i)
  have hE_inter : (WithLp.ofLp ⁻¹' epigraph g : Set (WithLp 2 (H × ℝ))) = ⋂ i : ι, E i := by
    ext p
    simp only [mem_preimage, epigraph_def, mem_ofPred_eq, mem_iInter, E, g, Finset.sup'_le_iff,
      Finset.mem_univ, forall_true_left]
  have hloc_cq : ∃ R > (0 : ℝ), ∀ (x : H) (r : ℝ), R < ‖x‖ →
      (∀ i : ι, WithLp.toLp 2 (x, r) ∈ E i) →
      ∀ η : ι → WithLp 2 (H × ℝ),
        (∀ i : ι, η i ∈ innerLimitingNormalCone (E i) (WithLp.toLp 2 (x, r))) →
        ∑ i : ι, η i = 0 → ∀ i : ι, η i = 0 := by
    by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ (x : H) (r : ℝ), (k : ℝ) + 1 < ‖x‖ ∧
        (∀ i : ι, WithLp.toLp 2 (x, r) ∈ E i) ∧
        ∃ η : ι → WithLp 2 (H × ℝ),
          (∀ i : ι, η i ∈ innerLimitingNormalCone (E i) (WithLp.toLp 2 (x, r))) ∧
          ∑ i : ι, η i = 0 ∧ ∃ i₀ : ι, η i₀ ≠ 0 := by
      intro k
      obtain ⟨x, r, hx, hp, η, hη, hsum, hex0⟩ := hno ((k : ℝ) + 1) (by positivity)
      exact ⟨x, r, hx, hp, η, hη, hsum, hex0⟩
    choose x r hx hp η hη hsum hi₀ using hex
    have hη_snd_zero : ∀ k : ℕ, ∀ i : ι, (η k i).snd = 0 := by
      intro k i
      have hle : ∀ j : ι, (η k j).snd ≤ 0 := fun j ↦
        snd_nonpos_of_mem_innerLimitingNormalCone_epigraph (hη k j)
      have hsum_snd : ∑ j : ι, (η k j).snd = 0 := by
        rw [← prodLp_sum_snd, hsum k]; rfl
      exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hle j).1 hsum_snd i (Finset.mem_univ i)
    let M : ℕ → ℝ := fun k ↦ ∑ i : ι, ‖(η k i).fst‖
    have hM_pos : ∀ k : ℕ, 0 < M k := fun k ↦ by
      obtain ⟨i₀, hi₀_ne⟩ := hi₀ k
      have hfst_ne : (η k i₀).fst ≠ 0 := fun hfst0 ↦ hi₀_ne <|
        congrArg (WithLp.toLp 2) (Prod.ext hfst0 (hη_snd_zero k i₀))
      exact lt_of_lt_of_le (norm_pos_iff.2 hfst_ne)
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (η k i).fst) (Finset.mem_univ i₀))
    let e : ℕ → ι → H := fun k i ↦ (M k)⁻¹ • (η k i).fst
    have he_ball : ∀ k : ℕ, e k ∈ {g : ι → H | ∀ i : ι, g i ∈ Metric.closedBall (0 : H) 1} := by
      intro k i
      rw [mem_closedBall_zero_iff]
      dsimp [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos k).le)]
      have hle : ‖(η k i).fst‖ ≤ M k :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (η k j).fst) (Finset.mem_univ i)
      calc (M k)⁻¹ * ‖(η k i).fst‖ ≤ (M k)⁻¹ * M k :=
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
        rw [← Finset.smul_sum]
        have hfst_sum : ∑ i : ι, (η (φ n) i).fst = 0 := by
          rw [← prodLp_sum_fst, hsum (φ n)]; rfl
        rw [hfst_sum, smul_zero]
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
    have he₀_hor : ∀ i : ι, e₀ i ∈ horizonSubdiffAtInfinity (f i) := fun i ↦
      epigraphNormal_scaled_limit_mem_horizonSubdiffAtInfinity (hbot i)
        ((tendsto_norm_atTop_of_ge fun k ↦ (hx k).le).comp hφ_mono.tendsto_atTop)
        (fun n ↦ hη (φ n) i) (fun n ↦ inv_nonneg.2 (hM_pos (φ n)).le) (he_lim_i i)
        (by simp [hη_snd_zero])
    have hall_zero := hcq e₀ he₀_hor he₀_sum
    simp [hall_zero] at he₀_norm_sum
  obtain ⟨R, _, hR⟩ := hloc_cq
  obtain ⟨x, w, hfin_g, hx_inf, hw, hw1, hw2⟩ := hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hx_inf (R + 1))
  obtain ⟨N_s, hN_s⟩ := eventually_atTop.1
    (tendsto_iff_dist_tendsto_zero.1 hw2 |>.eventually (Iio_mem_nhds zero_lt_one))
  let K₀ : ℕ := max N₀ N_s
  have hsplit : ∀ k : ℕ, ∃ η : ι → WithLp 2 (H × ℝ),
      K₀ ≤ k → (∀ i : ι, η i ∈ innerLimitingNormalCone (E i)
        (WithLp.toLp 2 (x k, (g (x k)).toReal))) ∧ ∑ i : ι, η i = w k := by
    intro k
    by_cases hk : K₀ ≤ k
    · have hk0 : N₀ ≤ k := le_trans (le_max_left _ _) hk
      have hp_mem : ∀ i : ι, WithLp.toLp 2 (x k, (g (x k)).toReal) ∈ E i := fun i ↦ by
        change f i (x k) ≤ ((g (x k)).toReal : EReal)
        rw [EReal.coe_toReal (hfin_g k).2 (hfin_g k).1]
        exact Finset.le_sup' (fun j ↦ f j (x k)) (Finset.mem_univ i)
      have hwk : w k ∈ innerLimitingNormalCone (⋂ i : ι, E i)
          (WithLp.toLp 2 (x k, (g (x k)).toReal)) := by
        rw [← hE_inter]; exact hw k
      obtain ⟨η, hη, hη_sum⟩ := innerLimitingNormalCone_iInter_subset (mem_iInter.2 hp_mem)
        (fun i ↦ ⟨1, zero_lt_one, (hE_cl i).inter Metric.isClosed_closedBall⟩)
        (fun η hη hsum_η i ↦
          hR (x k) (g (x k)).toReal (lt_of_lt_of_le (lt_add_one R) (hN₀ k hk0))
            hp_mem η hη hsum_η i)
        (w k) hwk
      exact ⟨η, fun _ ↦ ⟨hη, hη_sum⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hk⟩
  choose η hη using hsplit
  let M : ℕ → ℝ := fun k ↦ ∑ i : ι, ‖(η k i).fst‖
  have hM_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, ∃ k ≥ N, K₀ ≤ k ∧ M k ≤ B := by
    by_contra hno
    push Not at hno
    have hM_inf : Tendsto M atTop atTop := by
      refine tendsto_atTop.2 fun B ↦ ?_
      obtain ⟨N, hN⟩ := hno (max B 1) (by positivity)
      refine eventually_atTop.2 ⟨max N K₀, fun k hk ↦ ?_⟩
      have h1 := hN k (le_trans (le_max_left _ _) hk) (le_trans (le_max_right _ _) hk)
      linarith [le_max_left B 1]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hM_inf 1)
    let N₂ : ℕ := max K₀ N₁
    have hM_pos : ∀ k : ℕ, 0 < M (N₂ + k) := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₁ (N₂ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    let e : ℕ → ι → H := fun k i ↦ (M (N₂ + k))⁻¹ • (η (N₂ + k) i).fst
    have he_ball : ∀ k : ℕ, e k ∈ {g : ι → H | ∀ i : ι, g i ∈ Metric.closedBall (0 : H) 1} := by
      intro k i
      rw [mem_closedBall_zero_iff]
      dsimp [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos k).le)]
      have hle : ‖(η (N₂ + k) i).fst‖ ≤ M (N₂ + k) :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (η (N₂ + k) j).fst) (Finset.mem_univ i)
      calc (M (N₂ + k))⁻¹ * ‖(η (N₂ + k) i).fst‖ ≤ (M (N₂ + k))⁻¹ * M (N₂ + k) :=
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
      have heq : (fun k ↦ ∑ i : ι, e (φ k) i) = fun k ↦ (M (ρ k))⁻¹ • (w (ρ k)).fst :=
        funext fun k ↦ by
          dsimp [e, ρ]
          rw [← Finset.smul_sum, ← prodLp_sum_fst,
            (hη (N₂ + φ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).2]
      have hinv0 : Tendsto (fun k ↦ (M (ρ k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hM_inf.comp hρ_mono.tendsto_atTop)
      have hw0 : Tendsto (fun k ↦ (M (ρ k))⁻¹ • (w (ρ k)).fst) atTop (𝓝 0) := by
        simpa using hinv0.smul (hw1.comp hρ_mono.tendsto_atTop)
      rw [heq] at hlim_sum
      exact tendsto_nhds_unique hlim_sum hw0
    have he₀_norm_sum : ∑ i : ι, ‖e₀ i‖ = 1 := by
      have hlim_norm : Tendsto (fun k ↦ ∑ i : ι, ‖e (φ k) i‖) atTop (𝓝 (∑ i : ι, ‖e₀ i‖)) :=
        tendsto_finset_sum' Finset.univ fun i _ ↦ (he_lim_i i).norm
      have hone : (fun k ↦ ∑ i : ι, ‖e (φ k) i‖) = fun _ ↦ 1 := funext fun k ↦ by
        dsimp [e]
        simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM_pos (φ k)).le)]
        rw [← Finset.mul_sum, inv_mul_cancel₀ (hM_pos (φ k)).ne']
      rw [hone] at hlim_norm
      exact tendsto_nhds_unique hlim_norm tendsto_const_nhds
    have hsnd_zero : ∀ i : ι,
        Tendsto (fun k ↦ (M (ρ k))⁻¹ * (η (ρ k) i).snd) atTop (𝓝 0) := by
      intro i
      have hle_k : ∀ k : ℕ, |(η (ρ k) i).snd| ≤ |(w (ρ k)).snd| := fun k ↦ by
        have hge : K₀ ≤ ρ k := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
        have hnonpos : ∀ j : ι, (η (ρ k) j).snd ≤ 0 := fun j ↦
          snd_nonpos_of_mem_innerLimitingNormalCone_epigraph ((hη (ρ k) hge).1 j)
        have hsum_snd : ∑ j : ι, (η (ρ k) j).snd = (w (ρ k)).snd := by
          rw [← prodLp_sum_snd, (hη (ρ k) hge).2]
        have h1 : (w (ρ k)).snd ≤ (η (ρ k) i).snd := by
          rw [← hsum_snd, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hsum_er : ∑ j ∈ Finset.univ.erase i, (η (ρ k) j).snd ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ hnonpos j
          linarith
        rw [abs_of_nonpos (hnonpos i)]
        linarith [neg_le_abs (w (ρ k)).snd]
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa using ((tendsto_inv_atTop_zero.comp (hM_inf.comp hρ_mono.tendsto_atTop)).mul
          (hw2.comp hρ_mono.tendsto_atTop).abs))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (hM_pos (φ k)))]
      exact mul_le_mul_of_nonneg_left (hle_k k) (inv_nonneg.2 (hM_pos (φ k)).le)
    have he₀_hor : ∀ i : ι, e₀ i ∈ horizonSubdiffAtInfinity (f i) := fun i ↦
      epigraphNormal_scaled_limit_mem_horizonSubdiffAtInfinity (hbot i)
        (hx_inf.comp hρ_mono.tendsto_atTop)
        (fun k ↦ (hη (ρ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).1 i)
        (fun k ↦ inv_nonneg.2 (hM_pos (φ k)).le) (he_lim_i i) (hsnd_zero i)
    have hall_zero := hcq e₀ he₀_hor he₀_sum
    simp [hall_zero] at he₀_norm_sum
  obtain ⟨B, _, hB⟩ := hM_bdd
  obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extract_subseq_of_frequently hB
  let B' : ℝ := B + (|s| + 1)
  have hη_ball : ∀ n : ℕ,
      η (ψ n) ∈ {g : ι → WithLp 2 (H × ℝ) | ∀ i : ι, g i ∈ Metric.closedBall 0 B'} := by
    intro n i
    rw [mem_closedBall_zero_iff]
    have hge := (hψ_prop n).1
    have hnonpos : ∀ j : ι, (η (ψ n) j).snd ≤ 0 := fun j ↦
      snd_nonpos_of_mem_innerLimitingNormalCone_epigraph ((hη (ψ n) hge).1 j)
    have hsum_snd : ∑ j : ι, (η (ψ n) j).snd = (w (ψ n)).snd := by
      rw [← prodLp_sum_snd, (hη (ψ n) hge).2]
    have hws_bound : |(w (ψ n)).snd| ≤ |s| + 1 := by
      have h1 : dist (w (ψ n)).snd s < 1 := hN_s (ψ n) (le_trans (le_max_right _ _) hge)
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub (w (ψ n)).snd s
      linarith
    have hsnd_le : |(η (ψ n) i).snd| ≤ |s| + 1 := by
      rw [abs_of_nonpos (hnonpos i)]
      have h1 : (w (ψ n)).snd ≤ (η (ψ n) i).snd := by
        rw [← hsum_snd, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, (η (ψ n) j).snd ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ hnonpos j
        linarith
      linarith [neg_le_abs (w (ψ n)).snd]
    have hfst_le : ‖(η (ψ n) i).fst‖ ≤ B :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (η (ψ n) j).fst)
        (Finset.mem_univ i)).trans (hψ_prop n).2
    have htri : ‖η (ψ n) i‖ ≤ ‖(η (ψ n) i).fst‖ + |(η (ψ n) i).snd| := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(η (ψ n) i).fst‖ ^ 2 + ‖(η (ψ n) i).snd‖ ^ 2 ≤
        (‖(η (ψ n) i).fst‖ + |(η (ψ n) i).snd|) ^ 2
      have hsq : ‖(η (ψ n) i).snd‖ ^ 2 = |(η (ψ n) i).snd| ^ 2 := by
        rw [Real.norm_eq_abs]
      rw [hsq]
      nlinarith [norm_nonneg (η (ψ n) i).fst, abs_nonneg (η (ψ n) i).snd]
    dsimp [B']
    linarith
  obtain ⟨η₀, _, φ, hφ_mono, hη_lim⟩ :=
    (isCompact_pi_infinite fun _ : ι ↦
      isCompact_closedBall (0 : WithLp 2 (H × ℝ)) B').tendsto_subseq hη_ball
  let ρ : ℕ → ℕ := ψ ∘ φ
  have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
  have hη_lim_i : ∀ i : ι, Tendsto (fun n ↦ η (ρ n) i) atTop (𝓝 (η₀ i)) := fun i ↦
    ((continuous_apply i).tendsto η₀).comp hη_lim
  let a : ι → H := fun i ↦ (η₀ i).fst
  let t : ι → ℝ := fun i ↦ -(η₀ i).snd
  have ht_nonneg : ∀ i : ι, 0 ≤ t i := fun i ↦ by
    have hnonpos : ∀ n : ℕ, (η (ρ n) i).snd ≤ 0 := fun n ↦
      snd_nonpos_of_mem_innerLimitingNormalCone_epigraph ((hη (ρ n) (hψ_prop (φ n)).1).1 i)
    have hlim : Tendsto (fun n ↦ (η (ρ n) i).snd) atTop (𝓝 (η₀ i).snd) :=
      (hcont_snd.tendsto _).comp (hη_lim_i i)
    have hle0 := le_of_tendsto' hlim hnonpos
    dsimp [t]; linarith
  have ht_sum : ∑ i : ι, t i = -s := by
    have hlim : Tendsto (fun n ↦ ∑ i : ι, (η (ρ n) i).snd) atTop (𝓝 (∑ i : ι, (η₀ i).snd)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ (hcont_snd.tendsto _).comp (hη_lim_i i)
    have heq : (fun n ↦ ∑ i : ι, (η (ρ n) i).snd) = fun n ↦ (w (ρ n)).snd := funext fun n ↦ by
      rw [← prodLp_sum_snd, (hη (ρ n) (hψ_prop (φ n)).1).2]
    rw [heq] at hlim
    have hsum_eq : ∑ i : ι, (η₀ i).snd = s :=
      tendsto_nhds_unique hlim (hw2.comp hρ_mono.tendsto_atTop)
    dsimp [t]
    rw [Finset.sum_neg_distrib, hsum_eq]
  have ha_sum : ∑ i : ι, a i = u := by
    have hlim : Tendsto (fun n ↦ ∑ i : ι, (η (ρ n) i).fst) atTop (𝓝 (∑ i : ι, (η₀ i).fst)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ (hcont_fst.tendsto _).comp (hη_lim_i i)
    have heq : (fun n ↦ ∑ i : ι, (η (ρ n) i).fst) = fun n ↦ (w (ρ n)).fst := funext fun n ↦ by
      rw [← prodLp_sum_fst, (hη (ρ n) (hψ_prop (φ n)).1).2]
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim (hw1.comp hρ_mono.tendsto_atTop)
  refine ⟨a, t, ht_nonneg, ht_sum, ha_sum, fun i ↦ ?_⟩
  dsimp [infConeAction]
  split_ifs with hti
  · have happrox : ∀ n : ℕ, ∃ (q ζ : WithLp 2 (H × ℝ)),
        q ∈ E i ∧ ‖q - WithLp.toLp 2 (x (ρ n), (g (x (ρ n))).toReal)‖ < 1 ∧
        ζ ∈ innerFrechetNormalCone (E i) q ∧
        dist ζ (η (ρ n) i) < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨p, ζ, hp_E, hp_lim, hζ_lim, hζ⟩ :=
        mem_innerLimitingNormalCone_iff_exists_seq.1 ((hη (ρ n) (hψ_prop (φ n)).1).1 i)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hp_lim |>.eventually (Iio_mem_nhds zero_lt_one))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hζ_lim |>.eventually (Iio_mem_nhds (inv_nat_pos n)))
      let m : ℕ := max N₁ N₂
      exact ⟨p m, ζ m, hp_E m, by simpa [dist_eq_norm] using hN₁ m (le_max_left _ _),
        hζ m, hN₂ m (le_max_right _ _)⟩
    choose q ζ hq_E hq_dist hζ_fre hζ_dist using happrox
    have hq_fin : ∀ n : ℕ, f i (q n).fst ≠ ⊥ ∧ f i (q n).fst ≠ ⊤ := fun n ↦
      ⟨hbot i (q n).fst, fun htop ↦ by
        have h1 : f i (q n).fst ≤ ((q n).snd : EReal) := hq_E n
        rw [htop] at h1
        exact not_lt_of_ge h1 (EReal.coe_lt_top _)⟩
    have hζ1_lim : Tendsto (fun n ↦ (ζ n).fst) atTop (𝓝 (a i)) := by
      refine tendsto_of_dist_lt_one_div (fun n ↦ ?_)
        ((hcont_fst.tendsto _).comp (hη_lim_i i))
      have h1 := hζ_dist n
      rw [dist_eq_norm] at h1 ⊢
      refine lt_of_le_of_lt ?_ h1
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(ζ n - η (ρ n) i).fst‖ ^ 2 ≤
        ‖(ζ n - η (ρ n) i).fst‖ ^ 2 + ‖(ζ n - η (ρ n) i).snd‖ ^ 2
      linarith [sq_nonneg ‖(ζ n - η (ρ n) i).snd‖]
    have hζ2_lim : Tendsto (fun n ↦ (ζ n).snd) atTop (𝓝 (-t i)) := by
      have heq_neg : -t i = (η₀ i).snd := by dsimp [t]; ring
      rw [heq_neg]
      refine tendsto_of_dist_lt_one_div (fun n ↦ ?_)
        ((hcont_snd.tendsto _).comp (hη_lim_i i))
      have h1 := hζ_dist n
      rw [dist_eq_norm] at h1 ⊢
      refine lt_of_le_of_lt ?_ h1
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(ζ n - η (ρ n) i).snd‖ ^ 2 ≤
        ‖(ζ n - η (ρ n) i).fst‖ ^ 2 + ‖(ζ n - η (ρ n) i).snd‖ ^ 2
      linarith [sq_nonneg ‖(ζ n - η (ρ n) i).fst‖]
    obtain ⟨N_neg, hN_neg⟩ := eventually_atTop.1
      (hζ2_lim.eventually (Iio_mem_nhds (neg_lt_zero.2 hti)))
    let ψ' : ℕ → ℕ := fun n ↦ N_neg + n
    have hψ'_mono : StrictMono ψ' := fun j k hjk ↦ Nat.add_lt_add_left hjk N_neg
    have hζ_neg : ∀ n : ℕ, (ζ (ψ' n)).snd < 0 := fun n ↦ hN_neg (ψ' n) (Nat.le_add_right _ _)
    have hq_on_graph : ∀ n : ℕ, (q (ψ' n)).snd = (f i (q (ψ' n)).fst).toReal := by
      intro n
      have hle : (f i (q (ψ' n)).fst).toReal ≤ (q (ψ' n)).snd := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hq_fin (ψ' n)).2 (hq_fin (ψ' n)).1]
        exact hq_E (ψ' n)
      refine le_antisymm ?_ hle
      by_contra hgt
      push Not at hgt
      obtain ⟨_, hball⟩ := mem_innerFrechetNormalCone_iff_exists_pos.1 (hζ_fre (ψ' n))
      obtain ⟨δ, hδ, hδ_ball⟩ := hball ((-(ζ (ψ' n)).snd) / 2) (by linarith [hζ_neg n])
      let δ' : ℝ := min ((q (ψ' n)).snd - (f i (q (ψ' n)).fst).toReal) (δ / 2)
      have hδ' : 0 < δ' := lt_min (sub_pos.2 hgt) (half_pos hδ)
      let q' : WithLp 2 (H × ℝ) := WithLp.toLp 2 ((q (ψ' n)).fst, (q (ψ' n)).snd - δ')
      have hq'_E : q' ∈ E i := by
        change f i (q (ψ' n)).fst ≤ (((q (ψ' n)).snd - δ' : ℝ) : EReal)
        rw [← EReal.coe_toReal (hq_fin (ψ' n)).2 (hq_fin (ψ' n)).1, EReal.coe_le_coe_iff]
        linarith [min_le_left ((q (ψ' n)).snd - (f i (q (ψ' n)).fst).toReal) (δ / 2)]
      have hq'_norm : ‖q' - q (ψ' n)‖ = δ' := by
        have heq : q' - q (ψ' n) = WithLp.toLp 2 ((0 : H), -δ') :=
          congrArg (WithLp.toLp 2) (Prod.ext (sub_self _) (sub_sub_cancel_left _ _))
        rw [heq]
        refine (sq_eq_sq₀ (norm_nonneg _) hδ'.le).1 ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [Real.norm_of_nonneg hδ'.le]
      have hineq := hδ_ball q' hq'_E
        (hq'_norm.symm ▸ lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
      have hinner : ⟪ζ (ψ' n), q' - q (ψ' n)⟫_ℝ = (-(ζ (ψ' n)).snd) * δ' := by
        rw [WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, RCLike.inner_apply, conj_trivial]
        change ⟪(ζ (ψ' n)).fst, (q (ψ' n)).fst - (q (ψ' n)).fst⟫_ℝ +
          ((q (ψ' n)).snd - δ' - (q (ψ' n)).snd) * (ζ (ψ' n)).snd = (-(ζ (ψ' n)).snd) * δ'
        simp; ring
      rw [hinner, hq'_norm] at hineq
      have hmul : δ' * -(ζ (ψ' n)).snd ≤ δ' * (-(ζ (ψ' n)).snd / 2) := by linarith
      have hle_neg : -(ζ (ψ' n)).snd ≤ -(ζ (ψ' n)).snd / 2 := le_of_mul_le_mul_left hmul hδ'
      linarith [hζ_neg n]
    have hq_fst_dist : ∀ n : ℕ, ‖(q n).fst - x (ρ n)‖ < 1 := fun n ↦ by
      refine lt_of_le_of_lt ?_ (hq_dist n)
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(q n).fst - x (ρ n)‖ ^ 2 ≤
        ‖(q n).fst - x (ρ n)‖ ^ 2 + ‖(q n).snd - (g (x (ρ n))).toReal‖ ^ 2
      linarith [sq_nonneg ‖(q n).snd - (g (x (ρ n))).toReal‖]
    have hlim_mem : (t i)⁻¹ • a i ∈ limitingSubdiffAtInfinity (f i) := by
      refine ⟨fun n ↦ (q (ψ' n)).fst, fun n ↦ (t i)⁻¹ • ζ (ψ' n),
        fun n ↦ hq_fin (ψ' n),
        (tendsto_norm_atTop_of_dist_lt_one (hx_inf.comp hρ_mono.tendsto_atTop) hq_fst_dist).comp
          hψ'_mono.tendsto_atTop,
        fun n ↦ ?_,
        (tendsto_const_nhds (x := (t i)⁻¹)).smul (hζ1_lim.comp hψ'_mono.tendsto_atTop), ?_⟩
      · rw [← hq_on_graph n]
        exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
          (smul_mem_innerFrechetNormalCone (inv_nonneg.2 hti.le) (hζ_fre (ψ' n)))
      · have h1 : Tendsto (fun n ↦ (t i)⁻¹ * (ζ (ψ' n)).snd) atTop (𝓝 ((t i)⁻¹ * (-t i))) :=
          (tendsto_const_nhds (x := (t i)⁻¹)).mul (hζ2_lim.comp hψ'_mono.tendsto_atTop)
        have hval : (t i)⁻¹ * (-t i) = -1 := by rw [mul_neg, inv_mul_cancel₀ hti.ne']
        rwa [hval] at h1
    exact ⟨(t i)⁻¹ • a i, hlim_mem, by dsimp; rw [smul_smul, mul_inv_cancel₀ hti.ne', one_smul]⟩
  · have hti0 : t i = 0 := le_antisymm (not_lt.1 hti) (ht_nonneg i)
    have hη_snd0 : Tendsto (fun n ↦ (η (ρ n) i).snd) atTop (𝓝 0) := by
      have heq0 : (0 : ℝ) = (η₀ i).snd := by
        have h1 : t i = 0 := hti0
        dsimp [t] at h1
        linarith
      rw [heq0]
      exact (hcont_snd.tendsto _).comp (hη_lim_i i)
    have hη_fst_lim : Tendsto (fun n ↦ (η (ρ n) i).fst) atTop (𝓝 (a i)) :=
      (hcont_fst.tendsto _).comp (hη_lim_i i)
    exact epigraphNormal_scaled_limit_mem_horizonSubdiffAtInfinity (hbot i)
      (hx_inf.comp hρ_mono.tendsto_atTop)
      (fun n ↦ (hη (ρ n) (hψ_prop (φ n)).1).1 i) (fun _ ↦ zero_le_one)
      (by simpa using hη_fst_lim)
      (by simpa using hη_snd0)

/-- **Pointwise maximum rule for `limitingSubdiffAtInfinity`** in finite dimensions:
`limitingSubdiffAtInfinity (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z))`
is contained in `⋃_{λ ∈ Δ} ∑ i, λ_i ∘ ∂f_i(∞)`. -/
theorem limitingSubdiffAtInfinity_finset_sup'_subset [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0) :
    limitingSubdiffAtInfinity (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z)) ⊆
      {u | ∃ lam : ι → ℝ, IsSimplexWeight lam ∧ u ∈ ∑ i : ι, infConeAction (lam i) (f i)} := by
  intro u hu
  obtain ⟨a, lam, hnonneg, hsum_lam, hsum_a, ha⟩ :=
    epigraphNormalSetAtInfinity_finset_sup'_subset hf hbot hcq hu
  refine ⟨lam, ⟨hnonneg, by simpa using hsum_lam⟩, ?_⟩
  rw [← hsum_a]
  exact (mem_finset_sum_iff Finset.univ _ _).2 ⟨a, fun i _ ↦ ha i, rfl⟩

/-- **Pointwise maximum rule for `horizonSubdiffAtInfinity`** in finite dimensions:
`horizonSubdiffAtInfinity (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z)) ⊆
∑ i, horizonSubdiffAtInfinity (f i)`. -/
theorem horizonSubdiffAtInfinity_finset_sup'_subset [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → H → EReal} (hf : ∀ i : ι, LowerSemicontinuous (f i))
    (hbot : ∀ (i : ι) (z : H), f i z ≠ ⊥)
    (hcq : ∀ u : ι → H, (∀ i : ι, u i ∈ horizonSubdiffAtInfinity (f i)) →
      ∑ i : ι, u i = 0 → ∀ i : ι, u i = 0) :
    horizonSubdiffAtInfinity (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i z)) ⊆
      ∑ i : ι, horizonSubdiffAtInfinity (f i) := by
  intro u hu
  obtain ⟨a, t, hnonneg, hsum_t, hsum_a, ha⟩ :=
    epigraphNormalSetAtInfinity_finset_sup'_subset hf hbot hcq hu
  have ht0 : ∀ i : ι, t i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).1 (by simpa using hsum_t)
      i (Finset.mem_univ i)
  rw [← hsum_a]
  refine (mem_finset_sum_iff Finset.univ _ _).2 ⟨a, fun i _ ↦ ?_, rfl⟩
  have h1 := ha i
  simpa [infConeAction, ht0 i] using h1

/-- **Pointwise minimum rule for `limitingSubdiffAtInfinity`**: for any finite nonempty family
`f : ι → H → EReal`,
`limitingSubdiffAtInfinity (fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i z)) ⊆
⋃ i : ι, limitingSubdiffAtInfinity (f i)`. -/
theorem limitingSubdiffAtInfinity_finset_inf'_subset [CompleteSpace H]
    {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → H → EReal} :
    limitingSubdiffAtInfinity (fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i z)) ⊆
      ⋃ i : ι, limitingSubdiffAtInfinity (f i) := by
  let g : H → EReal := fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i z)
  intro u hu
  obtain ⟨x, d, hd, hx_inf, hd_lim⟩ :=
    mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff.1 hu
  have hactive : ∀ k : ℕ, ∃ i : ι, f i (x k) = g (x k) := fun k ↦ by
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ f i (x k)) Finset.univ_nonempty
    refine ⟨i, le_antisymm ?_ (Finset.inf'_le (fun j ↦ f j (x k)) (Finset.mem_univ i))⟩
    exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ hi j (Finset.mem_univ j)
  choose idx hidx using hactive
  obtain ⟨i₀, hi₀_freq⟩ := exists_infinite_fiber_fin idx
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := extract_subseq_of_frequently hi₀_freq
  refine mem_iUnion.2 ⟨i₀, mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff.2
    ⟨x ∘ φ, d ∘ φ, fun n ↦ ?_, hx_inf.comp hφ_mono.tendsto_atTop,
      hd_lim.comp hφ_mono.tendsto_atTop⟩⟩
  have hfre_g := hd (φ n)
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hfre_g ⊢
  have heq_n : f i₀ (x (φ n)) = g (x (φ n)) :=
    (congrArg (fun i ↦ f i (x (φ n))) (hφ_eq n)).symm.trans (hidx (φ n))
  refine ⟨heq_n ▸ hfre_g.1, heq_n ▸ hfre_g.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hfre_g.2.2 ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  dsimp only [Function.comp_apply] at hy ⊢
  have h1 := hball y hy
  have htoReal : (f i₀ (x (φ n))).toReal = (g (x (φ n))).toReal := by rw [heq_n]
  rw [htoReal]
  exact h1.trans (Finset.inf'_le (fun j ↦ f j y) (Finset.mem_univ i₀))

end SupInfRulesAtInfinity

/-! ### Distance Normal-Cone Inclusion and Necessary Optimality at Infinity -/

section OptimalityAtInfinity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Distance normal-cone estimate at infinity**: for every nonempty closed subset `S : Set H`
in finite dimensions, `normalConeAtInfinity S ⊆ ℝ₊ · limitingSubdiffAtInfinity (infDist · S)`. -/
theorem normalConeAtInfinity_subset_nonneg_smul_limitingSubdiffAtInfinity_infDist
    {S : Set H} (hS_ne : S.Nonempty) :
    normalConeAtInfinity S ⊆
      {u | ∃ t ≥ (0 : ℝ), ∃ d ∈ limitingSubdiffAtInfinity (fun x ↦ (Metric.infDist x S : EReal)),
        u = t • d} := by
  by_cases hnt : Nontrivial H
  · have hdist_lip : IsLipschitzAtInfinity (fun x ↦ Metric.infDist x S) :=
      ⟨1, zero_lt_one, 1, zero_lt_one, fun x x' _ _ ↦ by
        rw [one_mul, ← Real.dist_eq]
        exact abs_sub_le_iff.2
          ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := x') (s := S),
            dist_comm x x', dist_eq_norm x x'],
           by linarith [Metric.infDist_le_infDist_add_dist (x := x') (y := x) (s := S),
            dist_comm x' x, dist_eq_norm x x']⟩⟩
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      obtain ⟨d, hd⟩ := nonempty_limitingSubdiffAtInfinity_coe_of_isLipschitzAtInfinity hdist_lip
      exact ⟨0, le_rfl, d, hd, (zero_smul ℝ d).symm⟩
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      obtain ⟨x, w, hxS, hx_inf, hw, hw_lim⟩ := hu
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (tendsto_iff_dist_tendsto_zero.1 hw_lim.norm |>.eventually (Iio_mem_nhds (half_pos hu_pos)))
      let ρ : ℕ → ℕ := fun k ↦ N + k
      have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left hij N
      have hw_pos : ∀ k : ℕ, 0 < ‖w (ρ k)‖ := fun k ↦ by
        have h1 := hN (ρ k) (Nat.le_add_right _ _)
        rw [Real.dist_eq] at h1
        have h2 := (abs_lt.1 h1).1
        linarith
      let d : ℕ → H := fun k ↦ ‖w (ρ k)‖⁻¹ • w (ρ k)
      have hd_mem : ∀ k : ℕ, d k ∈
          innerFrechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) (x (ρ k)) := fun k ↦ by
        rw [innerFrechetSubdiff_infDist_eq_innerFrechetNormalCone_inter_closedBall hS_ne
          (hxS (ρ k))]
        refine ⟨smul_mem_innerFrechetNormalCone (inv_nonneg.2 (hw_pos k).le) (hw (ρ k)), ?_⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hw_pos k).le),
          inv_mul_cancel₀ (hw_pos k).ne']
      have hd_lim : Tendsto d atTop (𝓝 (‖u‖⁻¹ • u)) :=
        ((hw_lim.comp hρ_mono.tendsto_atTop).norm.inv₀ hu_pos.ne').smul
          (hw_lim.comp hρ_mono.tendsto_atTop)
      refine ⟨‖u‖, norm_nonneg u, ‖u‖⁻¹ • u,
        mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff.2
          ⟨x ∘ ρ, d, hd_mem, hx_inf.comp hρ_mono.tendsto_atTop, hd_lim⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hbdd : Bornology.IsBounded S :=
      isBounded_iff_forall_norm_le.2 ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
    rw [normalConeAtInfinity_eq_empty_of_isBounded hbdd]
    exact empty_subset _

/-- **Necessary optimality condition at infinity** (Kim–Nguyen–Pham Thm. 6.1):
if `f : H → EReal` (`f z ≠ ⊥`) is lower semicontinuous, bounded below on a closed set `S` with
`dom f ∩ S` unbounded, does not attain its infimum on `S`, and satisfies
`(-horizonSubdiffAtInfinity f) ∩ normalConeAtInfinity S ⊆ {0}`, then
`(0 : H) ∈ limitingSubdiffAtInfinity f + normalConeAtInfinity S`. -/
theorem zero_mem_limitingSubdiffAtInfinity_add_normalConeAtInfinity_of_not_attain_inf
    {f : H → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ z : H, f z ≠ ⊥)
    {S : Set H} (hS_cl : IsClosed S)
    (hdom : ¬ Bornology.IsBounded ({x ∈ S | f x ≠ ⊤}))
    (hbdd : ∃ m : ℝ, ∀ x ∈ S, (m : EReal) ≤ f x)
    (hno_min : ∀ x ∈ S, ¬ IsMinOn f S x)
    (hcq : (-horizonSubdiffAtInfinity f) ∩ normalConeAtInfinity S ⊆ {0}) :
    (0 : H) ∈ limitingSubdiffAtInfinity f + normalConeAtInfinity S := by
  obtain ⟨m, hm⟩ := hbdd
  have hdom_ne : ({x ∈ S | f x ≠ ⊤}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hdom (hemp ▸ Bornology.isBounded_empty)
  let φ : H → EReal := fun z ↦ f z + charIndicator S z
  have hφ_lsc : LowerSemicontinuous φ :=
    lsc_add_ereal hf (isClosed_lowerSemicontinuous_charIndicator hS_cl)
      hbot (charIndicator_ne_bot S)
  have hφ_bot : ∀ z : H, φ z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hbot z, charIndicator_ne_bot S z⟩
  have hφ_bdd : ∀ z : H, (m : EReal) ≤ φ z := fun z ↦ by
    dsimp [φ]
    by_cases hz : z ∈ S
    · rw [charIndicator_of_mem hz, add_zero]; exact hm z hz
    · rw [charIndicator_of_notMem hz, EReal.add_top_of_ne_bot (hbot z)]; exact le_top
  let A : Set ℝ := {r : ℝ | ∃ x ∈ S, f x = (r : EReal)}
  have hA_ne : A.Nonempty := by
    obtain ⟨x₀, hx₀S, hx₀_top⟩ := hdom_ne
    exact ⟨(f x₀).toReal, x₀, hx₀S, (EReal.coe_toReal hx₀_top (hbot x₀)).symm⟩
  have hA_bdd : BddBelow A := ⟨m, by
    rintro r ⟨x, hxS, hfx⟩
    have h1 := hm x hxS
    rw [hfx, EReal.coe_le_coe_iff] at h1
    exact h1⟩
  let α : ℝ := sInf A
  have hα_le : ∀ x ∈ S, (α : EReal) ≤ f x := fun x hxS ↦ by
    by_cases htop : f x = ⊤
    · rw [htop]; exact le_top
    · rw [← EReal.coe_toReal htop (hbot x), EReal.coe_le_coe_iff]
      exact csInf_le hA_bdd ⟨x, hxS, (EReal.coe_toReal htop (hbot x)).symm⟩
  have hex_ekeland : ∀ k : ℕ, ∃ y ∈ S, f y ≠ ⊤ ∧
      f y ≤ ((α + 1 / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) ∧
      ∀ z : H, φ y ≤ φ z + (((1 / ((k : ℝ) + 1)) * dist z y : ℝ) : EReal) := by
    intro k
    have hpos2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) ^ 2 := by positivity
    obtain ⟨r₀, ⟨x₀, hx₀S, hfx₀⟩, hr₀_lt⟩ :=
      exists_lt_of_csInf_lt hA_ne (lt_add_of_pos_right α hpos2)
    have hφx₀ : φ x₀ ≠ ⊤ := by
      dsimp [φ]; rw [charIndicator_of_mem hx₀S, add_zero, hfx₀]; exact EReal.coe_ne_top r₀
    obtain ⟨y, hφy_top, hφy_le, hφy_min⟩ :=
      exists_ereal_add_mul_dist_le_and_lt_add_mul_dist hφ_lsc hφ_bot hφ_bdd (inv_nat_pos k) hφx₀
    have hyS : y ∈ S := by
      by_contra hnot
      have htop : φ y = ⊤ := by
        dsimp [φ]; rw [charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hbot y)]
      exact hφy_top htop
    have hfy_top : f y ≠ ⊤ := by
      have h1 := hφy_top
      dsimp [φ] at h1
      rwa [charIndicator_of_mem hyS, add_zero] at h1
    have hfy_le : f y ≤ ((α + 1 / ((k : ℝ) + 1) ^ 2 : ℝ) : EReal) := by
      have h1 : φ y ≤ φ x₀ :=
        le_trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))) hφy_le
      dsimp [φ] at h1
      rw [charIndicator_of_mem hyS, add_zero, charIndicator_of_mem hx₀S, add_zero, hfx₀] at h1
      exact h1.trans (EReal.coe_le_coe_iff.2 hr₀_lt.le)
    refine ⟨y, hyS, hfy_top, hfy_le, fun z ↦ ?_⟩
    by_cases hzy : z = y
    · subst hzy; simp
    · exact (hφy_min z hzy).le
  choose y hyS hfy_top hfy_le hy_min using hex_ekeland
  have hy_inf : Tendsto (fun k ↦ ‖y k‖) atTop atTop := by
    refine tendsto_atTop.2 fun B ↦ ?_
    by_contra hnot_ev
    rw [not_eventually] at hnot_ev
    have hfreq : ∀ N : ℕ, ∃ k ≥ N, y k ∈ S ∩ Metric.closedBall (0 : H) (max B 0) := by
      intro N
      obtain ⟨k, hkN, hk_lt⟩ := (Filter.frequently_atTop.1 hnot_ev) N
      rw [not_le] at hk_lt
      refine ⟨k, hkN, hyS k, ?_⟩
      rw [mem_closedBall_zero_iff]
      exact le_trans hk_lt.le (le_max_left B 0)
    obtain ⟨ψ, hψ_mono, hψ_mem⟩ := extract_subseq_of_frequently hfreq
    have hcomp : IsCompact (S ∩ Metric.closedBall (0 : H) (max B 0)) :=
      (isCompact_closedBall (0 : H) (max B 0)).inter_left hS_cl
    obtain ⟨xBar, hxBar_mem, φ_sub, hφ_mono, hx_lim⟩ := hcomp.tendsto_subseq hψ_mem
    let ρ : ℕ → ℕ := ψ ∘ φ_sub
    have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
    have hx_lim' : Tendsto (fun n ↦ y (ρ n)) atTop (𝓝 xBar) := hx_lim
    have hfxBar_le : f xBar ≤ (α : EReal) := by
      have hle_eps : ∀ ε : ℝ, 0 < ε → f xBar ≤ ((α + ε : ℝ) : EReal) := by
        intro ε hε
        by_contra hlt
        push Not at hlt
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx_lim' (hf xBar ((α + ε : ℝ) : EReal) hlt))
        have hsq_lim : Tendsto (fun n ↦ (1 : ℝ) / ((ρ n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
            simpa [sq] using tendsto_inv_nat.mul tendsto_inv_nat
          exact h1.comp hρ_mono.tendsto_atTop
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hsq_lim.eventually (Iio_mem_nhds hε))
        let n : ℕ := max N₁ N₂
        have h1 : ((α + ε : ℝ) : EReal) < f (y (ρ n)) := hN₁ n (le_max_left _ _)
        have h2 := hfy_le (ρ n)
        have h3 : α + ε < α + 1 / ((ρ n : ℝ) + 1) ^ 2 :=
          EReal.coe_lt_coe_iff.1 (lt_of_lt_of_le h1 h2)
        linarith [hN₂ n (le_max_right _ _)]
      cases hfx : f xBar with
      | bot => exact bot_le
      | top =>
        have h1 := hle_eps 1 zero_lt_one
        rw [hfx] at h1
        exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1 := hle_eps ε hε
        rw [hfx, EReal.coe_le_coe_iff] at h1
        exact h1
    exact hno_min xBar hxBar_mem.1 fun z hzS ↦ hfxBar_le.trans (hα_le z hzS)
  have hcq_ind : ∀ u : Bool → H,
      (∀ b : Bool, u b ∈ horizonSubdiffAtInfinity (bif b then f else charIndicator S)) →
      ∑ b : Bool, u b = 0 → ∀ b : Bool, u b = 0 := by
    intro u hu hsum b
    rw [Fintype.sum_bool] at hsum
    have hu_true : u true ∈ horizonSubdiffAtInfinity f := hu true
    have hu_false : u false ∈ normalConeAtInfinity S := by
      have h1 := hu false
      simpa using h1
    have hu1 : u true = -u false := eq_neg_of_add_eq_zero_left hsum
    have hfalse0 : u false = 0 := by
      have hmem : u false ∈ (-horizonSubdiffAtInfinity f) ∩ normalConeAtInfinity S :=
        ⟨by rw [Set.mem_neg, ← hu1]; exact hu_true, hu_false⟩
      exact hcq hmem
    cases b
    · exact hfalse0
    · rw [hu1, hfalse0, neg_zero]
  obtain ⟨R, _, hR⟩ := exists_norm_gt_local_singular_qualification
    (f := fun b : Bool ↦ bif b then f else charIndicator S)
    (fun b ↦ by cases b <;> simp [hf, isClosed_lowerSemicontinuous_charIndicator hS_cl])
    (fun b z ↦ by cases b <;> simp [hbot z, charIndicator_ne_bot S z])
    hcq_ind
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hy_inf (R + 1))
  have hopt_k : ∀ k : ℕ, ∃ u v : H, N₀ ≤ k →
      u ∈ innerLimitingSubdiff f (y k) ∧
      v ∈ innerLimitingNormalCone S (y k) ∧
      ‖u + v‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    by_cases hk : N₀ ≤ k
    · let r_k : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
      let g_norm : H → ℝ := fun z ↦ r_k * ‖z - y k‖
      let ψ : H → EReal := fun z ↦ f z + charIndicator S z + (g_norm z : EReal)
      have hmin : IsMinOn ψ Set.univ (y k) := fun z _ ↦ by
        dsimp [ψ, g_norm]
        simp only [sub_self, norm_zero, mul_zero, EReal.coe_zero, add_zero]
        have h1 := hy_min k z
        dsimp [φ] at h1
        rwa [dist_eq_norm] at h1
      have hψ_bot : ψ (y k) ≠ ⊥ := by
        dsimp [ψ]
        exact EReal.add_ne_bot_iff.2 ⟨hφ_bot (y k), EReal.coe_ne_bot _⟩
      have hψ_top : ψ (y k) ≠ ⊤ := by
        dsimp [ψ, g_norm]
        simp only [charIndicator_of_mem (hyS k), add_zero, sub_self, norm_zero, mul_zero,
          EReal.coe_zero]
        exact hfy_top k
      have h0_fre : (0 : H) ∈ innerFrechetSubdiff ψ (y k) := by
        rw [mem_innerFrechetSubdiff_iff, map_zero]
        exact zero_mem_frechetSubdiff_of_isLocalMin hψ_bot hψ_top
          (hmin.isLocalMin Filter.univ_mem)
      have h0_lim : (0 : H) ∈ innerLimitingSubdiff ψ (y k) :=
        innerFrechetSubdiff_subset_innerLimitingSubdiff ψ (y k) h0_fre
      have hnorm_lip : IsLocallyLipschitzAt g_norm (y k) := by
        refine ⟨r_k, (inv_nat_pos k).le, Set.univ, Filter.univ_mem, fun z₁ _ z₂ _ ↦ ?_⟩
        dsimp [g_norm]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_nat_pos k)]
        have hsub : ‖(z₁ - y k) - (z₂ - y k)‖ = ‖z₁ - z₂‖ := by
          rw [sub_sub_sub_cancel_right]
        exact mul_le_mul_of_nonneg_left
          ((abs_norm_sub_norm_le (z₁ - y k) (z₂ - y k)).trans_eq hsub) (inv_nat_pos k).le
      have hφ_lsc_loc : IsLocallyLowerSemicontinuousAt φ (y k) :=
        hφ_lsc.isLocallyLowerSemicontinuousAt (hφ_bot (y k)) (by
          dsimp [φ]; rw [charIndicator_of_mem (hyS k), add_zero]; exact hfy_top k)
      let f_pair : Bool → H → EReal := fun b ↦ bif b then φ else fun z ↦ (g_norm z : EReal)
      have hsum_pair : (fun z ↦ ∑ b : Bool, f_pair b z) = ψ := funext fun z ↦ by
        simp [f_pair, φ, ψ]
      have hsub1 := innerLimitingSubdiff_sum_ereal_subset (f := f_pair) true
        (by simpa [f_pair] using hφ_lsc_loc)
        (fun b hb ↦ by
          cases b
          · exact ⟨g_norm, hnorm_lip, Eventually.of_forall fun _ ↦ rfl⟩
          · exact absurd rfl hb)
        (by rwa [hsum_pair])
      rw [Fintype.sum_bool] at hsub1
      obtain ⟨w₁, hw₁, w₂, hw₂, hw_sum⟩ := hsub1
      simp only [f_pair, Bool.cond_true, Bool.cond_false] at hw₁ hw₂
      have hw₂_norm : ‖w₂‖ ≤ r_k := by
        have hsmul : innerLimitingSubdiff (fun z ↦ (g_norm z : EReal)) (y k) =
            r_k • innerLimitingSubdiff (fun z ↦ (‖z - y k‖ : EReal)) (y k) := by
          have heq : (fun z ↦ (g_norm z : EReal)) =
              fun z ↦ (r_k : EReal) * (‖z - y k‖ : EReal) := funext fun z ↦ by
            dsimp [g_norm]
          rw [heq]
          exact innerLimitingSubdiff_smul_of_pos (inv_nat_pos k)
        rw [hsmul, innerLimitingSubdiff_norm_sub_self_eq_closedBall] at hw₂
        obtain ⟨e, he_ball, rfl⟩ := hw₂
        rw [mem_closedBall_zero_iff] at he_ball
        rw [norm_smul, Real.norm_of_nonneg (inv_nat_pos k).le]
        exact mul_le_of_le_one_right (inv_nat_pos k).le he_ball
      have hcq_loc : innerHorizonSubdiff f (y k) ∩
          (-innerHorizonSubdiff (charIndicator S) (y k)) ⊆ {0} := by
        intro z ⟨hzf, hzs⟩
        rw [Set.mem_neg] at hzs
        let u_pair : Bool → H := fun b ↦ bif b then z else -z
        have h0 := hR (y k) (lt_of_lt_of_le (lt_add_one R) (hN₀ k hk)) u_pair
          (fun b ↦ by cases b <;> simp [u_pair, hzf, hzs])
          (by simp [u_pair]) true
        simpa [u_pair] using h0
      obtain ⟨u, hu, v, hv, huv⟩ := innerLimitingSubdiff_add_subset_of_lowerSemicontinuous
        hf (hbot (y k)) (hfy_top k)
        (isClosed_lowerSemicontinuous_charIndicator hS_cl) (charIndicator_ne_bot S (y k))
        (by simp [hyS k]) hcq_loc hw₁
      have hv_norm : v ∈ innerLimitingNormalCone S (y k) := by
        rw [mem_innerLimitingNormalCone_iff]
        rw [mem_innerLimitingSubdiff_iff, mem_limitingSubdiff_iff] at hv
        obtain ⟨_, _, p_n, η_n, hη_fre, hp_lim, _, hη_lim⟩ := hv
        rw [mem_limitingNormalCone_iff]
        refine ⟨p_n, η_n, fun n ↦ ?_, hp_lim, hη_lim⟩
        rw [mem_frechetNormalCone_iff_exists_pos]
        obtain ⟨_, _, hball⟩ := mem_frechetSubdiff_iff_exists_pos.1 (hη_fre n)
        have hp_n : p_n n ∈ S := by
          by_contra hnot
          exact (hη_fre n).2.1 (charIndicator_of_notMem hnot)
        refine ⟨hp_n, fun ε hε ↦ ?_⟩
        obtain ⟨δ, hδ, hδ_ball⟩ := hball ε hε
        refine ⟨δ, hδ, fun z hzS hz_dist ↦ ?_⟩
        have h1 := hδ_ball z hz_dist
        rw [charIndicator_of_mem hzS, charIndicator_of_mem hp_n, EReal.toReal_zero, zero_add] at h1
        exact sub_nonpos.1 (EReal.coe_le_coe_iff.1 h1)
      refine ⟨u, v, fun _ ↦ ⟨hu, hv_norm, ?_⟩⟩
      have huv_eq : u + v = -w₂ := by
        change w₁ + w₂ = 0 at hw_sum
        change u + v = w₁ at huv
        rw [huv]
        exact eq_neg_of_add_eq_zero_left hw_sum
      rw [huv_eq, norm_neg]
      exact hw₂_norm
    · exact ⟨0, 0, fun h ↦ absurd h hk⟩
  choose u v huv using hopt_k
  by_cases hu_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, ∃ k ≥ N, N₀ ≤ k ∧ ‖u k‖ ≤ B
  · obtain ⟨B, _, hB⟩ := hu_bdd
    obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extract_subseq_of_frequently hB
    have hu_ball : ∀ n : ℕ, u (ψ n) ∈ Metric.closedBall (0 : H) B := fun n ↦ by
      rw [mem_closedBall_zero_iff]; exact (hψ_prop n).2
    obtain ⟨u₀, _, φ_sub, hφ_mono, hu_lim⟩ :=
      (isCompact_closedBall (0 : H) B).tendsto_subseq hu_ball
    let ρ : ℕ → ℕ := ψ ∘ φ_sub
    have hρ_mono : StrictMono ρ := hψ_mono.comp hφ_mono
    have hu_mem : u₀ ∈ limitingSubdiffAtInfinity f :=
      mem_limitingSubdiffAtInfinity_iff_exists_innerLimitingSubdiff.2
        ⟨y ∘ ρ, u ∘ ρ, fun n ↦ (huv (ρ n) (hψ_prop (φ_sub n)).1).1,
          hy_inf.comp hρ_mono.tendsto_atTop, hu_lim⟩
    have hv_lim : Tendsto (v ∘ ρ) atTop (𝓝 (-u₀)) := by
      have huv_zero : Tendsto (fun n ↦ u (ρ n) + v (ρ n)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ by
            simpa [dist_zero_right] using (huv (ρ n) (hψ_prop (φ_sub n)).1).2.2)
          (tendsto_inv_nat.comp hρ_mono.tendsto_atTop)
      have heq : (v ∘ ρ) = fun n ↦ (u (ρ n) + v (ρ n)) - u (ψ (φ_sub n)) :=
        funext fun n ↦ by dsimp [ρ]; abel
      rw [heq]
      simpa using huv_zero.sub hu_lim
    have hv_mem : -u₀ ∈ normalConeAtInfinity S :=
      (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone
        fun x _ ↦ ⟨1, zero_lt_one, hS_cl.inter Metric.isClosed_closedBall⟩).2
        ⟨y ∘ ρ, v ∘ ρ, fun n ↦ hyS (ρ n), hy_inf.comp hρ_mono.tendsto_atTop,
          fun n ↦ (huv (ρ n) (hψ_prop (φ_sub n)).1).2.1, hv_lim⟩
    exact ⟨u₀, hu_mem, -u₀, hv_mem, add_neg_cancel u₀⟩
  · push Not at hu_bdd
    have hu_inf : Tendsto (fun k ↦ ‖u k‖) atTop atTop := by
      refine tendsto_atTop.2 fun B ↦ ?_
      obtain ⟨N, hN⟩ := hu_bdd (max B 1) (by positivity)
      refine eventually_atTop.2 ⟨max N N₀, fun k hk ↦ ?_⟩
      have h1 := hN k (le_trans (le_max_left _ _) hk) (le_trans (le_max_right _ _) hk)
      linarith [le_max_left B 1]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hu_inf 1)
    let N₂ : ℕ := max N₀ N₁
    have hu_pos : ∀ k : ℕ, 0 < ‖u (N₂ + k)‖ := fun k ↦
      lt_of_lt_of_le zero_lt_one (hN₁ (N₂ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _)))
    let e : ℕ → H := fun k ↦ ‖u (N₂ + k)‖⁻¹ • u (N₂ + k)
    have he_sphere : ∀ k : ℕ, e k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hu_pos k).le),
        inv_mul_cancel₀ (hu_pos k).ne']
    obtain ⟨e₀, he₀_sphere, φ_sub, hφ_mono, he_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq he_sphere
    let ρ : ℕ → ℕ := fun k ↦ N₂ + φ_sub k
    have hρ_mono : StrictMono ρ := fun i j hij ↦ Nat.add_lt_add_left (hφ_mono hij) N₂
    have he₀_hor : e₀ ∈ horizonSubdiffAtInfinity f :=
      (mem_horizonSubdiffAtInfinity_iff_exists_innerLimitingSubdiff hf hbot).2
        ⟨y ∘ ρ, u ∘ ρ, fun k ↦ ‖u (ρ k)‖⁻¹,
          fun k ↦ inv_pos.2 (hu_pos (φ_sub k)),
          tendsto_inv_atTop_zero.comp (hu_inf.comp hρ_mono.tendsto_atTop),
          fun k ↦ (huv (ρ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).1,
          hy_inf.comp hρ_mono.tendsto_atTop, he_lim⟩
    have hv_scale_lim : Tendsto (fun k ↦ ‖u (ρ k)‖⁻¹ • v (ρ k)) atTop (𝓝 (-e₀)) := by
      have huv_zero : Tendsto (fun k ↦ ‖u (ρ k)‖⁻¹ • (u (ρ k) + v (ρ k))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ (1 : ℝ) / ((ρ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_inv_nat.comp hρ_mono.tendsto_atTop
        refine squeeze_zero_norm (fun k ↦ ?_)
          (by simpa [Function.comp_apply] using
            (tendsto_inv_atTop_zero.comp (hu_inf.comp hρ_mono.tendsto_atTop)).mul h1)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hu_pos (φ_sub k)).le)]
        simpa [one_div, ρ] using mul_le_mul_of_nonneg_left
          (huv (ρ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).2.2
          (inv_nonneg.2 (hu_pos (φ_sub k)).le)
      have heq : (fun k ↦ ‖u (ρ k)‖⁻¹ • v (ρ k)) =
          fun k ↦ ‖u (ρ k)‖⁻¹ • (u (ρ k) + v (ρ k)) - e (φ_sub k) := funext fun k ↦ by
        dsimp [e, ρ]; rw [smul_add, add_sub_cancel_left]
      rw [heq]
      simpa using huv_zero.sub he_lim
    have he₀_norm_cone : -e₀ ∈ normalConeAtInfinity S :=
      (mem_normalConeAtInfinity_iff_exists_innerLimitingNormalCone
        fun x _ ↦ ⟨1, zero_lt_one, hS_cl.inter Metric.isClosed_closedBall⟩).2
        ⟨y ∘ ρ, fun k ↦ ‖u (ρ k)‖⁻¹ • v (ρ k), fun k ↦ hyS (ρ k),
          hy_inf.comp hρ_mono.tendsto_atTop,
          fun k ↦ smul_mem_innerLimitingNormalCone (inv_nonneg.2 (hu_pos (φ_sub k)).le)
            (huv (ρ k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))).2.1,
          hv_scale_lim⟩
    have he₀_zero : e₀ = 0 := neg_eq_zero.1 (hcq ⟨by simpa using he₀_hor, he₀_norm_cone⟩)
    rw [mem_sphere_zero_iff_norm, he₀_zero, norm_zero] at he₀_sphere
    norm_num at he₀_sphere

end OptimalityAtInfinity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` witness for necessary optimality at infinity on `ℝ`: `f x = 1 / (|x| + 1)` on
`S = Set.Iic 0` is continuous, bounded below, does not attain its infimum `0` on `S`, and satisfies
`(0 : ℝ) ∈ limitingSubdiffAtInfinity (fun x ↦ (f x : EReal)) + normalConeAtInfinity S`. -/
theorem exists_not_attain_inf_zero_mem_limitingSubdiffAtInfinity :
    ∃ (f : ℝ → ℝ) (S : Set ℝ),
      Continuous f ∧ IsClosed S ∧
      (∀ x ∈ S, ¬ IsMinOn f S x) ∧
      (0 : ℝ) ∈ limitingSubdiffAtInfinity (fun x ↦ (f x : EReal)) + normalConeAtInfinity S := by
  let f : ℝ → ℝ := fun x ↦ 1 / (|x| + 1)
  refine ⟨f, Set.Iic 0,
    continuous_const.div (continuous_abs.add continuous_const) (fun x ↦ by positivity),
    isClosed_Iic, ?_, ?_⟩
  · intro x hxS hmin
    have h1 : f (x - 1) < f x := by
      dsimp [f]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hle : x ≤ 0 := hxS
      rw [abs_of_nonpos hle, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      linarith
    exact not_lt_of_ge (hmin (Set.mem_Iic.2 (by linarith [Set.mem_Iic.1 hxS]))) h1
  · refine ⟨0, ?_, 0, ?_, add_zero 0⟩
    · refine mem_limitingSubdiffAtInfinity_iff_exists_innerFrechetSubdiff.2
        ⟨fun k : ℕ ↦ -((k : ℝ) + 1), fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2, fun k ↦ ?_, ?_, ?_⟩
      · rw [mem_innerFrechetSubdiff_iff_exists_pos]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩⟩
        simp only [EReal.toReal_coe]
        dsimp only at hy
        rw [Real.norm_eq_abs, abs_lt] at hy
        have hy_neg : y < 0 := by linarith
        have hx_neg : -((k : ℝ) + 1) < 0 := by linarith
        have hconv : (0 : ℝ) ≤ f y - f (-((k : ℝ) + 1)) -
            ⟪(1 : ℝ) / ((k : ℝ) + 2) ^ 2, y - -((k : ℝ) + 1)⟫_ℝ := by
          dsimp [f]
          rw [abs_of_neg hy_neg, abs_of_neg hx_neg]
          change (0 : ℝ) ≤ 1 / (-y + 1) - 1 / (- -((k : ℝ) + 1) + 1) -
            (y - -((k : ℝ) + 1)) * (1 / ((k : ℝ) + 2) ^ 2)
          have hden1 : 0 < -y + 1 := by linarith
          have hden2 : 0 < - -((k : ℝ) + 1) + 1 := by linarith
          have hden3 : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
          have hid : 1 / (-y + 1) - 1 / (- -((k : ℝ) + 1) + 1) -
              (y - -((k : ℝ) + 1)) * (1 / ((k : ℝ) + 2) ^ 2) =
              (y - -((k : ℝ) + 1)) ^ 2 / ((-y + 1) * ((k : ℝ) + 2) ^ 2) := by
            have heq : - -((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
            rw [heq]
            field_simp
            ring
          rw [hid]
          positivity
        have heps : -ε * ‖y - -((k : ℝ) + 1)‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε.le) (norm_nonneg _)
        exact EReal.coe_le_coe_iff.2 (by linarith [heps.trans hconv])
      · exact tendsto_norm_atTop_of_ge fun k ↦ by
          rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      · have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
          refine ((tendsto_one_div_add_atTop_nhds_zero_nat).comp
            (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
          ring
        simpa [sq, one_div] using h1.mul h1
    · exact mem_normalConeAtInfinity_Iic_iff.2 rfl

end Witnesses

end VariationalAnalysis
