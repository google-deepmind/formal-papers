/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extended-Real Ekeland Principle, Normal Cone Intersection, and L.S.C. Sum Rules

Extends `PaperLib.Optimization.VariationalAnalysis.LimitingSumRule` with foundational
finite-dimensional variational rules needed for asymptotic and unconstrained error-bound analysis:

1. **Extended-real Ekeland variational principle**:
   `VariationalAnalysis.exists_ereal_add_mul_dist_le_and_lt_add_mul_dist` and the closed-subset
   two-parameter variant `exists_ekeland_ereal_two_param_on` for lower semicontinuous functionals
   `φ : X → EReal` avoiding `⊥` and bounded below by a real constant.
2. **Distance Fréchet subdifferential & local monotonicity**:
   `innerFrechetSubdiff_infDist_eq_innerFrechetNormalCone_inter_closedBall` (Mordukhovich
   Cor. 1.96) and `innerFrechetSubdiff_mono_of_eventually_le`.
3. **Finite-dimensional normal cone intersection rules**:
   binary (`innerLimitingNormalCone_inter_subset`) and finite-indexed
   (`innerLimitingNormalCone_biInter_subset`, `innerLimitingNormalCone_iInter_subset`) normal cone
   intersection inclusions for locally closed sets under normal qualification.
4. **Lower semicontinuous Mordukhovich sum rules**:
   binary limiting and horizon subdifferential sum rules
   (`innerLimitingSubdiff_add_subset_of_horizon`, `innerHorizonSubdiff_add_subset_of_horizon`),
   their global lower-semicontinuous counterparts, and the finite-sum horizon rule
   (`innerHorizonSubdiff_sum_ereal_subset`) under locally Lipschitz perturbations.
5. **Non-vacuity and sharpness witnesses**:
   concrete half-space normal intersection witness and boundary sharpness counterexample on `ℝ`.

## Main declarations

- `VariationalAnalysis.exists_ereal_add_mul_dist_le_and_lt_add_mul_dist`,
  `VariationalAnalysis.exists_ekeland_ereal_two_param_on`.
- `VariationalAnalysis.innerFrechetSubdiff_infDist_eq_innerFrechetNormalCone_inter_closedBall`,
  `VariationalAnalysis.innerFrechetSubdiff_mono_of_eventually_le`,
  `VariationalAnalysis.horizonSubdiff_congr_nhds`,
  `VariationalAnalysis.innerHorizonSubdiff_congr_nhds`,
  `VariationalAnalysis.mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph`.
- `VariationalAnalysis.innerLimitingNormalCone_inter_subset`,
  `VariationalAnalysis.innerLimitingNormalCone_biInter_subset`,
  `VariationalAnalysis.innerLimitingNormalCone_iInter_subset`.
- `VariationalAnalysis.innerLimitingSubdiff_add_subset_of_horizon`,
  `VariationalAnalysis.innerHorizonSubdiff_add_subset_of_horizon`,
  `VariationalAnalysis.innerLimitingSubdiff_add_subset_of_lowerSemicontinuous`,
  `VariationalAnalysis.innerHorizonSubdiff_add_subset_of_lowerSemicontinuous`,
  `VariationalAnalysis.innerHorizonSubdiff_sum_ereal_subset`.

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

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma mem_innerLimitingNormalCone_comp_linearIsometryEquiv {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {S : Set H'} (e : H ≃ₗᵢ[ℝ] H') {x v : H} :
    v ∈ innerLimitingNormalCone (e ⁻¹' S) x ↔ e v ∈ innerLimitingNormalCone S (e x) := by
  rw [mem_innerLimitingNormalCone_iff, mem_innerLimitingNormalCone_iff]
  change innerSL ℝ v ∈ limitingNormalCone (e.toContinuousLinearEquiv ⁻¹' S) x ↔
    innerSL ℝ (e v) ∈ limitingNormalCone S (e x)
  rw [mem_limitingNormalCone_preimage_iff e.toContinuousLinearEquiv]
  have hlin : (innerSL ℝ v).comp (e.toContinuousLinearEquiv.symm : H' →L[ℝ] H) =
      innerSL ℝ (e v) := by
    ext w
    change ⟪v, e.symm w⟫_ℝ = ⟪e v, w⟫_ℝ
    simpa [LinearIsometryEquiv.apply_symm_apply] using (e.inner_map_map v (e.symm w)).symm
  rw [hlin]
  rfl

private lemma isLocallyLipschitzAt_finset_sum_local {H ι : Type*} [SeminormedAddCommGroup H]
    {s : Finset ι} {φ : ι → H → ℝ} {xBar : H} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) xBar) :
    IsLocallyLipschitzAt (fun z ↦ ∑ i ∈ s, φ i z) xBar := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    have h₁ := hφ a (Finset.mem_insert_self a s)
    have h₂ := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hsum : (fun z ↦ ∑ i ∈ insert a s, φ i z) = φ a + fun z ↦ ∑ i ∈ s, φ i z :=
      funext fun z ↦ Finset.sum_insert ha
    exact hsum ▸ h₁.add h₂

private lemma norm_prodLp_fst_le {α β : Type*} [NormedAddCommGroup α]
    [NormedAddCommGroup β] (p : WithLp 2 (α × β)) : ‖p.fst‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖p.snd‖]

private lemma norm_prodLp_snd_le {α β : Type*} [NormedAddCommGroup α]
    [NormedAddCommGroup β] (p : WithLp 2 (α × β)) : ‖p.snd‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg ‖p.fst‖]

/-! ### Extended-Real Ekeland Variational Principle -/

section ErealEkeland

variable {X : Type*} [MetricSpace X]

private lemma isClosed_ekelandSublevel {φ : X → EReal} (hφ : LowerSemicontinuous φ)
    (hbot : ∀ x, φ x ≠ ⊥) {ε : ℝ} (hε : 0 < ε) (a : X) :
    IsClosed {b : X | φ b + ((ε * dist b a : ℝ) : EReal) ≤ φ a} := by
  by_cases ha_top : φ a = ⊤
  · rw [show {b : X | φ b + ((ε * dist b a : ℝ) : EReal) ≤ φ a} = Set.univ by
      ext b; simp [ha_top]]
    exact isClosed_univ
  · refine isSeqClosed_iff_isClosed.1 fun u b hu hu_lim ↦ ?_
    change φ b + ((ε * dist b a : ℝ) : EReal) ≤ φ a
    have hu_fin (n : ℕ) : φ (u n) ≠ ⊥ ∧ φ (u n) ≠ ⊤ := by
      refine ⟨hbot (u n), fun htop ↦ ?_⟩
      have hmem := hu n
      change φ (u n) + ((ε * dist (u n) a : ℝ) : EReal) ≤ φ a at hmem
      rw [htop, EReal.top_add_coe] at hmem
      exact ha_top (top_le_iff.1 hmem)
    have hu_real (n : ℕ) : (φ (u n)).toReal + ε * dist (u n) a ≤ (φ a).toReal := by
      have hmem := hu n
      change φ (u n) + ((ε * dist (u n) a : ℝ) : EReal) ≤ φ a at hmem
      rw [← EReal.coe_toReal (hu_fin n).2 (hu_fin n).1, ← EReal.coe_toReal ha_top (hbot a),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hmem
      exact hmem
    have hb_top : φ b ≠ ⊤ := by
      intro htop
      have hlt : (((φ a).toReal + 1 : ℝ) : EReal) < φ b := by
        rw [htop]; exact EReal.coe_lt_top _
      obtain ⟨n, hn⟩ := (hu_lim.eventually (hφ b _ hlt)).exists
      have h1 : (φ a).toReal + 1 < (φ (u n)).toReal := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hu_fin n).2 (hu_fin n).1]
        exact hn
      have h2 := hu_real n
      have hnn : 0 ≤ ε * dist (u n) a := mul_nonneg hε.le dist_nonneg
      linarith
    have hb_le : (φ b).toReal + ε * dist b a ≤ (φ a).toReal := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hlt : (((φ b).toReal - δ / 2 : ℝ) : EReal) < φ b := by
        conv_rhs => rw [← EReal.coe_toReal hb_top (hbot b)]
        rw [EReal.coe_lt_coe_iff]; linarith
      have hdist_lim : Tendsto (fun n ↦ ε * dist (u n) a) atTop (𝓝 (ε * dist b a)) :=
        tendsto_const_nhds.mul (hu_lim.dist tendsto_const_nhds)
      obtain ⟨n, hn₁, hn₂⟩ := ((hu_lim.eventually (hφ b _ hlt)).and
        (hdist_lim.eventually (Metric.ball_mem_nhds _ (half_pos hδ)))).exists
      have h1 : (φ b).toReal - δ / 2 < (φ (u n)).toReal := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (hu_fin n).2 (hu_fin n).1]
        exact hn₁
      have h2 := Real.dist_eq _ _ ▸ Metric.mem_ball.1 hn₂
      have h3 := hu_real n
      linarith [(abs_lt.1 h2).1]
    rw [← EReal.coe_toReal hb_top (hbot b), ← EReal.coe_toReal ha_top (hbot a),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hb_le

variable [CompleteSpace X]

/-- **Extended-real Ekeland variational principle**: on a complete metric space `X`, if
`φ : X → EReal` is lower semicontinuous, never takes `⊥`, and is bounded below by a real constant
`m`, then for any `ε > 0` and `x₀ : X` with `φ x₀ ≠ ⊤`, there exists `y : X` with `φ y ≠ ⊤`,
`φ y + ε * dist y x₀ ≤ φ x₀`, and strict minimization `φ y < φ z + ε * dist z y` for all
`z ≠ y`. -/
theorem exists_ereal_add_mul_dist_le_and_lt_add_mul_dist
    {φ : X → EReal} (hφ : LowerSemicontinuous φ) (hbot : ∀ x, φ x ≠ ⊥)
    {m : ℝ} (hm : ∀ x, (m : EReal) ≤ φ x) {ε : ℝ} (hε : 0 < ε) {x₀ : X} (hx₀ : φ x₀ ≠ ⊤) :
    ∃ y : X, φ y ≠ ⊤ ∧ φ y + ((ε * dist y x₀ : ℝ) : EReal) ≤ φ x₀ ∧
      ∀ z, z ≠ y → φ y < φ z + ((ε * dist z y : ℝ) : EReal) := by
  let S : X → Set X := fun a ↦ {b : X | φ b + ((ε * dist b a : ℝ) : EReal) ≤ φ a}
  have hS_self (a : X) : a ∈ S a := by simp [S]
  have hS_closed (a : X) : IsClosed (S a) := isClosed_ekelandSublevel hφ hbot hε a
  have hS_neTop {a b : X} (ha : φ a ≠ ⊤) (hb : b ∈ S a) : φ b ≠ ⊤ := fun htop ↦ by
    change φ b + ((ε * dist b a : ℝ) : EReal) ≤ φ a at hb
    rw [htop, EReal.top_add_coe] at hb
    exact ha (top_le_iff.1 hb)
  have hS_trans {a b c : X} (hb : b ∈ S a) (hc : c ∈ S b) : c ∈ S a := by
    by_cases ha_top : φ a = ⊤
    · simp [S, ha_top]
    · have hb_top := hS_neTop ha_top hb
      have hc_top := hS_neTop hb_top hc
      change φ c + ((ε * dist c a : ℝ) : EReal) ≤ φ a
      change φ b + ((ε * dist b a : ℝ) : EReal) ≤ φ a at hb
      change φ c + ((ε * dist c b : ℝ) : EReal) ≤ φ b at hc
      rw [← EReal.coe_toReal ha_top (hbot a), ← EReal.coe_toReal hc_top (hbot c),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [← EReal.coe_toReal ha_top (hbot a), ← EReal.coe_toReal hb_top (hbot b),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
      rw [← EReal.coe_toReal hb_top (hbot b), ← EReal.coe_toReal hc_top (hbot c),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hc
      nlinarith [dist_triangle c b a]
  have hnext (a : X) (ha : φ a ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
      ∃ b ∈ S a, φ b ≠ ⊤ ∧ ∀ c ∈ S b, ε * dist c b ≤ δ := by
    let A : Set ℝ := {r : ℝ | ∃ b ∈ S a, φ b = (r : EReal)}
    have hA_ne : A.Nonempty := ⟨(φ a).toReal, a, hS_self a, (EReal.coe_toReal ha (hbot a)).symm⟩
    have hA_bdd : BddBelow A := ⟨m, by
      rintro r ⟨b, _, hfb⟩
      have hmb := hm b
      rw [hfb, EReal.coe_le_coe_iff] at hmb
      exact hmb⟩
    obtain ⟨r, ⟨b, hbS, hfb⟩, hlt⟩ := exists_lt_of_csInf_lt hA_ne (lt_add_of_pos_right _ hδ)
    have hb_top : φ b ≠ ⊤ := by rw [hfb]; exact EReal.coe_ne_top r
    refine ⟨b, hbS, hb_top, fun c hcS ↦ ?_⟩
    have hcS_a : c ∈ S a := hS_trans hbS hcS
    have hc_top : φ c ≠ ⊤ := hS_neTop ha hcS_a
    have hc_mem : (φ c).toReal ∈ A := ⟨c, hcS_a, (EReal.coe_toReal hc_top (hbot c)).symm⟩
    have hinf : sInf A ≤ (φ c).toReal := csInf_le hA_bdd hc_mem
    change φ c + ((ε * dist c b : ℝ) : EReal) ≤ φ b at hcS
    rw [hfb, ← EReal.coe_toReal hc_top (hbot c), ← EReal.coe_add, EReal.coe_le_coe_iff] at hcS
    linarith
  have hstep : ∀ p : {a : X // φ a ≠ ⊤} × ℕ,
      ∃ q : {a : X // φ a ≠ ⊤}, q.val ∈ S p.1.val ∧
          ∀ c ∈ S q.val, ε * dist c q.val ≤ 1 / ((p.2 : ℝ) + 1) :=
    fun ⟨⟨a, ha⟩, n⟩ ↦ by
      obtain ⟨b, hbS, hb_top, hb_le⟩ := hnext a ha (inv_nat_pos n)
      exact ⟨⟨b, hb_top⟩, hbS, hb_le⟩
  choose next hnext_mem hnext_le using hstep
  let seq : ℕ → {a : X // φ a ≠ ⊤} :=
    Nat.rec (next (⟨x₀, hx₀⟩, 0)) fun n a ↦ next (a, n + 1)
  let u : ℕ → X := fun n ↦ (seq n).val
  have hu_succ (n : ℕ) : u (n + 1) = (next (seq n, n + 1)).val := rfl
  have hu_le (n : ℕ) : ∀ c ∈ S (u n), ε * dist c (u n) ≤ 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => exact hnext_le (⟨x₀, hx₀⟩, 0)
    | succ n => rw [hu_succ n]; exact hnext_le (seq n, n + 1)
  have hu_mono {j k : ℕ} (h : k ≤ j) : u j ∈ S (u k) := by
    induction h with
    | refl => exact hS_self _
    | step _ ih =>
      refine hS_trans ih ?_
      rw [hu_succ _]
      exact hnext_mem (_, _)
  have hu_dist {j k : ℕ} (h : k ≤ j) : dist (u k) (u j) ≤ 1 / ((k : ℝ) + 1) / ε := by
    rw [le_div_iff₀ hε, dist_comm, mul_comm]
    exact hu_le k _ (hu_mono h)
  have hb_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) / ε) atTop (𝓝 0) := by
    simpa using tendsto_inv_nat.div_const ε
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ (fun _ _ h ↦ hu_dist h) hb_lim)
  have hyS (n : ℕ) : y ∈ S (u n) :=
    (hS_closed _).mem_of_tendsto hy (eventually_atTop.2 ⟨n, fun _ ↦ hu_mono⟩)
  have hy_x0 : y ∈ S x₀ := hS_trans (hnext_mem (⟨x₀, hx₀⟩, 0)) (hyS 0)
  have hy_top : φ y ≠ ⊤ := hS_neTop hx₀ hy_x0
  refine ⟨y, hy_top, hy_x0, fun z hzy ↦ ?_⟩
  by_contra! hz
  have hzS (n : ℕ) : z ∈ S (u n) := hS_trans (hyS n) hz
  have hz_lim : Tendsto u atTop (𝓝 z) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hb_lim)
    rw [le_div_iff₀ hε, dist_comm, mul_comm]
    exact hu_le n z (hzS n)
  exact hzy (tendsto_nhds_unique hz_lim hy)

/-- **Two-parameter extended-real Ekeland principle on a closed subset**: if `Ω ⊆ X` is closed,
`φ : X → EReal` is lower semicontinuous on `Ω`, never `⊥` on `Ω`, bounded below by `m` on `Ω`,
and `x₀ ∈ Ω` satisfies `φ x₀ ≤ m + ε`, then for any `ε > 0` and `lam > 0` there exists `y ∈ Ω`
with `φ y ≠ ⊤`, `φ y ≤ φ x₀`, `dist y x₀ ≤ lam`, and
`φ y < φ z + ((ε / lam) * dist z y : EReal)` for all `z ∈ Ω` with `z ≠ y`. -/
theorem exists_ekeland_ereal_two_param_on {Ω : Set X} (hΩ : IsClosed Ω) {φ : X → EReal}
    (hφ : LowerSemicontinuousOn φ Ω) (hbot : ∀ x ∈ Ω, φ x ≠ ⊥) {m : ℝ}
    (hm : ∀ x ∈ Ω, (m : EReal) ≤ φ x) {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (hx₀_le : φ x₀ ≤ ((m + ε : ℝ) : EReal)) :
    ∃ y ∈ Ω, φ y ≠ ⊤ ∧ φ y ≤ φ x₀ ∧ dist y x₀ ≤ lam ∧
      ∀ z ∈ Ω, z ≠ y → φ y < φ z + (((ε / lam) * dist z y : ℝ) : EReal) := by
  have hcm : CompleteSpace ↥Ω := hΩ.completeSpace_coe
  have hφ_sub : LowerSemicontinuous (fun x : ↥Ω ↦ φ x.val) :=
    lowerSemicontinuous_restrict_iff.2 hφ
  have hx₀_top : φ x₀ ≠ ⊤ := fun htop ↦ by
    rw [htop] at hx₀_le
    exact EReal.coe_ne_top _ (top_le_iff.1 hx₀_le)
  obtain ⟨y, hy_top, hy_le, hy_min⟩ :=
    exists_ereal_add_mul_dist_le_and_lt_add_mul_dist
      (X := ↥Ω) hφ_sub (fun x ↦ hbot x.val x.property) (fun x ↦ hm x.val x.property)
      (div_pos hε hlam) (x₀ := ⟨x₀, hx₀⟩) hx₀_top
  have hy_sub : φ y.val ≤ φ x₀ := le_trans (by
    have hnn : (0 : EReal) ≤ (((ε / lam) * dist y ⟨x₀, hx₀⟩ : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (mul_nonneg (div_pos hε hlam).le dist_nonneg)
    exact le_add_of_nonneg_right hnn) hy_le
  have hdist : dist y.val x₀ ≤ lam := by
    have h1 := hy_le.trans hx₀_le
    have h2 : (m : EReal) ≤ φ y.val := hm y.val y.property
    rw [← EReal.coe_toReal hy_top
        (hbot y.val y.property), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal hy_top (hbot y.val y.property), EReal.coe_le_coe_iff] at h2
    have hd : dist y (⟨x₀, hx₀⟩ : ↥Ω) = dist y.val x₀ := rfl
    rw [hd] at h1
    have hmul : (ε / lam) * dist y.val x₀ ≤ ε := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam] at hmul
    exact (mul_le_mul_iff_left₀ hε).1 (by linarith)
  refine ⟨y.val, y.property, hy_top, hy_sub, hdist, fun z hz hzy ↦ ?_⟩
  exact hy_min ⟨z, hz⟩ (fun h ↦ hzy (congrArg Subtype.val h))

end ErealEkeland

/-! ### Distance Function Subdifferential, Locality, and Local Monotonicity -/

section DistanceAndLocality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Locality of `horizonSubdiff` under eventual equality on a neighborhood of `x`. -/
theorem horizonSubdiff_congr_nhds {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    horizonSubdiff f x = horizonSubdiff g x := by
  suffices hsub : ∀ {a b : E → EReal}, a =ᶠ[𝓝 x] b → horizonSubdiff a x ⊆ horizonSubdiff b x from
    Subset.antisymm (hsub hfg) (hsub hfg.symm)
  intro a b hab ξ ⟨hb, ht, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩
  obtain ⟨s, hs_eq, hs_open, hxs⟩ := eventually_nhds_iff.1 hab
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hs_open.mem_nhds hxs))
  have hxab : a x = b x := hs_eq x hxs
  refine ⟨hxab ▸ hb, hxab ▸ ht, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ t (n + N),
    fun n ↦ ht_pos (n + N), ht0.comp (tendsto_add_atTop_nat N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), ?_, htη.comp (tendsto_add_atTop_nat N)⟩
  · have hlocal : a =ᶠ[𝓝 (u (n + N))] b :=
      eventually_nhds_iff.2 ⟨s, hs_eq, hs_open, hN _ (Nat.le_add_left N n)⟩
    have hfre : frechetSubdiff a (u (n + N)) = frechetSubdiff b (u (n + N)) := by
      ext ζ
      simp only [mem_frechetSubdiff_iff, hlocal.eq_of_nhds]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
        eventually_congr (hlocal.mono fun _ hy ↦ by rw [hy])
    exact hfre ▸ hmem (n + N)
  · exact (hxab ▸ hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hs_eq _ (hN _ (Nat.le_add_left N n))]

/-- Locality of `innerHorizonSubdiff` under eventual equality on a neighborhood of `x`. -/
theorem innerHorizonSubdiff_congr_nhds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H → EReal} {x : H} (hfg : f =ᶠ[𝓝 x] g) :
    innerHorizonSubdiff f x = innerHorizonSubdiff g x := by
  ext v
  simp [mem_innerHorizonSubdiff_iff, horizonSubdiff_congr_nhds hfg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotonicity of `innerFrechetSubdiff` for locally dominating functionals matching at `x`. -/
theorem innerFrechetSubdiff_mono_of_eventually_le {f g : H → EReal} {x : H}
    (hf_bot : f x ≠ ⊥) (hf_top : f x ≠ ⊤) (heq : f x = g x) (hle : ∀ᶠ y in 𝓝 x, f y ≤ g y) :
    innerFrechetSubdiff f x ⊆ innerFrechetSubdiff g x := by
  intro v hv
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff] at hv ⊢
  refine ⟨heq ▸ hf_bot, heq ▸ hf_top, fun ε hε ↦ ?_⟩
  filter_upwards [hv.2.2 ε hε, hle] with y hyf hyg
  rw [← heq]
  exact hyf.trans hyg

/-- **Fréchet subdifferential of the distance function** (Mordukhovich Cor. 1.96): at any point
`x ∈ S` of a nonempty set `S ⊆ H`,
`innerFrechetSubdiff (infDist · S) x = innerFrechetNormalCone S x ∩ closedBall 0 1`. -/
theorem innerFrechetSubdiff_infDist_eq_innerFrechetNormalCone_inter_closedBall
    {S : Set H} (hS : S.Nonempty) {x : H} (hx : x ∈ S) :
    innerFrechetSubdiff (fun z : H ↦ (Metric.infDist z S : EReal)) x =
      innerFrechetNormalCone S x ∩ Metric.closedBall 0 1 := by
  have hdx : Metric.infDist x S = 0 := Metric.infDist_zero_of_mem hx
  ext v
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hv
    rw [mem_innerFrechetSubdiff_iff_exists_pos] at hv
    refine ⟨?_, ?_⟩
    · rw [mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hx, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := hv.2.2 ε hε
      refine ⟨δ, hδ, fun y hy hy_norm ↦ ?_⟩
      have h1 := EReal.coe_le_coe_iff.1 (hball y hy_norm)
      rw [EReal.toReal_coe, hdx, Metric.infDist_zero_of_mem hy] at h1
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hv.2.2 ε hε
      by_cases hv0 : v = 0
      · simp [hv0]; linarith
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
        let t : ℝ := δ / (2 * ‖v‖)
        have ht : 0 < t := div_pos hδ (by positivity)
        let y : H := x + t • v
        have hynorm : ‖y - x‖ = t * ‖v‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        have hnorm_tv : ‖t • v‖ = t * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
        have hlt : ‖y - x‖ < δ := by
          rw [hynorm]; calc t * ‖v‖ = δ / 2 := by dsimp [t]; field_simp [hv_pos.ne']
            _ < δ := half_lt_self hδ
        have h1 := EReal.coe_le_coe_iff.1 (hball y hlt)
        rw [EReal.toReal_coe, hdx, add_sub_cancel_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hnorm_tv] at h1
        have hdist_le : Metric.infDist y S ≤ t * ‖v‖ := by
          simpa [dist_eq_norm, hynorm] using Metric.infDist_le_dist_of_mem (x := y) hx
        have hmul : t * ‖v‖ * ‖v‖ ≤ t * ‖v‖ * (1 + ε) := by linarith
        exact (mul_le_mul_iff_right₀ (mul_pos ht hv_pos)).1 (by linarith)
  · rintro ⟨hvN, hv_norm⟩
    rw [mem_innerFrechetNormalCone_iff_exists_pos] at hvN
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    let ε₀ : ℝ := min ε 1
    have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
    have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
    obtain ⟨δ₀, hδ₀, hball⟩ := hvN.2 (ε₀ / 4) (by positivity)
    let δ : ℝ := δ₀ / 3
    refine ⟨δ, div_pos hδ₀ (by positivity), fun y hy ↦ ?_⟩
    rw [EReal.toReal_coe, hdx, EReal.coe_le_coe_iff]
    rcases eq_or_ne y x with rfl | hyx
    · simp [Metric.infDist_zero_of_mem hx]
    · have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have hgap : 0 < min (δ₀ / 3) ((ε₀ / 4) * ‖y - x‖) :=
        lt_min (div_pos hδ₀ (by positivity)) (mul_pos (by positivity) hyx_pos)
      obtain ⟨s, hs, hsy⟩ := (Metric.infDist_lt_iff hS).1 (lt_add_of_pos_right _ hgap)
      have hdy_le : Metric.infDist y S ≤ ‖y - x‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := y) hx
      have hsy_lt : dist y s < Metric.infDist y S + (ε₀ / 4) * ‖y - x‖ :=
        hsy.trans_le (add_le_add le_rfl (min_le_right _ _))
      have hsx_lt : ‖s - x‖ < δ₀ := by
        calc ‖s - x‖ ≤ ‖s - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub s y x
          _ = dist y s + ‖y - x‖ := by rw [dist_eq_norm, norm_sub_rev]
          _ < Metric.infDist y S + min (δ₀ / 3) ((ε₀ / 4) * ‖y - x‖) + ‖y - x‖ := by linarith
          _ ≤ ‖y - x‖ + (δ₀ / 3) + ‖y - x‖ := by
            linarith [min_le_left (δ₀ / 3) ((ε₀ / 4) * ‖y - x‖)]
          _ < δ₀ := by dsimp [δ] at hy; linarith
      have hvsx : ⟪v, s - x⟫_ℝ ≤ (ε₀ / 4) * ‖s - x‖ := hball s hs hsx_lt
      have hvys : ⟪v, y - s⟫_ℝ ≤ dist y s := by
        calc ⟪v, y - s⟫_ℝ ≤ ‖v‖ * ‖y - s‖ := real_inner_le_norm v (y - s)
          _ ≤ 1 * ‖y - s‖ := mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)
          _ = dist y s := by rw [one_mul, dist_eq_norm]
      have hsx_norm : ‖s - x‖ ≤ ‖s - y‖ + ‖y - x‖ := norm_sub_le_norm_sub_add_norm_sub s y x
      have hsy_le : dist y s ≤ ‖y - x‖ + (ε₀ / 4) * ‖y - x‖ := by linarith
      have hsplit : ⟪v, y - x⟫_ℝ = ⟪v, y - s⟫_ℝ + ⟪v, s - x⟫_ℝ := by
        rw [← inner_add_right, show (y - s) + (s - x) = y - x by abel]
      have h1 : (ε₀ / 4) * ‖s - x‖ ≤ (ε₀ / 4) * (2 * ‖y - x‖ + (ε₀ / 4) * ‖y - x‖) := by
        have hsy_eq : ‖s - y‖ = dist y s := by rw [dist_eq_norm, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (ε₀ / 4) * (2 * ‖y - x‖ + (ε₀ / 4) * ‖y - x‖) + (ε₀ / 4) * ‖y - x‖ ≤
          ε₀ * ‖y - x‖ := by
        have hquad : ε₀ * ε₀ ≤ ε₀ := by nlinarith
        nlinarith [norm_nonneg (y - x)]
      have h3 : ε₀ * ‖y - x‖ ≤ ε * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_left ε 1) (norm_nonneg _)
      linarith

/-- Primal Hilbert `WithLp 2 (H × ℝ)` epigraphical normal-cone identification for
`innerHorizonSubdiff`. -/
theorem mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
    [FiniteDimensional ℝ H] {f : H → EReal} {x g : H}
    (hf : IsLocallyLowerSemicontinuousAt f x) :
    g ∈ innerHorizonSubdiff f x ↔
      WithLp.toLp 2 (g, (0 : ℝ)) ∈
        innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f) (WithLp.toLp 2 (x, (f x).toReal)) := by
  let e : WithLp 2 (H × ℝ) ≃L[ℝ] (H × ℝ) := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  have hlin : (innerSL ℝ (WithLp.toLp 2 (g, (0 : ℝ)))).comp
      (e.symm : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ)) =
      (innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ H ℝ) :=
    ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ by
      simp [e, WithLp.prod_inner_apply]
  rw [mem_innerHorizonSubdiff_iff, ← mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf,
    mem_innerLimitingNormalCone_iff]
  change _ ↔ innerSL ℝ (WithLp.toLp 2 (g, (0 : ℝ))) ∈
    limitingNormalCone (e ⁻¹' epigraph f) (WithLp.toLp 2 (x, (f x).toReal))
  rw [mem_limitingNormalCone_preimage_iff e, hlin]
  rfl

end DistanceAndLocality

/-! ### Finite-Dimensional Normal Cone Intersection Rules -/

section NormalIntersection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma frechetNormalCone_decouple_step {Ω₁ Ω₂ : Set H} {xBar u w : H} {r₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hε : 0 < ε)
    (hcl₁ : IsClosed (Ω₁ ∩ Metric.closedBall xBar r₀))
    (hcl₂ : IsClosed (Ω₂ ∩ Metric.closedBall xBar r₀))
    (hu : u ∈ Metric.ball xBar (r₀ / 2))
    (hw : w ∈ innerFrechetNormalCone (Ω₁ ∩ Ω₂) u) :
    ∃ a b v₁ v₂ : H, dist a u < ε ∧ dist b u < ε ∧
      v₁ ∈ innerFrechetNormalCone Ω₁ a ∧ v₂ ∈ innerFrechetNormalCone Ω₂ b ∧
      dist (v₁ + v₂) w < ε := by
  have hw_sub : w ∈ innerFrechetSubdiff (charIndicator (Ω₁ ∩ Ω₂)) u := by
    rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone]
    exact hw
  obtain ⟨U, h, hU, hc1, hhu, hgrad_h, hle⟩ :=
    (mem_innerFrechetSubdiff_iff_exists_contDiff
      (charIndicator_ne_bot (Ω₁ ∩ Ω₂) u) (by simp [hw.1])).1 hw_sub
  rw [charIndicator_of_mem hw.1, EReal.toReal_zero] at hhu
  have hgrad_cont : Continuous (gradient h) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hc1.continuous_fderiv one_ne_zero)
  have hgrad_u : gradient h u = w := hgrad_h.gradient
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU
    ((hgrad_cont.tendsto u).eventually (Metric.ball_mem_nhds (gradient h u) (half_pos hε))))
  let δ : ℝ := min (r₀ / 4) (min (rU / 2) (ε / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (half_pos hrU) (half_pos hε))
  have hcb_r₀ : Metric.closedBall u δ ⊆ Metric.closedBall xBar r₀ := fun z hz ↦
    Metric.mem_closedBall.2 <| by
      linarith [dist_triangle z u xBar, Metric.mem_ball.1 hu,
        (Metric.mem_closedBall.1 hz).trans (min_le_left _ _)]
  have hcb_rU : Metric.closedBall u δ ⊆ Metric.ball u rU := fun z hz ↦
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrU)))
  let K₁ : Set H := Ω₁ ∩ Metric.closedBall u δ
  let K₂ : Set H := Ω₂ ∩ Metric.closedBall u δ
  have hK₁_eq : K₁ = (Ω₁ ∩ Metric.closedBall xBar r₀) ∩ Metric.closedBall u δ := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcb_r₀ h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hK₂_eq : K₂ = (Ω₂ ∩ Metric.closedBall xBar r₀) ∩ Metric.closedBall u δ := by
    ext z; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hcb_r₀ h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hK₁_cl : IsClosed K₁ := hK₁_eq ▸ hcl₁.inter Metric.isClosed_closedBall
  have hK₂_cl : IsClosed K₂ := hK₂_eq ▸ hcl₂.inter Metric.isClosed_closedBall
  have hK₁_cpt : IsCompact K₁ :=
    (isCompact_closedBall u δ).of_isClosed_subset hK₁_cl inter_subset_right
  have hK₂_cpt : IsCompact K₂ :=
    (isCompact_closedBall u δ).of_isClosed_subset hK₂_cl inter_subset_right
  have hu₁ : u ∈ K₁ := ⟨hw.1.1, Metric.mem_closedBall_self hδ.le⟩
  have hu₂ : u ∈ K₂ := ⟨hw.1.2, Metric.mem_closedBall_self hδ.le⟩
  let Φ : ℕ → H × H → ℝ := fun k p ↦
    -h p.1 + (((k : ℝ) + 1) / 2) * ‖p.1 - p.2‖ ^ 2 + (1 / 2 : ℝ) * ‖p.1 - u‖ ^ 2
  have hΦ_cont (k : ℕ) : Continuous (Φ k) :=
    ((hc1.continuous.comp continuous_fst).neg.add
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))).add
      (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
  choose p hpS hp_min using fun k : ℕ ↦
    (hK₁_cpt.prod hK₂_cpt).exists_isMinOn ⟨(u, u), hu₁, hu₂⟩ (hΦ_cont k).continuousOn
  have hp_val (k : ℕ) : Φ k (p k) ≤ 0 := by
    have h0 := isMinOn_iff.1 (hp_min k) (u, u) ⟨hu₁, hu₂⟩
    have hΦ0 : Φ k (u, u) = 0 := by simp [Φ, hhu]
    rwa [hΦ0] at h0
  obtain ⟨M, _, hM⟩ := hK₁_cpt.exists_isMaxOn ⟨u, hu₁⟩ hc1.continuous.continuousOn
  have hp_diff (k : ℕ) : (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 +
      (1 / 2 : ℝ) * ‖(p k).1 - u‖ ^ 2 ≤ h M - h u := by
    have hbd : h (p k).1 ≤ h M := isMaxOn_iff.1 hM _ (hpS k).1
    have hle0 := hp_val k
    dsimp [Φ] at hle0
    linarith [show h u = 0 from hhu]
  have hlim_diff : Tendsto (fun k : ℕ ↦ ‖(p k).1 - (p k).2‖) atTop (𝓝 0) := by
    have hsq : ∀ k : ℕ, ‖(p k).1 - (p k).2‖ ^ 2 ≤ 2 * (h M - h u) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      intro k
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(p k).1 - u‖ ^ 2 := by positivity
      have hk : 0 < (k : ℝ) + 1 := by positivity
      have h1 : (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 ≤ h M - h u :=
        (le_add_of_nonneg_right hnn).trans (hp_diff k)
      rw [mul_one_div, le_div_iff₀ hk]
      linarith
    simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _) hsq
      (by simpa [mul_zero] using tendsto_inv_nat.const_mul (2 * (h M - h u)))).sqrt
  obtain ⟨pstar, hpstar, φ, hφ, hp_lim⟩ := (hK₁_cpt.prod hK₂_cpt).tendsto_subseq hpS
  have hpstar_eq_pair : pstar.1 = pstar.2 := by
    have h1 := ((continuous_fst.sub continuous_snd).norm.tendsto pstar).comp hp_lim
    exact sub_eq_zero.1 (norm_eq_zero.1
      (tendsto_nhds_unique h1 (hlim_diff.comp hφ.tendsto_atTop)))
  have hpstar_mem : pstar.1 ∈ (Ω₁ ∩ Ω₂) ∩ Metric.closedBall u δ :=
    ⟨⟨hpstar.1.1, hpstar_eq_pair ▸ hpstar.2.1⟩, hpstar.1.2⟩
  have h_nonpos : h pstar.1 ≤ 0 := by
    have hle_ind := hle pstar.1 (hrU_sub (hcb_rU hpstar_mem.2)).1
    rw [charIndicator_of_mem hpstar_mem.1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle_ind
    exact hle_ind
  have hpstar_u : pstar.1 = u := by
    have hcont_base : Continuous (fun q : H × H ↦ -h q.1 + (1 / 2 : ℝ) * ‖q.1 - u‖ ^ 2) :=
      (hc1.continuous.comp continuous_fst).neg.add
        (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2))
    have hbase_le (k : ℕ) : -h (p k).1 + (1 / 2 : ℝ) * ‖(p k).1 - u‖ ^ 2 ≤ 0 := by
      have hnn : 0 ≤ (((k : ℝ) + 1) / 2) * ‖(p k).1 - (p k).2‖ ^ 2 := by positivity
      have h1 := hp_val k
      dsimp [Φ] at h1
      linarith
    have hlim_le : -h pstar.1 + (1 / 2 : ℝ) * ‖pstar.1 - u‖ ^ 2 ≤ 0 :=
      le_of_tendsto ((hcont_base.tendsto pstar).comp hp_lim)
        (Eventually.of_forall fun k ↦ hbase_le (φ k))
    have hsq0 : ‖pstar.1 - u‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))
  have hpstar_uu : pstar = (u, u) := Prod.ext hpstar_u (hpstar_eq_pair.symm.trans hpstar_u)
  rw [hpstar_uu] at hp_lim
  obtain ⟨k, hk1, hk2⟩ := ((((continuous_fst.tendsto (u, u)).comp hp_lim).eventually
    (Metric.ball_mem_nhds u hδ)).and
    (((continuous_snd.tendsto (u, u)).comp hp_lim).eventually
      (Metric.ball_mem_nhds u hδ))).exists
  let m : ℕ := φ k
  let a : H := (p m).1
  let b : H := (p m).2
  let v₂ : H := ((m : ℝ) + 1) • (a - b)
  let v₁ : H := gradient h a - v₂ - (a - u)
  have ha_ball : a ∈ Metric.ball u δ := hk1
  have hb_ball : b ∈ Metric.ball u δ := hk2
  have ha_lt : dist a u < ε := by
    calc dist a u < δ := Metric.mem_ball.1 ha_ball
      _ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
      _ < ε := half_lt_self hε
  have hb_lt : dist b u < ε := by
    calc dist b u < δ := Metric.mem_ball.1 hb_ball
      _ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
      _ < ε := half_lt_self hε
  refine ⟨a, b, v₁, v₂, ha_lt, hb_lt, ?_, ?_, ?_⟩
  · have hmin₁ : IsLocalMinOn (fun z ↦ Φ m (z, b)) Ω₁ a := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      filter_upwards [Metric.isOpen_ball.mem_nhds ha_ball] with z hz hzΩ
      exact isMinOn_iff.1 (hp_min m) (z, b) ⟨⟨hzΩ, Metric.ball_subset_closedBall hz⟩, (hpS m).2⟩
    have hdh := (hasGradientAt_iff_hasFDerivAt.1
      (hc1.differentiable one_ne_zero a).hasGradientAt).congr_fderiv
      (by ext y; rfl)
    have hdq₁ : HasFDerivAt (fun z ↦ (((m : ℝ) + 1) / 2) * ‖z - b‖ ^ 2) (innerSL ℝ v₂) a :=
      (((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp a
        ((hasFDerivAt_id a).sub_const b)).const_mul (((m : ℝ) + 1) / 2)).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by simp [v₂]; ring)
    have hdq₂ : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖z - u‖ ^ 2) (innerSL ℝ (a - u)) a :=
      (((hasStrictFDerivAt_norm_sq (a - u)).hasFDerivAt.comp a
        ((hasFDerivAt_id a).sub_const u)).const_mul (1 / 2)).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by simp)
    have hd_all : HasFDerivAt (fun z ↦ Φ m (z, b)) (innerSL ℝ (-v₁)) a :=
      ((hdh.neg.add hdq₁).add hdq₂).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by simp [v₁]; ring)
    rw [mem_innerFrechetNormalCone_iff]
    simpa [map_neg, neg_neg] using
      neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hpS m).1.1 hmin₁ hd_all
  · have hmin₂ : IsLocalMinOn (fun z ↦ Φ m (a, z)) Ω₂ b := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      filter_upwards [Metric.isOpen_ball.mem_nhds hb_ball] with z hz hzΩ
      exact isMinOn_iff.1 (hp_min m) (a, z) ⟨(hpS m).1, ⟨hzΩ, Metric.ball_subset_closedBall hz⟩⟩
    have hdq : HasFDerivAt (fun z ↦ Φ m (a, z)) (innerSL ℝ (-v₂)) b := by
      have hd_norm : HasFDerivAt (fun z ↦ (((m : ℝ) + 1) / 2) * ‖a - z‖ ^ 2)
          (innerSL ℝ (-v₂)) b := by
        have h1 := ((hasStrictFDerivAt_norm_sq (a - b)).hasFDerivAt.comp b
          ((hasFDerivAt_const a b).sub (hasFDerivAt_id b))).const_mul (((m : ℝ) + 1) / 2)
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
        simp [v₂]; ring
      exact (((hasFDerivAt_const (-h a) b).add hd_norm).add_const
        ((1 / 2 : ℝ) * ‖a - u‖ ^ 2)).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by simp)
    rw [mem_innerFrechetNormalCone_iff]
    simpa [map_neg, neg_neg] using
      neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt (hpS m).2.1 hmin₂ hdq
  · have hgd : dist (gradient h a) (gradient h u) < ε / 2 :=
      Metric.mem_ball.1 (hrU_sub (hcb_rU (Metric.ball_subset_closedBall ha_ball))).2
    rw [hgrad_u, dist_eq_norm] at hgd
    rw [dist_eq_norm, show v₁ + v₂ - w = (gradient h a - w) - (a - u) by dsimp [v₁]; abel]
    have ha_norm : ‖a - u‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 ha_ball).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [norm_sub_le (gradient h a - w) (a - u), add_halves ε]

/-- **Binary finite-dimensional normal cone intersection rule**: if `Ω₁, Ω₂ ⊆ H` are locally
closed at `xBar` and satisfy `N(Ω₁, xBar) ∩ (-N(Ω₂, xBar)) ⊆ {0}`, then
`N(Ω₁ ∩ Ω₂, xBar) ⊆ N(Ω₁, xBar) + N(Ω₂, xBar)`. -/
theorem innerLimitingNormalCone_inter_subset {Ω₁ Ω₂ : Set H} {xBar : H}
    (hΩ₁ : ∃ r > (0 : ℝ), IsClosed (Ω₁ ∩ Metric.closedBall xBar r))
    (hΩ₂ : ∃ r > (0 : ℝ), IsClosed (Ω₂ ∩ Metric.closedBall xBar r))
    (hcq : innerLimitingNormalCone Ω₁ xBar ∩ (-innerLimitingNormalCone Ω₂ xBar) ⊆ {0}) :
    innerLimitingNormalCone (Ω₁ ∩ Ω₂) xBar ⊆
      innerLimitingNormalCone Ω₁ xBar + innerLimitingNormalCone Ω₂ xBar := by
  obtain ⟨r₁, hr₁, hcl₁⟩ := hΩ₁
  obtain ⟨r₂, hr₂, hcl₂⟩ := hΩ₂
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have hcl_sub {Ω : Set H} {r : ℝ} (hle : r₀ ≤ r)
      (hcl : IsClosed (Ω ∩ Metric.closedBall xBar r)) :
      IsClosed (Ω ∩ Metric.closedBall xBar r₀) := by
    rw [show Ω ∩ Metric.closedBall xBar r₀ =
        (Ω ∩ Metric.closedBall xBar r) ∩ Metric.closedBall xBar r₀ by
      ext z
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Metric.closedBall_subset_closedBall hle h2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact hcl.inter Metric.isClosed_closedBall
  have hcl₁' := hcl_sub (min_le_left r₁ r₂) hcl₁
  have hcl₂' := hcl_sub (min_le_right r₁ r₂) hcl₂
  intro v hv
  rw [mem_innerLimitingNormalCone_iff_exists_seq] at hv
  rcases hv with ⟨u, w, _, hu, hw, hmem⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (Metric.ball_mem_nhds xBar (half_pos hr₀)))
  have hstep (n : ℕ) : ∃ a b v₁ v₂ : H,
      dist a (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      dist b (u (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) ∧
      v₁ ∈ innerFrechetNormalCone Ω₁ a ∧ v₂ ∈ innerFrechetNormalCone Ω₂ b ∧
      dist (v₁ + v₂) (w (n + N)) < (1 : ℝ) / ((n : ℝ) + 1) :=
    frechetNormalCone_decouple_step hr₀ (inv_nat_pos n) hcl₁' hcl₂'
      (hN (n + N) (Nat.le_add_left N n)) (hmem (n + N))
  choose a b v₁ v₂ ha hb hv₁ hv₂ hsum using hstep
  have ha_lim := tendsto_of_dist_lt_one_div ha (hu.comp (tendsto_add_atTop_nat N))
  have hb_lim := tendsto_of_dist_lt_one_div hb (hu.comp (tendsto_add_atTop_nat N))
  have hsum_lim := tendsto_of_dist_lt_one_div hsum (hw.comp (tendsto_add_atTop_nat N))
  by_cases hbdd : ∃ (M : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ k, ‖v₁ (ψ k)‖ ≤ M
  · obtain ⟨M, ψ, hψ, hM⟩ := hbdd
    obtain ⟨w₁, _, η, hη, hw₁⟩ := (isCompact_closedBall (0 : H) M).tendsto_subseq
      fun k ↦ by simpa [dist_zero_right] using hM k
    let w₂ : H := v - w₁
    have hw₂ : Tendsto (fun j ↦ v₂ (ψ (η j))) atTop (𝓝 w₂) := by
      have hs := (hsum_lim.comp (hψ.comp hη).tendsto_atTop).sub hw₁
      simpa [w₂] using hs
    refine ⟨w₁, mem_innerLimitingNormalCone_iff_exists_seq.2
        ⟨fun j ↦ a (ψ (η j)), fun j ↦ v₁ (ψ (η j)), fun j ↦ (hv₁ _).1,
          ha_lim.comp (hψ.comp hη).tendsto_atTop, hw₁, fun j ↦ hv₁ _⟩,
      w₂, mem_innerLimitingNormalCone_iff_exists_seq.2
        ⟨fun j ↦ b (ψ (η j)), fun j ↦ v₂ (ψ (η j)), fun j ↦ (hv₂ _).1,
          hb_lim.comp (hψ.comp hη).tendsto_atTop, hw₂, fun j ↦ hv₂ _⟩,
      by simp [w₂]⟩
  · push Not at hbdd
    have hnorm_atTop : Tendsto (fun n ↦ ‖v₁ n‖) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      by_contra! hnot
      have hfreq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ‖v₁ (ψ k)‖ ≤ M := by
        have hstep_sub : ∀ k : ℕ, ∃ n > k, ‖v₁ n‖ ≤ M := fun k ↦ by
          obtain ⟨n, hnk, hnM⟩ := hnot (k + 1)
          exact ⟨n, by omega, hnM.le⟩
        choose next hnext_gt hnext_le using hstep_sub
        let ψ : ℕ → ℕ := Nat.rec (next 0) fun _ p ↦ next p
        exact ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (ψ k), fun k ↦ by
          cases k with
          | zero => exact hnext_le 0
          | succ k => exact hnext_le (ψ k)⟩
      obtain ⟨ψ, hψ_mono, hψ_le⟩ := hfreq
      obtain ⟨k, hk⟩ := hbdd M ψ hψ_mono
      exact (hψ_le k).not_gt hk
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hnorm_atTop.eventually_ge_atTop 1)
    let e₁ : ℕ → H := fun n ↦ ‖v₁ (n + K)‖⁻¹ • v₁ (n + K)
    let e₂ : ℕ → H := fun n ↦ ‖v₁ (n + K)‖⁻¹ • v₂ (n + K)
    have he₁_sphere (n : ℕ) : e₁ n ∈ Metric.sphere (0 : H) 1 := by
      have hpos : 0 < ‖v₁ (n + K)‖ := lt_of_lt_of_le zero_lt_one (hK (n + K) (Nat.le_add_left K n))
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨e, he_sphere, ψ, hψ, he_lim⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq he₁_sphere
    have he_ne0 : e ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at he_sphere
      linarith
    have hinv0 : Tendsto (fun n ↦ ‖v₁ (n + K)‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hnorm_atTop.comp (tendsto_add_atTop_nat K))
    have he₂_lim : Tendsto (fun j ↦ e₂ (ψ j)) atTop (𝓝 (-e)) := by
      have hsub : (fun j ↦ e₂ (ψ j)) =
          fun j ↦ ‖v₁ (ψ j + K)‖⁻¹ • (v₁ (ψ j + K) + v₂ (ψ j + K)) - e₁ (ψ j) :=
        funext fun j ↦ by dsimp [e₁, e₂]; rw [smul_add]; abel
      rw [hsub]
      have hzero : Tendsto (fun j ↦ ‖v₁ (ψ j + K)‖⁻¹ • (v₁ (ψ j + K) + v₂ (ψ j + K)))
          atTop (𝓝 ((0 : ℝ) • v)) :=
        (hinv0.comp hψ.tendsto_atTop).smul
          ((hsum_lim.comp (tendsto_add_atTop_nat K)).comp hψ.tendsto_atTop)
      rw [zero_smul] at hzero
      simpa using hzero.sub he_lim
    have he₁_mem : e ∈ innerLimitingNormalCone Ω₁ xBar :=
      mem_innerLimitingNormalCone_iff_exists_seq.2
        ⟨fun j ↦ a (ψ j + K), fun j ↦ e₁ (ψ j), fun j ↦ (hv₁ _).1,
          ((ha_lim.comp (tendsto_add_atTop_nat K)).comp hψ.tendsto_atTop), he_lim, fun j ↦
            smul_mem_innerFrechetNormalCone (inv_nonneg.2 (norm_nonneg _)) (hv₁ _)⟩
    have he₂_mem : -e ∈ innerLimitingNormalCone Ω₂ xBar :=
      mem_innerLimitingNormalCone_iff_exists_seq.2
        ⟨fun j ↦ b (ψ j + K), fun j ↦ e₂ (ψ j), fun j ↦ (hv₂ _).1,
          ((hb_lim.comp (tendsto_add_atTop_nat K)).comp hψ.tendsto_atTop), he₂_lim, fun j ↦
            smul_mem_innerFrechetNormalCone (inv_nonneg.2 (norm_nonneg _)) (hv₂ _)⟩
    have he_mem_neg : e ∈ -innerLimitingNormalCone Ω₂ xBar := by
      simpa using he₂_mem
    exact False.elim (he_ne0 (mem_singleton_iff.1 (hcq ⟨he₁_mem, he_mem_neg⟩)))

/-- **Finset-indexed normal cone intersection rule** in a finite-dimensional real Hilbert space. -/
theorem innerLimitingNormalCone_biInter_subset {ι : Type*} (s : Finset ι) {Ω : ι → Set H}
    {xBar : H} (hxBar : ∀ i ∈ s, xBar ∈ Ω i)
    (hΩ : ∀ i ∈ s, ∃ r > (0 : ℝ), IsClosed (Ω i ∩ Metric.closedBall xBar r))
    (hcq : ∀ u : ι → H, (∀ i ∈ s, u i ∈ innerLimitingNormalCone (Ω i) xBar) →
      (∑ i ∈ s, u i = 0) → ∀ i ∈ s, u i = 0) :
    ∀ v ∈ innerLimitingNormalCone (⋂ i ∈ s, Ω i) xBar,
      ∃ u : ι → H, (∀ i ∈ s, u i ∈ innerLimitingNormalCone (Ω i) xBar) ∧ ∑ i ∈ s, u i = v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, innerLimitingNormalCone_univ,
      mem_singleton_iff] at hv
    exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hv]⟩
  | @insert a s ha ih =>
    have hx_a : xBar ∈ Ω a := hxBar a (Finset.mem_insert_self a s)
    have hx_s : ∀ i ∈ s, xBar ∈ Ω i := fun i hi ↦ hxBar i (Finset.mem_insert_of_mem hi)
    have hΩ_a := hΩ a (Finset.mem_insert_self a s)
    have hΩ_s : ∀ i ∈ s, ∃ r > (0 : ℝ), IsClosed (Ω i ∩ Metric.closedBall xBar r) :=
      fun i hi ↦ hΩ i (Finset.mem_insert_of_mem hi)
    have hcq_s : ∀ u : ι → H, (∀ i ∈ s, u i ∈ innerLimitingNormalCone (Ω i) xBar) →
        (∑ i ∈ s, u i = 0) → ∀ i ∈ s, u i = 0 := by
      intro u hu hsum i hi
      let u' : ι → H := fun j ↦ if j = a then 0 else u j
      have hu'_a : u' a ∈ innerLimitingNormalCone (Ω a) xBar := by
        dsimp only [u']
        rw [ite_eq_left rfl]
        exact innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
          (zero_mem_innerFrechetNormalCone_iff.2 hx_a)
      have hu'_all : ∀ j ∈ insert a s, u' j ∈ innerLimitingNormalCone (Ω j) xBar := by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hjs
        · exact hu'_a
        · have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simpa [u', hne] using hu j hjs
      have hsum' : ∑ j ∈ insert a s, u' j = 0 := by
        rw [Finset.sum_insert ha]
        simp only [u', ↓reduceIte, zero_add]
        simpa [← hsum] using Finset.sum_congr rfl fun j hjs ↦ by
          have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simp [hne]
      have hzero := hcq u' hu'_all hsum' i (Finset.mem_insert_of_mem hi)
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simpa [u', hne] using hzero
    have hloc_s : ∃ r > (0 : ℝ), IsClosed ((⋂ i ∈ s, Ω i) ∩ Metric.closedBall xBar r) := by
      choose r hr hcl using fun i : s ↦ hΩ_s i.val i.property
      by_cases hs : s.Nonempty
      · have hs_univ : (Finset.univ : Finset s).Nonempty :=
          ⟨⟨hs.choose, hs.choose_spec⟩, Finset.mem_univ _⟩
        let r₀ : ℝ := Finset.univ.inf' hs_univ r
        have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hs_univ).2 fun i _ ↦ hr i
        refine ⟨r₀, hr₀, ?_⟩
        rw [show (⋂ i ∈ s, Ω i) ∩ Metric.closedBall xBar r₀ =
            (⋂ i : s, (Ω i.val ∩ Metric.closedBall xBar (r i))) ∩ Metric.closedBall xBar r₀ by
          ext z
          simp only [mem_inter_iff, mem_iInter, Subtype.forall, Metric.mem_closedBall]
          refine ⟨fun ⟨hzΩ, hzd⟩ ↦ ⟨fun i hi ↦ ⟨hzΩ i hi,
            hzd.trans (Finset.inf'_le r (Finset.mem_univ ⟨i, hi⟩))⟩, hzd⟩,
            fun ⟨hzΩ, hzd⟩ ↦ ⟨fun i hi ↦ (hzΩ i hi).1, hzd⟩⟩]
        exact (isClosed_iInter fun i ↦ hcl i).inter Metric.isClosed_closedBall
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨1, zero_lt_one, ?_⟩
        simp [Metric.isClosed_closedBall]
    have hcq_bin : innerLimitingNormalCone (Ω a) xBar ∩
        (-innerLimitingNormalCone (⋂ i ∈ s, Ω i) xBar) ⊆ {0} := by
      rintro w ⟨hw_a, hw_s⟩
      rw [Set.mem_neg] at hw_s
      obtain ⟨u, hu_mem, hu_sum⟩ := ih hx_s hΩ_s hcq_s (-w) hw_s
      let u' : ι → H := fun j ↦ if j = a then w else u j
      have hu'_mem : ∀ j ∈ insert a s, u' j ∈ innerLimitingNormalCone (Ω j) xBar := by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hjs
        · simpa [u'] using hw_a
        · have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simpa [u', hne] using hu_mem j hjs
      have hu'_sum : ∑ j ∈ insert a s, u' j = 0 := by
        rw [Finset.sum_insert ha]
        have hcongr : ∑ j ∈ s, u' j = ∑ j ∈ s, u j := Finset.sum_congr rfl fun j hjs ↦ by
          have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simp [u', hne]
        rw [hcongr, hu_sum]
        simp [u']
      have hwa0 := hcq u' hu'_mem hu'_sum a (Finset.mem_insert_self a s)
      simpa [u'] using hwa0
    have hinter_eq : (⋂ i ∈ insert a s, Ω i) = Ω a ∩ ⋂ i ∈ s, Ω i := by
      ext z; simp
    intro v hv
    rw [hinter_eq] at hv
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ :=
      innerLimitingNormalCone_inter_subset hΩ_a hloc_s hcq_bin hv
    obtain ⟨u, hu_mem, hu_sum⟩ := ih hx_s hΩ_s hcq_s v₂ hv₂
    refine ⟨fun j ↦ if j = a then v₁ else u j, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hjs
      · simpa using hv₁
      · have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
        simpa [hne] using hu_mem j hjs
    · rw [Finset.sum_insert ha]
      have hcongr : ∑ j ∈ s, (if j = a then v₁ else u j) = ∑ j ∈ s, u j :=
        Finset.sum_congr rfl fun j hjs ↦ by
          have hne : j ≠ a := fun h ↦ ha (h ▸ hjs)
          simp [hne]
      rw [ite_eq_left rfl, hcongr, hu_sum]
      exact hv_eq

/-- **Finite normal cone intersection rule**: for any `[Fintype ι]`, if each `Ω i` is locally
closed at `xBar ∈ ⋂ i, Ω i` and `∑ i, u i = 0` with `u i ∈ innerLimitingNormalCone (Ω i) xBar`
forces `∀ i, u i = 0`, then any `v ∈ innerLimitingNormalCone (⋂ i, Ω i) xBar` decomposes as
`v = ∑ i, u i` with `u i ∈ innerLimitingNormalCone (Ω i) xBar`. -/
theorem innerLimitingNormalCone_iInter_subset {ι : Type*} [Fintype ι] {Ω : ι → Set H}
    {xBar : H} (hxBar : xBar ∈ ⋂ i, Ω i)
    (hΩ : ∀ i, ∃ r > (0 : ℝ), IsClosed (Ω i ∩ Metric.closedBall xBar r))
    (hcq : ∀ u : ι → H, (∀ i, u i ∈ innerLimitingNormalCone (Ω i) xBar) →
      (∑ i, u i = 0) → ∀ i, u i = 0) :
    ∀ v ∈ innerLimitingNormalCone (⋂ i, Ω i) xBar,
      ∃ u : ι → H, (∀ i, u i ∈ innerLimitingNormalCone (Ω i) xBar) ∧ ∑ i, u i = v := by
  intro v hv
  have hv' : v ∈ innerLimitingNormalCone (⋂ i ∈ (Finset.univ : Finset ι), Ω i) xBar := by
    simpa using hv
  obtain ⟨u, hu, hsum⟩ := innerLimitingNormalCone_biInter_subset Finset.univ
    (fun i _ ↦ mem_iInter.1 hxBar i) (fun i _ ↦ hΩ i)
    (fun u hu hsum i _ ↦ hcq u (fun j ↦ hu j (Finset.mem_univ j)) hsum i) v hv'
  exact ⟨u, fun i ↦ hu i (Finset.mem_univ i), hsum⟩

end NormalIntersection

/-! ### Lower Semicontinuous Mordukhovich Sum Rules -/

private noncomputable def epiProdEquiv₁ (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    WithLp 2 (H × WithLp 2 (ℝ × ℝ)) ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (H × ℝ) × ℝ) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.fst, p.snd.fst), p.snd.snd)
  invFun q := WithLp.toLp 2 (q.fst.fst, WithLp.toLp 2 (q.fst.snd, q.snd))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    simp_rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.fst‖ ^ 2 + ‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2 =
      ‖p.fst‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2)
    ring

private noncomputable def epiProdEquiv₂ (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    WithLp 2 (H × WithLp 2 (ℝ × ℝ)) ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (H × ℝ) × ℝ) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.fst, p.snd.snd), p.snd.fst)
  invFun q := WithLp.toLp 2 (q.fst.fst, WithLp.toLp 2 (q.snd, q.fst.snd))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    simp_rw [WithLp.prod_norm_sq_eq_of_L2]
    change (‖p.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2) + ‖p.snd.fst‖ ^ 2 =
      ‖p.fst‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2)
    ring

section LscSumRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma tendsto_summand_toReal_of_sum {f₁ f₂ : H → EReal} {xBar : H} {u : ℕ → H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar) (hf₂ : IsLocallyLowerSemicontinuousAt f₂ xBar)
    (hu : Tendsto u atTop (𝓝 xBar))
    (hfin : ∀ n, f₁ (u n) + f₂ (u n) ≠ ⊥ ∧ f₁ (u n) + f₂ (u n) ≠ ⊤)
    (hval : Tendsto (fun n ↦ (f₁ (u n) + f₂ (u n)).toReal) atTop
      (𝓝 (f₁ xBar + f₂ xBar).toReal)) :
    (∀ᶠ n in atTop, f₁ (u n) ≠ ⊥ ∧ f₁ (u n) ≠ ⊤ ∧ f₂ (u n) ≠ ⊥ ∧ f₂ (u n) ≠ ⊤) ∧
      Tendsto (fun n ↦ (f₁ (u n)).toReal) atTop (𝓝 (f₁ xBar).toReal) ∧
      Tendsto (fun n ↦ (f₂ (u n)).toReal) atTop (𝓝 (f₂ xBar).toReal) := by
  have hbot₁ := hf₁.ne_bot
  have htop₁ := hf₁.ne_top
  have hbot₂ := hf₂.ne_bot
  have htop₂ := hf₂.ne_top
  have hlsc₁ := hf₁.lowerSemicontinuousAt
  have hlsc₂ := hf₂.lowerSemicontinuousAt
  have hsum_x : (f₁ xBar + f₂ xBar).toReal = (f₁ xBar).toReal + (f₂ xBar).toReal := by
    conv_lhs => rw [← EReal.coe_toReal htop₁ hbot₁, ← EReal.coe_toReal htop₂ hbot₂,
      ← EReal.coe_add, EReal.toReal_coe]
  have hlt₁ {δ : ℝ} (hδ : 0 < δ) : (((f₁ xBar).toReal - δ : ℝ) : EReal) < f₁ xBar := by
    conv_rhs => rw [← EReal.coe_toReal htop₁ hbot₁]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hlt₂ {δ : ℝ} (hδ : 0 < δ) : (((f₂ xBar).toReal - δ : ℝ) : EReal) < f₂ xBar := by
    conv_rhs => rw [← EReal.coe_toReal htop₂ hbot₂]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hne_bot : ∀ᶠ n in atTop, f₁ (u n) ≠ ⊥ ∧ f₂ (u n) ≠ ⊥ := by
    filter_upwards [hu.eventually (hlsc₁ _ (hlt₁ zero_lt_one)),
      hu.eventually (hlsc₂ _ (hlt₂ zero_lt_one))] with n hn₁ hn₂
    exact ⟨fun h ↦ by simp [h] at hn₁, fun h ↦ by simp [h] at hn₂⟩
  have hfin_ev : ∀ᶠ n in atTop, f₁ (u n) ≠ ⊥ ∧ f₁ (u n) ≠ ⊤ ∧ f₂ (u n) ≠ ⊥ ∧ f₂ (u n) ≠ ⊤ := by
    filter_upwards [hne_bot] with n ⟨hb₁, hb₂⟩
    refine ⟨hb₁, fun ht₁ ↦ (hfin n).2 ?_, hb₂, fun ht₂ ↦ (hfin n).2 ?_⟩
    · rw [ht₁, EReal.top_add_of_ne_bot hb₂]
    · rw [ht₂, EReal.add_top_of_ne_bot hb₁]
  have hclose : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      |(f₁ (u n)).toReal - (f₁ xBar).toReal| < ε ∧
        |(f₂ (u n)).toReal - (f₂ xBar).toReal| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hfin_ev.and
      ((hu.eventually (hlsc₁ _ (hlt₁ (div_pos hε zero_lt_three)))).and
        ((hu.eventually (hlsc₂ _ (hlt₂ (div_pos hε zero_lt_three)))).and
          (hval.eventually (Metric.ball_mem_nhds _ (div_pos hε zero_lt_three))))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨hb₁, ht₁, hb₂, ht₂⟩, hn₁, hn₂, hnsum⟩ := hN n hn
    have hsum_n : (f₁ (u n) + f₂ (u n)).toReal = (f₁ (u n)).toReal + (f₂ (u n)).toReal := by
      conv_lhs => rw [← EReal.coe_toReal ht₁ hb₁, ← EReal.coe_toReal ht₂ hb₂,
        ← EReal.coe_add, EReal.toReal_coe]
    have h1 : (f₁ xBar).toReal - ε / 3 < (f₁ (u n)).toReal := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal ht₁ hb₁]; exact hn₁
    have h2 : (f₂ xBar).toReal - ε / 3 < (f₂ (u n)).toReal := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal ht₂ hb₂]; exact hn₂
    have h3 := (abs_lt.1 (by simpa [Real.dist_eq, hsum_n, hsum_x] using Metric.mem_ball.1 hnsum)).2
    rw [abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨hfin_ev, Metric.tendsto_atTop.2 fun ε hε ↦ ?_, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hclose ε hε
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).1⟩
  · obtain ⟨N, hN⟩ := hclose ε hε
    exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).2⟩

private lemma lsc_add_epigraph_decomp {f₁ f₂ : H → EReal} {xBar g : H} {c₀ : ℝ}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar)
    (hf₂ : IsLocallyLowerSemicontinuousAt f₂ xBar)
    (hcq : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0})
    {u d : ℕ → H} {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) (hc_lim : Tendsto c atTop (𝓝 c₀))
    (hmem : ∀ n, d n ∈ innerFrechetSubdiff (fun z ↦ f₁ z + f₂ z) (u n))
    (hu : Tendsto u atTop (𝓝 xBar))
    (hval : Tendsto (fun n ↦ (f₁ (u n) + f₂ (u n)).toReal) atTop
      (𝓝 (f₁ xBar + f₂ xBar).toReal))
    (hcd : Tendsto (fun n ↦ c n • d n) atTop (𝓝 g)) :
    ∃ v₁ v₂ : H, v₁ + v₂ = g ∧
      WithLp.toLp 2 (v₁, -c₀) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₁)
        (WithLp.toLp 2 (xBar, (f₁ xBar).toReal)) ∧
      WithLp.toLp 2 (v₂, -c₀) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₂)
        (WithLp.toLp 2 (xBar, (f₂ xBar).toReal)) := by
  let W := WithLp 2 (H × WithLp 2 (ℝ × ℝ))
  let e₁ := epiProdEquiv₁ H
  let e₂ := epiProdEquiv₂ H
  let E₁ : Set W := e₁ ⁻¹' (WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' epigraph f₁) ×ˢ (Set.univ : Set ℝ)))
  let E₂ : Set W := e₂ ⁻¹' (WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' epigraph f₂) ×ˢ (Set.univ : Set ℝ)))
  let pBar : W := WithLp.toLp 2 (xBar, WithLp.toLp 2 ((f₁ xBar).toReal, (f₂ xBar).toReal))
  have hloc_epi (f : H → EReal) (hf : IsLocallyLowerSemicontinuousAt f xBar) :
      ∃ r > (0 : ℝ), IsClosed ((WithLp.ofLp ⁻¹' epigraph f : Set (WithLp 2 (H × ℝ))) ∩
        Metric.closedBall (WithLp.toLp 2 (xBar, (f xBar).toReal)) r) := by
    obtain ⟨_, _, ε₀, hε₀, hcl⟩ := isLocallyLowerSemicontinuousAt_iff_isClosed_epigraph_inter.1 hf
    refine ⟨ε₀, hε₀, ?_⟩
    let e : WithLp 2 (H × ℝ) ≃L[ℝ] H × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
    have hcb : (WithLp.ofLp ⁻¹' epigraph f : Set (WithLp 2 (H × ℝ))) ∩
          Metric.closedBall (WithLp.toLp 2 (xBar, (f xBar).toReal)) ε₀ =
        (e ⁻¹' (epigraph f ∩ (Metric.closedBall xBar ε₀ ×ˢ Metric.closedBall (f xBar).toReal ε₀))) ∩
          Metric.closedBall (WithLp.toLp 2 (xBar, (f xBar).toReal)) ε₀ := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_prod, Metric.mem_closedBall, dist_eq_norm]
      refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨⟨hp1, ?_, ?_⟩, hp2⟩, fun ⟨⟨hp1, _⟩, hp2⟩ ↦ ⟨hp1, hp2⟩⟩
      · exact (norm_prodLp_fst_le (p - WithLp.toLp 2 (xBar, (f xBar).toReal))).trans hp2
      · exact (norm_prodLp_snd_le (p - WithLp.toLp 2 (xBar, (f xBar).toReal))).trans hp2
    rw [hcb]
    exact (hcl.preimage e.continuous).inter Metric.isClosed_closedBall
  have hloc_prod (f : H → EReal) (hf : IsLocallyLowerSemicontinuousAt f xBar)
      (e : W ≃ₗᵢ[ℝ] WithLp 2 (WithLp 2 (H × ℝ) × ℝ))
      (he_pt : (e pBar).fst = WithLp.toLp 2 (xBar, (f xBar).toReal)) :
      ∃ r > (0 : ℝ), IsClosed ((e ⁻¹' (WithLp.ofLp ⁻¹'
        ((WithLp.ofLp ⁻¹' epigraph f) ×ˢ (Set.univ : Set ℝ)))) ∩
          Metric.closedBall pBar r) := by
    obtain ⟨ε₀, hε₀, hcl⟩ := hloc_epi f hf
    refine ⟨ε₀, hε₀, ?_⟩
    let S : Set (WithLp 2 (WithLp 2 (H × ℝ) × ℝ)) :=
      WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' epigraph f) ×ˢ Set.univ)
    have hsub_eq : (e ⁻¹' S) ∩ Metric.closedBall pBar ε₀ =
        (e ⁻¹' (S ∩ Metric.closedBall (e pBar) ε₀)) ∩ Metric.closedBall pBar ε₀ := by
      ext p; simp [S, Metric.mem_closedBall, dist_eq_norm]
    have hS_cl : IsClosed (S ∩ Metric.closedBall (e pBar) ε₀) := by
      rw [show S ∩ Metric.closedBall (e pBar) ε₀ =
          (WithLp.ofLp ⁻¹' (((WithLp.ofLp ⁻¹' epigraph f) ∩
            Metric.closedBall (WithLp.toLp 2 (xBar, (f xBar).toReal)) ε₀) ×ˢ Set.univ)) ∩
            Metric.closedBall (e pBar) ε₀ by
        ext q
        simp only [S, mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true,
          Metric.mem_closedBall, ← he_pt, dist_eq_norm]
        exact ⟨fun ⟨hq1, hq2⟩ ↦ ⟨⟨hq1, (norm_prodLp_fst_le (q - e pBar)).trans hq2⟩, hq2⟩,
          fun ⟨⟨hq1, _⟩, hq2⟩ ↦ ⟨hq1, hq2⟩⟩]
      exact ((hcl.prod isClosed_univ).preimage (WithLp.prod_continuous_ofLp 2 _ _)).inter
        Metric.isClosed_closedBall
    rw [hsub_eq]
    exact (hS_cl.preimage e.continuous).inter Metric.isClosed_closedBall
  have hloc₁ := hloc_prod f₁ hf₁ e₁ rfl
  have hloc₂ := hloc_prod f₂ hf₂ e₂ rfl
  have hN₁_iff (q : W) : q ∈ innerLimitingNormalCone E₁ pBar ↔ q.snd.snd = 0 ∧
      WithLp.toLp 2 (q.fst, q.snd.fst) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₁)
        (WithLp.toLp 2 (xBar, (f₁ xBar).toReal)) := by
    rw [show E₁ = e₁ ⁻¹' _ from rfl, mem_innerLimitingNormalCone_comp_linearIsometryEquiv e₁,
      mem_innerLimitingNormalCone_prodLp_iff, innerLimitingNormalCone_univ, mem_singleton_iff,
      and_comm]
    rfl
  have hN₂_iff (q : W) : q ∈ innerLimitingNormalCone E₂ pBar ↔ q.snd.fst = 0 ∧
      WithLp.toLp 2 (q.fst, q.snd.snd) ∈ innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph f₂)
        (WithLp.toLp 2 (xBar, (f₂ xBar).toReal)) := by
    rw [show E₂ = e₂ ⁻¹' _ from rfl, mem_innerLimitingNormalCone_comp_linearIsometryEquiv e₂,
      mem_innerLimitingNormalCone_prodLp_iff, innerLimitingNormalCone_univ, mem_singleton_iff,
      and_comm]
    rfl
  have hcq_W : innerLimitingNormalCone E₁ pBar ∩ (-innerLimitingNormalCone E₂ pBar) ⊆ {0} := by
    rintro q ⟨hq₁, hq₂⟩
    rw [hN₁_iff] at hq₁
    rw [Set.mem_neg, hN₂_iff] at hq₂
    have hs₂ : q.snd.snd = 0 := hq₁.1
    have hs₁ : q.snd.fst = 0 := by
      have h := hq₂.1
      change -q.snd.fst = 0 at h
      exact neg_eq_zero.1 h
    have hhor₁ : q.fst ∈ innerHorizonSubdiff f₁ xBar :=
      (mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hf₁).2
        (by simpa [hs₁] using hq₁.2)
    have hhor₂ : -q.fst ∈ innerHorizonSubdiff f₂ xBar := by
      refine (mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hf₂).2 ?_
      have hq₂' := hq₂.2
      change WithLp.toLp 2 (-q.fst, -q.snd.snd) ∈ _ at hq₂'
      simpa [hs₂] using hq₂'
    have hqfst : q.fst = 0 := mem_singleton_iff.1 (hcq ⟨hhor₁, by simpa using hhor₂⟩)
    rw [mem_singleton_iff]
    exact congrArg (WithLp.toLp 2)
      (Prod.ext hqfst (congrArg (WithLp.toLp 2) (Prod.ext hs₁ hs₂)))
  obtain ⟨hfin_ev, hval₁, hval₂⟩ := tendsto_summand_toReal_of_sum hf₁ hf₂ hu
    (fun n ↦ ⟨(hmem n).1, (hmem n).2.1⟩) hval
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfin_ev
  let p : ℕ → W := fun n ↦ WithLp.toLp 2
    (u (n + N), WithLp.toLp 2 ((f₁ (u (n + N))).toReal, (f₂ (u (n + N))).toReal))
  let qseq : ℕ → W := fun n ↦ WithLp.toLp 2
    (c (n + N) • d (n + N), WithLp.toLp 2 (-c (n + N), -c (n + N)))
  have hp_mem (n : ℕ) : p n ∈ E₁ ∩ E₂ := by
    obtain ⟨_, ht₁, _, ht₂⟩ := hN (n + N) (Nat.le_add_left N n)
    exact ⟨⟨mem_epigraph_iff.2 (EReal.le_coe_toReal ht₁), trivial⟩,
      ⟨mem_epigraph_iff.2 (EReal.le_coe_toReal ht₂), trivial⟩⟩
  have hq_mem (n : ℕ) : qseq n ∈ innerFrechetNormalCone (E₁ ∩ E₂) (p n) := by
    rw [mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hp_mem n, fun ε hε ↦ ?_⟩
    have hc_n : 0 < c (n + N) := hc_pos (n + N)
    obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hmem (n + N))).2.2
      (ε / c (n + N)) (div_pos hε hc_n)
    refine ⟨δ, hδ, fun y hy hnorm ↦ ?_⟩
    have hnorm_fst : ‖y.fst - u (n + N)‖ ≤ ‖y - p n‖ := by
      have h1 := norm_prodLp_fst_le (y - p n)
      rwa [WithLp.sub_fst] at h1
    have hsub_le := hball y.fst (hnorm_fst.trans_lt hnorm)
    obtain ⟨hb₁, ht₁, hb₂, ht₂⟩ := hN (n + N) (Nat.le_add_left N n)
    have hsum_eq : (f₁ (u (n + N)) + f₂ (u (n + N))).toReal =
        (f₁ (u (n + N))).toReal + (f₂ (u (n + N))).toReal := by
      conv_lhs => rw [← EReal.coe_toReal ht₁ hb₁, ← EReal.coe_toReal ht₂ hb₂,
        ← EReal.coe_add, EReal.toReal_coe]
    have hy₁ : f₁ y.fst ≤ (y.snd.fst : EReal) := hy.1.1
    have hy₂ : f₂ y.fst ≤ (y.snd.snd : EReal) := hy.2.1
    have hepi_sum : f₁ y.fst + f₂ y.fst ≤ ((y.snd.fst + y.snd.snd : ℝ) : EReal) := by
      rw [EReal.coe_add]; exact add_le_add hy₁ hy₂
    have hreal := EReal.coe_le_coe_iff.1 (hsub_le.trans hepi_sum)
    rw [hsum_eq] at hreal
    have hmul := mul_le_mul_of_nonneg_left hreal hc_n.le
    have hinner_eq : ⟪qseq n, y - p n⟫_ℝ = c (n + N) * ⟪d (n + N), y.fst - u (n + N)⟫_ℝ -
        c (n + N) * (y.snd.fst - (f₁ (u (n + N))).toReal) -
        c (n + N) * (y.snd.snd - (f₂ (u (n + N))).toReal) := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      have h1 : (y - p n).ofLp.1 = y.fst - u (n + N) := WithLp.sub_fst y (p n)
      have h2 : (y - p n).ofLp.2.ofLp.1 = y.snd.fst - (f₁ (u (n + N))).toReal :=
        WithLp.sub_fst y.snd (p n).snd |>.trans (by simp [p])
      have h3 : (y - p n).ofLp.2.ofLp.2 = y.snd.snd - (f₂ (u (n + N))).toReal :=
        WithLp.sub_snd y.snd (p n).snd |>.trans (by simp [p])
      simp only [qseq, real_inner_smul_left, RCLike.inner_apply, conj_trivial]
      rw [h1, h2, h3]
      ring
    have herr : c (n + N) * ((ε / c (n + N)) * ‖y.fst - u (n + N)‖) ≤ ε * ‖y - p n‖ := by
      have hcalc : c (n + N) * ((ε / c (n + N)) * ‖y.fst - u (n + N)‖) =
          ε * ‖y.fst - u (n + N)‖ := by field_simp [hc_n.ne']
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left hnorm_fst hε.le
    linarith
  have hp_lim : Tendsto p atTop (𝓝 pBar) := by
    have h1 := hu.comp (tendsto_add_atTop_nat N)
    have h2 := (hval₁.comp (tendsto_add_atTop_nat N)).prodMk_nhds
      (hval₂.comp (tendsto_add_atTop_nat N))
    exact (WithLp.prod_continuous_toLp 2 H (WithLp 2 (ℝ × ℝ))).continuousAt.tendsto.comp
      (h1.prodMk_nhds ((WithLp.prod_continuous_toLp 2 ℝ ℝ).continuousAt.tendsto.comp h2))
  have hq_lim : Tendsto qseq atTop (𝓝 (WithLp.toLp 2 (g, WithLp.toLp 2 (-c₀, -c₀)))) := by
    have h1 := hcd.comp (tendsto_add_atTop_nat N)
    have h2 := ((hc_lim.comp (tendsto_add_atTop_nat N)).neg).prodMk_nhds
      ((hc_lim.comp (tendsto_add_atTop_nat N)).neg)
    exact (WithLp.prod_continuous_toLp 2 H (WithLp 2 (ℝ × ℝ))).continuousAt.tendsto.comp
      (h1.prodMk_nhds ((WithLp.prod_continuous_toLp 2 ℝ ℝ).continuousAt.tendsto.comp h2))
  have hq_norm_lim : WithLp.toLp 2 (g, WithLp.toLp 2 (-c₀, -c₀)) ∈
      innerLimitingNormalCone (E₁ ∩ E₂) pBar :=
    mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨p, qseq, hp_mem, hp_lim, hq_lim, hq_mem⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ :=
    innerLimitingNormalCone_inter_subset hloc₁ hloc₂ hcq_W hq_norm_lim
  rw [hN₁_iff] at hw₁
  rw [hN₂_iff] at hw₂
  have hw_fst : w₁.fst + w₂.fst = g := by
    have h := congrArg WithLp.fst hw_eq
    rwa [WithLp.add_fst] at h
  have hw_s₁ : w₁.snd.fst = -c₀ := by
    have h := congrArg (fun q : W ↦ q.snd.fst) hw_eq
    have h' : w₁.snd.fst + w₂.snd.fst = -c₀ := by
      rwa [WithLp.add_snd, WithLp.add_fst] at h
    simpa [hw₂.1] using h'
  have hw_s₂ : w₂.snd.snd = -c₀ := by
    have h := congrArg (fun q : W ↦ q.snd.snd) hw_eq
    have h' : w₁.snd.snd + w₂.snd.snd = -c₀ := by
      rwa [WithLp.add_snd, WithLp.add_snd] at h
    simpa [hw₁.1] using h'
  exact ⟨w₁.fst, w₂.fst, hw_fst, hw_s₁ ▸ hw₁.2, hw_s₂ ▸ hw₂.2⟩

/-- **Lower semicontinuous Mordukhovich limiting sum rule**: if `f₁, f₂ : H → EReal` are locally
lower semicontinuous at `xBar` and satisfy
`innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}`, then
`innerLimitingSubdiff (f₁ + f₂) xBar ⊆ innerLimitingSubdiff f₁ xBar + innerLimitingSubdiff f₂ xBar`.
-/
theorem innerLimitingSubdiff_add_subset_of_horizon {f₁ f₂ : H → EReal} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar)
    (hf₂ : IsLocallyLowerSemicontinuousAt f₂ xBar)
    (hcq : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}) :
    innerLimitingSubdiff (fun z ↦ f₁ z + f₂ z) xBar ⊆
      innerLimitingSubdiff f₁ xBar + innerLimitingSubdiff f₂ xBar := by
  intro g hg
  rcases mem_innerLimitingSubdiff_iff_exists_seq.1 hg with ⟨_, _, u, d, hmem, hu, hval, hd⟩
  obtain ⟨v₁, v₂, hv_sum, hv₁, hv₂⟩ := lsc_add_epigraph_decomp hf₁ hf₂ hcq (c := fun _ ↦ (1 : ℝ))
    (c₀ := 1) (fun _ ↦ zero_lt_one) tendsto_const_nhds hmem hu hval (by simpa using hd)
  refine ⟨v₁, ?_, v₂, ?_, hv_sum⟩
  · exact (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (EReal.coe_toReal hf₁.ne_top hf₁.ne_bot).symm).2 hv₁
  · exact (mem_innerLimitingSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph
      (EReal.coe_toReal hf₂.ne_top hf₂.ne_bot).symm).2 hv₂

/-- **Lower semicontinuous Mordukhovich horizon sum rule**: if `f₁, f₂ : H → EReal` are locally
lower semicontinuous at `xBar` and satisfy
`innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}`, then
`innerHorizonSubdiff (f₁ + f₂) xBar ⊆ innerHorizonSubdiff f₁ xBar + innerHorizonSubdiff f₂ xBar`.
-/
theorem innerHorizonSubdiff_add_subset_of_horizon {f₁ f₂ : H → EReal} {xBar : H}
    (hf₁ : IsLocallyLowerSemicontinuousAt f₁ xBar)
    (hf₂ : IsLocallyLowerSemicontinuousAt f₂ xBar)
    (hcq : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}) :
    innerHorizonSubdiff (fun z ↦ f₁ z + f₂ z) xBar ⊆
      innerHorizonSubdiff f₁ xBar + innerHorizonSubdiff f₂ xBar := by
  intro g hg
  rcases mem_innerHorizonSubdiff_iff_exists_seq.1 hg with
    ⟨_, _, u, d, t, ht_pos, ht0, hmem, hu, hval, htd⟩
  obtain ⟨v₁, v₂, hv_sum, hv₁, hv₂⟩ := lsc_add_epigraph_decomp hf₁ hf₂ hcq
    ht_pos ht0 hmem hu hval htd
  exact ⟨v₁,
    (mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hf₁).2
      (by simpa using hv₁),
    v₂,
    (mem_innerHorizonSubdiff_iff_prodLp_mem_innerLimitingNormalCone_epigraph hf₂).2
      (by simpa using hv₂),
    hv_sum⟩

/-- Global lower semicontinuous version of `innerLimitingSubdiff_add_subset_of_horizon`. -/
theorem innerLimitingSubdiff_add_subset_of_lowerSemicontinuous {f₁ f₂ : H → EReal} {xBar : H}
    (hf₁ : LowerSemicontinuous f₁) (hf₁_bot : f₁ xBar ≠ ⊥) (hf₁_top : f₁ xBar ≠ ⊤)
    (hf₂ : LowerSemicontinuous f₂) (hf₂_bot : f₂ xBar ≠ ⊥) (hf₂_top : f₂ xBar ≠ ⊤)
    (hcq : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}) :
    innerLimitingSubdiff (fun z ↦ f₁ z + f₂ z) xBar ⊆
      innerLimitingSubdiff f₁ xBar + innerLimitingSubdiff f₂ xBar :=
  innerLimitingSubdiff_add_subset_of_horizon
    (hf₁.isLocallyLowerSemicontinuousAt hf₁_bot hf₁_top)
    (hf₂.isLocallyLowerSemicontinuousAt hf₂_bot hf₂_top) hcq

/-- Global lower semicontinuous version of `innerHorizonSubdiff_add_subset_of_horizon`. -/
theorem innerHorizonSubdiff_add_subset_of_lowerSemicontinuous {f₁ f₂ : H → EReal} {xBar : H}
    (hf₁ : LowerSemicontinuous f₁) (hf₁_bot : f₁ xBar ≠ ⊥) (hf₁_top : f₁ xBar ≠ ⊤)
    (hf₂ : LowerSemicontinuous f₂) (hf₂_bot : f₂ xBar ≠ ⊥) (hf₂_top : f₂ xBar ≠ ⊤)
    (hcq : innerHorizonSubdiff f₁ xBar ∩ (-innerHorizonSubdiff f₂ xBar) ⊆ {0}) :
    innerHorizonSubdiff (fun z ↦ f₁ z + f₂ z) xBar ⊆
      innerHorizonSubdiff f₁ xBar + innerHorizonSubdiff f₂ xBar :=
  innerHorizonSubdiff_add_subset_of_horizon
    (hf₁.isLocallyLowerSemicontinuousAt hf₁_bot hf₁_top)
    (hf₂.isLocallyLowerSemicontinuousAt hf₂_bot hf₂_top) hcq

/-- **Extended-real finite horizon sum rule** (Mordukhovich Thm. 3.36, horizon part): for
`l₀ : ι`, if `f l₀` is locally lower semicontinuous at `xBar` and all `f l` (`l ≠ l₀`) agree near
`xBar` with locally Lipschitz real functions, then
`innerHorizonSubdiff (fun z ↦ ∑ l, f l z) xBar ⊆ ∑ l, innerHorizonSubdiff (f l) xBar`. -/
theorem innerHorizonSubdiff_sum_ereal_subset {ι : Type*} [Fintype ι] (l₀ : ι)
    {f : ι → H → EReal} {xBar : H}
    (hf₀ : IsLocallyLowerSemicontinuousAt (f l₀) xBar)
    (hf_lip : ∀ l ≠ l₀, ∃ g : H → ℝ,
      IsLocallyLipschitzAt g xBar ∧ ∀ᶠ z in 𝓝 xBar, f l z = (g z : EReal)) :
    innerHorizonSubdiff (fun z ↦ ∑ l : ι, f l z) xBar ⊆
      ∑ l : ι, innerHorizonSubdiff (f l) xBar := by
  classical
  have hex : ∀ l : ι, ∃ g : H → ℝ,
      (l ≠ l₀ → IsLocallyLipschitzAt g xBar ∧ ∀ᶠ z in 𝓝 xBar, f l z = (g z : EReal)) :=
    fun l ↦ by
      by_cases h : l = l₀
      · exact ⟨fun _ ↦ 0, fun hl ↦ absurd h hl⟩
      · obtain ⟨g, hlip, hev⟩ := hf_lip l h; exact ⟨g, fun _ ↦ ⟨hlip, hev⟩⟩
  choose g hg using hex
  let s : Finset ι := Finset.univ.erase l₀
  have hs_lip : ∀ l ∈ s, IsLocallyLipschitzAt (g l) xBar := fun l hl ↦
    (hg l (Finset.ne_of_mem_erase hl)).1
  have hsum_lip := isLocallyLipschitzAt_finset_sum_local hs_lip
  let gsum : H → ℝ := fun z ↦ ∑ l ∈ s, g l z
  have hhor_gsum : innerHorizonSubdiff (fun z ↦ (gsum z : EReal)) xBar = {0} := by
    ext v
    rw [mem_innerHorizonSubdiff_iff, horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt
      hsum_lip, mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ext_inner_right ℝ fun u ↦ by simpa using DFunLike.congr_fun h u,
      fun h ↦ by simp [h]⟩
  have hs_eq : (fun z ↦ ∑ l : ι, f l z) =ᶠ[𝓝 xBar] fun z ↦ f l₀ z + (gsum z : EReal) := by
    have hall : ∀ᶠ z in 𝓝 xBar, ∀ l ∈ s, f l z = (g l z : EReal) :=
      (Filter.eventually_all_finset s).2 fun l hl ↦ (hg l (Finset.ne_of_mem_erase hl)).2
    filter_upwards [hall] with z hz
    rw [← Finset.add_sum_erase Finset.univ (fun l ↦ f l z) (Finset.mem_univ l₀),
      ereal_coe_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦ hz l hl
  intro v hv
  rw [innerHorizonSubdiff_congr_nhds hs_eq] at hv
  have hcq : innerHorizonSubdiff (f l₀) xBar ∩
      (-innerHorizonSubdiff (fun z ↦ (gsum z : EReal)) xBar) ⊆ {0} := by
    intro w ⟨_, hw⟩
    rw [Set.mem_neg, hhor_gsum, mem_singleton_iff, neg_eq_zero] at hw
    simp [hw]
  obtain ⟨v₀, hv₀, vs, hvs, hv_eq⟩ := innerHorizonSubdiff_add_subset_of_horizon
    hf₀ hsum_lip.isLocallyLowerSemicontinuousAt_coe hcq hv
  rw [hhor_gsum, mem_singleton_iff] at hvs
  have hvs' : (0 : H) ∈ ∑ l ∈ s, innerHorizonSubdiff (f l) xBar := by
    have hzero_l : ∀ l ∈ s, (0 : H) ∈ innerHorizonSubdiff (f l) xBar := fun l hl ↦ by
      have hl_eq := (hg l (Finset.ne_of_mem_erase hl)).2
      rw [innerHorizonSubdiff_congr_nhds hl_eq, mem_innerHorizonSubdiff_iff, map_zero,
        horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt (hs_lip l hl)]
      rfl
    have hsum_zero : ∀ t : Finset ι, (∀ l ∈ t, (0 : H) ∈ innerHorizonSubdiff (f l) xBar) →
        (0 : H) ∈ ∑ l ∈ t, innerHorizonSubdiff (f l) xBar := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, ← add_zero (0 : H)]
        exact Set.add_mem_add (ht a (Finset.mem_insert_self a t))
          (ih fun l hl ↦ ht l (Finset.mem_insert_of_mem hl))
    exact hsum_zero s hzero_l
  rw [← Finset.add_sum_erase Finset.univ (fun l ↦ innerHorizonSubdiff (f l) xBar)
    (Finset.mem_univ l₀)]
  change v₀ + vs = v at hv_eq
  rw [← hv_eq, hvs]
  exact Set.add_mem_add hv₀ hvs'

end LscSumRule

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for `innerLimitingNormalCone_inter_subset`: intersecting
`[0, ∞) × ℝ` with `ℝ × [0, ∞)` at `(0, 0)` satisfies the normal qualification condition. -/
theorem exists_nontrivial_innerLimitingNormalCone_inter :
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0}
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1}
    innerLimitingNormalCone (Ω₁ ∩ Ω₂) 0 ⊆
      innerLimitingNormalCone Ω₁ 0 + innerLimitingNormalCone Ω₂ 0 := by
  dsimp only
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0}
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1}
  have h0₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω₁ := by simp [Ω₁]
  have h0₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω₂ := by simp [Ω₂]
  have hconv₁ : Convex ℝ Ω₁ := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hconv₂ : Convex ℝ Ω₂ := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ (a • x + b • y) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hcl₁ : IsClosed Ω₁ := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have hcl₂ : IsClosed Ω₂ := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
  refine innerLimitingNormalCone_inter_subset
    ⟨1, zero_lt_one, hcl₁.inter Metric.isClosed_closedBall⟩
    ⟨1, zero_lt_one, hcl₂.inter Metric.isClosed_closedBall⟩ ?_
  rintro v ⟨hv₁, hv₂⟩
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex hconv₁ h0₁,
    mem_frechetNormalCone_iff_of_convex hconv₁ h0₁] at hv₁
  rw [Set.mem_neg, mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex hconv₂ h0₂,
    mem_frechetNormalCone_iff_of_convex hconv₂ h0₂] at hv₂
  have hv0 : v 0 = 0 := by
    have hpos := hv₁ (EuclideanSpace.single (0 : Fin 2) 1) (by simp [Ω₁])
    have hneg := hv₂ (EuclideanSpace.single (0 : Fin 2) 1) (by simp [Ω₂])
    simp only [sub_zero, innerSL_apply_apply, map_neg, neg_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hpos hneg
    linarith
  have hv1 : v 1 = 0 := by
    have hpos := hv₂ (EuclideanSpace.single (1 : Fin 2) 1) (by simp [Ω₂])
    have hneg := hv₁ (EuclideanSpace.single (1 : Fin 2) 1) (by simp [Ω₁])
    simp only [sub_zero, innerSL_apply_apply, map_neg, neg_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul] at hpos hneg
    linarith
  rw [mem_singleton_iff]
  ext i; fin_cases i <;> simp [hv0, hv1]

/-- `[Nontrivial]` sharpness witness for `innerLimitingNormalCone_inter_subset`: without normal
qualification, intersecting `Ω₁ = {(x, y) | x² ≤ y}` and `Ω₂ = {(x, y) | y ≤ -x²}` at `(0, 0)`
gives `Ω₁ ∩ Ω₂ = {(0, 0)}` with `(1, 0) ∈ N(0; Ω₁ ∩ Ω₂) \ (N(0; Ω₁) + N(0; Ω₂))`. -/
theorem exists_nontrivial_not_innerLimitingNormalCone_inter_of_not_cq :
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ^ 2 ≤ p 1}
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ -(p 0 ^ 2)}
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ innerLimitingNormalCone (Ω₁ ∩ Ω₂) 0 ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉
        innerLimitingNormalCone Ω₁ 0 + innerLimitingNormalCone Ω₂ 0 := by
  dsimp only
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ^ 2 ≤ p 1}
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ -(p 0 ^ 2)}
  have hinter : Ω₁ ∩ Ω₂ = {(0 : EuclideanSpace ℝ (Fin 2))} := by
    ext p
    simp only [Ω₁, Ω₂, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0)]
      have hp1 : p 1 = 0 := by linarith [sq_nonneg (p 0)]
      ext i; fin_cases i <;> simp [hp0, hp1]
    · intro h; subst h; simp
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ innerLimitingNormalCone (Ω₁ ∩ Ω₂) 0 := by
    rw [hinter, innerLimitingNormalCone_singleton_self]; trivial
  have h_fst0 : ∀ (v : EuclideanSpace ℝ (Fin 2)),
      (∀ y ∈ Ω₁, ⟪v, y⟫_ℝ ≤ 0) → v 0 = 0 := fun v hv ↦ by
    have hle : ∀ t : ℝ, t * v 0 + t ^ 2 * v 1 ≤ 0 := fun t ↦ by
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t ^ 2]
      have hy : y ∈ Ω₁ := by simp [Ω₁, y]
      have h1 := hv y hy
      simpa [y, PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h1
    by_contra hv0
    let t : ℝ := v 0 / (|v 1| + 1)
    have ht_pos : 0 < |v 1| + 1 := by positivity
    have htest := hle t
    have hlin : t * v 0 = v 0 ^ 2 / (|v 1| + 1) := by dsimp [t]; ring
    have hquad : -(v 0 ^ 2 / (|v 1| + 1) ^ 2) * |v 1| ≤ t ^ 2 * v 1 := by
      have h1 : -|v 1| ≤ v 1 := neg_abs_le _
      have htsq : t ^ 2 = v 0 ^ 2 / (|v 1| + 1) ^ 2 := by
        dsimp [t]; field_simp [ht_pos.ne']
      rw [htsq]
      have hnn : 0 ≤ v 0 ^ 2 / (|v 1| + 1) ^ 2 := by positivity
      nlinarith
    have hsum : v 0 ^ 2 / (|v 1| + 1) ^ 2 ≤ t * v 0 + t ^ 2 * v 1 := by
      calc v 0 ^ 2 / (|v 1| + 1) ^ 2
          = v 0 ^ 2 / (|v 1| + 1) - (v 0 ^ 2 / (|v 1| + 1) ^ 2) * |v 1| := by
            field_simp [ht_pos.ne']; ring
        _ ≤ t * v 0 + t ^ 2 * v 1 := by linarith
    have hpos : 0 < v 0 ^ 2 / (|v 1| + 1) ^ 2 :=
      div_pos (sq_pos_iff.2 hv0) (sq_pos_iff.2 ht_pos.ne')
    linarith
  have hconv₁ : Convex ℝ Ω₁ := fun x hx y hy a b ha hb hab ↦ by
    change (a • x + b • y) 0 ^ 2 ≤ (a • x + b • y) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx' : x 0 ^ 2 ≤ x 1 := hx
    have hy' : y 0 ^ 2 ≤ y 1 := hy
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb,
      mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
  have hconv₂ : Convex ℝ Ω₂ := fun x hx y hy a b ha hb hab ↦ by
    change (a • x + b • y) 1 ≤ -((a • x + b • y) 0 ^ 2)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx' : x 1 ≤ -(x 0 ^ 2) := hx
    have hy' : y 1 ≤ -(y 0 ^ 2) := hy
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb,
      mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
  refine ⟨hmem, fun ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ ↦ ?_⟩
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex hconv₁ (by simp [Ω₁]),
    mem_frechetNormalCone_iff_of_convex hconv₁ (by simp [Ω₁])] at hv₁
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex hconv₂ (by simp [Ω₂]),
    mem_frechetNormalCone_iff_of_convex hconv₂ (by simp [Ω₂])] at hv₂
  have hv₁0 : v₁ 0 = 0 := h_fst0 v₁ fun y hy ↦ by simpa using hv₁ y hy
  have hv₂0 : v₂ 0 = 0 := by
    have hneg0 : (-v₂) 0 = 0 := h_fst0 (-v₂) fun y hy ↦ by
      have hy' : -y ∈ Ω₂ := by
        dsimp [Ω₁, Ω₂] at hy ⊢
        linarith
      have h1 := hv₂ (-y) hy'
      simpa [inner_neg_left, inner_neg_right] using h1
    simpa using hneg0
  have h0 : (v₁ + v₂) 0 = 0 := by simp [hv₁0, hv₂0]
  change v₁ + v₂ = _ at hv_eq
  rw [hv_eq] at h0
  simp at h0

end Witnesses

end VariationalAnalysis
