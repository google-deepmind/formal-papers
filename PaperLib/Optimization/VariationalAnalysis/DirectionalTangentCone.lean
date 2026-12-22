/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalNormalExt
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Directional Regular Tangent Cones and Second-Order Tangent Invariance

Directional regular (Clarke) tangent cones and supplementary invariance properties of contingent
and outer second-order tangent sets in real seminormed and inner product spaces, building on
`VariationalAnalysis.secondOrderTangentSet` from
`PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent`:

1. **Local and cone invariance**: neighborhood agreement and positive cone-scaling invariance for
   `posTangentConeAt`, plus directional scaling, lineality shift, neighborhood agreement, and cone
   formulas for `secondOrderTangentSet`.
2. **Directional regular (Clarke) tangent cone (`dirClarkeTangentCone`)**: sequential and metric
   `ε`-`δ` characterizations, closedness, positive homogeneity, directional scaling, translation
   and lineality invariance, finite-dimensional `clarkeTangentCone` inclusion and `w = 0` equality,
   convexity for closed sets, and directional addition invariance on
   `posTangentConeAt (posTangentConeAt S z) w` and `secondOrderTangentSet S z w`.
3. **Nontrivial witnesses**: `parabolaEpiSet` and `coordAxesSet` directional regularity separation.

## Main declarations

- `VariationalAnalysis.posTangentConeAt_congr_nhds`,
  `VariationalAnalysis.posTangentConeAt_cone_smul`,
  `VariationalAnalysis.mem_secondOrderTangentSet_smul_iff`,
  `VariationalAnalysis.secondOrderTangentSet_add_mem_linealitySpace`,
  `VariationalAnalysis.secondOrderTangentSet_congr_nhds`,
  `VariationalAnalysis.secondOrderTangentSet_cone_zero`,
  `VariationalAnalysis.secondOrderTangentSet_translated_cone`.
- `VariationalAnalysis.dirClarkeTangentCone`,
  `VariationalAnalysis.dirClarkeTangentCone_def`,
  `VariationalAnalysis.mem_dirClarkeTangentCone_iff`,
  `VariationalAnalysis.mem_dirClarkeTangentCone_iff_exists_pos`,
  `VariationalAnalysis.dirClarkeTangentCone_of_notMem_posTangentConeAt`,
  `VariationalAnalysis.zero_mem_dirClarkeTangentCone_iff`,
  `VariationalAnalysis.isClosed_dirClarkeTangentCone`,
  `VariationalAnalysis.smul_mem_dirClarkeTangentCone`,
  `VariationalAnalysis.dirClarkeTangentCone_smul_of_pos`,
  `VariationalAnalysis.dirClarkeTangentCone_translate`,
  `VariationalAnalysis.dirClarkeTangentCone_add_mem_linealitySpace`,
  `VariationalAnalysis.clarkeTangentCone_subset_dirClarkeTangentCone`,
  `VariationalAnalysis.dirClarkeTangentCone_zero_eq_clarkeTangentCone`,
  `VariationalAnalysis.add_mem_dirClarkeTangentCone`,
  `VariationalAnalysis.convex_dirClarkeTangentCone`,
  `VariationalAnalysis.posTangentConeAt_posTangentConeAt_add_dirClarkeTangentCone`,
  `VariationalAnalysis.dirClarkeTangentCone_subset_posTangentConeAt_posTangentConeAt`,
  `VariationalAnalysis.secondOrderTangentSet_add_dirClarkeTangentCone`.
- `VariationalAnalysis.parabolaEpiSet`,
  `VariationalAnalysis.two_smul_single_one_mem_secondOrderTangentSet_parabolaEpiSet`,
  `VariationalAnalysis.zero_notMem_secondOrderTangentSet_parabolaEpiSet`,
  `VariationalAnalysis.single_one_mem_dirClarkeTangentCone_parabolaEpiSet`,
  `VariationalAnalysis.neg_single_one_notMem_dirClarkeTangentCone_parabolaEpiSet`,
  `VariationalAnalysis.dirClarkeTangentCone_coordAxesSet_witness`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity

private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_two_div_nat :
    Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
  simpa [div_eq_mul_inv] using tendsto_inv_nat.const_mul 2

private lemma tendsto_choose_seq {E : Type*} [SeminormedAddCommGroup E] {P : ℝ → E → Prop}
    {v : E} (hex : ∀ m : ℕ, ∃ (t : ℝ) (r : E), 0 < t ∧ t < (1 : ℝ) / (m + 1) ∧
      ‖r - v‖ < (2 : ℝ) / (m + 1) ∧ P t r) :
    ∃ (t : ℕ → ℝ) (r : ℕ → E), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 (0 : ℝ)) ∧
      Tendsto r atTop (𝓝 v) ∧ ∀ k, P (t k) (r k) := by
  choose t r ht_pos ht_lt hr_dist hP using hex
  refine ⟨t, r, ht_pos,
    squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le) tendsto_inv_nat, ?_, hP⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hr_dist m).le) tendsto_two_div_nat

/-! ### Part 1: Supplementary Tangent-Set Invariance and Directional Clarke Tangent Cones -/

section DirectionalTangent
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local invariance of `posTangentConeAt` under neighborhood agreement. -/
theorem posTangentConeAt_congr_nhds {S₁ S₂ U : Set E} {z : E} (hU : U ∈ 𝓝 z)
    (hEq : S₁ ∩ U = S₂ ∩ U) : posTangentConeAt S₁ z = posTangentConeAt S₂ z := by
  have aux {A B : Set E} (hAB : A ∩ U = B ∩ U) :
      posTangentConeAt A z ⊆ posTangentConeAt B z := fun v hv ↦ by
    obtain ⟨h, w, hh_pos, hh0, hw, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hv
    have hcurve : Tendsto (fun k ↦ z + h k • w k) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.add (hh0.smul hw)
    refine mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr ⟨h, w, hh_pos, hh0, hw, ?_⟩
    filter_upwards [hcurve.eventually hU, Eventually.of_forall hmem] with k hkU hkA
    exact (show z + h k • w k ∈ B ∩ U from hAB ▸ ⟨hkA, hkU⟩).1
  exact Subset.antisymm (aux hEq) (aux hEq.symm)

/-- Positive scaling invariance of `posTangentConeAt` along a cone `K`. -/
theorem posTangentConeAt_cone_smul {K : Set E}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) {c : ℝ} (hc : 0 < c) (q : E) :
    posTangentConeAt K (c • q) = posTangentConeAt K q := by
  have aux {a : ℝ} (ha : 0 < a) (p : E) :
      posTangentConeAt K p ⊆ posTangentConeAt K (a • p) := fun v hv ↦ by
    obtain ⟨h, w, hh_pos, hh0, hw, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hv
    refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun k ↦ a * h k, w, fun k ↦ mul_pos ha (hh_pos k), by simpa using hh0.const_mul a, hw,
        fun k ↦ ?_⟩
    rw [show a • p + (a * h k) • w k = a • (p + h k • w k) by rw [smul_add, mul_smul]]
    exact hcone a ha _ (hmem k)
  exact Subset.antisymm
    (by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using aux (inv_pos.mpr hc) (c • q)) (aux hc q)

/-- Directional scaling: for `c > 0`,
`s ∈ secondOrderTangentSet S z (c • w) ↔ (c ^ 2)⁻¹ • s ∈ secondOrderTangentSet S z w`. -/
theorem mem_secondOrderTangentSet_smul_iff {S : Set E} {z w s : E} {c : ℝ} (hc : 0 < c) :
    s ∈ secondOrderTangentSet S z (c • w) ↔ (c ^ 2)⁻¹ • s ∈ secondOrderTangentSet S z w := by
  constructor
  · intro hs
    have h1 := smul_sq_mem_secondOrderTangentSet_smul hs (inv_pos.mpr hc).le
    rwa [inv_pow, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1
  · intro hs
    have h1 := smul_sq_mem_secondOrderTangentSet_smul hs hc.le
    rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), one_smul] at h1

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `secondOrderTangentSet S`. -/
theorem secondOrderTangentSet_add_mem_linealitySpace {S : Set E} {z l w : E}
    (hl : l ∈ Convex.linealitySpace S) :
    secondOrderTangentSet S (z + l) w = secondOrderTangentSet S z w := by
  conv_lhs => rw [← translate_eq_self_of_mem_linealitySpace hl]
  exact secondOrderTangentSet_translate S z l w

/-- Local invariance of `secondOrderTangentSet` under neighborhood agreement around `z`. -/
theorem secondOrderTangentSet_congr_nhds {S₁ S₂ U : Set E} {z w : E} (hU : U ∈ 𝓝 z)
    (hEq : S₁ ∩ U = S₂ ∩ U) : secondOrderTangentSet S₁ z w = secondOrderTangentSet S₂ z w := by
  have aux {A B : Set E} (hAB : A ∩ U = B ∩ U) :
      secondOrderTangentSet A z w ⊆ secondOrderTangentSet B z w :=
    fun s ⟨t, sSeq, ht_pos, ht0, hs_tend, hmem⟩ ↦ by
      have hcurve :
          Tendsto (fun k ↦ z + t k • w + ((1 / 2 : ℝ) * t k ^ 2) • sSeq k) atTop (𝓝 z) := by
        simpa using (tendsto_const_nhds.add (ht0.smul_const w)).add
          ((tendsto_const_nhds.mul (ht0.pow 2)).smul hs_tend)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hcurve.eventually hU)
      refine ⟨fun k ↦ t (k + N), fun k ↦ sSeq (k + N), fun k ↦ ht_pos (k + N),
        ht0.comp (tendsto_add_atTop_nat N), hs_tend.comp (tendsto_add_atTop_nat N), fun k ↦ ?_⟩
      exact (show z + t (k + N) • w + ((1 / 2 : ℝ) * t (k + N) ^ 2) • sSeq (k + N) ∈ B ∩ U
        from hAB ▸ ⟨hmem (k + N), hN (k + N) (Nat.le_add_left N k)⟩).1
  exact Subset.antisymm (aux hEq) (aux hEq.symm)

/-- At the apex `0` of a cone `K`, `secondOrderTangentSet K 0 w = posTangentConeAt K w`. -/
theorem secondOrderTangentSet_cone_zero {K : Set E}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) (w : E) :
    secondOrderTangentSet K 0 w = posTangentConeAt K w := by
  ext s; rw [mem_secondOrderTangentSet_iff, mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨t, sSeq, ht_pos, ht0, hs, hmem⟩
    refine ⟨fun k ↦ (1 / 2 : ℝ) * t k, sSeq, fun k ↦ mul_pos (by norm_num) (ht_pos k),
      by simpa using ht0.const_mul (1 / 2 : ℝ), hs, fun k ↦ ?_⟩
    have h1 := hcone (t k)⁻¹ (inv_pos.mpr (ht_pos k)) _ (hmem k)
    rwa [show (t k)⁻¹ • (0 + t k • w + ((1 / 2 : ℝ) * t k ^ 2) • sSeq k) =
      w + ((1 / 2 : ℝ) * t k) • sSeq k by
      rw [zero_add, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
      congr 2; field_simp] at h1
  · rintro ⟨h, sSeq, hh_pos, hh0, hs, hmem⟩
    refine ⟨fun k ↦ 2 * h k, sSeq, fun k ↦ mul_pos two_pos (hh_pos k),
      by simpa using hh0.const_mul (2 : ℝ), hs, fun k ↦ ?_⟩
    rw [show 0 + (2 * h k) • w + ((1 / 2 : ℝ) * (2 * h k) ^ 2) • sSeq k =
      (2 * h k) • (w + h k • sSeq k) by rw [zero_add, smul_add, smul_smul]; congr 2; ring]
    exact hcone (2 * h k) (mul_pos two_pos (hh_pos k)) _ (hmem k)

/-- At `z`, `secondOrderTangentSet ((· + z) '' K) z w = posTangentConeAt K w`. -/
theorem secondOrderTangentSet_translated_cone {K : Set E}
    (hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ K, c • x ∈ K) (z w : E) :
    secondOrderTangentSet ((· + z) '' K) z w = posTangentConeAt K w := by
  have h1 := secondOrderTangentSet_translate K 0 z w
  rw [zero_add] at h1; rw [h1, secondOrderTangentSet_cone_zero hcone w]

/-! ### Directional Regular / Clarke Tangent Cone -/

/-- The directional regular (Clarke) tangent cone `\widehat{T}_S(z; w)` to `S` at `z` in `w`. -/
def dirClarkeTangentCone (S : Set E) (z w : E) : Set E :=
  {v | z ∈ S ∧ ∀ (t : ℕ → ℝ) (wSeq : ℕ → E), (∀ k, 0 < t k) →
    Tendsto t atTop (𝓝 (0 : ℝ)) → Tendsto wSeq atTop (𝓝 w) →
    (∀ k, z + t k • wSeq k ∈ S) →
    ∃ vSeq : ℕ → E, Tendsto vSeq atTop (𝓝 v) ∧
      ∀ k, vSeq k ∈ posTangentConeAt S (z + t k • wSeq k)}

/-- Definitional unfolding of `VariationalAnalysis.dirClarkeTangentCone`. -/
theorem dirClarkeTangentCone_def (S : Set E) (z w : E) :
    dirClarkeTangentCone S z w =
      {v | z ∈ S ∧ ∀ (t : ℕ → ℝ) (wSeq : ℕ → E), (∀ k, 0 < t k) →
        Tendsto t atTop (𝓝 (0 : ℝ)) → Tendsto wSeq atTop (𝓝 w) →
        (∀ k, z + t k • wSeq k ∈ S) →
        ∃ vSeq : ℕ → E, Tendsto vSeq atTop (𝓝 v) ∧
          ∀ k, vSeq k ∈ posTangentConeAt S (z + t k • wSeq k)} := rfl

/-- Membership characterization for `VariationalAnalysis.dirClarkeTangentCone`. -/
@[simp, grind =] theorem mem_dirClarkeTangentCone_iff {S : Set E} {z w v : E} :
    v ∈ dirClarkeTangentCone S z w ↔
      z ∈ S ∧ ∀ (t : ℕ → ℝ) (wSeq : ℕ → E), (∀ k, 0 < t k) →
        Tendsto t atTop (𝓝 (0 : ℝ)) → Tendsto wSeq atTop (𝓝 w) →
        (∀ k, z + t k • wSeq k ∈ S) →
        ∃ vSeq : ℕ → E, Tendsto vSeq atTop (𝓝 v) ∧
          ∀ k, vSeq k ∈ posTangentConeAt S (z + t k • wSeq k) := Iff.rfl

private lemma exists_tendsto_mem_posTangentConeAt_of_tendsto_infDist {S : Set E}
    {xSeq : ℕ → E} (hxS : ∀ k, xSeq k ∈ S) {v : E}
    (hlim : Tendsto (fun k ↦ Metric.infDist v (posTangentConeAt S (xSeq k))) atTop (𝓝 (0 : ℝ))) :
    ∃ vSeq : ℕ → E, Tendsto vSeq atTop (𝓝 v) ∧ ∀ k, vSeq k ∈ posTangentConeAt S (xSeq k) := by
  have hex : ∀ k : ℕ, ∃ v' ∈ posTangentConeAt S (xSeq k),
      dist v v' < Metric.infDist v (posTangentConeAt S (xSeq k)) + ((k : ℝ) + 1)⁻¹ := fun k ↦
    (Metric.infDist_lt_iff ⟨0, zero_mem_posTangentConeAt_of_mem (hxS k)⟩).mp
      (lt_add_of_pos_right _ (by simpa [one_div] using inv_nat_pos k))
  choose vSeq hv_mem hv_dist using hex
  refine ⟨vSeq, ?_, hv_mem⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa [one_div] using hlim.add tendsto_inv_nat)
  rw [norm_sub_rev, ← dist_eq_norm]; exact (hv_dist k).le

/-- Metric `ε`-`δ` neighborhood characterization of `dirClarkeTangentCone`. -/
theorem mem_dirClarkeTangentCone_iff_exists_pos {S : Set E} {z w v : E} :
    v ∈ dirClarkeTangentCone S z w ↔
      z ∈ S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ w' : E,
        ‖w' - w‖ < δ → z + t • w' ∈ S →
        ∃ v' ∈ posTangentConeAt S (z + t • w'), ‖v' - v‖ < ε := by
  constructor
  · rintro ⟨hz, hv⟩; refine ⟨hz, fun ε hε ↦ ?_⟩; by_contra! hfail
    choose t ht hw_ex using fun k : ℕ ↦ hfail ((1 : ℝ) / (k + 1)) (inv_nat_pos k)
    choose wSeq hw_norm hmem hbad using hw_ex
    obtain ⟨vSeq, hv_tend, hv_mem⟩ := hv t wSeq (fun k ↦ (ht k).1)
      (squeeze_zero (fun k ↦ (ht k).1.le) (fun k ↦ (ht k).2.le) tendsto_inv_nat)
      (by rw [tendsto_iff_norm_sub_tendsto_zero]
          exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_norm k).le) tendsto_inv_nat) hmem
    obtain ⟨k, hk⟩ := (hv_tend.eventually (Metric.ball_mem_nhds v hε)).exists
    exact absurd (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
      (not_lt_of_ge (hbad k (vSeq k) (hv_mem k)))
  · rintro ⟨hz, h⟩; refine ⟨hz, fun t wSeq ht_pos ht0 hw hmem ↦
      exists_tendsto_mem_posTangentConeAt_of_tendsto_infDist hmem ?_⟩
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨δ, hδ, hδ_spec⟩ := h ε hε
    obtain ⟨K, hK⟩ := ((ht0.eventually (Metric.ball_mem_nhds 0 hδ)).and
      (hw.eventually (Metric.ball_mem_nhds w hδ))).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩; obtain ⟨ht_b, hw_b⟩ := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)] at ht_b
    obtain ⟨v', hv'_mem, hv'_norm⟩ := hδ_spec (t k) ⟨ht_pos k, ht_b⟩ (wSeq k)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hw_b) (hmem k)
    have hinf_le : Metric.infDist v (posTangentConeAt S (z + t k • wSeq k)) ≤ ‖v' - v‖ :=
      (Metric.infDist_le_dist_of_mem hv'_mem).trans_eq (by rw [dist_eq_norm, norm_sub_rev])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact hinf_le.trans_lt hv'_norm

/-- When `z ∈ S` and `w ∉ posTangentConeAt S z`, `dirClarkeTangentCone S z w = Set.univ`. -/
theorem dirClarkeTangentCone_of_notMem_posTangentConeAt {S : Set E} {z w : E}
    (hz : z ∈ S) (hw : w ∉ posTangentConeAt S z) : dirClarkeTangentCone S z w = Set.univ :=
  eq_univ_iff_forall.mpr fun _ ↦ ⟨hz, fun t wSeq ht_pos ht0 hw_lim hmem ↦
    False.elim (hw (mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, wSeq, ht_pos, ht0, hw_lim, hmem⟩))⟩

/-- Zero belongs to `dirClarkeTangentCone S z w` iff `z ∈ S`. -/
@[grind =] theorem zero_mem_dirClarkeTangentCone_iff {S : Set E} {z w : E} :
    (0 : E) ∈ dirClarkeTangentCone S z w ↔ z ∈ S :=
  ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun _ _ _ _ _ hmem ↦
    ⟨fun _ ↦ 0, tendsto_const_nhds, fun k ↦ zero_mem_posTangentConeAt_of_mem (hmem k)⟩⟩⟩

/-- `dirClarkeTangentCone S z w` is always closed. -/
theorem isClosed_dirClarkeTangentCone (S : Set E) (z w : E) :
    IsClosed (dirClarkeTangentCone S z w) := by
  rw [← isSeqClosed_iff_isClosed]; intro vSeq v hmem hv
  rw [mem_dirClarkeTangentCone_iff_exists_pos]; refine ⟨(hmem 0).1, fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := (hv.eventually (Metric.ball_mem_nhds v (half_pos hε))).exists
  obtain ⟨δ, hδ, hspec⟩ := (mem_dirClarkeTangentCone_iff_exists_pos.mp (hmem m)).2
    (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht w' hw' hmem' ↦ ?_⟩
  obtain ⟨v', hv'_mem, hv'_norm⟩ := hspec t ht w' hw' hmem'
  refine ⟨v', hv'_mem, ?_⟩
  calc ‖v' - v‖ ≤ ‖v' - vSeq m‖ + ‖vSeq m - v‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (v' - vSeq m) (vSeq m - v)
    _ < ε / 2 + ε / 2 := add_lt_add hv'_norm (by simpa [Metric.mem_ball, dist_eq_norm] using hm)
    _ = ε := add_halves ε

/-- `dirClarkeTangentCone S z w` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dirClarkeTangentCone {S : Set E} {z w v : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ dirClarkeTangentCone S z w) : c • v ∈ dirClarkeTangentCone S z w := by
  rcases eq_or_lt_of_le hc with rfl | _
  · simpa using zero_mem_dirClarkeTangentCone_iff.mpr hv.1
  · refine ⟨hv.1, fun t wSeq ht_pos ht0 hw hmem ↦ ?_⟩
    obtain ⟨vSeq, hv_tend, hv_mem⟩ := hv.2 t wSeq ht_pos ht0 hw hmem
    exact ⟨fun k ↦ c • vSeq k, hv_tend.const_smul c,
      fun k ↦ smul_mem_posTangentConeAt (hv_mem k) hc⟩

/-- Scaling invariance in direction `w`:
`dirClarkeTangentCone S z (c • w) = dirClarkeTangentCone S z w`. -/
theorem dirClarkeTangentCone_smul_of_pos (S : Set E) (z w : E) {c : ℝ} (hc : 0 < c) :
    dirClarkeTangentCone S z (c • w) = dirClarkeTangentCone S z w := by
  have aux {a : ℝ} (ha : 0 < a) (u : E) :
      dirClarkeTangentCone S z u ⊆ dirClarkeTangentCone S z (a • u) := by
    rintro v ⟨hz, hv⟩; refine ⟨hz, fun t wSeq ht_pos ht0 hw hmem ↦ ?_⟩
    have hstep (k : ℕ) : z + (a * t k) • (a⁻¹ • wSeq k) = z + t k • wSeq k := by
      calc z + (a * t k) • (a⁻¹ • wSeq k) = z + (t k * (a * a⁻¹)) • wSeq k := by
            rw [smul_smul]; ring_nf
        _ = z + t k • wSeq k := by simp [ha.ne']
    obtain ⟨vSeq, hv_tend, hv_mem⟩ := hv (fun k ↦ a * t k) (fun k ↦ a⁻¹ • wSeq k)
      (fun k ↦ mul_pos ha (ht_pos k)) (by simpa using ht0.const_mul a)
      (by simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using hw.const_smul a⁻¹)
      (fun k ↦ by rw [hstep k]; exact hmem k)
    exact ⟨vSeq, hv_tend, fun k ↦ by rw [← hstep k]; exact hv_mem k⟩
  exact Subset.antisymm
    (by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using aux (inv_pos.mpr hc) (c • w)) (aux hc w)

/-- Translation invariance of `dirClarkeTangentCone`. -/
theorem dirClarkeTangentCone_translate (S : Set E) (z a w : E) :
    dirClarkeTangentCone ((· + a) '' S) (z + a) w = dirClarkeTangentCone S z w := by
  ext v; simp only [mem_dirClarkeTangentCone_iff, mem_image]
  refine and_congr ⟨fun ⟨x, hx, hxa⟩ ↦ add_right_cancel hxa ▸ hx, fun hz ↦ ⟨z, hz, rfl⟩⟩ ?_
  refine forall₂_congr fun t wSeq ↦ forall₃_congr fun _ _ _ ↦ ?_
  have hmem_iff : (∀ k, ∃ x ∈ S, x + a = z + a + t k • wSeq k) ↔ ∀ k, z + t k • wSeq k ∈ S :=
    forall_congr' fun k ↦ ⟨fun ⟨y, hy, hy_eq⟩ ↦ by
        rwa [← (add_right_cancel (b := a) (by rw [hy_eq]; abel) : y = z + t k • wSeq k)],
      fun h ↦ ⟨_, h, by abel⟩⟩
  rw [hmem_iff]; refine imp_congr_right fun _ ↦ exists_congr fun vSeq ↦ and_congr_right fun _ ↦
    forall_congr' fun k ↦ ?_
  have htr := posTangentConeAt_translate S (z + t k • wSeq k) a
  rw [show (z + t k • wSeq k) + a = z + a + t k • wSeq k by abel] at htr; rw [htr]

/-- Shifting by `l ∈ Convex.linealitySpace S` preserves `dirClarkeTangentCone S`. -/
theorem dirClarkeTangentCone_add_mem_linealitySpace {S : Set E} {z l w : E}
    (hl : l ∈ Convex.linealitySpace S) :
    dirClarkeTangentCone S (z + l) w = dirClarkeTangentCone S z w := by
  conv_lhs => rw [← translate_eq_self_of_mem_linealitySpace hl]
  exact dirClarkeTangentCone_translate S z l w

end DirectionalTangent

section DirectionalTangentInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_seq_pos_tendsto_zero_add_smul {z : H} {zSeq : ℕ → H}
    (hz : Tendsto zSeq atTop (𝓝 z)) :
    ∃ (t : ℕ → ℝ) (wSeq : ℕ → H), (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 (0 : ℝ)) ∧
      Tendsto wSeq atTop (𝓝 (0 : H)) ∧ ∀ k, z + t k • wSeq k = zSeq k := by
  classical
  have hzw_norm : Tendsto (fun k ↦ ‖zSeq k - z‖) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hz.sub_const z).norm
  let t : ℕ → ℝ := fun k ↦ if zSeq k = z then (1 : ℝ) / (k + 1) else Real.sqrt ‖zSeq k - z‖
  let wSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (zSeq k - z)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by
    by_cases hzk : zSeq k = z
    · simp only [t, hzk, ↓reduceIte]; positivity
    · simp only [t, hzk, ↓reduceIte]
      exact Real.sqrt_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hzk))
  have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₁, hK₁⟩ :=
      (tendsto_inv_nat.eventually (Metric.ball_mem_nhds 0 hε)).exists_forall_of_atTop
    obtain ⟨K₂, hK₂⟩ :=
      (hzw_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) (pow_pos hε 2))).exists_forall_of_atTop
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)]
    by_cases hzk : zSeq k = z
    · have h1 := hK₁ k ((le_max_left _ _).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_nat_pos k)] at h1; simpa [t, hzk] using h1
    · have h2 := hK₂ k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
      simpa [t, hzk] using (Real.sqrt_lt' hε).mpr h2
  have hw0 : Tendsto wSeq atTop (𝓝 (0 : H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ :=
      (hzw_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) (pow_pos hε 2))).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_cases hzk : zSeq k = z
    · simp [wSeq, hzk, hε]
    · have hn_pos : 0 < ‖zSeq k - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzk)
      have hnorm : ‖wSeq k‖ = Real.sqrt ‖zSeq k - z‖ := by
        simp only [wSeq, t, hzk, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        conv_lhs => rhs; rw [← Real.mul_self_sqrt (norm_nonneg _)]
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos), one_mul]
      have h2 := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
      rw [hnorm]; exact (Real.sqrt_lt' hε).mpr h2
  exact ⟨t, wSeq, ht_pos, ht0, hw0,
    fun k ↦ by simp [wSeq, smul_smul, mul_inv_cancel₀ (ht_pos k).ne']⟩

variable [FiniteDimensional ℝ H]

private lemma infDist_posTangentConeAt_le_of_eventually_infDist_add_smul_lt {S : Set H}
    (hne : S.Nonempty) {x q : H} {ε : ℝ} (hε : 0 < ε) {σ : ℕ → ℝ}
    (hσ_pos : ∀ j, 0 < σ j) (hσ0 : Tendsto σ atTop (𝓝 (0 : ℝ)))
    (hinf : ∀ᶠ j in atTop, Metric.infDist (x + σ j • q) S < ε * σ j) :
    Metric.infDist q (posTangentConeAt S x) ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hinf
  have hex : ∀ m : ℕ, ∃ r ∈ Metric.closedBall q ε, x + σ (m + N) • r ∈ S := fun m ↦ by
    obtain ⟨y, hyS, hy_dist⟩ := (Metric.infDist_lt_iff hne).mp (hN (m + N) (Nat.le_add_left N m))
    refine ⟨(σ (m + N))⁻¹ • (y - x), ?_,
      by simpa [smul_smul, mul_inv_cancel₀ (hσ_pos _).ne'] using hyS⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : (σ (m + N))⁻¹ • (y - x) - q = (σ (m + N))⁻¹ • (y - (x + σ (m + N) • q)) := by
      simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hσ_pos _).ne', one_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos _).le), norm_sub_rev,
      ← dist_eq_norm]
    calc (σ (m + N))⁻¹ * dist (x + σ (m + N) • q) y
        ≤ (σ (m + N))⁻¹ * (ε * σ (m + N)) :=
          mul_le_mul_of_nonneg_left hy_dist.le (inv_nonneg.mpr (hσ_pos _).le)
      _ = ε := by field_simp [(hσ_pos _).ne']
  choose r hr_ball hr_mem using hex
  obtain ⟨q₀, hq₀_ball, φ, hφ, hq_lim⟩ := (isCompact_closedBall q ε).tendsto_subseq hr_ball
  have hq₀_tan : q₀ ∈ posTangentConeAt S x := mem_posTangentConeAt_iff_exists_seq_pos.mpr
    ⟨fun m ↦ σ (φ m + N), fun m ↦ r (φ m), fun m ↦ hσ_pos _,
      (hσ0.comp (tendsto_add_atTop_nat N)).comp hφ.tendsto_atTop, hq_lim, fun m ↦ hr_mem (φ m)⟩
  exact (Metric.infDist_le_dist_of_mem hq₀_tan).trans
    (by simpa [Metric.mem_closedBall, dist_comm] using hq₀_ball)

/-- In finite dimension, `clarkeTangentCone S z ⊆ dirClarkeTangentCone S z w` for every `w`. -/
theorem clarkeTangentCone_subset_dirClarkeTangentCone (S : Set H) (z w : H) :
    clarkeTangentCone S z ⊆ dirClarkeTangentCone S z w := fun v hv ↦ by
  rw [mem_dirClarkeTangentCone_iff_exists_pos]; refine ⟨hv.1, fun ε hε ↦ ?_⟩
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp (hv.2 (ε / 2) (half_pos hε))
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hP
  obtain ⟨s₀, hs₀, hs₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hQ
  let δ : ℝ := min 1 (r / (‖w‖ + 2))
  refine ⟨δ, lt_min zero_lt_one (div_pos hr (by positivity)), fun t ht w' hw' hmem ↦ ?_⟩
  have hz_ball : z + t • w' ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hw'_le :=
      (norm_add_le (w' - w) w).trans (add_le_add (hw'.le.trans (min_le_left _ _)) le_rfl)
    rw [sub_add_cancel] at hw'_le
    have hmul : t * ‖w'‖ < δ * (‖w‖ + 2) := mul_lt_mul' ht.2.le (by linarith) (norm_nonneg _)
      (lt_min zero_lt_one (div_pos hr (by positivity)))
    exact hmul.trans_le ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ r (by positivity)))
  have hinf : ∀ j : ℕ, Metric.infDist ((z + t • w') + (s₀ / ((j : ℝ) + 2)) • v) S <
      (ε / 2) * (s₀ / ((j : ℝ) + 2)) := fun j ↦ by
    let sj : ℝ := s₀ / ((j : ℝ) + 2); have hsj_pos : 0 < sj := by dsimp [sj]; positivity
    obtain ⟨v', hv'_norm, hv'_mem⟩ := hPQ (hr_sub ⟨hz_ball, hmem⟩) (hs₀_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsj_pos]
      exact div_lt_self hs₀ (by linarith), hsj_pos⟩)
    dsimp at hv'_mem; refine (Metric.infDist_le_dist_of_mem hv'_mem).trans_lt ?_
    rw [dist_eq_norm, show (z + t • w' + sj • v) - (z + t • w' + sj • v') = sj • (v - v') by
      rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg hsj_pos.le, norm_sub_rev, mul_comm]
    exact mul_lt_mul_of_pos_right hv'_norm hsj_pos
  have hs_lim : Tendsto (fun j : ℕ ↦ s₀ / ((j : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    have heq : (fun j : ℕ ↦ s₀ / ((j : ℝ) + 2)) =
        fun j : ℕ ↦ s₀ * ((1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1)) := by ext j; push_cast; ring
    rw [heq]; simpa using (tendsto_inv_nat.comp (tendsto_add_atTop_nat 1)).const_mul s₀
  have hle_pos := infDist_posTangentConeAt_le_of_eventually_infDist_add_smul_lt ⟨z, hv.1⟩
    (half_pos hε) (fun j ↦ div_pos hs₀ (by positivity)) hs_lim (Eventually.of_forall hinf)
  obtain ⟨v', hv'_mem, hv'_dist⟩ :=
    (Metric.infDist_lt_iff ⟨0, zero_mem_posTangentConeAt_of_mem hmem⟩).mp
      (hle_pos.trans_lt (half_lt_self hε))
  exact ⟨v', hv'_mem, by simpa [dist_eq_norm, norm_sub_rev] using hv'_dist⟩

/-- In finite dimension, for closed `S`, `dirClarkeTangentCone S z 0 = clarkeTangentCone S z`. -/
theorem dirClarkeTangentCone_zero_eq_clarkeTangentCone {S : Set H} (hS : IsClosed S) (z : H) :
    dirClarkeTangentCone S z 0 = clarkeTangentCone S z := by
  by_cases hz : z ∈ S
  · refine Subset.antisymm ?_ (clarkeTangentCone_subset_dirClarkeTangentCone S z 0)
    rw [← polarCone_innerLimitingNormalCone_eq_clarkeTangentCone hS hz]
    intro v hv; rw [Metric.mem_polarCone_iff]; intro u hu; rw [real_inner_comm]
    rcases hu with ⟨zSeq, η, hmem, hz_lim, hη_lim⟩
    obtain ⟨t, wSeq, ht_pos, ht0, hw0, hzk⟩ := exists_seq_pos_tendsto_zero_add_smul hz_lim
    obtain ⟨vSeq, hv_tend, hv_mem⟩ := hv.2 t wSeq ht_pos ht0 hw0 fun k ↦ (hzk k) ▸ (hmem k).1
    exact le_of_tendsto ((isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ u, v)).comp
      (hη_lim.prodMk_nhds hv_tend))
      (Eventually.of_forall fun k ↦ apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
        (hmem k) ((hzk k) ▸ hv_mem k))
  · exact Subset.antisymm (fun _ h ↦ False.elim (hz h.1)) (fun _ h ↦ False.elim (hz h.1))

private lemma infDist_add_smul_le_of_mem_dirClarkeTangentCone {S : Set H} (hS : IsClosed S)
    {z w v : H} (hv : v ∈ dirClarkeTangentCone S z w) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ w' : H, ‖w' - w‖ < δ / 2 →
      z + t • w' ∈ S → ∀ s > (0 : ℝ), 2 * s * (‖v‖ + 1) < t * (δ / 2) →
      Metric.infDist ((z + t • w') + s • v) S ≤ ε * s := by
  obtain ⟨δ, hδ, hspec⟩ := (mem_dirClarkeTangentCone_iff_exists_pos.mp hv).2 (ε / 8) (by positivity)
  refine ⟨δ, hδ, fun t ht w' hw' hmem s hs hst ↦ ?_⟩; by_contra! hgt
  obtain ⟨p, hpS, η, hη_mem, hp_x, hη_norm, hη_v⟩ :=
    exists_mem_innerFrechetNormalCone_of_infDist_add_smul_ge hS hmem hs hε hgt.le
  let w'' : H := w' + t⁻¹ • (p - (z + t • w'))
  have hp_eq : z + t • w'' = p := by simp [w'', smul_add, smul_smul, mul_inv_cancel₀ ht.1.ne']; abel
  have hw''_dist : ‖w'' - w‖ < δ := by
    rw [show w'' - w = (w' - w) + t⁻¹ • (p - (z + t • w')) by dsimp [w'']; abel]
    calc ‖(w' - w) + t⁻¹ • (p - (z + t • w'))‖
        ≤ ‖w' - w‖ + t⁻¹ * ‖p - (z + t • w')‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)])
      _ < δ / 2 + t⁻¹ * (t * (δ / 2)) :=
          add_lt_add hw' (mul_lt_mul_of_pos_left (hp_x.trans_lt hst) (inv_pos.mpr ht.1))
      _ = δ := by field_simp [ht.1.ne']; ring
  obtain ⟨v', hv'_mem, hv'_norm⟩ := hspec t ht w'' hw''_dist (hp_eq ▸ hpS)
  have hle0 : ⟪η, v'⟫_ℝ ≤ 0 := Metric.mem_polarCone_iff.mp
    (innerFrechetNormalCone_subset_polarCone_posTangentConeAt S p hη_mem) v' (hp_eq ▸ hv'_mem)
  have hcs : |⟪η, v' - v⟫_ℝ| ≤ ‖η‖ * ‖v' - v‖ := abs_real_inner_le_norm η (v' - v)
  have hmul : ‖η‖ * ‖v' - v‖ ≤ ε / 4 :=
    (mul_le_mul hη_norm hv'_norm.le (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [inner_sub_right] at hcs; linarith [(abs_le.mp hcs).1]

/-- In finite dimension, for closed `S`, `dirClarkeTangentCone S z w` is closed under addition. -/
theorem add_mem_dirClarkeTangentCone {S : Set H} (hS : IsClosed S) {z w u v : H}
    (hu : u ∈ dirClarkeTangentCone S z w) (hv : v ∈ dirClarkeTangentCone S z w) :
    u + v ∈ dirClarkeTangentCone S z w := by
  have hz : z ∈ S := hu.1; refine ⟨hz, fun t wSeq ht_pos ht0 hw hmem ↦ ?_⟩
  have hinf : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      Metric.infDist (u + v) (posTangentConeAt S (z + t k • wSeq k)) ≤ ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, hspec₁⟩ :=
      infDist_add_smul_le_of_mem_dirClarkeTangentCone hS hu (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hspec₂⟩ :=
      infDist_add_smul_le_of_mem_dirClarkeTangentCone hS hv (ε / 4) (by positivity)
    let δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂; have hδ4 : 0 < δ / 4 := by positivity
    filter_upwards [ht0.eventually (Metric.ball_mem_nhds 0 hδ),
      hw.eventually (Metric.ball_mem_nhds w hδ4)] with k htk hwk
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)] at htk
    have hwk' : ‖wSeq k - w‖ < δ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hwk
    let xk : H := z + t k • wSeq k; let M : ℝ := 2 * (‖u‖ + ‖v‖ + ε + 2)
    obtain ⟨J, hJ⟩ :=
      exists_nat_one_div_lt (div_pos (mul_pos (ht_pos k) hδ4) (by positivity : 0 < M))
    have hstep : ∀ᶠ j : ℕ in atTop,
        Metric.infDist (xk + ((1 : ℝ) / ((j : ℝ) + 1)) • (u + v)) S <
          ε * ((1 : ℝ) / ((j : ℝ) + 1)) := by
      refine eventually_atTop.mpr ⟨J, fun j hj ↦ ?_⟩
      let s : ℝ := (1 : ℝ) / ((j : ℝ) + 1); have hs_pos : 0 < s := inv_nat_pos j
      have heps : ε / 4 < ε / 2 := by linarith
      have hs_bound : s * M < t k * (δ / 4) := (lt_div_iff₀ (by positivity : 0 < M)).mp
        ((show s ≤ (1 : ℝ) / ((J : ℝ) + 1) by dsimp [s]; gcongr).trans_lt
          (by simpa [one_div] using hJ))
      have hs_u : 2 * s * (‖u‖ + 1) < t k * (δ₁ / 2) :=
        ((by dsimp [M]; nlinarith [norm_nonneg v, hε.le] : 2 * s * (‖u‖ + 1) ≤ s * M).trans_lt
          hs_bound).trans_le
          (mul_le_mul_of_nonneg_left (by linarith [min_le_left δ₁ δ₂]) (ht_pos k).le)
      have hinf₁ := hspec₁ (t k) ⟨ht_pos k, htk.trans_le (min_le_left _ _)⟩ (wSeq k)
        (hwk'.trans_le (by linarith [min_le_left δ₁ δ₂])) (hmem k) s hs_pos hs_u
      obtain ⟨y, hyS, hy_dist⟩ := (Metric.infDist_lt_iff ⟨z, hz⟩).mp
        (hinf₁.trans_lt (mul_lt_mul_of_pos_right heps hs_pos))
      let w' : H := wSeq k + (t k)⁻¹ • (y - xk)
      have hy_eq : z + t k • w' = y := by
        simp [w', xk, smul_add, smul_smul, mul_inv_cancel₀ (ht_pos k).ne']; abel
      have hy_xk : ‖y - xk‖ < s * (‖u‖ + ε / 2) := by
        have htri := norm_add_le (y - (xk + s • u)) (s • u)
        rw [show y - (xk + s • u) + s • u = y - xk by abel,
          norm_smul, Real.norm_of_nonneg hs_pos.le] at htri
        have hd : ‖y - (xk + s • u)‖ < (ε / 2) * s := by
          simpa [dist_eq_norm, norm_sub_rev] using hy_dist
        linarith
      have hw'_dist : ‖w' - w‖ < δ₂ / 2 := by
        rw [show w' - w = (wSeq k - w) + (t k)⁻¹ • (y - xk) by dsimp [w']; abel]
        have hs_t : s * (‖u‖ + ε / 2) < t k * (δ / 4) :=
          (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg u, norm_nonneg v, hε.le])
            hs_pos.le).trans_lt hs_bound
        calc ‖(wSeq k - w) + (t k)⁻¹ • (y - xk)‖
            ≤ ‖wSeq k - w‖ + (t k)⁻¹ * ‖y - xk‖ := (norm_add_le _ _).trans
              (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)])
          _ < δ / 4 + (t k)⁻¹ * (t k * (δ / 4)) :=
              add_lt_add hwk' (mul_lt_mul_of_pos_left (hy_xk.trans hs_t) (inv_pos.mpr (ht_pos k)))
          _ = δ / 2 := by field_simp [(ht_pos k).ne']; ring
          _ ≤ δ₂ / 2 := by linarith [min_le_right δ₁ δ₂]
      have hs_v : 2 * s * (‖v‖ + 1) < t k * (δ₂ / 2) :=
        ((by dsimp [M]; nlinarith [norm_nonneg u, hε.le] : 2 * s * (‖v‖ + 1) ≤ s * M).trans_lt
          hs_bound).trans_le
          (mul_le_mul_of_nonneg_left (by linarith [min_le_right δ₁ δ₂]) (ht_pos k).le)
      have hinf₂ := hspec₂ (t k) ⟨ht_pos k, htk.trans_le (min_le_right _ _)⟩ w' hw'_dist
        (hy_eq ▸ hyS) s hs_pos hs_v
      obtain ⟨z', hz'S, hz'_dist⟩ := (Metric.infDist_lt_iff ⟨z, hz⟩).mp
        (hinf₂.trans_lt (mul_lt_mul_of_pos_right heps hs_pos))
      refine (Metric.infDist_le_dist_of_mem hz'S).trans_lt ?_
      have hdist_le : dist (xk + s • (u + v)) z' ≤ dist (xk + s • u) y + dist (y + s • v) z' := by
        calc dist (xk + s • (u + v)) z'
            = dist (xk + s • u + s • v) z' := by rw [smul_add]; abel_nf
          _ ≤ dist (xk + s • u + s • v) (y + s • v) + dist (y + s • v) z' := dist_triangle _ _ _
          _ = dist (xk + s • u) y + dist (y + s • v) z' := by
              simp [dist_eq_norm, add_sub_add_right_eq_sub]
      have hz'_dist' : dist (y + s • v) z' < (ε / 2) * s := by simpa [hy_eq] using hz'_dist
      linarith
    exact infDist_posTangentConeAt_le_of_eventually_infDist_add_smul_lt ⟨z, hz⟩ hε inv_nat_pos
      tendsto_inv_nat hstep
  have hlim_inf : Tendsto (fun k ↦ Metric.infDist (u + v) (posTangentConeAt S (z + t k • wSeq k)))
      atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hinf (ε / 2) (half_pos hε))
    exact ⟨K, fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      exact (hK k hk).trans_lt (half_lt_self hε)⟩
  exact exists_tendsto_mem_posTangentConeAt_of_tendsto_infDist hmem hlim_inf

/-- In finite dimension, for closed `S`, `dirClarkeTangentCone S z w` is convex. -/
theorem convex_dirClarkeTangentCone {S : Set H} (hS : IsClosed S) (z w : H) :
    Convex ℝ (dirClarkeTangentCone S z w) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_dirClarkeTangentCone hS (smul_mem_dirClarkeTangentCone ha hu)
      (smul_mem_dirClarkeTangentCone hb hv)

/-- In finite dimension, for closed `S` and `z ∈ S`, `posTangentConeAt (posTangentConeAt S z) w`
is invariant under addition by `dirClarkeTangentCone S z w`. -/
theorem posTangentConeAt_posTangentConeAt_add_dirClarkeTangentCone {S : Set H} (hS : IsClosed S)
    {z : H} (hz : z ∈ S) (w : H) :
    posTangentConeAt (posTangentConeAt S z) w + dirClarkeTangentCone S z w =
      posTangentConeAt (posTangentConeAt S z) w := by
  refine Subset.antisymm ?_
    fun u hu ↦ ⟨u, hu, 0, zero_mem_dirClarkeTangentCone_iff.mpr hz, add_zero u⟩
  rintro _ ⟨u, hu, v, hv, rfl⟩; rw [mem_posTangentConeAt_iff_exists_seq_pos] at hu ⊢
  obtain ⟨τ, uSeq, hτ_pos, hτ0, hu_lim, hτ_mem⟩ := hu
  refine tendsto_choose_seq (P := fun t r ↦ w + t • r ∈ posTangentConeAt S z) fun m ↦ ?_
  let ε : ℝ := (1 : ℝ) / (m + 1)
  obtain ⟨δ, hδ, hspec⟩ :=
    infDist_add_smul_le_of_mem_dirClarkeTangentCone hS hv (ε / 2) (by positivity)
  have htau_bd : 0 < δ / (4 * (‖u‖ + ‖v‖ + 2)) := by positivity
  obtain ⟨k, hkτ, hku⟩ := ((hτ0.eventually (Metric.ball_mem_nhds 0 (lt_min (inv_nat_pos m)
      htau_bd))).and
    (hu_lim.eventually (Metric.ball_mem_nhds u (lt_min zero_lt_one (inv_nat_pos m))))).exists
  rw [Real.dist_eq, sub_zero, abs_of_pos (hτ_pos k)] at hkτ
  have hku_norm : ‖uSeq k - u‖ < min 1 ε := by simpa [Metric.mem_ball, dist_eq_norm, ε] using hku
  have hwk_norm : ‖(w + τ k • uSeq k) - w‖ < δ / 4 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hτ_pos k).le]
    have huk_le :=
      (norm_add_le (uSeq k - u) u).trans (add_le_add (hku_norm.le.trans (min_le_left _ _)) le_rfl)
    rw [sub_add_cancel] at huk_le
    calc τ k * ‖uSeq k‖ < (δ / (4 * (‖u‖ + ‖v‖ + 2))) * (‖u‖ + ‖v‖ + 2) :=
          mul_lt_mul' (hkτ.trans_le (min_le_right _ _)).le (by linarith [norm_nonneg v])
            (norm_nonneg _) htau_bd
      _ = δ / 4 := by field_simp
  obtain ⟨σ, wSeq, hσ_pos, hσ0, hw_lim, hσ_mem⟩ :=
    mem_posTangentConeAt_iff_exists_seq_pos.mp (hτ_mem k)
  have hj1 : 0 < δ / 4 := by positivity
  have hj2 : 0 < (ε / 4) * τ k := mul_pos (by positivity) (hτ_pos k)
  have hev_j : ∀ᶠ j in atTop,
      Metric.infDist (z + σ j • (w + τ k • (uSeq k + v))) S < (7 / 8 * ε * τ k) * σ j := by
    filter_upwards [hσ0.eventually (Metric.ball_mem_nhds 0 hδ),
      hw_lim.eventually (Metric.ball_mem_nhds (w + τ k • uSeq k) (lt_min hj1 hj2))] with j hjσ hjw
    rw [Real.dist_eq, sub_zero, abs_of_pos (hσ_pos j)] at hjσ
    have hjw_norm : ‖wSeq j - (w + τ k • uSeq k)‖ < min (δ / 4) ((ε / 4) * τ k) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hjw
    have hjw' : ‖wSeq j - w‖ < δ / 2 := by
      have htr := norm_add_le (wSeq j - (w + τ k • uSeq k)) ((w + τ k • uSeq k) - w)
      rw [sub_add_sub_cancel] at htr; linarith [hjw_norm.trans_le (min_le_left _ _)]
    have hst : 2 * (σ j * τ k) * (‖v‖ + 1) < σ j * (δ / 2) := by
      have h1 : τ k * (‖v‖ + 1) < δ / 4 := by
        calc τ k * (‖v‖ + 1) < (δ / (4 * (‖u‖ + ‖v‖ + 2))) * (‖u‖ + ‖v‖ + 2) :=
              mul_lt_mul' (hkτ.trans_le (min_le_right _ _)).le (by linarith [norm_nonneg u])
                (by positivity) htau_bd
          _ = δ / 4 := by field_simp
      nlinarith [hσ_pos j]
    have hinf := hspec (σ j) ⟨hσ_pos j, hjσ⟩ (wSeq j) hjw' (hσ_mem j) (σ j * τ k)
      (mul_pos (hσ_pos j) (hτ_pos k)) hst
    have h58 : ε / 2 < 5 / 8 * ε := by dsimp [ε]; linarith [inv_nat_pos m]
    obtain ⟨y, hyS, hy_dist⟩ := (Metric.infDist_lt_iff ⟨z, hz⟩).mp
      (hinf.trans_lt (mul_lt_mul_of_pos_right h58 (mul_pos (hσ_pos j) (hτ_pos k))))
    refine (Metric.infDist_le_dist_of_mem hyS).trans_lt ?_
    have hdiff : z + σ j • (w + τ k • (uSeq k + v)) - y =
        (z + σ j • wSeq j + (σ j * τ k) • v - y) + σ j • (w + τ k • uSeq k - wSeq j) := by
      simp only [smul_add, smul_sub, mul_smul]; abel
    rw [dist_eq_norm, hdiff]
    have htri := norm_add_le (z + σ j • wSeq j + (σ j * τ k) • v - y)
      (σ j • (w + τ k • uSeq k - wSeq j))
    rw [norm_smul, Real.norm_of_nonneg (hσ_pos j).le, norm_sub_rev (w + τ k • uSeq k),
      ← dist_eq_norm] at htri
    have hlt1 := mul_lt_mul_of_pos_left (hjw_norm.trans_le (min_le_right _ _)) (hσ_pos j)
    linarith
  have htan_inf := infDist_posTangentConeAt_le_of_eventually_infDist_add_smul_lt ⟨z, hz⟩
    (mul_pos (by positivity) (hτ_pos k)) hσ_pos hσ0 hev_j
  obtain ⟨q, hq_tan, hq_dist⟩ :=
    (Metric.infDist_lt_iff ⟨0, zero_mem_posTangentConeAt_of_mem hz⟩).mp
      (htan_inf.trans_lt (by nlinarith [inv_nat_pos m, hτ_pos k] : 7 / 8 * ε * τ k < ε * τ k))
  refine ⟨τ k, (τ k)⁻¹ • (q - w), hτ_pos k, hkτ.trans_le (min_le_left _ _), ?_,
    by simpa [smul_smul, mul_inv_cancel₀ (hτ_pos k).ne'] using hq_tan⟩
  have hq_sub : (τ k)⁻¹ • (q - w) - (uSeq k + v) = (τ k)⁻¹ • (q - (w + τ k • (uSeq k + v))) := by
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hτ_pos k).ne', one_smul]; abel
  have h1 : ‖(τ k)⁻¹ • (q - w) - (uSeq k + v)‖ < ε := by
    rw [hq_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hτ_pos k).le)]
    calc (τ k)⁻¹ * ‖q - (w + τ k • (uSeq k + v))‖
        = (τ k)⁻¹ * dist (w + τ k • (uSeq k + v)) q := by rw [dist_eq_norm, norm_sub_rev]
      _ < (τ k)⁻¹ * (ε * τ k) := mul_lt_mul_of_pos_left hq_dist (inv_pos.mpr (hτ_pos k))
      _ = ε := by field_simp [(hτ_pos k).ne']
  calc ‖(τ k)⁻¹ • (q - w) - (u + v)‖ ≤ ‖(τ k)⁻¹ • (q - w) - (uSeq k + v)‖ + ‖uSeq k - u‖ :=
        (norm_add_le _ _).trans_eq' (by congr 1; abel)
    _ < ε + ε := add_lt_add h1 (hku_norm.trans_le (min_le_right _ _))
    _ = (2 : ℝ) / ((m : ℝ) + 1) := by dsimp [ε]; ring

/-- In finite dimension, for closed `S`, `z ∈ S`, and `w ∈ posTangentConeAt S z`,
`dirClarkeTangentCone S z w ⊆ posTangentConeAt (posTangentConeAt S z) w`. -/
theorem dirClarkeTangentCone_subset_posTangentConeAt_posTangentConeAt {S : Set H}
    (hS : IsClosed S) {z w : H} (hz : z ∈ S) (hw : w ∈ posTangentConeAt S z) :
    dirClarkeTangentCone S z w ⊆ posTangentConeAt (posTangentConeAt S z) w := fun v hv ↦ by
  rw [← posTangentConeAt_posTangentConeAt_add_dirClarkeTangentCone hS hz w]
  exact ⟨0, zero_mem_posTangentConeAt_of_mem hw, v, hv, zero_add v⟩

/-- In finite dimension, for closed `S` and `z ∈ S`, `secondOrderTangentSet S z w` is invariant
under addition by `dirClarkeTangentCone S z w`. -/
theorem secondOrderTangentSet_add_dirClarkeTangentCone {S : Set H} (hS : IsClosed S)
    {z : H} (hz : z ∈ S) (w : H) :
    secondOrderTangentSet S z w + dirClarkeTangentCone S z w = secondOrderTangentSet S z w := by
  refine Subset.antisymm ?_
    fun s hs ↦ ⟨s, hs, 0, zero_mem_dirClarkeTangentCone_iff.mpr hz, add_zero s⟩
  rintro _ ⟨s, hs, v, hv, rfl⟩; obtain ⟨t, sSeq, ht_pos, ht0, hs_tend, hmem⟩ := hs
  refine tendsto_choose_seq
    (P := fun τ s' ↦ z + τ • w + ((1 / 2 : ℝ) * τ ^ 2) • s' ∈ S) fun m ↦ ?_
  let ε : ℝ := (1 : ℝ) / (m + 1)
  obtain ⟨δ, hδ, hspec⟩ :=
    infDist_add_smul_le_of_mem_dirClarkeTangentCone hS hv (ε / 2) (by positivity)
  have ht_ev : ∀ᶠ k in atTop, ‖((1 / 2 : ℝ) * t k) • sSeq k‖ < δ / 2 := by
    have h0 : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k) • sSeq k) atTop (𝓝 (0 : H)) := by
      simpa using (tendsto_const_nhds.mul ht0).smul hs_tend
    simpa [Metric.mem_ball, dist_zero_right] using
      h0.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))
  have ht_v : ∀ᶠ k in atTop, t k * (‖v‖ + 1) < δ / 2 := by
    have h0 : Tendsto (fun k ↦ t k * (‖v‖ + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa using ht0.mul tendsto_const_nhds
    filter_upwards [h0.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))] with k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (ht_pos k).le (by positivity))] at hk
  obtain ⟨k, ⟨hkt, hks⟩, hkw, hkv⟩ :=
    (((ht0.eventually (Metric.ball_mem_nhds 0 (lt_min (inv_nat_pos m) hδ))).and
      (hs_tend.eventually (Metric.ball_mem_nhds s (inv_nat_pos m)))).and (ht_ev.and ht_v)).exists
  rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)] at hkt
  let wk : H := w + ((1 / 2 : ℝ) * t k) • sSeq k
  have hxk : z + t k • wk = z + t k • w + ((1 / 2 : ℝ) * t k ^ 2) • sSeq k := by
    dsimp [wk]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
  let sk : ℝ := (1 / 2 : ℝ) * t k ^ 2
  have hsk_pos : 0 < sk := mul_pos (by norm_num) (sq_pos_of_pos (ht_pos k))
  have hinf := hspec (t k) ⟨ht_pos k, hkt.trans_le (min_le_right _ _)⟩ wk
    (by simpa [wk] using hkw) (hxk ▸ hmem k) sk hsk_pos (by dsimp [sk]; nlinarith [ht_pos k, hkv])
  obtain ⟨y, hyS, hy_dist⟩ := (Metric.infDist_lt_iff ⟨z, hz⟩).mp
    (hinf.trans_lt (mul_lt_mul_of_pos_right (half_lt_self (inv_nat_pos m)) hsk_pos))
  let s' : H := sk⁻¹ • (y - (z + t k • w))
  have hpt : z + t k • w + ((1 / 2 : ℝ) * t k ^ 2) • s' = y := by
    change z + t k • w + sk • (sk⁻¹ • (y - (z + t k • w))) = y
    simp [smul_smul, mul_inv_cancel₀ hsk_pos.ne']
  refine ⟨t k, s', ht_pos k, hkt.trans_le (min_le_left _ _), ?_, hpt ▸ hyS⟩
  have hsk_mul : sk • (s' - (sSeq k + v)) = y - (z + t k • wk + sk • v) := by
    dsimp [s', sk]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hsk_pos.ne', one_smul, smul_add, hxk]
    abel
  have hs'sub : s' - (sSeq k + v) = sk⁻¹ • (y - (z + t k • wk + sk • v)) := by
    rw [← hsk_mul, smul_smul, inv_mul_cancel₀ hsk_pos.ne', one_smul]
  have h1 : ‖s' - (sSeq k + v)‖ < ε := by
    rw [hs'sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsk_pos.le)]
    calc sk⁻¹ * ‖y - (z + t k • wk + sk • v)‖ = sk⁻¹ * dist (z + t k • wk + sk • v) y := by
          rw [dist_eq_norm, norm_sub_rev]
      _ < sk⁻¹ * (ε * sk) := mul_lt_mul_of_pos_left hy_dist (inv_pos.mpr hsk_pos)
      _ = ε := by field_simp [hsk_pos.ne']
  have hks' : ‖sSeq k - s‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm, ε] using hks
  calc ‖s' - (s + v)‖ ≤ ‖s' - (sSeq k + v)‖ + ‖sSeq k - s‖ :=
        (norm_add_le _ _).trans_eq' (by congr 1; abel)
    _ < ε + ε := add_lt_add h1 hks'
    _ = (2 : ℝ) / ((m : ℝ) + 1) := by dsimp [ε]; ring

end DirectionalTangentInner

/-! ### Part 2: Nontrivial Witnesses -/

section Witnesses

/-- Closed convex parabola epigraph `{(x, y) | x^2 ≤ y}` in `EuclideanSpace ℝ (Fin 2)`. -/
def parabolaEpiSet : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ^ 2 ≤ u 1}

/-- Definitional unfolding of `VariationalAnalysis.parabolaEpiSet`. -/
theorem parabolaEpiSet_def :
    parabolaEpiSet = {u : EuclideanSpace ℝ (Fin 2) | u 0 ^ 2 ≤ u 1} := rfl

/-- Membership characterization for `VariationalAnalysis.parabolaEpiSet`. -/
@[simp, grind =] theorem mem_parabolaEpiSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ parabolaEpiSet ↔ u 0 ^ 2 ≤ u 1 := Iff.rfl

/-- Positive second-order tangent witness: `2 • e₁ ∈ secondOrderTangentSet parabolaEpiSet 0 e₀`. -/
theorem two_smul_single_one_mem_secondOrderTangentSet_parabolaEpiSet :
    (2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) ∈
      secondOrderTangentSet parabolaEpiSet 0 (EuclideanSpace.single 0 1) :=
  ⟨fun k ↦ (1 : ℝ) / (k + 1), fun _ ↦ (2 : ℝ) • EuclideanSpace.single 1 1, inv_nat_pos,
    tendsto_inv_nat, tendsto_const_nhds, fun k ↦ by simp; ring_nf; exact le_rfl⟩

/-- Negative second-order tangent witness: `0 ∉ secondOrderTangentSet parabolaEpiSet 0 e₀`. -/
theorem zero_notMem_secondOrderTangentSet_parabolaEpiSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      secondOrderTangentSet parabolaEpiSet 0 (EuclideanSpace.single 0 1) := by
  rintro ⟨t, sSeq, ht_pos, ht0, hs, hmem⟩
  have hge :
      ∀ k, (2 : ℝ) ≤ (sSeq k) 1 + (-2 * t k * (sSeq k) 0 - (1 / 2 * t k ^ 2) * (sSeq k) 0 ^ 2) :=
    fun k ↦ by
      have hk := hmem k
      simp only [mem_parabolaEpiSet_iff, zero_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hk
      simp at hk; nlinarith [sq_pos_of_pos (ht_pos k)]
  have hs0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hs
  have hs1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hs
  have hlim :
      Tendsto (fun k ↦ (sSeq k) 1 + (-2 * t k * (sSeq k) 0 - (1 / 2 * t k ^ 2) * (sSeq k) 0 ^ 2))
        atTop (𝓝 ((0 : ℝ) + (-2 * 0 * 0 - 1 / 2 * 0 ^ 2 * 0 ^ 2))) :=
    hs1.add (((tendsto_const_nhds.mul ht0).mul hs0).sub
      ((tendsto_const_nhds.mul (ht0.pow 2)).mul (hs0.pow 2)))
  simpa using ge_of_tendsto hlim (Eventually.of_forall hge) |> fun h ↦ by linarith

/-- Positive directional Clarke tangent witness:
`e₁ ∈ dirClarkeTangentCone parabolaEpiSet 0 e₀`. -/
theorem single_one_mem_dirClarkeTangentCone_parabolaEpiSet :
    EuclideanSpace.single 1 (1 : ℝ) ∈
      dirClarkeTangentCone parabolaEpiSet 0 (EuclideanSpace.single 0 1) := by
  refine ⟨by simp, fun t wSeq _ _ _ hmem ↦
    ⟨fun _ ↦ EuclideanSpace.single 1 1, tendsto_const_nhds, fun k ↦
      mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨fun j ↦ (1 : ℝ) / (j + 1),
        fun _ ↦ EuclideanSpace.single 1 1, inv_nat_pos, tendsto_inv_nat, tendsto_const_nhds,
        fun j ↦ ?_⟩⟩⟩
  have hk := hmem k
  simp only [mem_parabolaEpiSet_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    zero_add, one_div, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
    add_zero, PiLp.single_eq_same, mul_one, ge_iff_le] at hk ⊢
  exact hk.trans (le_add_of_nonneg_right (by positivity))

/-- Negative directional Clarke tangent witness:
`-e₁ ∉ dirClarkeTangentCone parabolaEpiSet 0 e₀`. -/
theorem neg_single_one_notMem_dirClarkeTangentCone_parabolaEpiSet :
    -EuclideanSpace.single 1 (1 : ℝ) ∉
      dirClarkeTangentCone parabolaEpiSet 0 (EuclideanSpace.single 0 1) := by
  rintro ⟨_, hv⟩; let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / (k + 1)
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + t k • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hw_lim : Tendsto wSeq atTop (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
    have h0 : Tendsto (fun _ : ℕ ↦ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) atTop
        (𝓝 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := tendsto_const_nhds
    simpa [wSeq, t] using
      h0.add (tendsto_inv_nat.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  obtain ⟨vSeq, hv_tend, hv_mem⟩ := hv t wSeq inv_nat_pos tendsto_inv_nat hw_lim fun k ↦ by
    simp only [mem_parabolaEpiSet_iff, zero_add, PiLp.smul_apply, smul_eq_mul, wSeq,
      PiLp.add_apply, Fin.isValue, PiLp.single_eq_same, mul_one, ne_eq, one_ne_zero,
      not_false_eq_true, PiLp.single_eq_of_ne, add_zero, zero_ne_one, mul_zero]
    exact le_of_eq (by ring)
  have hv_ineq : ∀ k, 2 * t k * (vSeq k) 0 ≤ (vSeq k) 1 := fun k ↦ by
    obtain ⟨h, u, hh_pos, hh0, hu, humem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp (hv_mem k)
    have hbd : ∀ j, 2 * t k * (u j) 0 + h j * (u j) 0 ^ 2 ≤ (u j) 1 := fun j ↦ by
      have hj := humem j
      simp only [mem_parabolaEpiSet_iff, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        wSeq, Fin.isValue, PiLp.single_eq_same, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
        PiLp.single_eq_of_ne, add_zero, zero_ne_one, mul_zero] at hj
      have hj' : h j * (2 * t k * (u j) 0 + h j * (u j) 0 ^ 2) ≤ h j * (u j) 1 := by linarith
      exact (mul_le_mul_iff_right₀ (hh_pos j)).mp (by linarith)
    have hu0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hu
    have hu1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hu
    exact le_of_tendsto_of_tendsto'
      (by simpa using (tendsto_const_nhds.mul hu0).add (hh0.mul (hu0.pow 2))) hu1 hbd
  have hv0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hv_tend
  have hv1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hv_tend
  have hlim : Tendsto (fun k ↦ 2 * t k * (vSeq k) 0) atTop (𝓝 0) := by
    simpa [t] using (tendsto_inv_nat.const_mul 2).mul hv0
  have hle0 := le_of_tendsto_of_tendsto' hlim hv1 hv_ineq
  have hne1 : (-EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = -1 := by simp
  linarith

/-- Nonregular `coordAxesSet` witness: `e₀ ∈ dirClarkeTangentCone coordAxesSet 0 e₀`,
`e₁ ∉ dirClarkeTangentCone coordAxesSet 0 e₀`, and `e₀ ∉ clarkeTangentCone coordAxesSet 0`. -/
theorem dirClarkeTangentCone_coordAxesSet_witness :
    EuclideanSpace.single 0 (1 : ℝ) ∈
        dirClarkeTangentCone coordAxesSet 0 (EuclideanSpace.single 0 1) ∧
      EuclideanSpace.single 1 (1 : ℝ) ∉
        dirClarkeTangentCone coordAxesSet 0 (EuclideanSpace.single 0 1) ∧
      EuclideanSpace.single 0 (1 : ℝ) ∉ clarkeTangentCone coordAxesSet 0 := by
  refine ⟨⟨zero_mem_coordAxesSet, fun t wSeq ht_pos _ hw hmem ↦ ?_⟩, ?_, ?_⟩
  · have hw0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hw
    have he00 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
    have hev : ∀ᶠ k in atTop, (0 + t k • wSeq k) 1 = 0 := by
      filter_upwards [hw0.eventually (Ioi_mem_nhds (by rw [he00]; exact zero_lt_one))] with k hwk
      exact (mem_coordAxesSet_iff.mp (hmem k)).resolve_left (by
        simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
        exact mul_ne_zero (ht_pos k).ne' hwk.ne')
    refine ⟨fun k ↦ if (0 + t k • wSeq k) 1 = 0 then EuclideanSpace.single 0 1 else 0,
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by simp only [hk, ↓reduceIte]), fun k ↦ ?_⟩
    by_cases hk1 : (0 + t k • wSeq k) 1 = 0
    · simp only [hk1, ↓reduceIte]
      exact mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨fun j ↦ (1 : ℝ) / (j + 1), fun _ ↦ EuclideanSpace.single 0 1, inv_nat_pos, tendsto_inv_nat,
          tendsto_const_nhds, fun _ ↦ Or.inr (by simpa using hk1)⟩
    · simp only [hk1, ↓reduceIte]; exact zero_mem_posTangentConeAt_of_mem (hmem k)
  · rintro ⟨_, hv⟩
    obtain ⟨vSeq, hv_tend, hv_mem⟩ := hv (fun k ↦ (1 : ℝ) / (k + 1))
      (fun _ ↦ EuclideanSpace.single 0 1) inv_nat_pos tendsto_inv_nat tendsto_const_nhds
      fun k ↦ Or.inr (by simp)
    have hv1_zero : ∀ k, (vSeq k) 1 = 0 := fun k ↦ by
      obtain ⟨h, u, hh_pos, hh0, hu, humem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp (hv_mem k)
      have hu0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hu
      have hu1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hu
      have hr : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ / (2 * (‖vSeq k‖ + 2)) := by positivity
      have hev : ∀ᶠ j in atTop, (u j) 1 = 0 := by
        filter_upwards [hh0.eventually (Metric.ball_mem_nhds 0 hr),
          hu0.eventually (Metric.ball_mem_nhds ((vSeq k) 0) zero_lt_one)] with j hjh hju
        rcases mem_coordAxesSet_iff.mp (humem j) with hx0 | hx1
        · exfalso; rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos j)] at hjh
          have hle : |(vSeq k) 0| ≤ ‖vSeq k‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (vSeq k) 0
          have hju' := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hju)
          have hle' := abs_le.mp hle
          have hu0_bd : -(‖vSeq k‖ + 1) ≤ (u j) 0 := by linarith
          have hj_mul : h j * (‖vSeq k‖ + 1) < ((k : ℝ) + 1)⁻¹ := by
            have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (‖vSeq k‖ + 2))).mp hjh
            nlinarith [hh_pos j, norm_nonneg (vSeq k)]
          have hjx : 0 < ((k : ℝ) + 1)⁻¹ + h j * (u j) 0 := by nlinarith [hh_pos j]
          simp [one_div] at hx0; linarith
        · simp at hx1; exact hx1.resolve_left (hh_pos j).ne'
      exact tendsto_nhds_unique hu1 (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hv1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hv_tend
    have hlim := tendsto_nhds_unique hv1 (tendsto_const_nhds.congr fun k ↦ (hv1_zero k).symm)
    simp at hlim
  · intro hcl
    have hpol := Metric.mem_polarCone_iff.mp
      (clarkeTangentCone_subset_polarCone_innerLimitingNormalCone coordAxesSet 0 hcl)
    have he0_mem : EuclideanSpace.single 0 (1 : ℝ) ∈ innerLimitingNormalCone coordAxesSet 0 := by
      rw [mem_innerLimitingNormalCone_iff, mem_limitingNormalCone_coordAxesSet_zero_iff]
      exact Or.inr (by simp [EuclideanSpace.inner_single_right])
    have hinner := hpol (EuclideanSpace.single 0 1) he0_mem
    have h1 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.single 0 1⟫_ℝ = 1 := by simp
    linarith

end Witnesses

end VariationalAnalysis
