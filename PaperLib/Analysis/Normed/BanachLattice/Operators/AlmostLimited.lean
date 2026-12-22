module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs

import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma
import PaperLib.Analysis.Normed.BanachLattice.Operators.PropertyD
import Mathlib.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Almost Limited and Positively Limited Operators, Adjoint Properties, and Enveloping Norms

This module establishes the disjoint-sequence characterizations, weak*-continuity collapses,
adjoint and M-weak compactness properties of almost limited and positively limited operators,
and the Banach-space structure of regular enveloping operator spaces under standard Lean axioms:

1. **Weak*-sequentially continuous dual lattice operations and disjoint criteria**
   (`thm:blo-al-wstar-collapse`, `thm:blo-al-disjoint-criteria`):
   - `BanachLattice.IsAlmostLimitedSet.isLimitedSet_of_hasWeakStarSeqContinuousLatticeOps` and
     `IsAlmostLimitedOperator.isLimitedOperator_of_hasWeakStarSeqContinuousLatticeOps`:
     when `OrderedDual E` has weak*-sequentially continuous lattice operations, every almost
     limited subset of `E` is limited, and every almost limited operator into `E` is limited.
   - `ContinuousLinearMap.isAlmostLimitedOperator_iff_disjoint_apply_tendsto_zero`,
     `ContinuousLinearMap.isAlmostLimitedOperator_of_nonneg_disjoint_apply_tendsto_zero`, and
     `ContinuousLinearMap.isAlmostLimitedOperator_iff_nonneg_disjoint_apply_tendsto_zero`:
     the Elbour–Machrafi–Moussa disjoint characterizations of almost limited operators.
2. **Ardakani–Chen disjoint criterion for positively limited operators**
   (`thm:blo-al-positively-limited-disjoint`):
   - `ContinuousLinearMap.isPositivelyLimitedOperator_iff_disjoint_apply_tendsto_zero`.
3. **Adjoint almost Dunford–Pettis theorem and positive almost M-weak compactness**
   (`thm:blo-al-adjoint-amwc`):
   - `ContinuousLinearMap.IsAlmostLimitedOperator.isAlmostDunfordPettisOperator_dualMap` and
     `ContinuousLinearMap.IsAlmostLimitedOperator.isAlmostMWeaklyCompactOperator_of_nonneg`
     (with order-continuous dual norm variant
     `IsAlmostLimitedOperator.isAlmostMWeaklyCompactOperator_of_hasOrderContinuousNorm`).
4. **Norm-closedness of positively limited operators and complete regular enveloping spaces**
   (`thm:blo-al-enveloping-complete`):
   - `ContinuousLinearMap.positivelyLimitedSubmodule`,
     `ContinuousLinearMap.isPositivelyLimitedOperator_of_tendsto`, and
     `ContinuousLinearMap.isClosed_positivelyLimitedSubmodule`.
   - `ContinuousLinearMap.positiveConeOfSubmodule`,
     `ContinuousLinearMap.regularEnvelopingSubmodule`, `ContinuousLinearMap.envelopingNorm`,
     `ContinuousLinearMap.RegularEnveloping`,
     `ContinuousLinearMap.completeSpace_regularEnveloping`,
     `ContinuousLinearMap.instCompleteSpaceRegularEnveloping`, and
     `ContinuousLinearMap.completeSpace_regularEnveloping_positivelyLimited`.

## Main declarations

- `BanachLattice.IsAlmostLimitedSet.isLimitedSet_of_hasWeakStarSeqContinuousLatticeOps`,
  `IsAlmostLimitedOperator.isLimitedOperator_of_hasWeakStarSeqContinuousLatticeOps`
- `ContinuousLinearMap.isAlmostLimitedOperator_iff_disjoint_apply_tendsto_zero`,
  `ContinuousLinearMap.isAlmostLimitedOperator_of_nonneg_disjoint_apply_tendsto_zero`,
  `ContinuousLinearMap.isAlmostLimitedOperator_iff_nonneg_disjoint_apply_tendsto_zero`,
  `ContinuousLinearMap.isPositivelyLimitedOperator_iff_disjoint_apply_tendsto_zero`
- `ContinuousLinearMap.IsAlmostLimitedOperator.isAlmostDunfordPettisOperator_dualMap`,
  `IsAlmostLimitedOperator.isAlmostMWeaklyCompactOperator_of_hasOrderContinuousNorm`,
  `ContinuousLinearMap.IsAlmostLimitedOperator.isAlmostMWeaklyCompactOperator_of_nonneg`
- `ContinuousLinearMap.positivelyLimitedSubmodule`,
  `ContinuousLinearMap.isPositivelyLimitedOperator_of_tendsto`,
  `ContinuousLinearMap.isClosed_positivelyLimitedSubmodule`,
  `ContinuousLinearMap.positiveConeOfSubmodule`,
  `ContinuousLinearMap.regularEnvelopingSubmodule`,
  `ContinuousLinearMap.envelopingNorm`,
  `ContinuousLinearMap.RegularEnveloping`,
  `ContinuousLinearMap.completeSpace_regularEnveloping`,
  `ContinuousLinearMap.instCompleteSpaceRegularEnveloping`,
  `ContinuousLinearMap.completeSpace_regularEnveloping_positivelyLimited`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### 1. Almost Limited Sets Under Weak*-Sequentially Continuous Dual Lattice Operations -/

namespace BanachLattice

section AlmostLimitedCollapse

private lemma exists_orderedDual_abs_le_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {p : OrderedDual E} (hp0 : 0 ≤ p) (x₀ : E) :
    ∃ h : OrderedDual E, |h| ≤ p ∧
      OrderedDual.ofOrderedDual h x₀ = OrderedDual.ofOrderedDual p |x₀| := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · exact ⟨0, by simpa using hp0, by simp⟩
  let N : E → ℝ := fun z ↦ OrderedDual.ofOrderedDual p |z|
  have hN_hom (c : ℝ) (hc : 0 < c) (z : E) : N (c • z) = c * N z := by
    dsimp [N]
    rw [abs_smul_real, abs_of_pos hc, map_smul, smul_eq_mul]
  have hN_add (y z : E) : N (y + z) ≤ N y + N z := by
    dsimp [N]
    have hle := OrderedDual.nonneg_iff.mp hp0 _ (sub_nonneg.mpr (abs_add_le y z))
    rw [map_sub, map_add] at hle
    linarith
  have hspan_zero (c : ℝ) (hc : c • x₀ = 0) : c • N x₀ = 0 := by
    rcases smul_eq_zero.mp hc with rfl | h0
    · simp
    · exact (hx₀ h0).elim
  let f₀ : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' x₀ (N x₀) hspan_zero
  have hf₀_le (v : f₀.domain) : f₀ v ≤ N v := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp v.property
    have hfv : f₀ v = t * N x₀ := by
      have hv_eq : v = ⟨t • x₀, ht.symm ▸ v.property⟩ := Subtype.ext ht.symm
      rw [hv_eq]
      exact (LinearPMap.mkSpanSingleton'_apply x₀ (N x₀) hspan_zero t (ht.symm ▸ v.property)).trans
        (smul_eq_mul t (N x₀))
    have hNv : N v = |t| * N x₀ := by
      change OrderedDual.ofOrderedDual p |v.val| = |t| * N x₀
      rw [← ht, abs_smul_real, map_smul, smul_eq_mul]
    have hNx₀_nonneg : 0 ≤ N x₀ := OrderedDual.nonneg_iff.mp hp0 |x₀| (abs_nonneg x₀)
    rw [hfv, hNv]
    exact mul_le_mul_of_nonneg_right (le_abs_self t) hNx₀_nonneg
  obtain ⟨Φ₀, hΦ_ext, hΦ_le⟩ := exists_extension_of_le_sublinear f₀ N hN_hom hN_add hf₀_le
  have hΦ_abs (z : E) : |Φ₀ z| ≤ N z := by
    rw [abs_le]
    refine ⟨?_, hΦ_le z⟩
    have hneg := hΦ_le (-z)
    dsimp [N] at hneg
    rw [map_neg, abs_neg] at hneg
    linarith
  have hΦ_bdd (z : E) : ‖Φ₀ z‖ ≤ ‖p‖ * ‖z‖ := by
    rw [Real.norm_eq_abs]
    calc |Φ₀ z| ≤ OrderedDual.ofOrderedDual p |z| := hΦ_abs z
      _ ≤ ‖OrderedDual.ofOrderedDual p‖ * ‖|z|‖ :=
          (le_abs_self _).trans ((OrderedDual.ofOrderedDual p).le_opNorm |z|)
      _ = ‖p‖ * ‖z‖ := by rw [OrderedDual.norm_ofOrderedDual, norm_abs_eq_norm]
  let h : OrderedDual E := OrderedDual.toOrderedDual (Φ₀.mkContinuous ‖p‖ hΦ_bdd)
  have hh_apply (z : E) : OrderedDual.ofOrderedDual h z = Φ₀ z := by simp [h]
  refine ⟨h, sup_le ?_ ?_, ?_⟩
  · rw [OrderedDual.le_iff]
    intro z hz
    rw [hh_apply]
    simpa only [N, abs_of_nonneg hz] using hΦ_le z
  · rw [OrderedDual.le_iff]
    intro z hz
    rw [map_neg, neg_apply, hh_apply]
    have hneg := hΦ_le (-z)
    dsimp [N] at hneg
    rw [map_neg, abs_neg, abs_of_nonneg hz] at hneg
    linarith
  · rw [hh_apply]
    have hx₀_mem : x₀ ∈ f₀.domain := Submodule.mem_span_singleton_self x₀
    exact (hΦ_ext ⟨x₀, hx₀_mem⟩).trans
      (LinearPMap.mkSpanSingleton'_apply_self x₀ (N x₀) hspan_zero hx₀_mem)

/-- **Elbour's theorem on almost limited sets**: in a real Banach lattice `E` whose dual
`OrderedDual E` has weak*-sequentially continuous lattice operations, every almost limited
subset of `E` is limited. -/
theorem IsAlmostLimitedSet.isLimitedSet_of_hasWeakStarSeqContinuousLatticeOps {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [hW : HasWeakStarSeqContinuousLatticeOps E] {A : Set E} (hA : IsAlmostLimitedSet A) :
    IsLimitedSet A := by
  rw [isLimitedSet_iff]
  refine ⟨hA.isBounded, fun f hf ε hε ↦ ?_⟩
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨ψ, hψ_mono, hψ_bad⟩ := extraction_of_frequently_atTop hnot
  have hex_x : ∀ k, ∃ x ∈ A, ε < |f (ψ k) x| := fun k ↦ by
    have hk := hψ_bad k
    push Not at hk
    exact hk
  choose x hxA hx_gt using hex_x
  let φ : ℕ → OrderedDual E := fun k ↦ |OrderedDual.toOrderedDual (f (ψ k))|
  have hφ0 (k : ℕ) : 0 ≤ φ k := abs_nonneg _
  have hf_sub_ws : OrderedDual.IsWeakStarNullSeq (fun k ↦ OrderedDual.toOrderedDual (f (ψ k))) :=
    fun z ↦ by
      simp only [OrderedDual.ofOrderedDual_toOrderedDual]
      exact (hf z).comp hψ_mono.tendsto_atTop
  have hφ_ws : OrderedDual.IsWeakStarNullSeq φ :=
    (hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq.mp hW) hf_sub_ws
  have hx_solid (k : ℕ) : x k ∈ solidHull A := subset_solidHull A (hxA k)
  have hgt (k : ℕ) : ε < OrderedDual.ofOrderedDual (φ k) |x k| := by
    refine (hx_gt k).trans_le ?_
    simpa only [φ, OrderedDual.ofOrderedDual_toOrderedDual] using
      OrderedDual.abs_ofOrderedDual_apply_le (OrderedDual.toOrderedDual (f (ψ k))) (x k)
  obtain ⟨n, u, hn_mono, hu_disj, hu0, hu_mem, hu_gt⟩ :=
    PaperLib.BanachLattice.exists_subseq_isDisjointSeq_nonneg_mem_solidHull_of_isWeakStarNullSeq
      hA.isBounded hx_solid hφ0 hφ_ws hε hgt
  choose a haA hua using fun j ↦ mem_solidHull_iff.mp (hu_mem j)
  let p : ℕ → OrderedDual E := fun j ↦ PaperLib.OrderedDual.carrierProj (u j) (φ (n j))
  have hp0 (j : ℕ) : 0 ≤ p j := PaperLib.OrderedDual.carrierProj_nonneg _ _
  have hp_le (j : ℕ) : p j ≤ φ (n j) := PaperLib.OrderedDual.carrierProj_le_self _ (hφ0 _)
  have hp_disj (i j : ℕ) (hij : i ≠ j) : p i ⊓ p j = 0 := by
    have hij_u : u i ⊓ u j = 0 := by
      have hd := hu_disj hij
      change |u i| ⊓ |u j| = 0 at hd
      rwa [abs_of_nonneg (hu0 i), abs_of_nonneg (hu0 j)] at hd
    exact PaperLib.OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero
      (hu0 i) (hu0 j) hij_u _ _
  have hp_gt (j : ℕ) : ε / 2 < OrderedDual.ofOrderedDual (p j) |a j| := by
    have hpu : OrderedDual.ofOrderedDual (p j) (u j) =
        OrderedDual.ofOrderedDual (φ (n j)) (u j) :=
      PaperLib.OrderedDual.carrierProj_apply_of_mem_Icc (hu0 j) (hφ0 _) (hu0 j) le_rfl
    have hle_ua : u j ≤ |a j| := by
      simpa only [abs_of_nonneg (hu0 j)] using hua j
    have hmono : OrderedDual.ofOrderedDual (p j) (u j) ≤
        OrderedDual.ofOrderedDual (p j) |a j| := by
      have hp_sub := OrderedDual.nonneg_iff.mp (hp0 j) _ (sub_nonneg.mpr hle_ua)
      rw [map_sub] at hp_sub
      linarith
    exact (hpu ▸ hu_gt j).trans_le hmono
  choose h hh_le hh_eval using fun j ↦ exists_orderedDual_abs_le_apply_eq (hp0 j) (a j)
  have hh_disj : IsDisjointSeq h := by
    rw [isDisjointSeq_iff]
    intro i j hij
    exact le_antisymm ((inf_le_inf (hh_le i) (hh_le j)).trans_eq (hp_disj i j hij))
      (le_inf (abs_nonneg _) (abs_nonneg _))
  have hh_ws : OrderedDual.IsWeakStarNullSeq h := fun z ↦ by
    refine squeeze_zero_norm (fun j ↦ ?_) ((hφ_ws |z|).comp hn_mono.tendsto_atTop)
    rw [Real.norm_eq_abs]
    have h1 := OrderedDual.abs_ofOrderedDual_apply_le (h j) z
    have h2 : OrderedDual.ofOrderedDual |h j| |z| ≤ OrderedDual.ofOrderedDual (φ (n j)) |z| :=
      OrderedDual.le_iff.mp ((hh_le j).trans (hp_le j)) |z| (abs_nonneg z)
    exact h1.trans h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((isAlmostLimitedSet_iff.mp hA).2 h hh_disj hh_ws (ε / 2) (half_pos hε))
  have hle_N : |OrderedDual.ofOrderedDual (h N) (a N)| ≤ ε / 2 := hN N le_rfl (a N) (haA N)
  have hgt_N : ε / 2 < OrderedDual.ofOrderedDual (h N) (a N) := (hh_eval N).symm ▸ hp_gt N
  linarith [le_abs_self (OrderedDual.ofOrderedDual (h N) (a N))]

end AlmostLimitedCollapse

end BanachLattice

/-! ### 2. Disjoint Criteria for Almost Limited and Positively Limited Operators -/

namespace ContinuousLinearMap

open BanachLattice

section DisjointCriteriaHelpers

private lemma abs_le_of_neg_le_and_le {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {a b : G} (h1 : -b ≤ a) (h2 : a ≤ b) : |a| ≤ b :=
  sup_le h2 (neg_le.mp h1)

private lemma posPart_le_abs' {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (a : G) : a⁺ ≤ |a| :=
  (le_add_of_nonneg_right (negPart_nonneg a)).trans_eq (posPart_add_negPart a)

private lemma negPart_le_abs' {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (a : G) : a⁻ ≤ |a| :=
  (le_add_of_nonneg_left (posPart_nonneg a)).trans_eq (posPart_add_negPart a)

private lemma norm_orderedDual_le_of_closedBall {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : OrderedDual X} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ Metric.closedBall (0 : X) 1, |OrderedDual.ofOrderedDual φ x| ≤ ε) : ‖φ‖ ≤ ε :=
  (OrderedDual.ofOrderedDual φ).opNorm_le_bound hε fun x ↦ by
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
    · exact ((OrderedDual.ofOrderedDual φ).le_opNorm x).trans (by rw [hx0, mul_zero, mul_zero])
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hz_mem : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
      have hval := h _ hz_mem
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos),
        inv_mul_le_iff₀ hxpos, mul_comm] at hval
      simpa [Real.norm_eq_abs] using hval

private lemma isAlmostLimitedOperator_iff_dualMap_tendsto_zero {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] {T : X →L[ℝ] F} :
    T.IsAlmostLimitedOperator ↔
      ∀ f : ℕ → OrderedDual F, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
        Tendsto (fun n ↦ ‖OrderedDual.dualMap T (f n)‖) atTop (𝓝 0) := by
  rw [isAlmostLimitedOperator_iff, isAlmostLimitedSet_iff]
  refine ⟨fun ⟨_, h⟩ f hd hf ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    fun h ↦ ⟨T.lipschitzWith.isBounded_image isBounded_closedBall, fun f hd hf ε hε ↦ ?_⟩⟩
  · filter_upwards [h f hd hf (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (norm_orderedDual_le_of_closedBall (half_pos hε).le fun x hx ↦ by
      simpa only [OrderedDual.dualMap_apply] using hn (T x) ⟨x, hx, rfl⟩).trans_lt
      (half_lt_self hε)
  · filter_upwards [(Metric.tendsto_nhds.mp (h f hd hf)) ε hε] with n hn
    rintro _ ⟨x, hx, rfl⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    have h1 := (OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n))).le_opNorm x
    rw [OrderedDual.dualMap_apply, OrderedDual.norm_ofOrderedDual] at h1
    exact h1.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hx)).trans hn.le)

private lemma abs_dualMap_isWeakStarNullSeq_of_isOrderBounded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hT : T.IsOrderBoundedOperator) {f : ℕ → OrderedDual F}
    (habs_f : OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|)) :
    OrderedDual.IsWeakStarNullSeq (fun n ↦ |OrderedDual.dualMap T (f n)|) := by
  suffices hpos : ∀ ⦃u : E⦄, 0 ≤ u →
      Tendsto (fun n ↦ OrderedDual.ofOrderedDual |OrderedDual.dualMap T (f n)| u) atTop (𝓝 0) by
    intro x
    have hsub := (hpos (posPart_nonneg x)).sub (hpos (negPart_nonneg x))
    rw [sub_self] at hsub
    simpa only [← map_sub, posPart_sub_negPart x] using hsub
  intro u hu
  obtain ⟨v, _, hv⟩ := isOrderBoundedOperator_iff_symm.mp hT hu
  refine squeeze_zero (fun n ↦ OrderedDual.nonneg_iff.mp (abs_nonneg _) u hu) (fun n ↦ ?_)
    (habs_f v)
  rw [OrderedDual.abs_apply_eq_sSup_Icc _ hu]
  have hne : ((fun w : E ↦ |OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n)) w|) ''
      Set.Icc (-u) u).Nonempty :=
    ⟨_, ⟨0, ⟨neg_nonpos.mpr hu, hu⟩, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  have hTw : T w ∈ Set.Icc (-v) v := hv ⟨w, hw, rfl⟩
  have habs_Tw : |T w| ≤ v := abs_le_of_neg_le_and_le hTw.1 hTw.2
  rw [OrderedDual.dualMap_apply]
  have h1 := OrderedDual.abs_ofOrderedDual_apply_le (f n) (T w)
  have h2 : OrderedDual.ofOrderedDual |f n| |T w| ≤ OrderedDual.ofOrderedDual |f n| v :=
    OrderedDual.le_iff.mp le_rfl _ (abs_nonneg _) |>.trans <| by
      have hp := OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) _ (sub_nonneg.mpr habs_Tw)
      rw [map_sub] at hp
      linarith
  exact h1.trans h2

private lemma tendsto_norm_dualMap_of_abs_isWeakStarNullSeq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} {f : ℕ → OrderedDual F}
    (habs_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ |OrderedDual.dualMap T (f n)|))
    (hdisj_eval : ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, 0 ≤ x n) → (∀ n, ‖x n‖ ≤ 1) →
      ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
        Tendsto (fun k ↦ OrderedDual.ofOrderedDual (f (φ k)) (T (x k))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖OrderedDual.dualMap T (f n)‖) atTop (𝓝 0) := by
  let g : ℕ → OrderedDual E := fun n ↦ OrderedDual.dualMap T (f n)
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hfreq_ε : ∃ᶠ k in atTop, ε < ‖|g k|‖ := hfreq.mono fun k hk ↦ by
    rw [norm_abs_eq_norm]
    have hge : δ ≤ ‖g k‖ := not_lt.mp fun hlt ↦ hk <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact hlt
    exact (half_lt_self hδ).trans_le hge
  obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfreq_ε
  let g' : ℕ → OrderedDual E := fun k ↦ |g (ψ k)|
  have hg'_nonneg (k : ℕ) : 0 ≤ g' k := abs_nonneg _
  have hg'_ws : OrderedDual.IsWeakStarNullSeq g' :=
    fun x ↦ (habs_ws x).comp hψ_mono.tendsto_atTop
  obtain ⟨m, u, hm_mono, hu_disj, hu0, hu1, hu_gt⟩ :=
    PaperLib.BanachLattice.exists_subseq_isDisjointSeq_nonneg_mem_closedBall_of_not_tendsto_zero
      hg'_nonneg hg'_ws hε hψ_gt
  let n : ℕ → ℕ := fun j ↦ ψ (m j)
  have hn_mono : StrictMono n := hψ_mono.comp hm_mono
  choose w hw_Icc hw_gt using fun j ↦
    OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply (g (n j)) (hu0 j) (hu_gt j)
  have hw_abs_le (j : ℕ) : |w j| ≤ u j := abs_le_of_neg_le_and_le (hw_Icc j).1 (hw_Icc j).2
  let wPos : ℕ → E := fun j ↦ (w j)⁺
  let wNeg : ℕ → E := fun j ↦ (w j)⁻
  have hwPos_le (j : ℕ) : wPos j ≤ u j := (posPart_le_abs' (w j)).trans (hw_abs_le j)
  have hwNeg_le (j : ℕ) : wNeg j ≤ u j := (negPart_le_abs' (w j)).trans (hw_abs_le j)
  have hwPos0 (j : ℕ) : 0 ≤ wPos j := posPart_nonneg _
  have hwNeg0 (j : ℕ) : 0 ≤ wNeg j := negPart_nonneg _
  have hwPos_disj : IsDisjointSeq wPos := hu_disj.mono_abs fun j ↦ by
    rw [abs_of_nonneg (hwPos0 j), abs_of_nonneg (hu0 j)]
    exact hwPos_le j
  have hwNeg_disj : IsDisjointSeq wNeg := hu_disj.mono_abs fun j ↦ by
    rw [abs_of_nonneg (hwNeg0 j), abs_of_nonneg (hu0 j)]
    exact hwNeg_le j
  have hwPos1 (j : ℕ) : ‖wPos j‖ ≤ 1 :=
    (norm_le_norm_of_nonneg_of_le (hwPos0 j) (hwPos_le j)).trans (hu1 j)
  have hwNeg1 (j : ℕ) : ‖wNeg j‖ ≤ 1 :=
    (norm_le_norm_of_nonneg_of_le (hwNeg0 j) (hwNeg_le j)).trans (hu1 j)
  have hlim_pos := hdisj_eval hwPos_disj hwPos0 hwPos1 hn_mono
  have hlim_neg := hdisj_eval hwNeg_disj hwNeg0 hwNeg1 hn_mono
  have hlim_w : Tendsto (fun j ↦ OrderedDual.ofOrderedDual (g (n j)) (w j)) atTop (𝓝 0) := by
    have hsub := hlim_pos.sub hlim_neg
    rw [sub_self] at hsub
    refine hsub.congr fun j ↦ ?_
    dsimp [g, wPos, wNeg]
    rw [← map_sub, ← map_sub, posPart_sub_negPart]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlim_w) (ε / 2) (half_pos hε))
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  linarith [hw_gt N, le_abs_self (OrderedDual.ofOrderedDual (g (n N)) (w N))]

end DisjointCriteriaHelpers

section AlmostLimitedDisjointCriteria

/-- **Elbour's operator corollary**: if `OrderedDual E` has weak*-sequentially continuous lattice
operations, then every almost limited operator `T : X →L[ℝ] E` into the Banach lattice `E` is
limited. -/
theorem IsAlmostLimitedOperator.isLimitedOperator_of_hasWeakStarSeqContinuousLatticeOps
    {X E : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasWeakStarSeqContinuousLatticeOps E] {T : X →L[ℝ] E} (hT : T.IsAlmostLimitedOperator) :
    T.IsLimitedOperator :=
  hT.isLimitedSet_of_hasWeakStarSeqContinuousLatticeOps

/-- **Elbour–Machrafi–Moussa disjoint criterion for almost limited operators**: for real Banach
lattices `E` and `F` and `T : E →L[ℝ] F`, assuming either that `T` is order-bounded and `F` has
property (d) or that `OrderedDual E` has weak*-sequentially continuous lattice operations, `T` is
almost limited if and only if `f_n (T x_n) → 0` for every disjoint nonnegative sequence `(x_n)` in
the closed unit ball of `E` and every disjoint weak*-null sequence `(f_n)` in `OrderedDual F`. -/
theorem isAlmostLimitedOperator_iff_disjoint_apply_tendsto_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F}
    (h : (T.IsOrderBoundedOperator ∧ HasPropertyD F) ∨ HasWeakStarSeqContinuousLatticeOps E) :
    T.IsAlmostLimitedOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, 0 ≤ x n) → (∀ n, ‖x n‖ ≤ 1) →
        ∀ ⦃f : ℕ → OrderedDual F⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
          Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) (T (x n))) atTop (𝓝 0) := by
  rw [isAlmostLimitedOperator_iff_dualMap_tendsto_zero]
  refine ⟨fun hT x _ _ hx1 f hf_disj hf_ws ↦ ?_, fun hcond f hf_disj hf_ws ↦ ?_⟩
  · refine squeeze_zero_norm (fun n ↦ ?_) (hT f hf_disj hf_ws)
    rw [Real.norm_eq_abs, ← OrderedDual.dualMap_apply]
    have h1 := (OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n))).le_opNorm (x n)
    rw [OrderedDual.norm_ofOrderedDual] at h1
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) (hx1 n))
  · have habs_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ |OrderedDual.dualMap T (f n)|) := by
      rcases h with ⟨hT_ob, hDF⟩ | hWE
      · exact abs_dualMap_isWeakStarNullSeq_of_isOrderBounded hT_ob
          (hDF.abs_isWeakStarNullSeq hf_disj hf_ws)
      · have hg_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.dualMap T (f n)) :=
          fun z ↦ by simpa only [OrderedDual.dualMap_apply] using hf_ws (T z)
        exact (hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq.mp hWE) hg_ws
    refine tendsto_norm_dualMap_of_abs_isWeakStarNullSeq habs_ws
      fun x hx_disj hx0 hx1 φ hφ_mono ↦ ?_
    have hfφ_disj : IsDisjointSeq (fun k ↦ f (φ k)) := hf_disj.subseq hφ_mono.injective
    have hfφ_ws : OrderedDual.IsWeakStarNullSeq (fun k ↦ f (φ k)) :=
      fun y ↦ (hf_ws y).comp hφ_mono.tendsto_atTop
    exact hcond hx_disj hx0 hx1 hfφ_disj hfφ_ws

/-- **Positive-dual reduction for almost limited operators**: when `T : E →L[ℝ] F` is
order-bounded and `F` has property (d), to prove that `T` is almost limited it suffices to check
`f_n (T x_n) → 0` for disjoint nonnegative sequences `(x_n)` in the closed unit ball of `E` and
disjoint nonnegative weak*-null sequences `(f_n)` in `OrderedDual F`. -/
theorem isAlmostLimitedOperator_of_nonneg_disjoint_apply_tendsto_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [hDF : HasPropertyD F]
    {T : E →L[ℝ] F} (hT : T.IsOrderBoundedOperator)
    (h : ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, 0 ≤ x n) → (∀ n, ‖x n‖ ≤ 1) →
      ∀ ⦃f : ℕ → OrderedDual F⦄, IsDisjointSeq f → (∀ n, 0 ≤ f n) →
        OrderedDual.IsWeakStarNullSeq f →
        Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) (T (x n))) atTop (𝓝 0)) :
    T.IsAlmostLimitedOperator := by
  refine (isAlmostLimitedOperator_iff_disjoint_apply_tendsto_zero (Or.inl ⟨hT, hDF⟩)).mpr
    fun x hx_disj hx0 hx1 f hf_disj hf_ws ↦ ?_
  have habs_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|) :=
    hDF.abs_isWeakStarNullSeq hf_disj hf_ws
  let fPos : ℕ → OrderedDual F := fun n ↦ (f n)⁺
  let fNeg : ℕ → OrderedDual F := fun n ↦ (f n)⁻
  have hfPos0 (n : ℕ) : 0 ≤ fPos n := posPart_nonneg _
  have hfNeg0 (n : ℕ) : 0 ≤ fNeg n := negPart_nonneg _
  have hfPos_disj : IsDisjointSeq fPos := hf_disj.mono_abs fun n ↦ by
    rw [abs_of_nonneg (hfPos0 n)]
    exact posPart_le_abs' (f n)
  have hfNeg_disj : IsDisjointSeq fNeg := hf_disj.mono_abs fun n ↦ by
    rw [abs_of_nonneg (hfNeg0 n)]
    exact negPart_le_abs' (f n)
  have hfPos_ws : OrderedDual.IsWeakStarNullSeq fPos := fun y ↦ by
    refine squeeze_zero_norm (fun n ↦ ?_) (habs_ws |y|)
    rw [Real.norm_eq_abs]
    have h1 := OrderedDual.abs_ofOrderedDual_apply_le (fPos n) y
    rw [abs_of_nonneg (hfPos0 n)] at h1
    exact h1.trans (OrderedDual.le_iff.mp (posPart_le_abs' (f n)) |y| (abs_nonneg y))
  have hfNeg_ws : OrderedDual.IsWeakStarNullSeq fNeg := fun y ↦ by
    refine squeeze_zero_norm (fun n ↦ ?_) (habs_ws |y|)
    rw [Real.norm_eq_abs]
    have h1 := OrderedDual.abs_ofOrderedDual_apply_le (fNeg n) y
    rw [abs_of_nonneg (hfNeg0 n)] at h1
    exact h1.trans (OrderedDual.le_iff.mp (negPart_le_abs' (f n)) |y| (abs_nonneg y))
  have hsub := (h hx_disj hx0 hx1 hfPos_disj hfPos0 hfPos_ws).sub
    (h hx_disj hx0 hx1 hfNeg_disj hfNeg0 hfNeg_ws)
  rw [sub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  have hfn : fPos n - fNeg n = f n := posPart_sub_negPart (f n)
  calc OrderedDual.ofOrderedDual (fPos n) (T (x n)) -
        OrderedDual.ofOrderedDual (fNeg n) (T (x n))
      = OrderedDual.ofOrderedDual (fPos n - fNeg n) (T (x n)) := by simp
    _ = OrderedDual.ofOrderedDual (f n) (T (x n)) := by rw [hfn]

/-- Equivalence form of the positive-dual disjoint criterion for order-bounded almost limited
operators into Banach lattices with property (d). -/
theorem isAlmostLimitedOperator_iff_nonneg_disjoint_apply_tendsto_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasPropertyD F]
    {T : E →L[ℝ] F} (hT : T.IsOrderBoundedOperator) :
    T.IsAlmostLimitedOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, 0 ≤ x n) → (∀ n, ‖x n‖ ≤ 1) →
        ∀ ⦃f : ℕ → OrderedDual F⦄, IsDisjointSeq f → (∀ n, 0 ≤ f n) →
          OrderedDual.IsWeakStarNullSeq f →
          Tendsto (fun n ↦ OrderedDual.ofOrderedDual (f n) (T (x n))) atTop (𝓝 0) :=
  ⟨fun halim x hx_disj hx0 hx1 f hf_disj _ hf_ws ↦
    (isAlmostLimitedOperator_iff_disjoint_apply_tendsto_zero
      (Or.inl ⟨hT, ‹_›⟩)).mp halim hx_disj hx0 hx1 hf_disj hf_ws,
    isAlmostLimitedOperator_of_nonneg_disjoint_apply_tendsto_zero hT⟩

end AlmostLimitedDisjointCriteria

section PositivelyLimitedDisjointCriterion

/-- **Ardakani–Chen disjoint criterion for positively limited operators**: for a real Banach
lattice `E`, a real normed Riesz space `F`, and `T : E →L[ℝ] F`, assuming either that `T` is
order-bounded or that `OrderedDual E` has weak*-sequentially continuous lattice operations, `T` is
positively limited if and only if `(T' f_n) (x_n) → 0` for every disjoint norm-bounded nonnegative
sequence `(x_n)` in `E` and every nonnegative weak*-null sequence `(f_n)` in `OrderedDual F`. -/
theorem isPositivelyLimitedOperator_iff_disjoint_apply_tendsto_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F}
    (h : T.IsOrderBoundedOperator ∨ HasWeakStarSeqContinuousLatticeOps E) :
    T.IsPositivelyLimitedOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (range x) →
        ∀ ⦃f : ℕ → OrderedDual F⦄, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
          Tendsto (fun n ↦ OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n)) (x n))
            atTop (𝓝 0) := by
  rw [isPositivelyLimitedOperator_iff]
  refine ⟨fun hT x _ _ hx_bdd f hf0 hf_ws ↦ ?_, fun hcond f hf0 hf_ws ↦ ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
    let M : ℝ := max C 0
    have hM0 : 0 ≤ M := le_max_right C 0
    have hlim : Tendsto (fun n ↦ ‖(OrderedDual.ofOrderedDual (f n)).comp T‖ * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hT f hf0 hf_ws).mul_const M
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs, OrderedDual.dualMap_apply]
    have h1 := ((OrderedDual.ofOrderedDual (f n)).comp T).le_opNorm (x n)
    have hxn : ‖x n‖ ≤ M := (hC _ (mem_range_self n)).trans (le_max_left C 0)
    exact h1.trans (mul_le_mul_of_nonneg_left hxn (norm_nonneg _))
  · have habs_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ |OrderedDual.dualMap T (f n)|) := by
      rcases h with hT_ob | hWE
      · refine abs_dualMap_isWeakStarNullSeq_of_isOrderBounded hT_ob (fun y ↦ ?_)
        simpa only [abs_of_nonneg (hf0 _)] using hf_ws y
      · have hg_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.dualMap T (f n)) :=
          fun z ↦ by simpa only [OrderedDual.dualMap_apply] using hf_ws (T z)
        exact (hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq.mp hWE) hg_ws
    have hnorm := tendsto_norm_dualMap_of_abs_isWeakStarNullSeq habs_ws
      fun x hx_disj hx0 hx1 φ hφ_mono ↦ by
        have hx_bdd : Bornology.IsBounded (range x) :=
          isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact hx1 k⟩
        have hfφ0 (k : ℕ) : 0 ≤ f (φ k) := hf0 (φ k)
        have hfφ_ws : OrderedDual.IsWeakStarNullSeq (fun k ↦ f (φ k)) :=
          fun y ↦ (hf_ws y).comp hφ_mono.tendsto_atTop
        simpa only [OrderedDual.dualMap_apply] using hcond hx_disj hx0 hx_bdd hfφ0 hfφ_ws
    refine hnorm.congr fun n ↦ ?_
    have heq : OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n)) =
        (OrderedDual.ofOrderedDual (f n)).comp T := by
      ext z
      exact OrderedDual.dualMap_apply T (f n) z
    rw [← OrderedDual.norm_ofOrderedDual, heq]

end PositivelyLimitedDisjointCriterion

/-! ### 3. Elbour's Adjoint Theorem and Bouras–Lhaimer–Moussa Positive `aMwc` Theorem -/

section AdjointAndAlmostMWeaklyCompact

/-- **Elbour's adjoint theorem**: for any continuous linear operator `T : X →L[ℝ] F` from a real
seminormed space `X` into a real normed Riesz space `F`, if `T` is almost limited then its order
adjoint `OrderedDual.dualMap T : OrderedDual F →L[ℝ] OrderedDual X` is almost Dunford–Pettis. -/
theorem IsAlmostLimitedOperator.isAlmostDunfordPettisOperator_dualMap {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] {T : X →L[ℝ] F} (hT : T.IsAlmostLimitedOperator) :
    (OrderedDual.dualMap T).IsAlmostDunfordPettisOperator := by
  rw [isAlmostDunfordPettisOperator_iff]
  intro f hf_disj hf_wk
  have hf_ws : OrderedDual.IsWeakStarNullSeq f :=
    ((OrderedDual.isWeakNullSeq_def f).mpr hf_wk).isWeakStarNullSeq
  exact isAlmostLimitedOperator_iff_dualMap_tendsto_zero.mp hT f hf_disj hf_ws

private lemma tendsto_toWeakSpace_of_isDisjointSeq_oc_dual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm (OrderedDual E)] {x : ℕ → E}
    (hx_bdd : Bornology.IsBounded (range x)) (hx_disj : IsDisjointSeq x) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) :=
  PaperLib.BanachLattice.tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual
    hx_bdd hx_disj

/-- **Bouras–Lhaimer–Moussa theorem (order-continuous dual norm form)**: if `OrderedDual E` has
order-continuous norm, then every positive almost limited operator `T : E →L[ℝ] F` between real
normed Riesz spaces is almost M-weakly compact. -/
theorem IsAlmostLimitedOperator.isAlmostMWeaklyCompactOperator_of_hasOrderContinuousNorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hT_pos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (hT : T.IsAlmostLimitedOperator) :
    T.IsAlmostMWeaklyCompactOperator := by
  rw [isAlmostMWeaklyCompactOperator_iff]
  intro x hx_disj hx_bdd g g₀ hg
  have hx_wk : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) :=
    tendsto_toWeakSpace_of_isDisjointSeq_oc_dual hx_bdd hx_disj
  have hg₀_lim : Tendsto (fun n ↦ g₀ (T (x n))) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0 ▸ hx_wk))
      (g₀.comp T)
    simpa using heval
  suffices hdiff : Tendsto (fun n ↦ (g n - g₀) (T (x n))) atTop (𝓝 0) by
    simpa only [_root_.sub_apply, sub_add_cancel, add_zero] using hdiff.add hg₀_lim
  let h : ℕ → OrderedDual F := fun n ↦ OrderedDual.toOrderedDual (g n - g₀)
  have hh_wn : Tendsto (fun n ↦ toWeakSpace ℝ (OrderedDual F) (h n)) atTop (𝓝 0) := by
    rw [← OrderedDual.isWeakNullSeq_def, OrderedDual.isWeakNullSeq_iff_ofOrderedDual]
    have hsub := hg.sub (tendsto_const_nhds (x := toWeakSpace ℝ (StrongDual ℝ F) g₀))
    simpa [h, sub_self] using hsub
  let W : Set (OrderedDual F) := insert 0 (range h)
  have hW_cpt : IsCompact (toWeakSpace ℝ (OrderedDual F) '' W) := by
    rw [image_insert_eq, ← range_comp]
    have hh0 : Tendsto (toWeakSpace ℝ (OrderedDual F) ∘ h) atTop
        (𝓝 (toWeakSpace ℝ (OrderedDual F) 0)) := hh_wn
    exact hh0.isCompact_insert_range
  have hW_rel : IsCompact (closure (toWeakSpace ℝ (OrderedDual F) '' W)) := by
    rwa [hW_cpt.isClosed.closure_eq]
  have hW_bdd : Bornology.IsBounded W := hW_rel.isBounded_toWeakSpace_preimage.subset
    ((subset_preimage_image (toWeakSpace ℝ (OrderedDual F)) W).trans
      (preimage_mono subset_closure))
  have hdual_pos : ∀ ⦃φ : OrderedDual F⦄, 0 ≤ φ → 0 ≤ OrderedDual.dualMap T φ := fun φ hφ ↦
    OrderedDual.nonneg_iff.mpr fun z hz ↦ by
      rw [OrderedDual.dualMap_apply]
      exact OrderedDual.nonneg_iff.mp hφ (T z) (hT_pos hz)
  have hdual_mono : ∀ ⦃φ ψ : OrderedDual F⦄, φ ≤ ψ →
      OrderedDual.dualMap T φ ≤ OrderedDual.dualMap T ψ := fun φ ψ hle ↦ by
    have h0 := hdual_pos (sub_nonneg.mpr hle)
    rwa [map_sub, sub_nonneg] at h0
  let ρ : OrderedDual F → ℝ := fun φ ↦ ‖OrderedDual.dualMap T |φ|‖
  have hρ_solid : ∀ ⦃φ ψ : OrderedDual F⦄, |φ| ≤ |ψ| → ρ φ ≤ ρ ψ := fun φ ψ hle ↦
    norm_le_norm_of_nonneg_of_le (hdual_pos (abs_nonneg φ)) (hdual_mono hle)
  have hρ_add : ∀ φ ψ : OrderedDual F, ρ (φ + ψ) ≤ ρ φ + ρ ψ := fun φ ψ ↦ by
    have h1 : ‖OrderedDual.dualMap T |φ + ψ|‖ ≤
        ‖OrderedDual.dualMap T |φ| + OrderedDual.dualMap T |ψ|‖ := by
      have hle := hdual_mono (abs_add_le φ ψ)
      rw [map_add] at hle
      exact norm_le_norm_of_nonneg_of_le (hdual_pos (abs_nonneg _)) hle
    exact h1.trans (norm_add_le _ _)
  have hρ_cont : ∃ L ≥ 0, ∀ φ : OrderedDual F, ρ φ ≤ L * ‖φ‖ :=
    ⟨‖OrderedDual.dualMap T‖, norm_nonneg _, fun φ ↦ by
      simpa only [ρ, norm_abs_eq_norm] using (OrderedDual.dualMap T).le_opNorm |φ|⟩
  have hρ_disj : ∀ d : ℕ → OrderedDual F, (∀ n, d n ∈ solidHull W) → IsDisjointSeq d →
      Tendsto (fun n ↦ ρ (d n)) atTop (𝓝 0) := fun d hd_mem hd_disj ↦ by
    have habs_wk : Tendsto (fun n ↦ toWeakSpace ℝ (OrderedDual F) |d n|) atTop (𝓝 0) :=
      PaperLib.BanachLattice.tendsto_toWeakSpace_abs_of_isDisjointSeq_mem_solidHull
        hW_rel hd_disj hd_mem
    exact hT.isAlmostDunfordPettisOperator_dualMap hd_disj.abs habs_wk
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hx_norm (n : ℕ) : ‖x n‖ ≤ M := (hC _ (mem_range_self n)).trans (le_max_left C 0)
  have hx_abs_bdd : Bornology.IsBounded (range fun n ↦ |x n|) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by
      rintro _ ⟨n, rfl⟩
      rw [norm_abs_eq_norm]
      exact hx_norm n⟩
  have hx_abs_wk : Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 0) :=
    tendsto_toWeakSpace_of_isDisjointSeq_oc_dual hx_abs_bdd hx_disj.abs
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨r, w, _, hw_approx⟩ :=
    exists_le_solidSeminorm_sub_posPart hW_bdd hρ_add hρ_solid hρ_cont hρ_disj hη
  let Ψ : OrderedDual F := (4 : ℝ) ^ r • ∑ j : Fin r, |w j|
  have hΨ_lim : Tendsto (fun n ↦ OrderedDual.ofOrderedDual (OrderedDual.dualMap T Ψ) |x n|)
      atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0 ▸ hx_abs_wk))
      (OrderedDual.ofOrderedDual (OrderedDual.dualMap T Ψ))
    simpa using heval
  filter_upwards [(Metric.tendsto_nhds.mp hΨ_lim) (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have hT_abs (z : E) : |T z| ≤ T |z| := by
    refine abs_le_of_neg_le_and_le ?_ ?_
    · have h1 := hT_pos (sub_nonneg.mpr (neg_le_abs z))
      rwa [map_sub, map_neg, sub_neg_eq_add, ← neg_le_iff_add_nonneg'] at h1
    · have h2 := hT_pos (sub_nonneg.mpr (le_abs_self z))
      rwa [map_sub, sub_nonneg] at h2
  have hh_mem : h n ∈ W := mem_insert_of_mem _ (mem_range_self n)
  have hrem_norm : ‖OrderedDual.dualMap T ((|h n| - Ψ)⁺)‖ ≤ η := by
    have hw_n := hw_approx (h n) hh_mem
    dsimp only [ρ] at hw_n
    rwa [abs_of_nonneg (posPart_nonneg _)] at hw_n
  have hdecomp : |h n| ≤ (|h n| - Ψ)⁺ + Ψ := by
    have h1 : |h n| - Ψ ≤ (|h n| - Ψ)⁺ := le_posPart _
    calc |h n| = (|h n| - Ψ) + Ψ := (sub_add_cancel |h n| Ψ).symm
      _ ≤ (|h n| - Ψ)⁺ + Ψ := add_le_add_left h1 Ψ
  have hstep1 : |(g n - g₀) (T (x n))| ≤
      OrderedDual.ofOrderedDual (OrderedDual.dualMap T |h n|) |x n| := by
    have h1 : |(g n - g₀) (T (x n))| = |OrderedDual.ofOrderedDual (h n) (T (x n))| := by
      simp [h]
    rw [h1, OrderedDual.dualMap_apply]
    refine (OrderedDual.abs_ofOrderedDual_apply_le (h n) (T (x n))).trans ?_
    have hp := OrderedDual.nonneg_iff.mp (abs_nonneg (h n)) _ (sub_nonneg.mpr (hT_abs (x n)))
    rw [map_sub] at hp
    linarith
  have hstep2 : OrderedDual.ofOrderedDual (OrderedDual.dualMap T |h n|) |x n| ≤
      OrderedDual.ofOrderedDual (OrderedDual.dualMap T ((|h n| - Ψ)⁺)) |x n| +
        OrderedDual.ofOrderedDual (OrderedDual.dualMap T Ψ) |x n| := by
    have hle := OrderedDual.le_iff.mp (hdual_mono hdecomp) |x n| (abs_nonneg (x n))
    simpa only [map_add, _root_.add_apply] using hle
  have hrem_eval : OrderedDual.ofOrderedDual (OrderedDual.dualMap T ((|h n| - Ψ)⁺)) |x n| <
      ε / 2 := by
    have h1 := (OrderedDual.ofOrderedDual (OrderedDual.dualMap T ((|h n| - Ψ)⁺))).le_opNorm |x n|
    rw [OrderedDual.norm_ofOrderedDual, norm_abs_eq_norm] at h1
    have h2 : OrderedDual.ofOrderedDual (OrderedDual.dualMap T ((|h n| - Ψ)⁺)) |x n| ≤ η * M :=
      ((le_abs_self _).trans h1).trans (mul_le_mul hrem_norm (hx_norm n) (norm_nonneg _) hη.le)
    have h3 : η * M < ε / 2 := by
      dsimp [η]
      have hlt : M < M + 1 := lt_add_one M
      calc ε / (2 * (M + 1)) * M < ε / (2 * (M + 1)) * (M + 1) :=
            mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
    exact h2.trans_lt h3
  have hΨ_eval : OrderedDual.ofOrderedDual (OrderedDual.dualMap T Ψ) |x n| < ε / 2 :=
    (le_abs_self _).trans_lt hn
  linarith

/-- **Bouras–Lhaimer–Moussa theorem**: if `OrderedDual E` is a KB-space, then every positive
almost limited operator `T : E →L[ℝ] F` between real normed Riesz spaces is almost M-weakly
compact. -/
theorem IsAlmostLimitedOperator.isAlmostMWeaklyCompactOperator_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hT_pos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (hT : T.IsAlmostLimitedOperator) :
    T.IsAlmostMWeaklyCompactOperator := by
  have : HasOrderContinuousNorm (OrderedDual E) := IsKBSpace.hasOrderContinuousNorm
  exact hT.isAlmostMWeaklyCompactOperator_of_hasOrderContinuousNorm hT_pos

end AdjointAndAlmostMWeaklyCompact

/-! ### 4. Norm-Closedness of `p-Lim` and Complete Regular Enveloping Spaces -/

section PositivelyLimitedSubmodule

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- The sum of two positively limited operators is positively limited. -/
theorem IsPositivelyLimitedOperator.add {S T : X →L[ℝ] F}
    (hS : S.IsPositivelyLimitedOperator) (hT : T.IsPositivelyLimitedOperator) :
    (S + T).IsPositivelyLimitedOperator := fun f hf0 hf_ws ↦ by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (hS f hf0 hf_ws).add (hT f hf0 hf_ws))
  have hcomp : (OrderedDual.ofOrderedDual (f n)).comp (S + T) =
      (OrderedDual.ofOrderedDual (f n)).comp S + (OrderedDual.ofOrderedDual (f n)).comp T := by
    ext x
    simp
  rw [hcomp]
  exact norm_add_le _ _

/-- Scalar multiples of positively limited operators are positively limited. -/
theorem IsPositivelyLimitedOperator.smul (c : ℝ) {T : X →L[ℝ] F}
    (hT : T.IsPositivelyLimitedOperator) : (c • T).IsPositivelyLimitedOperator :=
  fun f hf0 hf_ws ↦ by
    have hlim : Tendsto (fun n ↦ |c| * ‖(OrderedDual.ofOrderedDual (f n)).comp T‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hT f hf0 hf_ws).const_mul |c|
    refine hlim.congr fun n ↦ ?_
    have hcomp : (OrderedDual.ofOrderedDual (f n)).comp (c • T) =
        c • ((OrderedDual.ofOrderedDual (f n)).comp T) := by
      ext x
      simp
    rw [hcomp, norm_smul, Real.norm_eq_abs]

/-- Negation preserves positively limited operators. -/
theorem IsPositivelyLimitedOperator.neg {T : X →L[ℝ] F}
    (hT : T.IsPositivelyLimitedOperator) : (-T).IsPositivelyLimitedOperator := by
  simpa only [neg_one_smul] using hT.smul (-1)

/-- Differences of positively limited operators are positively limited. -/
theorem IsPositivelyLimitedOperator.sub {S T : X →L[ℝ] F}
    (hS : S.IsPositivelyLimitedOperator) (hT : T.IsPositivelyLimitedOperator) :
    (S - T).IsPositivelyLimitedOperator := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

variable (X F) in
/-- The real vector subspace of positively limited operators inside `X →L[ℝ] F`. -/
def positivelyLimitedSubmodule : Submodule ℝ (X →L[ℝ] F) where
  carrier := {T : X →L[ℝ] F | T.IsPositivelyLimitedOperator}
  zero_mem' := isPositivelyLimitedOperator_zero
  add_mem' hS hT := hS.add hT
  smul_mem' c _ hT := hT.smul c

@[simp, grind =]
theorem mem_positivelyLimitedSubmodule {T : X →L[ℝ] F} :
    T ∈ positivelyLimitedSubmodule X F ↔ T.IsPositivelyLimitedOperator := Iff.rfl

theorem coe_positivelyLimitedSubmodule :
    (positivelyLimitedSubmodule X F : Set (X →L[ℝ] F)) =
      {T : X →L[ℝ] F | T.IsPositivelyLimitedOperator} := by rfl

/-- Positively limited operators into a complete preordered normed space are closed under
operator-norm limits of sequences. -/
theorem isPositivelyLimitedOperator_of_tendsto [CompleteSpace F]
    {S : ℕ → X →L[ℝ] F} {T : X →L[ℝ] F}
    (hS : ∀ n, (S n).IsPositivelyLimitedOperator) (hlim : Tendsto S atTop (𝓝 T)) :
    T.IsPositivelyLimitedOperator := by
  intro f hf0 hf_ws
  obtain ⟨M, hM0, hM⟩ := hf_ws.exists_norm_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim) δ hδ).exists
  rw [dist_eq_norm, norm_sub_rev] at hk
  filter_upwards [(Metric.tendsto_nhds.mp (hS k f hf0 hf_ws)) (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  have hsplit : (OrderedDual.ofOrderedDual (f n)).comp T =
      (OrderedDual.ofOrderedDual (f n)).comp (T - S k) +
        (OrderedDual.ofOrderedDual (f n)).comp (S k) := by
    ext x
    simp [sub_eq_add_neg]
  have hbound : ‖(OrderedDual.ofOrderedDual (f n)).comp (T - S k)‖ < ε / 2 := by
    have h1 := opNorm_comp_le (OrderedDual.ofOrderedDual (f n)) (T - S k)
    rw [OrderedDual.norm_ofOrderedDual] at h1
    have h2 : ‖f n‖ * ‖T - S k‖ ≤ M * δ :=
      mul_le_mul (hM n) hk.le (norm_nonneg _) hM0
    have h3 : M * δ < ε / 2 := by
      dsimp [δ]
      calc M * (ε / (2 * (M + 1))) < (M + 1) * (ε / (2 * (M + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one M) hδ
        _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
    exact (h1.trans h2).trans_lt h3
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hbound hn).trans_eq (add_halves ε))

/-- The submodule `positivelyLimitedSubmodule X F` is norm-closed in `X →L[ℝ] F` whenever `F` is
complete. -/
theorem isClosed_positivelyLimitedSubmodule [CompleteSpace F] :
    IsClosed (positivelyLimitedSubmodule X F : Set (X →L[ℝ] F)) :=
  IsSeqClosed.isClosed fun _ _ hS hlim ↦ isPositivelyLimitedOperator_of_tendsto hS hlim

/-- Typeclass instance recording norm-closedness of `positivelyLimitedSubmodule X F`. -/
instance instIsClosedPositivelyLimitedSubmodule [CompleteSpace F] :
    IsClosed (positivelyLimitedSubmodule X F : Set (X →L[ℝ] F)) :=
  isClosed_positivelyLimitedSubmodule

end PositivelyLimitedSubmodule

section RegularEnvelopingDefs

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- The positive cone `{S ∈ P | ∀ x ≥ 0, 0 ≤ S x}` of a submodule `P` of `E →L[ℝ] F`. -/
def positiveConeOfSubmodule (P : Submodule ℝ (E →L[ℝ] F)) : Set (E →L[ℝ] F) :=
  {S : E →L[ℝ] F | S ∈ P ∧ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x}

theorem positiveConeOfSubmodule_def (P : Submodule ℝ (E →L[ℝ] F)) :
    positiveConeOfSubmodule P = {S : E →L[ℝ] F | S ∈ P ∧ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x} := by rfl

@[simp, grind =]
theorem mem_positiveConeOfSubmodule {P : Submodule ℝ (E →L[ℝ] F)} {S : E →L[ℝ] F} :
    S ∈ positiveConeOfSubmodule P ↔ S ∈ P ∧ ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x := by rfl

/-- The regular enveloping subspace `span(P_+)` generated by the positive operators in `P`. -/
def regularEnvelopingSubmodule (P : Submodule ℝ (E →L[ℝ] F)) : Submodule ℝ (E →L[ℝ] F) :=
  Submodule.span ℝ (positiveConeOfSubmodule P)

theorem regularEnvelopingSubmodule_def (P : Submodule ℝ (E →L[ℝ] F)) :
    regularEnvelopingSubmodule P = Submodule.span ℝ (positiveConeOfSubmodule P) := by rfl

/-- `regularEnvelopingSubmodule P` is contained in `P`. -/
theorem regularEnvelopingSubmodule_le (P : Submodule ℝ (E →L[ℝ] F)) :
    regularEnvelopingSubmodule P ≤ P :=
  Submodule.span_le.mpr fun _ hS ↦ hS.1

/-- The enveloping norm `‖T‖_{r-P} = inf {‖S‖ : S ∈ P, ∀ x ≥ 0, -S x ≤ T x ≤ S x}` associated to
a submodule `P` of `E →L[ℝ] F`. -/
noncomputable def envelopingNorm (P : Submodule ℝ (E →L[ℝ] F)) (T : E →L[ℝ] F) : ℝ :=
  sInf {r : ℝ | ∃ S ∈ P, (∀ ⦃x : E⦄, 0 ≤ x → -S x ≤ T x ∧ T x ≤ S x) ∧ r = ‖S‖}

theorem envelopingNorm_def (P : Submodule ℝ (E →L[ℝ] F)) (T : E →L[ℝ] F) :
    envelopingNorm P T =
      sInf {r : ℝ | ∃ S ∈ P, (∀ ⦃x : E⦄, 0 ≤ x → -S x ≤ T x ∧ T x ≤ S x) ∧ r = ‖S‖} := by rfl

private def envelopingNormSet (P : Submodule ℝ (E →L[ℝ] F)) (T : E →L[ℝ] F) : Set ℝ :=
  {r : ℝ | ∃ S ∈ P, (∀ ⦃x : E⦄, 0 ≤ x → -S x ≤ T x ∧ T x ≤ S x) ∧ r = ‖S‖}

/-- Wrapper type equipping `regularEnvelopingSubmodule P` with its enveloping norm `‖·‖_{r-P}`. -/
@[ext]
structure RegularEnveloping (P : Submodule ℝ (E →L[ℝ] F)) where
  /-- Underlying operator in `regularEnvelopingSubmodule P`. -/
  val : regularEnvelopingSubmodule P

namespace RegularEnveloping

variable {P : Submodule ℝ (E →L[ℝ] F)}

/-- Additive commutative group structure on `RegularEnveloping P` inherited from
`regularEnvelopingSubmodule P`. -/
instance instAddCommGroup : AddCommGroup (RegularEnveloping P) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := RegularEnveloping.ext (add_assoc _ _ _)
  zero_add _ := RegularEnveloping.ext (zero_add _)
  add_zero _ := RegularEnveloping.ext (add_zero _)
  neg_add_cancel _ := RegularEnveloping.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := RegularEnveloping.ext (sub_eq_add_neg _ _)
  add_comm _ _ := RegularEnveloping.ext (add_comm _ _)
  nsmul_zero _ := RegularEnveloping.ext (zero_nsmul _)
  nsmul_succ _ _ := RegularEnveloping.ext (succ_nsmul _ _)
  zsmul_zero' _ := RegularEnveloping.ext (zero_zsmul _)
  zsmul_succ' n x := RegularEnveloping.ext <| Subtype.ext <| by
    change ((n + 1 : ℕ) : ℤ) • (x.val : E →L[ℝ] F) = (n : ℤ) • (x.val : E →L[ℝ] F) + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n x := RegularEnveloping.ext <| Subtype.ext <| by
    change Int.negSucc n • (x.val : E →L[ℝ] F) = -(((n + 1 : ℕ) : ℤ) • (x.val : E →L[ℝ] F))
    rw [negSucc_zsmul, natCast_zsmul]

@[simp, grind =] theorem val_zero : (0 : RegularEnveloping P).val = 0 := rfl

@[simp, grind =] theorem val_add (x y : RegularEnveloping P) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg (x : RegularEnveloping P) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub (x y : RegularEnveloping P) : (x - y).val = x.val - y.val := rfl

@[simp, grind =]
theorem val_nsmul (n : ℕ) (x : RegularEnveloping P) : (n • x).val = n • x.val := rfl

@[simp, grind =]
theorem val_zsmul (z : ℤ) (x : RegularEnveloping P) : (z • x).val = z • x.val := rfl

/-- Real vector space structure on `RegularEnveloping P` inherited from
`regularEnvelopingSubmodule P`. -/
instance instModule : Module ℝ (RegularEnveloping P) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := RegularEnveloping.ext (one_smul _ _)
  mul_smul _ _ _ := RegularEnveloping.ext (mul_smul _ _ _)
  smul_zero _ := RegularEnveloping.ext (smul_zero _)
  smul_add _ _ _ := RegularEnveloping.ext (smul_add _ _ _)
  add_smul _ _ _ := RegularEnveloping.ext (add_smul _ _ _)
  zero_smul _ := RegularEnveloping.ext (zero_smul _ _)

@[simp, grind =]
theorem val_smul (c : ℝ) (x : RegularEnveloping P) : (c • x).val = c • x.val := rfl

/-- Enveloping norm instance on `RegularEnveloping P`. -/
noncomputable instance instNorm : Norm (RegularEnveloping P) where
  norm x := envelopingNorm P (x.val : E →L[ℝ] F)

theorem norm_def (x : RegularEnveloping P) :
    ‖x‖ = envelopingNorm P (x.val : E →L[ℝ] F) := rfl

end RegularEnveloping

end RegularEnvelopingDefs

section RegularEnvelopingConeSpan

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] [IsOrderedAddMonoid F]

private lemma RegularEnveloping.norm_neg_eq {P : Submodule ℝ (E →L[ℝ] F)}
    (x : RegularEnveloping P) : ‖-x‖ = ‖x‖ := by
  change sInf (envelopingNormSet P (-(x.val : E →L[ℝ] F))) =
    sInf (envelopingNormSet P (x.val : E →L[ℝ] F))
  congr 1
  ext r
  refine ⟨fun ⟨S, hS, hdom, hr⟩ ↦ ⟨S, hS, fun z hz ↦ ?_, hr⟩,
    fun ⟨S, hS, hdom, hr⟩ ↦ ⟨S, hS, fun z hz ↦ ?_, hr⟩⟩
  · obtain ⟨h1, h2⟩ := hdom hz
    simp only [_root_.neg_apply] at h1 h2
    exact ⟨neg_le.mp h2, neg_le_neg_iff.mp h1⟩
  · obtain ⟨h1, h2⟩ := hdom hz
    simp only [_root_.neg_apply]
    exact ⟨neg_le_neg_iff.mpr h2, neg_le.mpr h1⟩

variable [PosSMulMono ℝ F]

/-- An operator belongs to `regularEnvelopingSubmodule P` if and only if it is the difference of
two positive operators in `P`. -/
theorem mem_regularEnvelopingSubmodule_iff {P : Submodule ℝ (E →L[ℝ] F)} {T : E →L[ℝ] F} :
    T ∈ regularEnvelopingSubmodule P ↔
      ∃ S₁ S₂ : E →L[ℝ] F, S₁ ∈ positiveConeOfSubmodule P ∧
        S₂ ∈ positiveConeOfSubmodule P ∧ T = S₁ - S₂ := by
  refine ⟨fun hT ↦ ?_, fun ⟨S₁, S₂, hS₁, hS₂, hEq⟩ ↦ hEq ▸
    sub_mem (Submodule.subset_span hS₁) (Submodule.subset_span hS₂)⟩
  refine Submodule.span_induction (fun S hS ↦ ?_) ?_ (fun U V _ _ hU hV ↦ ?_)
    (fun c U _ hU ↦ ?_) hT
  · exact ⟨S, 0, hS, ⟨P.zero_mem, fun _ _ ↦ le_rfl⟩, (sub_zero S).symm⟩
  · exact ⟨0, 0, ⟨P.zero_mem, fun _ _ ↦ le_rfl⟩, ⟨P.zero_mem, fun _ _ ↦ le_rfl⟩,
      (sub_zero 0).symm⟩
  · obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := hU
    obtain ⟨V₁, V₂, hV₁, hV₂, rfl⟩ := hV
    exact ⟨S₁ + V₁, S₂ + V₂,
      ⟨P.add_mem hS₁.1 hV₁.1, fun _ hx ↦ add_nonneg (hS₁.2 hx) (hV₁.2 hx)⟩,
      ⟨P.add_mem hS₂.1 hV₂.1, fun _ hx ↦ add_nonneg (hS₂.2 hx) (hV₂.2 hx)⟩, by abel⟩
  · obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := hU
    rcases le_or_gt 0 c with hc | hc
    · exact ⟨c • S₁, c • S₂,
        ⟨P.smul_mem c hS₁.1, fun _ hx ↦ smul_nonneg hc (hS₁.2 hx)⟩,
        ⟨P.smul_mem c hS₂.1, fun _ hx ↦ smul_nonneg hc (hS₂.2 hx)⟩, smul_sub c S₁ S₂⟩
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc.le
      refine ⟨(-c) • S₂, (-c) • S₁,
        ⟨P.smul_mem (-c) hS₂.1, fun _ hx ↦ smul_nonneg hnc (hS₂.2 hx)⟩,
        ⟨P.smul_mem (-c) hS₁.1, fun _ hx ↦ smul_nonneg hnc (hS₁.2 hx)⟩, ?_⟩
      simp [neg_smul, sub_eq_add_neg, add_comm]

/-- Every operator in `regularEnvelopingSubmodule P` is regular. -/
theorem isRegularOperator_of_mem_regularEnvelopingSubmodule {P : Submodule ℝ (E →L[ℝ] F)}
    {T : E →L[ℝ] F} (hT : T ∈ regularEnvelopingSubmodule P) : T.IsRegularOperator := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := mem_regularEnvelopingSubmodule_iff.mp hT
  exact ⟨S₁, S₂, hS₁.2, hS₂.2, rfl⟩

private lemma nonneg_of_dominates {T S : E →L[ℝ] F}
    (hdom : ∀ ⦃x : E⦄, 0 ≤ x → -S x ≤ T x ∧ T x ≤ S x) {x : E} (hx : 0 ≤ x) : 0 ≤ S x := by
  have hle : -S x ≤ S x := (hdom hx).1.trans (hdom hx).2
  have h2 : 0 ≤ (2 : ℝ) • S x := by
    rw [two_smul]
    exact neg_le_iff_add_nonneg.mp hle
  simpa only [inv_smul_smul₀ (two_ne_zero' ℝ)] using
    smul_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹) h2

private lemma envelopingNormSet_nonempty {P : Submodule ℝ (E →L[ℝ] F)} {T : E →L[ℝ] F}
    (hT : T ∈ regularEnvelopingSubmodule P) : (envelopingNormSet P T).Nonempty := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := mem_regularEnvelopingSubmodule_iff.mp hT
  refine ⟨‖S₁ + S₂‖, S₁ + S₂, P.add_mem hS₁.1 hS₂.1, fun x hx ↦ ?_, rfl⟩
  have h1 := hS₁.2 hx
  have h2 := hS₂.2 hx
  simp only [_root_.add_apply, _root_.sub_apply]
  exact ⟨by
    have hsum : 0 ≤ S₁ x + S₁ x := add_nonneg h1 h1
    have : -(S₁ x + S₂ x) ≤ S₁ x - S₂ x ↔ 0 ≤ S₁ x + S₁ x := by
      rw [neg_le_iff_add_nonneg]
      convert Iff.rfl using 2
      abel
    exact this.mpr hsum,
    by
      have hsum : 0 ≤ S₂ x + S₂ x := add_nonneg h2 h2
      have : S₁ x - S₂ x ≤ S₁ x + S₂ x ↔ 0 ≤ S₂ x + S₂ x := by
        rw [← sub_nonneg]
        convert Iff.rfl using 2
        abel
      exact this.mpr hsum⟩

end RegularEnvelopingConeSpan

section RegularEnvelopingSolidBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [HasSolidNorm F]

private lemma opNorm_le_of_dominates {T S : E →L[ℝ] F}
    (hdom : ∀ ⦃x : E⦄, 0 ≤ x → -S x ≤ T x ∧ T x ≤ S x) : ‖T‖ ≤ ‖S‖ := by
  refine T.opNorm_le_bound (norm_nonneg S) fun x ↦ ?_
  have hdp := hdom (posPart_nonneg x)
  have hdn := hdom (negPart_nonneg x)
  have hpos : |T x⁺| ≤ S x⁺ := abs_le_of_neg_le_and_le hdp.1 hdp.2
  have hneg : |T x⁻| ≤ S x⁻ := abs_le_of_neg_le_and_le hdn.1 hdn.2
  have habs_Tx : |T x| ≤ S |x| := by
    have hsplit : T x = T x⁺ - T x⁻ := by rw [← map_sub, posPart_sub_negPart]
    calc |T x| = |T x⁺ + (-T x⁻)| := by rw [hsplit, sub_eq_add_neg]
      _ ≤ |T x⁺| + |-T x⁻| := abs_add_le _ _
      _ = |T x⁺| + |T x⁻| := by rw [abs_neg]
      _ ≤ S x⁺ + S x⁻ := add_le_add hpos hneg
      _ = S (x⁺ + x⁻) := (map_add S x⁺ x⁻).symm
      _ = S |x| := by rw [posPart_add_negPart]
  calc ‖T x‖ = ‖|T x|‖ := (norm_abs_eq_norm (T x)).symm
    _ ≤ ‖S |x|‖ := norm_le_norm_of_nonneg_of_le (abs_nonneg _) habs_Tx
    _ ≤ ‖S‖ * ‖|x|‖ := S.le_opNorm |x|
    _ = ‖S‖ * ‖x‖ := by rw [norm_abs_eq_norm]

private lemma envelopingNormSet_bddBelow (P : Submodule ℝ (E →L[ℝ] F)) (T : E →L[ℝ] F) :
    BddBelow (envelopingNormSet P T) :=
  ⟨‖T‖, fun _ ⟨_, _, hdom, hr⟩ ↦ hr ▸ opNorm_le_of_dominates hdom⟩

/-- If `S ∈ P` dominates `T` on the positive cone of `E`, then `envelopingNorm P T ≤ ‖S‖`. -/
theorem envelopingNorm_le_of_dominates {P : Submodule ℝ (E →L[ℝ] F)} {T S : E →L[ℝ] F}
    (hS : S ∈ P) (hdom : ∀ ⦃x : E⦄, 0 ≤ x → -S x ≤ T x ∧ T x ≤ S x) :
    envelopingNorm P T ≤ ‖S‖ :=
  csInf_le (envelopingNormSet_bddBelow P T) ⟨S, hS, hdom, rfl⟩

end RegularEnvelopingSolidBound

section RegularEnvelopingNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- For every `T ∈ regularEnvelopingSubmodule P`, the operator norm is bounded above by the
enveloping norm: `‖T‖ ≤ envelopingNorm P T`. -/
theorem norm_le_envelopingNorm {P : Submodule ℝ (E →L[ℝ] F)} {T : E →L[ℝ] F}
    (hT : T ∈ regularEnvelopingSubmodule P) : ‖T‖ ≤ envelopingNorm P T :=
  le_csInf (envelopingNormSet_nonempty hT) fun _ ⟨_, _, hdom, hr⟩ ↦
    hr ▸ opNorm_le_of_dominates hdom

/-- On the positive cone `positiveConeOfSubmodule P`, the enveloping norm coincides with the
operator norm. -/
theorem envelopingNorm_eq_norm_of_mem_positiveConeOfSubmodule {P : Submodule ℝ (E →L[ℝ] F)}
    {S : E →L[ℝ] F} (hS : S ∈ positiveConeOfSubmodule P) : envelopingNorm P S = ‖S‖ := by
  refine le_antisymm (envelopingNorm_le_of_dominates hS.1 fun x hx ↦ ?_)
    (norm_le_envelopingNorm (Submodule.subset_span hS))
  exact ⟨(neg_nonpos.mpr (hS.2 hx)).trans (hS.2 hx), le_rfl⟩

namespace RegularEnveloping

variable {P : Submodule ℝ (E →L[ℝ] F)}

/-- The operator norm of `x.val` is bounded by the enveloping norm `‖x‖`. -/
theorem norm_val_le (x : RegularEnveloping P) : ‖(x.val : E →L[ℝ] F)‖ ≤ ‖x‖ :=
  norm_le_envelopingNorm x.val.property

private lemma norm_zero_eq : ‖(0 : RegularEnveloping P)‖ = 0 := by
  refine le_antisymm ?_ ((norm_nonneg (0 : E →L[ℝ] F)).trans (norm_val_le 0))
  rw [norm_def, val_zero, Submodule.coe_zero, ← norm_zero (E := E →L[ℝ] F)]
  exact envelopingNorm_le_of_dominates P.zero_mem fun _ _ ↦ ⟨by simp, by simp⟩

private lemma norm_add_le_aux (x y : RegularEnveloping P) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨S₁, hS₁, hdom₁, rfl⟩, hr₁⟩ :=
    exists_lt_of_csInf_lt (envelopingNormSet_nonempty x.val.property)
      (lt_add_of_pos_right ‖x‖ (half_pos hε))
  obtain ⟨_, ⟨S₂, hS₂, hdom₂, rfl⟩, hr₂⟩ :=
    exists_lt_of_csInf_lt (envelopingNormSet_nonempty y.val.property)
      (lt_add_of_pos_right ‖y‖ (half_pos hε))
  have hle : ‖x + y‖ ≤ ‖S₁ + S₂‖ :=
    envelopingNorm_le_of_dominates (P.add_mem hS₁ hS₂) fun z hz ↦ by
      obtain ⟨h1, h2⟩ := hdom₁ hz
      obtain ⟨h3, h4⟩ := hdom₂ hz
      simp only [val_add, Submodule.coe_add, _root_.add_apply, neg_add_rev]
      exact ⟨by rw [add_comm (-S₂ z)]; exact add_le_add h1 h3, add_le_add h2 h4⟩
  linarith [norm_add_le S₁ S₂]

private lemma norm_smul_eq_aux (c : ℝ) (x : RegularEnveloping P) : ‖c • x‖ = ‖c‖ * ‖x‖ := by
  have hpos : ∀ {a : ℝ}, 0 < a → ∀ v : RegularEnveloping P, ‖a • v‖ = a * ‖v‖ :=
    fun {a} ha v ↦ by
      have hset : envelopingNormSet P ((a • v).val : E →L[ℝ] F) =
          (fun r : ℝ ↦ a * r) '' envelopingNormSet P (v.val : E →L[ℝ] F) := by
        ext r
        constructor
        · rintro ⟨S, hS, hdom, rfl⟩
          refine ⟨‖a⁻¹ • S‖, ⟨a⁻¹ • S, P.smul_mem a⁻¹ hS, fun z hz ↦ ?_, rfl⟩, ?_⟩
          · obtain ⟨h1, h2⟩ := hdom hz
            simp only [val_smul, Submodule.coe_smul, _root_.smul_apply] at h1 h2 ⊢
            have ha0 : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
            have h1' := smul_le_smul_of_nonneg_left h1 ha0
            have h2' := smul_le_smul_of_nonneg_left h2 ha0
            simpa only [smul_neg, inv_smul_smul₀ ha.ne'] using And.intro h1' h2'
          · dsimp only
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
              mul_inv_cancel_left₀ ha.ne']
        · rintro ⟨_, ⟨S, hS, hdom, rfl⟩, rfl⟩
          refine ⟨a • S, P.smul_mem a hS, fun z hz ↦ ?_, ?_⟩
          · obtain ⟨h1, h2⟩ := hdom hz
            simp only [val_smul, Submodule.coe_smul, _root_.smul_apply]
            exact ⟨by simpa only [smul_neg] using smul_le_smul_of_nonneg_left h1 ha.le,
              smul_le_smul_of_nonneg_left h2 ha.le⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      change sInf (envelopingNormSet P ((a • v).val : E →L[ℝ] F)) =
        a * sInf (envelopingNormSet P (v.val : E →L[ℝ] F))
      rw [hset]
      change sInf (a • envelopingNormSet P (v.val : E →L[ℝ] F)) =
        a • sInf (envelopingNormSet P (v.val : E →L[ℝ] F))
      exact Real.sInf_smul_of_nonneg ha.le _
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hcx : c • x = (-c) • (-x) := by simp
    rw [hcx, hpos (neg_pos.mpr hc), norm_neg_eq, Real.norm_eq_abs, abs_of_neg hc]
  · rw [zero_smul, norm_zero, zero_mul, norm_zero_eq]
  · rw [hpos hc, Real.norm_eq_abs, abs_of_pos hc]

/-- `NormedSpace.Core` witness for the enveloping norm on `RegularEnveloping P`. -/
lemma normedSpaceCore : NormedSpace.Core ℝ (RegularEnveloping P) where
  norm_nonneg x := (norm_nonneg (x.val : E →L[ℝ] F)).trans (norm_val_le x)
  norm_eq_zero_iff x :=
    ⟨fun h ↦ RegularEnveloping.ext <| Subtype.ext <| norm_eq_zero.mp <|
      le_antisymm ((norm_val_le x).trans_eq h) (norm_nonneg _),
      fun h ↦ h ▸ norm_zero_eq⟩
  norm_smul := norm_smul_eq_aux
  norm_triangle := norm_add_le_aux

/-- Normed additive commutative group structure on `RegularEnveloping P` under the enveloping
norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RegularEnveloping P) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Normed real vector space structure on `RegularEnveloping P`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (RegularEnveloping P) :=
  NormedSpace.ofCore normedSpaceCore

/-- The norm-contracting canonical linear inclusion `RegularEnveloping P →L[ℝ] (E →L[ℝ] F)`. -/
noncomputable def toCLM : RegularEnveloping P →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ (x.val : E →L[ℝ] F)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : RegularEnveloping P →ₗ[ℝ] (E →L[ℝ] F))
    1 fun x ↦ by
      change ‖(x.val : E →L[ℝ] F)‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_val_le x

@[simp, grind =]
theorem toCLM_apply (x : RegularEnveloping P) : toCLM x = (x.val : E →L[ℝ] F) := by rfl

end RegularEnveloping

/-- **Completeness of the regular enveloping space**: if `F` is complete and `P` is a norm-closed
submodule of `E →L[ℝ] F`, then `RegularEnveloping P` is a Banach space under the enveloping
norm. -/
theorem completeSpace_regularEnveloping [CompleteSpace F] {P : Submodule ℝ (E →L[ℝ] F)}
    (hP : IsClosed (P : Set (E →L[ℝ] F))) : CompleteSpace (RegularEnveloping P) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hsubseq : ∀ n : ℕ, ∃ N : ℕ, ∀ m k, N ≤ m → N ≤ k → ‖u m - u k‖ < (1 / 2 : ℝ) ^ n :=
    fun n ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨N, fun m k hm hk ↦ by simpa [dist_eq_norm] using hN m hm k hk⟩
  choose idx hidx using hsubseq
  let φ : ℕ → ℕ := Nat.rec (idx 0) (fun n prev ↦ max (prev + 1) (idx (n + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_left _ _)
  have hφ_ge : ∀ n : ℕ, idx n ≤ φ n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hstep : ∀ k : ℕ, ‖u (φ (k + 1)) - u (φ k)‖ < (1 / 2 : ℝ) ^ k := fun k ↦
    hidx k (φ (k + 1)) (φ k) ((hφ_ge k).trans (hφ_strict (Nat.lt_succ_self k)).le) (hφ_ge k)
  let D : ℕ → E →L[ℝ] F := fun k ↦ ((u (φ (k + 1)) - u (φ k)).val : E →L[ℝ] F)
  have hdom_step : ∀ k : ℕ, ∃ S : E →L[ℝ] F, S ∈ P ∧
      (∀ ⦃x : E⦄, 0 ≤ x → -S x ≤ D k x ∧ D k x ≤ S x) ∧ ‖S‖ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨_, ⟨S, hS, hdom, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (envelopingNormSet_nonempty (u (φ (k +
          1)) - u (φ k)).val.property) (hstep k)
    exact ⟨S, hS, hdom, hr⟩
  choose S hSP hS_dom hS_norm using hdom_step
  have hS_sum : Summable S :=
    Summable.of_norm_bounded summable_geometric_two fun k ↦ (hS_norm k).le
  have hD_norm (k : ℕ) : ‖D k‖ ≤ (1 / 2 : ℝ) ^ k :=
    (opNorm_le_of_dominates (hS_dom k)).trans (hS_norm k).le
  have hD_sum : Summable D :=
    Summable.of_norm_bounded summable_geometric_two hD_norm
  let R : ℕ → E →L[ℝ] F := fun N ↦ ∑' k : ℕ, S (k + N)
  let tailD : ℕ → E →L[ℝ] F := fun N ↦ ∑' k : ℕ, D (k + N)
  have hS_sumN (N : ℕ) : Summable (fun k : ℕ ↦ S (k + N)) :=
    hS_sum.comp_injective (add_left_injective N)
  have hD_sumN (N : ℕ) : Summable (fun k : ℕ ↦ D (k + N)) :=
    hD_sum.comp_injective (add_left_injective N)
  have hR_mem (N : ℕ) : R N ∈ P :=
    hP.mem_of_tendsto (hS_sumN N).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun M ↦ Submodule.sum_mem P fun k _ ↦ hSP (k + N))
  have hDP_mem (k : ℕ) : D k ∈ P :=
    regularEnvelopingSubmodule_le P (u (φ (k + 1)) - u (φ k)).val.property
  have htailD_mem (N : ℕ) : tailD N ∈ P :=
    hP.mem_of_tendsto (hD_sumN N).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun M ↦ Submodule.sum_mem P fun k _ ↦ hDP_mem (k + N))
  have htail_dom (N : ℕ) ⦃x : E⦄ (hx : 0 ≤ x) :
      -R N x ≤ tailD N x ∧ tailD N x ≤ R N x := by
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F x
    have hR_lim : Tendsto (fun M ↦ ∑ k ∈ Finset.range M, S (k + N) x) atTop (𝓝 (R N x)) := by
      simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply, map_sum] using
        (ev.continuous.tendsto (R N)).comp (hS_sumN N).hasSum.tendsto_sum_nat
    have hD_lim :
        Tendsto (fun M ↦ ∑ k ∈ Finset.range M, D (k + N) x) atTop (𝓝 (tailD N x)) := by
      simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply, map_sum] using
        (ev.continuous.tendsto (tailD N)).comp (hD_sumN N).hasSum.tendsto_sum_nat
    refine ⟨le_of_tendsto_of_tendsto hR_lim.neg hD_lim (Eventually.of_forall fun M ↦ ?_),
      le_of_tendsto_of_tendsto hD_lim hR_lim (Eventually.of_forall fun M ↦ ?_)⟩
    · dsimp only
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ (hS_dom (k + N) hx).1
    · exact Finset.sum_le_sum fun k _ ↦ (hS_dom (k + N) hx).2
  have htail0_reg : tailD 0 ∈ regularEnvelopingSubmodule P := by
    let A₁ : E →L[ℝ] F := (2 : ℝ)⁻¹ • (R 0 + tailD 0)
    let A₂ : E →L[ℝ] F := (2 : ℝ)⁻¹ • (R 0 - tailD 0)
    refine mem_regularEnvelopingSubmodule_iff.mpr ⟨A₁, A₂, ⟨?_, fun x hx ↦ ?_⟩,
      ⟨?_, fun x hx ↦ ?_⟩, ?_⟩
    · exact P.smul_mem (2 : ℝ)⁻¹ (P.add_mem (hR_mem 0) (htailD_mem 0))
    · simp only [A₁, _root_.smul_apply, _root_.add_apply]
      exact smul_nonneg (by positivity) (neg_le_iff_add_nonneg'.mp (htail_dom 0 hx).1)
    · exact P.smul_mem (2 : ℝ)⁻¹ (P.sub_mem (hR_mem 0) (htailD_mem 0))
    · simp only [A₂, _root_.smul_apply, _root_.sub_apply]
      exact smul_nonneg (by positivity) (sub_nonneg.mpr (htail_dom 0 hx).2)
    · ext x
      simp only [A₁, A₂, _root_.sub_apply, _root_.smul_apply, _root_.add_apply, ← smul_sub]
      have hsub : (R 0 x + tailD 0 x) - (R 0 x - tailD 0 x) = (2 : ℝ) • tailD 0 x := by
        rw [two_smul]; abel
      rw [hsub, inv_smul_smul₀ (two_ne_zero' ℝ)]
  let T : E →L[ℝ] F := ((u (φ 0)).val : E →L[ℝ] F) + tailD 0
  have hT_mem : T ∈ regularEnvelopingSubmodule P :=
    (regularEnvelopingSubmodule P).add_mem (u (φ 0)).val.property htail0_reg
  let L : RegularEnveloping P := ⟨⟨T, hT_mem⟩⟩
  have hteles (N : ℕ) : ((u (φ N)).val : E →L[ℝ] F) - ((u (φ 0)).val : E →L[ℝ] F) =
      ∑ k ∈ Finset.range N, D k := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : D m = ((u (φ (m + 1))).val : E →L[ℝ] F) - ((u (φ m)).val : E →L[ℝ] F) := rfl
      rw [hm, ← ih]
      abel
  have hdiff_eq (N : ℕ) : ((L - u (φ N)).val : E →L[ℝ] F) = tailD N := by
    change T - ((u (φ N)).val : E →L[ℝ] F) = tailD N
    have hsum_split : tailD 0 = (∑ k ∈ Finset.range N, D k) + tailD N := by
      dsimp [tailD]
      simpa only [Nat.add_zero] using (hD_sum.sum_add_tsum_nat_add N).symm
    calc ((u (φ 0)).val : E →L[ℝ] F) + tailD 0 - ((u (φ N)).val : E →L[ℝ] F)
        = tailD 0 - (((u (φ N)).val : E →L[ℝ] F) - ((u (φ 0)).val : E →L[ℝ] F)) := by abel
      _ = ((∑ k ∈ Finset.range N, D k) + tailD N) - ∑ k ∈ Finset.range N, D k := by
            rw [hsum_split, hteles N]
      _ = tailD N := add_sub_cancel_left _ _
  have hsub_tendsto : Tendsto (fun N ↦ u (φ N)) atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      (g := fun N ↦ 2 * (1 / 2 : ℝ) ^ N)
    · rw [norm_sub_rev]
      have hle1 : ‖L - u (φ N)‖ ≤ ‖R N‖ := by
        change envelopingNorm P ((L - u (φ N)).val : E →L[ℝ] F) ≤ ‖R N‖
        rw [hdiff_eq N]
        exact envelopingNorm_le_of_dominates (hR_mem N) (htail_dom N)
      have hgeomN : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k) :=
        summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ N)
      have hS_le (k : ℕ) : ‖S (k + N)‖ ≤ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by
        simpa only [pow_add, mul_comm] using (hS_norm (k + N)).le
      have hS_nsum : Summable (fun k : ℕ ↦ ‖S (k + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hS_le hgeomN
      have htsumN : (∑' k : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k) = 2 * (1 / 2 : ℝ) ^ N := by
        rw [tsum_mul_left, tsum_geometric_two]
        ring
      have hR_bound : ‖R N‖ ≤ 2 * (1 / 2 : ℝ) ^ N :=
        (norm_tsum_le_tsum_norm hS_nsum).trans
          ((hS_nsum.tsum_le_tsum hS_le hgeomN).trans_eq htsumN)
      exact hle1.trans hR_bound
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  exact ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop hsub_tendsto⟩

/-- Typeclass instance giving `CompleteSpace (RegularEnveloping P)` whenever `F` is complete and
`P` is norm-closed in `E →L[ℝ] F`. -/
instance instCompleteSpaceRegularEnveloping [CompleteSpace F] {P : Submodule ℝ (E →L[ℝ] F)}
    [hP : IsClosed (P : Set (E →L[ℝ] F))] : CompleteSpace (RegularEnveloping P) :=
  completeSpace_regularEnveloping hP

/-- The regular enveloping space `RegularEnveloping (positivelyLimitedSubmodule E F)` of positively
limited operators between Banach lattices (with complete codomain `F`) is a Banach space under the
regular positively-limited enveloping norm. -/
theorem completeSpace_regularEnveloping_positivelyLimited [CompleteSpace F] :
    CompleteSpace (RegularEnveloping (positivelyLimitedSubmodule E F)) :=
  inferInstance

end RegularEnvelopingNormed

end ContinuousLinearMap
