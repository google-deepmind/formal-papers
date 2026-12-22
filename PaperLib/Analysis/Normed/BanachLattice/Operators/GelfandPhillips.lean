module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.BandProjection

import PaperLib.Analysis.Normed.BanachLattice.Operators.DualBall
import PaperLib.Analysis.Normed.BanachLattice.Operators.PropertyD
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Order-Continuous Norm, Almost Limited Sets, and Buhvalov's Gelfand–Phillips Theorem

This module establishes the dual disjoint weak* property ($\mathrm{DDw^*P}$), the Chen–Chen–Ji
equivalence between almost limited, L-weakly compact, and almost order bounded sets, and Buhvalov's
Gelfand–Phillips theorem for real Banach lattices with order-continuous norm (`thm:blo-gp-alim-lwc`
and `thm:blo-gp-buhvalov`):

1. **Order-continuous norm implies $\mathrm{DDw^*P}$** (`thm:blo-gp-alim-lwc`(ii)):
   - `BanachLattice.abs_isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm`,
     `BanachLattice.isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm`,
     `BanachLattice.hasDualDisjointWeakStarProperty_of_hasOrderContinuousNorm`, and
     `BanachLattice.instHasDualDisjointWeakStarPropertyOfHasOrderContinuousNorm`.
2. **Every L-weakly compact set is almost limited** (`thm:blo-gp-alim-lwc`(i)):
   - `BanachLattice.IsLWeaklyCompactSet.isAlmostLimitedSet`, proved by restricting disjoint
     weak*-null dual sequences to the closed order ideal `orderContinuousPart E`.
3. **Chen–Chen–Ji equivalence** (`thm:blo-gp-alim-lwc`(iii)):
   - `BanachLattice.IsAlmostLimitedSet.isLWeaklyCompactSet_of_hasOrderContinuousNorm`,
     `BanachLattice.isAlmostLimitedSet_iff_isLWeaklyCompactSet`, and
     `BanachLattice.isAlmostLimitedSet_iff_isAlmostOrderBoundedSet`.
4. **Buhvalov's theorem** (`thm:blo-gp-buhvalov`):
   - `BanachLattice.norm_principalBandProj_le_one`,
     `BanachLattice.hasGelfandPhillipsProperty_of_hasOrderContinuousNorm`, and
     `BanachLattice.instHasGelfandPhillipsPropertyOfHasOrderContinuousNorm`.

## Main declarations

- `BanachLattice.abs_isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm`,
  `BanachLattice.isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm`,
  `BanachLattice.hasDualDisjointWeakStarProperty_of_hasOrderContinuousNorm`,
  `BanachLattice.instHasDualDisjointWeakStarPropertyOfHasOrderContinuousNorm`
- `BanachLattice.IsLWeaklyCompactSet.isAlmostLimitedSet`,
  `BanachLattice.IsAlmostLimitedSet.isLWeaklyCompactSet_of_hasOrderContinuousNorm`,
  `BanachLattice.isAlmostLimitedSet_iff_isLWeaklyCompactSet`,
  `BanachLattice.isAlmostLimitedSet_iff_isAlmostOrderBoundedSet`
- `BanachLattice.norm_principalBandProj_le_one`,
  `BanachLattice.hasGelfandPhillipsProperty_of_hasOrderContinuousNorm`,
  `BanachLattice.instHasGelfandPhillipsPropertyOfHasOrderContinuousNorm`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### 1. Order-Continuous Norm Implies $\mathrm{DDw^*P}$ (`thm:blo-gp-alim-lwc`(ii)) -/

namespace BanachLattice

section DualDisjointWeakStarHelpers

private lemma exists_isLUB_of_countable_of_hasOrderContinuousNorm {E : Type*}
    [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] (S : Set E) (hS_cnt : S.Countable) (hS_ne : S.Nonempty)
    (hS_bdd : BddAbove S) : ∃ s : E, IsLUB S s := by
  obtain ⟨b, hb⟩ := hS_bdd
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨seq, hseq_surj⟩ := hS_cnt.exists_surjective hS_ne
  have hne (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let s : ℕ → E := fun n ↦ (Finset.range (n + 1)).sup' (hne n) (fun k ↦ (seq k : E))
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦
    Finset.sup'_le (hne n) _ fun k hk ↦
      Finset.le_sup' (fun j ↦ (seq j : E))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
  have hs_bdd : BddAbove (range s) := ⟨b, by
    rintro _ ⟨n, rfl⟩
    exact Finset.sup'_le (hne n) _ fun k _ ↦ hb (seq k).property⟩
  obtain ⟨u, hu⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hs_mono hs_bdd
  refine ⟨u, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := hseq_surj ⟨x, hx⟩
    have hkx : x ≤ s k := by
      have heq : (seq k : E) = x := congrArg Subtype.val hk
      rw [← heq]
      exact Finset.le_sup' (fun j ↦ (seq j : E)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hkx.trans ((isLUB_of_tendsto_atTop hs_mono hu).1 ⟨k, rfl⟩)
  · exact le_of_tendsto hu (Eventually.of_forall fun n ↦
      Finset.sup'_le (hne n) _ fun k _ ↦ hy (seq k).property)

private lemma tendsto_norm_zero_of_isDisjointSeq_Icc_of_hasOrderContinuousNorm {E : Type*}
    [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasOrderContinuousNorm E]
    {u : E} (hu : 0 ≤ u) {c : ℕ → E} (hc_Icc : ∀ j, c j ∈ Set.Icc 0 u)
    (hc_disj : IsDisjointSeq c) : Tendsto (fun j ↦ ‖c j‖) atTop (𝓝 0) := by
  let s : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, c k
  have hs_le (n : ℕ) : s n ≤ u := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [s, hu]
    · have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn0
      rw [show s n = (Finset.range n).sup' hne c from
        sum_eq_sup'_of_isDisjointSeq hc_disj (fun k ↦ (hc_Icc k).1) hne]
      exact Finset.sup'_le hne c fun k _ ↦ (hc_Icc k).2
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    dsimp [s]; rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hc_Icc n).1
  obtain ⟨w, hw⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hs_mono
    ⟨u, by rintro _ ⟨n, rfl⟩; exact hs_le n⟩
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have hdiff := (hw.comp (tendsto_add_atTop_nat 1)).sub hw
    simpa [s, Finset.sum_range_succ, add_sub_cancel_left] using hdiff
  exact tendsto_zero_iff_norm_tendsto_zero.mp hc_lim

end DualDisjointWeakStarHelpers

section DualDisjointWeakStar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

/-- In a normed Riesz space over `ℝ` with order-continuous norm, the modulus sequence
`fun n ↦ |f n|` of every disjoint norm-bounded sequence `f : ℕ → OrderedDual E` is weak*-null. -/
theorem abs_isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm
    {f : ℕ → OrderedDual E} (hf_disj : IsDisjointSeq f)
    (hf_bdd : Bornology.IsBounded (range f)) :
    OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|) := by
  rw [OrderedDual.isWeakStarNullSeq_def]
  suffices hpos :
      ∀ ⦃u : E⦄, 0 ≤ u → Tendsto (fun n ↦ OrderedDual.ofOrderedDual |f n| u) atTop (𝓝 0) by
    intro x
    have hsub := (hpos (posPart_nonneg x)).sub (hpos (negPart_nonneg x))
    rw [sub_self] at hsub
    simpa only [← map_sub, posPart_sub_negPart x] using hsub
  intro u hu
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  have hfreq₀ : ∃ᶠ n in atTop, ε₀ < OrderedDual.ofOrderedDual |f n| u :=
    hfreq.mono fun n hn ↦ (half_lt_self hε).trans_le (not_lt.mp fun hlt ↦ hn <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) u hu)]
      exact hlt)
  obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfreq₀
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
  let M : ℝ := max M₀ 0
  let g : ℕ → OrderedDual E := fun k ↦ f (ψ k)
  have hg_disj : IsDisjointSeq g := hf_disj.subseq hψ_mono.injective
  have hg_bdd (k : ℕ) : ‖g k‖ ≤ M := (hM₀ _ (mem_range_self (ψ k))).trans (le_max_left M₀ 0)
  obtain ⟨nSeq, c, _, hc_comp, hc_disj, hc_gt⟩ :=
    exists_subseq_disjoint_isComponent_of_countable_isLUB
      exists_isLUB_of_countable_of_hasOrderContinuousNorm hg_disj hu hε₀ hψ_gt ⟨M, hg_bdd⟩
  have hc_norm0 : Tendsto (fun j ↦ ‖c j‖) atTop (𝓝 0) :=
    tendsto_norm_zero_of_isDisjointSeq_Icc_of_hasOrderContinuousNorm hu
      (fun j ↦ ⟨(hc_comp j).1, (hc_comp j).2.1⟩) hc_disj
  have hprod0 : Tendsto (fun j ↦ M * ‖c j‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc_norm0.const_mul M
  have hbound (j : ℕ) : ε₀ / 2 ≤ M * ‖c j‖ := by
    refine (hc_gt j).le.trans ?_
    calc OrderedDual.ofOrderedDual |g (nSeq j)| (c j)
        ≤ ‖OrderedDual.ofOrderedDual |g (nSeq j)|‖ * ‖c j‖ :=
          (le_abs_self _).trans ((OrderedDual.ofOrderedDual |g (nSeq j)|).le_opNorm (c j))
      _ = ‖g (nSeq j)‖ * ‖c j‖ := by rw [OrderedDual.norm_ofOrderedDual, norm_abs_eq_norm]
      _ ≤ M * ‖c j‖ := mul_le_mul_of_nonneg_right (hg_bdd (nSeq j)) (norm_nonneg _)
  exact not_le_of_gt (half_pos hε₀) (ge_of_tendsto' hprod0 hbound)

/-- In a normed Riesz space over `ℝ` with order-continuous norm, every disjoint norm-bounded
sequence `f : ℕ → OrderedDual E` is weak*-null. -/
theorem isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm
    {f : ℕ → OrderedDual E} (hf_disj : IsDisjointSeq f)
    (hf_bdd : Bornology.IsBounded (range f)) :
    OrderedDual.IsWeakStarNullSeq f := by
  have habs :=
    abs_isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hf_disj hf_bdd
  rw [OrderedDual.isWeakStarNullSeq_def] at habs ⊢
  intro x
  refine squeeze_zero_norm (fun n ↦ ?_) (habs |x|)
  rw [Real.norm_eq_abs]
  exact OrderedDual.abs_ofOrderedDual_apply_le (f n) x

/-- Every normed Riesz space over `ℝ` with order-continuous norm has the dual disjoint weak*
property (`HasDualDisjointWeakStarProperty E`). -/
theorem hasDualDisjointWeakStarProperty_of_hasOrderContinuousNorm :
    HasDualDisjointWeakStarProperty E :=
  ⟨fun _ hf_disj hf_bdd ↦
    isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hf_disj hf_bdd⟩

/-- Instance supplying `HasDualDisjointWeakStarProperty E` whenever `E` has order-continuous
norm. -/
instance instHasDualDisjointWeakStarPropertyOfHasOrderContinuousNorm :
    HasDualDisjointWeakStarProperty E :=
  hasDualDisjointWeakStarProperty_of_hasOrderContinuousNorm

end DualDisjointWeakStar

/-! ### 2. Every L-Weakly Compact Set Is Almost Limited (`thm:blo-gp-alim-lwc`(i)) -/

section LWeaklyCompactToAlmostLimited

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]

/-- Restriction of `φ : OrderedDual E` to the closed order ideal `orderContinuousPart E`. -/
private noncomputable def restrictOrderContinuousPart (φ : OrderedDual E) :
    OrderedDual (orderContinuousPart E) :=
  OrderedDual.toOrderedDual ((OrderedDual.ofOrderedDual φ).comp (orderContinuousPart E).subtypeL)

private lemma restrictOrderContinuousPart_apply (φ : OrderedDual E) (z : orderContinuousPart E) :
    OrderedDual.ofOrderedDual (restrictOrderContinuousPart φ) z =
      OrderedDual.ofOrderedDual φ (z : E) := rfl

private lemma norm_restrictOrderContinuousPart_le (φ : OrderedDual E) :
    ‖restrictOrderContinuousPart φ‖ ≤ ‖φ‖ := by
  rw [← OrderedDual.norm_ofOrderedDual]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun z ↦ ?_
  exact ((OrderedDual.ofOrderedDual φ).le_opNorm (z : E)).trans_eq
    (by rw [OrderedDual.norm_ofOrderedDual, Submodule.norm_coe])

private lemma abs_restrictOrderContinuousPart_le (φ : OrderedDual E) :
    |restrictOrderContinuousPart φ| ≤ restrictOrderContinuousPart |φ| := by
  refine sup_le ?_ ?_
  · rw [OrderedDual.le_iff]
    intro z hz
    exact le_abs_self φ (z : E) hz
  · rw [OrderedDual.le_iff]
    intro z hz
    simpa only [map_neg, neg_apply, restrictOrderContinuousPart_apply] using
      neg_le_abs φ (z : E) hz

private lemma restrictOrderContinuousPart_inf_eq_zero {Φ Ψ : OrderedDual E}
    (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ) (hdisj : Φ ⊓ Ψ = 0) :
    restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ = 0 := by
  have hΦ' : 0 ≤ restrictOrderContinuousPart Φ :=
    OrderedDual.nonneg_iff.mpr fun z hz ↦ OrderedDual.nonneg_iff.mp hΦ (z : E) hz
  have hΨ' : 0 ≤ restrictOrderContinuousPart Ψ :=
    OrderedDual.nonneg_iff.mpr fun z hz ↦ OrderedDual.nonneg_iff.mp hΨ (z : E) hz
  refine le_antisymm ?_ (le_inf hΦ' hΨ')
  rw [OrderedDual.le_iff]
  intro z hz
  simp only [map_zero, zero_apply]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  obtain ⟨y, ⟨hy0, hyz⟩, hsum_lt⟩ :=
    OrderedDual.exists_mem_Icc_add_lt_of_inf_eq_zero hΦ hΨ hdisj hz hδ
  have hy_mem : y ∈ orderContinuousPart E :=
    orderContinuousPart_solid z.property ((abs_of_nonneg hy0).trans_le (hyz.trans (le_abs_self _)))
  let y' : orderContinuousPart E := ⟨y, hy_mem⟩
  have hy'0 : 0 ≤ y' := hy0
  have hzy'0 : 0 ≤ z - y' := sub_nonneg.mpr hyz
  have h1 : OrderedDual.ofOrderedDual
      (restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ) (z - y') ≤
        OrderedDual.ofOrderedDual Φ ((z : E) - y) :=
    (inf_le_left :
      restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ ≤
        restrictOrderContinuousPart Φ) (z - y') hzy'0
  have h2 : OrderedDual.ofOrderedDual
      (restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ) y' ≤
        OrderedDual.ofOrderedDual Ψ y :=
    (inf_le_right :
      restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ ≤
        restrictOrderContinuousPart Ψ) y' hy'0
  have hsplit : z = (z - y') + y' := (sub_add_cancel z y').symm
  calc OrderedDual.ofOrderedDual
        (restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ) z
      = OrderedDual.ofOrderedDual
          (restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ) (z - y') +
        OrderedDual.ofOrderedDual
          (restrictOrderContinuousPart Φ ⊓ restrictOrderContinuousPart Ψ) y' := by
            conv_lhs => rw [hsplit]
            exact map_add _ _ _
    _ ≤ OrderedDual.ofOrderedDual Φ ((z : E) - y) + OrderedDual.ofOrderedDual Ψ y :=
          add_le_add h1 h2
    _ ≤ δ := hsum_lt.le

private lemma isAlmostLimitedSet_Icc_of_mem_orderContinuousPart {u : E}
    (hu_mem : u ∈ orderContinuousPart E) (hu0 : 0 ≤ u) :
    IsAlmostLimitedSet (Set.Icc (-u) u) := by
  rw [isAlmostLimitedSet_iff]
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨‖u‖, fun x hx ↦
    HasSolidNorm.solid ((sup_le hx.2 (neg_le.mp hx.1)).trans (le_abs_self u))⟩,
    fun f hf_disj hf_ws ε hε ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := hf_ws.exists_norm_le
  let g : ℕ → OrderedDual (orderContinuousPart E) := fun n ↦ restrictOrderContinuousPart (f n)
  have hg_disj : IsDisjointSeq g := by
    rw [isDisjointSeq_iff]
    intro m n hmn
    refine le_antisymm ?_ (le_inf (abs_nonneg _) (abs_nonneg _))
    exact (inf_le_inf (abs_restrictOrderContinuousPart_le (f m))
      (abs_restrictOrderContinuousPart_le (f n))).trans_eq
        (restrictOrderContinuousPart_inf_eq_zero (abs_nonneg _) (abs_nonneg _) (hf_disj hmn))
  have hg_bdd : Bornology.IsBounded (range g) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by
      rintro _ ⟨n, rfl⟩
      exact (norm_restrictOrderContinuousPart_le (f n)).trans (hM n)⟩
  let u' : orderContinuousPart E := ⟨u, hu_mem⟩
  have hu'0 : 0 ≤ u' := hu0
  have hlim : Tendsto (fun n ↦ OrderedDual.ofOrderedDual |g n| u') atTop (𝓝 0) :=
    abs_isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hg_disj hg_bdd u'
  filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with n hn x hx
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (OrderedDual.nonneg_iff.mp (abs_nonneg (g n)) u' hu'0)] at hn
  have hx_abs : |x| ≤ u := sup_le hx.2 (neg_le.mp hx.1)
  have hx_mem : x ∈ orderContinuousPart E :=
    orderContinuousPart_solid hu_mem (hx_abs.trans (le_abs_self u))
  let x' : orderContinuousPart E := ⟨x, hx_mem⟩
  have hx'_abs : |x'| ≤ u' := by
    change ((x' ⊔ -x' : orderContinuousPart E) : E) ≤ u
    rw [coe_sup_orderContinuousPart, Submodule.coe_neg]
    simpa only [abs] using hx_abs
  calc |OrderedDual.ofOrderedDual (f n) x|
      = |OrderedDual.ofOrderedDual (g n) x'| := rfl
    _ ≤ OrderedDual.ofOrderedDual |g n| |x'| := OrderedDual.abs_ofOrderedDual_apply_le (g n) x'
    _ ≤ OrderedDual.ofOrderedDual |g n| u' := by
        have hp := OrderedDual.nonneg_iff.mp (abs_nonneg (g n)) _ (sub_nonneg.mpr hx'_abs)
        rw [map_sub] at hp; linarith
    _ ≤ ε := hn.le

/-- Every L-weakly compact subset of a real Banach lattice is almost limited. -/
theorem IsLWeaklyCompactSet.isAlmostLimitedSet {A : Set E} (hA : IsLWeaklyCompactSet A) :
    IsAlmostLimitedSet A := by
  refine isAlmostLimitedSet_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, hu_mem, hu0, hAu⟩ := isLWeaklyCompactSet_iff_approx_orderContinuousPart.mp hA ε hε
  exact ⟨Set.Icc (-u) u, isAlmostLimitedSet_Icc_of_mem_orderContinuousPart hu_mem hu0, hAu⟩

end LWeaklyCompactToAlmostLimited

/-! ### 3. Chen–Chen–Ji Equivalence (`thm:blo-gp-alim-lwc`(iii)) -/

section ChenChenJiHelper

/-- Hahn–Banach modulus domination helper: given `0 ≤ p : OrderedDual E` and `x₀ : E`, there exists
`h : OrderedDual E` with `|h| ≤ p` and `h x₀ = p |x₀|`. -/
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

end ChenChenJiHelper

section ChenChenJi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

/-- **Chen–Chen–Ji theorem**: in a normed Riesz space over `ℝ` with order-continuous norm, every
almost limited subset is L-weakly compact. -/
theorem IsAlmostLimitedSet.isLWeaklyCompactSet_of_hasOrderContinuousNorm {A : Set E}
    (hA : IsAlmostLimitedSet A) : IsLWeaklyCompactSet A := by
  rw [isLWeaklyCompactSet_iff]
  refine ⟨hA.isBounded, fun d hd_mem hd_disj ↦ ?_⟩
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hfreq_ε : ∃ᶠ n in atTop, ε < ‖d n‖ :=
    hfreq.mono fun n hn ↦ (half_lt_self hδ).trans_le (not_lt.mp fun hlt ↦ hn <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact hlt)
  obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfreq_ε
  let d' : ℕ → E := fun k ↦ d (ψ k)
  have hd'_disj : IsDisjointSeq d' := hd_disj.subseq hψ_mono.injective
  choose x hxA hdx using fun k ↦ mem_solidHull_iff.mp (hd_mem (ψ k))
  have hd'_ne (k : ℕ) : ‖|d' k|‖ ≠ 0 := by
    rw [norm_abs_eq_norm]
    exact (hε.trans (hψ_gt k)).ne'
  choose φ₀ hφ₀_norm hφ₀_eval using fun k ↦ exists_dual_vector ℝ |d' k| (hd'_ne k)
  let g : ℕ → OrderedDual E := fun k ↦ |OrderedDual.toOrderedDual (φ₀ k)|
  have hg0 (k : ℕ) : 0 ≤ g k := abs_nonneg _
  have hg_norm (k : ℕ) : ‖g k‖ ≤ 1 := by
    rw [norm_abs_eq_norm, OrderedDual.norm_toOrderedDual, hφ₀_norm k]
  let p : ℕ → OrderedDual E := fun k ↦ PaperLib.OrderedDual.carrierProj |d' k| (g k)
  have hp0 (k : ℕ) : 0 ≤ p k := PaperLib.OrderedDual.carrierProj_nonneg _ _
  have hp_norm (k : ℕ) : ‖p k‖ ≤ 1 :=
    (PaperLib.OrderedDual.norm_carrierProj_le _ _).trans (hg_norm k)
  have hp_disj (i j : ℕ) (hij : i ≠ j) : p i ⊓ p j = 0 :=
    PaperLib.OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (abs_nonneg _) (abs_nonneg _)
      (hd'_disj hij) (g i) (g j)
  have hp_gt (k : ℕ) : ε < OrderedDual.ofOrderedDual (p k) |x k| := by
    have hgd : ε < OrderedDual.ofOrderedDual (g k) |d' k| := by
      have hval : φ₀ k |d' k| = ‖d' k‖ := by
        simpa [norm_abs_eq_norm] using hφ₀_eval k
      have hle :=
        OrderedDual.abs_ofOrderedDual_apply_le (OrderedDual.toOrderedDual (φ₀ k)) |d' k|
      rw [abs_abs] at hle
      exact (hψ_gt k).trans_le ((le_abs_self _).trans (hval ▸ hle))
    have hpd : OrderedDual.ofOrderedDual (p k) |d' k| = OrderedDual.ofOrderedDual (g k) |d' k| :=
      PaperLib.OrderedDual.carrierProj_apply_of_mem_Icc (abs_nonneg _) (hg0 k)
        (abs_nonneg _) le_rfl
    have hmono :
        OrderedDual.ofOrderedDual (p k) |d' k| ≤ OrderedDual.ofOrderedDual (p k) |x k| := by
      have hp_sub := OrderedDual.nonneg_iff.mp (hp0 k) _ (sub_nonneg.mpr (hdx k))
      rw [map_sub] at hp_sub; linarith
    exact (hpd ▸ hgd).trans_le hmono
  choose h hh_le hh_eval using fun k ↦ exists_orderedDual_abs_le_apply_eq (hp0 k) (x k)
  have hh_disj : IsDisjointSeq h := by
    rw [isDisjointSeq_iff]
    intro i j hij
    exact le_antisymm ((inf_le_inf (hh_le i) (hh_le j)).trans_eq (hp_disj i j hij))
      (le_inf (abs_nonneg _) (abs_nonneg _))
  have hh_bdd : Bornology.IsBounded (range h) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨k, rfl⟩
      have habs_le : |h k| ≤ |p k| := (hh_le k).trans (le_abs_self _)
      exact (HasSolidNorm.solid habs_le).trans (hp_norm k)⟩
  have hh_ws : OrderedDual.IsWeakStarNullSeq h :=
    isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hh_disj hh_bdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((isAlmostLimitedSet_iff.mp hA).2 h hh_disj hh_ws (ε / 2) (half_pos hε))
  have hle_half : |OrderedDual.ofOrderedDual (h N) (x N)| ≤ ε / 2 := hN N le_rfl (x N) (hxA N)
  have hgt_N : ε < OrderedDual.ofOrderedDual (h N) (x N) := (hh_eval N).symm ▸ hp_gt N
  linarith [le_abs_self (OrderedDual.ofOrderedDual (h N) (x N))]

/-- **Chen–Chen–Ji equivalence (L-weakly compact form)**: in a real Banach lattice with
order-continuous norm, a subset is almost limited if and only if it is L-weakly compact. -/
theorem isAlmostLimitedSet_iff_isLWeaklyCompactSet [CompleteSpace E] {A : Set E} :
    IsAlmostLimitedSet A ↔ IsLWeaklyCompactSet A :=
  ⟨IsAlmostLimitedSet.isLWeaklyCompactSet_of_hasOrderContinuousNorm,
    IsLWeaklyCompactSet.isAlmostLimitedSet⟩

/-- **Chen–Chen–Ji equivalence (almost order bounded form)**: in a real Banach lattice with
order-continuous norm, a subset is almost limited if and only if it is almost order bounded. -/
theorem isAlmostLimitedSet_iff_isAlmostOrderBoundedSet [CompleteSpace E] {A : Set E} :
    IsAlmostLimitedSet A ↔ IsAlmostOrderBoundedSet A :=
  isAlmostLimitedSet_iff_isLWeaklyCompactSet.trans isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet

end ChenChenJi

/-! ### 4. Buhvalov's Gelfand–Phillips Theorem (`thm:blo-gp-buhvalov`) -/

section Buhvalov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

/-- Every principal band projection `principalBandProj hu` in a normed Riesz space over `ℝ` with
order-continuous norm is contractive (`‖principalBandProj hu‖ ≤ 1`). -/
theorem norm_principalBandProj_le_one {u : E} (hu : 0 ≤ u) :
    ‖principalBandProj hu‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let P := principalBandProj hu
  have hp0 : 0 ≤ P x⁺ := principalBandProj_nonneg hu (posPart_nonneg x)
  have hn0 : 0 ≤ P x⁻ := principalBandProj_nonneg hu (negPart_nonneg x)
  have hple : P x⁺ ≤ x⁺ := principalBandProj_le hu (posPart_nonneg x)
  have hnle : P x⁻ ≤ x⁻ := principalBandProj_le hu (negPart_nonneg x)
  have hdecomp : P x = P x⁺ - P x⁻ := by
    dsimp [P]; rw [← map_sub, posPart_sub_negPart]
  refine HasSolidNorm.solid ?_
  rw [hdecomp, ← posPart_add_negPart x, abs]
  refine sup_le ?_ ?_
  · exact (sub_le_self _ hn0).trans (hple.trans (le_add_of_nonneg_right (negPart_nonneg x)))
  · rw [neg_sub]
    exact (sub_le_self _ hp0).trans (hnle.trans (le_add_of_nonneg_left (posPart_nonneg x)))

/-- **Buhvalov's theorem**: every real Banach lattice with order-continuous norm has the
Gelfand–Phillips property (`HasGelfandPhillipsProperty E`). -/
theorem hasGelfandPhillipsProperty_of_hasOrderContinuousNorm [CompleteSpace E] :
    HasGelfandPhillipsProperty E where
  isCompact_closure_of_isLimitedSet A hA := by
    refine isCompact_closure_of_forall_subset_add_closedBall fun ε hε ↦ ?_
    have hA_aob : IsAlmostOrderBoundedSet A :=
      isAlmostLimitedSet_iff_isAlmostOrderBoundedSet.mp hA.isAlmostLimitedSet
    obtain ⟨u, hu0, hAu⟩ := hA_aob (ε / 2) (half_pos hε)
    let Bu := (principalBandProj hu0).range
    let Q : E →L[ℝ] Bu :=
      (principalBandProj hu0).codRestrict Bu (LinearMap.mem_range_self _)
    refine ⟨(principalBandProj hu0) '' A, ?_, fun x hxA ↦ ?_⟩
    · have hQA_lim : IsLimitedSet (Q '' A) := hA.image Q
      have hQA_cpt : IsCompact (closure (Q '' A)) :=
        (hasGelfandPhillipsProperty_range_principalBandProj hu0).isCompact_closure_of_isLimitedSet
          hQA_lim
      have himg_cpt : IsCompact (Bu.subtypeL '' closure (Q '' A)) :=
        hQA_cpt.image Bu.subtypeL.continuous
      have hsub : (principalBandProj hu0) '' A ⊆ Bu.subtypeL '' closure (Q '' A) := by
        rintro _ ⟨a, haA, rfl⟩
        exact ⟨Q a, subset_closure ⟨a, haA, rfl⟩, rfl⟩
      exact himg_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub himg_cpt.isClosed)
    · obtain ⟨y, hyIcc, w, hwBall, rfl⟩ := hAu hxA
      refine ⟨principalBandProj hu0 (y + w), mem_image_of_mem _ hxA,
        (y + w) - principalBandProj hu0 (y + w), mem_closedBall_zero_iff.mpr ?_,
        add_sub_cancel _ _⟩
      have hPy : principalBandProj hu0 y = y := principalBandProj_eq_self_of_mem_Icc hu0 hyIcc
      have hdiff : (y + w) - principalBandProj hu0 (y + w) = w - principalBandProj hu0 w := by
        rw [map_add, hPy]; abel
      have hw_norm : ‖w‖ ≤ ε / 2 := mem_closedBall_zero_iff.mp hwBall
      have hPw_norm : ‖principalBandProj hu0 w‖ ≤ ‖w‖ :=
        ((principalBandProj hu0).le_opNorm w).trans
          (mul_le_of_le_one_left (norm_nonneg w) (norm_principalBandProj_le_one hu0))
      rw [hdiff]
      exact (norm_sub_le w (principalBandProj hu0 w)).trans (by linarith)

/-- Instance supplying `HasGelfandPhillipsProperty E` for every real Banach lattice `E` with
order-continuous norm. -/
instance instHasGelfandPhillipsPropertyOfHasOrderContinuousNorm [CompleteSpace E] :
    HasGelfandPhillipsProperty E :=
  hasGelfandPhillipsProperty_of_hasOrderContinuousNorm

end Buhvalov

end BanachLattice

end
