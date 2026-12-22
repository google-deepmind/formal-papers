module

public import PaperLib.Topology.UniformSpace.StatisticalConvergence
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.UniformSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Pi

/-!
# Statistically Cauchy Nets in Uniform Spaces

This module defines statistically Cauchy nets `PaperLib.UniformSpace.IsStatCauchy` on uniform
spaces indexed by directed sets with finite principal downsets, proves implication from ordinary
Cauchyness and statistical convergence, establishes the `D × D` characterization (via finite-sum
pigeonhole and condition `(*)` slice cancellation), proves product criteria over `D₁ × D₂`,
`∀ i, D i`, and a common directed set `D`, constructs the sharpness counterexample on
`ℕ+ × PaperLib.Order.SpineWithLeaves`, and establishes uniform-continuity preservation and closure
under topological-vector-space operations.

## Main definitions

- `PaperLib.UniformSpace.IsStatCauchy`: statistical Cauchyness of a net `x : D → X` in a uniform
  space `X` indexed by a preorder `D` with finite principal downsets.

## Main results

- `PaperLib.UniformSpace.isStatCauchy_iff`,
  `PaperLib.UniformSpace.IsStatCauchy.of_cauchy`,
  `PaperLib.UniformSpace.IsStatCauchy.of_tendsto`,
  `PaperLib.Filter.TendstoStat.isStatCauchy`: unfolding characterization and comparison with
  Cauchy nets, convergent nets, and statistically convergent nets.
- `PaperLib.UniformSpace.isStatCauchy_iff_prod`: equivalence with the `D × D` diagonal-pair
  density-zero condition.
- `PaperLib.UniformSpace.IsStatCauchy.prodMk_prod`,
  `PaperLib.UniformSpace.IsStatCauchy.fst_of_prodMk_prod`,
  `PaperLib.UniformSpace.IsStatCauchy.snd_of_prodMk_prod`,
  `PaperLib.UniformSpace.isStatCauchy_prodMk_prod_iff`,
  `PaperLib.UniformSpace.IsStatCauchy.pi_prod`,
  `PaperLib.UniformSpace.isStatCauchy_pi_prod_iff`,
  `PaperLib.UniformSpace.isStatCauchy_prodMk_iff`,
  `PaperLib.UniformSpace.isStatCauchy_pi_iff`,
  `PaperLib.UniformSpace.isStatCauchy_prodMk_pnat_spineWithLeaves_and_not_fst`: product criteria
  over `D₁ × D₂`, `∀ i, D i`, and common `D`, plus the sharpness counterexample showing necessity
  of condition `(*)`.
- `PaperLib.UniformContinuous.isStatCauchy`,
  `PaperLib.UniformSpace.isStatCauchy_iff_nhds_zero`,
  `PaperLib.UniformSpace.isStatCauchy_iff_nhds_zero_of_isTopologicalAddGroup`: preservation under
  uniformly continuous maps and neighborhood-of-zero characterizations for uniform/topological
  additive groups.
- `PaperLib.UniformSpace.IsStatCauchy.add_prod`, `PaperLib.UniformSpace.IsStatCauchy.add`,
  `PaperLib.UniformSpace.IsStatCauchy.neg`, `PaperLib.UniformSpace.IsStatCauchy.sub`,
  `PaperLib.UniformSpace.IsStatCauchy.smul_const`,
  `PaperLib.UniformSpace.IsStatCauchy.const_smul`: algebraic closure in topological vector spaces.

## References

- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann, Paris;
  Addison-Wesley, Reading, MA, 1966. DOI: 10.1007/978-3-642-61701-0.
- N. Bourbaki, *Topological Vector Spaces. Chapters 1–5*, Springer-Verlag, Berlin, 1987.
- J. A. Fridy, *On statistical convergence*, Analysis 5 (1985), 301–313.
  DOI: 10.1524/anly.1985.5.4.301.
- G. Di Maio and L. D. R. Kočinac, *Statistical convergence in topology*,
  Topology and its Applications (2008). DOI: 10.1016/j.topol.2008.01.015.
* AR. Murugan, J. Dianavinnarasi, C. Ganesa Moorthy, *Statistical convergence of nets through
  directed sets*, arXiv:1907.00777 (2019) (source licensed under CC BY 4.0).
-/

public section

open _root_.Filter _root_.Order _root_.UniformSpace Set PaperLib.Order PaperLib.Filter
open scoped Topology Uniformity _root_.Order PaperLib.Order

namespace PaperLib

/-! ### Statistically Cauchy nets and `D × D` characterization -/

namespace UniformSpace

/-- A net `x : D → X` in a uniform space `X` is statistically Cauchy if for every entourage
`U ∈ 𝓤 X`, there exists `γ : D` such that `{α : D | γ ≤ α ∧ (x α, x γ) ∉ U}` has asymptotic
density `0` in `D`. -/
@[expose] def IsStatCauchy {D X : Type*} [Preorder D] [HasFiniteIic D] [_root_.UniformSpace X]
    (x : D → X) : Prop :=
  ∀ U ∈ 𝓤 X, ∃ γ : D, Order.HasAsymptoticDensity D {α : D | γ ≤ α ∧ (x α, x γ) ∉ U} 0

/-- Unfolding characterization of `PaperLib.UniformSpace.IsStatCauchy`. -/
@[grind =]
lemma isStatCauchy_iff {D X : Type*} [Preorder D] [HasFiniteIic D] [_root_.UniformSpace X]
    (x : D → X) :
    IsStatCauchy x ↔
      ∀ U ∈ 𝓤 X, ∃ γ : D, Order.HasAsymptoticDensity D {α : D | γ ≤ α ∧ (x α, x γ) ∉ U} 0 :=
  Iff.rfl

/-- Every Cauchy net in a uniform space is statistically Cauchy. -/
theorem IsStatCauchy.of_cauchy {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [_root_.UniformSpace X] {x : D → X}
    (hx : Cauchy (_root_.Filter.map x _root_.Filter.atTop)) : IsStatCauchy x := by
  intro U hU
  rw [cauchy_map_iff, _root_.Filter.tendsto_def] at hx
  have hmem : {p : D × D | (x p.1, x p.2) ∈ U} ∈
      (_root_.Filter.atTop : _root_.Filter D) ×ˢ _root_.Filter.atTop :=
    hx.2 U hU
  rw [_root_.Filter.prod_atTop_atTop_eq, _root_.Filter.mem_atTop_sets] at hmem
  obtain ⟨⟨S₁, S₂⟩, hS⟩ := hmem
  obtain ⟨S, hS₁, hS₂⟩ := exists_ge_ge S₁ S₂
  refine ⟨S, ?_⟩
  have hempty : {α : D | S ≤ α ∧ (x α, x S) ∉ U} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hα
    exact hS (α, S) ⟨hS₁.trans hα, hS₂⟩
  rw [hempty]
  exact Order.hasAsymptoticDensity_empty

/-- Every ordinarily convergent net in a uniform space is statistically Cauchy. -/
theorem IsStatCauchy.of_tendsto {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [_root_.UniformSpace X] {x : D → X} {l : X}
    (hx : _root_.Filter.Tendsto x _root_.Filter.atTop (𝓝 l)) :
    IsStatCauchy x :=
  IsStatCauchy.of_cauchy hx.cauchy_map

end UniformSpace

namespace Filter

/-- Every statistically convergent net in a uniform space is statistically Cauchy. -/
theorem TendstoStat.isStatCauchy {D X : Type*} [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] [_root_.UniformSpace X] {x : D → X} {l : X}
    (hx : TendstoStat x l) : PaperLib.UniformSpace.IsStatCauchy x := by
  intro U hU
  obtain ⟨V, hV, hVsym, hVcomp⟩ := comp_symm_mem_uniformity_sets hU
  have hnhds : {y : X | (l, y) ∈ V} ∈ 𝓝 l := mem_nhds_left l hV
  have hdens : Order.HasAsymptoticDensity D {α : D | (l, x α) ∉ V} 0 :=
    (tendstoStat_iff_forall_nhds x l).mp hx {y : X | (l, y) ∈ V} hnhds
  obtain ⟨γ, hγ⟩ := hdens.exists_not_mem_of_zero
  simp only [Set.mem_ofPred_eq, not_not] at hγ
  have hγl : (l, x γ) ∈ V := hγ
  refine ⟨γ, hdens.mono_zero fun α hα ↦ ?_⟩
  intro hlα
  exact hα.2 (hVcomp (SetRel.prodMk_mem_comp (hVsym.symm _ _ hlα) hγl))

end Filter

namespace UniformSpace

private lemma isStatCauchy_iff_prod_mpr_pos {D X : Type*} [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] [_root_.UniformSpace X] {x : D → X}
    (hpos : ∀ γ : D, 0 < Order.upperAsymptoticDensity D (Set.Ici γ))
    (hprod : ∀ U ∈ 𝓤 X, ∃ γ : D,
      Order.HasAsymptoticDensity (D × D)
        {p : D × D | γ ≤ p.1 ∧ γ ≤ p.2 ∧ (x p.1, x p.2) ∉ U} 0) :
    IsStatCauchy x := by
  classical
  intro U hU
  obtain ⟨V, hV, hVsym, hVcomp⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨γ₀, hFV⟩ := hprod V hV
  let F_V : Set (D × D) := {p : D × D | γ₀ ≤ p.1 ∧ γ₀ ≤ p.2 ∧ (x p.1, x p.2) ∉ V}
  let c : ℝ := Order.upperAsymptoticDensity D (Set.Ici γ₀)
  have hc : 0 < c := hpos γ₀
  have hlt : _root_.Filter.Tendsto (Order.empiricalDensity (D × D) F_V) _root_.Filter.atTop (𝓝 0) :=
    (Order.hasAsymptoticDensity_iff (D × D) F_V 0).mp hFV
  have hev : ∀ᶠ p : D × D in _root_.Filter.atTop,
      Order.empiricalDensity (D × D) F_V p < c ^ 2 / 8 :=
    hlt.eventually (gt_mem_nhds (by positivity))
  rw [← _root_.Filter.prod_atTop_atTop_eq, _root_.Filter.eventually_prod_iff] at hev
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := hev
  obtain ⟨α₀, hα₀⟩ := _root_.Filter.eventually_atTop.mp hp₁
  obtain ⟨β₀, hβ₀⟩ := _root_.Filter.eventually_atTop.mp hp₂
  have hfreq0 : ∃ᶠ β in _root_.Filter.atTop,
      c / 2 < Order.empiricalDensity D (Set.Ici γ₀) β :=
    _root_.Filter.frequently_lt_of_lt_limsup
      (Order.isCoboundedUnder_le_empiricalDensity D (Set.Ici γ₀)) (half_lt_self hc)
  obtain ⟨β₁, hβ₁_dens, hβ₁_ge⟩ :=
    (hfreq0.and_eventually (_root_.Filter.eventually_ge_atTop β₀)).exists
  let S_set : Set D := Set.Ici γ₀ ∩ Set.Iic β₁
  have hS_fin : S_set.Finite := Order.HasFiniteIic.finite_inter_Iic (Set.Ici γ₀) β₁
  let S : Finset D := hS_fin.toFinset
  have hS_pos_real : (c / 2) * ((Set.Iic β₁).ncard : ℝ) < (S.card : ℝ) := by
    have hcard : (S.card : ℝ) = (S_set.ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card S_set hS_fin]
    have hdens_eq : Order.empiricalDensity D (Set.Ici γ₀) β₁ =
        (S_set.ncard : ℝ) / ((Set.Iic β₁).ncard : ℝ) := by
      rw [Order.empiricalDensity_def]
    have hlt_div : c / 2 < (S_set.ncard : ℝ) / ((Set.Iic β₁).ncard : ℝ) :=
      hdens_eq ▸ hβ₁_dens
    have hmul_lt := (lt_div_iff₀ (Nat.cast_pos.mpr (Order.ncard_Iic_pos β₁))).mp hlt_div
    rwa [hcard]
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero] at hS_pos_real
    have hnonneg : (0 : ℝ) ≤ (c / 2) * ((Set.Iic β₁).ncard : ℝ) := by positivity
    linarith
  have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  let F_slice : D → Set D := fun ξ ↦ {α : D | γ₀ ≤ α ∧ (x α, x ξ) ∉ V}
  let G_slice : D → Set D := fun ξ ↦ {α : D | γ₀ ≤ α ∧ (x α, x ξ) ∈ V}
  have hsum_bd : ∀ α : D, α₀ ≤ α →
      (∑ ξ ∈ S, Order.empiricalDensity D (F_slice ξ) α) / (S.card : ℝ) < c / 4 := by
    intro α hα
    have hle_prod : (∑ ξ ∈ S, (F_slice ξ ∩ Set.Iic α).ncard : ℝ) ≤
        ((F_V ∩ (Set.Iic α ×ˢ Set.Iic β₁)).ncard : ℝ) := by
      have hcard_eq : (∑ ξ ∈ S, (F_slice ξ ∩ Set.Iic α).ncard) =
          (F_V ∩ (Set.Iic α ×ˢ (S : Set D))).ncard := by
        let fibFin : D → Finset (D × D) := fun ξ ↦
          ((Order.HasFiniteIic.finite_inter_Iic (F_slice ξ) α).toFinset) ×ˢ {ξ}
        have hfib : (F_V ∩ (Set.Iic α ×ˢ (S : Set D))) =
            ((S.biUnion fibFin : Finset (D × D)) : Set (D × D)) := by
          ext ⟨α', ξ'⟩
          simp only [F_V, F_slice, fibFin, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_product,
            Finset.mem_singleton, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_prod, Set.mem_iUnion]
          constructor
          · rintro ⟨⟨hγ₁, _, hnot⟩, hα', hξ'⟩
            exact ⟨ξ', hξ', ⟨⟨hγ₁, hnot⟩, hα'⟩, rfl⟩
          · rintro ⟨ξ', hξS, ⟨⟨hγ₁, hnot⟩, hα'⟩, rfl⟩
            have hξ_mem : ξ' ∈ Set.Ici γ₀ ∩ Set.Iic β₁ := (hS_fin.mem_toFinset).mp hξS
            exact ⟨⟨hγ₁, hξ_mem.1, hnot⟩, hα', hξS⟩
        have hdisj_fib : (S : Set D).PairwiseDisjoint fibFin := by
          intro ξ₁ _ ξ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          rintro ⟨u, v⟩ hv₁ hv₂
          simp only [fibFin, Finset.mem_product, Finset.mem_singleton] at hv₁ hv₂
          exact hne (hv₁.2.symm.trans hv₂.2)
        rw [hfib, Set.ncard_coe_finset, Finset.card_biUnion hdisj_fib]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [Finset.card_product, Finset.card_singleton, mul_one,
          Set.ncard_eq_toFinset_card (F_slice ξ ∩ Set.Iic α)
            (Order.HasFiniteIic.finite_inter_Iic (F_slice ξ) α)]
      have hsub : F_V ∩ (Set.Iic α ×ˢ (S : Set D)) ⊆ F_V ∩ (Set.Iic α ×ˢ Set.Iic β₁) := by
        refine Set.inter_subset_inter_right F_V (Set.prod_mono_right fun ξ hξ ↦ ?_)
        exact ((hS_fin.mem_toFinset).mp hξ).2
      have hfin_full : (F_V ∩ (Set.Iic α ×ˢ Set.Iic β₁)).Finite :=
        ((Order.HasFiniteIic.finite_Iic α).prod (Order.HasFiniteIic.finite_Iic β₁)).subset
          Set.inter_subset_right
      exact_mod_cast hcard_eq.symm ▸ Set.ncard_le_ncard hsub hfin_full
    have hdiv_α : (0 : ℝ) < ((Set.Iic α).ncard : ℝ) := Nat.cast_pos.mpr (Order.ncard_Iic_pos α)
    have hemp_lt : Order.empiricalDensity (D × D) F_V (α, β₁) < c ^ 2 / 8 :=
      hp₁₂ (hα₀ α hα) (hβ₀ β₁ hβ₁_ge)
    have hemp_eq : Order.empiricalDensity (D × D) F_V (α, β₁) =
        ((F_V ∩ (Set.Iic α ×ˢ Set.Iic β₁)).ncard : ℝ) /
          (((Set.Iic α).ncard : ℝ) * ((Set.Iic β₁).ncard : ℝ)) := by
      rw [Order.empiricalDensity_def, Set.Iic_prod_eq, Set.ncard_prod, Nat.cast_mul]
    have hsum_eq : (∑ ξ ∈ S, Order.empiricalDensity D (F_slice ξ) α) / (S.card : ℝ) =
        ((∑ ξ ∈ S, (F_slice ξ ∩ Set.Iic α).ncard : ℝ) / ((Set.Iic α).ncard : ℝ)) /
          (S.card : ℝ) := by
      simp_rw [Order.empiricalDensity_def]
      rw [← Finset.sum_div, ← Nat.cast_sum]
    rw [hsum_eq]
    have hstep1 : ((∑ ξ ∈ S, (F_slice ξ ∩ Set.Iic α).ncard : ℝ) / ((Set.Iic α).ncard : ℝ)) /
        (S.card : ℝ) ≤
        (((Set.Iic β₁).ncard : ℝ) / (S.card : ℝ)) *
          Order.empiricalDensity (D × D) F_V (α, β₁) := by
      rw [hemp_eq]
      have hmul : (((Set.Iic β₁).ncard : ℝ) / (S.card : ℝ)) *
          (((F_V ∩ (Set.Iic α ×ˢ Set.Iic β₁)).ncard : ℝ) /
            (((Set.Iic α).ncard : ℝ) * ((Set.Iic β₁).ncard : ℝ))) =
          (((F_V ∩ (Set.Iic α ×ˢ Set.Iic β₁)).ncard : ℝ) / ((Set.Iic α).ncard : ℝ)) /
            (S.card : ℝ) := by
        have hdiv_β_ne : ((Set.Iic β₁).ncard : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Order.ncard_Iic_ne_zero β₁)
        field_simp
      rw [hmul]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hle_prod hdiv_α.le) hS_card_pos.le
    have hstep2 : ((Set.Iic β₁).ncard : ℝ) / (S.card : ℝ) < 2 / c := by
      rw [div_lt_div_iff₀ hS_card_pos hc]
      linarith
    have hstep3 : (((Set.Iic β₁).ncard : ℝ) / (S.card : ℝ)) *
        Order.empiricalDensity (D × D) F_V (α, β₁) < (2 / c) * (c ^ 2 / 8) := by
      refine mul_lt_mul'' hstep2 hemp_lt ?_ ?_
      · positivity
      · exact Order.empiricalDensity_nonneg _ _ _
    have hstep4 : (2 / c) * (c ^ 2 / 8) = c / 4 := by
      field_simp
      ring
    linarith
  have hG_avg : ∀ α : D, α₀ ≤ α →
      Order.empiricalDensity D (Set.Ici γ₀) α - c / 4 <
        (∑ ξ ∈ S, Order.empiricalDensity D (G_slice ξ) α) / (S.card : ℝ) := by
    intro α hα
    have hpart : ∀ ξ : D,
        Order.empiricalDensity D (G_slice ξ) α + Order.empiricalDensity D (F_slice ξ) α =
          Order.empiricalDensity D (Set.Ici γ₀) α := by
      intro ξ
      rw [Order.empiricalDensity_def, Order.empiricalDensity_def, Order.empiricalDensity_def,
        ← add_div, ← Nat.cast_add]
      have hdisj : Disjoint (G_slice ξ ∩ Set.Iic α) (F_slice ξ ∩ Set.Iic α) := by
        rw [Set.disjoint_left]
        rintro u ⟨⟨_, hu⟩, _⟩ ⟨⟨_, hnu⟩, _⟩
        exact hnu hu
      have hunion : (G_slice ξ ∩ Set.Iic α) ∪ (F_slice ξ ∩ Set.Iic α) =
          Set.Ici γ₀ ∩ Set.Iic α := by
        ext u
        simp only [G_slice, F_slice, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_Ici]
        tauto
      rw [← Set.ncard_union_eq hdisj (Order.HasFiniteIic.finite_inter_Iic _ _)
        (Order.HasFiniteIic.finite_inter_Iic _ _), hunion]
    have hsum_eq : (∑ ξ ∈ S, Order.empiricalDensity D (G_slice ξ) α) +
        (∑ ξ ∈ S, Order.empiricalDensity D (F_slice ξ) α) =
        (S.card : ℝ) * Order.empiricalDensity D (Set.Ici γ₀) α := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hpart, Finset.sum_const, nsmul_eq_mul]
    have hdiv : (∑ ξ ∈ S, Order.empiricalDensity D (G_slice ξ) α) / (S.card : ℝ) +
        (∑ ξ ∈ S, Order.empiricalDensity D (F_slice ξ) α) / (S.card : ℝ) =
        Order.empiricalDensity D (Set.Ici γ₀) α := by
      rw [← add_div, hsum_eq, mul_div_cancel_left₀ _ hS_card_pos.ne']
    linarith [hsum_bd α hα]
  have hex_ξ : ∃ ξ ∈ S, c / 4 ≤ Order.upperAsymptoticDensity D (G_slice ξ) := by
    by_contra! hlt_all
    have hev_all : ∀ ξ ∈ S, ∃ α_ξ : D, ∀ α, α_ξ ≤ α →
        Order.empiricalDensity D (G_slice ξ) α < c / 4 := by
      intro ξ hξ
      have hlim : _root_.Filter.limsup (Order.empiricalDensity D (G_slice ξ))
          _root_.Filter.atTop < c / 4 :=
        hlt_all ξ hξ
      exact _root_.Filter.eventually_atTop.mp (_root_.Filter.eventually_lt_of_limsup_lt hlim
        (Order.isBoundedUnder_le_empiricalDensity D (G_slice ξ)))
    choose α_fn hα_fn using fun ξ : S ↦ hev_all ξ.val ξ.property
    have hdir : ∃ α_star : D, α₀ ≤ α_star ∧ ∀ ξ : S, α_fn ξ ≤ α_star := by
      have hfin : ∃ α_s : D, ∀ ξ ∈ S.attach, α_fn ξ ≤ α_s := by
        induction S.attach using Finset.induction with
        | empty => exact ⟨α₀, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
        | @insert a t _ ih =>
          obtain ⟨α_t, hα_t⟩ := ih
          obtain ⟨α_u, h1, h2⟩ := exists_ge_ge (α_fn a) α_t
          refine ⟨α_u, fun b hb ↦ ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbt
          · exact h1
          · exact (hα_t b hbt).trans h2
      obtain ⟨α_s, hα_s⟩ := hfin
      obtain ⟨α_star, h1, h2⟩ := exists_ge_ge α₀ α_s
      exact ⟨α_star, h1, fun ξ ↦ (hα_s ξ (Finset.mem_attach _ _)).trans h2⟩
    obtain ⟨α_star, hα_star₀, hα_star⟩ := hdir
    obtain ⟨α₁, hα₁_dens, hα₁_ge⟩ := (hfreq0.and_eventually
      (_root_.Filter.eventually_ge_atTop α_star)).exists
    have hlt_each : ∀ ξ ∈ S, Order.empiricalDensity D (G_slice ξ) α₁ < c / 4 := by
      intro ξ hξ
      exact hα_fn ⟨ξ, hξ⟩ α₁ ((hα_star ⟨ξ, hξ⟩).trans hα₁_ge)
    have havg_lt : (∑ ξ ∈ S, Order.empiricalDensity D (G_slice ξ) α₁) / (S.card : ℝ) < c / 4 := by
      rw [div_lt_iff₀ hS_card_pos]
      have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_ne hlt_each
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) (c / 4)] using hsum_lt
    have havg_gt := hG_avg α₁ (hα_star₀.trans hα₁_ge)
    linarith
  obtain ⟨ξ, hξS, hGξ_pos⟩ := hex_ξ
  have hξ_mem : ξ ∈ Set.Ici γ₀ ∩ Set.Iic β₁ := (hS_fin.mem_toFinset).mp hξS
  let B_ξ : Set D := {β : D | γ₀ ≤ β ∧ (x β, x ξ) ∉ U}
  have hsub_FV : G_slice ξ ×ˢ B_ξ ⊆ F_V := by
    rintro ⟨α, β⟩ ⟨⟨hγα, hαV⟩, ⟨hγβ, hβU⟩⟩
    refine ⟨hγα, hγβ, fun hαβV ↦ ?_⟩
    exact hβU (hVcomp (SetRel.prodMk_mem_comp (hVsym.symm _ _ hαβV) hαV))
  have hprod_zero : Order.HasAsymptoticDensity (D × D) (G_slice ξ ×ˢ B_ξ) 0 :=
    hFV.mono_zero hsub_FV
  have hBξ_zero : Order.HasAsymptoticDensity D B_ξ 0 :=
    hprod_zero.of_prod_zero_of_pos_upperDensity_left (lt_of_lt_of_le (by positivity) hGξ_pos)
  refine ⟨ξ, hBξ_zero.mono_zero fun β hβ ↦ ⟨hξ_mem.1.trans hβ.1, hβ.2⟩⟩

private lemma hasAsymptoticDensity_Ici_zero_of_not_pos_upper {D : Type*} [Preorder D] [Nonempty D]
    [IsDirectedOrder D] [HasFiniteIic D] {γ : D}
    (h : Order.upperAsymptoticDensity D (Set.Ici γ) ≤ 0) :
    Order.HasAsymptoticDensity D (Set.Ici γ) 0 := by
  rw [Order.hasAsymptoticDensity_iff_lower_eq_upper]
  have hle1 : 0 ≤ Order.lowerAsymptoticDensity D (Set.Ici γ) :=
    Order.lowerAsymptoticDensity_nonneg _
  have hle2 : Order.lowerAsymptoticDensity D (Set.Ici γ) ≤
      Order.upperAsymptoticDensity D (Set.Ici γ) :=
    Order.lowerAsymptoticDensity_le_upperAsymptoticDensity _
  exact ⟨by linarith, by linarith⟩

/-- A net `x : D → X` in a uniform space is statistically Cauchy if and only if for every
entourage `U ∈ 𝓤 X`, there exists `γ : D` such that the failure set of pairs `(α, β)` with
`γ ≤ α`, `γ ≤ β`, and `(x α, x β) ∉ U` has asymptotic density `0` in `D × D`. -/
theorem isStatCauchy_iff_prod {D X : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    [HasFiniteIic D] [_root_.UniformSpace X] (x : D → X) :
    IsStatCauchy x ↔
      ∀ U ∈ 𝓤 X, ∃ γ : D, Order.HasAsymptoticDensity (D × D)
        {p : D × D | γ ≤ p.1 ∧ γ ≤ p.2 ∧ (x p.1, x p.2) ∉ U} 0 := by
  constructor
  · intro hx U hU
    obtain ⟨V, hV, hVsym, hVcomp⟩ := comp_symm_mem_uniformity_sets hU
    obtain ⟨γ, hγ⟩ := hx V hV
    let E : Set D := {α : D | γ ≤ α ∧ (x α, x γ) ∉ V}
    refine ⟨γ, ?_⟩
    have hsub : {p : D × D | γ ≤ p.1 ∧ γ ≤ p.2 ∧ (x p.1, x p.2) ∉ U} ⊆
        (E ×ˢ Set.univ) ∪ (Set.univ ×ˢ E) := by
      rintro ⟨α, β⟩ ⟨hγα, hγβ, hnot⟩
      by_cases hα : (x α, x γ) ∈ V
      · right
        refine ⟨trivial, hγβ, fun hβ ↦ hnot ?_⟩
        exact hVcomp (SetRel.prodMk_mem_comp hα (hVsym.symm _ _ hβ))
      · left
        exact ⟨⟨hγα, hα⟩, trivial⟩
    exact ((hγ.prod_univ).union_zero (hγ.univ_prod)).mono_zero hsub
  · intro hprod
    by_cases hstar : ∀ γ : D, 0 < Order.upperAsymptoticDensity D (Set.Ici γ)
    · exact isStatCauchy_iff_prod_mpr_pos hstar hprod
    · push Not at hstar
      obtain ⟨γ₁, hγ₁⟩ := hstar
      have hzero := hasAsymptoticDensity_Ici_zero_of_not_pos_upper hγ₁
      intro U _
      exact ⟨γ₁, hzero.mono_zero fun α hα ↦ hα.1⟩

end UniformSpace

/-! ### Uniformly continuous maps, product criteria, and TVS characterizations -/

section UniformAndProducts

namespace UniformContinuous

/-- Uniformly continuous maps preserve statistical Cauchyness. -/
theorem isStatCauchy {D X Y : Type*} [Preorder D] [HasFiniteIic D]
    [_root_.UniformSpace X] [_root_.UniformSpace Y] {f : X → Y} (hf : _root_.UniformContinuous f)
    {x : D → X} (hx : PaperLib.UniformSpace.IsStatCauchy x) :
    PaperLib.UniformSpace.IsStatCauchy (fun α ↦ f (x α)) := by
  intro V hV
  have hpre : (fun p : X × X ↦ (f p.1, f p.2)) ⁻¹' V ∈ 𝓤 X := hf hV
  obtain ⟨γ, hγ⟩ := hx _ hpre
  exact ⟨γ, hγ.mono_zero fun α hα ↦ ⟨hα.1, hα.2⟩⟩

end UniformContinuous

namespace UniformSpace

/-- Sufficiency of coordinatewise statistical Cauchyness for a binary product net over
`D₁ × D₂`. -/
theorem IsStatCauchy.prodMk_prod {D₁ D₂ X Y : Type*}
    [Preorder D₁] [HasFiniteIic D₁] [Preorder D₂] [HasFiniteIic D₂]
    [_root_.UniformSpace X] [_root_.UniformSpace Y] {x : D₁ → X} {y : D₂ → Y}
    (hx : IsStatCauchy x) (hy : IsStatCauchy y) :
    IsStatCauchy (fun p : D₁ × D₂ ↦ (x p.1, y p.2)) := by
  intro W hW
  rw [uniformity_prod_eq_comap_prod, _root_.Filter.mem_comap] at hW
  obtain ⟨S, hS, hSW⟩ := hW
  rw [_root_.Filter.mem_prod_iff] at hS
  obtain ⟨U, hU, V, hV, hUV⟩ := hS
  obtain ⟨γ₁, hγ₁⟩ := hx U hU
  obtain ⟨γ₂, hγ₂⟩ := hy V hV
  refine ⟨(γ₁, γ₂), ?_⟩
  let A : Set D₁ := {α : D₁ | γ₁ ≤ α ∧ (x α, x γ₁) ∉ U}
  let B : Set D₂ := {β : D₂ | γ₂ ≤ β ∧ (y β, y γ₂) ∉ V}
  have hsub : {p : D₁ × D₂ | (γ₁, γ₂) ≤ p ∧ ((x p.1, y p.2), (x γ₁, y γ₂)) ∉ W} ⊆
      (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ B) := by
    rintro ⟨α, β⟩ ⟨⟨hγα, hγβ⟩, hnot⟩
    by_cases hαU : (x α, x γ₁) ∈ U
    · by_cases hβV : (y β, y γ₂) ∈ V
      · exact False.elim (hnot (hSW (hUV ⟨hαU, hβV⟩)))
      · exact Or.inr ⟨trivial, hγβ, hβV⟩
    · exact Or.inl ⟨⟨hγα, hαU⟩, trivial⟩
  exact ((hγ₁.prod_univ).union_zero (hγ₂.univ_prod)).mono_zero hsub

/-- Left factor statistical Cauchyness from product statistical Cauchyness when the right
directed set satisfies condition `(*)` (`PaperLib.Order.HasPosUpperUpsetDensity`). -/
theorem IsStatCauchy.fst_of_prodMk_prod {D₁ D₂ X Y : Type*}
    [Preorder D₁] [HasFiniteIic D₁] [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂]
    [HasFiniteIic D₂] [Order.HasPosUpperUpsetDensity D₂]
    [_root_.UniformSpace X] [_root_.UniformSpace Y] {x : D₁ → X} {y : D₂ → Y}
    (hxy : IsStatCauchy (fun p : D₁ × D₂ ↦ (x p.1, y p.2))) : IsStatCauchy x := by
  intro U hU
  have hW : (Prod.map (Prod.fst : X × Y → X) Prod.fst) ⁻¹' U ∈ 𝓤 (X × Y) :=
    uniformContinuous_fst hU
  obtain ⟨⟨γ₁, γ₂⟩, hγ⟩ := hxy _ hW
  let A : Set D₁ := {α : D₁ | γ₁ ≤ α ∧ (x α, x γ₁) ∉ U}
  have heq : A ×ˢ Set.Ici γ₂ =
      {p : D₁ × D₂ | (γ₁, γ₂) ≤ p ∧ ((x p.1, y p.2), (x γ₁, y γ₂)) ∉
        (Prod.map (Prod.fst : X × Y → X) Prod.fst) ⁻¹' U} := by
    ext ⟨α, β⟩
    simp only [Set.mem_prod, Set.mem_Ici, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply,
      Prod.le_def, A]
    tauto
  rw [← heq] at hγ
  exact ⟨γ₁, hγ.of_prod_Ici_zero_right⟩

/-- Right factor statistical Cauchyness from product statistical Cauchyness when the left
directed set satisfies condition `(*)` (`PaperLib.Order.HasPosUpperUpsetDensity`). -/
theorem IsStatCauchy.snd_of_prodMk_prod {D₁ D₂ X Y : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Order.HasPosUpperUpsetDensity D₁] [Preorder D₂] [HasFiniteIic D₂]
    [_root_.UniformSpace X] [_root_.UniformSpace Y] {x : D₁ → X} {y : D₂ → Y}
    (hxy : IsStatCauchy (fun p : D₁ × D₂ ↦ (x p.1, y p.2))) : IsStatCauchy y := by
  intro V hV
  have hW : (Prod.map (Prod.snd : X × Y → Y) Prod.snd) ⁻¹' V ∈ 𝓤 (X × Y) :=
    uniformContinuous_snd hV
  obtain ⟨⟨γ₁, γ₂⟩, hγ⟩ := hxy _ hW
  let B : Set D₂ := {β : D₂ | γ₂ ≤ β ∧ (y β, y γ₂) ∉ V}
  have heq : Set.Ici γ₁ ×ˢ B =
      {p : D₁ × D₂ | (γ₁, γ₂) ≤ p ∧ ((x p.1, y p.2), (x γ₁, y γ₂)) ∉
        (Prod.map (Prod.snd : X × Y → Y) Prod.snd) ⁻¹' V} := by
    ext ⟨α, β⟩
    simp only [Set.mem_prod, Set.mem_Ici, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply,
      Prod.le_def, B]
    tauto
  rw [← heq] at hγ
  exact ⟨γ₂, hγ.of_prod_Ici_zero_left⟩

/-- Equivalence for binary product statistical Cauchyness when both directed sets satisfy
condition `(*)`. -/
theorem isStatCauchy_prodMk_prod_iff {D₁ D₂ X Y : Type*}
    [Preorder D₁] [Nonempty D₁] [IsDirectedOrder D₁] [HasFiniteIic D₁]
    [Order.HasPosUpperUpsetDensity D₁]
    [Preorder D₂] [Nonempty D₂] [IsDirectedOrder D₂] [HasFiniteIic D₂]
    [Order.HasPosUpperUpsetDensity D₂]
    [_root_.UniformSpace X] [_root_.UniformSpace Y] (x : D₁ → X) (y : D₂ → Y) :
    IsStatCauchy (fun p : D₁ × D₂ ↦ (x p.1, y p.2)) ↔ IsStatCauchy x ∧ IsStatCauchy y :=
  ⟨fun h ↦ ⟨h.fst_of_prodMk_prod, h.snd_of_prodMk_prod⟩, fun ⟨hx, hy⟩ ↦ hx.prodMk_prod hy⟩

/-- Unconditional sufficiency for finite dependent product statistical Cauchyness over
`∀ i, D i`. -/
theorem IsStatCauchy.pi_prod {ι : Type*} [Finite ι]
    {D : ι → Type*} [∀ i, Preorder (D i)] [∀ i, HasFiniteIic (D i)]
    {X : ι → Type*} [∀ i, _root_.UniformSpace (X i)] {x : ∀ i, D i → X i}
    (hx : ∀ i, IsStatCauchy (x i)) :
    IsStatCauchy (fun f : ∀ i, D i ↦ fun i ↦ x i (f i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro W hW
  rw [Pi.uniformity, _root_.Filter.mem_iInf_of_finite] at hW
  obtain ⟨t, ht, hWt⟩ := hW
  choose V hV hVt using fun i ↦ _root_.Filter.mem_comap.mp (ht i)
  have hcomp : ∀ i : ι, ∃ γi : D i,
      Order.HasAsymptoticDensity (D i) {α : D i | γi ≤ α ∧ (x i α, x i γi) ∉ V i} 0 :=
    fun i ↦ hx i (V i) (hV i)
  choose γ hγ using hcomp
  refine ⟨γ, ?_⟩
  have hsub : {f : ∀ i, D i | γ ≤ f ∧ ((fun i ↦ x i (f i)), (fun i ↦ x i (γ i))) ∉ W} ⊆
      ⋃ i : ι, {f : ∀ i, D i | f i ∈ {α : D i | γ i ≤ α ∧ (x i α, x i (γ i)) ∉ V i}} := by
    intro f ⟨hγf, hnot⟩
    by_contra hmem
    rw [Set.mem_iUnion] at hmem
    push Not at hmem
    have hmem_iInter : (fun i ↦ x i (f i), fun i ↦ x i (γ i)) ∈ ⋂ i, t i :=
      Set.mem_iInter.mpr fun i ↦ hVt i (not_not.mp (not_and.mp (hmem i) (hγf i)))
    exact hnot (hWt ▸ hmem_iInter)
  have hbi : Order.HasAsymptoticDensity (∀ i, D i)
      (⋃ i ∈ (Finset.univ : Finset ι),
        {f : ∀ j, D j | f i ∈ {α : D i | γ i ≤ α ∧ (x i α, x i (γ i)) ∉ V i}}) 0 :=
    Order.HasAsymptoticDensity.biUnion_zero Finset.univ fun i _ ↦ (hγ i).pi_preimage_eval i
  have hbi_eq : (⋃ i : ι,
      {f : ∀ j, D j | f i ∈ {α : D i | γ i ≤ α ∧ (x i α, x i (γ i)) ∉ V i}}) =
      ⋃ i ∈ (Finset.univ : Finset ι),
        {f : ∀ j, D j | f i ∈ {α : D i | γ i ≤ α ∧ (x i α, x i (γ i)) ∉ V i}} := by
    simp
  exact (hbi_eq ▸ hbi).mono_zero hsub

/-- Equivalence for finite dependent product statistical Cauchyness when every factor directed
set satisfies condition `(*)`. -/
theorem isStatCauchy_pi_prod_iff {ι : Type*} [Finite ι]
    {D : ι → Type*} [∀ i, Preorder (D i)] [∀ i, Nonempty (D i)]
    [∀ i, IsDirectedOrder (D i)] [∀ i, HasFiniteIic (D i)]
    [∀ i, Order.HasPosUpperUpsetDensity (D i)]
    {X : ι → Type*} [∀ i, _root_.UniformSpace (X i)] (x : ∀ i, D i → X i) :
    IsStatCauchy (fun f : ∀ i, D i ↦ fun i ↦ x i (f i)) ↔ ∀ i, IsStatCauchy (x i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun h i U hU ↦ ?_, IsStatCauchy.pi_prod⟩
  have hW : (Prod.map (Function.eval i : (∀ j, X j) → X i) (Function.eval i)) ⁻¹' U ∈
      𝓤 (∀ j, X j) :=
    (Pi.uniformContinuous_proj X i) hU
  obtain ⟨γ, hγ⟩ := h _ hW
  let A : Set (D i) := {α : D i | γ i ≤ α ∧ (x i α, x i (γ i)) ∉ U}
  let s : ∀ j : ι, Set (D j) := Function.update (fun j ↦ Set.Ici (γ j)) i A
  have hset : {f : ∀ j, D j | γ ≤ f ∧
      ((fun j ↦ x j (f j)), (fun j ↦ x j (γ j))) ∉
        (Prod.map (Function.eval i : (∀ j, X j) → X i) (Function.eval i)) ⁻¹' U} =
      Set.pi Set.univ s := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply, Function.eval_apply,
      Set.mem_pi, Set.mem_univ, true_implies, Pi.le_def]
    constructor
    · rintro ⟨hγf, hnot⟩ j
      rcases eq_or_ne j i with rfl | hne
      · simp only [s, Function.update_self]
        exact ⟨hγf j, hnot⟩
      · simp only [s, Function.update_of_ne hne]
        exact hγf j
    · intro hf
      have hi : γ i ≤ f i ∧ (x i (f i), x i (γ i)) ∉ U := by
        have hfi := hf i
        simp only [s, Function.update_self] at hfi
        exact hfi
      refine ⟨fun j ↦ ?_, hi.2⟩
      rcases eq_or_ne j i with rfl | hne
      · exact hi.1
      · have hfj := hf j
        simp only [s, Function.update_of_ne hne] at hfj
        exact hfj
  rw [hset] at hγ
  let u : ι → ℝ := fun j ↦ Order.upperAsymptoticDensity (D j) (Set.Ici (γ j))
  have hu : ∀ j, 0 < u j := fun j ↦ Order.HasPosUpperUpsetDensity.pos_upperDensity_Ici (γ j)
  have hf : ∀ j, ∃ᶠ α in _root_.Filter.atTop,
      u j / 2 < Order.empiricalDensity (D j) (Set.Ici (γ j)) α :=
    fun j ↦ _root_.Filter.frequently_lt_of_lt_limsup
      (Order.isCoboundedUnder_le_empiricalDensity (D j) (Set.Ici (γ j))) (half_lt_self (hu j))
  let C : ℝ := ∏ j ∈ Finset.univ.erase i, (u j / 2)
  have hC : 0 < C := Finset.prod_pos fun j _ ↦ half_pos (hu j)
  refine ⟨γ i, ?_⟩
  rw [Order.hasAsymptoticDensity_iff, Metric.tendsto_nhds]
  intro ε hε
  have hlt_pi : _root_.Filter.Tendsto (Order.empiricalDensity (∀ j, D j) (Set.pi Set.univ s))
      _root_.Filter.atTop (𝓝 0) := (Order.hasAsymptoticDensity_iff _ _ 0).mp hγ
  have hev : ∀ᶠ f : ∀ j, D j in _root_.Filter.atTop,
      Order.empiricalDensity (∀ j, D j) (Set.pi Set.univ s) f < C * ε :=
    hlt_pi.eventually (gt_mem_nhds (mul_pos hC hε))
  obtain ⟨f₀, hf₀⟩ := _root_.Filter.eventually_atTop.mp hev
  choose g hg_ge hg_dens using fun j ↦ _root_.Filter.frequently_atTop.mp (hf j) (f₀ j)
  refine _root_.Filter.eventually_atTop.mpr ⟨f₀ i, fun α hα ↦ ?_⟩
  let f : ∀ j, D j := Function.update g i α
  have hle : f₀ ≤ f := fun j ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa only [f, Function.update_self] using hα
    · simpa only [f, Function.update_of_ne hne] using hg_ge j
  have hemp_lt : Order.empiricalDensity (∀ j, D j) (Set.pi Set.univ s) f < C * ε := hf₀ f hle
  rw [Order.empiricalDensity_pi_univ,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ Order.empiricalDensity (D j) (s j) (f j))
      (Finset.mem_univ i)] at hemp_lt
  have hself : Order.empiricalDensity (D i) (s i) (f i) = Order.empiricalDensity (D i) A α := by
    simp only [s, f, Function.update_self]
  have hC_le : C ≤ ∏ j ∈ Finset.univ.erase i, Order.empiricalDensity (D j) (s j) (f j) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ (half_pos (hu j)).le) fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simpa only [s, f, Function.update_of_ne hne] using (hg_dens j).le
  have hmul_le : Order.empiricalDensity (D i) A α * C ≤
      Order.empiricalDensity (D i) A α *
        ∏ j ∈ Finset.univ.erase i, Order.empiricalDensity (D j) (s j) (f j) :=
    mul_le_mul_of_nonneg_left hC_le (Order.empiricalDensity_nonneg _ _ _)
  have hA_lt : Order.empiricalDensity (D i) A α < ε :=
    lt_of_mul_lt_mul_right ((hmul_le.trans_lt (hself ▸ hemp_lt)).trans_eq (mul_comm _ _)) hC.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Order.empiricalDensity_nonneg _ _ _)]
  exact hA_lt

/-- Sharpness counterexample for `PaperLib.UniformSpace.IsStatCauchy.fst_of_prodMk_prod`: on
`ℕ+ × PaperLib.Order.SpineWithLeaves`, the net `(n, β) ↦ ((-1 : ℝ) ^ (n : ℕ), (0 : ℝ))` is
statistically Cauchy, whereas `n ↦ (-1 : ℝ) ^ (n : ℕ)` is not statistically Cauchy in `ℝ`. -/
theorem isStatCauchy_prodMk_pnat_spineWithLeaves_and_not_fst :
    let x : ℕ+ → ℝ := fun n ↦ (-1 : ℝ) ^ (n : ℕ)
    let y : Order.SpineWithLeaves → ℝ := fun _ ↦ 0
    IsStatCauchy (fun p : ℕ+ × Order.SpineWithLeaves ↦ (x p.1, y p.2)) ∧ ¬ IsStatCauchy x := by
  intro x y
  constructor
  · intro W _
    refine ⟨(1, Order.SpineWithLeaves.spine 0), ?_⟩
    have hsub : {p : ℕ+ × Order.SpineWithLeaves |
        ((1 : ℕ+), Order.SpineWithLeaves.spine 0) ≤ p ∧
          ((x p.1, y p.2), (x 1, y (Order.SpineWithLeaves.spine 0))) ∉ W} ⊆
        Set.univ ×ˢ Set.Ici (Order.SpineWithLeaves.spine 0) :=
      fun _ hp ↦ ⟨trivial, hp.1.2⟩
    exact (Order.hasAsymptoticDensity_Ici_zero_spineWithLeaves.univ_prod (D₁ := ℕ+)).mono_zero hsub
  · intro hx
    have hball : {p : ℝ × ℝ | dist p.1 p.2 < 1} ∈ 𝓤 ℝ := Metric.dist_mem_uniformity zero_lt_one
    obtain ⟨γ, hγ⟩ := hx _ hball
    have hfreq : ∃ᶠ n : ℕ+ in _root_.Filter.atTop,
        (1 : ℝ) / 4 < Order.empiricalDensity ℕ+ {α : ℕ+ | γ ≤ α ∧ ¬ dist (x α) (x γ) < 1} n := by
      rw [_root_.Filter.frequently_atTop]
      intro m
      let N : ℕ := 2 * max (m : ℕ) (γ : ℕ) + 10
      let n : ℕ+ := ⟨2 * N, by positivity⟩
      have hmn : m ≤ n := by
        change (m : ℕ) ≤ 2 * N
        omega
      refine ⟨n, hmn, ?_⟩
      let E : Set ℕ+ := {α : ℕ+ | γ ≤ α ∧ ¬ dist (x α) (x γ) < 1}
      let S : Finset ℕ := Finset.Icc ((γ : ℕ) + 1) (2 * N)
      let T : Finset ℕ := S.filter fun k ↦ Odd (k + (γ : ℕ))
      let g : ℕ → ℕ+ := fun k ↦ (k - 1).succPNat
      have hg_val : ∀ k : ℕ, 0 < k → ((g k : ℕ+) : ℕ) = k := by
        intro k hk
        simp only [g, Nat.succPNat_coe]
        omega
      have hsub_img : (T.image g : Set ℕ+) ⊆ E ∩ Set.Iic n := by
        intro α hα
        rw [Finset.mem_coe, Finset.mem_image] at hα
        obtain ⟨k, hkT, rfl⟩ := hα
        rw [Finset.mem_filter, Finset.mem_Icc] at hkT
        rcases hkT with ⟨⟨hk_ge, hk_le⟩, hk_odd⟩
        have hk_pos : 0 < k := by omega
        have hgk : ((g k : ℕ+) : ℕ) = k := hg_val k hk_pos
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change (γ : ℕ) ≤ ((g k : ℕ+) : ℕ)
          omega
        · rw [Real.dist_eq]
          simp only [x, hgk]
          rcases Nat.even_or_odd (γ : ℕ) with hγev | hγod
          · have hkod : Odd k := by
              obtain ⟨r, hr⟩ := hk_odd
              obtain ⟨s, hs⟩ := hγev
              exact ⟨r - s, by omega⟩
            rw [Even.neg_one_pow hγev, Odd.neg_one_pow hkod]
            norm_num
          · have hkev : Even k := by
              obtain ⟨r, hr⟩ := hk_odd
              obtain ⟨s, hs⟩ := hγod
              exact ⟨r - s, by omega⟩
            rw [Odd.neg_one_pow hγod, Even.neg_one_pow hkev]
            norm_num
        · change ((g k : ℕ+) : ℕ) ≤ 2 * N
          omega
      have hinj : ∀ k₁ ∈ T, ∀ k₂ ∈ T, g k₁ = g k₂ → k₁ = k₂ := by
        intro k₁ hk₁ k₂ hk₂ hEq
        rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        have hk₁p : 0 < k₁ := by omega
        have hk₂p : 0 < k₂ := by omega
        have hval := congrArg (fun a : ℕ+ ↦ (a : ℕ)) hEq
        rw [hg_val k₁ hk₁p, hg_val k₂ hk₂p] at hval
        exact hval
      have hT_card : N - ((γ : ℕ) + 1) ≤ T.card := by
        let pick : ℕ → ℕ := fun j ↦
          if Odd (2 * j + (γ : ℕ)) then 2 * j else 2 * j + 1
        have hpick_mem : ∀ j ∈ Finset.Icc ((γ : ℕ) + 1) (N - 1), pick j ∈ T := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          dsimp only [pick]
          split_ifs with hpar
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpar⟩
          · rw [Nat.not_odd_iff_even] at hpar
            obtain ⟨r, hr⟩ := hpar
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨r, by omega⟩⟩
        have hpick_inj : ∀ j₁ ∈ Finset.Icc ((γ : ℕ) + 1) (N - 1),
            ∀ j₂ ∈ Finset.Icc ((γ : ℕ) + 1) (N - 1), pick j₁ = pick j₂ → j₁ = j₂ := by
          intro j₁ _ j₂ _ hEq
          dsimp only [pick] at hEq
          split_ifs at hEq <;> omega
        have hsub_pick := Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
        rw [Nat.card_Icc] at hsub_pick
        omega
      have hcard_ge : N - ((γ : ℕ) + 1) ≤ (E ∩ Set.Iic n).ncard := by
        have h1 : T.card = (T.image g).card := (Finset.card_image_of_injOn hinj).symm
        have h2 : ((T.image g : Set ℕ+)).ncard ≤ (E ∩ Set.Iic n).ncard :=
          Set.ncard_le_ncard hsub_img (Order.HasFiniteIic.finite_inter_Iic E n)
        rw [Set.ncard_coe_finset, ← h1] at h2
        exact hT_card.trans h2
      have hden_eq : (Set.Iic n).ncard = 2 * N := by
        have heq2 : Set.Iic n = ((Finset.Icc (1 : ℕ) (2 * N)).image g : Finset ℕ+) := by
          ext α
          simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc]
          constructor
          · intro hα
            refine ⟨(α : ℕ), ⟨α.pos, hα⟩, ?_⟩
            exact Subtype.ext (hg_val α α.pos)
          · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
            change ((g k : ℕ+) : ℕ) ≤ 2 * N
            rw [hg_val k hk1]
            exact hk2
        rw [heq2, Set.ncard_coe_finset, Finset.card_image_of_injOn]
        · simp [Nat.card_Icc]
        · intro a ha b hb hEq
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
          have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hEq
          rw [hg_val a ha.1, hg_val b hb.1] at hval
          exact hval
      rw [Order.empiricalDensity_def, hden_eq]
      have hmul : 2 * N < 4 * (E ∩ Set.Iic n).ncard := by
        have hN_ineq : 2 * N < 4 * (N - ((γ : ℕ) + 1)) := by omega
        exact lt_of_lt_of_le hN_ineq (Nat.mul_le_mul_left 4 hcard_ge)
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((2 * N : ℕ) : ℝ))]
      have hmulR : ((2 * N : ℕ) : ℝ) < (4 : ℝ) * ((E ∩ Set.Iic n).ncard : ℝ) := by
        exact_mod_cast hmul
      linarith
    have hlim0 : _root_.Filter.Tendsto
        (Order.empiricalDensity ℕ+ {α : ℕ+ | γ ≤ α ∧ ¬ dist (x α) (x γ) < 1})
        _root_.Filter.atTop (𝓝 0) := (Order.hasAsymptoticDensity_iff _ _ 0).mp hγ
    have hev : ∀ᶠ n : ℕ+ in _root_.Filter.atTop,
        Order.empiricalDensity ℕ+ {α : ℕ+ | γ ≤ α ∧ ¬ dist (x α) (x γ) < 1} n < (1 : ℝ) / 4 :=
      hlim0.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n, hgt, hlt⟩ := (hfreq.and_eventually hev).exists
    linarith

/-- Common-directed-set equivalence for binary product statistical Cauchyness. -/
theorem isStatCauchy_prodMk_iff {D X Y : Type*}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]
    [_root_.UniformSpace X] [_root_.UniformSpace Y] (x : D → X) (y : D → Y) :
    IsStatCauchy (fun α ↦ (x α, y α)) ↔ IsStatCauchy x ∧ IsStatCauchy y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact PaperLib.UniformContinuous.isStatCauchy uniformContinuous_fst
        (x := fun α ↦ (x α, y α)) h
    · exact PaperLib.UniformContinuous.isStatCauchy uniformContinuous_snd
        (x := fun α ↦ (x α, y α)) h
  · rintro ⟨hx, hy⟩
    by_cases hstar : ∀ γ : D, 0 < Order.upperAsymptoticDensity D (Set.Ici γ)
    · intro W hW
      rw [uniformity_prod_eq_comap_prod, _root_.Filter.mem_comap] at hW
      obtain ⟨S, hS, hSW⟩ := hW
      rw [_root_.Filter.mem_prod_iff] at hS
      obtain ⟨U, hU, V, hV, hUV⟩ := hS
      obtain ⟨U', hU', hU'sym, hU'comp⟩ := comp_symm_mem_uniformity_sets hU
      obtain ⟨V', hV', hV'sym, hV'comp⟩ := comp_symm_mem_uniformity_sets hV
      obtain ⟨γ₁, hγ₁⟩ := hx U' hU'
      obtain ⟨γ₂, hγ₂⟩ := hy V' hV'
      obtain ⟨γstar, hγstar₁, hγstar₂⟩ := exists_ge_ge γ₁ γ₂
      let E₁ : Set D := {α : D | γ₁ ≤ α ∧ (x α, x γ₁) ∉ U'}
      let E₂ : Set D := {α : D | γ₂ ≤ α ∧ (y α, y γ₂) ∉ V'}
      have hE12 : Order.HasAsymptoticDensity D (E₁ ∪ E₂) 0 := hγ₁.union_zero hγ₂
      have hex : ∃ γ ∈ Set.Ici γstar, γ ∉ E₁ ∪ E₂ := by
        by_contra! hsub
        have hzero : Order.HasAsymptoticDensity D (Set.Ici γstar) 0 := hE12.mono_zero hsub
        have hpos : 0 < Order.upperAsymptoticDensity D (Set.Ici γstar) := hstar γstar
        have hzero_up : Order.upperAsymptoticDensity D (Set.Ici γstar) = 0 :=
          ((Order.hasAsymptoticDensity_iff_lower_eq_upper (Set.Ici γstar) 0).mp hzero).2
        linarith
      obtain ⟨γ, hγstar, hγnot⟩ := hex
      have hγ₁_mem : (x γ, x γ₁) ∈ U' := by
        by_contra hnot
        exact hγnot (Or.inl ⟨hγstar₁.trans hγstar, hnot⟩)
      have hγ₂_mem : (y γ, y γ₂) ∈ V' := by
        by_contra hnot
        exact hγnot (Or.inr ⟨hγstar₂.trans hγstar, hnot⟩)
      refine ⟨γ, hE12.mono_zero fun α hα ↦ ?_⟩
      by_contra hαnot
      have hα₁ : (x α, x γ₁) ∈ U' := by
        by_contra hnot
        exact hαnot (Or.inl ⟨(hγstar₁.trans hγstar).trans hα.1, hnot⟩)
      have hα₂ : (y α, y γ₂) ∈ V' := by
        by_contra hnot
        exact hαnot (Or.inr ⟨(hγstar₂.trans hγstar).trans hα.1, hnot⟩)
      have hUα : (x α, x γ) ∈ U :=
        hU'comp (SetRel.prodMk_mem_comp hα₁ (hU'sym.symm _ _ hγ₁_mem))
      have hVα : (y α, y γ) ∈ V :=
        hV'comp (SetRel.prodMk_mem_comp hα₂ (hV'sym.symm _ _ hγ₂_mem))
      exact hα.2 (hSW (hUV ⟨hUα, hVα⟩))
    · push Not at hstar
      obtain ⟨γ₁, hγ₁⟩ := hstar
      have hzero := hasAsymptoticDensity_Ici_zero_of_not_pos_upper hγ₁
      intro W _
      exact ⟨γ₁, hzero.mono_zero fun α hα ↦ hα.1⟩

/-- Common-directed-set equivalence for finite dependent product statistical Cauchyness. -/
theorem isStatCauchy_pi_iff {ι D : Type*} [Finite ι]
    [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]
    {X : ι → Type*} [∀ i, _root_.UniformSpace (X i)] (x : ∀ i, D → X i) :
    IsStatCauchy (fun α i ↦ x i α) ↔ ∀ i, IsStatCauchy (x i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro h i
    exact PaperLib.UniformContinuous.isStatCauchy (Pi.uniformContinuous_proj X i)
      (x := fun α j ↦ x j α) h
  · intro hx
    by_cases hstar : ∀ γ : D, 0 < Order.upperAsymptoticDensity D (Set.Ici γ)
    · intro W hW
      rw [Pi.uniformity, _root_.Filter.mem_iInf_of_finite] at hW
      obtain ⟨t, ht, hWt⟩ := hW
      choose V hV hVt using fun i ↦ _root_.Filter.mem_comap.mp (ht i)
      choose V' hV'mem hV'sym hV'comp using fun i ↦ comp_symm_mem_uniformity_sets (hV i)
      have hxi : ∀ i : ι, ∃ γi : D,
          Order.HasAsymptoticDensity D {α : D | γi ≤ α ∧ (x i α, x i γi) ∉ V' i} 0 :=
        fun i ↦ hx i (V' i) (hV'mem i)
      choose γi hγi using hxi
      have hdir : ∀ s : Finset ι, ∃ γs : D, ∀ i ∈ s, γi i ≤ γs := by
        intro s
        induction s using Finset.induction with
        | empty => exact ⟨Classical.arbitrary D, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
        | @insert a t' _ ih =>
          obtain ⟨γt, hγt⟩ := ih
          obtain ⟨γu, h1, h2⟩ := exists_ge_ge (γi a) γt
          refine ⟨γu, fun j hj ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjt
          · exact h1
          · exact (hγt j hjt).trans h2
      obtain ⟨γstar, hγstar⟩ := hdir Finset.univ
      let E : ι → Set D := fun i ↦ {α : D | γi i ≤ α ∧ (x i α, x i (γi i)) ∉ V' i}
      have hEU : Order.HasAsymptoticDensity D (⋃ i ∈ (Finset.univ : Finset ι), E i) 0 :=
        Order.HasAsymptoticDensity.biUnion_zero Finset.univ fun i _ ↦ hγi i
      have hex : ∃ γ ∈ Set.Ici γstar, γ ∉ ⋃ i ∈ (Finset.univ : Finset ι), E i := by
        by_contra! hsub
        have hzero : Order.HasAsymptoticDensity D (Set.Ici γstar) 0 := hEU.mono_zero hsub
        have hpos : 0 < Order.upperAsymptoticDensity D (Set.Ici γstar) := hstar γstar
        have hzero_up : Order.upperAsymptoticDensity D (Set.Ici γstar) = 0 :=
          ((Order.hasAsymptoticDensity_iff_lower_eq_upper (Set.Ici γstar) 0).mp hzero).2
        linarith
      obtain ⟨γ, hγ_ge, hγ_not⟩ := hex
      refine ⟨γ, hEU.mono_zero fun α hα ↦ ?_⟩
      by_contra hα_not
      apply hα.2
      rw [hWt]
      rw [Set.mem_iInter]
      intro i
      apply hVt i
      have hγi_le_γ : γi i ≤ γ := (hγstar i (Finset.mem_univ i)).trans hγ_ge
      have hγ_V' : (x i γ, x i (γi i)) ∈ V' i := by
        by_contra hnot
        exact hγ_not (Set.mem_biUnion (Finset.mem_univ i) ⟨hγi_le_γ, hnot⟩)
      have hα_V' : (x i α, x i (γi i)) ∈ V' i := by
        by_contra hnot
        exact hα_not (Set.mem_biUnion (Finset.mem_univ i) ⟨hγi_le_γ.trans hα.1, hnot⟩)
      exact hV'comp i (SetRel.prodMk_mem_comp hα_V' ((hV'sym i).symm _ _ hγ_V'))
    · push Not at hstar
      obtain ⟨γ₁, hγ₁⟩ := hstar
      have hzero := hasAsymptoticDensity_Ici_zero_of_not_pos_upper hγ₁
      intro W _
      exact ⟨γ₁, hzero.mono_zero fun α hα ↦ hα.1⟩

end UniformSpace

end UniformAndProducts

/-! ### Topological additive group characterizations and TVS algebraic closure -/

section TopologicalAddGroupAndTVS

namespace UniformSpace

/-- Neighborhood-of-zero characterization of statistical Cauchyness in a uniform additive
group. -/
theorem isStatCauchy_iff_nhds_zero {D G : Type*} [Preorder D] [HasFiniteIic D]
    [AddGroup G] [_root_.UniformSpace G] [IsUniformAddGroup G] (x : D → G) :
    IsStatCauchy x ↔
      ∀ U ∈ 𝓝 (0 : G),
        ∃ γ : D, Order.HasAsymptoticDensity D {α : D | γ ≤ α ∧ x α - x γ ∉ U} 0 := by
  have hbasis := (𝓝 (0 : G)).basis_sets.uniformity_of_nhds_zero_swapped
  constructor
  · intro hx U hU
    obtain ⟨γ, hγ⟩ := hx {p : G × G | p.1 - p.2 ∈ U} (hbasis.mem_of_mem hU)
    exact ⟨γ, hγ⟩
  · intro hx W hW
    obtain ⟨U, hU, hUW⟩ := hbasis.mem_iff.mp hW
    obtain ⟨γ, hγ⟩ := hx U hU
    exact ⟨γ, hγ.mono_zero fun α ⟨hγα, hnot⟩ ↦ ⟨hγα, fun hmem ↦ hnot (hUW hmem)⟩⟩

open scoped Pointwise in
/-- Neighborhood-of-zero characterization of statistical Cauchyness in a topological additive
group equipped with its canonical right uniformity `IsTopologicalAddGroup.rightUniformSpace`. -/
theorem isStatCauchy_iff_nhds_zero_of_isTopologicalAddGroup {D G : Type*}
    [Preorder D] [HasFiniteIic D] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (x : D → G) :
    @IsStatCauchy D G _ _ (IsTopologicalAddGroup.rightUniformSpace G) x ↔
      ∀ U ∈ 𝓝 (0 : G),
        ∃ γ : D, Order.HasAsymptoticDensity D {α : D | γ ≤ α ∧ x α + -x γ ∉ U} 0 := by
  let _u : _root_.UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  rw [isStatCauchy_iff]
  have hUeq : 𝓤 G = _root_.Filter.comap (fun p : G × G ↦ p.2 + -p.1) (𝓝 0) :=
    uniformity_eq_comap_nhds_zero' G
  constructor
  · intro hx U hU
    have hV : {p : G × G | p.1 + -p.2 ∈ U} ∈ 𝓤 G := by
      have hnegU : -U ∈ 𝓝 (0 : G) := neg_mem_nhds_zero G hU
      rw [hUeq, _root_.Filter.mem_comap]
      refine ⟨-U, hnegU, ?_⟩
      rintro ⟨a, b⟩ hab
      change -(b + -a) ∈ U at hab
      change a + -b ∈ U
      simpa only [neg_add_rev, neg_neg] using hab
    obtain ⟨γ, hγ⟩ := hx _ hV
    exact ⟨γ, hγ⟩
  · intro hx W hW
    rw [hUeq, _root_.Filter.mem_comap] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    obtain ⟨γ, hγ⟩ := hx (-V) (neg_mem_nhds_zero G hV)
    refine ⟨γ, hγ.mono_zero fun α ⟨hγα, hnot⟩ ↦ ⟨hγα, fun hmem ↦ hnot ?_⟩⟩
    apply hVW
    change x γ + -x α ∈ V
    have hneg : -(x α + -x γ) ∈ V := by rwa [← Set.mem_neg]
    simpa only [neg_add_rev, neg_neg] using hneg

/-- Product-net addition preserves statistical Cauchyness in a uniform additive group. -/
theorem IsStatCauchy.add_prod {D₁ D₂ G : Type*}
    [Preorder D₁] [HasFiniteIic D₁] [Preorder D₂] [HasFiniteIic D₂]
    [AddCommGroup G] [_root_.UniformSpace G] [IsUniformAddGroup G]
    {x : D₁ → G} {y : D₂ → G} (hx : IsStatCauchy x) (hy : IsStatCauchy y) :
    IsStatCauchy (fun p : D₁ × D₂ ↦ x p.1 + y p.2) :=
  PaperLib.UniformContinuous.isStatCauchy (uniformContinuous_add (α := G))
    (x := fun p : D₁ × D₂ ↦ (x p.1, y p.2)) (hx.prodMk_prod hy)

/-- Common-index addition preserves statistical Cauchyness in a uniform additive group. -/
theorem IsStatCauchy.add {D G : Type*}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]
    [AddCommGroup G] [_root_.UniformSpace G] [IsUniformAddGroup G]
    {x y : D → G} (hx : IsStatCauchy x) (hy : IsStatCauchy y) :
    IsStatCauchy (fun α ↦ x α + y α) :=
  PaperLib.UniformContinuous.isStatCauchy (uniformContinuous_add (α := G))
    (x := fun α ↦ (x α, y α)) ((isStatCauchy_prodMk_iff x y).mpr ⟨hx, hy⟩)

/-- Negation preserves statistical Cauchyness in a uniform additive group. -/
theorem IsStatCauchy.neg {D G : Type*} [Preorder D] [HasFiniteIic D]
    [AddGroup G] [_root_.UniformSpace G] [IsUniformAddGroup G]
    {x : D → G} (hx : IsStatCauchy x) : IsStatCauchy (fun α ↦ -x α) :=
  PaperLib.UniformContinuous.isStatCauchy (uniformContinuous_neg (α := G)) (x := x) hx

/-- Common-index subtraction preserves statistical Cauchyness in a uniform additive group. -/
theorem IsStatCauchy.sub {D G : Type*}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] [HasFiniteIic D]
    [AddCommGroup G] [_root_.UniformSpace G] [IsUniformAddGroup G]
    {x y : D → G} (hx : IsStatCauchy x) (hy : IsStatCauchy y) :
    IsStatCauchy (fun α ↦ x α - y α) :=
  PaperLib.UniformContinuous.isStatCauchy (uniformContinuous_sub (α := G))
    (x := fun α ↦ (x α, y α)) ((isStatCauchy_prodMk_iff x y).mpr ⟨hx, hy⟩)

/-- Scaling a fixed vector by a statistically Cauchy net of scalars is statistically Cauchy. -/
theorem IsStatCauchy.smul_const {D R M : Type*} [Preorder D] [HasFiniteIic D]
    [Ring R] [_root_.UniformSpace R] [IsUniformAddGroup R]
    [AddCommGroup M] [Module R M] [_root_.UniformSpace M] [IsUniformAddGroup M]
    [ContinuousSMul R M] {a : D → R} (ha : IsStatCauchy a) (x : M) :
    IsStatCauchy (fun α ↦ a α • x) := by
  have hf : Continuous (fun c : R ↦ c • x) := continuous_id.smul continuous_const
  let fhom : R →+ M :=
    { toFun := fun c ↦ c • x
      map_zero' := zero_smul R x
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ x }
  have huc : _root_.UniformContinuous fhom := uniformContinuous_addMonoidHom_of_continuous hf
  exact PaperLib.UniformContinuous.isStatCauchy huc (x := a) ha

/-- Scaling a statistically Cauchy net by a fixed scalar is statistically Cauchy. -/
theorem IsStatCauchy.const_smul {D R M : Type*} [Preorder D] [HasFiniteIic D]
    [AddCommGroup M] [DistribSMul R M] [_root_.UniformSpace M] [IsUniformAddGroup M]
    [ContinuousConstSMul R M] (c : R) {x : D → M} (hx : IsStatCauchy x) :
    IsStatCauchy (fun α ↦ c • x α) := by
  have _uc : UniformContinuousConstSMul R M :=
    uniformContinuousConstSMul_of_continuousConstSMul R M
  exact PaperLib.UniformContinuous.isStatCauchy (uniformContinuous_const_smul c) (x := x) hx

end UniformSpace

end TopologicalAddGroupAndTVS

end PaperLib

