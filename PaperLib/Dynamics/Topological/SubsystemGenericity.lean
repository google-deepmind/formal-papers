module

public import PaperLib.Dynamics.Topological.SubsystemSpace
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Regular

/-!
# Topological Genericity ($G_\delta$) and Expansive Entropy Semicontinuity on Subsystem Spaces

This module establishes the topological descriptive ($G_\delta$) and entropy semicontinuity
theorems on the hyperspace `Dynamics.SubsystemSpace f` of compact invariant subsystems of a
self-homeomorphism $f : X \simeq_t X$:

1. **Clopen partitions of compact metric totally disconnected spaces**:
   `Dynamics.exists_clopen_partition_diam_lt` partitions any compact metric totally disconnected
   space into finitely many pairwise-disjoint clopen subsets of diameter strictly less than `ε`.
2. **Topological $G_\delta$ loci in `SubsystemSpace f`**:
   `Dynamics.isGδ_infiniteSubsystems`, `Dynamics.isGδ_transitiveSubsystems`,
   `Dynamics.isGδ_infiniteTransitiveSubsystems`, `Dynamics.isGδ_totallyTransitiveSubsystems`,
   `Dynamics.isGδ_infiniteTotallyTransitiveSubsystems`, `Dynamics.isGδ_minimalSubsystems`, and
   `Dynamics.isGδ_totallyDisconnectedSubsystems`.
3. **Upper semicontinuity of topological entropy for two-sided expansive homeomorphisms**:
   equality `Dynamics.coverEntropy_restrictHomeomorph_univ`, upper semicontinuity
   `Dynamics.upperSemicontinuous_coverEntropy_of_isTwoSidedExpansive`, and the zero-entropy
   $G_\delta$ corollary `Dynamics.isGδ_zeroEntropySubsystems_of_isTwoSidedExpansive`.

## Main declarations

- `Dynamics.exists_clopen_partition_diam_lt`: finite pairwise-disjoint clopen partition of a
  compact metric totally disconnected space into sets of diameter `< ε`.
- `Dynamics.isGδ_infiniteSubsystems`, `Dynamics.isGδ_transitiveSubsystems`,
  `Dynamics.isGδ_infiniteTransitiveSubsystems`, `Dynamics.isGδ_totallyTransitiveSubsystems`,
  `Dynamics.isGδ_infiniteTotallyTransitiveSubsystems`, `Dynamics.isGδ_minimalSubsystems`,
  `Dynamics.isGδ_totallyDisconnectedSubsystems`.
- `Dynamics.coverEntropy_restrictHomeomorph_univ`,
  `Dynamics.upperSemicontinuous_coverEntropy_of_isTwoSidedExpansive`,
  `Dynamics.isGδ_zeroEntropySubsystems_of_isTwoSidedExpansive`.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter TopologicalSpace
open scoped Topology ENNReal

/-! ### 1. Clopen partitions of compact metric totally disconnected spaces -/

section ClopenPartition

/-- Every compact metric totally disconnected space admits a finite pairwise-disjoint clopen
partition whose parts all have pairwise distances strictly less than `ε` (for any `ε > 0`). -/
theorem exists_clopen_partition_diam_lt {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y] {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (C : Fin k → Set Y),
      (∀ i, IsClopen (C i)) ∧ (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
        (⋃ i, C i = Set.univ) ∧ (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y < ε) := by
  classical
  have hclopen_ball : ∀ y : Y, ∃ U : Set Y, IsClopen U ∧ y ∈ U ∧ U ⊆ Metric.ball y (ε / 2) := by
    intro y
    have hcomp : connectedComponent y = {y} := connectedComponent_eq_singleton y
    have hiInter : ⋂ (U : {U : Set Y // IsClopen U ∧ y ∈ U}), (U : Set Y) = {y} := by
      rw [← hcomp, connectedComponent_eq_iInter_isClopen y]
    have hdisj : Disjoint (Metric.ball y (ε / 2))ᶜ
        (⋂ (U : {U : Set Y // IsClopen U ∧ y ∈ U}), (U : Set Y)) := by
      rw [hiInter, Set.disjoint_singleton_right, mem_compl_iff, not_not]
      exact Metric.mem_ball_self (half_pos hε)
    have hK : IsCompact ((Metric.ball y (ε / 2))ᶜ) := Metric.isOpen_ball.isClosed_compl.isCompact
    obtain ⟨t, ht⟩ := hK.elim_finite_subfamily_closed
      (fun U : {U : Set Y // IsClopen U ∧ y ∈ U} ↦ (U : Set Y))
      (fun U ↦ U.property.1.isClosed) hdisj
    refine ⟨⋂ U ∈ t, (U : Set Y),
      isClopen_biInter_finset fun U _ ↦ U.property.1,
      mem_iInter₂.mpr fun U _ ↦ U.property.2, fun z hz ↦ ?_⟩
    by_contra hz'
    exact ht.le_bot ⟨hz', hz⟩
  choose U hU_clopen hU_mem hU_sub using hclopen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun y ↦ (hU_clopen y).isOpen)
    fun y _ ↦ mem_iUnion.mpr ⟨y, hU_mem y⟩
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let V : Fin s.card → Set Y := fun i ↦ U (e i).val
  let C : Fin s.card → Set Y := fun i ↦ V i \ ⋃ (j : Fin s.card) (_ : j < i), V j
  refine ⟨s.card, C, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i x hx y hy ↦ ?_⟩
  · have hcl_uni : IsClopen (⋃ (j : Fin s.card) (_ : j < i), V j) := by
      have heq : (⋃ (j : Fin s.card) (_ : j < i), V j) =
          ⋃ j ∈ (Finset.univ.filter fun j : Fin s.card ↦ j < i), V j := by
        ext z; simp
      rw [heq]
      exact isClopen_biUnion_finset fun j _ ↦ hU_clopen (e j).val
    exact (hU_clopen (e i).val).diff hcl_uni
  · dsimp only
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hzj.2 (mem_iUnion₂.mpr ⟨i, hlt, hzi.1⟩)
    · exact hzi.2 (mem_iUnion₂.mpr ⟨j, hgt, hzj.1⟩)
  · refine eq_univ_iff_forall.mpr fun z ↦ ?_
    let S : Finset (Fin s.card) := Finset.univ.filter fun i ↦ z ∈ V i
    have hSne : S.Nonempty := by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hs (mem_univ z))
      exact ⟨e.symm ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [V] using hzy⟩⟩
    let i₀ : Fin s.card := S.min' hSne
    have hi₀_mem : z ∈ V i₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    refine mem_iUnion.mpr ⟨i₀, hi₀_mem, ?_⟩
    intro hlt
    obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.mp hlt
    have hle : i₀ ≤ j := S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩)
    exact (not_lt_of_ge hle) hji
  · have hx' : dist x (e i).val < ε / 2 := Metric.mem_ball.mp (hU_sub (e i).val hx.1)
    have hy' : dist y (e i).val < ε / 2 := Metric.mem_ball.mp (hU_sub (e i).val hy.1)
    linarith [dist_triangle_right x y (e i).val]

end ClopenPartition

/-! ### 2. Topological $G_\delta$ loci in `SubsystemSpace f` -/

section TopologicalGDelta

private lemma isOpen_setOf_exists_fin_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X ≃ₜ X) (n : ℕ) :
    IsOpen {Y : SubsystemSpace f | ∃ g : Fin n → X, Injective g ∧ ∀ i, g i ∈ Y} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  rintro Y ⟨g, hg_inj, hg_mem⟩
  have haux : ∀ i j : Fin n, i ≠ j →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ g i ∈ U ∧ g j ∈ V ∧ Disjoint U V :=
    fun i j hij ↦ t2_separation (hg_inj.ne hij)
  let U : Fin n → Set X := fun i ↦
    ⋂ (j : Fin n), if h : i = j then univ else
      if _ : i < j then (haux i j h).choose
      else (haux j i (Ne.symm h)).choose_spec.choose
  have hUo : ∀ i, IsOpen (U i) := fun i ↦ isOpen_iInter_of_finite fun j ↦ by
    split_ifs with h hlt
    · exact isOpen_univ
    · exact (haux i j h).choose_spec.choose_spec.1
    · exact (haux j i (Ne.symm h)).choose_spec.choose_spec.2.1
  have hgU : ∀ i, g i ∈ U i := fun i ↦ mem_iInter.mpr fun j ↦ by
    split_ifs with h hlt
    · trivial
    · exact (haux i j h).choose_spec.choose_spec.2.2.1
    · exact (haux j i (Ne.symm h)).choose_spec.choose_spec.2.2.2.1
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := fun i j hij ↦ by
    dsimp only
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : U i ⊆ (haux i j hij).choose := by
        refine (iInter_subset _ j).trans ?_
        simp [hij, hlt]
      have h2 : U j ⊆ (haux i j hij).choose_spec.choose := by
        refine (iInter_subset _ i).trans ?_
        have hji : j ≠ i := Ne.symm hij
        have hnot : ¬ j < i := not_lt_of_gt hlt
        simp [hji, hnot]
      exact (haux i j hij).choose_spec.choose_spec.2.2.2.2.mono h1 h2
    · have hji : j ≠ i := Ne.symm hij
      have h1 : U j ⊆ (haux j i hji).choose := by
        refine (iInter_subset _ i).trans ?_
        simp [hji, hgt]
      have h2 : U i ⊆ (haux j i hji).choose_spec.choose := by
        refine (iInter_subset _ j).trans ?_
        have hnot : ¬ i < j := not_lt_of_gt hgt
        simp [hij, hnot]
      exact (haux j i hji).choose_spec.choose_spec.2.2.2.2.symm.mono h2 h1
  refine ⟨⋂ i : Fin n, {Z : SubsystemSpace f | ((Z : Set X) ∩ U i).Nonempty}, ?_,
    isOpen_iInter_of_finite fun i ↦ SubsystemSpace.isOpen_inter_nonempty_of_isOpen (hUo i),
    mem_iInter.mpr fun i ↦ ⟨g i, hg_mem i, hgU i⟩⟩
  intro Z hZ
  have hex : ∀ i : Fin n, ∃ z : X, z ∈ Z ∧ z ∈ U i := fun i ↦ mem_iInter.mp hZ i
  choose z hzZ hzU using hex
  refine ⟨z, fun i j hij ↦ ?_, hzZ⟩
  by_contra hne
  exact (hU_disj hne).le_bot ⟨hzU i, hij ▸ hzU j⟩

/-- On any Hausdorff space `X`, the locus `infiniteSubsystems f` of infinite subsystems is a
$G_\delta$ set in `SubsystemSpace f`. -/
theorem isGδ_infiniteSubsystems {X : Type*} [TopologicalSpace X] [T2Space X] (f : X ≃ₜ X) :
    IsGδ (infiniteSubsystems f) := by
  have heq : infiniteSubsystems f =
      ⋂ n : ℕ, {Y : SubsystemSpace f | ∃ g : Fin n → X, Injective g ∧ ∀ i, g i ∈ Y} := by
    ext Y
    simp only [mem_infiniteSubsystems_iff, mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hinf n
      obtain ⟨s, hsY, hscard⟩ := hinf.exists_subset_card_eq n
      let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simpa using hscard)).symm
      exact ⟨fun i ↦ (e i).val, fun i j h ↦ e.injective (Subtype.ext h), fun i ↦ hsY (e i).property⟩
    · intro h hfin
      obtain ⟨g, hg_inj, hg_mem⟩ := h (hfin.toFinset.card + 1)
      have hcard : Fintype.card (Fin (hfin.toFinset.card + 1)) ≤ Fintype.card hfin.toFinset :=
        Fintype.card_le_of_injective (fun i ↦ ⟨g i, hfin.mem_toFinset.mpr (hg_mem i)⟩)
          fun i j hij ↦ hg_inj (congrArg Subtype.val hij)
      simp only [Fintype.card_fin, Fintype.card_coe] at hcard
      omega
  rw [heq]
  exact .iInter fun n ↦ (isOpen_setOf_exists_fin_injective f n).isGδ

/-- On a second-countable metric space `X` (in particular, any compact metric space), the locus
`transitiveSubsystems f` of topologically transitive subsystems is a $G_\delta$ set in
`SubsystemSpace f`. -/
theorem isGδ_transitiveSubsystems {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    (f : X ≃ₜ X) : IsGδ (transitiveSubsystems f) := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  have heq : transitiveSubsystems f =
      ⋂ U ∈ B, ⋂ V ∈ B,
        ({Y : SubsystemSpace f | ¬ ((Y : Set X) ∩ U).Nonempty} ∪
          {Y : SubsystemSpace f | ¬ ((Y : Set X) ∩ V).Nonempty}) ∪
          ⋃ n : ℕ, {Y : SubsystemSpace f | ((Y : Set X) ∩ (U ∩ (⇑f)^[n] ⁻¹' V)).Nonempty} := by
    ext Y
    simp only [mem_transitiveSubsystems_iff, mem_iInter, mem_union, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro htr U hUB V hVB
      by_cases hYU : ((Y : Set X) ∩ U).Nonempty
      · by_cases hYV : ((Y : Set X) ∩ V).Nonempty
        · right
          let U' : Set Y := Subtype.val ⁻¹' U
          let V' : Set Y := Subtype.val ⁻¹' V
          have hU'o : IsOpen U' := (hB_basis.isOpen hUB).preimage continuous_subtypeVal
          have hV'o : IsOpen V' := (hB_basis.isOpen hVB).preimage continuous_subtypeVal
          rcases hYU with ⟨u, huY, huU⟩
          rcases hYV with ⟨v, hvY, hvV⟩
          obtain ⟨n, y₂, ⟨y₁, hy₁U, hy_eq⟩, hy₂V⟩ :=
            htr U' V' hU'o ⟨⟨u, huY⟩, huU⟩ hV'o ⟨⟨v, hvY⟩, hvV⟩
          refine ⟨n, y₁.val, y₁.property, hy₁U, ?_⟩
          have hval : (⇑f)^[n] y₁.val = y₂.val := by
            rw [← Y.coe_restrictHomeomorph_iterate n y₁, hy_eq]
          rwa [mem_preimage, hval]
        · exact Or.inl (Or.inr hYV)
      · exact Or.inl (Or.inl hYU)
    · intro h U' V' hU' ⟨u, huU'⟩ hV' ⟨v, hvV'⟩
      obtain ⟨U₀, hU₀, rfl⟩ := isOpen_induced_iff.mp hU'
      obtain ⟨V₀, hV₀, rfl⟩ := isOpen_induced_iff.mp hV'
      obtain ⟨U, hUB, huU, hUU₀⟩ := hB_basis.isOpen_iff.mp hU₀ u.val huU'
      obtain ⟨V, hVB, hvV, hVV₀⟩ := hB_basis.isOpen_iff.mp hV₀ v.val hvV'
      rcases h U hUB V hVB with (hnoU | hnoV) | ⟨n, y, hyY, hyU, hfyV⟩
      · exact absurd ⟨u.val, u.property, huU⟩ hnoU
      · exact absurd ⟨v.val, v.property, hvV⟩ hnoV
      · refine ⟨n, (⇑Y.restrictHomeomorph)^[n] ⟨y, hyY⟩, ⟨⟨y, hyY⟩, hUU₀ hyU, rfl⟩, ?_⟩
        change (((⇑Y.restrictHomeomorph)^[n] ⟨y, hyY⟩ : Y) : X) ∈ V₀
        rw [Y.coe_restrictHomeomorph_iterate]
        exact hVV₀ hfyV
  rw [heq]
  refine .biInter hB_count fun U hUB ↦ .biInter hB_count fun V hVB ↦ ?_
  have hclU : IsClosed {Y : SubsystemSpace f | ¬ ((Y : Set X) ∩ U).Nonempty} :=
    (SubsystemSpace.isOpen_inter_nonempty_of_isOpen (hB_basis.isOpen hUB)).isClosed_compl
  have hclV : IsClosed {Y : SubsystemSpace f | ¬ ((Y : Set X) ∩ V).Nonempty} :=
    (SubsystemSpace.isOpen_inter_nonempty_of_isOpen (hB_basis.isOpen hVB)).isClosed_compl
  have hopenW : IsOpen
      (⋃ n : ℕ, {Y : SubsystemSpace f | ((Y : Set X) ∩ (U ∩ (⇑f)^[n] ⁻¹' V)).Nonempty}) :=
    isOpen_iUnion fun n ↦ SubsystemSpace.isOpen_inter_nonempty_of_isOpen
      ((hB_basis.isOpen hUB).inter ((hB_basis.isOpen hVB).preimage (f.continuous.iterate n)))
  exact (hclU.union hclV).isGδ.union hopenW.isGδ

/-- On a second-countable metric space `X`, the locus `infiniteTransitiveSubsystems f` is a
$G_\delta$ set in `SubsystemSpace f`. -/
theorem isGδ_infiniteTransitiveSubsystems {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    (f : X ≃ₜ X) : IsGδ (infiniteTransitiveSubsystems f) :=
  (isGδ_transitiveSubsystems f).inter (isGδ_infiniteSubsystems f)

private lemma isTopologicallyTransitive_of_homeomorph_semiconj {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Y} {h : Z → Z} (e : Y ≃ₜ Z) (hsemi : Semiconj e g h)
    (hg : IsTopologicallyTransitive g) : IsTopologicallyTransitive h := by
  intro U V hU hUne hV hVne
  obtain ⟨n, y₂, ⟨y₁, hy₁U, hy_eq⟩, hy₂V⟩ := hg (e ⁻¹' U) (e ⁻¹' V) (hU.preimage e.continuous)
    (by rcases hUne with ⟨z, hz⟩; exact ⟨e.symm z, by simpa using hz⟩)
    (hV.preimage e.continuous)
    (by rcases hVne with ⟨z, hz⟩; exact ⟨e.symm z, by simpa using hz⟩)
  refine ⟨n, e y₂, ⟨e y₁, hy₁U, ?_⟩, hy₂V⟩
  rw [← (hsemi.iterate_right n).eq y₁, hy_eq]

/-- On a second-countable metric space `X`, the locus `totallyTransitiveSubsystems f` is a
$G_\delta$ set in `SubsystemSpace f`. -/
theorem isGδ_totallyTransitiveSubsystems {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    (f : X ≃ₜ X) : IsGδ (totallyTransitiveSubsystems f) := by
  have heq : totallyTransitiveSubsystems f =
      ⋂ k : ℕ, SubsystemSpace.iteratePow (f := f) (k + 1) ⁻¹'
        transitiveSubsystems (f ^ (k + 1)) := by
    ext Y
    simp only [mem_totallyTransitiveSubsystems_iff, isTotallyTransitive_iff, mem_iInter,
      mem_preimage, mem_transitiveSubsystems_iff]
    have hcongr : ∀ m : ℕ,
        IsTopologicallyTransitive ((⇑Y.restrictHomeomorph)^[m]) ↔
          IsTopologicallyTransitive (⇑(Y.iteratePow m).restrictHomeomorph) := fun m ↦ by
      let e : Y ≃ₜ Y.iteratePow m :=
        { toFun := fun y ↦ ⟨y.val, y.property⟩
          invFun := fun y ↦ ⟨y.val, y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := continuous_subtypeVal.subtype_mk _
          continuous_invFun := continuous_subtypeVal.subtype_mk _ }
      have hsemi : Semiconj e ((⇑Y.restrictHomeomorph)^[m])
          (⇑(Y.iteratePow m).restrictHomeomorph) := fun y ↦ Subtype.ext <| by
        change (((⇑Y.restrictHomeomorph)^[m] y : Y) : X) =
          (((Y.iteratePow m).restrictHomeomorph ⟨y.val, y.property⟩ : Y.iteratePow m) : X)
        rw [Y.coe_restrictHomeomorph_iterate, SubsystemSpace.coe_restrictHomeomorph,
          homeomorph_pow_eq_iterate]
      have hsemi' : Semiconj e.symm (⇑(Y.iteratePow m).restrictHomeomorph)
          ((⇑Y.restrictHomeomorph)^[m]) := fun z ↦ e.injective <| by
        rw [e.apply_symm_apply, hsemi.eq (e.symm z), e.apply_symm_apply]
      exact ⟨isTopologicallyTransitive_of_homeomorph_semiconj e hsemi,
        isTopologicallyTransitive_of_homeomorph_semiconj e.symm hsemi'⟩
    constructor
    · intro h k
      exact (hcongr (k + 1)).mp (h (k + 1) (Nat.succ_pos k))
    · intro h n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (hcongr (k + 1)).mpr (h k)
  rw [heq]
  exact .iInter fun k ↦ (isGδ_transitiveSubsystems (f ^ (k + 1))).preimage
    (SubsystemSpace.continuous_iteratePow (k + 1))

/-- On a second-countable metric space `X`, the locus `infiniteTotallyTransitiveSubsystems f` is a
$G_\delta$ set in `SubsystemSpace f`. -/
theorem isGδ_infiniteTotallyTransitiveSubsystems {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] (f : X ≃ₜ X) : IsGδ (infiniteTotallyTransitiveSubsystems f) :=
  (isGδ_totallyTransitiveSubsystems f).inter (isGδ_infiniteSubsystems f)

/-- On a compact metric space `X`, the locus `minimalSubsystems f` is a $G_\delta$ set in
`SubsystemSpace f`. -/
theorem isGδ_minimalSubsystems {X : Type*} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) :
    IsGδ (minimalSubsystems f) := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  have heq : minimalSubsystems f =
      ⋂ U ∈ B,
        {Y : SubsystemSpace f | ¬ ((Y : Set X) ∩ U).Nonempty} ∪
          ⋃ N : ℕ, {Y : SubsystemSpace f | (Y : Set X) ⊆ ⋃ k ∈ Finset.range (N + 1),
            (⇑f)^[k] ⁻¹' U} := by
    ext Y
    simp only [mem_minimalSubsystems_iff, mem_iInter, mem_union, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hmin U hUB
      by_cases hYU : ((Y : Set X) ∩ U).Nonempty
      · right
        have hcov : (Y : Set X) ⊆ ⋃ k : ℕ, (⇑f)^[k] ⁻¹' U := fun y hyY ↦ by
          have horb := hmin.closure_orbit_eq f.continuous hyY
          rcases hYU with ⟨z, hzY, hzU⟩
          have hzcl : z ∈ closure (Set.range fun k : ℕ ↦ (⇑f)^[k] y) := horb.symm ▸ hzY
          obtain ⟨_, hkU, ⟨k, rfl⟩⟩ := mem_closure_iff.mp hzcl U (hB_basis.isOpen hUB) hzU
          exact mem_iUnion.mpr ⟨k, hkU⟩
        obtain ⟨t, ht⟩ := Y.isCompact.elim_finite_subcover (fun k : ℕ ↦ (⇑f)^[k] ⁻¹' U)
          (fun k ↦ (hB_basis.isOpen hUB).preimage (f.continuous.iterate k)) hcov
        refine ⟨t.sup id, ht.trans fun x hx ↦ ?_⟩
        obtain ⟨k, hkt, hxk⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) hkt)), hxk⟩
      · exact Or.inl hYU
    · intro h
      rw [isMinimalSubset_iff_forall_closure_orbit_eq f.continuous]
      refine ⟨Y.nonempty, Y.isClosed, Y.mapsTo, fun y hyY ↦ Subset.antisymm ?_ fun z hzY ↦ ?_⟩
      · refine closure_minimal ?_ Y.isClosed
        rintro _ ⟨k, rfl⟩
        exact Y.mapsTo.iterate k hyY
      · refine mem_closure_iff.mpr fun W hW hzW ↦ ?_
        obtain ⟨U, hUB, hzU, hUW⟩ := hB_basis.isOpen_iff.mp hW z hzW
        rcases h U hUB with hno | ⟨N, hN⟩
        · exact absurd ⟨z, hzY, hzU⟩ hno
        · obtain ⟨k, -, hky⟩ := mem_iUnion₂.mp (hN hyY)
          exact ⟨(⇑f)^[k] y, hUW hky, k, rfl⟩
  rw [heq]
  refine .biInter hB_count fun U hUB ↦ ?_
  have hcl : IsClosed {Y : SubsystemSpace f | ¬ ((Y : Set X) ∩ U).Nonempty} :=
    (SubsystemSpace.isOpen_inter_nonempty_of_isOpen (hB_basis.isOpen hUB)).isClosed_compl
  have hopen : IsOpen (⋃ N : ℕ, {Y : SubsystemSpace f |
      (Y : Set X) ⊆ ⋃ k ∈ Finset.range (N + 1), (⇑f)^[k] ⁻¹' U}) :=
    isOpen_iUnion fun N ↦ SubsystemSpace.isOpen_subsets_of_isOpen <|
      isOpen_biUnion fun k _ ↦ (hB_basis.isOpen hUB).preimage (f.continuous.iterate k)
  exact hcl.isGδ.union hopen.isGδ

/-- On a metric space `X`, the locus `totallyDisconnectedSubsystems f` is a $G_\delta$ set
in `SubsystemSpace f`. -/
theorem isGδ_totallyDisconnectedSubsystems {X : Type*} [MetricSpace X]
    (f : X ≃ₜ X) : IsGδ (totallyDisconnectedSubsystems f) := by
  let P : ℕ → Set (SubsystemSpace f) := fun m ↦
    {Y : SubsystemSpace f | ∃ (k : ℕ) (U : Fin k → Set X),
      (∀ i, IsOpen (U i)) ∧ (Pairwise fun i j ↦ Disjoint (U i) (U j)) ∧
        (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 1 / ((m : ℝ) + 1)) ∧ (Y : Set X) ⊆ ⋃ i, U i}
  have heq : totallyDisconnectedSubsystems f = ⋂ m : ℕ, P m := by
    ext Y
    simp only [mem_totallyDisconnectedSubsystems_iff, mem_iInter, P, Set.mem_ofPred_eq]
    constructor
    · intro htd m
      have : TotallyDisconnectedSpace Y :=
        mem_totallyDisconnectedSubsystems_iff_totallyDisconnectedSpace.mp htd
      have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨k, C, hC_clopen, hC_disj, hC_univ, hC_diam⟩ :=
        exists_clopen_partition_diam_lt (Y := Y) (ε := 1 / ((m : ℝ) + 1)) hε
      let K : Fin k → Set X := fun i ↦ Subtype.val '' C i
      have hK_comp : ∀ i, IsCompact (K i) := fun i ↦
        (hC_clopen i).isClosed.isCompact.image continuous_subtypeVal
      have hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j) := fun i j hij ↦ by
        dsimp only
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact (hC_disj hij).le_bot ⟨ha, Subtype.ext hba ▸ hb⟩
      have hδ_ex : ∀ i : Fin k, ∃ δ : ℝ, 0 < δ ∧
          (∀ j : Fin k, j ≠ i → ∀ a ∈ K i, ∀ b ∈ K j, 2 * δ ≤ dist a b) ∧
          (∀ a ∈ K i, ∀ b ∈ K i, dist a b + 2 * δ < 1 / ((m : ℝ) + 1)) := by
        intro i
        have h1 : ∀ j : Fin k, ∃ δ : ℝ, 0 < δ ∧
            (j ≠ i → ∀ a ∈ K i, ∀ b ∈ K j, 2 * δ ≤ dist a b) := fun j ↦ by
          by_cases hji : j = i
          · exact ⟨1, zero_lt_one, fun h ↦ absurd hji h⟩
          · by_cases hne : (K i ×ˢ K j).Nonempty
            · obtain ⟨⟨a₀, b₀⟩, hab₀, hmin⟩ :=
                ((hK_comp i).prod (hK_comp j)).exists_isMinOn hne continuous_dist.continuousOn
              have hpos : 0 < dist a₀ b₀ := dist_pos.mpr fun h ↦
                (hK_disj (Ne.symm hji)).le_bot ⟨hab₀.1, h ▸ hab₀.2⟩
              refine ⟨dist a₀ b₀ / 2, half_pos hpos, fun _ a ha b hb ↦ ?_⟩
              have hle : dist a₀ b₀ ≤ dist a b := hmin (Set.mk_mem_prod ha hb)
              linarith
            · rw [Set.not_nonempty_iff_eq_empty] at hne
              refine ⟨1, zero_lt_one, fun _ a ha b hb ↦ ?_⟩
              have : (a, b) ∈ (∅ : Set (X × X)) := hne ▸ ⟨ha, hb⟩
              exact this.elim
        choose δ₁ hδ₁_pos hδ₁_le using h1
        have h2 : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ K i, ∀ b ∈ K i, dist a b + 2 * δ < 1 / ((m : ℝ) + 1) := by
          by_cases hne : (K i ×ˢ K i).Nonempty
          · obtain ⟨⟨a₀, b₀⟩, hab₀, hmax⟩ :=
              ((hK_comp i).prod (hK_comp i)).exists_isMaxOn hne continuous_dist.continuousOn
            rcases hab₀.1 with ⟨a₀', ha₀', rfl⟩
            rcases hab₀.2 with ⟨b₀', hb₀', rfl⟩
            have hlt : dist a₀'.val b₀'.val < 1 / ((m : ℝ) + 1) := hC_diam i a₀' ha₀' b₀' hb₀'
            refine ⟨(1 / ((m : ℝ) + 1) - dist a₀'.val b₀'.val) / 4, by linarith, fun a ha b hb ↦ ?_⟩
            have hle : dist a b ≤ dist a₀'.val b₀'.val := hmax (Set.mk_mem_prod ha hb)
            linarith
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            refine ⟨1, zero_lt_one, fun a ha b hb ↦ ?_⟩
            have : (a, b) ∈ (∅ : Set (X × X)) := hne ▸ ⟨ha, hb⟩
            exact this.elim
        obtain ⟨δ₂, hδ₂_pos, hδ₂_lt⟩ := h2
        let δ : ℝ := min δ₂ (Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ δ₁)
        have hδ_pos : 0 < δ := lt_min hδ₂_pos <| (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ₁_pos j
        refine ⟨δ, hδ_pos, fun j hji a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
        · have hle : δ ≤ δ₁ j := (min_le_right _ _).trans (Finset.inf'_le δ₁ (Finset.mem_univ j))
          linarith [hδ₁_le j hji a ha b hb]
        · have hle : δ ≤ δ₂ := min_le_left _ _
          linarith [hδ₂_lt a ha b hb]
      by_cases hk0 : k = 0
      · subst hk0
        have : (Set.univ : Set Y) = ∅ := by simpa using hC_univ.symm
        rcases Y.nonempty with ⟨x, hx⟩
        have : (⟨x, hx⟩ : Y) ∈ (∅ : Set Y) := this ▸ mem_univ _
        exact this.elim
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        choose δ hδ_pos hδ_sep hδ_diam using hδ_ex
        let δ₀ : ℝ := Finset.univ.inf' ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩ δ
        have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
        let U : Fin k → Set X := fun i ↦ Metric.thickening δ₀ (K i)
        refine ⟨k, U, fun i ↦ Metric.isOpen_thickening, fun i j hij ↦ ?_, fun i x hx y hy ↦ ?_,
          fun x hxY ↦ ?_⟩
        · dsimp only
          rw [Set.disjoint_left]
          intro z hzi hzj
          obtain ⟨a, ha, hza⟩ := Metric.mem_thickening_iff.mp hzi
          obtain ⟨b, hb, hzb⟩ := Metric.mem_thickening_iff.mp hzj
          have hle : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
          have hsep := hδ_sep i j (Ne.symm hij) a ha b hb
          linarith [dist_triangle_left a b z]
        · obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
          obtain ⟨b, hb, hyb⟩ := Metric.mem_thickening_iff.mp hy
          have hle : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
          have hdiam := hδ_diam i a ha b hb
          linarith [dist_triangle x a b, dist_triangle x b y, dist_comm y b]
        · have hmem : (⟨x, hxY⟩ : Y) ∈ ⋃ i, C i := hC_univ.symm ▸ mem_univ _
          obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
          exact mem_iUnion.mpr ⟨i, Metric.self_subset_thickening hδ₀_pos (K i) ⟨⟨x, hxY⟩, hi, rfl⟩⟩
    · intro h S hSY hS_pre x hx y hy
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨k, U, hUo, hU_disj, hU_diam, hY_cov⟩ := h m
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hY_cov (hSY hx))
      let V : Set X := ⋃ (j : Fin k) (_ : j ≠ i), U j
      have hVo : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hUo j
      have hcov : S ⊆ U i ∪ V := fun z hz ↦ by
        obtain ⟨j, hzj⟩ := mem_iUnion.mp (hY_cov (hSY hz))
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hzj)
        · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hzj⟩)
      have hdisj : Disjoint (U i) V := by
        rw [Set.disjoint_left]
        intro z hzi hzV
        obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.mp hzV
        exact (hU_disj hji).le_bot ⟨hzj, hzi⟩
      have hhy : y ∈ U i := by
        by_contra hy_not
        have hyV : y ∈ V := (hcov hy).resolve_left hy_not
        obtain ⟨z, _, hzi, hzV⟩ := hS_pre (U i) V (hUo i) hVo hcov ⟨x, hx, hxi⟩ ⟨y, hy, hyV⟩
        exact hdisj.le_bot ⟨hzi, hzV⟩
      exact (hU_diam i x hxi y hhy).le.trans hm.le
  rw [heq]
  refine .iInter fun m ↦ IsOpen.isGδ ?_
  rw [isOpen_iff_forall_mem_open]
  rintro Y ⟨k, U, hUo, hU_disj, hU_diam, hY_cov⟩
  refine ⟨{Z : SubsystemSpace f | (Z : Set X) ⊆ ⋃ i, U i},
    fun Z hZ ↦ ⟨k, U, hUo, hU_disj, hU_diam, hZ⟩,
    SubsystemSpace.isOpen_subsets_of_isOpen (isOpen_iUnion hUo), hY_cov⟩

end TopologicalGDelta

/-! ### 3. Upper semicontinuity of topological entropy for expansive homeomorphisms -/

section EntropyUpperSemicontinuity

variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
/-- Topological entropy of `Y.restrictHomeomorph` on `Y` equals the ambient topological entropy of
`f` on `(Y : Set X)`. -/
theorem coverEntropy_restrictHomeomorph_univ {f : X ≃ₜ X} (Y : SubsystemSpace f) :
    coverEntropy (⇑Y.restrictHomeomorph) Set.univ = coverEntropy (⇑f) (Y : Set X) := by
  rw [← akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ _ _),
    ← akmEntropy_eq_coverEntropy Y.isCompact Y.mapsTo]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun V hV ↦ ?_
    have hopen_ex : ∀ A ∈ V, ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = A :=
      fun A hAV ↦ isOpen_induced_iff.mp (hV.1 A hAV)
    choose! g hg_open hg_pre using hopen_ex
    let U : Set (Set X) := g '' V
    have hU_open : IsOpenCover (Y : Set X) U := by
      refine ⟨?_, fun x hxY ↦ ?_⟩
      · rintro _ ⟨A, hAV, rfl⟩; exact hg_open A hAV
      · obtain ⟨A, hAV, hxA⟩ := mem_sUnion.mp (hV.2 (mem_univ ⟨x, hxY⟩))
        refine mem_sUnion.mpr ⟨g A, ⟨A, hAV, rfl⟩, ?_⟩
        change (⟨x, hxY⟩ : Y) ∈ Subtype.val ⁻¹' g A
        rw [hg_pre A hAV]
        exact hxA
    have hV_eq : coverPreimage (Subtype.val : Y → X) U = V := by
      ext A
      simp only [mem_coverPreimage_iff, U, mem_image]
      exact ⟨by rintro ⟨_, ⟨B, hBV, rfl⟩, rfl⟩; rwa [hg_pre B hBV],
        fun hAV ↦ ⟨g A, ⟨A, hAV, rfl⟩, hg_pre A hAV⟩⟩
    have hsem := akmCoverEntropy_coverPreimage_of_semiconj
      Y.semiconj_subtype_val_restrictHomeomorph Set.univ U
    rw [hV_eq, Subtype.coe_image_univ] at hsem
    rw [hsem]
    exact le_iSup₂ (f := fun (W : Set (Set X)) (_ : IsOpenCover (Y : Set X) W) ↦
      akmCoverEntropy (⇑f) (Y : Set X) W) U hU_open
  · have hle := akmEntropy_image_le_of_semiconj continuous_subtypeVal
      Y.semiconj_subtype_val_restrictHomeomorph Set.univ
    rwa [Subtype.coe_image_univ] at hle

private lemma coe_sInf_image_Ici_eq_iInf (g : ℕ → ℝ) (hbdd : BddBelow (g '' Ici 1)) :
    ((sInf (g '' Ici 1) : ℝ) : EReal) = ⨅ n : {n : ℕ // 1 ≤ n}, (g n.val : EReal) := by
  have hne : (g '' Ici 1).Nonempty := ⟨g 1, 1, mem_Ici.mpr le_rfl, rfl⟩
  refine le_antisymm ?_ ?_
  · exact le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨n.val, n.property, rfl⟩)
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    have hr_le : r ≤ sInf (g '' Ici 1) := by
      refine le_csInf hne ?_
      rintro _ ⟨n, hn, rfl⟩
      have hle : (r : EReal) ≤ (g n : EReal) :=
        (le_of_lt hr2).trans (iInf_le (fun m : {m : ℕ // 1 ≤ m} ↦ (g m.val : EReal)) ⟨n, hn⟩)
      exact EReal.coe_le_coe_iff.mp hle
    exact not_lt_of_ge hr_le (EReal.coe_lt_coe_iff.mp hr1)

omit [CompactSpace X] in
private lemma upperSemicontinuous_akmLogSubcoverSeq_div {f : X ≃ₜ X} {U : Set (Set X)}
    (hU_open : ∀ A ∈ U, IsOpen A) (hU_cov : IsOpenCover (Set.univ : Set X) U) (n : ℕ) :
    UpperSemicontinuous (fun Y : SubsystemSpace f ↦
      ((akmLogSubcoverSeq (⇑f) (Y : Set X) U n / (n : ℝ) : ℝ) : EReal)) := by
  have hU_lt_top : ∀ Y : SubsystemSpace f, subcoverMincard (Y : Set X) U < ⊤ := fun Y ↦
    subcoverMincard_lt_top_of_isCompact Y.isCompact ⟨hU_open, (subset_univ _).trans hU_cov.2⟩
  intro Y r hr
  have hfin : subcoverMincard (Y : Set X) (dynSetCover (⇑f) U n) < ⊤ :=
    subcoverMincard_dynSetCover_lt_top Y.mapsTo (hU_lt_top Y) n
  obtain ⟨G, hG_sub, hG_cov, hG_card⟩ :=
    (subcoverMincard_finite_iff (Y : Set X) (dynSetCover (⇑f) U n)).mp hfin
  have hG_open : IsOpen (⋃ E ∈ G, E) := by
    refine isOpen_biUnion fun E hEG ↦ ?_
    have hEdyn := hG_sub hEG
    cases n with
    | zero =>
      rw [dynSetCover_zero, mem_singleton_iff] at hEdyn
      exact hEdyn ▸ isOpen_univ
    | succ m =>
      rw [mem_dynSetCover_succ_iff] at hEdyn
      rcases hEdyn with ⟨A, hAU, rfl⟩
      exact isOpen_iInter_of_finite fun k ↦ (hU_open _ (hAU k)).preimage
          (f.continuous.iterate k.val)
  have hnhds : {Z : SubsystemSpace f | (Z : Set X) ⊆ ⋃ E ∈ G, E} ∈ 𝓝 Y :=
    (SubsystemSpace.isOpen_subsets_of_isOpen hG_open).mem_nhds hG_cov
  filter_upwards [hnhds] with Z hZ
  have hcard_Z : subcoverMincard (Z : Set X) (dynSetCover (⇑f) U n) ≤
      subcoverMincard (Y : Set X) (dynSetCover (⇑f) U n) := by
    rw [← hG_card]
    exact subcoverMincard_le_card hG_sub hZ
  have htoNat_Z : (subcoverMincard (Z : Set X) (dynSetCover (⇑f) U n)).toNat ≤
      (subcoverMincard (Y : Set X) (dynSetCover (⇑f) U n)).toNat :=
    ENat.toNat_le_toNat hcard_Z hfin.ne
  have hpos_Z : (0 : ℝ) < ((subcoverMincard (Z : Set X) (dynSetCover (⇑f) U n)).toNat : ℝ) := by
    have h1 : (1 : ℕ∞) ≤ subcoverMincard (Z : Set X) (dynSetCover (⇑f) U n) :=
      one_le_subcoverMincard_iff.mpr Z.nonempty
    have hfin_Z := (subcoverMincard_dynSetCover_lt_top Z.mapsTo (hU_lt_top Z) n).ne
    have h1' : 1 ≤ (subcoverMincard (Z : Set X) (dynSetCover (⇑f) U n)).toNat := by
      simpa using ENat.toNat_le_toNat h1 hfin_Z
    exact Nat.cast_pos.mpr h1'
  have hlog_le : akmLogSubcoverSeq (⇑f) (Z : Set X) U n ≤
      akmLogSubcoverSeq (⇑f) (Y : Set X) U n := by
    simp only [akmLogSubcoverSeq_apply]
    exact Real.log_le_log hpos_Z (Nat.cast_le.mpr htoNat_Z)
  have hdiv_le : akmLogSubcoverSeq (⇑f) (Z : Set X) U n / (n : ℝ) ≤
      akmLogSubcoverSeq (⇑f) (Y : Set X) U n / (n : ℝ) :=
    div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n)
  exact (EReal.coe_le_coe_iff.mpr hdiv_le).trans_lt hr

/-- If `f : X ≃ₜ X` is two-sided expansive on a compact metric space `X`, then
`Y ↦ coverEntropy f (Y : Set X)` is upper semicontinuous on `SubsystemSpace f`. -/
theorem upperSemicontinuous_coverEntropy_of_isTwoSidedExpansive {f : X ≃ₜ X}
    (hexp : IsTwoSidedExpansive f) :
    UpperSemicontinuous (fun Y : SubsystemSpace f ↦ coverEntropy (⇑f) (Y : Set X)) := by
  classical
  obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hexp
  have hc_pos : 0 < c := (isTwoSidedExpansiveWith_iff.mp hc).1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x (c / 4))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  let U : Set (Set X) := (fun x : X ↦ Metric.ball x (c / 4)) '' (s : Set X)
  have hU_open : ∀ A ∈ U, IsOpen A := by
    rintro _ ⟨x, _, rfl⟩; exact Metric.isOpen_ball
  have hU_cov_univ : IsOpenCover (Set.univ : Set X) U := by
    refine ⟨hU_open, fun x _ ↦ ?_⟩
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_sUnion.mpr ⟨Metric.ball z (c / 4), ⟨z, hzs, rfl⟩, hxz⟩
  have hU_diam : ∀ A ∈ U, ∀ x ∈ A, ∀ y ∈ A, dist x y < c / 2 := by
    rintro _ ⟨z, _, rfl⟩ x hx y hy
    have h1 := Metric.mem_ball.mp hx
    have h2 := Metric.mem_ball.mp hy
    linarith [dist_triangle_right x y z]
  have hU_eq : ∀ Y : SubsystemSpace f, coverEntropy (⇑f) (Y : Set X) =
      akmCoverEntropy (⇑f) (Y : Set X) U := fun Y ↦ by
    refine le_antisymm ?_ ?_
    · rw [← coverEntropy_restrictHomeomorph_univ Y]
      have hexpY : IsTwoSidedExpansiveWith c Y.restrictHomeomorph := by
        refine isTwoSidedExpansiveWith_iff.mpr
          ⟨hc_pos, fun x y hxy ↦ Subtype.ext <| hc.2 fun n ↦ ?_⟩
        simpa [Subtype.dist_eq, Y.coe_restrictHomeomorph_zpow] using hxy n
      rw [coverEntropy_eq_metricSpan_of_isTwoSidedExpansiveWith hexpY ⟨half_pos hc_pos, le_rfl⟩]
      refine ExpGrowth.expGrowthSup_eventually_monotone ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine ENat.toENNReal_mono ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      rcases eq_top_or_lt_top (subcoverMincard (Y : Set X) (dynSetCover (⇑f) U (m + 1))) with
        htop | hfin
      · exact htop ▸ le_top
      obtain ⟨G, hG_sub, hG_cov, hG_card⟩ :=
        (subcoverMincard_finite_iff (Y : Set X) (dynSetCover (⇑f) U (m + 1))).mp hfin
      let G' : Finset (Set X) := {B ∈ G | ((Y : Set X) ∩ B).Nonempty}
      have hpick : ∀ B ∈ G', ∃ y : Y, y.val ∈ B := fun B hB ↦ by
        rcases (Finset.mem_filter.mp hB).2 with ⟨x, hxY, hxB⟩
        exact ⟨⟨x, hxY⟩, hxB⟩
      choose! pt hpt using hpick
      let S : Finset Y := G'.image pt
      have hS_span :
          IsMetricSpanning (⇑Y.restrictHomeomorph) Set.univ (m + 1) (c / 2) (S : Set Y) := by
        intro y _
        obtain ⟨B, hBG, hyB⟩ := mem_iUnion₂.mp (hG_cov y.property)
        have hBG' : B ∈ G' := Finset.mem_filter.mpr ⟨hBG, ⟨y.val, y.property, hyB⟩⟩
        refine ⟨pt B, Finset.mem_coe.mpr (Finset.mem_image_of_mem pt hBG'), ?_⟩
        rw [mem_bowenBall_iff]
        intro k hk
        obtain ⟨A, hAU, hB_eq⟩ := hG_sub hBG
        have hyB' : y.val ∈ ⋂ k : Fin (m + 1), (⇑f)^[(k : ℕ)] ⁻¹' A k := hB_eq ▸ hyB
        have hptB' : (pt B).val ∈ ⋂ k : Fin (m + 1), (⇑f)^[(k : ℕ)] ⁻¹' A k := hB_eq ▸ hpt B hBG'
        have hyk : (⇑f)^[k] y.val ∈ A ⟨k, hk⟩ := (mem_iInter.mp hyB') ⟨k, hk⟩
        have hpk : (⇑f)^[k] (pt B).val ∈ A ⟨k, hk⟩ := (mem_iInter.mp hptB') ⟨k, hk⟩
        simpa [Subtype.dist_eq, Y.coe_restrictHomeomorph_iterate] using
          hU_diam (A ⟨k, hk⟩) (hAU ⟨k, hk⟩) _ hyk _ hpk
      calc
        metricSpanMincard (⇑Y.restrictHomeomorph) Set.univ (m + 1) (c / 2)
            ≤ (S.card : ℕ∞) := by
              rw [metricSpanMincard_def]
              exact iInf₂_le S hS_span
        _ ≤ (G'.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
        _ ≤ subcoverMincard (Y : Set X) (dynSetCover (⇑f) U (m + 1)) :=
              (WithTop.coe_le_coe.mpr (Finset.card_filter_le _ _)).trans_eq hG_card
    · rw [← akmEntropy_eq_coverEntropy Y.isCompact Y.mapsTo]
      exact le_iSup₂ (f := fun (W : Set (Set X)) (_ : IsOpenCover (Y : Set X) W) ↦
        akmCoverEntropy (⇑f) (Y : Set X) W) U ⟨hU_open, (subset_univ _).trans hU_cov_univ.2⟩
  have hU_lt_top : ∀ Y : SubsystemSpace f, subcoverMincard (Y : Set X) U < ⊤ := fun Y ↦
    subcoverMincard_lt_top_of_isCompact Y.isCompact ⟨hU_open, (subset_univ _).trans hU_cov_univ.2⟩
  have hfun_eq : (fun Y : SubsystemSpace f ↦ coverEntropy (⇑f) (Y : Set X)) =
      fun Y : SubsystemSpace f ↦ ⨅ n : {n : ℕ // 1 ≤ n},
        ((akmLogSubcoverSeq (⇑f) (Y : Set X) U n.val / (n.val : ℝ) : ℝ) : EReal) := by
    funext Y
    rw [hU_eq Y, akmCoverEntropy_eq_sInf Y.nonempty Y.mapsTo (hU_lt_top Y)]
    refine coe_sInf_image_Ici_eq_iInf _ ⟨0, ?_⟩
    rintro _ ⟨n, -, rfl⟩
    exact div_nonneg (akmLogSubcoverSeq_nonneg Y.nonempty Y.mapsTo (hU_lt_top Y) n)
      (Nat.cast_nonneg n)
  rw [hfun_eq]
  exact upperSemicontinuous_iInf fun n ↦
    upperSemicontinuous_akmLogSubcoverSeq_div hU_open hU_cov_univ n.val

/-- If `f : X ≃ₜ X` is two-sided expansive on a compact metric space `X`, then the zero-entropy
locus `zeroEntropySubsystems f` is a $G_\delta$ set in `SubsystemSpace f`. -/
theorem isGδ_zeroEntropySubsystems_of_isTwoSidedExpansive {f : X ≃ₜ X}
    (hexp : IsTwoSidedExpansive f) : IsGδ (zeroEntropySubsystems f) := by
  have husc := upperSemicontinuous_coverEntropy_of_isTwoSidedExpansive hexp
  have heq : zeroEntropySubsystems f =
      ⋂ m : ℕ, {Y : SubsystemSpace f | coverEntropy (⇑f) (Y : Set X) <
        ((1 / ((m : ℝ) + 1) : ℝ) : EReal)} := by
    ext Y
    simp only [mem_zeroEntropySubsystems_iff, mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h0 m
      rw [h0]
      exact EReal.coe_pos.mpr (by positivity)
    · intro h
      have hge : (0 : EReal) ≤ coverEntropy (⇑f) (Y : Set X) := by
        rw [← akmEntropy_eq_coverEntropy Y.isCompact Y.mapsTo]
        have hcov_univ : IsOpenCover (Y : Set X) ({Set.univ} : Set (Set X)) :=
          ⟨by rintro _ hA; rw [mem_singleton_iff.mp hA]; exact isOpen_univ,
            fun _ _ ↦ mem_sUnion.mpr ⟨univ, rfl, trivial⟩⟩
        have h0 : akmCoverEntropy (⇑f) (Y : Set X) {Set.univ} = 0 := by
          rw [akmCoverEntropy_eq_sInf Y.nonempty Y.mapsTo
            (subcoverMincard_lt_top_of_isCompact Y.isCompact hcov_univ)]
          have hseq : ∀ n : ℕ, akmLogSubcoverSeq (⇑f) (Y : Set X) {Set.univ} n = 0 := fun n ↦ by
            have hle : subcoverMincard (Y : Set X) (dynSetCover (⇑f) {Set.univ} n) ≤ 1 := by
              cases n with
              | zero => rw [subcoverMincard_dynSetCover_zero _ Y.nonempty]
              | succ m =>
                refine (subcoverMincard_le_card (G := {Set.univ}) ?_ (by simp)).trans (by simp)
                intro E hE
                rw [Finset.coe_singleton, mem_singleton_iff] at hE
                rw [hE]
                exact ⟨fun _ ↦ Set.univ, fun _ ↦ rfl, by simp⟩
            have hge1 : 1 ≤ subcoverMincard (Y : Set X) (dynSetCover (⇑f) {Set.univ} n) :=
              one_le_subcoverMincard_iff.mpr Y.nonempty
            have heq1 : subcoverMincard (Y : Set X) (dynSetCover (⇑f) {Set.univ} n) = 1 :=
              le_antisymm hle hge1
            simp [akmLogSubcoverSeq_apply, heq1]
          have himg : ((fun n : ℕ ↦ akmLogSubcoverSeq (⇑f) (Y : Set X) {Set.univ} n / (n : ℝ)) ''
              Ici 1) = {0} := by
            ext r
            simp only [mem_image, hseq, zero_div, mem_singleton_iff]
            exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨1, mem_Ici.mpr le_rfl, hr.symm⟩⟩
          rw [himg, csInf_singleton, EReal.coe_zero]
        rw [← h0]
        exact le_iSup₂ (f := fun (W : Set (Set X)) (_ : IsOpenCover (Y : Set X) W) ↦
          akmCoverEntropy (⇑f) (Y : Set X) W) {Set.univ} hcov_univ
      refine le_antisymm ?_ hge
      by_contra hpos
      have hlt : (0 : EReal) < coverEntropy (⇑f) (Y : Set X) := lt_of_not_ge hpos
      rcases eq_or_ne (coverEntropy (⇑f) (Y : Set X)) ⊤ with htop | hne_top
      · have h0 := h 0
        rw [htop] at h0
        exact not_top_lt h0
      · have hne_bot : coverEntropy (⇑f) (Y : Set X) ≠ ⊥ :=
          ne_of_gt (lt_of_le_of_lt bot_le hlt)
        let r : ℝ := (coverEntropy (⇑f) (Y : Set X)).toReal
        have hr_eq : (r : EReal) = coverEntropy (⇑f) (Y : Set X) :=
          EReal.coe_toReal hne_top hne_bot
        have hr_pos : 0 < r := EReal.coe_pos.mp (hr_eq.symm ▸ hlt)
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
        have hm' := h m
        rw [← hr_eq, EReal.coe_lt_coe_iff] at hm'
        linarith
  rw [heq]
  exact .iInter fun m ↦ (husc.isOpen_preimage _).isGδ

end EntropyUpperSemicontinuity

end Dynamics
