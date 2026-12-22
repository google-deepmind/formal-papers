module

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs

import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous Metrics on Compact Spaces and Metrizability of Closed Quotients

This module develops two general prerequisites for metric extension theorems on compact metrizable
spaces:

- `PaperLib.TopologicalSpace.CompatibleMetric.ofContinuous`: any continuous metric
  `dist : X → X → ℝ` on a compact topological space `X` generates the topology of `X` and therefore
  defines a `PaperLib.TopologicalSpace.CompatibleMetric X`.
- `PaperLib.TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed`: for a compact
  metrizable space `X` and a closed equivalence relation `R ⊆ X × X`, the quotient map onto
  `Quotient s` is closed, `Quotient s` is compact, Hausdorff, and second-countable, and hence
  `MetrizableSpace (Quotient s)`.

## Main declarations

- `PaperLib.TopologicalSpace.CompatibleMetric.ofContinuous`: constructs a `CompatibleMetric X` from
  a continuous metric on a compact space `X`.
- `PaperLib.TopologicalSpace.CompatibleMetric.ofContinuous_apply`: pointwise evaluation of
  `ofContinuous`.
- `PaperLib.TopologicalSpace.CompatibleMetric.isClosedMap_quotientMk_of_isClosed`: the quotient
  projection modulo a closed equivalence relation on a compact Hausdorff space is a closed map.
- `PaperLib.TopologicalSpace.CompatibleMetric.t2Space_quotient_of_isClosed`: Hausdorffness of the
  quotient of a compact Hausdorff space by a closed equivalence relation.
- `PaperLib.TopologicalSpace.CompatibleMetric.secondCountableTopology_quotient_of_isClosed`:
  second-countability of the quotient of a compact Hausdorff second-countable space by a closed
  equivalence relation.
- `PaperLib.TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed`: metrizability
  of the quotient of a compact metrizable space by a closed equivalence relation.

## References

* Jacob Canel, *A Metric Extension Theorem*, arXiv:2610.00344 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology

namespace PaperLib.TopologicalSpace.CompatibleMetric

section ContinuousOnCompact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Any continuous metric `dist : X → X → ℝ` on a compact topological space `X` generates the
topology of `X` and defines a `PaperLib.TopologicalSpace.CompatibleMetric X`. -/
@[expose]
def ofContinuous (dist : X → X → ℝ)
    (dist_self : ∀ x, dist x x = 0)
    (eq_of_dist_eq_zero : ∀ ⦃x y : X⦄, dist x y = 0 → x = y)
    (dist_comm : ∀ x y, dist x y = dist y x)
    (dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hcont : Continuous (fun p : X × X ↦ dist p.1 p.2)) :
    CompatibleMetric X where
  dist := dist
  dist_self := dist_self
  eq_of_dist_eq_zero := eq_of_dist_eq_zero
  dist_comm := dist_comm
  dist_triangle := dist_triangle
  isOpen_iff s := by
    refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
    · rcases sᶜ.eq_empty_or_nonempty with hEmpty | hNe
      · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
        by_contra hy
        have hmem : y ∈ (∅ : Set X) := hEmpty ▸ hy
        exact hmem
      · have hcontx : Continuous (fun y : X ↦ dist x y) :=
          hcont.comp (continuous_const.prodMk continuous_id)
        obtain ⟨y₀, hy₀, hmin⟩ :=
          hs.isClosed_compl.isCompact.exists_isMinOn hNe hcontx.continuousOn
        have hne : x ≠ y₀ := fun hxy ↦ hy₀ (hxy ▸ hx)
        have hne0 : dist x y₀ ≠ 0 := fun h0 ↦ hne (eq_of_dist_eq_zero h0)
        have hnonneg : 0 ≤ dist x y₀ := by
          have htri := dist_triangle x y₀ x
          rw [dist_self x, dist_comm y₀ x] at htri
          linarith
        have hpos : 0 < dist x y₀ := lt_of_le_of_ne hnonneg hne0.symm
        refine ⟨dist x y₀, hpos, fun y hy ↦ ?_⟩
        by_contra hyc
        exact (hmin hyc).not_gt hy
    · obtain ⟨ε, hε, hsub⟩ := h x hx
      refine ⟨{y : X | dist x y < ε}, hsub, ?_, ?_⟩
      · exact isOpen_Iio.preimage (hcont.comp (continuous_const.prodMk continuous_id))
      · simpa [dist_self x] using hε

/-- Pointwise evaluation of `PaperLib.TopologicalSpace.CompatibleMetric.ofContinuous`. -/
@[simp]
lemma ofContinuous_apply (dist : X → X → ℝ) (h1 h2 h3 h4 h5) (x y : X) :
    ofContinuous dist h1 h2 h3 h4 h5 x y = dist x y :=
  rfl

end ContinuousOnCompact

section ClosedQuotientMetrizable

/-- The quotient projection modulo a closed equivalence relation on a compact Hausdorff space is a
closed map. -/
theorem isClosedMap_quotientMk_of_isClosed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (s : Setoid X) (hs : IsClosed {p : X × X | s.r p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  intro F hF
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  have heq : Quotient.mk s ⁻¹' (Quotient.mk s '' F) =
      Prod.snd '' ({p : X × X | s.r p.1 p.2} ∩ (F ×ˢ univ)) := by
    ext x
    simp only [mem_preimage, mem_image, Quotient.eq, mem_inter_iff, mem_ofPred_eq,
      mem_prod, mem_univ, and_true, Prod.exists, exists_eq_right]
    exact ⟨fun ⟨y, hyF, hyx⟩ ↦ ⟨y, hyx, hyF⟩, fun ⟨y, hyx, hyF⟩ ↦ ⟨y, hyF, hyx⟩⟩
  change IsClosed (Quotient.mk s ⁻¹' (Quotient.mk s '' F))
  rw [heq]
  have hcomp : IsCompact ({p : X × X | s.r p.1 p.2} ∩ (F ×ˢ univ)) :=
    (hs.inter (hF.prod isClosed_univ)).isCompact
  exact (hcomp.image continuous_snd).isClosed

/-- The quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_quotient_of_isClosed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (s : Setoid X) (hs : IsClosed {p : X × X | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclosed := isClosedMap_quotientMk_of_isClosed s hs
  refine ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have hfib_closed : ∀ z : X, IsClosed (Quotient.mk s ⁻¹' {Quotient.mk s z}) := fun z ↦ by
    have heq : Quotient.mk s ⁻¹' {Quotient.mk s z} =
        (fun w : X ↦ (z, w)) ⁻¹' {p : X × X | s.r p.1 p.2} := by
      ext w
      simp [Quotient.eq, Setoid.comm']
    rw [heq]
    exact hs.preimage (continuous_const.prodMk continuous_id)
  have hdisj : Disjoint (Quotient.mk s ⁻¹' {Quotient.mk s x})
      (Quotient.mk s ⁻¹' {Quotient.mk s y}) := by
    rw [Set.disjoint_left]
    intro z hzx hzy
    simp only [mem_preimage, mem_singleton_iff] at hzx hzy
    exact hab (hzx.symm.trans hzy)
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ :=
    normal_separation (hfib_closed x) (hfib_closed y) hdisj
  refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ,
    (hclosed _ hUo.isClosed_compl).isOpen_compl,
    (hclosed _ hVo.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z, hzUc, hzx⟩
    exact hzUc (hxU (by simpa using hzx))
  · rintro ⟨z, hzVc, hzy⟩
    exact hzVc (hyV (by simpa using hzy))
  · rw [Set.disjoint_left]
    intro c hcU hcV
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c
    have hzU : z ∈ U := by
      by_contra hzUc
      exact hcU (mem_image_of_mem _ hzUc)
    have hzV : z ∈ V := by
      by_contra hzVc
      exact hcV (mem_image_of_mem _ hzVc)
    exact Set.disjoint_left.mp hUV hzU hzV

/-- The quotient of a compact Hausdorff second-countable space by a closed equivalence relation is
second-countable. -/
theorem secondCountableTopology_quotient_of_isClosed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] (s : Setoid X)
    (hs : IsClosed {p : X × X | s.r p.1 p.2}) :
    SecondCountableTopology (Quotient s) := by
  have hclosed := isClosedMap_quotientMk_of_isClosed s hs
  obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := exists_countable_basis X
  have _ : Countable ℬ := hℬ_count.to_subtype
  let ℱ : Set (Set X) := Set.range (fun F : Finset ℬ ↦ ⋃ U ∈ F, (U : Set X))
  have hℱ_count : ℱ.Countable := Set.countable_range _
  let ℬQ : Set (Set (Quotient s)) := (fun W : Set X ↦ (Quotient.mk s '' Wᶜ)ᶜ) '' ℱ
  have hℬQ_count : ℬQ.Countable := hℱ_count.image _
  have hℬQ_open : ∀ V ∈ ℬQ, IsOpen V := by
    rintro V ⟨W, ⟨F, rfl⟩, rfl⟩
    have hWo : IsOpen (⋃ U ∈ F, (U : Set X)) :=
      isOpen_biUnion fun (U : ℬ) _ ↦ hℬ_basis.isOpen U.property
    exact (hclosed _ hWo.isClosed_compl).isOpen_compl
  have hℬQ_basis : IsTopologicalBasis ℬQ := by
    refine isTopologicalBasis_of_isOpen_of_nhds hℬQ_open fun a O ha hO ↦ ?_
    have hpre_open : IsOpen (Quotient.mk s ⁻¹' O) := hO.preimage continuous_quotient_mk'
    have hfib_closed : IsClosed (Quotient.mk s ⁻¹' {a}) := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      have heq : Quotient.mk s ⁻¹' {Quotient.mk s x} =
          (fun w : X ↦ (x, w)) ⁻¹' {p : X × X | s.r p.1 p.2} := by
        ext w
        simp [Quotient.eq, Setoid.comm']
      rw [heq]
      exact hs.preimage (continuous_const.prodMk continuous_id)
    have hfib_sub : Quotient.mk s ⁻¹' {a} ⊆ Quotient.mk s ⁻¹' O := by
      intro z hz
      simp only [mem_preimage, mem_singleton_iff] at hz ⊢
      exact hz ▸ ha
    let ℬO := {U : ℬ // (U : Set X) ⊆ Quotient.mk s ⁻¹' O}
    obtain ⟨t, ht_cov⟩ :=
      hfib_closed.isCompact.elim_finite_subcover (fun U : ℬO ↦ (U.val : Set X))
        (fun U ↦ hℬ_basis.isOpen U.val.property) fun z hz ↦ by
          obtain ⟨U, hUℬ, hzU, hUO⟩ := hℬ_basis.isOpen_iff.mp hpre_open z (hfib_sub hz)
          exact mem_iUnion.mpr ⟨⟨⟨U, hUℬ⟩, hUO⟩, hzU⟩
    let F : Finset ℬ := t.map ⟨Subtype.val, Subtype.val_injective⟩
    let W : Set X := ⋃ U ∈ F, (U : Set X)
    have hWℱ : W ∈ ℱ := ⟨F, rfl⟩
    have hW_sub : W ⊆ Quotient.mk s ⁻¹' O := by
      intro z hz
      simp only [W, F, mem_iUnion, Finset.mem_map, Function.Embedding.coeFn_mk, exists_prop] at hz
      obtain ⟨U, ⟨⟨U', hU'O⟩, _, rfl⟩, hzU⟩ := hz
      exact hU'O hzU
    refine ⟨(Quotient.mk s '' Wᶜ)ᶜ, mem_image_of_mem _ hWℱ, ?_, ?_⟩
    · rintro ⟨z, hzWc, rfl⟩
      have hzW : z ∈ W := by
        obtain ⟨U, hUt, hzU⟩ := mem_iUnion₂.mp (ht_cov (by simp : z ∈ Quotient.mk s ⁻¹' {⟦z⟧}))
        exact mem_iUnion₂.mpr
          ⟨U.val, Finset.mem_map.mpr ⟨U, hUt, rfl⟩, hzU⟩
      exact hzWc hzW
    · intro c hc
      by_contra hcO
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      have hzW : z ∉ W := fun hzW ↦ hcO (hW_sub hzW)
      exact hc (mem_image_of_mem _ hzW)
  exact hℬQ_basis.secondCountableTopology hℬQ_count

/-- The quotient of a compact metrizable space by a closed equivalence relation is compact and
metrizable. -/
theorem metrizableSpace_quotient_of_isClosed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (s : Setoid X) (hs : IsClosed {p : X × X | s.r p.1 p.2}) :
    MetrizableSpace (Quotient s) := by
  have _ : T2Space (Quotient s) := t2Space_quotient_of_isClosed s hs
  have _ : SecondCountableTopology (Quotient s) :=
    secondCountableTopology_quotient_of_isClosed s hs
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (Quotient s)

end ClosedQuotientMetrizable

end PaperLib.TopologicalSpace.CompatibleMetric
