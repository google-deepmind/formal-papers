/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

/-!
# Closed-Graph and Outer-Semicontinuous Measurability

Effros measurability, measurability of effective domains, and Kuratowski--Ryll-Nardzewski
measurable selections for closed-graph and outer-semicontinuous set-valued maps
(correspondences) into $\sigma$-compact spaces, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `MeasureTheory.isClosed_setValuedPreimage_of_isClosed_graph_of_isCompact`: compact lower
  preimages under a closed-graph correspondence are closed.
- `MeasureTheory.isClosed_apply_of_isClosed_graph`: fibers of a closed-graph correspondence are
  closed.
- `MeasureTheory.measurableSet_setValuedPreimage_of_isClosed_graph_of_isClosed`: closed lower
  preimages under a closed-graph correspondence into a $\sigma$-compact space are measurable when
  open subsets of the domain are measurable.
- `MeasureTheory.IsEffrosMeasurable.of_isClosed_graph`: every closed-graph correspondence into a
  $\sigma$-compact pseudo-metrizable space is Effros measurable when open subsets of the domain
  are measurable.
- `MeasureTheory.measurableSet_dom_of_isClosed_graph`,
  `MeasureTheory.IsEffrosMeasurable.measurableSet_dom`: measurability of the effective domain
  `SetValuedMap.dom Φ`.
- `MeasureTheory.IsEffrosMeasurable.comp_measurable`,
  `MeasureTheory.IsEffrosMeasurable.restrictDom`: precomposition with a measurable map and
  restriction to `SetValuedMap.dom Φ` preserve Effros measurability.
- `MeasureTheory.exists_measurable_mem_dom_of_isClosed_graph`,
  `MeasureTheory.exists_measurable_ext_default_of_isClosed_graph`,
  `MeasureTheory.exists_measurable_ext_of_isClosed_graph`: measurable selection on
  `SetValuedMap.dom Φ` and measurable global extensions for closed-graph correspondences into
  $\sigma$-compact Polish Borel spaces.
- `Dynamics.isOuterSemicontinuousOn_univ_iff_isClosed_graph`,
  `Dynamics.IsOuterSemicontinuousOn.isEffrosMeasurable`: graph equivalence and Effros
  measurability for outer-semicontinuous correspondences on the whole domain into
  $\sigma$-compact pseudo-metrizable spaces.
- `MeasureTheory.exists_closedGraph_not_isEffrosMeasurable_of_not_opensMeasurable`: sharpness
  counterexample showing `[OpensMeasurableSpace X]` cannot be dropped.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and build on
`SetValuedMap.dom`, `SetValuedMap.preimage`, `SetValuedMap.graph`, `IsEffrosMeasurable`, and
Kuratowski--Ryll-Nardzewski selection from
`PaperLib.MeasureTheory.Constructions.MeasurableSelection`, together with
`Dynamics.IsOuterSemicontinuousOn` from `PaperLib.Dynamics.HybridSystem.BasicCondition`.

## References

* C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Math. **580**, Springer, Berlin, 1977, `doi:10.1007/bfb0087685`.
* K. Kuratowski and C. Ryll-Nardzewski, *A general theorem on selectors*, Bull. Acad. Polon. Sci.
  Sér. Sci. Math. Astronom. Phys. **13** (1965), 397–403, `zbMATH:0152.21403`.
* D. H. Wagner, *Survey of measurable selection theorems*, SIAM J. Control Optim. **15** (1977),
  no. 5, 859–903, `doi:10.1137/0315056`.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  3rd ed., Springer, Berlin, 2006, `doi:10.1007/3-540-29587-9`.
* Michael Sucker, Peter Ochs, *A Generalization Result for Convergence in Learning-to-Optimize*,
  arXiv:2410.07704 (2024) (source licensed under CC BY 4.0).

## Tags

closed graph, outer semicontinuity, Effros measurability, measurable selection, sigma-compact,
Polish space
-/

public section

namespace MeasureTheory

section ClosedGraph

variable {X Y : Type*}

/-- Let $X$ and $Y$ be topological spaces, let $\Phi : X \to \mathcal{P}(Y)$ have closed graph,
and let $K \subseteq Y$ be compact. Then the lower inverse $\Phi^{-1}(K)$ is closed in $X$. -/
theorem isClosed_setValuedPreimage_of_isClosed_graph_of_isCompact
    [TopologicalSpace X] [TopologicalSpace Y] {Φ : X → Set Y}
    (hgr : IsClosed (SetValuedMap.graph Φ)) {K : Set Y} (hK : IsCompact K) :
    IsClosed (SetValuedMap.preimage Φ K) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hsub : ({x} : Set X) ×ˢ K ⊆ (SetValuedMap.graph Φ)ᶜ := by
    rintro ⟨_, y⟩ ⟨rfl, hyK⟩ hmem
    exact hx ⟨y, hmem, hyK⟩
  obtain ⟨u, v, hu_open, _, hxu, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hgr.isOpen_compl hsub
  refine ⟨u, fun x' hx'u ⟨y, hyΦ, hyK⟩ ↦ huv (Set.mk_mem_prod hx'u (hKv hyK)) hyΦ, hu_open,
    hxu (Set.mem_singleton x)⟩

/-- Every fiber $\Phi(x)$ of a closed-graph correspondence $\Phi : X \to \mathcal{P}(Y)$ between
topological spaces is closed in $Y$. -/
theorem isClosed_apply_of_isClosed_graph
    [TopologicalSpace X] [TopologicalSpace Y] {Φ : X → Set Y}
    (hgr : IsClosed (SetValuedMap.graph Φ)) (x : X) : IsClosed (Φ x) :=
  hgr.preimage (continuous_const.prodMk continuous_id)

/-- Let $X$ be a topological measurable space with measurable open sets, let $Y$ be a
$\sigma$-compact topological space, and let $\Phi : X \to \mathcal{P}(Y)$ have closed graph. Then
the lower inverse $\Phi^{-1}(F)$ of every closed set $F \subseteq Y$ is measurable in $X$. -/
theorem measurableSet_setValuedPreimage_of_isClosed_graph_of_isClosed
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] {Φ : X → Set Y}
    (hgr : IsClosed (SetValuedMap.graph Φ)) {F : Set Y} (hF : IsClosed F) :
    MeasurableSet (SetValuedMap.preimage Φ F) := by
  obtain ⟨C, hC_comp, hC_univ⟩ := SigmaCompactSpace.exists_compact_covering (X := Y)
  have hF_eq : F = ⋃ m, F ∩ C m := by
    rw [← Set.inter_iUnion, hC_univ, Set.inter_univ]
  rw [hF_eq, SetValuedMap.preimage_iUnion]
  exact MeasurableSet.iUnion fun m ↦
    (isClosed_setValuedPreimage_of_isClosed_graph_of_isCompact hgr
      ((hC_comp m).inter_left hF)).measurableSet

/-- Let $X$ be a topological measurable space with measurable open sets and let $Y$ be a
$\sigma$-compact pseudo-metrizable topological space. Every closed-graph correspondence
$\Phi : X \to \mathcal{P}(Y)$ is Effros measurable. -/
theorem IsEffrosMeasurable.of_isClosed_graph
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    {Φ : X → Set Y} (hgr : IsClosed (SetValuedMap.graph Φ)) :
    IsEffrosMeasurable Φ := by
  let _ : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  intro U hU
  obtain ⟨F, hF_closed, -, hF_eq, -⟩ := hU.exists_iUnion_isClosed
  rw [← hF_eq, SetValuedMap.preimage_iUnion]
  exact MeasurableSet.iUnion fun n ↦
    measurableSet_setValuedPreimage_of_isClosed_graph_of_isClosed hgr (hF_closed n)

/-- Let $X$ be a topological measurable space with measurable open sets and let $Y$ be a
$\sigma$-compact topological space. If $\Phi : X \to \mathcal{P}(Y)$ has closed graph, then its
effective domain $\mathrm{dom}(\Phi)$ is measurable in $X$. -/
theorem measurableSet_dom_of_isClosed_graph
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] {Φ : X → Set Y}
    (hgr : IsClosed (SetValuedMap.graph Φ)) :
    MeasurableSet (SetValuedMap.dom Φ) := by
  rw [← SetValuedMap.preimage_univ]
  exact measurableSet_setValuedPreimage_of_isClosed_graph_of_isClosed hgr isClosed_univ

/-- The effective domain $\mathrm{dom}(\Phi)$ of any Effros-measurable correspondence
$\Phi : X \to \mathcal{P}(Y)$ is measurable in $X$. -/
theorem IsEffrosMeasurable.measurableSet_dom
    [MeasurableSpace X] [TopologicalSpace Y] {Φ : X → Set Y}
    (hΦ : IsEffrosMeasurable Φ) : MeasurableSet (SetValuedMap.dom Φ) := by
  rw [← SetValuedMap.preimage_univ]
  exact hΦ Set.univ isOpen_univ

/-- Precomposing an Effros-measurable correspondence $\Phi : X \to \mathcal{P}(Y)$ with a
measurable map $g : Z \to X$ preserves Effros measurability. -/
theorem IsEffrosMeasurable.comp_measurable
    {Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] [TopologicalSpace Y]
    {Φ : X → Set Y} (hΦ : IsEffrosMeasurable Φ) {g : Z → X} (hg : Measurable g) :
    IsEffrosMeasurable (fun z ↦ Φ (g z)) := by
  intro U hU
  have hpre : SetValuedMap.preimage (fun z ↦ Φ (g z)) U =
      g ⁻¹' SetValuedMap.preimage Φ U := rfl
  rw [hpre]
  exact (hΦ U hU).preimage hg

/-- Restricting an Effros-measurable correspondence $\Phi : X \to \mathcal{P}(Y)$ to its
effective domain $\mathrm{dom}(\Phi)$ yields an Effros-measurable correspondence on
$\mathrm{dom}(\Phi)$. -/
theorem IsEffrosMeasurable.restrictDom
    [MeasurableSpace X] [TopologicalSpace Y] {Φ : X → Set Y}
    (hΦ : IsEffrosMeasurable Φ) :
    IsEffrosMeasurable (fun x : SetValuedMap.dom Φ ↦ Φ x.val) :=
  hΦ.comp_measurable measurable_subtypeVal

/-- Let $X$ be a topological measurable space with measurable open sets, let $Y$ be a
$\sigma$-compact Polish space equipped with its Borel $\sigma$-field, and let
$\Phi : X \to \mathcal{P}(Y)$ have closed graph. Then $\Phi$ admits a measurable selection
$v : \mathrm{dom}(\Phi) \to Y$ on its effective domain. -/
theorem exists_measurable_mem_dom_of_isClosed_graph
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [SigmaCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {Φ : X → Set Y}
    (hgr : IsClosed (SetValuedMap.graph Φ)) :
    ∃ v : SetValuedMap.dom Φ → Y, Measurable v ∧ ∀ x : SetValuedMap.dom Φ, v x ∈ Φ x.val := by
  obtain ⟨v, hv⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    (Φ := fun x : SetValuedMap.dom Φ ↦ Φ x.val)
    (fun x ↦ x.property)
    (fun x ↦ isClosed_apply_of_isClosed_graph hgr x.val)
    (IsEffrosMeasurable.of_isClosed_graph hgr).restrictDom
  exact ⟨v, hv.1, hv.2⟩

/-- Let $X$ be a topological measurable space with measurable open sets, let $Y$ be a
$\sigma$-compact Polish space equipped with its Borel $\sigma$-field, let $y_0 \in Y$, and let
$\Phi : X \to \mathcal{P}(Y)$ have closed graph. Then there exists a measurable map $w : X \to Y$
satisfying $w(x) \in \Phi(x)$ for all $x \in \mathrm{dom}(\Phi)$ and $w(x) = y_0$ for all
$x \notin \mathrm{dom}(\Phi)$. -/
theorem exists_measurable_ext_default_of_isClosed_graph
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [SigmaCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (y₀ : Y) {Φ : X → Set Y}
    (hgr : IsClosed (SetValuedMap.graph Φ)) :
    ∃ w : X → Y, Measurable w ∧
      (∀ x ∈ SetValuedMap.dom Φ, w x ∈ Φ x) ∧
      (∀ x ∉ SetValuedMap.dom Φ, w x = y₀) := by
  classical
  obtain ⟨v, hv_meas, hv_mem⟩ := exists_measurable_mem_dom_of_isClosed_graph hgr
  have hdom : MeasurableSet (SetValuedMap.dom Φ) := measurableSet_dom_of_isClosed_graph hgr
  refine ⟨fun x ↦ if hx : x ∈ SetValuedMap.dom Φ then v ⟨x, hx⟩ else y₀,
    hv_meas.dite measurable_const hdom, fun x hx ↦ ?_, fun x hx ↦ dite_eq_right hx⟩
  dsimp only
  rw [dite_eq_left hx]
  exact hv_mem ⟨x, hx⟩

/-- Let $X$ be a topological measurable space with measurable open sets, let $Y$ be a nonempty
$\sigma$-compact Polish space equipped with its Borel $\sigma$-field, and let
$\Phi : X \to \mathcal{P}(Y)$ have closed graph. Then there exists a measurable map $w : X \to Y$
satisfying $w(x) \in \Phi(x)$ for all $x \in \mathrm{dom}(\Phi)$. -/
theorem exists_measurable_ext_of_isClosed_graph
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [SigmaCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] {Φ : X → Set Y}
    (hgr : IsClosed (SetValuedMap.graph Φ)) :
    ∃ w : X → Y, Measurable w ∧ ∀ x ∈ SetValuedMap.dom Φ, w x ∈ Φ x := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨w, hw_meas, hw_mem, _⟩ := exists_measurable_ext_default_of_isClosed_graph y₀ hgr
  exact ⟨w, hw_meas, hw_mem⟩

end ClosedGraph

end MeasureTheory

namespace Dynamics

/-- Over first-countable spaces, outer semicontinuity of $\Phi : X \to \mathcal{P}(Y)$ on the
whole space $X$ is equivalent to closedness of `SetValuedMap.graph Φ`. -/
theorem isOuterSemicontinuousOn_univ_iff_isClosed_graph
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y] {Φ : X → Set Y} :
    IsOuterSemicontinuousOn Φ Set.univ ↔ IsClosed (SetValuedMap.graph Φ) := by
  rw [isOuterSemicontinuousOn_iff_isClosed_graph isClosed_univ]
  have hset : {p : X × Y | p.1 ∈ (Set.univ : Set X) ∧ p.2 ∈ Φ p.1} = SetValuedMap.graph Φ := by
    ext p
    simp
  rw [hset]

/-- Let $X$ be a first-countable topological measurable space with measurable open sets, and let
$Y$ be a $\sigma$-compact pseudo-metrizable topological space. Every outer-semicontinuous
correspondence $\Phi : X \to \mathcal{P}(Y)$ on $X$ is Effros measurable. -/
theorem IsOuterSemicontinuousOn.isEffrosMeasurable
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    {Φ : X → Set Y} (hΦ : IsOuterSemicontinuousOn Φ Set.univ) :
    MeasureTheory.IsEffrosMeasurable Φ :=
  MeasureTheory.IsEffrosMeasurable.of_isClosed_graph
    (isOuterSemicontinuousOn_univ_iff_isClosed_graph.mp hΦ)

end Dynamics

namespace MeasureTheory

section Witnesses

/-- Positive non-vacuity witness: the partial correspondence
$\Phi(x) = [x, x + 1]$ for $x \ge 0$ and $\Phi(x) = \emptyset$ for $x < 0$ is non-constant on
its effective domain $\mathrm{dom}(\Phi) = [0, \infty)$, has closed graph in
$\mathbb{R} \times \mathbb{R}$, is Effros measurable, has Borel measurable effective domain, and
admits a Borel measurable selection on $\mathrm{dom}(\Phi)$. -/
private theorem exists_nontrivial_closedGraph_selection :
    ∃ Φ : ℝ → Set ℝ,
      (∃ x₁ ∈ SetValuedMap.dom Φ, ∃ x₂ ∈ SetValuedMap.dom Φ, Φ x₁ ≠ Φ x₂) ∧
      SetValuedMap.dom Φ = Set.Ici (0 : ℝ) ∧
      IsClosed (SetValuedMap.graph Φ) ∧
      IsEffrosMeasurable Φ ∧
      MeasurableSet (SetValuedMap.dom Φ) ∧
      ∃ v : SetValuedMap.dom Φ → ℝ, Measurable v ∧ ∀ x : SetValuedMap.dom Φ, v x ∈ Φ x.val := by
  classical
  let Φ : ℝ → Set ℝ := fun x ↦ if 0 ≤ x then Set.Icc x (x + 1) else ∅
  have hdom : SetValuedMap.dom Φ = Set.Ici (0 : ℝ) := by
    ext x
    simp only [SetValuedMap.mem_dom_iff, Set.mem_Ici, Φ]
    by_cases hx : 0 ≤ x
    · simp [hx, Set.nonempty_Icc, show x ≤ x + 1 by linarith]
    · simp [hx]
  have hne : ∃ x₁ ∈ SetValuedMap.dom Φ, ∃ x₂ ∈ SetValuedMap.dom Φ, Φ x₁ ≠ Φ x₂ := by
    refine ⟨0, by simp [hdom], 1, by simp [hdom], fun h ↦ ?_⟩
    have h0 : (0 : ℝ) ∈ Φ 0 := by simp [Φ]
    rw [h] at h0
    simp only [Φ, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, Set.mem_Icc] at h0
    linarith
  have hgr_eq : SetValuedMap.graph Φ =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1 + 1} := by
    ext ⟨x, y⟩
    simp only [SetValuedMap.mem_graph_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Φ]
    by_cases hx : 0 ≤ x
    · simp [hx, Set.mem_Icc]
    · simp [hx]
  have hgr : IsClosed (SetValuedMap.graph Φ) := by
    rw [hgr_eq]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd)).inter
      (isClosed_le continuous_snd (continuous_fst.add continuous_const))
  exact ⟨Φ, hne, hdom, hgr, IsEffrosMeasurable.of_isClosed_graph hgr,
    measurableSet_dom_of_isClosed_graph hgr, exists_measurable_mem_dom_of_isClosed_graph hgr⟩

/-- Sharpness witness for `[OpensMeasurableSpace X]`: when $\mathbb{R}$ carries the pullback
$\sigma$-field under $x \mapsto x^2$, the globally nonempty singleton correspondence
$\Phi(x) = \{x\}$ has closed graph in $\mathbb{R} \times \mathbb{R}$, yet fails to satisfy
`OpensMeasurableSpace` and fails to be Effros measurable. -/
theorem exists_closedGraph_not_isEffrosMeasurable_of_not_opensMeasurable :
    ∃ (mX : MeasurableSpace ℝ) (Φ : ℝ → Set ℝ),
      (∀ x, (Φ x).Nonempty) ∧
      ¬ @OpensMeasurableSpace ℝ inferInstance mX ∧
      IsClosed (SetValuedMap.graph Φ) ∧
      ¬ @IsEffrosMeasurable ℝ ℝ mX inferInstance Φ := by
  let mX : MeasurableSpace ℝ := MeasurableSpace.comap (fun x : ℝ ↦ x ^ 2) inferInstance
  let Φ : ℝ → Set ℝ := fun x ↦ {x}
  have hgr_eq : SetValuedMap.graph Φ = {p : ℝ × ℝ | p.2 = p.1} := by
    ext ⟨x, y⟩
    simp [Φ]
  have hgr : IsClosed (SetValuedMap.graph Φ) := by
    rw [hgr_eq]
    exact isClosed_eq continuous_snd continuous_fst
  have h_not_eff : ¬ @IsEffrosMeasurable ℝ ℝ mX inferInstance Φ :=
    not_isEffrosMeasurable_singleton_comap_sq
  have h_not_opens : ¬ @OpensMeasurableSpace ℝ inferInstance mX := by
    intro h_opens
    exact h_not_eff (@IsEffrosMeasurable.of_isClosed_graph ℝ ℝ _ mX h_opens _ _ _ Φ hgr)
  exact ⟨mX, Φ, fun x ↦ Set.singleton_nonempty x, h_not_opens, hgr, h_not_eff⟩

end Witnesses

end MeasureTheory
