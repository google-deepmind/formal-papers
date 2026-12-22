module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.WeakIsomorphism
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.Measure.Support

/-!
# Measure Networks, Isomorphisms, and Classical Monge Distance

Foundational theory of Polish measure networks, Polish metric measure spaces, strong and weak
isomorphisms of measure networks, couplings and deterministic transport plans, and the classical
Monge $p$-distance ($p \in [1, \infty]$) over `Mathlib` and `TauCeti`.

## Main declarations

- `MeasureTheory.Measure.isOpenPosMeasure_iff_support_eq_univ`,
  `MeasureTheory.isOpenPosMeasure_of_support_eq_univ`,
  `MeasureTheory.support_prod`,
  `MeasureTheory.eLpNorm_top_eq_biSup_support_of_continuous`:
  full topological support characterizations, product-measure supports, and supremal $L^\infty$
  support identities for continuous functions.
- `MeasureTheory.MeasureNetwork`, `MeasureTheory.PolishMetricMeasureSpace`,
  `MeasureTheory.simpleGraphToMeasureNetwork`:
  Polish measure networks `(X, ω_X, μ_X)`, Polish metric measure spaces `(M, d_M, μ_M)`, one-point
  spaces, pseudometric embeddings, finite uniform networks, and finite simple-graph networks.
- `MeasureTheory.MeasureNetwork.StrongIso`,
  `MeasureTheory.MeasureNetwork.AreStronglyIsomorphic`,
  `MeasureTheory.MeasureNetwork.AreWeaklyIsomorphic`:
  strong and weak isomorphisms of measure networks, equivalence relations, and bridge to
  `TauCeti.AreWeaklyIsomorphicKernels`.
- `MeasureTheory.couplings`, `MeasureTheory.transportMaps`, `MeasureTheory.inducedCouplings`,
  `MeasureTheory.mongeEDist`:
  couplings, measure-preserving transport maps, deterministic graph-plan couplings, the Dirac
  mass-splitting obstruction, and classical Monge $p$-distance together with Wasserstein comparison,
  $L^p$ transport-cost identity, and $L^\infty$ support-supremum formulas.

## References

* Facundo Mémoli, Tom Needham, *Comparison Results for Gromov-Wasserstein and Gromov-Monge
  Distances*, arXiv:2212.14123 (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

universe u v w

/-! ### Support, Open Positivity, and Supremal Support Lemmas -/

/-- A measure is positive on nonempty open sets iff its topological support is `Set.univ`. -/
theorem Measure.isOpenPosMeasure_iff_support_eq_univ {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (μ : Measure α) : μ.IsOpenPosMeasure ↔ μ.support = Set.univ := by
  refine ⟨fun _ ↦ Measure.support_eq_univ, fun h ↦ ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩⟩
  have hx' : x ∈ μ.support := h.symm ▸ Set.mem_univ x
  rw [Measure.support_eq_forall_isOpen] at hx'
  exact (hx' U hx hU).ne'

/-- Construct `Measure.IsOpenPosMeasure` from full topological support `μ.support = Set.univ`. -/
theorem isOpenPosMeasure_of_support_eq_univ {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} (h : μ.support = Set.univ) : μ.IsOpenPosMeasure :=
  (Measure.isOpenPosMeasure_iff_support_eq_univ μ).mpr h

/-- The topological support of a product measure with an s-finite second factor is the product of
the topological supports of the factors. -/
theorem support_prod {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite ν] : (μ.prod ν).support = μ.support ×ˢ ν.support := by
  ext ⟨x, y⟩
  have hbasis : (𝓝 (x, y)).HasBasis (fun p : Set α × Set β ↦ p.1 ∈ 𝓝 x ∧ p.2 ∈ 𝓝 y)
      (fun p ↦ p.1 ×ˢ p.2) := by
    rw [nhds_prod_eq]
    exact (𝓝 x).basis_sets.prod (𝓝 y).basis_sets
  rw [hbasis.mem_measureSupport, Set.mem_prod, Measure.mem_support_iff_forall,
    Measure.mem_support_iff_forall]
  simp only [Prod.forall, Measure.prod_prod, ENNReal.mul_pos_iff]
  exact ⟨fun h ↦ ⟨fun U hU ↦ (h U univ ⟨hU, univ_mem⟩).1,
      fun V hV ↦ (h univ V ⟨univ_mem, hV⟩).2⟩,
    fun ⟨hx, hy⟩ U V ⟨hU, hV⟩ ↦ ⟨hx U hU, hy V hV⟩⟩

private theorem essSup_eq_biSup_support_of_continuous {α : Type*} [TopologicalSpace α]
    [HereditarilyLindelofSpace α] [MeasurableSpace α] {f : α → ℝ≥0∞} (hf : Continuous f)
    (μ : Measure α) : essSup f μ = ⨆ x ∈ μ.support, f x := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ ?_)
  · exact essSup_le_of_ae_le _
      ((Filter.eventually_mem_set.mpr Measure.support_mem_ae).mono fun x hx ↦ le_biSup f hx)
  · by_contra! hlt
    have hU : IsOpen {y | essSup f μ < f y} := isOpen_Ioi.preimage hf
    have hpos := (Measure.mem_support_iff_forall x).mp hx _ (hU.mem_nhds hlt)
    have hae := ENNReal.ae_le_essSup (μ := μ) f
    rw [ae_iff] at hae
    exact hpos.ne' (by simpa [not_le] using hae)

/-- For a continuous `ℝ≥0∞`-valued function on a second-countable space, the `L^∞` seminorm equals
the supremum over the topological support of the measure. -/
theorem eLpNorm_top_eq_biSup_support_of_continuous {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {f : α → ℝ≥0∞}
    (hf : Continuous f) (μ : Measure α) : eLpNorm f ⊤ μ = ⨆ x ∈ μ.support, f x := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  simpa only [eNorm_eq_self] using essSup_eq_biSup_support_of_continuous hf μ

/-! ### Measure Networks and Polish Metric Measure Spaces -/

/-- A **measure network** `(X, ω_X, μ_X)` consists of a Polish topological space `X` equipped with
its Borel sigma-algebra, a measurable real-valued network function `ω_X : X × X → ℝ`, and a fully
supported Borel probability measure `μ_X`. -/
structure MeasureNetwork : Type (u + 1) where
  /-- The underlying Polish space carrier. -/
  Carrier : Type u
  /-- The topology on `Carrier`. -/
  [topologicalSpace : TopologicalSpace Carrier]
  /-- The topology on `Carrier` is separable and completely metrizable. -/
  [polishSpace : PolishSpace Carrier]
  /-- The measurable structure on `Carrier`. -/
  [measurableSpace : MeasurableSpace Carrier]
  /-- The measurable structure is the Borel sigma-algebra of the topology. -/
  [borelSpace : BorelSpace Carrier]
  /-- The real-valued network function on pairs of points. -/
  omega : Carrier × Carrier → ℝ
  /-- Joint measurability of the network function. -/
  measurable_omega : Measurable omega
  /-- The Borel probability measure on `Carrier`. -/
  mu : Measure Carrier
  /-- The reference measure has total mass `1`. -/
  [isProbabilityMeasure : IsProbabilityMeasure mu]
  /-- Every nonempty open subset of `Carrier` has positive `mu`-measure (full support). -/
  [isOpenPosMeasure : mu.IsOpenPosMeasure]

attribute [instance] MeasureNetwork.topologicalSpace MeasureNetwork.polishSpace
  MeasureNetwork.measurableSpace MeasureNetwork.borelSpace
  MeasureNetwork.isProbabilityMeasure MeasureNetwork.isOpenPosMeasure

/-- Coercion from a `MeasureNetwork` to its underlying Polish carrier type. -/
instance : CoeSort MeasureNetwork.{u} (Type u) := ⟨MeasureNetwork.Carrier⟩

namespace MeasureNetwork

/-- Every measure network has a nonempty carrier, since it carries a probability measure. -/
instance nonempty (X : MeasureNetwork.{u}) : Nonempty X := Measure.nonempty_of_neZero X.mu

/-- The network function is a.e. strongly measurable with respect to `X.mu.prod X.mu`. -/
theorem aestronglyMeasurable_omega (X : MeasureNetwork.{u}) :
    AEStronglyMeasurable X.omega (X.mu.prod X.mu) := X.measurable_omega.aestronglyMeasurable

@[simp] theorem support_mu_eq_univ (X : MeasureNetwork.{u}) : X.mu.support = Set.univ :=
  Measure.support_eq_univ

section OfSupportEqUniv
variable (α : Type u) [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  (ω : α × α → ℝ) (hω : Measurable ω) (μ : Measure α) [IsProbabilityMeasure μ]
  (hsupp : μ.support = Set.univ)

/-- Construct a `MeasureNetwork` from full-support equality `μ.support = Set.univ`. -/
@[expose, reducible] def ofSupportEqUniv : MeasureNetwork.{u} :=
  let _ : μ.IsOpenPosMeasure := isOpenPosMeasure_of_support_eq_univ hsupp
  { Carrier := α, omega := ω, measurable_omega := hω, mu := μ }

theorem ofSupportEqUniv_carrier : (ofSupportEqUniv α ω hω μ hsupp).Carrier = α := rfl

theorem ofSupportEqUniv_omega : (ofSupportEqUniv α ω hω μ hsupp).omega = ω := rfl

theorem ofSupportEqUniv_mu : (ofSupportEqUniv α ω hω μ hsupp).mu = μ := rfl
end OfSupportEqUniv

/-- The canonical one-point measure network `∗` on `ULift Unit` with Dirac measure and zero
network function. -/
@[expose, reducible] def point : MeasureNetwork.{u} :=
  have _ : PolishSpace (ULift.{u} Unit) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  have _ : (Measure.dirac (ULift.up () : ULift.{u} Unit)).IsOpenPosMeasure :=
    ⟨fun U _ ⟨x, hx⟩ ↦ by
      have hx' : ULift.up () ∈ U := Subsingleton.elim x (ULift.up ()) ▸ hx
      simp [hx']⟩
  { Carrier := ULift.{u} Unit, omega := fun _ ↦ 0, measurable_omega := measurable_const,
    mu := Measure.dirac (ULift.up ()) }

theorem point_omega (q : point.{u} × point.{u}) : point.{u}.omega q = 0 := rfl

theorem point_mu : point.{u}.mu = Measure.dirac (ULift.up ()) := rfl

section OfPseudoMetricSpace
variable (α : Type u) [PseudoMetricSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  (μ : Measure α) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- A Polish pseudometric space with a fully supported Borel probability measure defines a measure
network with network function `dist`. -/
@[expose, reducible] def ofPseudoMetricSpace : MeasureNetwork.{u} :=
  { Carrier := α, omega := fun q ↦ dist q.1 q.2, measurable_omega := continuous_dist.measurable,
    mu := μ }

theorem ofPseudoMetricSpace_omega : (ofPseudoMetricSpace α μ).omega = fun q ↦ dist q.1 q.2 := rfl

theorem ofPseudoMetricSpace_mu : (ofPseudoMetricSpace α μ).mu = μ := rfl
end OfPseudoMetricSpace

section OfFiniteUniform
variable (V : Type u) [Fintype V] [Nonempty V] [TopologicalSpace V] [DiscreteTopology V]
  [MeasurableSpace V] [BorelSpace V] (K : V × V → ℝ)

/-- Any kernel `K : V × V → ℝ` on a nonempty finite discrete vertex type `V` defines a measure
network under the uniform probability measure on `V`. -/
@[expose, reducible] def ofFiniteUniform : MeasureNetwork.{u} :=
  let μ : Measure V := Measure.uniformOfFinset (Finset.univ : Finset V)
  have _ : IsProbabilityMeasure μ := ⟨by
    classical
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true_of_mem, implies_true]
    exact ENNReal.div_self
      (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr Finset.univ_nonempty))
      (ENNReal.natCast_ne_top _)⟩
  have _ : μ.IsOpenPosMeasure := ⟨fun U _ ⟨v, hv⟩ ↦ by
    have hvpos : μ {v} ≠ 0 := by simp [μ, Measure.uniformOfFinset_apply_singleton]
    exact ne_of_gt ((pos_iff_ne_zero.mpr hvpos).trans_le
      (measure_mono (Set.singleton_subset_iff.mpr hv)))⟩
  { Carrier := V, omega := K, measurable_omega := measurable_of_countable K, mu := μ }

theorem ofFiniteUniform_omega : (ofFiniteUniform V K).omega = K := rfl

theorem ofFiniteUniform_mu :
    (ofFiniteUniform V K).mu = Measure.uniformOfFinset (Finset.univ : Finset V) := rfl
end OfFiniteUniform

end MeasureNetwork

section SimpleGraph
variable {V : Type u} [Fintype V] [Nonempty V] [TopologicalSpace V] [DiscreteTopology V]
  [MeasurableSpace V] [BorelSpace V] (G : SimpleGraph V)

/-- A finite simple graph `G` on a nonempty discrete vertex set `V` defines a measure network with
uniform vertex weights and `{0, 1}`-valued adjacency kernel. -/
@[expose, reducible] def simpleGraphToMeasureNetwork : MeasureNetwork.{u} :=
  MeasureNetwork.ofFiniteUniform V
    (fun q ↦ @ite _ (G.Adj q.1 q.2) (Classical.propDecidable _) 1 0)

theorem simpleGraphToMeasureNetwork_omega_eq_one_iff (u v : V) :
    (simpleGraphToMeasureNetwork G).omega (u, v) = 1 ↔ G.Adj u v := by classical simp

theorem simpleGraphToMeasureNetwork_omega_eq_zero_iff (u v : V) :
    (simpleGraphToMeasureNetwork G).omega (u, v) = 0 ↔ ¬ G.Adj u v := by classical simp
end SimpleGraph

/-- A **Polish metric measure space** `(M, d_M, μ_M)` consists of a metric space whose induced
topology is Polish, equipped with its Borel sigma-algebra and a fully supported Borel probability
measure. Completeness of the metric `d_M` is not assumed. -/
structure PolishMetricMeasureSpace : Type (u + 1) where
  /-- The underlying metric carrier. -/
  Carrier : Type u
  /-- The metric structure generating the topology on `Carrier`. -/
  [metricSpace : MetricSpace Carrier]
  /-- The metric topology on `Carrier` is Polish. -/
  [polishSpace : PolishSpace Carrier]
  /-- The measurable structure on `Carrier`. -/
  [measurableSpace : MeasurableSpace Carrier]
  /-- The measurable structure is the Borel sigma-algebra of the metric topology. -/
  [borelSpace : BorelSpace Carrier]
  /-- The Borel probability measure on `Carrier`. -/
  mu : Measure Carrier
  /-- The reference measure has total mass `1`. -/
  [isProbabilityMeasure : IsProbabilityMeasure mu]
  /-- Every nonempty open subset of `Carrier` has positive `mu`-measure (full support). -/
  [isOpenPosMeasure : mu.IsOpenPosMeasure]

attribute [instance] PolishMetricMeasureSpace.metricSpace PolishMetricMeasureSpace.polishSpace
  PolishMetricMeasureSpace.measurableSpace PolishMetricMeasureSpace.borelSpace
  PolishMetricMeasureSpace.isProbabilityMeasure PolishMetricMeasureSpace.isOpenPosMeasure

/-- Coercion from a `PolishMetricMeasureSpace` to its underlying metric carrier type. -/
instance : CoeSort PolishMetricMeasureSpace.{u} (Type u) :=
  ⟨PolishMetricMeasureSpace.Carrier⟩

namespace PolishMetricMeasureSpace

/-- Every Polish metric measure space is nonempty, since it carries a probability measure. -/
instance nonempty (M : PolishMetricMeasureSpace.{u}) : Nonempty M :=
  Measure.nonempty_of_neZero M.mu

@[simp] theorem support_mu_eq_univ (M : PolishMetricMeasureSpace.{u}) : M.mu.support = Set.univ :=
  Measure.support_eq_univ

section OfSupportEqUniv
variable (α : Type u) [MetricSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  (μ : Measure α) [IsProbabilityMeasure μ] (hsupp : μ.support = Set.univ)

/-- Construct a `PolishMetricMeasureSpace` from full-support equality `μ.support = Set.univ`. -/
@[expose, reducible] def ofSupportEqUniv : PolishMetricMeasureSpace.{u} :=
  let _ : μ.IsOpenPosMeasure := isOpenPosMeasure_of_support_eq_univ hsupp
  { Carrier := α, mu := μ }

theorem ofSupportEqUniv_carrier : (ofSupportEqUniv α μ hsupp).Carrier = α := rfl

theorem ofSupportEqUniv_mu : (ofSupportEqUniv α μ hsupp).mu = μ := rfl
end OfSupportEqUniv

/-- View a Polish metric measure space `(M, d_M, μ_M)` as a measure network with `ω = dist`. -/
@[expose, coe, reducible] def toMeasureNetwork (M : PolishMetricMeasureSpace.{u}) :
    MeasureNetwork.{u} :=
  { Carrier := M.Carrier, omega := fun q ↦ dist q.1 q.2,
    measurable_omega := continuous_dist.measurable, mu := M.mu }

/-- Coercion from `PolishMetricMeasureSpace` to `MeasureNetwork`. -/
instance : Coe PolishMetricMeasureSpace.{u} MeasureNetwork.{u} := ⟨toMeasureNetwork⟩

theorem toMeasureNetwork_carrier (M : PolishMetricMeasureSpace.{u}) :
    M.toMeasureNetwork.Carrier = M.Carrier := rfl

theorem toMeasureNetwork_omega (M : PolishMetricMeasureSpace.{u}) :
    M.toMeasureNetwork.omega = fun q ↦ dist q.1 q.2 := rfl

theorem toMeasureNetwork_mu (M : PolishMetricMeasureSpace.{u}) :
    M.toMeasureNetwork.mu = M.mu := rfl

/-- The canonical one-point metric measure space `∗` on `ULift Unit` with Dirac measure. -/
@[expose, reducible] def point : PolishMetricMeasureSpace.{u} :=
  have _ : PolishSpace (ULift.{u} Unit) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  have _ : (Measure.dirac (ULift.up () : ULift.{u} Unit)).IsOpenPosMeasure :=
    ⟨fun U _ ⟨x, hx⟩ ↦ by
      have hx' : ULift.up () ∈ U := Subsingleton.elim x (ULift.up ()) ▸ hx
      simp [hx']⟩
  { Carrier := ULift.{u} Unit, mu := Measure.dirac (ULift.up ()) }

theorem point_mu : point.{u}.mu = Measure.dirac (ULift.up ()) := rfl

theorem point_toMeasureNetwork_omega (q : point.{u} × point.{u}) :
    point.{u}.toMeasureNetwork.omega q = 0 := by simp [Subsingleton.elim q.1 q.2]

end PolishMetricMeasureSpace

/-! ### Strong and Weak Isomorphism of Measure Networks -/

namespace MeasureNetwork

/-- A **strong isomorphism** between measure networks `X` and `Y` is a bijection `e : X ≃ Y` with
`e` and `e.symm` both measure-preserving and `Y.omega (e x, e x') = X.omega (x, x')` everywhere. -/
structure StrongIso (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) where
  /-- The underlying bijection of carriers. -/
  toEquiv : X ≃ Y
  /-- Forward measure preservation `X.mu.map toEquiv = Y.mu`. -/
  measurePreserving_toFun : MeasurePreserving toEquiv X.mu Y.mu
  /-- Inverse measure preservation `Y.mu.map toEquiv.symm = X.mu`. -/
  measurePreserving_invFun : MeasurePreserving toEquiv.symm Y.mu X.mu
  /-- Pointwise preservation of the network function everywhere on `X × X`. -/
  omega_eq : ∀ x x', Y.omega (toEquiv x, toEquiv x') = X.omega (x, x')

namespace StrongIso
section Basic
variable {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} {Z : MeasureNetwork.{w}}

/-- Coercion of a strong isomorphism to a function between carriers. -/
instance : FunLike (X.StrongIso Y) X Y where
  coe f := f.toEquiv
  coe_injective f g h := by cases f; cases g; congr; exact Equiv.ext (congrFun h)

@[simp] theorem coe_toEquiv (f : X.StrongIso Y) : (f.toEquiv : X → Y) = f := rfl

@[ext] theorem ext {f g : X.StrongIso Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- A strong isomorphism is measure-preserving. -/
theorem measurePreserving (f : X.StrongIso Y) : MeasurePreserving f X.mu Y.mu :=
  f.measurePreserving_toFun

@[simp] theorem omega_apply (f : X.StrongIso Y) (x x' : X) :
    Y.omega (f x, f x') = X.omega (x, x') := f.omega_eq x x'

/-- Identity strong isomorphism of a measure network with itself. -/
@[expose] def refl (X : MeasureNetwork.{u}) : X.StrongIso X :=
  ⟨Equiv.refl X, MeasurePreserving.id X.mu, MeasurePreserving.id X.mu, fun _ _ ↦ rfl⟩

@[simp] theorem refl_apply (X : MeasureNetwork.{u}) (x : X) : StrongIso.refl X x = x := rfl

/-- Inverse of a strong isomorphism. -/
@[expose] def symm (f : X.StrongIso Y) : Y.StrongIso X :=
  ⟨f.toEquiv.symm, f.measurePreserving_invFun, f.measurePreserving_toFun, fun y y' ↦ by
    simpa [f.toEquiv.apply_symm_apply] using
      (f.omega_eq (f.toEquiv.symm y) (f.toEquiv.symm y')).symm⟩

@[simp] theorem symm_apply_apply (f : X.StrongIso Y) (x : X) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (f : X.StrongIso Y) (y : Y) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y

/-- Composition of strong isomorphisms. -/
@[expose] def trans (f : X.StrongIso Y) (g : Y.StrongIso Z) : X.StrongIso Z :=
  ⟨f.toEquiv.trans g.toEquiv, g.measurePreserving_toFun.comp f.measurePreserving_toFun,
    f.measurePreserving_invFun.comp g.measurePreserving_invFun,
    fun x x' ↦ (g.omega_eq (f x) (f x')).trans (f.omega_eq x x')⟩

@[simp] theorem trans_apply (f : X.StrongIso Y) (g : Y.StrongIso Z) (x : X) :
    f.trans g x = g (f x) := rfl

/-- Construct a strong isomorphism from a measurable equivalence preserving measure and kernel. -/
@[expose] def ofMeasurableEquiv (e : X ≃ᵐ Y) (hμ : MeasurePreserving e X.mu Y.mu)
    (hω : ∀ x x', Y.omega (e x, e x') = X.omega (x, x')) : X.StrongIso Y :=
  ⟨e.toEquiv, hμ, hμ.symm e, hω⟩

@[simp] theorem ofMeasurableEquiv_apply (e : X ≃ᵐ Y) (hμ : MeasurePreserving e X.mu Y.mu)
    (hω : ∀ x x', Y.omega (e x, e x') = X.omega (x, x')) (x : X) :
    ofMeasurableEquiv e hμ hω x = e x := rfl

end Basic
end StrongIso

/-- Two measure networks `X` and `Y` are **strongly isomorphic** if `Nonempty (X.StrongIso Y)`. -/
@[expose] def AreStronglyIsomorphic (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) : Prop :=
  Nonempty (X.StrongIso Y)

theorem areStronglyIsomorphic_def (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    X.AreStronglyIsomorphic Y = Nonempty (X.StrongIso Y) := rfl

theorem areStronglyIsomorphic_iff {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} :
    X.AreStronglyIsomorphic Y ↔
      ∃ e : X ≃ Y, MeasurePreserving e X.mu Y.mu ∧ MeasurePreserving e.symm Y.mu X.mu ∧
        ∀ x x', Y.omega (e x, e x') = X.omega (x, x') :=
  ⟨fun ⟨f⟩ ↦ ⟨f.toEquiv, f.measurePreserving_toFun, f.measurePreserving_invFun, f.omega_eq⟩,
    fun ⟨e, h₁, h₂, hω⟩ ↦ ⟨⟨e, h₁, h₂, hω⟩⟩⟩

/-- Strong isomorphism of measure networks is reflexive. -/
theorem AreStronglyIsomorphic.refl (X : MeasureNetwork.{u}) : X.AreStronglyIsomorphic X :=
  ⟨StrongIso.refl X⟩

/-- Strong isomorphism of measure networks is symmetric. -/
theorem AreStronglyIsomorphic.symm {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (h : X.AreStronglyIsomorphic Y) : Y.AreStronglyIsomorphic X := let ⟨f⟩ := h; ⟨f.symm⟩

/-- Strong isomorphism of measure networks is transitive. -/
theorem AreStronglyIsomorphic.trans {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    {Z : MeasureNetwork.{w}} (hXY : X.AreStronglyIsomorphic Y) (hYZ : Y.AreStronglyIsomorphic Z) :
    X.AreStronglyIsomorphic Z := let ⟨f⟩ := hXY; let ⟨g⟩ := hYZ; ⟨f.trans g⟩

/-- Measure networks `X` and `Y` are **weakly isomorphic** if there exists a Borel probability
space `(Z, μ_Z)` with measure-preserving maps `φ_X : Z → X` and `φ_Y : Z → Y` such that
`X.omega (φ_X z, φ_X z') = Y.omega (φ_Y z, φ_Y z')` for `μ_Z ⊗ μ_Z`-almost every `(z, z')`. -/
@[expose] def AreWeaklyIsomorphic (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) : Prop :=
  ∃ (Z : Type (max u v)) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
    (μZ : Measure Z) (_ : IsProbabilityMeasure μZ) (φX : Z → X) (φY : Z → Y),
    MeasurePreserving φX μZ X.mu ∧ MeasurePreserving φY μZ Y.mu ∧
    ∀ᵐ q ∂(μZ.prod μZ), X.omega (φX q.1, φX q.2) = Y.omega (φY q.1, φY q.2)

theorem areWeaklyIsomorphic_def (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) :
    X.AreWeaklyIsomorphic Y =
      ∃ (Z : Type (max u v)) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
        (μZ : Measure Z) (_ : IsProbabilityMeasure μZ) (φX : Z → X) (φY : Z → Y),
        MeasurePreserving φX μZ X.mu ∧ MeasurePreserving φY μZ Y.mu ∧
        ∀ᵐ q ∂(μZ.prod μZ), X.omega (φX q.1, φX q.2) = Y.omega (φY q.1, φY q.2) := rfl

/-- Weak isomorphism of measure networks is equivalent to `TauCeti.AreWeaklyIsomorphicKernels`. -/
@[simp, grind =]
theorem areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) :
    X.AreWeaklyIsomorphic Y ↔ TauCeti.AreWeaklyIsomorphicKernels X.mu X.omega Y.mu Y.omega := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Z, _, _, _, μZ, _, φX, φY, hX, hY, hae⟩
    exact TauCeti.areWeaklyIsomorphicKernels_of_common_parametrization hX hY
      X.aestronglyMeasurable_omega Y.aestronglyMeasurable_omega hae
  · obtain ⟨π, hπ, hae⟩ := h.exists_isCoupling
    exact ⟨X × Y, inferInstance, inferInstance, inferInstance, π, hπ.isProbabilityMeasure,
      Prod.fst, Prod.snd, hπ.measurePreserving_fst, hπ.measurePreserving_snd, hae⟩

/-- Weak isomorphism of measure networks is reflexive. -/
theorem AreWeaklyIsomorphic.refl (X : MeasureNetwork.{u}) : X.AreWeaklyIsomorphic X :=
  (areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels X X).mpr
    (TauCeti.areWeaklyIsomorphicKernels_refl X.aestronglyMeasurable_omega)

/-- Weak isomorphism of measure networks is symmetric. -/
theorem AreWeaklyIsomorphic.symm {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (h : X.AreWeaklyIsomorphic Y) : Y.AreWeaklyIsomorphic X := by
  rw [areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels] at h ⊢
  exact h.symm

/-- Weak isomorphism of measure networks is transitive. -/
theorem AreWeaklyIsomorphic.trans {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    {Z : MeasureNetwork.{w}} (hXY : X.AreWeaklyIsomorphic Y) (hYZ : Y.AreWeaklyIsomorphic Z) :
    X.AreWeaklyIsomorphic Z := by
  rw [areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels] at hXY hYZ ⊢
  exact hXY.trans hYZ X.aestronglyMeasurable_omega Z.aestronglyMeasurable_omega

/-- Every strong isomorphism induces a weak isomorphism of measure networks. -/
theorem StrongIso.areWeaklyIsomorphic {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (f : X.StrongIso Y) : X.AreWeaklyIsomorphic Y := by
  rw [areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels]
  have hω : X.omega = Y.omega ∘ Prod.map f f := funext fun ⟨x, x'⟩ ↦ (f.omega_apply x x').symm
  rw [hω]
  exact TauCeti.areWeaklyIsomorphicKernels_comp_prodMap f.measurePreserving
    Y.aestronglyMeasurable_omega

/-- Strongly isomorphic measure networks are weakly isomorphic. -/
theorem AreStronglyIsomorphic.areWeaklyIsomorphic {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (h : X.AreStronglyIsomorphic Y) : X.AreWeaklyIsomorphic Y := let ⟨f⟩ := h; f.areWeaklyIsomorphic

end MeasureNetwork

/-! ### Couplings, Transport Maps, and Classical Wasserstein & Monge Distances -/

section Couplings
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The collection `C(μ, ν)` of all couplings of `μ` and `ν`. -/
@[expose] def couplings (μ : Measure α) (ν : Measure β) : Set (Measure (α × β)) :=
  {π | TauCeti.IsCoupling π μ ν}

theorem couplings_def (μ : Measure α) (ν : Measure β) :
    couplings μ ν = {π | TauCeti.IsCoupling π μ ν} := rfl

@[simp, grind =] theorem mem_couplings_iff {μ : Measure α} {ν : Measure β} {π : Measure (α × β)} :
    π ∈ couplings μ ν ↔ TauCeti.IsCoupling π μ ν := Iff.rfl

/-- For probability measures `μ` and `ν`, `C(μ, ν)` is always nonempty via `μ.prod ν`. -/
theorem couplings_nonempty (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] : (couplings μ ν).Nonempty := ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩

/-- The collection `T(μ, ν)` of all measure-preserving mappings from `(α, μ)` to `(β, ν)`. -/
@[expose] def transportMaps (μ : Measure α) (ν : Measure β) : Set (α → β) :=
  {φ | MeasurePreserving φ μ ν}

theorem transportMaps_def (μ : Measure α) (ν : Measure β) :
    transportMaps μ ν = {φ | MeasurePreserving φ μ ν} := rfl

@[simp, grind =] theorem mem_transportMaps_iff {μ : Measure α} {ν : Measure β} {φ : α → β} :
    φ ∈ transportMaps μ ν ↔ MeasurePreserving φ μ ν := Iff.rfl

/-- The collection `T_#(μ, ν) = {π_φ | φ ∈ T(μ, ν)}` of couplings induced by transport maps. -/
@[expose] def inducedCouplings (μ : Measure α) (ν : Measure β) : Set (Measure (α × β)) :=
  (fun φ ↦ TauCeti.graphPlan φ μ) '' transportMaps μ ν

theorem inducedCouplings_def (μ : Measure α) (ν : Measure β) :
    inducedCouplings μ ν = (fun φ ↦ TauCeti.graphPlan φ μ) '' transportMaps μ ν := rfl

@[simp, grind =] theorem mem_inducedCouplings_iff {μ : Measure α} {ν : Measure β}
    {π : Measure (α × β)} :
    π ∈ inducedCouplings μ ν ↔ ∃ φ, MeasurePreserving φ μ ν ∧ TauCeti.graphPlan φ μ = π := Iff.rfl

/-- Induced couplings are couplings: `T_#(μ, ν) ⊆ C(μ, ν)`. -/
theorem inducedCouplings_subset_couplings (μ : Measure α) (ν : Measure β) :
    inducedCouplings μ ν ⊆ couplings μ ν := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact TauCeti.isCoupling_graphPlan hφ.hasLaw

private theorem dirac_singleton_of_ne [MeasurableSingletonClass β] {a b : β} (h : a ≠ b) :
    (Measure.dirac a : Measure β) {b} = 0 := by
  rw [Measure.dirac_apply' a (measurableSet_singleton b),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h)]

/-- No measure-preserving map exists from `δ_{x₀}` to `(1/2)(δ_{y₀} + δ_{y₁})` when `y₀ ≠ y₁`. -/
theorem not_measurePreserving_dirac_twoPoint [MeasurableSingletonClass β] (x₀ : α) {y₀ y₁ : β}
    (hy : y₀ ≠ y₁) (φ : α → β) :
    ¬ MeasurePreserving φ (Measure.dirac x₀)
        ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac y₀ + Measure.dirac y₁)) := by
  intro hφ
  have hmap := congrArg (fun m : Measure β ↦ m {y₀}) hφ.map_eq
  have hy₀ : (Measure.dirac y₀ : Measure β) {y₀} = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton y₀)
  have hy₁ : (Measure.dirac y₁ : Measure β) {y₀} = 0 := dirac_singleton_of_ne hy.symm
  rw [Measure.map_dirac' hφ.measurable, smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul,
    hy₀, hy₁, add_zero, mul_one] at hmap
  by_cases h0 : φ x₀ = y₀
  · rw [h0, hy₀] at hmap
    have htwo := congrArg (· * (2 : ℝ≥0∞)) hmap
    rw [one_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at htwo
    norm_num at htwo
  · rw [dirac_singleton_of_ne h0] at hmap
    exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hmap.symm

/-- `T(δ_{x₀}, (1/2)(δ_{y₀} + δ_{y₁})) = ∅` when `y₀ ≠ y₁`. -/
theorem transportMaps_dirac_twoPoint_eq_empty [MeasurableSingletonClass β] (x₀ : α) {y₀ y₁ : β}
    (hy : y₀ ≠ y₁) :
    transportMaps (Measure.dirac x₀) ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac y₀ + Measure.dirac y₁)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (not_measurePreserving_dirac_twoPoint x₀ hy)

/-- `T_#(δ_{x₀}, (1/2)(δ_{y₀} + δ_{y₁})) = ∅` when `y₀ ≠ y₁`. -/
theorem inducedCouplings_dirac_twoPoint_eq_empty [MeasurableSingletonClass β] (x₀ : α) {y₀ y₁ : β}
    (hy : y₀ ≠ y₁) :
    inducedCouplings (Measure.dirac x₀)
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac y₀ + Measure.dirac y₁)) = ∅ := by
  rw [inducedCouplings_def, transportMaps_dirac_twoPoint_eq_empty x₀ hy, Set.image_empty]

end Couplings

section ClassicalMonge
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]

/-- The classical **Monge `p`-distance** `M_p(μ, ν)` between measures `μ` and `ν` on `Z`, defined
as `⨅ φ ∈ T(μ, ν), ‖d_Z‖_{L^p(π_φ)}` (and `⊤` when no measure-preserving map exists). -/
@[expose] def mongeEDist (p : ℝ≥0∞) (μ ν : Measure Z) : ℝ≥0∞ :=
  ⨅ (φ : Z → Z) (_ : MeasurePreserving φ μ ν),
    eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ)

theorem mongeEDist_def (p : ℝ≥0∞) (μ ν : Measure Z) :
    mongeEDist p μ ν = ⨅ (φ : Z → Z) (_ : MeasurePreserving φ μ ν),
      eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ) := rfl

/-- Every measure-preserving map `φ` bounds `mongeEDist` from above. -/
theorem mongeEDist_le {p : ℝ≥0∞} {μ ν : Measure Z} {φ : Z → Z} (hφ : MeasurePreserving φ μ ν) :
    mongeEDist p μ ν ≤ eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ) :=
  iInf₂_le φ hφ

/-- A bound valid on every measure-preserving map bounds `mongeEDist` from below. -/
theorem le_mongeEDist {p a : ℝ≥0∞} {μ ν : Measure Z}
    (h : ∀ φ, MeasurePreserving φ μ ν →
      a ≤ eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ)) :
    a ≤ mongeEDist p μ ν := le_iInf₂ h

theorem mongeEDist_lt_iff {p a : ℝ≥0∞} {μ ν : Measure Z} :
    mongeEDist p μ ν < a ↔ ∃ φ, MeasurePreserving φ μ ν ∧
      eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ) < a := by
  simp only [mongeEDist_def, iInf_lt_iff, exists_prop]

/-- `mongeEDist p μ ν` equals the infimum of `‖d_Z‖_{L^p(π)}` over `π ∈ inducedCouplings μ ν`. -/
theorem mongeEDist_eq_iInf_inducedCouplings (p : ℝ≥0∞) (μ ν : Measure Z) :
    mongeEDist p μ ν = ⨅ π ∈ inducedCouplings μ ν, eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p π := by
  rw [mongeEDist_def, inducedCouplings_def, iInf_image]
  rfl

/-- `W_p(μ, ν) ≤ M_p(μ, ν)` for all `p, μ, ν`. -/
theorem wassersteinEDist_le_mongeEDist (p : ℝ≥0∞) (μ ν : Measure Z) :
    TauCeti.wassersteinEDist p μ ν ≤ mongeEDist p μ ν :=
  le_mongeEDist fun _ hφ ↦ TauCeti.wassersteinEDist_le (TauCeti.isCoupling_graphPlan hφ.hasLaw) p

variable [SecondCountableTopology Z] [OpensMeasurableSpace Z]

/-- The `L^p` ground-distance norm of `graphPlan φ μ` equals `‖z ↦ edist z (φ z)‖_{L^p(μ)}`. -/
theorem eLpNorm_edist_graphPlan {μ : Measure Z} {φ : Z → Z} (hφ : AEMeasurable φ μ) (p : ℝ≥0∞) :
    eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) p (TauCeti.graphPlan φ μ) =
      eLpNorm (fun z ↦ edist z (φ z)) p μ := by
  rw [TauCeti.graphPlan_def,
    eLpNorm_map_measure measurable_edist.aestronglyMeasurable (TauCeti.aemeasurable_prodMk_self hφ)]
  rfl

/-- On a second-countable Borel-compatible pseudometric space, `mongeEDist p μ ν` simplifies to
`⨅ φ ∈ T(μ, ν), ‖z ↦ edist z (φ z)‖_{L^p(μ)}`. -/
theorem mongeEDist_eq_iInf_eLpNorm (p : ℝ≥0∞) (μ ν : Measure Z) :
    mongeEDist p μ ν =
      ⨅ (φ : Z → Z) (_ : MeasurePreserving φ μ ν), eLpNorm (fun z ↦ edist z (φ z)) p μ := by
  rw [mongeEDist_def]
  exact iInf_congr fun φ ↦ iInf_congr fun hφ ↦ eLpNorm_edist_graphPlan hφ.aemeasurable p

/-- For `0 < p < ⊤` (in particular `1 ≤ p < ⊤`), `mongeEDist p μ ν ^ p.toReal` equals
`TauCeti.mongeCost (edist ^ p.toReal) μ ν`. -/
theorem mongeEDist_rpow_eq_mongeCost {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) (μ ν : Measure Z) :
    mongeEDist p μ ν ^ p.toReal =
      TauCeti.mongeCost (fun z : Z × Z ↦ edist z.1 z.2 ^ p.toReal) μ ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [mongeEDist_eq_iInf_eLpNorm, ← ENNReal.orderIsoRpow_apply p.toReal hr, OrderIso.map_iInf]
  simp_rw [OrderIso.map_iInf, ENNReal.orderIsoRpow_apply]
  have hcost (φ : Z → Z) (hφ : AEMeasurable φ μ) :
      eLpNorm (fun z ↦ edist z (φ z)) p μ ^ p.toReal =
        TauCeti.transportMapCost (fun z : Z × Z ↦ edist z.1 z.2 ^ p.toReal) μ φ := by
    have hm : AEMeasurable (fun z ↦ edist z (φ z)) μ :=
      measurable_edist.comp_aemeasurable (aemeasurable_id.prodMk hφ)
    rw [TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp hm, TauCeti.transportMapCost_def]
  refine le_antisymm (TauCeti.le_mongeCost fun φ hφ ↦ ?_) (le_iInf₂ fun φ hφ ↦ ?_)
  · let ψ : Z → Z := hφ.aemeasurable.mk φ
    have hmp : MeasurePreserving ψ μ ν :=
      ⟨hφ.aemeasurable.measurable_mk,
        (Measure.map_congr hφ.aemeasurable.ae_eq_mk).symm.trans hφ.map_eq⟩
    calc (⨅ (f : Z → Z) (_ : MeasurePreserving f μ ν),
          eLpNorm (fun z ↦ edist z (f z)) p μ ^ p.toReal)
        ≤ eLpNorm (fun z ↦ edist z (ψ z)) p μ ^ p.toReal := iInf₂_le ψ hmp
      _ = TauCeti.transportMapCost (fun z : Z × Z ↦ edist z.1 z.2 ^ p.toReal) μ ψ :=
          hcost ψ hmp.aemeasurable
      _ = TauCeti.transportMapCost (fun z : Z × Z ↦ edist z.1 z.2 ^ p.toReal) μ φ :=
          TauCeti.transportMapCost_congr hφ.aemeasurable.ae_eq_mk.symm _
  · rw [hcost φ hφ.aemeasurable]
    exact TauCeti.mongeCost_le_transportMapCost hφ.hasLaw _

/-- At `p = ⊤`, `‖d_Z‖_{L^∞(π)} = ⨆ z ∈ π.support, edist z.1 z.2`. -/
theorem eLpNorm_edist_top_eq_iSup_support (π : Measure (Z × Z)) :
    eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) ⊤ π = ⨆ z ∈ π.support, edist z.1 z.2 :=
  eLpNorm_top_eq_biSup_support_of_continuous continuous_edist π

/-- Support-supremum formula for `W_∞(μ, ν)`: `⨅ π ∈ C(μ, ν), ⨆ z ∈ π.support, edist z.1 z.2`. -/
theorem wassersteinEDist_top_eq_iInf_iSup_support (μ ν : Measure Z) :
    TauCeti.wassersteinEDist ⊤ μ ν =
      ⨅ (π : Measure (Z × Z)) (_ : TauCeti.IsCoupling π μ ν), ⨆ z ∈ π.support, edist z.1 z.2 := by
  rw [TauCeti.wassersteinEDist_top measurable_edist]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ ?_
  rw [← eLpNorm_exponent_top measurable_edist.aestronglyMeasurable,
    eLpNorm_edist_top_eq_iSup_support]

/-- Support-supremum formula for `M_∞(μ, ν)` over `graphPlan φ μ`. -/
theorem mongeEDist_top_eq_iInf_iSup_support (μ ν : Measure Z) :
    mongeEDist ⊤ μ ν = ⨅ (φ : Z → Z) (_ : MeasurePreserving φ μ ν),
      ⨆ z ∈ (TauCeti.graphPlan φ μ).support, edist z.1 z.2 := by
  rw [mongeEDist_def]
  exact iInf_congr fun φ ↦ iInf_congr fun _ ↦ eLpNorm_edist_top_eq_iSup_support _

end ClassicalMonge

end MeasureTheory
