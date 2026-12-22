module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Continuity, Sequential Compactness, and Berge's Maximum Theorem for Set-Valued Maps

This module develops topological regularity properties of set-valued maps (correspondences)
$G : X \to \mathcal{P}(Z)$ relative to a constraint set $S \subseteq X$, their single-valued and
sequential characterizations, and Berge's parametric maximum and minimum theorems:

- Closed-valued, compact-valued, graph-closed (globally and on $S$), and locally bounded
  correspondences, together with metric-ball characterizations of local boundedness and closed-value
  inheritance in Hausdorff targets.
- Pointwise and domain-wide upper continuity, lower continuity, and set continuity relative to
  $S \subseteq X$, equivalences with `UpperHemicontinuousWithinAt`, `UpperHemicontinuousOn`,
  `LowerHemicontinuousWithinAt`, and `LowerHemicontinuousOn`, continuity of constant
  correspondences, and coincidence with single-valued `ContinuousWithinAt` and `ContinuousOn` for
  singleton correspondences $x \mapsto \{g(x)\}$.
- Sequential compactness of correspondences (`IsSeqCompactMapAt`, `IsSeqCompactMapOn`), its metric
  equivalence with upper continuity plus compact values, sufficient conditions from local
  boundedness and closed graph into proper pseudometric spaces, and the separation witness
  $G(x) = [0, \infty)$ on $\mathbb{R}$.
- Parametric optimal value functions (`parametricMax`, `parametricMin`) and solution correspondences
  (`parametricArgmax`, `parametricArgmin`), Weierstrass attainment and compactness on compact
  fibers, sign duality, and Berge's maximum and minimum theorems on $S \subseteq X$ and on $X$.

## Main declarations

- `PaperLib.VariationalAnalysis.IsClosedValuedOn`,
  `PaperLib.VariationalAnalysis.IsCompactValuedOn`,
  `PaperLib.VariationalAnalysis.IsGraphClosed`, `PaperLib.VariationalAnalysis.IsGraphClosedOn`,
  `PaperLib.VariationalAnalysis.IsLocallyBoundedAt`,
  `PaperLib.VariationalAnalysis.IsLocallyBoundedOn`.
- `PaperLib.VariationalAnalysis.IsUpperContinuousAt`,
  `PaperLib.VariationalAnalysis.IsUpperContinuousOn`,
  `PaperLib.VariationalAnalysis.IsLowerContinuousAt`,
  `PaperLib.VariationalAnalysis.IsLowerContinuousOn`,
  `PaperLib.VariationalAnalysis.IsSetContinuousAt`,
  `PaperLib.VariationalAnalysis.IsSetContinuousOn`,
  `PaperLib.VariationalAnalysis.IsSeqCompactMapAt`,
  `PaperLib.VariationalAnalysis.IsSeqCompactMapOn`.
- `PaperLib.VariationalAnalysis.isUpperContinuousAt_singleton_iff`,
  `PaperLib.VariationalAnalysis.isLowerContinuousAt_singleton_iff`,
  `PaperLib.VariationalAnalysis.isSetContinuousAt_singleton_iff`,
  `PaperLib.VariationalAnalysis.isSetContinuousOn_singleton_iff`,
  `PaperLib.VariationalAnalysis.isSeqCompactMapAt_iff_isUpperContinuousAt_and_isCompact`,
  `PaperLib.VariationalAnalysis.isSeqCompactMapOn_iff_isUpperContinuousOn_and_isCompactValuedOn`,
  `PaperLib.VariationalAnalysis.IsSeqCompactMapOn.isGraphClosedOn`,
  `PaperLib.VariationalAnalysis.isSeqCompactMapAt_of_isLocallyBoundedAt_of_isGraphClosedOn`,
  `PaperLib.VariationalAnalysis.isSeqCompactMapAt_of_isLocallyBoundedAt_of_isGraphClosed`.
- `PaperLib.VariationalAnalysis.parametricMax`, `PaperLib.VariationalAnalysis.parametricArgmax`,
  `PaperLib.VariationalAnalysis.parametricMin`, `PaperLib.VariationalAnalysis.parametricArgmin`,
  `PaperLib.VariationalAnalysis.continuousOn_parametricMax`,
  `PaperLib.VariationalAnalysis.berge_maximum_on`, `PaperLib.VariationalAnalysis.berge_maximum`,
  `PaperLib.VariationalAnalysis.continuousOn_parametricMin`,
  `PaperLib.VariationalAnalysis.berge_minimum_on`, `PaperLib.VariationalAnalysis.berge_minimum`.

## References

- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  Springer, 2014, doi:10.1007/978-3-662-03961-8.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.
- G. Y. Chen and J. Jahn, *Optimality conditions for set-valued optimization problems*,
  Mathematical Methods of Operations Research (1998), doi:10.1007/s001860050021.
- E. Hernández and L. Rodríguez-Marín, *Nonconvex scalarization in set optimization with
  set-valued maps*, Journal of Mathematical Analysis and Applications (2006),
  doi:10.1016/j.jmaa.2006.01.033.
* Kuntal Som, Thirumulanathan D, Joydeep Dutta, *Bilevel Programming Problems: A view through
  Set-valued Optimization*, arXiv:2510.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.VariationalAnalysis

open Filter Set Topology

/-! ### 1. Regularity Definitions for Set-Valued Maps -/

section FiberRegularity

variable {X Z : Type*} [TopologicalSpace Z]

/-- A set-valued map $G : X \to \mathcal{P}(Z)$ into a topological space $Z$ is *closed-valued* on
$S \subseteq X$ if $G(x)$ is closed in $Z$ for every $x \in S$. -/
@[expose] def IsClosedValuedOn (S : Set X) (G : X → Set Z) : Prop := ∀ x ∈ S, IsClosed (G x)

lemma isClosedValuedOn_def (S : Set X) (G : X → Set Z) :
    IsClosedValuedOn S G = ∀ x ∈ S, IsClosed (G x) := rfl

@[grind =] lemma isClosedValuedOn_iff {S : Set X} {G : X → Set Z} :
    IsClosedValuedOn S G ↔ ∀ x ∈ S, IsClosed (G x) := Iff.rfl

/-- Closed-valuedness is monotone under shrinking the domain subset $S_1 \subseteq S_2$. -/
theorem IsClosedValuedOn.mono {S₁ S₂ : Set X} {G : X → Set Z}
    (h : IsClosedValuedOn S₂ G) (hS : S₁ ⊆ S₂) : IsClosedValuedOn S₁ G := fun x hx ↦ h x (hS hx)

/-- A set-valued map $G : X \to \mathcal{P}(Z)$ into a topological space $Z$ is *compact-valued* on
$S \subseteq X$ if $G(x)$ is compact in $Z$ for every $x \in S$. -/
@[expose] def IsCompactValuedOn (S : Set X) (G : X → Set Z) : Prop := ∀ x ∈ S, IsCompact (G x)

lemma isCompactValuedOn_def (S : Set X) (G : X → Set Z) :
    IsCompactValuedOn S G = ∀ x ∈ S, IsCompact (G x) := rfl

@[grind =] lemma isCompactValuedOn_iff {S : Set X} {G : X → Set Z} :
    IsCompactValuedOn S G ↔ ∀ x ∈ S, IsCompact (G x) := Iff.rfl

/-- Compact-valuedness is monotone under shrinking the domain subset $S_1 \subseteq S_2$. -/
theorem IsCompactValuedOn.mono {S₁ S₂ : Set X} {G : X → Set Z}
    (h : IsCompactValuedOn S₂ G) (hS : S₁ ⊆ S₂) : IsCompactValuedOn S₁ G := fun x hx ↦ h x (hS hx)

/-- Into a Hausdorff space $Z$, every correspondence compact-valued on $S$ is closed-valued on
$S$. -/
theorem IsCompactValuedOn.isClosedValuedOn [T2Space Z] {S : Set X} {G : X → Set Z}
    (h : IsCompactValuedOn S G) : IsClosedValuedOn S G := fun x hx ↦ (h x hx).isClosed

end FiberRegularity

section GraphRegularity

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Between topological spaces $X$ and $Z$, a set-valued map $G : X \to \mathcal{P}(Z)$ is
*graph-closed* if $\mathrm{graph}(G) = \{(x, y) \in X \times Z \mid y \in G(x)\}$ is closed in
$X \times Z$. -/
@[expose] def IsGraphClosed (G : X → Set Z) : Prop := IsClosed (SetValuedMap.graph G)

lemma isGraphClosed_def (G : X → Set Z) : IsGraphClosed G = IsClosed (SetValuedMap.graph G) := rfl

@[simp, grind =] lemma isGraphClosed_iff {G : X → Set Z} :
    IsGraphClosed G ↔ IsClosed (SetValuedMap.graph G) := Iff.rfl

/-- Between topological spaces $X$ and $Z$, a set-valued map $G : X \to \mathcal{P}(Z)$ is
*graph-closed on $S \subseteq X$* if $\{(x, y) \in S \times Z \mid y \in G(x)\}$ is closed in
$S \times Z$ equipped with the subspace product topology. -/
@[expose] def IsGraphClosedOn (S : Set X) (G : X → Set Z) : Prop :=
  IsClosed {p : ↥S × Z | p.2 ∈ G p.1}

lemma isGraphClosedOn_def (S : Set X) (G : X → Set Z) :
    IsGraphClosedOn S G = IsClosed {p : ↥S × Z | p.2 ∈ G p.1} := rfl

@[simp, grind =] lemma isGraphClosedOn_iff {S : Set X} {G : X → Set Z} :
    IsGraphClosedOn S G ↔ IsClosed {p : ↥S × Z | p.2 ∈ G p.1} := Iff.rfl

/-- Every globally graph-closed correspondence $G : X \to \mathcal{P}(Z)$ is graph-closed on any
subset $S \subseteq X$. -/
theorem IsGraphClosed.isGraphClosedOn {G : X → Set Z} (h : IsGraphClosed G) (S : Set X) :
    IsGraphClosedOn S G := by
  rw [isGraphClosedOn_iff]
  have hpre : {p : ↥S × Z | p.2 ∈ G p.1} =
      Prod.map (Subtype.val : ↥S → X) id ⁻¹' SetValuedMap.graph G := by ext ⟨x, z⟩; simp
  exact hpre ▸ h.preimage (continuous_subtypeVal.prodMap continuous_id)

/-- If $G : X \to \mathcal{P}(Z)$ is graph-closed on $S \subseteq X$, $x_n \in S$ converges to
$x_0 \in S$, $y_n \in G(x_n)$ for all $n \in \mathbb{N}$, and $y_n \to y_0$ in $Z$, then
$y_0 \in G(x_0)$. -/
theorem IsGraphClosedOn.mem_of_tendsto {S : Set X} {G : X → Set Z} {x₀ : X} {y₀ : Z}
    {x : ℕ → X} {y : ℕ → Z} (hG : IsGraphClosedOn S G) (hx₀ : x₀ ∈ S) (hx : ∀ n, x n ∈ S)
    (htx : Tendsto x atTop (𝓝 x₀)) (hy : ∀ n, y n ∈ G (x n)) (hty : Tendsto y atTop (𝓝 y₀)) :
    y₀ ∈ G x₀ := by
  have htp : Tendsto (fun n ↦ ((⟨x n, hx n⟩ : ↥S), y n)) atTop (𝓝 (⟨x₀, hx₀⟩, y₀)) :=
    (tendsto_subtype_rng.mpr htx).prodMk_nhds hty
  have hp : ((⟨x₀, hx₀⟩ : ↥S), y₀) ∈ {p : ↥S × Z | p.2 ∈ G p.1} :=
    (isGraphClosedOn_iff.mp hG).mem_of_tendsto htp (Eventually.of_forall fun n ↦ hy n)
  exact hp

/-- If $G : X \to \mathcal{P}(Z)$ is globally graph-closed, $x_n \to x_0$ in $X$,
$y_n \in G(x_n)$ for all $n \in \mathbb{N}$, and $y_n \to y_0$ in $Z$, then $y_0 \in G(x_0)$. -/
theorem IsGraphClosed.mem_of_tendsto {G : X → Set Z} {x₀ : X} {y₀ : Z} {x : ℕ → X} {y : ℕ → Z}
    (hG : IsGraphClosed G) (htx : Tendsto x atTop (𝓝 x₀)) (hy : ∀ n, y n ∈ G (x n))
    (hty : Tendsto y atTop (𝓝 y₀)) : y₀ ∈ G x₀ :=
  (hG.isGraphClosedOn univ).mem_of_tendsto (mem_univ x₀) (fun n ↦ mem_univ (x n)) htx hy hty

/-- Every correspondence $G : X \to \mathcal{P}(Z)$ that is graph-closed on $S \subseteq X$ is
closed-valued on $S$. -/
theorem IsGraphClosedOn.isClosedValuedOn {S : Set X} {G : X → Set Z} (hG : IsGraphClosedOn S G) :
    IsClosedValuedOn S G :=
  fun x hx ↦ hG.preimage (f := fun z : Z ↦ ((⟨x, hx⟩ : ↥S), z))
    (continuous_const.prodMk continuous_id)

end GraphRegularity

section LocalBoundedness

variable {X Z : Type*} [TopologicalSpace X] [Bornology Z]

/-- From a topological space $X$ to a bornological space $Z$, a correspondence
$G : X \to \mathcal{P}(Z)$ is *locally bounded at $x_0$* relative to $S \subseteq X$ if $x_0 \in S$
and there exists $U \in \mathcal{N}(x_0)$ such that $\bigcup_{x \in U \cap S} G(x)$ is bounded. -/
@[expose] def IsLocallyBoundedAt (S : Set X) (G : X → Set Z) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∃ U ∈ 𝓝 x₀, Bornology.IsBounded (⋃ x ∈ U ∩ S, G x)

lemma isLocallyBoundedAt_def (S : Set X) (G : X → Set Z) (x₀ : X) :
    IsLocallyBoundedAt S G x₀ =
      (x₀ ∈ S ∧ ∃ U ∈ 𝓝 x₀, Bornology.IsBounded (⋃ x ∈ U ∩ S, G x)) := rfl

@[grind =] lemma isLocallyBoundedAt_iff {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsLocallyBoundedAt S G x₀ ↔
      x₀ ∈ S ∧ ∃ U ∈ 𝓝 x₀, Bornology.IsBounded (⋃ x ∈ U ∩ S, G x) := Iff.rfl

/-- A correspondence $G : X \to \mathcal{P}(Z)$ is *locally bounded on $S \subseteq X$* if it is
locally bounded at every $x_0 \in S$. -/
@[expose] def IsLocallyBoundedOn (S : Set X) (G : X → Set Z) : Prop :=
  ∀ x₀ ∈ S, IsLocallyBoundedAt S G x₀

lemma isLocallyBoundedOn_def (S : Set X) (G : X → Set Z) :
    IsLocallyBoundedOn S G = ∀ x₀ ∈ S, IsLocallyBoundedAt S G x₀ := rfl

@[grind =] lemma isLocallyBoundedOn_iff {S : Set X} {G : X → Set Z} :
    IsLocallyBoundedOn S G ↔ ∀ x₀ ∈ S, IsLocallyBoundedAt S G x₀ := Iff.rfl

end LocalBoundedness

section MetricLocalBoundedness

variable {X Z : Type*} [PseudoMetricSpace X] [Bornology Z]

/-- On a pseudometric domain $X$, a correspondence $G : X \to \mathcal{P}(Z)$ is locally bounded at
$x_0$ relative to $S$ if and only if $x_0 \in S$ and there exists $\varepsilon > 0$ such that
$\bigcup_{x \in B(x_0, \varepsilon) \cap S} G(x)$ is bounded in $Z$. -/
theorem isLocallyBoundedAt_iff_exists_ball {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsLocallyBoundedAt S G x₀ ↔
      x₀ ∈ S ∧ ∃ ε > 0, Bornology.IsBounded (⋃ x ∈ Metric.ball x₀ ε ∩ S, G x) := by
  rw [isLocallyBoundedAt_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨ε, hε, hbdd⟩ ↦
    ⟨Metric.ball x₀ ε, Metric.ball_mem_nhds x₀ hε, hbdd⟩⟩
  rintro ⟨U, hU, hbdd⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨ε, hε, hbdd.subset (biUnion_mono (inter_subset_inter_left S hball) fun _ _ ↦ Subset.rfl)⟩

/-- On a pseudometric domain $X$, a correspondence $G : X \to \mathcal{P}(Z)$ is locally bounded on
$S$ if and only if every $x_0 \in S$ admits $\varepsilon > 0$ such that
$\bigcup_{x \in B(x_0, \varepsilon) \cap S} G(x)$ is bounded in $Z$. -/
theorem isLocallyBoundedOn_iff_exists_ball {S : Set X} {G : X → Set Z} :
    IsLocallyBoundedOn S G ↔
      ∀ x₀ ∈ S, ∃ ε > 0, Bornology.IsBounded (⋃ x ∈ Metric.ball x₀ ε ∩ S, G x) := by
  rw [isLocallyBoundedOn_iff]
  refine forall₂_congr fun x₀ hx₀ ↦ ?_
  rw [isLocallyBoundedAt_iff_exists_ball, and_iff_right hx₀]

end MetricLocalBoundedness

section SetContinuityAndSeqCompact

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Between topological spaces $X$ and $Z$, a set-valued map $G : X \to \mathcal{P}(Z)$ is *upper
continuous at $x_0$* relative to $S \subseteq X$ if $x_0 \in S$ and for every open $V \subseteq Z$
with $G(x_0) \subseteq V$, there exists $U \in \mathcal{N}(x_0)$ with $G(x) \subseteq V$ for all
$x \in U \cap S$. -/
@[expose] def IsUpperContinuousAt (S : Set X) (G : X → Set Z) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∀ V : Set Z, IsOpen V → G x₀ ⊆ V → ∃ U ∈ 𝓝 x₀, ∀ x ∈ U ∩ S, G x ⊆ V

lemma isUpperContinuousAt_def (S : Set X) (G : X → Set Z) (x₀ : X) :
    IsUpperContinuousAt S G x₀ =
      (x₀ ∈ S ∧ ∀ V : Set Z, IsOpen V → G x₀ ⊆ V → ∃ U ∈ 𝓝 x₀, ∀ x ∈ U ∩ S, G x ⊆ V) := rfl

@[grind =] lemma isUpperContinuousAt_iff {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsUpperContinuousAt S G x₀ ↔
      x₀ ∈ S ∧ ∀ V : Set Z, IsOpen V → G x₀ ⊆ V → ∃ U ∈ 𝓝 x₀, ∀ x ∈ U ∩ S, G x ⊆ V := Iff.rfl

/-- Equivalence between `IsUpperContinuousAt` and membership in $S$ together with Mathlib's
`UpperHemicontinuousWithinAt`. -/
theorem isUpperContinuousAt_iff_upperHemicontinuousWithinAt {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsUpperContinuousAt S G x₀ ↔ x₀ ∈ S ∧ UpperHemicontinuousWithinAt G S x₀ := by
  rw [isUpperContinuousAt_iff, upperHemicontinuousWithinAt_iff_forall_isOpen]
  refine and_congr_right fun _ ↦ forall₃_congr fun V _ _ ↦ ?_
  rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨fun ⟨U, hU, hsub⟩ ↦ ⟨U, hU, fun x hx ↦ hsub x hx⟩,
    fun ⟨U, hU, hsub⟩ ↦ ⟨U, hU, fun x hx ↦ hsub hx⟩⟩

/-- A set-valued map $G : X \to \mathcal{P}(Z)$ is *upper continuous on $S \subseteq X$* if it is
upper continuous at every $x_0 \in S$. -/
@[expose] def IsUpperContinuousOn (S : Set X) (G : X → Set Z) : Prop :=
  ∀ x₀ ∈ S, IsUpperContinuousAt S G x₀

lemma isUpperContinuousOn_def (S : Set X) (G : X → Set Z) :
    IsUpperContinuousOn S G = ∀ x₀ ∈ S, IsUpperContinuousAt S G x₀ := rfl

@[grind =] lemma isUpperContinuousOn_iff {S : Set X} {G : X → Set Z} :
    IsUpperContinuousOn S G ↔ ∀ x₀ ∈ S, IsUpperContinuousAt S G x₀ := Iff.rfl

/-- Equivalence between `IsUpperContinuousOn S G` and Mathlib's `UpperHemicontinuousOn G S`. -/
theorem isUpperContinuousOn_iff_upperHemicontinuousOn {S : Set X} {G : X → Set Z} :
    IsUpperContinuousOn S G ↔ UpperHemicontinuousOn G S := by
  rw [isUpperContinuousOn_iff, UpperHemicontinuousOn]
  refine forall₂_congr fun x₀ hx₀ ↦ ?_
  rw [isUpperContinuousAt_iff_upperHemicontinuousWithinAt, and_iff_right hx₀]

/-- Between topological spaces $X$ and $Z$, a set-valued map $G : X \to \mathcal{P}(Z)$ is *lower
continuous at $x_0$* relative to $S \subseteq X$ if $x_0 \in S$ and for every open $V \subseteq Z$
meeting $G(x_0)$, there exists $U \in \mathcal{N}(x_0)$ such that $G(x) \cap V \neq \emptyset$ for
all $x \in U \cap S$. -/
@[expose] def IsLowerContinuousAt (S : Set X) (G : X → Set Z) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∀ V : Set Z, IsOpen V → (G x₀ ∩ V).Nonempty → ∃ U ∈ 𝓝 x₀, ∀ x ∈ U ∩ S, (G x ∩ V).Nonempty

lemma isLowerContinuousAt_def (S : Set X) (G : X → Set Z) (x₀ : X) :
    IsLowerContinuousAt S G x₀ = (x₀ ∈ S ∧ ∀ V : Set Z, IsOpen V → (G x₀ ∩ V).Nonempty →
      ∃ U ∈ 𝓝 x₀, ∀ x ∈ U ∩ S, (G x ∩ V).Nonempty) := rfl

@[grind =] lemma isLowerContinuousAt_iff {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsLowerContinuousAt S G x₀ ↔ x₀ ∈ S ∧ ∀ V : Set Z, IsOpen V → (G x₀ ∩ V).Nonempty →
      ∃ U ∈ 𝓝 x₀, ∀ x ∈ U ∩ S, (G x ∩ V).Nonempty := Iff.rfl

/-- Equivalence between `IsLowerContinuousAt` and membership in $S$ together with Mathlib's
`LowerHemicontinuousWithinAt`. -/
theorem isLowerContinuousAt_iff_lowerHemicontinuousWithinAt {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsLowerContinuousAt S G x₀ ↔ x₀ ∈ S ∧ LowerHemicontinuousWithinAt G S x₀ := by
  rw [isLowerContinuousAt_iff, lowerHemicontinuousWithinAt_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun V _ _ ↦ ?_
  rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨fun ⟨U, hU, hsub⟩ ↦ ⟨U, hU, fun x hx ↦ hsub x hx⟩,
    fun ⟨U, hU, hsub⟩ ↦ ⟨U, hU, fun x hx ↦ hsub hx⟩⟩

/-- A set-valued map $G : X \to \mathcal{P}(Z)$ is *lower continuous on $S \subseteq X$* if it is
lower continuous at every $x_0 \in S$. -/
@[expose] def IsLowerContinuousOn (S : Set X) (G : X → Set Z) : Prop :=
  ∀ x₀ ∈ S, IsLowerContinuousAt S G x₀

lemma isLowerContinuousOn_def (S : Set X) (G : X → Set Z) :
    IsLowerContinuousOn S G = ∀ x₀ ∈ S, IsLowerContinuousAt S G x₀ := rfl

@[grind =] lemma isLowerContinuousOn_iff {S : Set X} {G : X → Set Z} :
    IsLowerContinuousOn S G ↔ ∀ x₀ ∈ S, IsLowerContinuousAt S G x₀ := Iff.rfl

/-- Equivalence between `IsLowerContinuousOn S G` and Mathlib's `LowerHemicontinuousOn G S`. -/
theorem isLowerContinuousOn_iff_lowerHemicontinuousOn {S : Set X} {G : X → Set Z} :
    IsLowerContinuousOn S G ↔ LowerHemicontinuousOn G S := by
  rw [isLowerContinuousOn_iff, LowerHemicontinuousOn]
  refine forall₂_congr fun x₀ hx₀ ↦ ?_
  rw [isLowerContinuousAt_iff_lowerHemicontinuousWithinAt, and_iff_right hx₀]

/-- A set-valued map $G : X \to \mathcal{P}(Z)$ is *continuous at $x_0$* relative to $S \subseteq X$
if it is both upper continuous and lower continuous at $x_0$ relative to $S$. -/
@[expose] def IsSetContinuousAt (S : Set X) (G : X → Set Z) (x₀ : X) : Prop :=
  IsUpperContinuousAt S G x₀ ∧ IsLowerContinuousAt S G x₀

lemma isSetContinuousAt_def (S : Set X) (G : X → Set Z) (x₀ : X) :
    IsSetContinuousAt S G x₀ = (IsUpperContinuousAt S G x₀ ∧ IsLowerContinuousAt S G x₀) := rfl

@[simp, grind =] lemma isSetContinuousAt_iff {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsSetContinuousAt S G x₀ ↔ IsUpperContinuousAt S G x₀ ∧ IsLowerContinuousAt S G x₀ := Iff.rfl

/-- A set-valued map $G : X \to \mathcal{P}(Z)$ is *continuous on $S \subseteq X$* if it is
continuous at every $x_0 \in S$. -/
@[expose] def IsSetContinuousOn (S : Set X) (G : X → Set Z) : Prop :=
  ∀ x₀ ∈ S, IsSetContinuousAt S G x₀

lemma isSetContinuousOn_def (S : Set X) (G : X → Set Z) :
    IsSetContinuousOn S G = ∀ x₀ ∈ S, IsSetContinuousAt S G x₀ := rfl

@[grind =] lemma isSetContinuousOn_iff {S : Set X} {G : X → Set Z} :
    IsSetContinuousOn S G ↔ ∀ x₀ ∈ S, IsSetContinuousAt S G x₀ := Iff.rfl

/-- Set continuity on $S$ is equivalent to the conjunction of upper continuity on $S$ and lower
continuity on $S$. -/
theorem isSetContinuousOn_iff_and {S : Set X} {G : X → Set Z} :
    IsSetContinuousOn S G ↔ IsUpperContinuousOn S G ∧ IsLowerContinuousOn S G := by
  simp only [isSetContinuousOn_iff, isSetContinuousAt_iff, isUpperContinuousOn_iff,
    isLowerContinuousOn_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
    fun ⟨hu, hl⟩ x hx ↦ ⟨hu x hx, hl x hx⟩⟩

/-- Equivalence between `IsSetContinuousOn S G` and `UpperHemicontinuousOn G S ∧
LowerHemicontinuousOn G S`. -/
theorem isSetContinuousOn_iff_hemicontinuousOn {S : Set X} {G : X → Set Z} :
    IsSetContinuousOn S G ↔ UpperHemicontinuousOn G S ∧ LowerHemicontinuousOn G S := by
  rw [isSetContinuousOn_iff_and, isUpperContinuousOn_iff_upperHemicontinuousOn,
    isLowerContinuousOn_iff_lowerHemicontinuousOn]

/-- Any constant correspondence $x \mapsto C$ is upper continuous on $S$. -/
theorem isUpperContinuousOn_const (S : Set X) (C : Set Z) : IsUpperContinuousOn S (fun _ ↦ C) :=
  isUpperContinuousOn_iff_upperHemicontinuousOn.mpr UpperHemicontinuousOn.const

/-- Any constant correspondence $x \mapsto C$ is lower continuous on $S$. -/
theorem isLowerContinuousOn_const (S : Set X) (C : Set Z) : IsLowerContinuousOn S (fun _ ↦ C) :=
  isLowerContinuousOn_iff_lowerHemicontinuousOn.mpr LowerHemicontinuousOn.const

/-- Any constant correspondence $x \mapsto C$ is set-continuous on $S$. -/
theorem isSetContinuousOn_const (S : Set X) (C : Set Z) : IsSetContinuousOn S (fun _ ↦ C) :=
  isSetContinuousOn_iff_and.mpr ⟨isUpperContinuousOn_const S C, isLowerContinuousOn_const S C⟩

/-- Between topological spaces $X$ and $Z$, a set-valued map $G : X \to \mathcal{P}(Z)$ is
*sequentially compact at $x_0$* relative to $S \subseteq X$ if $x_0 \in S$ and for every sequence
$x_n \in S$ converging to $x_0$ and every $y_n \in G(x_n)$, some subsequence of $(y_n)$ converges
to a point $y_0 \in G(x_0)$. -/
@[expose] def IsSeqCompactMapAt (S : Set X) (G : X → Set Z) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∀ (x : ℕ → X) (y : ℕ → Z), (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 x₀) →
    (∀ n, y n ∈ G (x n)) → ∃ y₀ ∈ G x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y₀)

lemma isSeqCompactMapAt_def (S : Set X) (G : X → Set Z) (x₀ : X) :
    IsSeqCompactMapAt S G x₀ = (x₀ ∈ S ∧ ∀ (x : ℕ → X) (y : ℕ → Z), (∀ n, x n ∈ S) →
      Tendsto x atTop (𝓝 x₀) → (∀ n, y n ∈ G (x n)) →
      ∃ y₀ ∈ G x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y₀)) := rfl

@[grind =] lemma isSeqCompactMapAt_iff {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsSeqCompactMapAt S G x₀ ↔ x₀ ∈ S ∧ ∀ (x : ℕ → X) (y : ℕ → Z), (∀ n, x n ∈ S) →
      Tendsto x atTop (𝓝 x₀) → (∀ n, y n ∈ G (x n)) →
      ∃ y₀ ∈ G x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y₀) := Iff.rfl

/-- A set-valued map $G : X \to \mathcal{P}(Z)$ is *sequentially compact on $S \subseteq X$* if it
is sequentially compact at every $x_0 \in S$. -/
@[expose] def IsSeqCompactMapOn (S : Set X) (G : X → Set Z) : Prop :=
  ∀ x₀ ∈ S, IsSeqCompactMapAt S G x₀

lemma isSeqCompactMapOn_def (S : Set X) (G : X → Set Z) :
    IsSeqCompactMapOn S G = ∀ x₀ ∈ S, IsSeqCompactMapAt S G x₀ := rfl

@[grind =] lemma isSeqCompactMapOn_iff {S : Set X} {G : X → Set Z} :
    IsSeqCompactMapOn S G ↔ ∀ x₀ ∈ S, IsSeqCompactMapAt S G x₀ := Iff.rfl

end SetContinuityAndSeqCompact

/-! ### 2. Single-Valued Coincidence -/

section SingletonContinuity

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- For a single-valued map $g : X \to Z$, the singleton correspondence $x \mapsto \{g(x)\}$ is
upper continuous at $x_0$ relative to $S$ if and only if $x_0 \in S$ and $g$ is continuous within
$S$ at $x_0$. -/
theorem isUpperContinuousAt_singleton_iff {S : Set X} {g : X → Z} {x₀ : X} :
    IsUpperContinuousAt S (fun x ↦ {g x}) x₀ ↔ x₀ ∈ S ∧ ContinuousWithinAt g S x₀ := by
  rw [isUpperContinuousAt_iff_upperHemicontinuousWithinAt,
    upperHemicontinuousWithinAt_singleton_iff]

/-- For a single-valued map $g : X \to Z$, the singleton correspondence $x \mapsto \{g(x)\}$ is
lower continuous at $x_0$ relative to $S$ if and only if $x_0 \in S$ and $g$ is continuous within
$S$ at $x_0$. -/
theorem isLowerContinuousAt_singleton_iff {S : Set X} {g : X → Z} {x₀ : X} :
    IsLowerContinuousAt S (fun x ↦ {g x}) x₀ ↔ x₀ ∈ S ∧ ContinuousWithinAt g S x₀ := by
  rw [isLowerContinuousAt_iff_lowerHemicontinuousWithinAt,
    lowerHemicontinuousWithinAt_singleton_iff]

/-- For a single-valued map $g : X \to Z$, the singleton correspondence $x \mapsto \{g(x)\}$ is
set-continuous at $x_0$ relative to $S$ if and only if $x_0 \in S$ and $g$ is continuous within $S$
at $x_0$. -/
theorem isSetContinuousAt_singleton_iff {S : Set X} {g : X → Z} {x₀ : X} :
    IsSetContinuousAt S (fun x ↦ {g x}) x₀ ↔ x₀ ∈ S ∧ ContinuousWithinAt g S x₀ := by
  rw [isSetContinuousAt_iff, isUpperContinuousAt_singleton_iff, isLowerContinuousAt_singleton_iff,
    and_self]

/-- For a single-valued map $g : X \to Z$, the singleton correspondence $x \mapsto \{g(x)\}$ is
upper continuous on $S$ if and only if $g$ is continuous on $S$. -/
theorem isUpperContinuousOn_singleton_iff {S : Set X} {g : X → Z} :
    IsUpperContinuousOn S (fun x ↦ {g x}) ↔ ContinuousOn g S := by
  rw [isUpperContinuousOn_iff_upperHemicontinuousOn, upperHemicontinuousOn_singleton_iff]

/-- For a single-valued map $g : X \to Z$, the singleton correspondence $x \mapsto \{g(x)\}$ is
lower continuous on $S$ if and only if $g$ is continuous on $S$. -/
theorem isLowerContinuousOn_singleton_iff {S : Set X} {g : X → Z} :
    IsLowerContinuousOn S (fun x ↦ {g x}) ↔ ContinuousOn g S := by
  rw [isLowerContinuousOn_iff_lowerHemicontinuousOn, lowerHemicontinuousOn_singleton_iff]

/-- For a single-valued map $g : X \to Z$, the singleton correspondence $x \mapsto \{g(x)\}$ is
set-continuous on $S$ if and only if $g$ is continuous on $S$. -/
theorem isSetContinuousOn_singleton_iff {S : Set X} {g : X → Z} :
    IsSetContinuousOn S (fun x ↦ {g x}) ↔ ContinuousOn g S := by
  rw [isSetContinuousOn_iff_hemicontinuousOn, upperHemicontinuousOn_singleton_iff,
    lowerHemicontinuousOn_singleton_iff, and_self]

end SingletonContinuity

/-! ### 3. Sequential Compactness Characterizations and Separation Witness -/

section SeqCompactCharacterizations

private def strictMonoMajorant (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (strictMonoMajorant N k + 1) (N (k + 1))

private lemma strictMono_strictMonoMajorant (N : ℕ → ℕ) :
    StrictMono (strictMonoMajorant N) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (strictMonoMajorant N k)) (le_max_left _ _)

private lemma le_strictMonoMajorant (N : ℕ → ℕ) (k : ℕ) :
    N k ≤ strictMonoMajorant N k := by
  cases k <;> simp [strictMonoMajorant]

/-- Between a pseudometric domain $X$ and a metric target $Z$, a correspondence
$G : X \to \mathcal{P}(Z)$ is sequentially compact at $x_0$ relative to $S \subseteq X$ if and only
if $G$ is upper continuous at $x_0$ relative to $S$ and $G(x_0)$ is compact in $Z$. -/
theorem isSeqCompactMapAt_iff_isUpperContinuousAt_and_isCompact {X Z : Type*}
    [PseudoMetricSpace X] [MetricSpace Z] {S : Set X} {G : X → Set Z} {x₀ : X} :
    IsSeqCompactMapAt S G x₀ ↔ IsUpperContinuousAt S G x₀ ∧ IsCompact (G x₀) := by
  refine ⟨fun h ↦ ?_, fun ⟨huhc, hcomp⟩ ↦ ?_⟩
  · rcases isSeqCompactMapAt_iff.mp h with ⟨hx₀, hseq⟩
    have hcomp : IsCompact (G x₀) :=
      IsSeqCompact.isCompact fun y hy ↦ hseq (fun _ ↦ x₀) y (fun _ ↦ hx₀) tendsto_const_nhds hy
    refine ⟨⟨hx₀, fun V hV hGV ↦ ?_⟩, hcomp⟩
    by_contra! hnot
    have hex : ∀ n : ℕ, ∃ x' : X, x' ∈ Metric.ball x₀ ((1 : ℝ) / ((n : ℝ) + 1)) ∩ S ∧
        ∃ y' ∈ G x', y' ∉ V := fun n ↦ by
      have hball : Metric.ball x₀ ((1 : ℝ) / ((n : ℝ) + 1)) ∈ 𝓝 x₀ :=
        Metric.ball_mem_nhds x₀ (by positivity)
      obtain ⟨x', hx', hnot_sub⟩ := hnot _ hball
      obtain ⟨y', hy'G, hy'V⟩ := not_subset.mp hnot_sub
      exact ⟨x', hx', y', hy'G, hy'V⟩
    choose x hx y hyG hyV using hex
    have htx : Tendsto x atTop (𝓝 x₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (Metric.mem_ball.mp (hx n).1).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨y₀, hy₀G, φ, _, hty⟩ := hseq x y (fun n ↦ (hx n).2) htx hyG
    have hy₀_compl : y₀ ∈ Vᶜ :=
      hV.isClosed_compl.mem_of_tendsto hty (Eventually.of_forall fun k ↦ hyV (φ k))
    exact hy₀_compl (hGV hy₀G)
  · rcases isUpperContinuousAt_iff.mp huhc with ⟨hx₀, hopen⟩
    refine ⟨hx₀, fun x y hx htx hy ↦ ?_⟩
    rcases (G x₀).eq_empty_or_nonempty with hG_empty | _
    · obtain ⟨U, hU, hU_sub⟩ := hopen ∅ isOpen_empty (by simp [hG_empty])
      obtain ⟨n, hn⟩ := (htx.eventually hU).exists
      exact False.elim (hU_sub (x n) ⟨hn, hx n⟩ (hy n))
    · let V : ℕ → Set Z := fun k ↦ ⋃ z ∈ G x₀, Metric.ball z ((1 : ℝ) / ((k : ℝ) + 1))
      have hexN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, y n ∈ V k := fun k ↦ by
        obtain ⟨U, hU, hU_sub⟩ := hopen (V k) (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
          (fun z hz ↦ mem_biUnion hz (Metric.mem_ball_self (by positivity)))
        obtain ⟨N, hN⟩ := eventually_atTop.mp (htx.eventually hU)
        exact ⟨N, fun n hn ↦ hU_sub (x n) ⟨hN n hn, hx n⟩ (hy n)⟩
      choose N hN using hexN
      let ψ := strictMonoMajorant N
      have hψ_mono : StrictMono ψ := strictMono_strictMonoMajorant N
      have hyψ : ∀ k, ∃ z ∈ G x₀, dist (y (ψ k)) z < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
        simpa [V, Metric.mem_ball] using hN k (ψ k) (le_strictMonoMajorant N k)
      choose z hzG hdist using hyψ
      obtain ⟨y₀, hy₀G, θ, hθ_mono, htz⟩ := hcomp.isSeqCompact hzG
      refine ⟨y₀, hy₀G, ψ ∘ θ, hψ_mono.comp hθ_mono, ?_⟩
      rw [tendsto_iff_dist_tendsto_zero]
      have h_upper : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) + dist (z (θ k)) y₀)
          atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
          (tendsto_iff_dist_tendsto_zero.mp htz)
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h_upper
      have hkθ : ((k : ℝ) + 1) ≤ ((θ k : ℝ) + 1) := by
        exact_mod_cast Nat.succ_le_succ (hθ_mono.id_le k)
      have h_inv : (1 : ℝ) / ((θ k : ℝ) + 1) ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hkθ
      calc
        dist (y (ψ (θ k))) y₀ ≤ dist (y (ψ (θ k))) (z (θ k)) + dist (z (θ k)) y₀ :=
          dist_triangle _ _ _
        _ ≤ (1 : ℝ) / ((θ k : ℝ) + 1) + dist (z (θ k)) y₀ := add_le_add_left (hdist (θ k)).le _
        _ ≤ (1 : ℝ) / ((k : ℝ) + 1) + dist (z (θ k)) y₀ := add_le_add_left h_inv _

/-- Between a pseudometric domain $X$ and a metric target $Z$, a correspondence
$G : X \to \mathcal{P}(Z)$ is sequentially compact on $S \subseteq X$ if and only if $G$ is upper
continuous on $S$ and compact-valued on $S$. -/
theorem isSeqCompactMapOn_iff_isUpperContinuousOn_and_isCompactValuedOn {X Z : Type*}
    [PseudoMetricSpace X] [MetricSpace Z] {S : Set X} {G : X → Set Z} :
    IsSeqCompactMapOn S G ↔ IsUpperContinuousOn S G ∧ IsCompactValuedOn S G := by
  simp only [isSeqCompactMapOn_iff, isSeqCompactMapAt_iff_isUpperContinuousAt_and_isCompact,
    isUpperContinuousOn_iff, isCompactValuedOn_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
    fun ⟨hu, hc⟩ x hx ↦ ⟨hu x hx, hc x hx⟩⟩

/-- Between a pseudometric domain $X$ and a metric target $Z$, every correspondence
$G : X \to \mathcal{P}(Z)$ that is sequentially compact on $S \subseteq X$ is graph-closed on
$S$. -/
theorem IsSeqCompactMapOn.isGraphClosedOn {X Z : Type*}
    [PseudoMetricSpace X] [MetricSpace Z] {S : Set X} {G : X → Set Z}
    (h : IsSeqCompactMapOn S G) : IsGraphClosedOn S G := by
  rw [isGraphClosedOn_iff]
  refine IsSeqClosed.isClosed fun p p₀ hp htp ↦ ?_
  have htx : Tendsto (fun n ↦ (p n).1.val) atTop (𝓝 p₀.1.val) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt.tendsto.comp htp
  have htz : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p₀.2) :=
    continuous_snd.continuousAt.tendsto.comp htp
  obtain ⟨y', hy'G, φ, hφ_mono, htz'⟩ :=
    (h p₀.1.val p₀.1.property).2 (fun n ↦ (p n).1.val) (fun n ↦ (p n).2)
      (fun n ↦ (p n).1.property) htx hp
  have heq : p₀.2 = y' := tendsto_nhds_unique (htz.comp hφ_mono.tendsto_atTop) htz'
  simpa [heq] using hy'G

/-- Let $X$ be a topological space and let $Z$ be a proper pseudometric space. If
$G : X \to \mathcal{P}(Z)$ is locally bounded at $x_0$ relative to $S \subseteq X$ and graph-closed
on $S$, then $G$ is sequentially compact at $x_0$ relative to $S$. -/
theorem isSeqCompactMapAt_of_isLocallyBoundedAt_of_isGraphClosedOn {X Z : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Z] [ProperSpace Z]
    {S : Set X} {G : X → Set Z} {x₀ : X}
    (hbdd : IsLocallyBoundedAt S G x₀) (hclosed : IsGraphClosedOn S G) :
    IsSeqCompactMapAt S G x₀ := by
  rcases isLocallyBoundedAt_iff.mp hbdd with ⟨hx₀, U, hU, hbU⟩
  refine ⟨hx₀, fun x y hx htx hy ↦ ?_⟩
  let B : Set Z := ⋃ x' ∈ U ∩ S, G x'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htx.eventually hU)
  have hy_mem : ∀ k : ℕ, y (k + N) ∈ closure B := fun k ↦
    subset_closure (mem_biUnion ⟨hN (k + N) (Nat.le_add_left N k), hx (k + N)⟩ (hy (k + N)))
  obtain ⟨y₀, _, ψ, hψ_mono, htyψ⟩ := hbU.isCompact_closure.isSeqCompact hy_mem
  let φ : ℕ → ℕ := fun k ↦ ψ k + N
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N
  have hy₀G : y₀ ∈ G x₀ :=
    hclosed.mem_of_tendsto hx₀ (fun k ↦ hx (φ k)) (htx.comp hφ_mono.tendsto_atTop)
      (fun k ↦ hy (φ k)) htyψ
  exact ⟨y₀, hy₀G, φ, hφ_mono, htyψ⟩

/-- Let $X$ be a topological space and let $Z$ be a proper pseudometric space. If
$G : X \to \mathcal{P}(Z)$ is locally bounded at $x_0$ relative to $S \subseteq X$ and globally
graph-closed, then $G$ is sequentially compact at $x_0$ relative to $S$. -/
theorem isSeqCompactMapAt_of_isLocallyBoundedAt_of_isGraphClosed {X Z : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Z] [ProperSpace Z]
    {S : Set X} {G : X → Set Z} {x₀ : X}
    (hbdd : IsLocallyBoundedAt S G x₀) (hclosed : IsGraphClosed G) :
    IsSeqCompactMapAt S G x₀ :=
  isSeqCompactMapAt_of_isLocallyBoundedAt_of_isGraphClosedOn hbdd (hclosed.isGraphClosedOn S)

/-- Let $X$ be a topological space and let $Z$ be a proper pseudometric space. If
$G : X \to \mathcal{P}(Z)$ is locally bounded on $S \subseteq X$ and graph-closed on $S$, then $G$
is sequentially compact on $S$. -/
theorem isSeqCompactMapOn_of_isLocallyBoundedOn_of_isGraphClosedOn {X Z : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Z] [ProperSpace Z] {S : Set X} {G : X → Set Z}
    (hbdd : IsLocallyBoundedOn S G) (hclosed : IsGraphClosedOn S G) :
    IsSeqCompactMapOn S G :=
  fun x₀ hx₀ ↦ isSeqCompactMapAt_of_isLocallyBoundedAt_of_isGraphClosedOn (hbdd x₀ hx₀) hclosed

/-- Let $X$ be a topological space and let $Z$ be a proper pseudometric space. If
$G : X \to \mathcal{P}(Z)$ is locally bounded on $S \subseteq X$ and globally graph-closed, then
$G$ is sequentially compact on $S$. -/
theorem isSeqCompactMapOn_of_isLocallyBoundedOn_of_isGraphClosed {X Z : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Z] [ProperSpace Z] {S : Set X} {G : X → Set Z}
    (hbdd : IsLocallyBoundedOn S G) (hclosed : IsGraphClosed G) :
    IsSeqCompactMapOn S G :=
  isSeqCompactMapOn_of_isLocallyBoundedOn_of_isGraphClosedOn hbdd (hclosed.isGraphClosedOn S)

/-- The constant half-line correspondence $G(x) = [0, \infty)$ on $\mathbb{R}$ is set-continuous. -/
theorem isSetContinuousOn_univ_const_Ici_zero :
    IsSetContinuousOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) :=
  isSetContinuousOn_const Set.univ (Set.Ici (0 : ℝ))

/-- The constant half-line correspondence $G(x) = [0, \infty)$ on $\mathbb{R}$ is closed-valued. -/
theorem isClosedValuedOn_univ_const_Ici_zero :
    IsClosedValuedOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) :=
  fun _ _ ↦ isClosed_Ici

/-- The constant half-line correspondence $G(x) = [0, \infty)$ on $\mathbb{R}$ is globally
graph-closed. -/
theorem isGraphClosed_const_Ici_zero :
    IsGraphClosed (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) := by
  rw [isGraphClosed_iff]
  have hpre : SetValuedMap.graph (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) =
      Prod.snd ⁻¹' Set.Ici (0 : ℝ) := by ext ⟨_, _⟩; simp
  exact hpre ▸ isClosed_Ici.preimage continuous_snd

/-- The closed half-line $[0, \infty) \subseteq \mathbb{R}$ is not compact. -/
theorem not_isCompact_Ici_zero : ¬ IsCompact (Set.Ici (0 : ℝ)) := by
  intro h
  obtain ⟨M, hM⟩ := h.bddAbove
  have hmem : max M 0 + 1 ∈ Set.Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ max M 0 + 1; linarith [le_max_right M 0]
  linarith [hM hmem, le_max_left M 0]

/-- The constant half-line correspondence $G(x) = [0, \infty)$ on $\mathbb{R}$ is not
compact-valued. -/
theorem not_isCompactValuedOn_univ_const_Ici_zero :
    ¬ IsCompactValuedOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) :=
  fun h ↦ not_isCompact_Ici_zero (h 0 (mem_univ 0))

/-- At every $x_0 \in \mathbb{R}$, the constant half-line correspondence $G(x) = [0, \infty)$ on
$\mathbb{R}$ is not locally bounded relative to $\mathbb{R}$. -/
theorem not_isLocallyBoundedAt_univ_const_Ici_zero (x₀ : ℝ) :
    ¬ IsLocallyBoundedAt Set.univ (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) x₀ := by
  intro h
  rcases isLocallyBoundedAt_iff.mp h with ⟨_, U, hU, hbdd⟩
  have hbdd_Ici : Bornology.IsBounded (Set.Ici (0 : ℝ)) :=
    hbdd.subset fun _ hy ↦ mem_biUnion (x := x₀) ⟨mem_of_mem_nhds hU, mem_univ x₀⟩ hy
  exact not_isCompact_Ici_zero ((isClosed_Ici (α := ℝ)).closure_eq ▸ hbdd_Ici.isCompact_closure)

/-- At every $x_0 \in \mathbb{R}$, the constant half-line correspondence $G(x) = [0, \infty)$ on
$\mathbb{R}$ is not sequentially compact relative to $\mathbb{R}$. -/
theorem not_isSeqCompactMapAt_univ_const_Ici_zero (x₀ : ℝ) :
    ¬ IsSeqCompactMapAt Set.univ (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) x₀ := by
  rw [isSeqCompactMapAt_iff_isUpperContinuousAt_and_isCompact]
  exact fun ⟨_, hc⟩ ↦ not_isCompact_Ici_zero hc

/-- The constant half-line correspondence $G(x) = [0, \infty)$ on $\mathbb{R}$ is not sequentially
compact. -/
theorem not_isSeqCompactMapOn_univ_const_Ici_zero :
    ¬ IsSeqCompactMapOn (Set.univ : Set ℝ) (fun _ : ℝ ↦ Set.Ici (0 : ℝ)) :=
  fun h ↦ not_isSeqCompactMapAt_univ_const_Ici_zero 0 (h 0 (mem_univ 0))

end SeqCompactCharacterizations

/-! ### 4. Parametric Berge Maximum and Minimum Theorems -/

section ParametricDefsAndDuality

variable {X Y : Type*}

/-- Parametric supremum value function $m(x) = \sup \{h(x, y) \mid y \in \gamma(x)\}$. -/
@[expose] noncomputable def parametricMax (γ : X → Set Y) (h : X × Y → ℝ) (x : X) : ℝ :=
  sSup ((fun y ↦ h (x, y)) '' γ x)

lemma parametricMax_def (γ : X → Set Y) (h : X × Y → ℝ) :
    parametricMax γ h = fun x ↦ sSup ((fun y ↦ h (x, y)) '' γ x) := rfl

@[simp, grind =] lemma parametricMax_apply (γ : X → Set Y) (h : X × Y → ℝ) (x : X) :
    parametricMax γ h x = sSup ((fun y ↦ h (x, y)) '' γ x) := rfl

/-- Parametric maximizer correspondence $M(x) = \{y \in \gamma(x) \mid h(x, y) = m(x)\}$. -/
@[expose] def parametricArgmax (γ : X → Set Y) (h : X × Y → ℝ) (x : X) : Set Y :=
  {y ∈ γ x | h (x, y) = parametricMax γ h x}

lemma parametricArgmax_def (γ : X → Set Y) (h : X × Y → ℝ) (x : X) :
    parametricArgmax γ h x = {y ∈ γ x | h (x, y) = parametricMax γ h x} := rfl

@[simp, grind =] lemma mem_parametricArgmax_iff {γ : X → Set Y} {h : X × Y → ℝ} {x : X} {y : Y} :
    y ∈ parametricArgmax γ h x ↔ y ∈ γ x ∧ h (x, y) = parametricMax γ h x := Iff.rfl

/-- Parametric infimum value function $n(x) = \inf \{f(x, y) \mid y \in \gamma(x)\}$. -/
@[expose] noncomputable def parametricMin (γ : X → Set Y) (f : X × Y → ℝ) (x : X) : ℝ :=
  sInf ((fun y ↦ f (x, y)) '' γ x)

lemma parametricMin_def (γ : X → Set Y) (f : X × Y → ℝ) :
    parametricMin γ f = fun x ↦ sInf ((fun y ↦ f (x, y)) '' γ x) := rfl

@[simp, grind =] lemma parametricMin_apply (γ : X → Set Y) (f : X × Y → ℝ) (x : X) :
    parametricMin γ f x = sInf ((fun y ↦ f (x, y)) '' γ x) := rfl

/-- Parametric minimizer correspondence $\psi(x) = \{y \in \gamma(x) \mid f(x, y) = n(x)\}$. -/
@[expose] def parametricArgmin (γ : X → Set Y) (f : X × Y → ℝ) (x : X) : Set Y :=
  {y ∈ γ x | f (x, y) = parametricMin γ f x}

lemma parametricArgmin_def (γ : X → Set Y) (f : X × Y → ℝ) (x : X) :
    parametricArgmin γ f x = {y ∈ γ x | f (x, y) = parametricMin γ f x} := rfl

@[simp, grind =] lemma mem_parametricArgmin_iff {γ : X → Set Y} {f : X × Y → ℝ} {x : X} {y : Y} :
    y ∈ parametricArgmin γ f x ↔ y ∈ γ x ∧ f (x, y) = parametricMin γ f x := Iff.rfl

private lemma parametricMax_le_of_forall_le {γ : X → Set Y} {h : X × Y → ℝ} {x : X} {c : ℝ}
    (hne : (γ x).Nonempty) (hle : ∀ y ∈ γ x, h (x, y) ≤ c) : parametricMax γ h x ≤ c :=
  csSup_le (hne.image _) (forall_mem_image.mpr hle)

/-- Sign duality between parametric minimization and parametric maximization:
$\inf_{y \in \gamma(x)} f(x, y) = -\sup_{y \in \gamma(x)} (-f)(x, y)$. -/
theorem parametricMin_eq_neg_parametricMax_neg (γ : X → Set Y) (f : X × Y → ℝ) (x : X) :
    parametricMin γ f x = -parametricMax γ (-f) x := by
  simp only [parametricMin_apply, parametricMax_apply, Real.sInf_def]
  congr 2; ext r
  simp only [Set.mem_neg, mem_image, Pi.neg_apply]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sign duality for optimal solution sets: minimizing $f(x, \cdot)$ over $\gamma(x)$ coincides
with maximizing $(-f)(x, \cdot)$ over $\gamma(x)$. -/
theorem parametricArgmin_eq_parametricArgmax_neg (γ : X → Set Y) (f : X × Y → ℝ) (x : X) :
    parametricArgmin γ f x = parametricArgmax γ (-f) x := by
  ext y
  rw [mem_parametricArgmin_iff, mem_parametricArgmax_iff, parametricMin_eq_neg_parametricMax_neg]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith [Pi.neg_apply f (x, y)],
    fun h ↦ by linarith [Pi.neg_apply f (x, y)]⟩

end ParametricDefsAndDuality

section ParametricSliceAttainment

variable {X Y : Type*} [TopologicalSpace Y]

private lemma le_parametricMax_of_mem {γ : X → Set Y} {h : X × Y → ℝ} {x : X} {y : Y}
    (hcomp : IsCompact (γ x)) (hh : Continuous (fun y ↦ h (x, y))) (hy : y ∈ γ x) :
    h (x, y) ≤ parametricMax γ h x :=
  le_csSup (hcomp.bddAbove_image hh.continuousOn) (mem_image_of_mem _ hy)

/-- If $\gamma(x)$ is nonempty and compact and $y \mapsto h(x, y)$ is continuous on $Y$, then
`parametricArgmax γ h x` is nonempty. -/
theorem parametricArgmax_nonempty {γ : X → Set Y} {h : X × Y → ℝ} {x : X}
    (hne : (γ x).Nonempty) (hcomp : IsCompact (γ x)) (hh : Continuous (fun y ↦ h (x, y))) :
    (parametricArgmax γ h x).Nonempty := by
  obtain ⟨y₀, hy₀, hmax⟩ := hcomp.exists_isMaxOn hne hh.continuousOn
  exact ⟨y₀, mem_parametricArgmax_iff.mpr ⟨hy₀, le_antisymm
    (le_parametricMax_of_mem hcomp hh hy₀)
    (parametricMax_le_of_forall_le hne (isMaxOn_iff.mp hmax))⟩⟩

/-- If $\gamma(x)$ is compact and $y \mapsto h(x, y)$ is continuous on $Y$, then
`parametricArgmax γ h x` is compact. -/
theorem isCompact_parametricArgmax {γ : X → Set Y} {h : X × Y → ℝ} {x : X}
    (hcomp : IsCompact (γ x)) (hh : Continuous (fun y ↦ h (x, y))) :
    IsCompact (parametricArgmax γ h x) :=
  hcomp.inter_right (isClosed_singleton.preimage hh)

/-- If $\gamma(x)$ is compact and $y \mapsto h(x, y)$ is continuous on $Y$, then
`parametricArgmax γ h x` equals
$\{y \in \gamma(x) \mid \forall z \in \gamma(x),\, h(x, z) \le h(x, y)\}$. -/
theorem parametricArgmax_eq_forall_le {γ : X → Set Y} {h : X × Y → ℝ} {x : X}
    (hcomp : IsCompact (γ x)) (hh : Continuous (fun y ↦ h (x, y))) :
    parametricArgmax γ h x = {y ∈ γ x | ∀ z ∈ γ x, h (x, z) ≤ h (x, y)} := by
  ext y
  rw [mem_parametricArgmax_iff]
  refine ⟨fun ⟨hy, heq⟩ ↦ ⟨hy, fun z hz ↦ heq ▸ le_parametricMax_of_mem hcomp hh hz⟩,
    fun ⟨hy, hall⟩ ↦ ⟨hy, le_antisymm (le_parametricMax_of_mem hcomp hh hy)
      (parametricMax_le_of_forall_le ⟨y, hy⟩ hall)⟩⟩

/-- If $\gamma(x)$ is nonempty and compact and $y \mapsto f(x, y)$ is continuous on $Y$, then
`parametricArgmin γ f x` is nonempty. -/
theorem parametricArgmin_nonempty {γ : X → Set Y} {f : X × Y → ℝ} {x : X}
    (hne : (γ x).Nonempty) (hcomp : IsCompact (γ x)) (hf : Continuous (fun y ↦ f (x, y))) :
    (parametricArgmin γ f x).Nonempty :=
  parametricArgmin_eq_parametricArgmax_neg γ f x ▸ parametricArgmax_nonempty hne hcomp hf.neg

/-- If $\gamma(x)$ is compact and $y \mapsto f(x, y)$ is continuous on $Y$, then
`parametricArgmin γ f x` is compact. -/
theorem isCompact_parametricArgmin {γ : X → Set Y} {f : X × Y → ℝ} {x : X}
    (hcomp : IsCompact (γ x)) (hf : Continuous (fun y ↦ f (x, y))) :
    IsCompact (parametricArgmin γ f x) :=
  parametricArgmin_eq_parametricArgmax_neg γ f x ▸ isCompact_parametricArgmax hcomp hf.neg

/-- If $\gamma(x)$ is compact and $y \mapsto f(x, y)$ is continuous on $Y$, then
`parametricArgmin γ f x` equals
$\{y \in \gamma(x) \mid \forall z \in \gamma(x),\, f(x, y) \le f(x, z)\}$. -/
theorem parametricArgmin_eq_forall_le {γ : X → Set Y} {f : X × Y → ℝ} {x : X}
    (hcomp : IsCompact (γ x)) (hf : Continuous (fun y ↦ f (x, y))) :
    parametricArgmin γ f x = {y ∈ γ x | ∀ z ∈ γ x, f (x, y) ≤ f (x, z)} := by
  rw [parametricArgmin_eq_parametricArgmax_neg, parametricArgmax_eq_forall_le hcomp hf.neg]
  ext y
  exact and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ neg_le_neg_iff

end ParametricSliceAttainment

section BergeMaximumAndMinimum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma slice_continuous_of_mem {S : Set X} {h : X × Y → ℝ}
    (hh : ContinuousOn h (S ×ˢ Set.univ)) {x : X} (hx : x ∈ S) :
    Continuous (fun y ↦ h (x, y)) :=
  hh.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hx, Set.mem_univ y⟩

private lemma exists_nhds_prod_of_continuousOn {S : Set X} {h : X × Y → ℝ}
    (hh : ContinuousOn h (S ×ˢ Set.univ)) {x₀ : X} (hx₀ : x₀ ∈ S) (y₀ : Y)
    {I : Set ℝ} (hI : I ∈ 𝓝 (h (x₀, y₀))) :
    ∃ (Vx : Set X) (Uy : Set Y), Vx ∈ 𝓝 x₀ ∧ IsOpen Uy ∧ y₀ ∈ Uy ∧
      ∀ x ∈ Vx ∩ S, ∀ y' ∈ Uy, h (x, y') ∈ I := by
  have hpre : h ⁻¹' I ∈ 𝓝[S ×ˢ Set.univ] (x₀, y₀) := hh (x₀, y₀) ⟨hx₀, Set.mem_univ y₀⟩ hI
  rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hpre
  obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  obtain ⟨Vx, hVx, hVx_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨Uy, hUy_sub, hUy_open, hy₀Uy⟩ := mem_nhds_iff.mp hB
  exact ⟨Vx, Uy, hVx, hUy_open, hy₀Uy, fun x hx y' hy' ↦ hAB ⟨hVx_sub hx, hUy_sub hy'⟩⟩

/-- **Berge's Maximum Theorem (value continuity on $S$)**: let $X$ and $Y$ be topological spaces,
let $S \subseteq X$, let $h : X \times Y \to \mathbb{R}$ be continuous on $S \times Y$, and let
$\gamma : X \to \mathcal{P}(Y)$ be set-continuous, nonempty-valued, and compact-valued on $S$. Then
`parametricMax γ h` is continuous on $S$. -/
theorem continuousOn_parametricMax {S : Set X} {γ : X → Set Y} {h : X × Y → ℝ}
    (hh : ContinuousOn h (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    ContinuousOn (parametricMax γ h) S := by
  intro x₀ hx₀
  refine Metric.continuousWithinAt_iff'.mpr fun ε hε ↦ ?_
  have h_up : ∃ U₁ ∈ 𝓝 x₀, ∀ x ∈ U₁ ∩ S,
      parametricMax γ h x < parametricMax γ h x₀ + ε := by
    have h_loc : ∀ y : Y, ∃ (Vx : Set X) (Uy : Set Y), Vx ∈ 𝓝 x₀ ∧ IsOpen Uy ∧
        (y ∈ γ x₀ → y ∈ Uy ∧ ∀ x ∈ Vx ∩ S, ∀ y' ∈ Uy,
          h (x, y') < parametricMax γ h x₀ + ε / 2) := fun y ↦ by
      by_cases hy : y ∈ γ x₀
      · have hlt : h (x₀, y) < parametricMax γ h x₀ + ε / 2 :=
          lt_of_le_of_lt
            (le_parametricMax_of_mem (hγ_comp x₀ hx₀) (slice_continuous_of_mem hh hx₀) hy)
            (lt_add_of_pos_right _ (half_pos hε))
        obtain ⟨Vx, Uy, hVx, hUy, hyUy, hprod⟩ :=
          exists_nhds_prod_of_continuousOn hh hx₀ y (isOpen_Iio.mem_nhds hlt)
        exact ⟨Vx, Uy, hVx, hUy, fun _ ↦ ⟨hyUy, hprod⟩⟩
      · exact ⟨univ, univ, univ_mem, isOpen_univ, fun h' ↦ (hy h').elim⟩
    choose Vx Uy hVx hUy hbound using h_loc
    obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ := (hγ_comp x₀ hx₀).elim_finite_subcover_image
      (fun y _ ↦ hUy y) (fun y hy ↦ mem_biUnion hy (hbound y hy).1)
    obtain ⟨U₀, hU₀, hU₀_sub⟩ := (hγ_cont x₀ hx₀).1.2 (⋃ y ∈ b, Uy y)
      (_root_.isOpen_biUnion fun y _ ↦ hUy y) hb_cov
    have hV_inter : (⋂ y ∈ b, Vx y) ∈ 𝓝 x₀ := (biInter_mem hb_fin).mpr fun y _ ↦ hVx y
    refine ⟨U₀ ∩ ⋂ y ∈ b, Vx y, Filter.inter_mem hU₀ hV_inter, fun x ⟨⟨hxU₀, hxInter⟩, hxS⟩ ↦ ?_⟩
    have hle : parametricMax γ h x ≤ parametricMax γ h x₀ + ε / 2 := by
      refine parametricMax_le_of_forall_le (hγ_ne x hxS) fun y' hy' ↦ ?_
      obtain ⟨y, hyb, hy'Uy⟩ := mem_iUnion₂.mp (hU₀_sub x ⟨hxU₀, hxS⟩ hy')
      exact ((hbound y (hb_sub hyb)).2 x ⟨mem_iInter₂.mp hxInter y hyb, hxS⟩ y' hy'Uy).le
    linarith
  have h_low : ∃ U₂ ∈ 𝓝 x₀, ∀ x ∈ U₂ ∩ S,
      parametricMax γ h x₀ - ε < parametricMax γ h x := by
    obtain ⟨y₀, hy₀⟩ :=
      parametricArgmax_nonempty (hγ_ne x₀ hx₀) (hγ_comp x₀ hx₀) (slice_continuous_of_mem hh hx₀)
    rcases mem_parametricArgmax_iff.mp hy₀ with ⟨hy₀γ, hy₀_eq⟩
    have hlt : parametricMax γ h x₀ - ε < h (x₀, y₀) := by linarith
    obtain ⟨Vx, Uy, hVx, hUy, hy₀Uy, hprod⟩ :=
      exists_nhds_prod_of_continuousOn hh hx₀ y₀ (isOpen_Ioi.mem_nhds hlt)
    obtain ⟨U₀, hU₀, hU₀_ne⟩ := (hγ_cont x₀ hx₀).2.2 Uy hUy ⟨y₀, hy₀γ, hy₀Uy⟩
    refine ⟨U₀ ∩ Vx, Filter.inter_mem hU₀ hVx, fun x ⟨⟨hxU₀, hxVx⟩, hxS⟩ ↦ ?_⟩
    obtain ⟨y', hy'γ, hy'Uy⟩ := hU₀_ne x ⟨hxU₀, hxS⟩
    have hgt : parametricMax γ h x₀ - ε < h (x, y') := hprod x ⟨hxVx, hxS⟩ y' hy'Uy
    exact hgt.trans_le
      (le_parametricMax_of_mem (hγ_comp x hxS) (slice_continuous_of_mem hh hxS) hy'γ)
  obtain ⟨U₁, hU₁, hU₁_bound⟩ := h_up
  obtain ⟨U₂, hU₂, hU₂_bound⟩ := h_low
  rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun x ⟨⟨hx₁, hx₂⟩, hxS⟩ ↦ ?_⟩
  rw [mem_ofPred_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hU₂_bound x ⟨hx₂, hxS⟩], by linarith [hU₁_bound x ⟨hx₁, hxS⟩]⟩

/-- **Berge's Maximum Theorem (maximizer upper continuity on $S$)**: let $X$ and $Y$ be topological
spaces, let $S \subseteq X$, let $h : X \times Y \to \mathbb{R}$ be continuous on $S \times Y$, and
let $\gamma : X \to \mathcal{P}(Y)$ be set-continuous, nonempty-valued, and compact-valued on $S$.
Then `parametricArgmax γ h` is upper continuous on $S$. -/
theorem isUpperContinuousOn_parametricArgmax {S : Set X} {γ : X → Set Y} {h : X × Y → ℝ}
    (hh : ContinuousOn h (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    IsUpperContinuousOn S (parametricArgmax γ h) := by
  have hm_cont : ContinuousOn (parametricMax γ h) S :=
    continuousOn_parametricMax hh hγ_cont hγ_ne hγ_comp
  intro x₀ hx₀
  refine ⟨hx₀, fun V hV hsub ↦ ?_⟩
  have h_loc : ∀ y : Y, ∃ (Wx : Set X) (Uy : Set Y), Wx ∈ 𝓝 x₀ ∧ IsOpen Uy ∧
      (y ∈ γ x₀ ∩ Vᶜ → y ∈ Uy ∧ ∀ x ∈ Wx ∩ S, ∀ y' ∈ Uy,
        h (x, y') < parametricMax γ h x) := fun y ↦ by
    by_cases hy : y ∈ γ x₀ ∩ Vᶜ
    · have hy_not : y ∉ parametricArgmax γ h x₀ := fun hmax ↦ hy.2 (hsub hmax)
      have hle := le_parametricMax_of_mem (hγ_comp x₀ hx₀) (slice_continuous_of_mem hh hx₀) hy.1
      have hne_val : h (x₀, y) ≠ parametricMax γ h x₀ := fun heq ↦
        hy_not (mem_parametricArgmax_iff.mpr ⟨hy.1, heq⟩)
      have hlt : h (x₀, y) < parametricMax γ h x₀ := lt_of_le_of_ne hle hne_val
      let c : ℝ := (h (x₀, y) + parametricMax γ h x₀) / 2
      have hc₁ : h (x₀, y) < c := by
        change h (x₀, y) < (h (x₀, y) + parametricMax γ h x₀) / 2; linarith
      have hc₂ : c < parametricMax γ h x₀ := by
        change (h (x₀, y) + parametricMax γ h x₀) / 2 < parametricMax γ h x₀; linarith
      obtain ⟨Vx, Uy, hVx, hUy, hyUy, hprod⟩ :=
        exists_nhds_prod_of_continuousOn hh hx₀ y (isOpen_Iio.mem_nhds hc₁)
      have hev : ∀ᶠ x in 𝓝[S] x₀, c < parametricMax γ h x :=
        (hm_cont x₀ hx₀).eventually (isOpen_Ioi.mem_nhds hc₂)
      obtain ⟨W₀, hW₀, hW₀_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
      refine ⟨Vx ∩ W₀, Uy, Filter.inter_mem hVx hW₀, hUy,
        fun _ ↦ ⟨hyUy, fun x ⟨⟨hxVx, hxW₀⟩, hxS⟩ y' hy'Uy ↦ ?_⟩⟩
      exact (hprod x ⟨hxVx, hxS⟩ y' hy'Uy).trans (hW₀_sub ⟨hxW₀, hxS⟩)
    · exact ⟨univ, univ, univ_mem, isOpen_univ, fun h' ↦ (hy h').elim⟩
  choose Wx Uy hWx hUy hsep using h_loc
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ :=
    ((hγ_comp x₀ hx₀).inter_right hV.isClosed_compl).elim_finite_subcover_image
      (fun y _ ↦ hUy y) (fun y hy ↦ mem_biUnion hy (hsep y hy).1)
  have hγ_cov : γ x₀ ⊆ V ∪ ⋃ y ∈ b, Uy y := fun y hyγ ↦ by
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · exact Or.inr (hb_cov ⟨hyγ, hyV⟩)
  obtain ⟨U₀, hU₀, hU₀_sub⟩ := (hγ_cont x₀ hx₀).1.2 (V ∪ ⋃ y ∈ b, Uy y)
    (hV.union (_root_.isOpen_biUnion fun y _ ↦ hUy y)) hγ_cov
  have hW_inter : (⋂ y ∈ b, Wx y) ∈ 𝓝 x₀ := (biInter_mem hb_fin).mpr fun y _ ↦ hWx y
  refine ⟨U₀ ∩ ⋂ y ∈ b, Wx y, Filter.inter_mem hU₀ hW_inter,
    fun x ⟨⟨hxU₀, hxInter⟩, hxS⟩ y' hy'max ↦ ?_⟩
  rcases mem_parametricArgmax_iff.mp hy'max with ⟨hy'γ, hy'eq⟩
  rcases hU₀_sub x ⟨hxU₀, hxS⟩ hy'γ with hy'V | hy'Union
  · exact hy'V
  · obtain ⟨y, hyb, hy'Uy⟩ := mem_iUnion₂.mp hy'Union
    have hlt := (hsep y (hb_sub hyb)).2 x ⟨mem_iInter₂.mp hxInter y hyb, hxS⟩ y' hy'Uy
    linarith

/-- **Berge's Maximum Theorem on $S \subseteq X$**: let $X$ and $Y$ be topological spaces, let
$S \subseteq X$, let $h : X \times Y \to \mathbb{R}$ be continuous on $S \times Y$, and let
$\gamma : X \to \mathcal{P}(Y)$ be set-continuous, nonempty-valued, and compact-valued on $S$. Then
`parametricMax γ h` is continuous on $S$, and `parametricArgmax γ h` is upper continuous,
nonempty-valued, and compact-valued on $S$. -/
theorem berge_maximum_on {S : Set X} {γ : X → Set Y} {h : X × Y → ℝ}
    (hh : ContinuousOn h (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    ContinuousOn (parametricMax γ h) S ∧
      IsUpperContinuousOn S (parametricArgmax γ h) ∧
      (∀ x ∈ S, (parametricArgmax γ h x).Nonempty) ∧
      IsCompactValuedOn S (parametricArgmax γ h) :=
  ⟨continuousOn_parametricMax hh hγ_cont hγ_ne hγ_comp,
    isUpperContinuousOn_parametricArgmax hh hγ_cont hγ_ne hγ_comp,
    fun x hx ↦
      parametricArgmax_nonempty (hγ_ne x hx) (hγ_comp x hx) (slice_continuous_of_mem hh hx),
    fun x hx ↦ isCompact_parametricArgmax (hγ_comp x hx) (slice_continuous_of_mem hh hx)⟩

/-- Global optimal value continuity in **Berge's Maximum Theorem** on $X$. -/
theorem continuous_parametricMax {γ : X → Set Y} {h : X × Y → ℝ}
    (hh : Continuous h) (hγ_cont : IsSetContinuousOn Set.univ γ)
    (hγ_ne : ∀ x, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn Set.univ γ) :
    Continuous (parametricMax γ h) :=
  continuousOn_univ.mp
    (continuousOn_parametricMax hh.continuousOn hγ_cont (fun x _ ↦ hγ_ne x) hγ_comp)

/-- **Berge's Maximum Theorem**: let $X$ and $Y$ be topological spaces, let
$h : X \times Y \to \mathbb{R}$ be continuous, and let $\gamma : X \to \mathcal{P}(Y)$ be
set-continuous, nonempty-valued, and compact-valued on $X$. Then `parametricMax γ h` is continuous
on $X$, and `parametricArgmax γ h` is upper continuous, nonempty-valued, and compact-valued on
$X$. -/
theorem berge_maximum {γ : X → Set Y} {h : X × Y → ℝ}
    (hh : Continuous h) (hγ_cont : IsSetContinuousOn Set.univ γ)
    (hγ_ne : ∀ x, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn Set.univ γ) :
    Continuous (parametricMax γ h) ∧
      IsUpperContinuousOn Set.univ (parametricArgmax γ h) ∧
      (∀ x, (parametricArgmax γ h x).Nonempty) ∧
      IsCompactValuedOn Set.univ (parametricArgmax γ h) := by
  obtain ⟨hm, huhc, hne, hcomp⟩ :=
    berge_maximum_on hh.continuousOn hγ_cont (fun x _ ↦ hγ_ne x) hγ_comp
  exact ⟨continuousOn_univ.mp hm, huhc, fun x ↦ hne x (mem_univ x), hcomp⟩

/-- **Berge's Minimum Theorem (value continuity on $S$)**: let $X$ and $Y$ be topological spaces,
let $S \subseteq X$, let $f : X \times Y \to \mathbb{R}$ be continuous on $S \times Y$, and let
$\gamma : X \to \mathcal{P}(Y)$ be set-continuous, nonempty-valued, and compact-valued on $S$. Then
`parametricMin γ f` is continuous on $S$. -/
theorem continuousOn_parametricMin {S : Set X} {γ : X → Set Y} {f : X × Y → ℝ}
    (hf : ContinuousOn f (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    ContinuousOn (parametricMin γ f) S := by
  have heq : parametricMin γ f = fun x ↦ -parametricMax γ (-f) x :=
    funext (parametricMin_eq_neg_parametricMax_neg γ f)
  exact heq ▸ (continuousOn_parametricMax hf.neg hγ_cont hγ_ne hγ_comp).neg

/-- **Berge's Minimum Theorem (minimizer upper continuity on $S$)**: let $X$ and $Y$ be topological
spaces, let $S \subseteq X$, let $f : X \times Y \to \mathbb{R}$ be continuous on $S \times Y$, and
let $\gamma : X \to \mathcal{P}(Y)$ be set-continuous, nonempty-valued, and compact-valued on $S$.
Then `parametricArgmin γ f` is upper continuous on $S$. -/
theorem isUpperContinuousOn_parametricArgmin {S : Set X} {γ : X → Set Y} {f : X × Y → ℝ}
    (hf : ContinuousOn f (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    IsUpperContinuousOn S (parametricArgmin γ f) := by
  have heq : parametricArgmin γ f = parametricArgmax γ (-f) :=
    funext (parametricArgmin_eq_parametricArgmax_neg γ f)
  exact heq ▸ isUpperContinuousOn_parametricArgmax hf.neg hγ_cont hγ_ne hγ_comp

/-- **Berge's Minimum Theorem on $S \subseteq X$**: let $X$ and $Y$ be topological spaces, let
$S \subseteq X$, let $f : X \times Y \to \mathbb{R}$ be continuous on $S \times Y$, and let
$\gamma : X \to \mathcal{P}(Y)$ be set-continuous, nonempty-valued, and compact-valued on $S$. Then
`parametricMin γ f` is continuous on $S$, and `parametricArgmin γ f` is upper continuous,
nonempty-valued, and compact-valued on $S$. -/
theorem berge_minimum_on {S : Set X} {γ : X → Set Y} {f : X × Y → ℝ}
    (hf : ContinuousOn f (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    ContinuousOn (parametricMin γ f) S ∧
      IsUpperContinuousOn S (parametricArgmin γ f) ∧
      (∀ x ∈ S, (parametricArgmin γ f x).Nonempty) ∧
      IsCompactValuedOn S (parametricArgmin γ f) :=
  ⟨continuousOn_parametricMin hf hγ_cont hγ_ne hγ_comp,
    isUpperContinuousOn_parametricArgmin hf hγ_cont hγ_ne hγ_comp,
    fun x hx ↦
      parametricArgmin_nonempty (hγ_ne x hx) (hγ_comp x hx) (slice_continuous_of_mem hf hx),
    fun x hx ↦ isCompact_parametricArgmin (hγ_comp x hx) (slice_continuous_of_mem hf hx)⟩

/-- Global optimal value continuity in **Berge's Minimum Theorem** on $X$. -/
theorem continuous_parametricMin {γ : X → Set Y} {f : X × Y → ℝ}
    (hf : Continuous f) (hγ_cont : IsSetContinuousOn Set.univ γ)
    (hγ_ne : ∀ x, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn Set.univ γ) :
    Continuous (parametricMin γ f) :=
  continuousOn_univ.mp
    (continuousOn_parametricMin hf.continuousOn hγ_cont (fun x _ ↦ hγ_ne x) hγ_comp)

/-- **Berge's Minimum Theorem**: let $X$ and $Y$ be topological spaces, let
$f : X \times Y \to \mathbb{R}$ be continuous, and let $\gamma : X \to \mathcal{P}(Y)$ be
set-continuous, nonempty-valued, and compact-valued on $X$. Then `parametricMin γ f` is continuous
on $X$, and `parametricArgmin γ f` is upper continuous, nonempty-valued, and compact-valued on
$X$. -/
theorem berge_minimum {γ : X → Set Y} {f : X × Y → ℝ}
    (hf : Continuous f) (hγ_cont : IsSetContinuousOn Set.univ γ)
    (hγ_ne : ∀ x, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn Set.univ γ) :
    Continuous (parametricMin γ f) ∧
      IsUpperContinuousOn Set.univ (parametricArgmin γ f) ∧
      (∀ x, (parametricArgmin γ f x).Nonempty) ∧
      IsCompactValuedOn Set.univ (parametricArgmin γ f) := by
  obtain ⟨hn, huhc, hne, hcomp⟩ :=
    berge_minimum_on hf.continuousOn hγ_cont (fun x _ ↦ hγ_ne x) hγ_comp
  exact ⟨continuousOn_univ.mp hn, huhc, fun x ↦ hne x (mem_univ x), hcomp⟩

end BergeMaximumAndMinimum

section BergeSeqCompact

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]

/-- Between a pseudometric parameter space $X$ and a metric decision space $Y$, if
$h : X \times Y \to \mathbb{R}$ is continuous on $S \times Y$ and $\gamma : X \to \mathcal{P}(Y)$ is
set-continuous, nonempty-valued, and compact-valued on $S \subseteq X$, then
`parametricArgmax γ h` is sequentially compact on $S$. -/
theorem isSeqCompactMapOn_parametricArgmax {S : Set X} {γ : X → Set Y} {h : X × Y → ℝ}
    (hh : ContinuousOn h (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    IsSeqCompactMapOn S (parametricArgmax γ h) := by
  obtain ⟨_, huhc, _, hcomp⟩ := berge_maximum_on hh hγ_cont hγ_ne hγ_comp
  exact isSeqCompactMapOn_iff_isUpperContinuousOn_and_isCompactValuedOn.mpr ⟨huhc, hcomp⟩

/-- Between a pseudometric parameter space $X$ and a metric decision space $Y$, if
$f : X \times Y \to \mathbb{R}$ is continuous on $S \times Y$ and $\gamma : X \to \mathcal{P}(Y)$ is
set-continuous, nonempty-valued, and compact-valued on $S \subseteq X$, then
`parametricArgmin γ f` is sequentially compact on $S$. -/
theorem isSeqCompactMapOn_parametricArgmin {S : Set X} {γ : X → Set Y} {f : X × Y → ℝ}
    (hf : ContinuousOn f (S ×ˢ Set.univ)) (hγ_cont : IsSetContinuousOn S γ)
    (hγ_ne : ∀ x ∈ S, (γ x).Nonempty) (hγ_comp : IsCompactValuedOn S γ) :
    IsSeqCompactMapOn S (parametricArgmin γ f) := by
  obtain ⟨_, huhc, _, hcomp⟩ := berge_minimum_on hf hγ_cont hγ_ne hγ_comp
  exact isSeqCompactMapOn_iff_isUpperContinuousOn_and_isCompactValuedOn.mpr ⟨huhc, hcomp⟩

end BergeSeqCompact

end PaperLib.VariationalAnalysis
