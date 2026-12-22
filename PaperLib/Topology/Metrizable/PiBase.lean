module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Metrizable.Uniformity


/-!
# $\pi$-Bases, $\sigma$-Disjoint Families, and Cocountable Counterexamples

This module develops the general and set-theoretic topology of $\sigma$-disjoint set families,
$\pi$-bases, and $\sigma$-disjoint $\pi$-bases on topological spaces, establishes their invariance
under homeomorphisms and their existence in second-countable, pseudometric, pseudometrizable, and
metrizable spaces, and constructs the cocountable topology on $\mathcal{P}(\mathbb{N})$
(`TopologicalSpace.CocountableSetNat`) providing canonical non-tautology counterexamples alongside
positive witnesses on $\mathbb{R}$.

## Main declarations

- `Set.IsSigmaDisjointFamily`, `Set.isSigmaDisjointFamily_iff`: $\sigma$-disjoint families of
  subsets of a type $X$.
- `TopologicalSpace.IsPiBase`, `TopologicalSpace.isPiBase_iff`: $\pi$-bases of nonempty open sets
  in a topological space $X$.
- `TopologicalSpace.IsSigmaDisjointPiBase`, `TopologicalSpace.isSigmaDisjointPiBase_iff`:
  $\sigma$-disjoint $\pi$-bases of $X$.
- `TopologicalSpace.HasSigmaDisjointPiBase`, `TopologicalSpace.hasSigmaDisjointPiBase_iff`:
  topological spaces admitting a $\sigma$-disjoint $\pi$-base.
- `TopologicalSpace.IsTopologicalBasis.isPiBase_sdiff_empty`,
  `TopologicalSpace.isPiBase_setOf_isOpen_and_nonempty`: removing $\emptyset$ from any topological
  basis yields a $\pi$-base; the family of all nonempty open sets is a $\pi$-base.
- `Homeomorph.isPiBase_image`, `Homeomorph.hasSigmaDisjointPiBase_iff`: homeomorphism transfer and
  invariance for $\pi$-bases and $\sigma$-disjoint $\pi$-bases.
- `TopologicalSpace.HasSigmaDisjointPiBase.of_secondCountableTopology`: every second-countable
  topological space has a $\sigma$-disjoint $\pi$-base.
- `Metric.hasSigmaDisjointPiBase`,
  `TopologicalSpace.PseudoMetrizableSpace.hasSigmaDisjointPiBase`,
  `TopologicalSpace.MetrizableSpace.hasSigmaDisjointPiBase`: every pseudometric, pseudometrizable,
  or metrizable space has a $\sigma$-disjoint $\pi$-base.
- `TopologicalSpace.CocountableSetNat`,
  `TopologicalSpace.not_discreteTopology_univ_cocountableSetNat`,
  `TopologicalSpace.not_hasSigmaDisjointPiBase_cocountableSetNat`,
  `TopologicalSpace.not_isSigmaDisjointFamily_open_nonempty_cocountableSetNat`: non-tautology
  witnesses on the uncountable cocountable space `TopologicalSpace.CocountableSetNat`.

## Source correspondence

- Definition:
  `Set.IsSigmaDisjointFamily`, `Set.isSigmaDisjointFamily_iff`,
  `TopologicalSpace.IsPiBase`, `TopologicalSpace.isPiBase_iff`,
  `TopologicalSpace.IsPiBase.isOpen`, `TopologicalSpace.IsPiBase.nonempty`,
  `TopologicalSpace.IsPiBase.exists_subset`,
  `TopologicalSpace.IsSigmaDisjointPiBase`, `TopologicalSpace.isSigmaDisjointPiBase_iff`,
  `TopologicalSpace.IsSigmaDisjointPiBase.isPiBase`,
  `TopologicalSpace.IsSigmaDisjointPiBase.isSigmaDisjointFamily`,
  `TopologicalSpace.HasSigmaDisjointPiBase`, `TopologicalSpace.hasSigmaDisjointPiBase_iff`,
  `TopologicalSpace.not_isPiBase_empty_real`,
  `TopologicalSpace.not_isSigmaDisjointPiBase_empty_real`,
  `TopologicalSpace.not_isSigmaDisjointFamily_open_nonempty_cocountableSetNat`,
  `TopologicalSpace.not_hasSigmaDisjointPiBase_cocountableSetNat`,
  `TopologicalSpace.hasSigmaDisjointPiBase_real`,
  `TopologicalSpace.isPiBase_open_nonempty_real`,
  `TopologicalSpace.isSigmaDisjointFamily_countableBasis_sdiff_empty_real`,
  `TopologicalSpace.isSigmaDisjointPiBase_countableBasis_sdiff_empty_real`
- Lemma:
  `Set.isSigmaDisjointFamily_empty`, `Set.Countable.isSigmaDisjointFamily`,
  `Function.Injective.isSigmaDisjointFamily_image`,
  `TopologicalSpace.IsTopologicalBasis.isPiBase_sdiff_empty`,
  `TopologicalSpace.IsTopologicalBasis.isPiBase_of_notMem_empty`,
  `TopologicalSpace.isPiBase_setOf_isOpen_and_nonempty`,
  `Homeomorph.isPiBase_image`, `Homeomorph.isPiBase_image_iff`,
  `Homeomorph.isSigmaDisjointFamily_image`, `Homeomorph.isSigmaDisjointFamily_image_iff`,
  `Homeomorph.isSigmaDisjointPiBase_image`, `Homeomorph.isSigmaDisjointPiBase_image_iff`,
  `Homeomorph.hasSigmaDisjointPiBase_iff`,
  `TopologicalSpace.HasSigmaDisjointPiBase.of_secondCountableTopology`
- Theorem:
  `Metric.exists_maximal_disjoint_smallBall_family`, `Metric.hasSigmaDisjointPiBase`,
  `TopologicalSpace.PseudoMetrizableSpace.hasSigmaDisjointPiBase`,
  `TopologicalSpace.MetrizableSpace.hasSigmaDisjointPiBase`
- Proposition:
  `TopologicalSpace.CocountableSetNat`, `TopologicalSpace.CocountableSetNat.val_mk`,
  `TopologicalSpace.CocountableSetNat.mk_val`,
  `TopologicalSpace.instNontrivialCocountableSetNat`,
  `TopologicalSpace.instTopologicalSpaceCocountableSetNat`,
  `TopologicalSpace.isOpen_cocountableSetNat_iff`,
  `TopologicalSpace.not_countable_univ_cocountableSetNat`,
  `TopologicalSpace.countable_of_discreteTopology_cocountableSetNat`,
  `TopologicalSpace.not_dense_of_countable_cocountableSetNat`,
  `TopologicalSpace.not_discreteTopology_univ_cocountableSetNat`,
  `TopologicalSpace.not_disjoint_of_isOpen_nonempty_cocountableSetNat`,
  `TopologicalSpace.not_hasSigmaDisjointPiBase_cocountableSetNat`,
  `TopologicalSpace.not_isSigmaDisjointFamily_open_nonempty_cocountableSetNat`
-/

@[expose] public section

namespace Set

section SigmaDisjointFamily

variable {X Y : Type*}

/-- A family $\mathcal{P}$ of subsets of $X$ is *$\sigma$-disjoint* if it can be written as a
countable union $\mathcal{P} = \bigcup_{n \in \mathbb{N}} \mathcal{F}(n)$ where each subfamily
$\mathcal{F}(n)$ is pairwise disjoint. -/
def IsSigmaDisjointFamily (P : Set (Set X)) : Prop :=
  ∃ F : ℕ → Set (Set X), P = (⋃ n : ℕ, F n) ∧ ∀ n : ℕ, (F n).Pairwise Disjoint

/-- Unfolding characterization of `Set.IsSigmaDisjointFamily`: a family $\mathcal{P}$ of subsets of
$X$ is $\sigma$-disjoint if and only if $\mathcal{P} = \bigcup_{n \in \mathbb{N}} \mathcal{F}(n)$
for a countable sequence of pairwise disjoint subfamilies $\mathcal{F}(n)$. -/
@[simp, grind =]
lemma isSigmaDisjointFamily_iff {P : Set (Set X)} :
    IsSigmaDisjointFamily P ↔
      ∃ F : ℕ → Set (Set X), P = (⋃ n : ℕ, F n) ∧ ∀ n : ℕ, (F n).Pairwise Disjoint :=
  Iff.rfl

/-- The empty family of subsets of $X$ is $\sigma$-disjoint. -/
lemma isSigmaDisjointFamily_empty : IsSigmaDisjointFamily (∅ : Set (Set X)) :=
  ⟨fun _ ↦ ∅, by simp, fun _ ↦ pairwise_empty _⟩

/-- Every countable family of subsets of $X$ is $\sigma$-disjoint. -/
lemma Countable.isSigmaDisjointFamily {P : Set (Set X)} (hP : P.Countable) :
    IsSigmaDisjointFamily P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact isSigmaDisjointFamily_empty
  · obtain ⟨f, rfl⟩ := hP.exists_eq_range hne
    refine ⟨fun n ↦ {f n}, ?_, fun n ↦ pairwise_singleton _ _⟩
    ext U
    simp

/-- Injections preserve $\sigma$-disjointness of set families under direct image. -/
lemma _root_.Function.Injective.isSigmaDisjointFamily_image {f : X → Y} (hf : Function.Injective f)
    {P : Set (Set X)} (hP : P.IsSigmaDisjointFamily) :
    ((image f) '' P).IsSigmaDisjointFamily := by
  rcases hP with ⟨F, rfl, hF⟩
  refine ⟨fun n ↦ (image f) '' (F n), by rw [image_iUnion], fun n U hU V hV hne ↦ ?_⟩
  rcases hU with ⟨U₀, hU₀, rfl⟩
  rcases hV with ⟨V₀, hV₀, rfl⟩
  have hne₀ : U₀ ≠ V₀ := fun h ↦ hne (congr_arg (image f) h)
  exact disjoint_image_of_injective hf (hF n hU₀ hV₀ hne₀)

end SigmaDisjointFamily

end Set


namespace TopologicalSpace

section PiBases

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{P}$ of subsets of a topological space $X$ is a *$\pi$-base* if every
$U \in \mathcal{P}$ is open and nonempty, and every nonempty open subset $V \subseteq X$ contains
some $U \in \mathcal{P}$. -/
def IsPiBase (P : Set (Set X)) : Prop :=
  (∀ U ∈ P, IsOpen U ∧ U.Nonempty) ∧
    ∀ V : Set X, IsOpen V → V.Nonempty → ∃ U ∈ P, U ⊆ V

/-- A family $\mathcal{P}$ of subsets of a topological space $X$ satisfies
`TopologicalSpace.IsPiBase` if and only if all of its members are nonempty open sets and every
nonempty open set in $X$ contains a member of $\mathcal{P}$. -/
@[simp, grind =]
lemma isPiBase_iff {P : Set (Set X)} :
    IsPiBase P ↔
      (∀ U ∈ P, IsOpen U ∧ U.Nonempty) ∧
        ∀ V : Set X, IsOpen V → V.Nonempty → ∃ U ∈ P, U ⊆ V :=
  Iff.rfl

/-- In a topological space $X$, every member of a $\pi$-base is open. -/
lemma IsPiBase.isOpen {P : Set (Set X)} (hP : IsPiBase P) {U : Set X} (hU : U ∈ P) :
    IsOpen U :=
  (hP.1 U hU).1

/-- In a topological space $X$, every member of a $\pi$-base is nonempty. -/
lemma IsPiBase.nonempty {P : Set (Set X)} (hP : IsPiBase P) {U : Set X} (hU : U ∈ P) :
    U.Nonempty :=
  (hP.1 U hU).2

/-- In a topological space $X$, every nonempty open subset $V \subseteq X$ contains a member of any
$\pi$-base $\mathcal{P}$ for $X$. -/
lemma IsPiBase.exists_subset {P : Set (Set X)} (hP : IsPiBase P) {V : Set X}
    (hV : IsOpen V) (hne : V.Nonempty) : ∃ U ∈ P, U ⊆ V :=
  hP.2 V hV hne

/-- A family $\mathcal{P}$ of subsets of a topological space $X$ is a *$\sigma$-disjoint
$\pi$-base* if it is both a $\pi$-base for $X$ and a $\sigma$-disjoint family. -/
def IsSigmaDisjointPiBase (P : Set (Set X)) : Prop :=
  IsPiBase P ∧ P.IsSigmaDisjointFamily

/-- A family $\mathcal{P}$ of subsets of a topological space $X$ satisfies
`TopologicalSpace.IsSigmaDisjointPiBase` if and only if it is both a $\pi$-base for $X$ and a
$\sigma$-disjoint family. -/
@[simp, grind =]
lemma isSigmaDisjointPiBase_iff {P : Set (Set X)} :
    IsSigmaDisjointPiBase P ↔ IsPiBase P ∧ P.IsSigmaDisjointFamily :=
  Iff.rfl

/-- In a topological space $X$, every $\sigma$-disjoint $\pi$-base is a $\pi$-base. -/
lemma IsSigmaDisjointPiBase.isPiBase {P : Set (Set X)} (hP : IsSigmaDisjointPiBase P) :
    IsPiBase P :=
  hP.1

/-- In a topological space $X$, every $\sigma$-disjoint $\pi$-base is a $\sigma$-disjoint
family. -/
lemma IsSigmaDisjointPiBase.isSigmaDisjointFamily {P : Set (Set X)}
    (hP : IsSigmaDisjointPiBase P) : P.IsSigmaDisjointFamily :=
  hP.2

variable (X) in
/-- A topological space $X$ *has a $\sigma$-disjoint $\pi$-base* if there exists a family
$\mathcal{P}$ of subsets of $X$ that is a $\sigma$-disjoint $\pi$-base for $X$. -/
def HasSigmaDisjointPiBase : Prop :=
  ∃ P : Set (Set X), IsSigmaDisjointPiBase P

/-- Unfolding characterization of `TopologicalSpace.HasSigmaDisjointPiBase`: a topological space
$X$ has a $\sigma$-disjoint $\pi$-base if and only if there exists a $\sigma$-disjoint $\pi$-base
$\mathcal{P}$ for $X$. -/
@[simp, grind =]
lemma hasSigmaDisjointPiBase_iff :
    HasSigmaDisjointPiBase X ↔ ∃ P : Set (Set X), IsSigmaDisjointPiBase P :=
  Iff.rfl

/-- In a topological space $X$, removing the empty set from any topological basis $\mathcal{B}$ of
$X$ produces a $\pi$-base for $X$. -/
theorem IsTopologicalBasis.isPiBase_sdiff_empty {B : Set (Set X)}
    (hB : IsTopologicalBasis B) : IsPiBase (B \ {∅}) :=
  ⟨fun U hU ↦ ⟨hB.isOpen hU.1, Set.ne_empty_iff_nonempty.mp hU.2⟩,
    fun V hV ⟨x, hx⟩ ↦ by
      obtain ⟨U, hUB, hxU, hUV⟩ := hB.exists_subset_of_mem_open hx hV
      exact ⟨U, ⟨hUB, Set.ne_empty_iff_nonempty.mpr ⟨x, hxU⟩⟩, hUV⟩⟩

/-- In a topological space $X$, every topological basis $\mathcal{B}$ not containing $\emptyset$
is a $\pi$-base for $X$. -/
theorem IsTopologicalBasis.isPiBase_of_notMem_empty {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (hempty : ∅ ∉ B) : IsPiBase B := by
  have hdiff : B \ {∅} = B := Set.sdiff_singleton_eq_self hempty
  exact hdiff ▸ hB.isPiBase_sdiff_empty

/-- The family of all nonempty open subsets of a topological space $X$ is a $\pi$-base for $X$. -/
theorem isPiBase_setOf_isOpen_and_nonempty :
    IsPiBase {U : Set X | IsOpen U ∧ U.Nonempty} :=
  ⟨fun _ hU ↦ hU, fun V hV hne ↦ ⟨V, ⟨hV, hne⟩, Set.Subset.rfl⟩⟩

/-- Every second-countable topological space has a $\sigma$-disjoint $\pi$-base. -/
theorem HasSigmaDisjointPiBase.of_secondCountableTopology [SecondCountableTopology X] :
    HasSigmaDisjointPiBase X := by
  obtain ⟨B, hBcount, hempty, hBbasis⟩ := exists_countable_basis X
  exact ⟨B, hBbasis.isPiBase_of_notMem_empty hempty, hBcount.isSigmaDisjointFamily⟩

end PiBases

end TopologicalSpace


namespace Homeomorph

section Transfer

open _root_.Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$
maps a $\pi$-base of $X$ to a $\pi$-base of $Y$. -/
theorem isPiBase_image (e : X ≃ₜ Y) {P : Set (Set X)} (hP : IsPiBase P) :
    IsPiBase ((Set.image e) '' P) := by
  refine ⟨fun U hU ↦ ?_, fun V hV hne ↦ ?_⟩
  · rcases hU with ⟨U₀, hU₀, rfl⟩
    exact ⟨e.isOpenMap U₀ (hP.isOpen hU₀), (hP.nonempty hU₀).image e⟩
  · have hV' : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
    have hne' : (e ⁻¹' V).Nonempty := by
      rcases hne with ⟨y, hy⟩
      exact ⟨e.symm y, by simpa using hy⟩
    obtain ⟨U₀, hU₀, hsub⟩ := hP.exists_subset hV' hne'
    refine ⟨e '' U₀, mem_image_of_mem _ hU₀, ?_⟩
    rwa [image_subset_iff]

private lemma image_symm_image_eq (e : X ≃ₜ Y) (P : Set (Set X)) :
    (Set.image e.symm) '' ((Set.image e) '' P) = P := by
  rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the direct
image of a family $\mathcal{P}$ of subsets of $X$ is a $\pi$-base in $Y$ if and only if
$\mathcal{P}$ is a $\pi$-base in $X$. -/
lemma isPiBase_image_iff (e : X ≃ₜ Y) {P : Set (Set X)} :
    IsPiBase ((Set.image e) '' P) ↔ IsPiBase P :=
  ⟨fun h ↦ image_symm_image_eq e P ▸ e.symm.isPiBase_image h, e.isPiBase_image⟩

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$
preserves $\sigma$-disjointness of set families. -/
lemma isSigmaDisjointFamily_image (e : X ≃ₜ Y) {P : Set (Set X)}
    (hP : P.IsSigmaDisjointFamily) :
    ((Set.image e) '' P).IsSigmaDisjointFamily :=
  e.injective.isSigmaDisjointFamily_image hP

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the direct
image of a family $\mathcal{P}$ of subsets of $X$ is $\sigma$-disjoint in $Y$ if and only if
$\mathcal{P}$ is $\sigma$-disjoint in $X$. -/
lemma isSigmaDisjointFamily_image_iff (e : X ≃ₜ Y) {P : Set (Set X)} :
    ((Set.image e) '' P).IsSigmaDisjointFamily ↔ P.IsSigmaDisjointFamily :=
  ⟨fun h ↦ image_symm_image_eq e P ▸ e.symm.isSigmaDisjointFamily_image h,
    e.isSigmaDisjointFamily_image⟩

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$
maps a $\sigma$-disjoint $\pi$-base of $X$ to a $\sigma$-disjoint $\pi$-base of $Y$. -/
lemma isSigmaDisjointPiBase_image (e : X ≃ₜ Y) {P : Set (Set X)}
    (hP : IsSigmaDisjointPiBase P) :
    IsSigmaDisjointPiBase ((Set.image e) '' P) :=
  ⟨e.isPiBase_image hP.isPiBase, e.isSigmaDisjointFamily_image hP.isSigmaDisjointFamily⟩

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the direct
image of a family $\mathcal{P}$ of subsets of $X$ is a $\sigma$-disjoint $\pi$-base in $Y$ if and
only if $\mathcal{P}$ is a $\sigma$-disjoint $\pi$-base in $X$. -/
lemma isSigmaDisjointPiBase_image_iff (e : X ≃ₜ Y) {P : Set (Set X)} :
    IsSigmaDisjointPiBase ((Set.image e) '' P) ↔ IsSigmaDisjointPiBase P := by
  simp only [isSigmaDisjointPiBase_iff, e.isPiBase_image_iff, e.isSigmaDisjointFamily_image_iff]

/-- Homeomorphic topological spaces $X$ and $Y$ have equivalent
`TopologicalSpace.HasSigmaDisjointPiBase` predicates. -/
theorem hasSigmaDisjointPiBase_iff (e : X ≃ₜ Y) :
    HasSigmaDisjointPiBase X ↔ HasSigmaDisjointPiBase Y :=
  ⟨fun ⟨P, hP⟩ ↦ ⟨(Set.image e) '' P, e.isSigmaDisjointPiBase_image hP⟩,
    fun ⟨Q, hQ⟩ ↦ ⟨(Set.image e.symm) '' Q, e.symm.isSigmaDisjointPiBase_image hQ⟩⟩

end Transfer

end Homeomorph


namespace TopologicalSpace

section MetrizableSigmaDisjointPiBase

open Set

private lemma exists_maximal_forall_and_pairwise {α : Type*} (P : α → Prop)
    (R : α → α → Prop) :
    ∃ F : Set α, Maximal (fun G : Set α ↦ (∀ x ∈ G, P x) ∧ G.Pairwise R) F := by
  refine zorn_subset {G : Set α | (∀ x ∈ G, P x) ∧ G.Pairwise R} fun c hc hchain ↦
    ⟨⋃₀ c, ⟨?_, ?_⟩, fun G hG ↦ Set.subset_sUnion_of_mem hG⟩
  · rintro x ⟨G, hGc, hxG⟩
    exact (hc hGc).1 x hxG
  · rintro x ⟨G₁, hG₁c, hxG₁⟩ y ⟨G₂, hG₂c, hyG₂⟩ hne
    rcases hchain.total hG₁c hG₂c with hle | hle
    · exact (hc hG₂c).2 (hle hxG₁) hyG₂ hne
    · exact (hc hG₁c).2 hxG₁ (hle hyG₂) hne

/-- In a pseudometric space $X$, for any bound $\varepsilon \in \mathbb{R}$ there exists a maximal
pairwise disjoint family of open balls of positive radius at most $\varepsilon$. -/
lemma _root_.Metric.exists_maximal_disjoint_smallBall_family (X : Type*) [PseudoMetricSpace X]
    (ε : ℝ) :
    ∃ F : Set (Set X),
      Maximal
        (fun G : Set (Set X) ↦
          (∀ U ∈ G, ∃ x : X, ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ U = Metric.ball x r) ∧ G.Pairwise Disjoint)
        F :=
  exists_maximal_forall_and_pairwise
    (fun U ↦ ∃ x : X, ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ U = Metric.ball x r) Disjoint

/-- Every pseudometric space has a $\sigma$-disjoint $\pi$-base. -/
theorem _root_.Metric.hasSigmaDisjointPiBase (X : Type*) [PseudoMetricSpace X] :
    TopologicalSpace.HasSigmaDisjointPiBase X := by
  choose F hF using fun n : ℕ ↦
    Metric.exists_maximal_disjoint_smallBall_family X (1 / ((n : ℝ) + 1))
  refine ⟨⋃ n : ℕ, F n, ⟨⟨?_, ?_⟩, ⟨F, rfl, fun n ↦ (hF n).prop.2⟩⟩⟩
  · rintro U hU
    rcases mem_iUnion.mp hU with ⟨n, hUn⟩
    rcases (hF n).prop.1 U hUn with ⟨x, r, hr, -, rfl⟩
    exact ⟨Metric.isOpen_ball, ⟨x, Metric.mem_ball_self hr⟩⟩
  · rintro V hV ⟨x, hx⟩
    obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.mp hV x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 3)
    set r : ℝ := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by positivity
    have h_inter : ∃ U ∈ F n, (U ∩ Metric.ball x r).Nonempty := by
      by_contra! hdisj
      have hdisj' : ∀ U ∈ F n, Disjoint U (Metric.ball x r) := fun U hU ↦
        disjoint_iff_inter_eq_empty.mpr (hdisj U hU)
      have h_ins_prop :
          (∀ U ∈ insert (Metric.ball x r) (F n), ∃ y : X, ∃ s : ℝ,
            0 < s ∧ s ≤ 1 / ((n : ℝ) + 1) ∧ U = Metric.ball y s) ∧
            (insert (Metric.ball x r) (F n)).Pairwise Disjoint := by
        refine ⟨?_, ?_⟩
        · rintro U (rfl | hU)
          · exact ⟨x, r, hr, le_rfl, rfl⟩
          · exact (hF n).prop.1 U hU
        · rw [pairwise_insert]
          exact ⟨(hF n).prop.2, fun U hU _ ↦ ⟨(hdisj' U hU).symm, hdisj' U hU⟩⟩
      have hmem : Metric.ball x r ∈ F n := by
        have hsub := (hF n).le_of_ge h_ins_prop (subset_insert (Metric.ball x r) (F n))
        exact hsub (mem_insert (Metric.ball x r) (F n))
      exact absurd (Metric.mem_ball_self hr)
        (disjoint_left.mp (hdisj' (Metric.ball x r) hmem) (Metric.mem_ball_self hr))
    rcases h_inter with ⟨U, hUn, z, hzU, hzx⟩
    rcases (hF n).prop.1 U hUn with ⟨y, s, hs, hsr, rfl⟩
    refine ⟨Metric.ball y s, mem_iUnion.mpr ⟨n, hUn⟩, fun w hw ↦ hballV ?_⟩
    rw [Metric.mem_ball] at hw hzU hzx ⊢
    have h₁ : dist w x ≤ dist w z + dist z x := dist_triangle w z x
    have h₂ : dist w z ≤ dist w y + dist y z := dist_triangle w y z
    have h₃ : dist y z = dist z y := dist_comm y z
    linarith

/-- Every pseudometrizable topological space has a $\sigma$-disjoint $\pi$-base. -/
theorem PseudoMetrizableSpace.hasSigmaDisjointPiBase
    (X : Type*) [TopologicalSpace X] [PseudoMetrizableSpace X] :
    HasSigmaDisjointPiBase X := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact Metric.hasSigmaDisjointPiBase X

/-- Every metrizable topological space has a $\sigma$-disjoint $\pi$-base. -/
theorem MetrizableSpace.hasSigmaDisjointPiBase
    (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    HasSigmaDisjointPiBase X :=
  PseudoMetrizableSpace.hasSigmaDisjointPiBase X

end MetrizableSigmaDisjointPiBase


section CocountableAndRealWitnesses

open Set

/-- The type of subsets of $\mathbb{N}$, equipped with the cocountable topology in which a subset
$U$ is open if and only if $U = \emptyset$ or $U^{\mathrm{c}}$ is countable. -/
@[ext]
structure CocountableSetNat where
  /-- The underlying subset of $\mathbb{N}$. -/
  val : Set ℕ

/-- Projection of `TopologicalSpace.CocountableSetNat.mk` onto its underlying subset of
$\mathbb{N}$. -/
@[simp]
lemma CocountableSetNat.val_mk (s : Set ℕ) : (CocountableSetNat.mk s).val = s :=
  rfl

/-- Eta reduction for `TopologicalSpace.CocountableSetNat`. -/
@[simp]
lemma CocountableSetNat.mk_val (x : CocountableSetNat) : CocountableSetNat.mk x.val = x :=
  rfl

/-- `TopologicalSpace.CocountableSetNat` is nontrivial since $\emptyset \ne \mathbb{N}$. -/
instance instNontrivialCocountableSetNat : Nontrivial CocountableSetNat :=
  ⟨⟨∅⟩, ⟨Set.univ⟩, fun h ↦ empty_ne_univ (congr_arg CocountableSetNat.val h)⟩

/-- The cocountable topology on `TopologicalSpace.CocountableSetNat`, where $U$ is open if and only
if $U = \emptyset$ or $U^{\mathrm{c}}$ is countable. -/
instance instTopologicalSpaceCocountableSetNat : TopologicalSpace CocountableSetNat where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hUc
    · exact Or.inl (empty_inter V)
    rcases hV with rfl | hVc
    · exact Or.inl (inter_empty U)
    rw [compl_inter]
    exact Or.inr (hUc.union hVc)
  isOpen_sUnion S hS := by
    by_cases hne : ∃ U ∈ S, U.Nonempty
    · rcases hne with ⟨U, hUS, hUne⟩
      rcases hS U hUS with rfl | hUc
      · exact False.elim (not_nonempty_empty hUne)
      · exact Or.inr (hUc.mono (compl_subset_compl.mpr (subset_sUnion_of_mem hUS)))
    · push Not at hne
      exact Or.inl (sUnion_eq_empty.mpr hne)

/-- Unfolding characterization of open sets in `TopologicalSpace.CocountableSetNat`: a subset $U$
is open if and only if $U = \emptyset$ or $U^{\mathrm{c}}$ is countable. -/
@[grind =]
lemma isOpen_cocountableSetNat_iff {U : Set CocountableSetNat} :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Countable :=
  Iff.rfl

/-- The full space `TopologicalSpace.CocountableSetNat` is uncountable. -/
lemma not_countable_univ_cocountableSetNat :
    ¬ (Set.univ : Set CocountableSetNat).Countable := by
  intro hc
  have : Countable CocountableSetNat := countable_univ_iff.mp hc
  have hinj : Function.Injective CocountableSetNat.mk :=
    fun _ _ h ↦ congr_arg CocountableSetNat.val h
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- Every discrete subspace $D$ of `TopologicalSpace.CocountableSetNat` is countable. -/
lemma countable_of_discreteTopology_cocountableSetNat {D : Set CocountableSetNat}
    [DiscreteTopology D] : D.Countable := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x, hxD⟩
  · exact countable_empty
  · have hopen : IsOpen ({⟨x, hxD⟩} : Set D) := isOpen_discrete _
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨U, hUopen, hUeq⟩
    have hxU : x ∈ U := by
      have : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]
        exact mem_singleton _
      exact this
    rcases isOpen_cocountableSetNat_iff.mp hUopen with rfl | hUc
    · exact False.elim hxU
    · have hsub : D \ {x} ⊆ Uᶜ := by
        intro y ⟨hyD, hyne⟩ hyU
        have hmem : (⟨y, hyD⟩ : D) ∈ Subtype.val ⁻¹' U := hyU
        rw [hUeq, mem_singleton_iff, Subtype.ext_iff] at hmem
        exact hyne hmem
      have hdiff : (D \ {x}).Countable := hUc.mono hsub
      have hDeq : D = insert x (D \ {x}) := (insert_sdiff_self_of_mem hxD).symm
      rw [hDeq]
      exact hdiff.insert x

/-- No countable subset $D$ of `TopologicalSpace.CocountableSetNat` is dense in
`TopologicalSpace.CocountableSetNat`. -/
lemma not_dense_of_countable_cocountableSetNat {D : Set CocountableSetNat}
    (hD : D.Countable) : ¬ Dense D := by
  intro hdense
  have hopen : IsOpen Dᶜ := isOpen_cocountableSetNat_iff.mpr (Or.inr (by simpa using hD))
  have hne : Dᶜ.Nonempty := by
    rw [nonempty_compl]
    intro hDeq
    exact not_countable_univ_cocountableSetNat (hDeq ▸ hD)
  rcases hdense.inter_open_nonempty Dᶜ hopen hne with ⟨x, hxDc, hxD⟩
  exact hxDc hxD

/-- Non-tautology witness for `DiscreteTopology`: the full space
`TopologicalSpace.CocountableSetNat` is not a discrete subspace. -/
theorem not_discreteTopology_univ_cocountableSetNat :
    ¬ DiscreteTopology (Set.univ : Set CocountableSetNat) :=
  fun _ ↦ not_countable_univ_cocountableSetNat
    countable_of_discreteTopology_cocountableSetNat

/-- In `TopologicalSpace.CocountableSetNat`, no two nonempty open subsets are disjoint. -/
lemma not_disjoint_of_isOpen_nonempty_cocountableSetNat {U₁ U₂ : Set CocountableSetNat}
    (hU₁ : IsOpen U₁) (hne₁ : U₁.Nonempty) (hU₂ : IsOpen U₂) (hne₂ : U₂.Nonempty) :
    ¬ Disjoint U₁ U₂ := by
  intro hdisj
  rcases isOpen_cocountableSetNat_iff.mp hU₁ with rfl | hU₁c
  · exact not_nonempty_empty hne₁
  rcases isOpen_cocountableSetNat_iff.mp hU₂ with rfl | hU₂c
  · exact not_nonempty_empty hne₂
  have huniv : (Set.univ : Set CocountableSetNat) = U₁ᶜ ∪ U₂ᶜ := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hdisj, compl_empty]
  exact not_countable_univ_cocountableSetNat (huniv ▸ hU₁c.union hU₂c)

/-- Non-tautology witness for `TopologicalSpace.HasSigmaDisjointPiBase`:
`TopologicalSpace.CocountableSetNat` does not have a $\sigma$-disjoint $\pi$-base. -/
theorem not_hasSigmaDisjointPiBase_cocountableSetNat :
    ¬ HasSigmaDisjointPiBase CocountableSetNat := by
  rintro ⟨P, hPpi, F, rfl, hFdisj⟩
  have hFsub : ∀ n : ℕ, (F n).Subsingleton := by
    intro n U₁ hU₁ U₂ hU₂
    by_contra hne
    have hU₁P : U₁ ∈ ⋃ m : ℕ, F m := mem_iUnion.mpr ⟨n, hU₁⟩
    have hU₂P : U₂ ∈ ⋃ m : ℕ, F m := mem_iUnion.mpr ⟨n, hU₂⟩
    exact not_disjoint_of_isOpen_nonempty_cocountableSetNat
      (hPpi.isOpen hU₁P) (hPpi.nonempty hU₁P) (hPpi.isOpen hU₂P) (hPpi.nonempty hU₂P)
      (hFdisj n hU₁ hU₂ hne)
  have hPcount : (⋃ n : ℕ, F n).Countable :=
    countable_iUnion fun n ↦ (hFsub n).countable
  have : Countable (⋃ n : ℕ, F n) := hPcount.to_subtype
  choose f hf using fun U : (⋃ n : ℕ, F n) ↦ hPpi.nonempty U.property
  have hrange : (range f).Countable := countable_range f
  have hVopen : IsOpen (range f)ᶜ :=
    isOpen_cocountableSetNat_iff.mpr (Or.inr (by simpa using hrange))
  have hVne : (range f)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro heq
    exact not_countable_univ_cocountableSetNat (heq ▸ hrange)
  obtain ⟨U, hUP, hUV⟩ := hPpi.exists_subset hVopen hVne
  exact hUV (hf ⟨U, hUP⟩) (mem_range_self (⟨U, hUP⟩ : ⋃ n : ℕ, F n))

/-- Non-tautology witness for `Set.IsSigmaDisjointFamily`: the family of all nonempty open subsets
of `TopologicalSpace.CocountableSetNat` is not $\sigma$-disjoint. -/
theorem not_isSigmaDisjointFamily_open_nonempty_cocountableSetNat :
    ¬ {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty}.IsSigmaDisjointFamily :=
  fun h ↦ not_hasSigmaDisjointPiBase_cocountableSetNat
    ⟨{U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty}, isPiBase_setOf_isOpen_and_nonempty, h⟩

/-- Non-tautology witness for `TopologicalSpace.IsPiBase` on the real line $\mathbb{R}$: the empty
family is not a $\pi$-base. -/
theorem not_isPiBase_empty_real : ¬ IsPiBase (∅ : Set (Set ℝ)) := by
  intro h
  obtain ⟨U, hU, -⟩ := h.exists_subset isOpen_univ ⟨0, trivial⟩
  exact hU

/-- Non-tautology witness for `TopologicalSpace.IsSigmaDisjointPiBase` on the real line
$\mathbb{R}$: the empty family is not a $\sigma$-disjoint $\pi$-base. -/
theorem not_isSigmaDisjointPiBase_empty_real :
    ¬ IsSigmaDisjointPiBase (∅ : Set (Set ℝ)) :=
  fun h ↦ not_isPiBase_empty_real h.isPiBase

/-- Non-vacuity witness for `TopologicalSpace.HasSigmaDisjointPiBase`: the Euclidean real line
$\mathbb{R}$ has a $\sigma$-disjoint $\pi$-base. -/
theorem hasSigmaDisjointPiBase_real : HasSigmaDisjointPiBase ℝ :=
  Metric.hasSigmaDisjointPiBase ℝ

/-- Non-vacuity witness for `TopologicalSpace.IsPiBase` on the real line $\mathbb{R}$: the family
of all nonempty open subsets is a $\pi$-base. -/
theorem isPiBase_open_nonempty_real :
    IsPiBase {U : Set ℝ | IsOpen U ∧ U.Nonempty} :=
  isPiBase_setOf_isOpen_and_nonempty

/-- Non-vacuity witness for `Set.IsSigmaDisjointFamily` on the real line $\mathbb{R}$: removing
$\emptyset$ from a countable topological basis produces a $\sigma$-disjoint family. -/
theorem isSigmaDisjointFamily_countableBasis_sdiff_empty_real :
    (countableBasis ℝ \ {∅}).IsSigmaDisjointFamily :=
  ((countable_countableBasis ℝ).mono sdiff_subset).isSigmaDisjointFamily

/-- Non-vacuity witness for `TopologicalSpace.IsSigmaDisjointPiBase` on the real line
$\mathbb{R}$: removing $\emptyset$ from a countable topological basis produces a $\sigma$-disjoint
$\pi$-base. -/
theorem isSigmaDisjointPiBase_countableBasis_sdiff_empty_real :
    IsSigmaDisjointPiBase (countableBasis ℝ \ {∅}) :=
  ⟨(isBasis_countableBasis ℝ).isPiBase_sdiff_empty,
    isSigmaDisjointFamily_countableBasis_sdiff_empty_real⟩

end CocountableAndRealWitnesses

end TopologicalSpace
