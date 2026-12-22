module

public import PaperLib.Topology.Hyperspace.FiniteSubset
public import PaperLib.Topology.Metrizable.Bing

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Closeds

/-!
# Exact-$k$ Finite Subset Hyperspaces with the Vietoris Topology

This module develops the exact-$k$ finite subset hyperspace $\mathcal{F}_k(X)$
(`TopologicalSpace.ExactFiniteSubsets X k`) of compact subsets $K \subseteq X$ of exact finite
cardinality $|K| = k$, endowed with the subspace Vietoris topology inherited from
`TopologicalSpace.Compacts X`, together with its canonical API, separation and countability
instances, $\sigma$-locally finite open bases and metrizability, closed box subsets and product
homeomorphisms, and $\sigma$-locally finite closed box covers on $\mathcal{F}_k(X)$ and its finite
powers $(\mathcal{F}_k(X))^m$.

## Main declarations

- `TopologicalSpace.ExactFiniteSubsets`: the exact-$k$ finite subset hyperspace
  $\mathcal{F}_k(X) = \{K \in \mathcal{K}(X) \mid K \text{ finite, } |K| = k\}$ with the induced
  Vietoris topology, `SetLike` / `PartialOrder` / `CanLift` instances, extensionality
  (`ExactFiniteSubsets.ext`, `ExactFiniteSubsets.coe_injective`), canonical embeddings
  (`ExactFiniteSubsets.toCompacts`, `ExactFiniteSubsets.toNonemptyCompacts`,
  `ExactFiniteSubsets.toFiniteSubsets`), degree-$1$ homeomorphism
  (`ExactFiniteSubsets.singletonHomeomorph`), and separation / countability instances (`T0Space`,
  `T1Space`, `T2Space`, `RegularSpace`, `T3Space`, `SecondCountableTopology`).
- `TopologicalSpace.MetrizableSpace.exists_sigmaLocallyFinite_isOpen_basis`: every metrizable
  topological space admits a $\sigma$-locally finite open basis `ℬ : ℕ → ι → Set X`.
- `TopologicalSpace.ExactFiniteSubsets.instMetrizableSpace`: `ExactFiniteSubsets X k` is
  metrizable whenever $X$ is metrizable.
- `TopologicalSpace.ExactFiniteSubsets.box`, `TopologicalSpace.ExactFiniteSubsets.isClosed_box`,
  `TopologicalSpace.ExactFiniteSubsets.isClosed_box'`,
  `TopologicalSpace.ExactFiniteSubsets.finsetRange`,
  `TopologicalSpace.ExactFiniteSubsets.boxHomeomorph`: closed box sets
  $\mathrm{box}(U) = \{A \in \mathcal{F}_k(X) \mid \forall i,\, (A \cap \overline{U_i}) \neq
  \emptyset\}$ and the homeomorphism $\prod_{i < k} \overline{U_i} \simeq_t \mathrm{box}(U)$ when
  the closures $\overline{U_i}$ are pairwise disjoint.
- `TopologicalSpace.ExactFiniteSubsets.exists_sigmaLocallyFinite_isClosed_cover_box`,
  `TopologicalSpace.ExactFiniteSubsets.finPiProdHomeomorph`,
  `TopologicalSpace.ExactFiniteSubsets.piBoxClosedTarget`,
  `TopologicalSpace.ExactFiniteSubsets.piBoxHomeomorph`,
  `TopologicalSpace.ExactFiniteSubsets.exists_sigmaLocallyFinite_isClosed_cover_pi_box`:
  $\sigma$-locally finite closed box covers of `ExactFiniteSubsets X k` and of finite powers
  `Fin m → ExactFiniteSubsets X k` whose pieces are homeomorphic to closed subsets of
  `(Fin m → Fin k → X) ≃ₜ (Fin (m * k) → X)`.

## References

* Arkady Leiderman, Vesko Valov, *On densely defined linear continuous operators between
  function spaces*, arXiv:2609.37271 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped Uniformity

universe u v

namespace TopologicalSpace

/-! ### Part 1: Carrier, Canonical API, Embeddings, and Separation Instances -/

/-- For a topological space $X$ and $k \in \mathbb{N}$, the exact-$k$ finite subset hyperspace
$\mathcal{F}_k(X)$ consists of all compact subsets $K \subseteq X$ that are finite of cardinality
$|K| = k$, equipped with the subspace Vietoris topology inherited from `Compacts X`. -/
def ExactFiniteSubsets (X : Type u) [TopologicalSpace X] (k : ℕ) : Type u :=
  {K : Compacts X // (K : Set X).Finite ∧ (K : Set X).ncard = k}

namespace ExactFiniteSubsets

section BasicAPI
variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- `ExactFiniteSubsets X k` embeds into `Set X` via the underlying set of its compact carrier. -/
instance instSetLike : SetLike (ExactFiniteSubsets X k) X where
  coe A := (A.val : Set X)
  coe_injective _ _ h := Subtype.ext (Compacts.ext h)

/-- Subset inclusion induces a partial order on `ExactFiniteSubsets X k`. -/
instance instPartialOrder : PartialOrder (ExactFiniteSubsets X k) :=
  .ofSetLike (ExactFiniteSubsets X k)

/-- Constructor for `ExactFiniteSubsets X k` from a compact set, finiteness, and cardinality. -/
def mk (K : Compacts X) (hfin : (K : Set X).Finite) (hcard : (K : Set X).ncard = k) :
    ExactFiniteSubsets X k :=
  ⟨K, hfin, hcard⟩

/-- The underlying set of `ExactFiniteSubsets.mk K hfin hcard` equals `(K : Set X)`. -/
@[simp, grind =]
lemma coe_mk (K : Compacts X) (hfin : (K : Set X).Finite) (hcard : (K : Set X).ncard = k) :
    (ExactFiniteSubsets.mk K hfin hcard : Set X) = K := rfl

/-- Membership in `ExactFiniteSubsets.mk K hfin hcard` reduces to membership in `K`. -/
@[simp, grind =]
lemma mem_mk {K : Compacts X} {hfin : (K : Set X).Finite} {hcard : (K : Set X).ncard = k}
    {x : X} : x ∈ ExactFiniteSubsets.mk K hfin hcard ↔ x ∈ K := Iff.rfl

/-- Coercion from `ExactFiniteSubsets X k` to `Set X` is injective. -/
lemma coe_injective : Function.Injective ((↑) : ExactFiniteSubsets X k → Set X) :=
  SetLike.coe_injective

/-- Two elements of `ExactFiniteSubsets X k` have equal underlying sets iff they are equal. -/
lemma coe_inj {A B : ExactFiniteSubsets X k} : (A : Set X) = B ↔ A = B :=
  SetLike.coe_set_eq

/-- Extensionality for `ExactFiniteSubsets X k`: equality of underlying subsets implies equality. -/
@[ext]
theorem ext {A B : ExactFiniteSubsets X k} (h : (A : Set X) = B) : A = B :=
  Subtype.ext (Compacts.ext h)

/-- Every member of `ExactFiniteSubsets X k` is a finite subset of $X$. -/
lemma finite (A : ExactFiniteSubsets X k) : (A : Set X).Finite := A.property.1

/-- Every member of `ExactFiniteSubsets X k` has exact cardinality $k$. -/
lemma ncard_eq (A : ExactFiniteSubsets X k) : (A : Set X).ncard = k := A.property.2

/-- Every member of `ExactFiniteSubsets X k` is compact in $X$. -/
lemma isCompact (A : ExactFiniteSubsets X k) : IsCompact (A : Set X) := A.val.isCompact

/-- For $1 \le k$, every member of `ExactFiniteSubsets X k` is nonempty. -/
lemma nonempty (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) : (A : Set X).Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [A.ncard_eq]; omega)

/-- Any finite subset of $X$ of cardinality $k$ lifts to `ExactFiniteSubsets X k`. -/
instance instCanLift :
    CanLift (Set X) (ExactFiniteSubsets X k) (↑) (fun A ↦ A.Finite ∧ A.ncard = k) where
  prf A hA := ⟨⟨⟨A, hA.1.isCompact⟩, hA.1, hA.2⟩, rfl⟩

/-- `ExactFiniteSubsets X 0` has a unique element, namely the empty compact set `⊥`. -/
instance instUniqueZero : Unique (ExactFiniteSubsets X 0) where
  default := ⟨⊥, Set.finite_empty, Set.ncard_empty X⟩
  uniq A := ext ((Set.ncard_eq_zero (hs := A.finite)).mp A.ncard_eq)

/-- Over an empty carrier $X$, `ExactFiniteSubsets X k` is empty whenever $k \neq 0$. -/
instance instIsEmptyOfIsEmpty [NeZero k] [IsEmpty X] : IsEmpty (ExactFiniteSubsets X k) :=
  ⟨fun A ↦ isEmptyElim (A.nonempty (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))).some⟩

/-- Canonical inclusion of `ExactFiniteSubsets X k` into `Compacts X`. -/
def toCompacts (A : ExactFiniteSubsets X k) : Compacts X := A.val

/-- Definitional unfolding of `ExactFiniteSubsets.toCompacts`. -/
lemma toCompacts_def (A : ExactFiniteSubsets X k) : A.toCompacts = A.val := rfl

/-- The underlying set of `A.toCompacts` equals `(A : Set X)`. -/
@[simp, grind =]
lemma coe_toCompacts (A : ExactFiniteSubsets X k) : (A.toCompacts : Set X) = A := rfl

/-- Membership in `A.toCompacts` coincides with membership in `A`. -/
@[simp, grind =]
lemma mem_toCompacts {A : ExactFiniteSubsets X k} {x : X} : x ∈ A.toCompacts ↔ x ∈ A :=
  Iff.rfl

/-- The canonical inclusion `ExactFiniteSubsets.toCompacts` is injective. -/
lemma toCompacts_injective : Function.Injective (toCompacts (X := X) (k := k)) :=
  Subtype.val_injective

/-- Two elements of `ExactFiniteSubsets X k` have equal compact carriers iff they are equal. -/
@[simp, grind =]
lemma toCompacts_inj {A B : ExactFiniteSubsets X k} : A.toCompacts = B.toCompacts ↔ A = B :=
  toCompacts_injective.eq_iff

/-- `ExactFiniteSubsets X k` carries the subspace Vietoris topology induced from `Compacts X`. -/
instance instTopologicalSpace : TopologicalSpace (ExactFiniteSubsets X k) :=
  TopologicalSpace.induced Subtype.val inferInstance

/-- `ExactFiniteSubsets.toCompacts` is topologically inducing. -/
@[fun_prop]
lemma isInducing_toCompacts : Topology.IsInducing (toCompacts (X := X) (k := k)) := ⟨rfl⟩

/-- `ExactFiniteSubsets.toCompacts` is a topological embedding. -/
@[fun_prop]
theorem isEmbedding_toCompacts : Topology.IsEmbedding (toCompacts (X := X) (k := k)) :=
  ⟨isInducing_toCompacts, toCompacts_injective⟩

/-- `ExactFiniteSubsets.toCompacts` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toCompacts : Continuous (toCompacts (X := X) (k := k)) :=
  isInducing_toCompacts.continuous

/-- For $1 \le k$, canonical inclusion of `ExactFiniteSubsets X k` into `NonemptyCompacts X`. -/
def toNonemptyCompacts (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) : NonemptyCompacts X :=
  ⟨A.val, A.nonempty hk⟩

/-- Definitional unfolding of `ExactFiniteSubsets.toNonemptyCompacts`. -/
lemma toNonemptyCompacts_def (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) :
    A.toNonemptyCompacts hk = ⟨A.val, A.nonempty hk⟩ := rfl

/-- The underlying set of `A.toNonemptyCompacts hk` equals `(A : Set X)`. -/
@[simp, grind =]
lemma coe_toNonemptyCompacts (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) :
    (A.toNonemptyCompacts hk : Set X) = A := rfl

/-- Composing `toNonemptyCompacts hk` with `NonemptyCompacts.toCompacts` equals `toCompacts`. -/
@[simp, grind =]
lemma toCompacts_toNonemptyCompacts (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) :
    (A.toNonemptyCompacts hk).toCompacts = A.toCompacts := rfl

/-- For $1 \le k$, `ExactFiniteSubsets.toNonemptyCompacts hk` is a topological embedding. -/
theorem isEmbedding_toNonemptyCompacts (hk : 1 ≤ k) :
    Topology.IsEmbedding (toNonemptyCompacts (X := X) hk) :=
  NonemptyCompacts.isEmbedding_toCompacts.of_comp_iff.mp isEmbedding_toCompacts

/-- For $1 \le k$, `ExactFiniteSubsets.toNonemptyCompacts hk` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toNonemptyCompacts (hk : 1 ≤ k) :
    Continuous (toNonemptyCompacts (X := X) hk) :=
  (isEmbedding_toNonemptyCompacts hk).continuous

/-- For $1 \le k$, canonical inclusion of `ExactFiniteSubsets X k` into `FiniteSubsets X k`. -/
def toFiniteSubsets (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) : FiniteSubsets X k :=
  ⟨A, A.finite, A.nonempty hk, A.ncard_eq.le⟩

/-- Definitional unfolding of `ExactFiniteSubsets.toFiniteSubsets`. -/
lemma toFiniteSubsets_def (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) :
    A.toFiniteSubsets hk = ⟨A, A.finite, A.nonempty hk, A.ncard_eq.le⟩ := rfl

/-- The underlying set of `A.toFiniteSubsets hk` equals `(A : Set X)`. -/
@[simp, grind =]
lemma coe_toFiniteSubsets (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) :
    (A.toFiniteSubsets hk : Set X) = A := rfl

/-- Membership in `A.toFiniteSubsets hk` coincides with membership in `A`. -/
@[simp, grind =]
lemma mem_toFiniteSubsets {hk : 1 ≤ k} {A : ExactFiniteSubsets X k} {x : X} :
    x ∈ A.toFiniteSubsets hk ↔ x ∈ A := Iff.rfl

/-- The canonical inclusion `ExactFiniteSubsets.toFiniteSubsets hk` is injective. -/
lemma toFiniteSubsets_injective (hk : 1 ≤ k) :
    Function.Injective (toFiniteSubsets (X := X) hk) :=
  fun _ _ h ↦ coe_injective (congrArg (SetLike.coe : FiniteSubsets X k → Set X) h)

/-- Equality after applying `ExactFiniteSubsets.toFiniteSubsets hk` is equivalent to equality. -/
@[simp, grind =]
lemma toFiniteSubsets_inj (hk : 1 ≤ k) {A B : ExactFiniteSubsets X k} :
    A.toFiniteSubsets hk = B.toFiniteSubsets hk ↔ A = B :=
  (toFiniteSubsets_injective hk).eq_iff

/-- Composing `toFiniteSubsets hk` with `FiniteSubsets.toCompacts` equals `toCompacts`. -/
@[simp, grind =]
lemma toCompacts_toFiniteSubsets (hk : 1 ≤ k) (A : ExactFiniteSubsets X k) :
    (A.toFiniteSubsets hk).toCompacts = A.toCompacts := rfl

/-- For $1 \le k$, `ExactFiniteSubsets.toFiniteSubsets hk` is a topological embedding. -/
theorem isEmbedding_toFiniteSubsets (hk : 1 ≤ k) :
    Topology.IsEmbedding (toFiniteSubsets (X := X) hk) :=
  FiniteSubsets.isEmbedding_toCompacts.of_comp_iff.mp isEmbedding_toCompacts

/-- For $1 \le k$, `ExactFiniteSubsets.toFiniteSubsets hk` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toFiniteSubsets (hk : 1 ≤ k) :
    Continuous (toFiniteSubsets (X := X) hk) :=
  (isEmbedding_toFiniteSubsets hk).continuous

/-- The singleton map sending $x \in X$ to $\{x\} \in \mathcal{F}_1(X)$. -/
def singleton (x : X) : ExactFiniteSubsets X 1 :=
  ⟨{x}, Set.finite_singleton x, Set.ncard_singleton x⟩

/-- Definitional unfolding of `ExactFiniteSubsets.singleton`. -/
lemma singleton_def (x : X) :
    singleton x = ⟨{x}, Set.finite_singleton x, Set.ncard_singleton x⟩ := rfl

/-- The underlying set of `ExactFiniteSubsets.singleton x` is `{x}`. -/
@[simp, grind =]
lemma coe_singleton (x : X) : (singleton x : Set X) = {x} := rfl

/-- `ExactFiniteSubsets.singleton` is a topological embedding. -/
theorem isEmbedding_singleton : Topology.IsEmbedding (singleton (X := X)) :=
  isEmbedding_toCompacts.of_comp_iff.mp Compacts.isEmbedding_singleton

/-- `ExactFiniteSubsets.singleton` is continuous. -/
@[continuity, fun_prop]
theorem continuous_singleton : Continuous (singleton (X := X)) :=
  isEmbedding_singleton.continuous

variable (X) in
/-- For every topological space $X$, `ExactFiniteSubsets.singleton` is a homeomorphism
$X \simeq_t \mathcal{F}_1(X)$. -/
noncomputable def singletonHomeomorph : X ≃ₜ ExactFiniteSubsets X 1 :=
  have hright : ∀ A : ExactFiniteSubsets X 1, singleton (A.nonempty le_rfl).some = A := fun A ↦ by
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp A.ncard_eq
    have hA : A = singleton x := ext hx
    rw [hA]
    exact congrArg singleton (Set.mem_singleton_iff.mp ((singleton x).nonempty le_rfl).some_mem)
  { toFun := singleton
    invFun := fun A ↦ (A.nonempty le_rfl).some
    left_inv := fun x ↦ isEmbedding_singleton.injective (hright (singleton x))
    right_inv := hright
    continuous_toFun := continuous_singleton
    continuous_invFun := isEmbedding_singleton.continuous_iff.mpr (by
      rw [show (singleton ∘ fun A : ExactFiniteSubsets X 1 ↦ (A.nonempty le_rfl).some) = id from
        funext hright]
      exact continuous_id) }

end BasicAPI

section SeparationInstances
variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- Discreteness lifts from $X$ to `ExactFiniteSubsets X k`. -/
instance instDiscreteTopology [DiscreteTopology X] : DiscreteTopology (ExactFiniteSubsets X k) :=
  isEmbedding_toCompacts.discreteTopology

/-- The $T_1$ axiom lifts from $X$ to `ExactFiniteSubsets X k`: distinct $k$-element sets cannot
contain one another, and singleton complements are open in $X$. -/
instance instT1Space [T1Space X] : T1Space (ExactFiniteSubsets X k) := by
  rw [t1Space_iff_exists_open]
  intro A B hAB
  have hnot : ¬ (B : Set X) ⊆ A := fun hsub ↦
    hAB (ext (Set.eq_of_subset_of_ncard_le hsub
      (by rw [B.ncard_eq, A.ncard_eq]) A.finite).symm)
  obtain ⟨b, hbB, hbA⟩ := Set.not_subset.mp hnot
  refine ⟨toCompacts ⁻¹' Compacts.vietorisUpper {b}ᶜ,
    (Compacts.isOpen_vietorisUpper isClosed_singleton.isOpen_compl).preimage continuous_toCompacts,
    ?_, ?_⟩
  · simp only [Set.mem_preimage, Compacts.mem_vietorisUpper_iff, coe_toCompacts,
      Set.subset_compl_singleton_iff]
    exact hbA
  · simp only [Set.mem_preimage, Compacts.mem_vietorisUpper_iff, coe_toCompacts,
      Set.subset_compl_singleton_iff, not_not]
    exact hbB

/-- The $T_0$ axiom holds on `ExactFiniteSubsets X k` whenever $X$ is $T_1$. -/
instance instT0Space [T1Space X] : T0Space (ExactFiniteSubsets X k) := inferInstance

/-- Hausdorffness ($T_2$) lifts from $X$ to `ExactFiniteSubsets X k`. -/
instance instT2Space [T2Space X] : T2Space (ExactFiniteSubsets X k) :=
  isEmbedding_toCompacts.t2Space

/-- Regularity lifts from $X$ to `ExactFiniteSubsets X k`. -/
instance instRegularSpace [RegularSpace X] : RegularSpace (ExactFiniteSubsets X k) :=
  isEmbedding_toCompacts.regularSpace

/-- The $T_3$ axiom lifts from $X$ to `ExactFiniteSubsets X k`. -/
instance instT3Space [T3Space X] : T3Space (ExactFiniteSubsets X k) :=
  isEmbedding_toCompacts.t3Space

/-- Second-countability lifts from $X$ to `ExactFiniteSubsets X k`. -/
instance instSecondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (ExactFiniteSubsets X k) :=
  isEmbedding_toCompacts.secondCountableTopology

end SeparationInstances

end ExactFiniteSubsets

/-! ### Part 2: $\sigma$-Locally Finite Open Bases and Metrizability -/

section Metrizability

/-- Every metrizable topological space admits a $\sigma$-locally finite open basis indexed by
`ℕ → ι → Set X`, where each stage `ℬ n` is locally finite in $X$ and `⋃ n, Set.range (ℬ n)` is a
topological basis of $X$. -/
theorem MetrizableSpace.exists_sigmaLocallyFinite_isOpen_basis
    (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    ∃ (ι : Type u) (ℬ : ℕ → ι → Set X),
      (∀ n i, IsOpen (ℬ n i)) ∧
      (∀ n, LocallyFinite (ℬ n)) ∧
      IsTopologicalBasis (⋃ n, Set.range (ℬ n)) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hcov : ∀ n : ℕ, (⋃ x : X, Metric.ball x (1 / ((n : ℝ) + 1))) = univ := fun n ↦
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, Metric.mem_ball_self (hr n)⟩
  choose ℬ hℬ_open hℬ_cov hℬ_lf hℬ_sub using fun n : ℕ ↦
    _root_.precise_refinement
      (fun x : X ↦ Metric.ball x (1 / ((n : ℝ) + 1)))
      (fun _ ↦ Metric.isOpen_ball) (hcov n)
  refine ⟨X, ℬ, hℬ_open, hℬ_lf, isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · rintro U hU
    rcases mem_iUnion.mp hU with ⟨n, x, rfl⟩
    exact hℬ_open n x
  · intro x U hxU hUo
    obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hUo x hxU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨y, hy⟩ := iUnion_eq_univ_iff.mp (hℬ_cov n) x
    refine ⟨ℬ n y, mem_iUnion.mpr ⟨n, y, rfl⟩, hy, fun z hz ↦ hballU ?_⟩
    have hzy : dist z y < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hℬ_sub n y hz)
    have hxy : dist x y < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hℬ_sub n y hy)
    have hzx : dist z x ≤ dist z y + dist x y := dist_triangle_right z x y
    exact Metric.mem_ball.mpr (by linarith)

namespace ExactFiniteSubsets

/-- Whenever $X$ is metrizable, `ExactFiniteSubsets X k` is metrizable as a subspace of the
Hausdorff-uniform hyperspace `Compacts X`. -/
instance instMetrizableSpace {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {k : ℕ} :
    MetrizableSpace (ExactFiniteSubsets X k) := by
  let : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have : (𝓤 X).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated X
  obtain ⟨V, hB, -⟩ := UniformSpace.has_seq_basis X
  have : (𝓤 (Compacts X)).IsCountablyGenerated :=
    hB.toHasBasis.uniformity_compacts.isCountablyGenerated
  have : PseudoMetrizableSpace (Compacts X) := UniformSpace.pseudoMetrizableSpace
  have : MetrizableSpace (Compacts X) := PseudoMetrizableSpace.toMetrizableSpace
  exact isEmbedding_toCompacts.metrizableSpace

end ExactFiniteSubsets

end Metrizability

/-! ### Part 3: Closed Box Subsets and Product Box Homeomorphism -/

namespace ExactFiniteSubsets

section BoxHomeomorphism
variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- Given $U : \mathrm{Fin}\,k \to \mathrm{Set}\,X$, `ExactFiniteSubsets.box U` consists of
all $A \in \mathcal{F}_k(X)$ meeting $\overline{U_i}$ for every $i \in \mathrm{Fin}\,k$. -/
def box (U : Fin k → Set X) : Set (ExactFiniteSubsets X k) :=
  {A | ∀ i : Fin k, ((A : Set X) ∩ closure (U i)).Nonempty}

/-- Definitional unfolding of `ExactFiniteSubsets.box`. -/
lemma box_def (U : Fin k → Set X) :
    box U = {A : ExactFiniteSubsets X k | ∀ i : Fin k, ((A : Set X) ∩ closure (U i)).Nonempty} :=
  rfl

/-- Membership characterization for `ExactFiniteSubsets.box`. -/
@[simp, grind =]
lemma mem_box_iff {U : Fin k → Set X} {A : ExactFiniteSubsets X k} :
    A ∈ box U ↔ ∀ i : Fin k, ((A : Set X) ∩ closure (U i)).Nonempty := Iff.rfl

/-- Representation of `ExactFiniteSubsets.box U` as a finite intersection of pulled-back lower
Vietoris closed sets `Compacts.vietorisLower (closure (U i))`. -/
lemma box_eq_iInter (U : Fin k → Set X) :
    box U = ⋂ i : Fin k, toCompacts ⁻¹' Compacts.vietorisLower (closure (U i)) := by
  ext A
  simp only [mem_box_iff, Set.mem_iInter, Set.mem_preimage, Compacts.mem_vietorisLower_iff,
    coe_toCompacts]

/-- For every $k$-tuple $U : \mathrm{Fin}\,k \to \mathrm{Set}\,X$ over a topological space $X$,
`ExactFiniteSubsets.box U` is closed in `ExactFiniteSubsets X k`. -/
theorem isClosed_box (U : Fin k → Set X) : IsClosed (box U) := by
  rw [box_eq_iInter]
  exact isClosed_iInter fun i ↦
    (Compacts.isClosed_vietorisLower isClosed_closure).preimage continuous_toCompacts

private lemma subset_iUnion_closure_of_mem_box {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) {A : ExactFiniteSubsets X k}
    (hA : A ∈ box U) : (A : Set X) ⊆ ⋃ i : Fin k, closure (U i) := by
  choose y hyA hycl using hA
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hdisj : Disjoint (closure (U i)) (closure (U j)) := hU hne
    exact Set.disjoint_left.mp hdisj (hycl i) (by rw [hij]; exact hycl j)
  have hrange_eq : Set.range y = (A : Set X) :=
    Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hyA)
      (by rw [Set.ncard_range_of_injective hy_inj, Nat.card_fin, A.ncard_eq]) A.finite
  rw [← hrange_eq, Set.range_subset_iff]
  exact fun i ↦ Set.mem_iUnion.mpr ⟨i, hycl i⟩

/-- Whenever $U : \mathrm{Fin}\,k \to \mathrm{Set}\,X$ has pairwise disjoint closures,
`ExactFiniteSubsets.box U` is closed in `ExactFiniteSubsets X k`. -/
theorem isClosed_box' {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) : IsClosed (box U) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro A hA
  by_cases hsub : (A : Set X) ⊆ ⋃ i : Fin k, closure (U i)
  · have hex : ∃ i : Fin k, ¬ ((A : Set X) ∩ closure (U i)).Nonempty := by
      by_contra hall
      push Not at hall
      exact hA hall
    obtain ⟨i, hi⟩ := hex
    refine ⟨toCompacts ⁻¹' Compacts.vietorisUpper (closure (U i))ᶜ,
      fun B hB hBbox ↦ ?_,
      (Compacts.isOpen_vietorisUpper isClosed_closure.isOpen_compl).preimage
        continuous_toCompacts,
      ?_⟩
    · simp only [Set.mem_preimage, Compacts.mem_vietorisUpper_iff, coe_toCompacts] at hB
      obtain ⟨x, hxB, hxcl⟩ := hBbox i
      exact hB hxB hxcl
    · simp only [Set.mem_preimage, Compacts.mem_vietorisUpper_iff, coe_toCompacts,
        Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty]
      exact Set.not_nonempty_iff_eq_empty.mp hi
  · refine ⟨toCompacts ⁻¹' Compacts.vietorisLower (⋃ i : Fin k, closure (U i))ᶜ,
      fun B hB hBbox ↦ ?_,
      (Compacts.isOpen_vietorisLower
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).isOpen_compl).preimage
        continuous_toCompacts,
      ?_⟩
    · simp only [Set.mem_preimage, Compacts.mem_vietorisLower_iff, coe_toCompacts] at hB
      obtain ⟨x, hxB, hxnot⟩ := hB
      exact hxnot (subset_iUnion_closure_of_mem_box hU hBbox hxB)
    · simp only [Set.mem_preimage, Compacts.mem_vietorisLower_iff, coe_toCompacts]
      exact Set.not_subset.mp hsub

/-- The compact subset of $X$ formed by the finite coordinate range of a $k$-tuple
$x : \mathrm{Fin}\,k \to X$. -/
def finsetRange (x : Fin k → X) : Compacts X :=
  ⟨Set.range x, (Set.finite_range x).isCompact⟩

/-- Definitional unfolding of `ExactFiniteSubsets.finsetRange`. -/
lemma finsetRange_def (x : Fin k → X) :
    finsetRange x = ⟨Set.range x, (Set.finite_range x).isCompact⟩ := rfl

/-- The underlying set of `ExactFiniteSubsets.finsetRange x` is `Set.range x`. -/
@[simp, grind =]
lemma coe_finsetRange (x : Fin k → X) : (finsetRange x : Set X) = Set.range x := rfl

private lemma injective_val_of_pairwise_disjoint {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) (x : ∀ i : Fin k, closure (U i)) :
    Function.Injective (fun i ↦ (x i : X)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hdisj : Disjoint (closure (U i)) (closure (U j)) := hU hne
  exact Set.disjoint_left.mp hdisj (x i).property (by rw [hij]; exact (x j).property)

private lemma unique_mem_box {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) (A : box U) {i : Fin k} {z : X}
    (hzA : z ∈ (A.val : Set X)) (hzcl : z ∈ closure (U i)) :
    (A.property i).some = z := by
  have hy_inj : Function.Injective (fun j ↦ (A.property j).some) := by
    intro j₁ j₂ hij
    dsimp only at hij
    by_contra hne
    have hdisj : Disjoint (closure (U j₁)) (closure (U j₂)) := hU hne
    exact Set.disjoint_left.mp hdisj (A.property j₁).some_mem.2 (by rw [hij]; exact
        (A.property j₂).some_mem.2)
  have hrange : Set.range (fun j ↦ (A.property j).some) = (A.val : Set X) :=
    Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun j ↦ (A.property j).some_mem.1)
      (by rw [Set.ncard_range_of_injective hy_inj, Nat.card_fin, A.val.ncard_eq]) A.val.finite
  obtain ⟨j, hj⟩ := hrange.symm ▸ hzA
  dsimp only at hj
  obtain rfl : j = i := by
    by_contra hne
    have hdisj : Disjoint (closure (U j)) (closure (U i)) := hU hne
    exact Set.disjoint_left.mp hdisj (A.property j).some_mem.2 (by rw [hj]; exact hzcl)
  exact hj

/-- Construct a point of `ExactFiniteSubsets.box U` from a tuple in
`∀ i : Fin k, closure (U i)` when the closures $\overline{U_i}$ are pairwise disjoint. -/
def boxOfTuple {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i)))
    (x : ∀ i : Fin k, closure (U i)) : box U :=
  ⟨ExactFiniteSubsets.mk (finsetRange fun i ↦ (x i : X)) (Set.finite_range _) (by
    rw [coe_finsetRange, Set.ncard_range_of_injective
      (injective_val_of_pairwise_disjoint hU x), Nat.card_fin]),
    fun i ↦ ⟨(x i : X), ⟨i, rfl⟩, (x i).property⟩⟩

/-- When $U : \mathrm{Fin}\,k \to \mathrm{Set}\,X$ has pairwise disjoint closures, the map
$x \mapsto \{x_0, \dots, x_{k-1}\}$ is a homeomorphism
$(\forall i : \mathrm{Fin}\,k,\, \overline{U_i}) \simeq_t \mathrm{box}(U)$. -/
noncomputable def boxHomeomorph {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) :
    (∀ i : Fin k, closure (U i)) ≃ₜ box U where
  toFun := boxOfTuple hU
  invFun A i := ⟨(A.property i).some, (A.property i).some_mem.2⟩
  left_inv x := by
    ext i
    exact unique_mem_box hU (boxOfTuple hU x) ⟨i, rfl⟩ (x i).property
  right_inv A := by
    ext z
    change z ∈ Set.range (fun i ↦ (A.property i).some) ↔ z ∈ (A.val : Set X)
    have hy_inj : Function.Injective (fun i ↦ (A.property i).some) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      have hdisj : Disjoint (closure (U i)) (closure (U j)) := hU hne
      exact Set.disjoint_left.mp hdisj (A.property i).some_mem.2 (by rw [hij]; exact
          (A.property j).some_mem.2)
    have hrange_eq : Set.range (fun i ↦ (A.property i).some) = (A.val : Set X) :=
      Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun i ↦ (A.property i).some_mem.1)
        (by rw [Set.ncard_range_of_injective hy_inj, Nat.card_fin, A.val.ncard_eq]) A.val.finite
    rw [hrange_eq]
  continuous_toFun := by
    refine Continuous.subtype_mk
      (isInducing_toCompacts.continuous_iff.mpr (continuous_def.mpr fun W hW ↦ ?_)) _
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨B, hB_mem, hxB, hBW⟩ :=
      (Compacts.isTopologicalBasis_vietorisSplitBasis (X := X)).isOpen_iff.mp hW _ hx
    rcases hB_mem with ⟨r, V₀, V, hV₀, hV, rfl⟩
    have hpre : (toCompacts ∘ Subtype.val ∘ boxOfTuple hU) ⁻¹'
        Compacts.vietorisBasicOpen V₀ V =
        (⋂ i : Fin k, (fun y : ∀ j : Fin k, closure (U j) ↦ (y i : X)) ⁻¹' V₀) ∩
          ⋂ j : Fin r, ⋃ i : Fin k,
            (fun y : ∀ l : Fin k, closure (U l) ↦ (y i : X)) ⁻¹' V j := by
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, Compacts.mem_vietorisBasicOpen_iff,
        coe_toCompacts]
      have hcoe : ((boxOfTuple hU y : ExactFiniteSubsets X k) : Set X) =
          Set.range (fun i ↦ (y i : X)) := rfl
      rw [hcoe]
      simp only [Set.range_subset_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_range,
        exists_exists_eq_and, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
    have hpre_open : IsOpen ((toCompacts ∘ Subtype.val ∘ boxOfTuple hU) ⁻¹'
        Compacts.vietorisBasicOpen V₀ V) := by
      rw [hpre]
      exact (isOpen_iInter_of_finite fun i ↦
        hV₀.preimage (continuous_subtypeVal.comp (continuous_apply i))).inter
        (isOpen_iInter_of_finite fun j ↦ isOpen_iUnion fun i ↦
          (hV j).preimage (continuous_subtypeVal.comp (continuous_apply i)))
    exact mem_of_superset (hpre_open.mem_nhds hxB) (Set.preimage_mono hBW)
  continuous_invFun := by
    refine continuous_pi fun i ↦ continuous_induced_rng.mpr ?_
    rw [continuous_iff_continuousAt]
    intro A
    rw [ContinuousAt, tendsto_nhds]
    intro O hO_open hA_O
    obtain ⟨z₀, hz₀A, hz₀cl⟩ := A.property i
    have hA_eq : ((Subtype.val ∘ fun B : box U ↦
        (⟨(B.property i).some, (B.property i).some_mem.2⟩ : closure (U i))) A) = z₀ :=
      unique_mem_box hU A hz₀A hz₀cl
    rw [hA_eq] at hA_O
    let W' : Set X := O ∩ ⋂ j : Fin k, if j = i then Set.univ else (closure (U j))ᶜ
    have hW'_open : IsOpen W' :=
      hO_open.inter (isOpen_iInter_of_finite fun j ↦ by
        split_ifs
        · exact isOpen_univ
        · exact isClosed_closure.isOpen_compl)
    have hz₀W' : z₀ ∈ W' := ⟨hA_O, Set.mem_iInter.mpr fun j ↦ by
      split_ifs with hij
      · exact trivial
      · exact Set.disjoint_left.mp (hU (Ne.symm hij)) hz₀cl⟩
    let 𝒱 : Set (box U) :=
      (toCompacts ∘ Subtype.val) ⁻¹' Compacts.vietorisLower W'
    have h𝒱_open : IsOpen 𝒱 :=
      (Compacts.isOpen_vietorisLower hW'_open).preimage
        (continuous_toCompacts.comp continuous_subtypeVal)
    have hA𝒱 : A ∈ 𝒱 := ⟨z₀, hz₀A, hz₀W'⟩
    refine Filter.eventually_of_mem (h𝒱_open.mem_nhds hA𝒱) fun B hB ↦ ?_
    obtain ⟨w, hwB, hwW'⟩ := hB
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (subset_iUnion_closure_of_mem_box hU B.property hwB)
    have hij : j = i := by
      by_contra hne
      have hnot : w ∈ (closure (U j))ᶜ := by
        simpa [hne] using Set.mem_iInter.mp hwW'.2 j
      exact hnot hj
    have hwcl : w ∈ closure (U i) := by rw [← hij]; exact hj
    have hB_eq : ((Subtype.val ∘ fun C : box U ↦
        (⟨(C.property i).some, (C.property i).some_mem.2⟩ : closure (U i))) B) = w :=
      unique_mem_box hU B hwB hwcl
    rw [hB_eq]
    exact hwW'.1

/-- Evaluation of `ExactFiniteSubsets.boxHomeomorph` on underlying sets. -/
@[simp, grind =]
lemma coe_boxHomeomorph_apply {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) (x : ∀ i : Fin k, closure (U i)) :
    ((boxHomeomorph hU x : ExactFiniteSubsets X k) : Set X) = Set.range (fun i ↦ (x i : X)) :=
  rfl

/-- Compact-carrier evaluation of `ExactFiniteSubsets.boxHomeomorph` via `finsetRange`. -/
@[simp, grind =]
lemma toCompacts_boxHomeomorph_apply {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) (x : ∀ i : Fin k, closure (U i)) :
    (boxHomeomorph hU x : ExactFiniteSubsets X k).toCompacts =
      finsetRange (fun i ↦ (x i : X)) :=
  rfl

/-- Uniqueness characterization of `(boxHomeomorph hU).symm A i`: it is the unique point of
`(A : Set X) ∩ closure (U i)`. -/
lemma val_boxHomeomorph_symm_eq_of_mem {U : Fin k → Set X}
    (hU : Pairwise (Disjoint on fun i ↦ closure (U i))) (A : box U) {i : Fin k} {z : X}
    (hzA : z ∈ (A.val : Set X)) (hzcl : z ∈ closure (U i)) :
    ((boxHomeomorph hU).symm A i : X) = z :=
  unique_mem_box hU A hzA hzcl

end BoxHomeomorphism

/-! ### Part 4: $\sigma$-Locally Finite Closed Covers on $\mathcal{F}_k(X)$ and Powers -/

section SigmaLocallyFiniteBoxCovers
variable {X : Type u} [TopologicalSpace X]

private lemma locallyFinite_box_of_stage {ι : Type v} (k : ℕ) (ℬ : ℕ → ι → Set X)
    (hℬ_lf : ∀ n, LocallyFinite (ℬ n)) (s : Fin k → ℕ) :
    LocallyFinite (fun idx : Fin k → ι ↦
      ExactFiniteSubsets.box (fun i ↦ ℬ (s i) (idx i))) := by
  intro A
  obtain ⟨r, a, ha_inj, ha_range⟩ := A.finite.fin_param
  have hr_eq : r = k := by
    rw [← A.ncard_eq, ← ha_range, Set.ncard_range_of_injective ha_inj, Nat.card_fin]
  subst hr_eq
  choose W₀ hW₀_nhds hW₀_fin using fun (j i : Fin r) ↦ hℬ_lf (s i) (a j)
  let W : Fin r → Set X := fun j ↦ ⋂ i : Fin r, interior (W₀ j i)
  have hW_open : ∀ j, IsOpen (W j) := fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_interior
  have haW : ∀ j, a j ∈ W j := fun j ↦
    Set.mem_iInter.mpr fun i ↦ mem_of_mem_nhds (interior_mem_nhds.mpr (hW₀_nhds j i))
  let 𝒪 : Set (ExactFiniteSubsets X r) :=
    toCompacts ⁻¹' Compacts.vietorisUpper (⋃ j : Fin r, W j)
  have h𝒪_open : IsOpen 𝒪 :=
    (Compacts.isOpen_vietorisUpper (isOpen_iUnion hW_open)).preimage continuous_toCompacts
  have hA𝒪 : A ∈ 𝒪 := by
    simp only [𝒪, Set.mem_preimage, Compacts.mem_vietorisUpper_iff, coe_toCompacts]
    rw [← ha_range, Set.range_subset_iff]
    exact fun j ↦ Set.mem_iUnion.mpr ⟨j, haW j⟩
  refine ⟨𝒪, h𝒪_open.mem_nhds hA𝒪, ?_⟩
  let S : Fin r → Set ι := fun i ↦ ⋃ j : Fin r, {c : ι | (ℬ (s i) c ∩ W₀ j i).Nonempty}
  have hS_fin : ∀ i, (S i).Finite := fun i ↦
    Set.finite_iUnion fun j ↦ hW₀_fin j i
  have hsub : {idx : Fin r → ι | (box (fun i ↦ ℬ (s i) (idx i)) ∩ 𝒪).Nonempty} ⊆
      {idx : Fin r → ι | ∀ i, idx i ∈ S i} := by
    rintro idx ⟨B, hBbox, hB𝒪⟩ i
    simp only [𝒪, Set.mem_preimage, Compacts.mem_vietorisUpper_iff, coe_toCompacts] at hB𝒪
    obtain ⟨z, hzB, hzcl⟩ := hBbox i
    obtain ⟨j, hzW⟩ := Set.mem_iUnion.mp (hB𝒪 hzB)
    have hzW₀ : z ∈ interior (W₀ j i) := Set.mem_iInter.mp hzW i
    obtain ⟨w, hwW₀, hwℬ⟩ := mem_closure_iff.mp hzcl (interior (W₀ j i)) isOpen_interior hzW₀
    exact Set.mem_iUnion.mpr ⟨j, w, hwℬ, interior_subset hwW₀⟩
  exact (Set.Finite.pi' hS_fin).subset hsub

/-- Over a $T_3$ space $X$, if $\mathcal{B} : \mathbb{N} \to \iota \to \mathrm{Set}\,X$ is a
$\sigma$-locally finite topological basis of $X$, then the family of box sets $\mathrm{box}(U)$
for $k$-tuples $U$ from $\mathcal{B}$ with pairwise disjoint closures forms a countable union of
locally finite closed families covering `ExactFiniteSubsets X k`. -/
theorem exists_sigmaLocallyFinite_isClosed_cover_box
    {ι : Type v} [T3Space X] (k : ℕ)
    (ℬ : ℕ → ι → Set X) (hℬ_lf : ∀ n, LocallyFinite (ℬ n))
    (hℬ_basis : IsTopologicalBasis (⋃ n, Set.range (ℬ n))) :
    ∃ (α : ℕ → Type v) (U : ∀ n, α n → Fin k → Set X),
      (∀ n a i, ∃ m j, U n a i = ℬ m j) ∧
      (∀ n a, Pairwise (Disjoint on fun i ↦ closure (U n a i))) ∧
      (∀ n a, IsClosed (box (U n a))) ∧
      (∀ n, LocallyFinite (fun a ↦ box (U n a))) ∧
      (⋃ n, ⋃ a, box (U n a)) = Set.univ := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin k → ℕ)
  let α : ℕ → Type v := fun n ↦
    {idx : Fin k → ι // Pairwise (Disjoint on fun i ↦ closure (ℬ (e n i) (idx i)))}
  let U : ∀ n, α n → Fin k → Set X := fun n a i ↦ ℬ (e n i) (a.val i)
  refine ⟨α, U, fun n a i ↦ ⟨e n i, a.val i, rfl⟩, fun n a ↦ a.property,
    fun n a ↦ isClosed_box (U n a), fun n ↦ ?_, ?_⟩
  · exact (locallyFinite_box_of_stage k ℬ hℬ_lf (e n)).comp_injective Subtype.val_injective
  · refine Set.eq_univ_of_forall fun A ↦ ?_
    obtain ⟨r, a, ha_inj, ha_range⟩ := A.finite.fin_param
    have hr_eq : r = k := by
      rw [← A.ncard_eq, ← ha_range, Set.ncard_range_of_injective ha_inj, Nat.card_fin]
    subst hr_eq
    obtain ⟨V, hV, hV_disj⟩ := (Set.finite_range a).t2_separation
    choose B hB_mem haB hBcl using fun i : Fin r ↦
      hℬ_basis.exists_closure_subset ((hV (a i)).2.mem_nhds (hV (a i)).1)
    have hB_ex : ∀ i : Fin r, ∃ m j, B i = ℬ m j := fun i ↦ by
      rcases Set.mem_iUnion.mp (hB_mem i) with ⟨m, j, hmj⟩
      exact ⟨m, j, hmj.symm⟩
    choose s idx hB_eq using hB_ex
    obtain ⟨n, hn⟩ := he s
    have hdisj : Pairwise (Disjoint on fun i ↦ closure (ℬ (e n i) (idx i))) := by
      intro i j hij
      change Disjoint (closure (ℬ (e n i) (idx i))) (closure (ℬ (e n j) (idx j)))
      rw [hn, ← hB_eq i, ← hB_eq j]
      exact (hV_disj (Set.mem_range_self i) (Set.mem_range_self j) (ha_inj.ne hij)).mono
        (hBcl i) (hBcl j)
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨idx, hdisj⟩, fun i ↦ ?_⟩⟩
    refine ⟨a i, ha_range ▸ Set.mem_range_self i, subset_closure ?_⟩
    rw [show U n ⟨idx, hdisj⟩ i = B i by dsimp only [U]; rw [hn, hB_eq i]]
    exact haB i

variable (X) in
/-- Canonical product-currying homeomorphism `(Fin m → Fin k → X) ≃ₜ (Fin (m * k) → X)` induced by
`finProdFinEquiv`. -/
def finPiProdHomeomorph (m k : ℕ) : (Fin m → Fin k → X) ≃ₜ (Fin (m * k) → X) where
  toFun y j := y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  invFun z r i := z (finProdFinEquiv (r, i))
  left_inv y := by ext r i; simp
  right_inv z := by ext j; exact congrArg z (finProdFinEquiv.apply_symm_apply j)
  continuous_toFun := continuous_pi fun j ↦ (continuous_apply _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun r ↦ continuous_pi fun i ↦ continuous_apply _

/-- Definitional evaluation of `ExactFiniteSubsets.finPiProdHomeomorph`. -/
@[simp, grind =]
lemma finPiProdHomeomorph_apply {m k : ℕ} (y : Fin m → Fin k → X) (j : Fin (m * k)) :
    finPiProdHomeomorph X m k y j = y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 :=
  rfl

/-- Definitional evaluation of `(ExactFiniteSubsets.finPiProdHomeomorph X m k).symm`. -/
@[simp, grind =]
lemma finPiProdHomeomorph_symm_apply {m k : ℕ} (z : Fin (m * k) → X) (r : Fin m) (i : Fin k) :
    (finPiProdHomeomorph X m k).symm z r i = z (finProdFinEquiv (r, i)) := rfl

/-- The closed subset of `Fin (m * k) → X` corresponding under `finPiProdHomeomorph X m k` to the
product of closures $\prod_{r < m} \prod_{i < k} \overline{U_{r, i}}$. -/
def piBoxClosedTarget {m k : ℕ} (U : Fin m → Fin k → Set X) : Set (Fin (m * k) → X) :=
  (finPiProdHomeomorph X m k) '' {y : Fin m → Fin k → X | ∀ r i, y r i ∈ closure (U r i)}

/-- Membership characterization for `ExactFiniteSubsets.piBoxClosedTarget`. -/
@[simp, grind =]
lemma mem_piBoxClosedTarget_iff {m k : ℕ} {U : Fin m → Fin k → Set X} {z : Fin (m * k) → X} :
    z ∈ piBoxClosedTarget U ↔ ∀ r i, z (finProdFinEquiv (r, i)) ∈ closure (U r i) := by
  rw [piBoxClosedTarget, (finPiProdHomeomorph X m k).image_eq_preimage_symm]
  rfl

/-- For every $m \times k$ array of subsets `U : Fin m → Fin k → Set X`,
`ExactFiniteSubsets.piBoxClosedTarget U` is closed in `Fin (m * k) → X`. -/
theorem isClosed_piBoxClosedTarget {m k : ℕ} (U : Fin m → Fin k → Set X) :
    IsClosed (piBoxClosedTarget U) := by
  have heq : piBoxClosedTarget U =
      ⋂ r : Fin m, ⋂ i : Fin k, (fun z : Fin (m * k) → X ↦ z (finProdFinEquiv (r, i))) ⁻¹'
        closure (U r i) := by
    ext z
    simp
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_iInter fun i ↦
    isClosed_closure.preimage (continuous_apply _)

/-- Whenever each row $U_r : \mathrm{Fin}\,k \to \mathrm{Set}\,X$ has pairwise disjoint closures,
the product box `Set.univ.pi (fun r ↦ box (U r))` is homeomorphic to the closed subset
`piBoxClosedTarget U` of `(Fin m → Fin k → X) ≃ₜ (Fin (m * k) → X)`. -/
noncomputable def piBoxHomeomorph {m k : ℕ} {U : Fin m → Fin k → Set X}
    (hU : ∀ r, Pairwise (Disjoint on fun i ↦ closure (U r i))) :
    (Set.univ.pi fun r ↦ box (U r)) ≃ₜ piBoxClosedTarget U :=
  let h1 : (Set.univ.pi fun r ↦ box (U r)) ≃ₜ (∀ r : Fin m, box (U r)) :=
    { toFun := fun f r ↦ ⟨f.val r, f.property r trivial⟩
      invFun := fun g ↦ ⟨fun r ↦ (g r).val, fun r _ ↦ (g r).property⟩
      left_inv := fun f ↦ by ext r; rfl
      right_inv := fun g ↦ by ext r; rfl
      continuous_toFun := continuous_pi fun r ↦
        Continuous.subtype_mk ((continuous_apply r).comp continuous_subtypeVal) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun r ↦ continuous_subtypeVal.comp (continuous_apply r)) _ }
  let h2 : (∀ r : Fin m, box (U r)) ≃ₜ (∀ r : Fin m, ∀ i : Fin k, closure (U r i)) :=
    Homeomorph.piCongrRight fun r ↦ (boxHomeomorph (hU r)).symm
  let h3 : (∀ r : Fin m, ∀ i : Fin k, closure (U r i)) ≃ₜ piBoxClosedTarget U :=
    { toFun := fun y ↦ ⟨fun j ↦ (y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 : X),
        mem_piBoxClosedTarget_iff.mpr fun r i ↦ by
          rw [finProdFinEquiv.symm_apply_apply]
          exact (y r i).property⟩
      invFun := fun z r i ↦ ⟨z.val (finProdFinEquiv
          (r, i)), mem_piBoxClosedTarget_iff.mp z.property r i⟩
      left_inv := fun y ↦ by
        ext r i
        dsimp only
        rw [finProdFinEquiv.symm_apply_apply]
      right_inv := fun z ↦ by
        ext j
        exact congrArg z.val (finProdFinEquiv.apply_symm_apply j)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun j ↦
        continuous_subtypeVal.comp ((continuous_apply _).comp (continuous_apply _))) _
      continuous_invFun := continuous_pi fun r ↦ continuous_pi fun i ↦
        Continuous.subtype_mk ((continuous_apply _).comp continuous_subtypeVal) _ }
  (h1.trans h2).trans h3

/-- Over a $T_3$ space $X$, if $\mathcal{B} : \mathbb{N} \to \iota \to \mathrm{Set}\,X$ is a
$\sigma$-locally finite topological basis of $X$, then the finite product
`Fin m → ExactFiniteSubsets X k` admits a countable union of locally finite closed covers by product
boxes `Set.univ.pi (fun r ↦ box (U n a r))`, where each piece is homeomorphic to a closed subset of
`(Fin m → Fin k → X) ≃ₜ (Fin (m * k) → X)`. -/
theorem exists_sigmaLocallyFinite_isClosed_cover_pi_box
    {ι : Type v} [T3Space X] (m k : ℕ)
    (ℬ : ℕ → ι → Set X) (hℬ_lf : ∀ n, LocallyFinite (ℬ n))
    (hℬ_basis : IsTopologicalBasis (⋃ n, Set.range (ℬ n))) :
    ∃ (α : ℕ → Type v) (U : ∀ n, α n → Fin m → Fin k → Set X),
      (∀ n a r i, ∃ s j, U n a r i = ℬ s j) ∧
      (∀ n a r, Pairwise (Disjoint on fun i ↦ closure (U n a r i))) ∧
      (∀ n a, IsClosed (Set.univ.pi fun r ↦ box (U n a r))) ∧
      (∀ n, LocallyFinite (fun a ↦ Set.univ.pi fun r ↦ box (U n a r))) ∧
      (⋃ n, ⋃ a, Set.univ.pi fun r ↦ box (U n a r)) = Set.univ ∧
      ∀ n a, ∃ C : Set (Fin (m * k) → X), IsClosed C ∧
        Nonempty ((Set.univ.pi fun r ↦ box (U n a r)) ≃ₜ C) := by
  obtain ⟨α₀, U₀, hU₀_mem, hU₀_disj, hU₀_closed, hU₀_lf, hU₀_cov⟩ :=
    exists_sigmaLocallyFinite_isClosed_cover_box k ℬ hℬ_lf hℬ_basis
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin m → ℕ)
  let α : ℕ → Type v := fun n ↦ ∀ r : Fin m, α₀ (e n r)
  let U : ∀ n, α n → Fin m → Fin k → Set X := fun n a r ↦ U₀ (e n r) (a r)
  refine ⟨α, U, fun n a r i ↦ hU₀_mem (e n r) (a r) i, fun n a r ↦ hU₀_disj (e n r) (a r),
    fun n a ↦ isClosed_set_pi fun r _ ↦ hU₀_closed (e n r) (a r), fun n ↦ ?_, ?_,
    fun n a ↦ ⟨piBoxClosedTarget (U n a), isClosed_piBoxClosedTarget (U n a),
      ⟨piBoxHomeomorph (fun r ↦ hU₀_disj (e n r) (a r))⟩⟩⟩
  · intro f
    choose W₀ hW₀_nhds hW₀_fin using fun r : Fin m ↦ hU₀_lf (e n r) (f r)
    let W : Set (Fin m → ExactFiniteSubsets X k) :=
      Set.univ.pi fun r ↦ interior (W₀ r)
    have hW_open : IsOpen W := isOpen_set_pi Set.finite_univ fun r _ ↦ isOpen_interior
    have hfW : f ∈ W := fun r _ ↦ mem_of_mem_nhds (interior_mem_nhds.mpr (hW₀_nhds r))
    refine ⟨W, hW_open.mem_nhds hfW, ?_⟩
    let S : ∀ r : Fin m, Set (α₀ (e n r)) :=
      fun r ↦ {b | (box (U₀ (e n r) b) ∩ W₀ r).Nonempty}
    have hS_fin : ∀ r, (S r).Finite := fun r ↦ hW₀_fin r
    have hsub : {a : α n | ((Set.univ.pi fun r ↦ box (U n a r)) ∩ W).Nonempty} ⊆
        {a : α n | ∀ r, a r ∈ S r} := by
      rintro a ⟨g, hgpi, hgW⟩ r
      exact ⟨g r, hgpi r trivial, interior_subset (hgW r trivial)⟩
    exact (Set.Finite.pi' hS_fin).subset hsub
  · refine Set.eq_univ_of_forall fun f ↦ ?_
    have hex : ∀ r : Fin m, ∃ s b, f r ∈ box (U₀ s b) := fun r ↦ by
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hU₀_cov ▸ Set.mem_univ (f r))
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hs
      exact ⟨s, b, hb⟩
    choose s b hfb using hex
    obtain ⟨n, hn⟩ := he s
    let a : α n := fun r ↦ hn.symm ▸ b r
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨a, fun r _ ↦ ?_⟩⟩
    dsimp only [U, a]
    cases hn
    exact hfb r

end SigmaLocallyFiniteBoxCovers

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on $\mathbb{Q}$: the two-point compact subset $\{0, 1\}$ belongs to
`ExactFiniteSubsets ℚ 2`. -/
theorem exists_nontrivial_mem_exactFiniteSubsets :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X)
      (A : ExactFiniteSubsets X 2) (x y : X), x ≠ y ∧ (A : Set X) = {x, y} := by
  let A : ExactFiniteSubsets ℚ 2 :=
    ⟨({0} : Compacts ℚ) ⊔ {1},
      (Set.finite_singleton (0 : ℚ)).union (Set.finite_singleton (1 : ℚ)),
      by rw [Compacts.coe_sup, Compacts.coe_singleton, Compacts.coe_singleton,
        Set.singleton_union]; exact Set.ncard_pair zero_ne_one⟩
  refine ⟨ℚ, inferInstance, inferInstance, A, 0, 1, zero_ne_one, ?_⟩
  change ((({0} : Compacts ℚ) ⊔ {1} : Compacts ℚ) : Set ℚ) = {0, 1}
  rw [Compacts.coe_sup, Compacts.coe_singleton, Compacts.coe_singleton, Set.singleton_union]

/-- Positive non-vacuity witness for disjoint-closure boxes and `boxHomeomorph` on $\mathbb{Q}$:
the intervals $U_0 = (-1, 1)$ and $U_1 = (2, 4)$ have pairwise disjoint closures $[-1, 1]$ and
$[2, 4]$, and $\{0, 3\}$ lies in `ExactFiniteSubsets.box ![U₀, U₁]`. -/
theorem exists_nontrivial_mem_box_disjoint_closure :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (U : Fin 2 → Set X),
      Pairwise (Disjoint on fun i ↦ closure (U i)) ∧
        (ExactFiniteSubsets.box U).Nonempty := by
  let U : Fin 2 → Set ℚ := ![Set.Ioo (-1 : ℚ) 1, Set.Ioo 2 4]
  have hcl0 : closure (U 0) = Set.Icc (-1 : ℚ) 1 := closure_Ioo (by norm_num)
  have hcl1 : closure (U 1) = Set.Icc (2 : ℚ) 4 := closure_Ioo (by norm_num)
  have hdisj : Pairwise (Disjoint on fun i ↦ closure (U i)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Disjoint (closure (U 0)) (closure (U 1))
      rw [hcl0, hcl1, Set.disjoint_iff]
      intro x ⟨hx0, hx1⟩
      linarith [hx0.2, hx1.1]
    · change Disjoint (closure (U 1)) (closure (U 0))
      rw [hcl0, hcl1, Set.disjoint_iff]
      intro x ⟨hx1, hx0⟩
      linarith [hx0.2, hx1.1]
    · exact absurd rfl hij
  refine ⟨ℚ, inferInstance, inferInstance, U, hdisj, ?_⟩
  let A : ExactFiniteSubsets ℚ 2 :=
    ⟨({0} : Compacts ℚ) ⊔ {3},
      (Set.finite_singleton 0).union (Set.finite_singleton 3),
      Set.ncard_pair (by norm_num)⟩
  refine ⟨A, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨0, Or.inl rfl, subset_closure (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)⟩
  · exact ⟨3, Or.inr rfl, subset_closure (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)⟩

/-- Negative witness on the nontrivial indiscrete space `(Bool, ⊤)`: `ExactFiniteSubsets Bool 1` is
not Hausdorff, witnessing that separation hypotheses cannot be omitted. -/
theorem not_t2Space_exactFiniteSubsets_bool_top :
    ¬ @T2Space (@ExactFiniteSubsets Bool ⊤ 1)
      (@ExactFiniteSubsets.instTopologicalSpace Bool ⊤ 1) := by
  let _ : TopologicalSpace Bool := ⊤
  intro hT2
  have hBool : T2Space Bool :=
    ExactFiniteSubsets.isEmbedding_singleton.t2Space
  obtain ⟨U, V, hU, -, htU, hfV, hdisj⟩ :=
    @t2_separation Bool ⊤ hBool true false (by decide)
  have hU_top : IsOpen[⊤] U := hU
  rw [TopologicalSpace.isOpen_top_iff] at hU_top
  rcases hU_top with rfl | rfl
  · exact htU
  · exact Set.disjoint_left.mp hdisj (Set.mem_univ false) hfV

end Witnesses

end ExactFiniteSubsets

end TopologicalSpace
