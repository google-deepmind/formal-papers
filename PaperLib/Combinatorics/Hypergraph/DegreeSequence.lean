module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Hyperedge Indicators, Uniform Degree Lattices, and Cone Normality

This module develops characteristic hyperedge indicator vectors, `R`-valued degree vectors of
finite `r`-uniform hypergraphs (`TauCeti.UniformHypergraph r V`), the integral and real
`r`-uniform degree lattices, hypersimplex polyhedral degree cones, greedy degree-submonoid
decompositions, and Sturmfels's unconditional normality of the `r`-uniform hyperedge semigroup:

1. **Hyperedge indicator vectors and integer-to-real lattice discreteness**: `edgeIndicator`,
   expansion in `Pi.single`, coordinate-sum and dot-product identities, injectivity over
   `[NeZero (1 : R)]`, pullback along embeddings, `intVecCastHom : (V → ℤ) →+ (V → ℝ)`, and
   topological discreteness of every subgroup `L ≤ (intVecCastHom V).range` on `[Finite V]`.
2. **Degree vectors of `TauCeti.UniformHypergraph`**: `degreeVec`, indicator-sum decomposition,
   `R`-valued handshaking, `intVecCastHom` compatibility, and subhypergraph degree-set bridges.
3. **The `r`-uniform degree lattice**: `uniformDegreeLatticeInt`, `uniformDegreeLatticeReal`,
   pushforward identity, topological discreteness, the divisibility characterization for `1 ≤ r`
   and `r < Fintype.card V`, full real span, and boundary evaluations at `r = 0` and `|V| < r`.
4. **Hypersimplex degree cones and Sturmfels's cone normality**: `uniformDegreeSubmonoid`,
   `uniformDegreeSemigroupReal`, `uniformDegreeCone`, greedy submonoid and hypersimplex cone facet
   characterizations (`1 ≤ r`), unconditional semigroup cone normality for all `r : ℕ` and
   `[Fintype V]`, and separation witnesses on `Fin 3`.

## Main declarations

- `TauCeti.UniformHypergraph.edgeIndicator`, `intVecCastHom`, `degreeVec`
- `TauCeti.UniformHypergraph.discreteTopology_of_le_range_intVecCastHom`,
  `closure_edgeIndicator_real_eq_map`, `discreteTopology_closure_edgeIndicator_real`
- `TauCeti.UniformHypergraph.degreeVec_eq_sum_edgeIndicator`, `sum_degreeVec`,
  `setOf_exists_edges_subset_degreeVec_eq`, `setOf_exists_degreeVec_eq`
- `TauCeti.UniformHypergraph.uniformDegreeLatticeInt`, `uniformDegreeLatticeReal`,
  `discreteTopology_uniformDegreeLatticeReal`, `dvd_sum_of_mem_uniformDegreeLatticeInt`,
  `mem_uniformDegreeLatticeInt_iff`, `mem_uniformDegreeLatticeReal_iff`,
  `span_real_uniformDegreeLatticeReal`
- `TauCeti.UniformHypergraph.uniformDegreeSubmonoid`, `uniformDegreeSemigroupReal`,
  `uniformDegreeCone`, `mem_uniformDegreeSubmonoid_iff`,
  `mem_uniformDegreeCone_iff_nonneg_and_mul_le_sum`,
  `mem_uniformDegreeSemigroupReal_iff_mem_cone_and_lattice`
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Hyperedge indicator vectors and integer-to-real lattice discreteness -/

section EdgeIndicatorZeroOne

variable (R : Type*) [Zero R] [One R]

/-- The characteristic indicator vector `1_S : V → R` of `S : Finset V`, taking value `1` on `S`
and `0` outside `S`. -/
def edgeIndicator {V : Type*} [DecidableEq V] (S : Finset V) : V → R :=
  fun v ↦ if v ∈ S then 1 else 0

/-- Definitional unfolding of `edgeIndicator R S`. -/
lemma edgeIndicator_def {V : Type*} [DecidableEq V] (S : Finset V) :
    edgeIndicator R S = fun v ↦ if v ∈ S then 1 else 0 := rfl

/-- Pointwise evaluation of `edgeIndicator R S` at `v`. -/
@[simp, grind =] lemma edgeIndicator_apply {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    edgeIndicator R S v = if v ∈ S then 1 else 0 := rfl

/-- The indicator vector of the empty finset is `0`. -/
@[simp] lemma edgeIndicator_empty {V : Type*} [DecidableEq V] :
    edgeIndicator R (∅ : Finset V) = 0 := by ext v; simp

/-- The indicator vector of `{u}` coincides with `Pi.single u 1`. -/
lemma edgeIndicator_singleton {V : Type*} [DecidableEq V] (u : V) :
    edgeIndicator R ({u} : Finset V) = Pi.single u 1 := by
  ext v; simp [Pi.single_apply, eq_comm]

/-- Over a carrier with `1 ≠ 0`, `edgeIndicator R` determines the underlying finite set. -/
theorem edgeIndicator_injective [NeZero (1 : R)] {V : Type*} [DecidableEq V] :
    Function.Injective (edgeIndicator R (V := V)) := by
  intro S T h; ext v
  have hv := congrFun h v
  simp only [edgeIndicator_apply] at hv
  constructor <;> intro hm <;> by_contra hnm
  · simp only [hm, ↓reduceIte, hnm] at hv; exact one_ne_zero hv
  · simp only [hnm, ↓reduceIte, hm] at hv; exact one_ne_zero hv.symm

/-- Evaluating `edgeIndicator R (S.map e)` at `e u` recovers `edgeIndicator R S u`. -/
lemma edgeIndicator_map_apply {U V : Type*} [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) (S : Finset U) (u : U) :
    edgeIndicator R (S.map e) (e u) = edgeIndicator R S u := by simp

/-- Pulling back `edgeIndicator R (S.map e)` along `e : U ↪ V` recovers `edgeIndicator R S`. -/
theorem edgeIndicator_map {U V : Type*} [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) (S : Finset U) :
    edgeIndicator R (S.map e) ∘ e = edgeIndicator R S := by ext u; simp

end EdgeIndicatorZeroOne

section EdgeIndicatorAlgebra

/-- Expansion of `edgeIndicator R S` as the sum of standard basis vectors `Pi.single v 1`. -/
theorem edgeIndicator_eq_sum_single (R : Type*) [AddCommMonoid R] [One R]
    {V : Type*} [DecidableEq V] (S : Finset V) :
    edgeIndicator R S = ∑ v ∈ S, Pi.single v (1 : R) := by
  ext u; simp [Finset.sum_apply, Pi.single_apply]

/-- Inserting `v ∉ S` adds `Pi.single v 1` to `edgeIndicator R S`. -/
lemma edgeIndicator_insert (R : Type*) [AddCommMonoid R] [One R] {V : Type*} [DecidableEq V]
    {v : V} {S : Finset V} (hv : v ∉ S) :
    edgeIndicator R (insert v S) = Pi.single v (1 : R) + edgeIndicator R S := by
  rw [edgeIndicator_eq_sum_single, edgeIndicator_eq_sum_single, sum_insert hv]

/-- Coordinate sum of `edgeIndicator R S` over a finite vertex type equals `(#S : R)`. -/
theorem sum_edgeIndicator (R : Type*) [Semiring R] {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : ∑ v : V, edgeIndicator R S v = (#S : R) := by simp

/-- Dot product of a weight vector `w : V → R` against `edgeIndicator R S` sums `w` over `S`. -/
theorem dotProduct_edgeIndicator (R : Type*) [Semiring R] {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → R) (S : Finset V) : w ⬝ᵥ edgeIndicator R S = ∑ v ∈ S, w v := by
  simp [dotProduct, mul_ite, mul_one, mul_zero, sum_ite_mem]

/-- Dot product of `edgeIndicator R S` against `w : V → R` sums `w` over `S`. -/
theorem edgeIndicator_dotProduct (R : Type*) [Semiring R] {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (w : V → R) : edgeIndicator R S ⬝ᵥ w = ∑ v ∈ S, w v := by
  simp [dotProduct, ite_mul, one_mul, zero_mul, sum_ite_mem]

end EdgeIndicatorAlgebra

section IntVecCast

/-- Coordinatewise additive group homomorphism `(V → ℤ) →+ (V → ℝ)` casting integer vectors into
real vectors. -/
def intVecCastHom (V : Type*) : (V → ℤ) →+ (V → ℝ) where
  toFun d v := (d v : ℝ)
  map_zero' := by ext v; simp
  map_add' x y := by ext v; simp

/-- Definitional unfolding of `intVecCastHom V d`. -/
lemma intVecCastHom_def (V : Type*) (d : V → ℤ) : intVecCastHom V d = fun v ↦ (d v : ℝ) := rfl

/-- Pointwise evaluation of `intVecCastHom V d` at `v`. -/
@[simp, grind =] lemma intVecCastHom_apply (V : Type*) (d : V → ℤ) (v : V) :
    intVecCastHom V d v = (d v : ℝ) := rfl

/-- Coordinatewise integer-to-real casting `intVecCastHom V` is injective. -/
theorem intVecCastHom_injective (V : Type*) : Function.Injective (intVecCastHom V) :=
  fun _ _ h ↦ funext fun v ↦ Int.cast_injective (congrFun h v)

/-- Casting the integral indicator `edgeIndicator ℤ S` to `ℝ` gives `edgeIndicator ℝ S`. -/
@[simp] lemma intVecCastHom_edgeIndicator {V : Type*} [DecidableEq V] (S : Finset V) :
    intVecCastHom V (edgeIndicator ℤ S) = edgeIndicator ℝ S := by ext v; simp

/-- `intVecCastHom V` commutes with finite sums. -/
lemma intVecCastHom_sum {V ι : Type*} (s : Finset ι) (f : ι → V → ℤ) :
    intVecCastHom V (∑ i ∈ s, f i) = ∑ i ∈ s, intVecCastHom V (f i) :=
  map_sum (intVecCastHom V) f s

/-- Over a finite index type `V`, every additive subgroup `L ≤ (intVecCastHom V).range` of `V → ℝ`
carries the discrete subspace topology. -/
theorem discreteTopology_of_le_range_intVecCastHom {V : Type*} [Finite V]
    {L : AddSubgroup (V → ℝ)} (hL : L ≤ (intVecCastHom V).range) : DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x₀, hx₀⟩
  rcases hL hx₀ with ⟨d₀, rfl⟩
  let U : Set (V → ℝ) :=
    Set.pi Set.univ fun v ↦ Set.Ioo (((d₀ v - 1 : ℤ) : ℝ)) (((d₀ v + 1 : ℤ) : ℝ))
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hpre : ((↑) : L → V → ℝ) ⁻¹' U = {⟨intVecCastHom V d₀, hx₀⟩} := by
    ext ⟨x, hx⟩
    rcases hL hx with ⟨d, rfl⟩
    simp only [Set.mem_preimage, U, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left,
      intVecCastHom_apply, Set.mem_singleton_iff, Subtype.mk.injEq]
    refine ⟨fun h ↦ funext fun v ↦ ?_, fun h v ↦ ?_⟩
    · have h1 : d₀ v - 1 < d v := Int.cast_lt.mp (h v).1
      have h2 : d v < d₀ v + 1 := Int.cast_lt.mp (h v).2
      have hd : d v = d₀ v := by omega
      simp [hd]
    · have hd : d v = d₀ v := Int.cast_injective (congrFun h v)
      rw [hd]
      exact ⟨Int.cast_lt.mpr (by omega), Int.cast_lt.mpr (by omega)⟩
  rw [← hpre]
  exact hU.preimage continuous_subtypeVal

/-- For any finite family `s : Finset (Finset V)`, the additive subgroup of `V → ℝ` generated by
its real indicator vectors is the `intVecCastHom V`-image of the integral indicator subgroup. -/
theorem closure_edgeIndicator_real_eq_map {V : Type*} [DecidableEq V] (s : Finset (Finset V)) :
    AddSubgroup.closure (edgeIndicator ℝ '' (s : Set (Finset V))) =
      (AddSubgroup.closure (edgeIndicator ℤ '' (s : Set (Finset V)))).map (intVecCastHom V) := by
  rw [AddMonoidHom.map_closure, ← Set.image_comp,
    show intVecCastHom V ∘ edgeIndicator ℤ = edgeIndicator ℝ from
      funext intVecCastHom_edgeIndicator]

/-- Over `[Finite V]`, the additive subgroup of `V → ℝ` generated by the real indicator vectors of
any finite family `s : Finset (Finset V)` is discrete. -/
theorem discreteTopology_closure_edgeIndicator_real {V : Type*} [Finite V] [DecidableEq V]
    (s : Finset (Finset V)) :
    DiscreteTopology (AddSubgroup.closure (edgeIndicator ℝ '' (s : Set (Finset V)))) := by
  refine discreteTopology_of_le_range_intVecCastHom ?_
  rw [closure_edgeIndicator_real_eq_map]
  rintro x ⟨d, _, rfl⟩; exact ⟨d, rfl⟩

end IntVecCast

/-! ### 2. Degree vectors of `TauCeti.UniformHypergraph` -/

section DegreeVec

/-- The `R`-valued vertex degree vector `v ↦ (H.degree v : R)` of an `r`-uniform hypergraph `H`. -/
def degreeVec (R : Type*) [Semiring R] {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : V → R := fun v ↦ (H.degree v : R)

/-- Definitional unfolding of `H.degreeVec R`. -/
lemma degreeVec_def (R : Type*) [Semiring R] {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : H.degreeVec R = fun v ↦ (H.degree v : R) := rfl

/-- Pointwise evaluation of `H.degreeVec R` at `v`. -/
@[simp, grind =] lemma degreeVec_apply (R : Type*) [Semiring R] {r : ℕ} {V : Type*}
    [DecidableEq V] (H : UniformHypergraph r V) (v : V) : H.degreeVec R v = (H.degree v : R) := rfl

/-- The degree vector of the empty `r`-uniform hypergraph is `0`. -/
@[simp] lemma degreeVec_empty (R : Type*) [Semiring R] {r : ℕ} {V : Type*} [DecidableEq V] :
    (empty r V).degreeVec R = 0 := by ext v; simp

/-- Decomposition of `H.degreeVec R` as the sum of hyperedge indicator vectors over `H.edges`. -/
theorem degreeVec_eq_sum_edgeIndicator (R : Type*) [Semiring R] {r : ℕ} {V : Type*}
    [DecidableEq V] (H : UniformHypergraph r V) :
    H.degreeVec R = ∑ e ∈ H.edges, edgeIndicator R e := by
  ext v
  rw [degreeVec_apply, H.degree_def v, H.incEdges_def v, card_eq_sum_ones, sum_filter,
    Nat.cast_sum, Finset.sum_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [edgeIndicator_apply]; split_ifs <;> simp

/-- `R`-valued handshaking identity: `∑ v : V, H.degreeVec R v = (r : R) * (#H.edges : R)`. -/
theorem sum_degreeVec (R : Type*) [Semiring R] {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) : ∑ v : V, H.degreeVec R v = (r : R) * (#H.edges : R) := by
  simp_rw [degreeVec_apply]
  rw [← Nat.cast_sum, H.sum_degree_eq_mul_card_edges, Nat.cast_mul]

/-- Casting the integral degree vector `H.degreeVec ℤ` to `ℝ` gives `H.degreeVec ℝ`. -/
@[simp] lemma intVecCastHom_degreeVec {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) : intVecCastHom V (H.degreeVec ℤ) = H.degreeVec ℝ := by
  ext v; simp

/-- The set of `R`-valued degree vectors of spanning subhypergraphs `H' ⊆ H` equals the set of
indicator sums over hyperedge subsets `K ⊆ H.edges`. -/
theorem setOf_exists_edges_subset_degreeVec_eq (R : Type*) [Semiring R] {r : ℕ} {V : Type*}
    [DecidableEq V] (H : UniformHypergraph r V) :
    {d : V → R | ∃ H' : UniformHypergraph r V, H'.edges ⊆ H.edges ∧ H'.degreeVec R = d} =
      {d : V → R | ∃ K ⊆ H.edges, ∑ e ∈ K, edgeIndicator R e = d} := by
  ext d; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨H', hsub, hEq⟩ ↦
      ⟨H'.edges, hsub, (H'.degreeVec_eq_sum_edgeIndicator R).symm.trans hEq⟩,
    fun ⟨K, hsub, hEq⟩ ↦ ⟨⟨K, fun e he ↦ H.edge_card e (hsub he)⟩, hsub,
      (degreeVec_eq_sum_edgeIndicator R _).trans hEq⟩⟩

/-- On a finite vertex type `V`, the set of `R`-valued degree vectors of all `r`-uniform
hypergraphs on `V` equals the set of indicator sums over subsets `K ⊆ univ.powersetCard r`. -/
theorem setOf_exists_degreeVec_eq (R : Type*) [Semiring R] (r : ℕ) (V : Type*)
    [Fintype V] [DecidableEq V] :
    {d : V → R | ∃ H : UniformHypergraph r V, H.degreeVec R = d} =
      {d : V → R | ∃ K ⊆ (univ : Finset V).powersetCard r, ∑ e ∈ K, edgeIndicator R e = d} := by
  ext d; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨H, hEq⟩ ↦ ⟨H.edges, H.edges_subset_powersetCard,
      (H.degreeVec_eq_sum_edgeIndicator R).symm.trans hEq⟩,
    fun ⟨K, hsub, hEq⟩ ↦ ⟨⟨K, fun e he ↦ (mem_powersetCard.mp (hsub he)).2⟩,
      (degreeVec_eq_sum_edgeIndicator R _).trans hEq⟩⟩

end DegreeVec

/-! ### 3. The `r`-uniform degree lattice -/

section UniformDegreeLatticeDefs

/-- The integral `r`-uniform degree lattice `Λ_r^ℤ(V) ≤ (V → ℤ)`, generated as an additive
subgroup by all hyperedge indicator vectors `edgeIndicator ℤ S` with `#S = r`. -/
def uniformDegreeLatticeInt (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    AddSubgroup (V → ℤ) :=
  AddSubgroup.closure (edgeIndicator ℤ '' ((univ : Finset V).powersetCard r : Set (Finset V)))

/-- The real `r`-uniform degree lattice `Λ_r^ℝ(V) ≤ (V → ℝ)`, generated as an additive subgroup by
all hyperedge indicator vectors `edgeIndicator ℝ S` with `#S = r`. -/
def uniformDegreeLatticeReal (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    AddSubgroup (V → ℝ) :=
  AddSubgroup.closure (edgeIndicator ℝ '' ((univ : Finset V).powersetCard r : Set (Finset V)))

/-- Definitional unfolding of `uniformDegreeLatticeInt r V`. -/
lemma uniformDegreeLatticeInt_def (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeLatticeInt r V =
      AddSubgroup.closure
        (edgeIndicator ℤ '' ((univ : Finset V).powersetCard r : Set (Finset V))) := rfl

/-- Definitional unfolding of `uniformDegreeLatticeReal r V`. -/
lemma uniformDegreeLatticeReal_def (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeLatticeReal r V =
      AddSubgroup.closure
        (edgeIndicator ℝ '' ((univ : Finset V).powersetCard r : Set (Finset V))) := rfl

/-- `uniformDegreeLatticeReal r V` is the `intVecCastHom V`-image of
`uniformDegreeLatticeInt r V`. -/
theorem uniformDegreeLatticeReal_eq_map (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeLatticeReal r V = (uniformDegreeLatticeInt r V).map (intVecCastHom V) :=
  closure_edgeIndicator_real_eq_map _

/-- `uniformDegreeLatticeReal r V` carries the discrete subspace topology inside `V → ℝ`. -/
theorem discreteTopology_uniformDegreeLatticeReal (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    DiscreteTopology (uniformDegreeLatticeReal r V) :=
  discreteTopology_closure_edgeIndicator_real _

/-- Boundary evaluation at `r = 0`: `uniformDegreeLatticeInt 0 V = ⊥`. -/
@[simp] theorem uniformDegreeLatticeInt_zero (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeLatticeInt 0 V = ⊥ := by
  rw [uniformDegreeLatticeInt_def, powersetCard_zero, coe_singleton, Set.image_singleton,
    edgeIndicator_empty, AddSubgroup.closure_singleton_zero]

/-- Boundary evaluation at `r = 0`: `uniformDegreeLatticeReal 0 V = ⊥`. -/
@[simp] theorem uniformDegreeLatticeReal_zero (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeLatticeReal 0 V = ⊥ := by
  rw [uniformDegreeLatticeReal_eq_map, uniformDegreeLatticeInt_zero, AddSubgroup.map_bot]

end UniformDegreeLatticeDefs

section UniformDegreeLattice

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Every `r`-element subset `S` has integral indicator in `uniformDegreeLatticeInt r V`. -/
lemma edgeIndicator_mem_uniformDegreeLatticeInt {S : Finset V} (hS : #S = r) :
    edgeIndicator ℤ S ∈ uniformDegreeLatticeInt r V :=
  AddSubgroup.subset_closure ⟨S, mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ S, hS⟩), rfl⟩

/-- Every `r`-element subset `S` has real indicator in `uniformDegreeLatticeReal r V`. -/
lemma edgeIndicator_mem_uniformDegreeLatticeReal {S : Finset V} (hS : #S = r) :
    edgeIndicator ℝ S ∈ uniformDegreeLatticeReal r V :=
  AddSubgroup.subset_closure ⟨S, mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ S, hS⟩), rfl⟩

/-- Every `r`-uniform hypergraph has integral degree vector in `uniformDegreeLatticeInt r V`. -/
theorem degreeVec_mem_uniformDegreeLatticeInt (H : UniformHypergraph r V) :
    H.degreeVec ℤ ∈ uniformDegreeLatticeInt r V := by
  rw [H.degreeVec_eq_sum_edgeIndicator ℤ]
  exact sum_mem fun e he ↦ edgeIndicator_mem_uniformDegreeLatticeInt (H.edge_card e he)

/-- Every `r`-uniform hypergraph has real degree vector in `uniformDegreeLatticeReal r V`. -/
theorem degreeVec_mem_uniformDegreeLatticeReal (H : UniformHypergraph r V) :
    H.degreeVec ℝ ∈ uniformDegreeLatticeReal r V := by
  rw [H.degreeVec_eq_sum_edgeIndicator ℝ]
  exact sum_mem fun e he ↦ edgeIndicator_mem_uniformDegreeLatticeReal (H.edge_card e he)

/-- Every vector `d ∈ uniformDegreeLatticeInt r V` has coordinate sum divisible by `(r : ℤ)`. -/
theorem dvd_sum_of_mem_uniformDegreeLatticeInt {d : V → ℤ}
    (hd : d ∈ uniformDegreeLatticeInt r V) : (r : ℤ) ∣ ∑ v : V, d v := by
  refine AddSubgroup.closure_induction ?_ (by simp) ?_ ?_ hd
  · rintro _ ⟨S, hS, rfl⟩; rw [sum_edgeIndicator, (mem_powersetCard.mp hS).2]
  · intro x y _ _ hx hy; simp_rw [Pi.add_apply, sum_add_distrib]; exact dvd_add hx hy
  · intro x _ hx; simp_rw [Pi.neg_apply, sum_neg_distrib]; exact hx.neg_right

private lemma pi_single_sub_pi_single_mem_uniformDegreeLatticeInt
    (hr : 1 ≤ r) (hV : r < Fintype.card V) (u w : V) :
    Pi.single u (1 : ℤ) - Pi.single w (1 : ℤ) ∈ uniformDegreeLatticeInt r V := by
  by_cases huw : u = w
  · rw [huw, sub_self]; exact zero_mem _
  · have hcard_rem : r - 1 ≤ #(univ \ ({u, w} : Finset V)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair huw]; omega
    obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hcard_rem
    have huA : u ∉ A := fun hm ↦ (mem_sdiff.mp (hAsub hm)).2 (by simp)
    have hwA : w ∉ A := fun hm ↦ (mem_sdiff.mp (hAsub hm)).2 (by simp)
    have hu_card : #(insert u A) = r := by rw [card_insert_of_notMem huA, hAcard]; omega
    have hw_card : #(insert w A) = r := by rw [card_insert_of_notMem hwA, hAcard]; omega
    have hdiff : edgeIndicator ℤ (insert u A) - edgeIndicator ℤ (insert w A) =
        Pi.single u (1 : ℤ) - Pi.single w (1 : ℤ) := by
      rw [edgeIndicator_insert ℤ huA, edgeIndicator_insert ℤ hwA, add_sub_add_right_eq_sub]
    rw [← hdiff]
    exact sub_mem (edgeIndicator_mem_uniformDegreeLatticeInt hu_card)
      (edgeIndicator_mem_uniformDegreeLatticeInt hw_card)

/-- **Divisibility characterization of the integral `r`-uniform degree lattice**: when `1 ≤ r` and
`r < Fintype.card V`, `d ∈ uniformDegreeLatticeInt r V ↔ (r : ℤ) ∣ ∑ v : V, d v`. -/
theorem mem_uniformDegreeLatticeInt_iff (hr : 1 ≤ r) (hV : r < Fintype.card V) (d : V → ℤ) :
    d ∈ uniformDegreeLatticeInt r V ↔ (r : ℤ) ∣ ∑ v : V, d v := by
  refine ⟨dvd_sum_of_mem_uniformDegreeLatticeInt, fun ⟨k, hk⟩ ↦ ?_⟩
  have hle : r ≤ #(univ : Finset V) := by rw [card_univ]; omega
  obtain ⟨S₀, _, hS₀⟩ := exists_subset_card_eq hle
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  let g : V → ℤ := d - k • edgeIndicator ℤ S₀
  have hg_sum : ∑ v : V, g v = 0 := by
    change ∑ v : V, (d v - k * edgeIndicator ℤ S₀ v) = 0
    rw [sum_sub_distrib, ← mul_sum, sum_edgeIndicator, hS₀]
    linarith
  have hg_eq : g = ∑ v : V, g v • (Pi.single v (1 : ℤ) - Pi.single v₀ (1 : ℤ)) := by
    ext u
    simp [Finset.sum_apply, Pi.sub_apply, zsmul_eq_mul, mul_sub, sum_sub_distrib, Pi.single_apply,
      hg_sum]
  have hg_mem : g ∈ uniformDegreeLatticeInt r V := by
    rw [hg_eq]
    exact sum_mem fun v _ ↦
      zsmul_mem (pi_single_sub_pi_single_mem_uniformDegreeLatticeInt hr hV v v₀) (g v)
  rw [(sub_add_cancel d (k • edgeIndicator ℤ S₀)).symm]
  exact add_mem hg_mem (zsmul_mem (edgeIndicator_mem_uniformDegreeLatticeInt hS₀) k)

/-- **Characterization of the real `r`-uniform degree lattice**: when `1 ≤ r` and
`r < Fintype.card V`, `x ∈ uniformDegreeLatticeReal r V` iff `x` is the real cast of some
`d : V → ℤ` with `(r : ℤ) ∣ ∑ v : V, d v`. -/
theorem mem_uniformDegreeLatticeReal_iff (hr : 1 ≤ r) (hV : r < Fintype.card V) (x : V → ℝ) :
    x ∈ uniformDegreeLatticeReal r V ↔
      ∃ d : V → ℤ, intVecCastHom V d = x ∧ (r : ℤ) ∣ ∑ v : V, d v := by
  rw [uniformDegreeLatticeReal_eq_map, AddSubgroup.mem_map]
  exact ⟨fun ⟨d, hd, hEq⟩ ↦ ⟨d, hEq, (mem_uniformDegreeLatticeInt_iff hr hV d).mp hd⟩,
    fun ⟨d, hEq, hd⟩ ↦ ⟨d, (mem_uniformDegreeLatticeInt_iff hr hV d).mpr hd, hEq⟩⟩

/-- When `1 ≤ r` and `r < Fintype.card V`, `uniformDegreeLatticeReal r V` spans `V → ℝ` over `ℝ`. -/
theorem span_real_uniformDegreeLatticeReal (hr : 1 ≤ r) (hV : r < Fintype.card V) :
    Submodule.span ℝ (uniformDegreeLatticeReal r V : Set (V → ℝ)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hsingle : ∀ u : V,
      Pi.single u (1 : ℝ) ∈ Submodule.span ℝ (uniformDegreeLatticeReal r V : Set (V → ℝ)) := by
    intro u
    have hmem : Pi.single u (r : ℝ) ∈ uniformDegreeLatticeReal r V := by
      rw [mem_uniformDegreeLatticeReal_iff hr hV]
      exact ⟨Pi.single u (r : ℤ), by ext v; simp [Pi.single_apply], by simp [Pi.single_apply]⟩
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsmul : (r : ℝ)⁻¹ • Pi.single u (r : ℝ) = Pi.single u (1 : ℝ) := by
      ext v; simp [Pi.single_apply, inv_mul_cancel₀ hr0]
    rw [← hsmul]
    exact Submodule.smul_mem _ (r : ℝ)⁻¹ (Submodule.subset_span hmem)
  have hx_eq : x = ∑ u : V, x u • Pi.single u (1 : ℝ) := by
    ext v; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx_eq]
  exact sum_mem fun u _ ↦ Submodule.smul_mem _ (x u) (hsingle u)

/-- Boundary evaluation when `Fintype.card V < r`: `uniformDegreeLatticeInt r V = ⊥`. -/
theorem uniformDegreeLatticeInt_of_card_lt (hV : Fintype.card V < r) :
    uniformDegreeLatticeInt r V = ⊥ := by
  have hemp : (univ : Finset V).powersetCard r = ∅ :=
    powersetCard_eq_empty.mpr (by simpa using hV)
  rw [uniformDegreeLatticeInt_def, hemp, coe_empty, Set.image_empty, AddSubgroup.closure_empty]

/-- Boundary evaluation when `Fintype.card V < r`: `uniformDegreeLatticeReal r V = ⊥`. -/
theorem uniformDegreeLatticeReal_of_card_lt (hV : Fintype.card V < r) :
    uniformDegreeLatticeReal r V = ⊥ := by
  rw [uniformDegreeLatticeReal_eq_map, uniformDegreeLatticeInt_of_card_lt hV, AddSubgroup.map_bot]

end UniformDegreeLattice

/-! ### 4. Hypersimplex degree cones and Sturmfels's cone normality -/

private lemma exists_finset_card_eq_between {V : Type*} {r : ℕ} {T P : Finset V}
    (hTP : T ⊆ P) (hT : #T ≤ r) (hP : r ≤ #P) :
    ∃ S : Finset V, T ⊆ S ∧ S ⊆ P ∧ #S = r := by
  classical
  have hsdiff : r - #T ≤ #(P \ T) := by rw [card_sdiff_of_subset hTP]; omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq hsdiff
  have hdisj : Disjoint T A := disjoint_of_subset_right hAsub disjoint_sdiff_self_right
  refine ⟨T ∪ A, subset_union_left, union_subset hTP (hAsub.trans sdiff_subset), ?_⟩
  rw [card_union_of_disjoint hdisj, hAcard]; omega

section UniformDegreeConeDefs

/-- The additive submonoid of `V → ℕ` generated by all `r`-element hyperedge indicators
`edgeIndicator ℕ S` (`#S = r`). -/
def uniformDegreeSubmonoid (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    AddSubmonoid (V → ℕ) :=
  AddSubmonoid.closure (edgeIndicator ℕ '' ((univ : Finset V).powersetCard r : Set (Finset V)))

/-- The additive submonoid (toric semigroup) of `V → ℝ` generated by all `r`-element hyperedge
indicators `edgeIndicator ℝ S` (`#S = r`). -/
def uniformDegreeSemigroupReal (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    AddSubmonoid (V → ℝ) :=
  AddSubmonoid.closure (edgeIndicator ℝ '' ((univ : Finset V).powersetCard r : Set (Finset V)))

/-- The polyhedral `r`-uniform hyperedge cone in `V → ℝ`, consisting of all nonnegative real linear
combinations of `edgeIndicator ℝ S` over `S ∈ univ.powersetCard r`. -/
def uniformDegreeCone (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] : Set (V → ℝ) :=
  {x : V → ℝ | ∃ c : Finset V → ℝ,
    (∀ S ∈ (univ : Finset V).powersetCard r, 0 ≤ c S) ∧
    ∑ S ∈ (univ : Finset V).powersetCard r, c S • edgeIndicator ℝ S = x}

/-- Definitional unfolding of `uniformDegreeSubmonoid r V`. -/
lemma uniformDegreeSubmonoid_def (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeSubmonoid r V =
      AddSubmonoid.closure
        (edgeIndicator ℕ '' ((univ : Finset V).powersetCard r : Set (Finset V))) := rfl

/-- Definitional unfolding of `uniformDegreeSemigroupReal r V`. -/
lemma uniformDegreeSemigroupReal_def (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeSemigroupReal r V =
      AddSubmonoid.closure
        (edgeIndicator ℝ '' ((univ : Finset V).powersetCard r : Set (Finset V))) := rfl

/-- Definitional unfolding of `uniformDegreeCone r V`. -/
lemma uniformDegreeCone_def (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    uniformDegreeCone r V =
      {x : V → ℝ | ∃ c : Finset V → ℝ,
        (∀ S ∈ (univ : Finset V).powersetCard r, 0 ≤ c S) ∧
        ∑ S ∈ (univ : Finset V).powersetCard r, c S • edgeIndicator ℝ S = x} := rfl

private def natVecCastHom (V : Type*) : (V → ℕ) →+ (V → ℝ) where
  toFun d v := (d v : ℝ)
  map_zero' := by ext v; simp
  map_add' x y := by ext v; simp

private noncomputable def conePotential (r : ℕ) {V : Type*} [Fintype V] (x : V → ℝ) : ℕ := by
  classical
  exact #(univ.filter fun v ↦ 0 < x v) +
    (Fintype.card V - #(univ.filter fun v ↦ (r : ℝ) * x v = ∑ u : V, x u))

end UniformDegreeConeDefs

section UniformDegreeConeAndNormality

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership characterization of `uniformDegreeCone r V`. -/
@[simp, grind =] lemma mem_uniformDegreeCone_iff {x : V → ℝ} :
    x ∈ uniformDegreeCone r V ↔
      ∃ c : Finset V → ℝ,
        (∀ S ∈ (univ : Finset V).powersetCard r, 0 ≤ c S) ∧
        ∑ S ∈ (univ : Finset V).powersetCard r, c S • edgeIndicator ℝ S = x := Iff.rfl

/-- The zero vector belongs to `uniformDegreeCone r V`. -/
lemma zero_mem_uniformDegreeCone : (0 : V → ℝ) ∈ uniformDegreeCone r V :=
  ⟨0, fun _ _ ↦ le_rfl, by simp⟩

/-- `uniformDegreeCone r V` is closed under vector addition. -/
lemma add_mem_uniformDegreeCone {x y : V → ℝ}
    (hx : x ∈ uniformDegreeCone r V) (hy : y ∈ uniformDegreeCone r V) :
    x + y ∈ uniformDegreeCone r V := by
  rcases hx with ⟨cx, hcx, rfl⟩; rcases hy with ⟨cy, hcy, rfl⟩
  exact ⟨cx + cy, fun S hS ↦ add_nonneg (hcx S hS) (hcy S hS), by simp [add_smul, sum_add_distrib]⟩

/-- `uniformDegreeCone r V` is closed under nonnegative scalar multiplication. -/
lemma smul_mem_uniformDegreeCone {t : ℝ} (ht : 0 ≤ t) {x : V → ℝ}
    (hx : x ∈ uniformDegreeCone r V) : t • x ∈ uniformDegreeCone r V := by
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun S ↦ t * c S, fun S hS ↦ mul_nonneg ht (hc S hS), ?_⟩
  rw [smul_sum]; exact sum_congr rfl fun S _ ↦ mul_smul t (c S) _

/-- Every `r`-element subset `S` has natural indicator in `uniformDegreeSubmonoid r V`. -/
lemma edgeIndicator_mem_uniformDegreeSubmonoid {S : Finset V} (hS : #S = r) :
    edgeIndicator ℕ S ∈ uniformDegreeSubmonoid r V :=
  AddSubmonoid.subset_closure ⟨S, mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ S, hS⟩), rfl⟩

/-- Every `r`-element subset `S` has real indicator in `uniformDegreeSemigroupReal r V`. -/
lemma edgeIndicator_mem_uniformDegreeSemigroupReal {S : Finset V} (hS : #S = r) :
    edgeIndicator ℝ S ∈ uniformDegreeSemigroupReal r V :=
  AddSubmonoid.subset_closure ⟨S, mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ S, hS⟩), rfl⟩

/-- Every `r`-element subset `S` has real indicator in `uniformDegreeCone r V`. -/
lemma edgeIndicator_mem_uniformDegreeCone {S : Finset V} (hS : #S = r) :
    edgeIndicator ℝ S ∈ uniformDegreeCone r V := by
  have hmem : S ∈ (univ : Finset V).powersetCard r := mem_powersetCard.mpr ⟨subset_univ S, hS⟩
  refine ⟨fun T ↦ if T = S then 1 else 0, fun T _ ↦ by dsimp; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, sum_ite_eq', hmem]

/-- Every `r`-uniform hypergraph has natural degree vector in `uniformDegreeSubmonoid r V`. -/
theorem degreeVec_mem_uniformDegreeSubmonoid (H : UniformHypergraph r V) :
    H.degreeVec ℕ ∈ uniformDegreeSubmonoid r V := by
  rw [H.degreeVec_eq_sum_edgeIndicator ℕ]
  exact sum_mem fun e he ↦ edgeIndicator_mem_uniformDegreeSubmonoid (H.edge_card e he)

/-- Every `r`-uniform hypergraph has real degree vector in `uniformDegreeSemigroupReal r V`. -/
theorem degreeVec_mem_uniformDegreeSemigroupReal (H : UniformHypergraph r V) :
    H.degreeVec ℝ ∈ uniformDegreeSemigroupReal r V := by
  rw [H.degreeVec_eq_sum_edgeIndicator ℝ]
  exact sum_mem fun e he ↦ edgeIndicator_mem_uniformDegreeSemigroupReal (H.edge_card e he)

private lemma mem_uniformDegreeSemigroupReal_iff_exists {x : V → ℝ} :
    x ∈ uniformDegreeSemigroupReal r V ↔
      ∃ d ∈ uniformDegreeSubmonoid r V, (fun v ↦ (d v : ℝ)) = x := by
  have hmap : (uniformDegreeSubmonoid r V).map (natVecCastHom V) =
      uniformDegreeSemigroupReal r V := by
    rw [uniformDegreeSubmonoid_def, uniformDegreeSemigroupReal_def, AddMonoidHom.map_mclosure,
      ← Set.image_comp]
    have hcomp : natVecCastHom V ∘ edgeIndicator ℕ = edgeIndicator ℝ := by
      ext S v; simp [natVecCastHom]
    rw [hcomp]
  rw [← hmap, AddSubmonoid.mem_map]; rfl

private lemma mem_uniformDegreeSubmonoid_of_sum_eq_mul :
    ∀ (q : ℕ) {d : V → ℕ},
      ∑ v : V, d v = r * q → (∀ v : V, d v ≤ q) → d ∈ uniformDegreeSubmonoid r V
  | 0, d, _, hub => by
      have hd0 : d = 0 := funext fun v ↦ Nat.eq_zero_of_le_zero (hub v)
      rw [hd0]; exact zero_mem _
  | m + 1, d, hsum, hub => by
      let T : Finset V := univ.filter fun v ↦ d v = m + 1
      let P : Finset V := univ.filter fun v ↦ 1 ≤ d v
      have hTP : T ⊆ P := fun v hv ↦
        mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; omega⟩
      have hT : #T ≤ r := by
        have hle_T : #T * (m + 1) ≤ r * (m + 1) :=
          calc #T * (m + 1)
              = ∑ v ∈ T, d v := by
                rw [sum_congr rfl fun v hv ↦ (mem_filter.mp hv).2, sum_const, smul_eq_mul]
            _ ≤ ∑ v : V, d v := sum_le_sum_of_subset (subset_univ T)
            _ = r * (m + 1) := hsum
        exact Nat.le_of_mul_le_mul_right hle_T (Nat.succ_pos m)
      have hP : r ≤ #P := by
        have hsumP : ∑ v : V, d v = ∑ v ∈ P, d v :=
          (sum_subset (subset_univ P) fun v _ hvP ↦ by
            have hnv : ¬ 1 ≤ d v := fun h1 ↦ hvP (mem_filter.mpr ⟨mem_univ v, h1⟩); omega).symm
        have hle_P : r * (m + 1) ≤ #P * (m + 1) :=
          calc r * (m + 1)
              = ∑ v ∈ P, d v := hsum.symm.trans hsumP
            _ ≤ ∑ _v ∈ P, (m + 1) := sum_le_sum fun v _ ↦ hub v
            _ = #P * (m + 1) := by rw [sum_const, smul_eq_mul]
        exact Nat.le_of_mul_le_mul_right hle_P (Nat.succ_pos m)
      obtain ⟨S, hTS, hSP, hScard⟩ := exists_finset_card_eq_between hTP hT hP
      let d' : V → ℕ := fun v ↦ d v - edgeIndicator ℕ S v
      have hd_eq : d = d' + edgeIndicator ℕ S := by
        ext v; simp only [d', Pi.add_apply, edgeIndicator_apply]
        by_cases hvS : v ∈ S
        · have hv1 : 1 ≤ d v := (mem_filter.mp (hSP hvS)).2
          simp only [hvS, ↓reduceIte]; omega
        · simp [hvS]
      have hd'_sum : ∑ v : V, d' v = r * m := by
        have h1 : ∑ v : V, d v = (∑ v : V, d' v) + ∑ v : V, edgeIndicator ℕ S v := by
          conv_lhs => rw [hd_eq]
          exact sum_add_distrib
        rw [hsum, sum_edgeIndicator, Nat.cast_id, hScard] at h1
        have hm : r * (m + 1) = r * m + r := by ring
        omega
      have hd'_ub : ∀ v : V, d' v ≤ m := fun v ↦ by
        have hv_le := hub v
        by_cases hv_top : d v = m + 1
        · simp [d', hv_top, hTS (mem_filter.mpr ⟨mem_univ v, hv_top⟩)]
        · simp only [d']; omega
      rw [hd_eq]
      exact add_mem (mem_uniformDegreeSubmonoid_of_sum_eq_mul m hd'_sum hd'_ub)
        (edgeIndicator_mem_uniformDegreeSubmonoid hScard)

/-- **Greedy characterization of the `r`-uniform degree submonoid**: when `1 ≤ r`, a natural
vector `d : V → ℕ` belongs to `uniformDegreeSubmonoid r V` if and only if `r ∣ ∑ v : V, d v` and
`r * d v ≤ ∑ u : V, d u` for every `v : V`. -/
theorem mem_uniformDegreeSubmonoid_iff (hr : 1 ≤ r) (d : V → ℕ) :
    d ∈ uniformDegreeSubmonoid r V ↔ r ∣ ∑ v : V, d v ∧ ∀ v : V, r * d v ≤ ∑ u : V, d u := by
  constructor
  · intro hd
    refine AddSubmonoid.closure_induction ?_ (by simp) ?_ hd
    · rintro _ ⟨S, hS, rfl⟩
      have hScard : #S = r := (mem_powersetCard.mp hS).2
      refine ⟨by rw [sum_edgeIndicator, Nat.cast_id, hScard], fun v ↦ ?_⟩
      rw [sum_edgeIndicator, Nat.cast_id, hScard, edgeIndicator_apply]; split_ifs <;> omega
    · intro x y _ _ ⟨hxd, hxl⟩ ⟨hyd, hyl⟩
      simp_rw [Pi.add_apply, sum_add_distrib]
      exact ⟨Nat.dvd_add hxd hyd,
        fun v ↦ (Nat.mul_add r (x v) (y v)).trans_le (Nat.add_le_add (hxl v) (hyl v))⟩
  · rintro ⟨⟨q, hq⟩, hle⟩
    exact mem_uniformDegreeSubmonoid_of_sum_eq_mul q hq fun v ↦
      Nat.le_of_mul_le_mul_left (hq ▸ hle v) (by omega)

/-- Forward facet inequalities for `uniformDegreeCone r V`: every vector in `uniformDegreeCone r V`
is coordinatewise nonnegative and satisfies `(r : ℝ) * x v ≤ ∑ u : V, x u`. -/
lemma nonneg_and_mul_le_sum_of_mem_uniformDegreeCone {x : V → ℝ}
    (hx : x ∈ uniformDegreeCone r V) :
    (∀ v : V, 0 ≤ x v) ∧ ∀ v : V, (r : ℝ) * x v ≤ ∑ u : V, x u := by
  rcases hx with ⟨c, hc, rfl⟩
  have hsum_tot :
      ∑ u : V, (∑ S ∈ (univ : Finset V).powersetCard r, c S • edgeIndicator ℝ S) u =
        (r : ℝ) * ∑ S ∈ (univ : Finset V).powersetCard r, c S := by
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [sum_comm]
    have hinner : ∀ S ∈ (univ : Finset V).powersetCard r,
        ∑ u : V, c S * edgeIndicator ℝ S u = c S * (r : ℝ) := fun S hS ↦ by
      rw [← mul_sum, sum_edgeIndicator, (mem_powersetCard.mp hS).2]
    rw [sum_congr rfl hinner, ← sum_mul, mul_comm]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_nonneg fun S hS ↦ mul_nonneg (hc S hS) ?_
    rw [edgeIndicator_apply]; split_ifs <;> norm_num
  · rw [hsum_tot]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_le_sum fun S hS ↦ ?_
    have h0 := hc S hS; rw [edgeIndicator_apply]; split_ifs <;> linarith

private lemma exists_cone_step (hr : 1 ≤ r) {x : V → ℝ} (hx_ne : x ≠ 0)
    (hx0 : ∀ v : V, 0 ≤ x v) (hxle : ∀ v : V, (r : ℝ) * x v ≤ ∑ u : V, x u) :
    ∃ (S : Finset V) (t : ℝ), #S = r ∧ 0 ≤ t ∧
      (∀ v : V, 0 ≤ (x - t • edgeIndicator ℝ S) v) ∧
      (∀ v : V, (r : ℝ) * (x - t • edgeIndicator ℝ S) v ≤
        ∑ u : V, (x - t • edgeIndicator ℝ S) u) ∧
      conePotential r (x - t • edgeIndicator ℝ S) < conePotential r x := by
  classical
  let P : Finset V := univ.filter fun v ↦ 0 < x v
  let T : Finset V := univ.filter fun v ↦ (r : ℝ) * x v = ∑ u : V, x u
  have hP_ne : P.Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    refine hx_ne (funext fun v ↦ ?_)
    have hv : ¬ 0 < x v := fun hp ↦ by
      have hm : v ∈ P := mem_filter.mpr ⟨mem_univ v, hp⟩; simp [hno] at hm
    change x v = 0; linarith [hx0 v]
  let σ : ℝ := ∑ u : V, x u
  have hσ_pos : 0 < σ :=
    let ⟨v₀, hv₀⟩ := hP_ne; sum_pos' (fun u _ ↦ hx0 u) ⟨v₀, mem_univ v₀, (mem_filter.mp hv₀).2⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hTP : T ⊆ P := fun v hv ↦
    mem_filter.mpr ⟨mem_univ v, by have := (mem_filter.mp hv).2; nlinarith⟩
  have hT : #T ≤ r := by
    have hle_r : (#T : ℝ) * σ ≤ (r : ℝ) * σ :=
      calc (#T : ℝ) * σ
          = ∑ v ∈ T, (r : ℝ) * x v := by
            rw [sum_congr rfl fun v hv ↦ (mem_filter.mp hv).2, sum_const, nsmul_eq_mul]
        _ = (r : ℝ) * ∑ v ∈ T, x v := (mul_sum T x (r : ℝ)).symm
        _ ≤ (r : ℝ) * σ := mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hx0) hr_pos.le
    exact_mod_cast le_of_mul_le_mul_right hle_r hσ_pos
  have hP : r ≤ #P := by
    have hsumP : σ = ∑ v ∈ P, x v :=
      (sum_subset (subset_univ P) fun v _ hvP ↦ by
        have hv' : ¬ 0 < x v := fun hp ↦ hvP (mem_filter.mpr ⟨mem_univ v, hp⟩)
        linarith [hx0 v]).symm
    have hle_r : (r : ℝ) * σ ≤ (#P : ℝ) * σ :=
      calc (r : ℝ) * σ = ∑ v ∈ P, (r : ℝ) * x v := by rw [hsumP, mul_sum]
        _ ≤ ∑ _v ∈ P, σ := sum_le_sum fun v _ ↦ hxle v
        _ = (#P : ℝ) * σ := by rw [sum_const, nsmul_eq_mul]
    exact_mod_cast le_of_mul_le_mul_right hle_r hσ_pos
  obtain ⟨S, hTS, hSP, hScard⟩ := exists_finset_card_eq_between hTP hT hP
  have hS_ne : S.Nonempty := card_pos.mp (by omega)
  let t₁ : ℝ := (S.image x).min' (hS_ne.image x)
  have ht₁_pos : 0 < t₁ := (lt_min'_iff _ _).mpr fun y hy ↦ by
    rcases mem_image.mp hy with ⟨v, hvS, rfl⟩; exact (mem_filter.mp (hSP hvS)).2
  let gap : V → ℝ := fun v ↦ σ / (r : ℝ) - x v
  let t : ℝ :=
    if hU : (univ \ S).Nonempty then min t₁ (((univ \ S).image gap).min' (hU.image gap)) else t₁
  have ht_pos : 0 < t := by
    simp only [t]; split_ifs with hU
    · refine lt_min ht₁_pos ((lt_min'_iff _ _).mpr fun y hy ↦ ?_)
      rcases mem_image.mp hy with ⟨v, hvU, rfl⟩
      have hvT : v ∉ T := fun hm ↦ (mem_sdiff.mp hvU).2 (hTS hm)
      have hlt : (r : ℝ) * x v < σ :=
        lt_of_le_of_ne (hxle v) fun hEq ↦ hvT (mem_filter.mpr ⟨mem_univ v, hEq⟩)
      exact sub_pos.mpr ((lt_div_iff₀' hr_pos).mpr hlt)
    · exact ht₁_pos
  let x' : V → ℝ := x - t • edgeIndicator ℝ S
  have hx'_sum : ∑ u : V, x' u = σ - (r : ℝ) * t := by
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
      sum_edgeIndicator, hScard]; ring
  have hx'0 : ∀ v : V, 0 ≤ x' v := fun v ↦ by
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply]
    by_cases hvS : v ∈ S
    · have ht_t₁ : t ≤ t₁ := by simp only [t]; split_ifs <;> simp
      have hle := ht_t₁.trans (min'_le _ _ (mem_image_of_mem x hvS))
      simp only [hvS, ↓reduceIte, mul_one]; linarith
    · simp only [hvS, ↓reduceIte, mul_zero, sub_zero]; exact hx0 v
  have hx'le : ∀ v : V, (r : ℝ) * x' v ≤ ∑ u : V, x' u := fun v ↦ by
    rw [hx'_sum]; simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply]
    by_cases hvS : v ∈ S
    · simp only [hvS, ↓reduceIte, mul_one]; linarith [hxle v]
    · simp only [hvS, ↓reduceIte, mul_zero, sub_zero]
      have hvU : v ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ v, hvS⟩
      have hU : (univ \ S).Nonempty := ⟨v, hvU⟩
      have ht_gap : t ≤ gap v := by
        simp only [t, hU, ↓reduceDIte]
        exact (min_le_right _ _).trans (min'_le _ _ (mem_image_of_mem gap hvU))
      have hmul := mul_le_mul_of_nonneg_left ht_gap hr_pos.le
      have hdiv := mul_div_cancel₀ σ hr_pos.ne'
      linarith
  refine ⟨S, t, hScard, ht_pos.le, hx'0, hx'le, ?_⟩
  let P' : Finset V := univ.filter fun v ↦ 0 < x' v
  let T' : Finset V := univ.filter fun v ↦ (r : ℝ) * x' v = ∑ u : V, x' u
  have hpot_x : conePotential r x = #P + (Fintype.card V - #T) := by
    dsimp only [conePotential]
  have hpot_x' : conePotential r x' = #P' + (Fintype.card V - #T') := by
    dsimp only [conePotential]
  rw [hpot_x', hpot_x]
  have hP'_sub : P' ⊆ P := fun v hv ↦ by
    have hv' := (mem_filter.mp hv).2
    have hnn : 0 ≤ t * edgeIndicator ℝ S v :=
      mul_nonneg ht_pos.le (by rw [edgeIndicator_apply]; split_ifs <;> norm_num)
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv'
    exact mem_filter.mpr ⟨mem_univ v, by linarith⟩
  have hT_sub : T ⊆ T' := fun v hv ↦ by
    have hvT := (mem_filter.mp hv).2
    have hvS := hTS hv
    refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    rw [hx'_sum]; simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply,
      hvS, ↓reduceIte, mul_one]; linarith
  have hT'_le : #T' ≤ Fintype.card V := by simpa using card_le_card (subset_univ T')
  have hT_card_le : #T ≤ #T' := card_le_card hT_sub
  have hP'_card_le : #P' ≤ #P := card_le_card hP'_sub
  by_cases ht_eq : t = t₁
  · rcases mem_image.mp (min'_mem (S.image x) (hS_ne.image x)) with ⟨v₀, hv₀S, hv₀_eq⟩
    have hv₀_notP' : v₀ ∉ P' := fun hm ↦ by
      have hm' := (mem_filter.mp hm).2
      simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply,
        hv₀S, ↓reduceIte, mul_one, ht_eq] at hm'
      have hx_eq : x v₀ = t₁ := hv₀_eq
      linarith
    have hP_lt : #P' < #P := card_lt_card ⟨hP'_sub, fun hsub ↦ hv₀_notP' (hsub (hSP hv₀S))⟩
    omega
  · have hU : (univ \ S).Nonempty := by by_contra hno; exact ht_eq (by simp [t, hno])
    have ht_eq₂ : t = ((univ \ S).image gap).min' (hU.image gap) := by
      simp only [t, hU, ↓reduceDIte] at ht_eq ⊢
      exact (min_choice t₁ _).resolve_left ht_eq
    rcases mem_image.mp (min'_mem ((univ \ S).image gap) (hU.image gap)) with ⟨v₁, hv₁U, hv₁_eq⟩
    have hv₁S : v₁ ∉ S := (mem_sdiff.mp hv₁U).2
    have hv₁_T' : v₁ ∈ T' := by
      refine mem_filter.mpr ⟨mem_univ v₁, ?_⟩
      rw [hx'_sum]; simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply,
        hv₁S, ↓reduceIte, mul_zero, sub_zero, ht_eq₂, ← hv₁_eq, gap]
      have hdiv := mul_div_cancel₀ σ hr_pos.ne'; linarith
    have hT_lt : #T < #T' :=
      card_lt_card ⟨hT_sub, fun hsub ↦ hv₁S (hTS (hsub hv₁_T'))⟩
    omega

private lemma mem_uniformDegreeCone_of_potential (hr : 1 ≤ r) :
    ∀ (n : ℕ) {x : V → ℝ}, conePotential r x ≤ n →
      (∀ v : V, 0 ≤ x v) → (∀ v : V, (r : ℝ) * x v ≤ ∑ u : V, x u) →
      x ∈ uniformDegreeCone r V
  | n, x, hpot, hx0, hxle => by
      by_cases hx_zero : x = 0
      · rw [hx_zero]; exact zero_mem_uniformDegreeCone
      · obtain ⟨S, t, hScard, ht0, hx'0, hx'le, hdrop⟩ := exists_cone_step hr hx_zero hx0 hxle
        cases n with
        | zero => omega
        | succ m =>
            have hx'_cone := mem_uniformDegreeCone_of_potential hr m (by omega) hx'0 hx'le
            rw [(sub_add_cancel x (t • edgeIndicator ℝ S)).symm]
            exact add_mem_uniformDegreeCone hx'_cone
              (smul_mem_uniformDegreeCone ht0 (edgeIndicator_mem_uniformDegreeCone hScard))

/-- **Hypersimplex facet characterization of `uniformDegreeCone r V`**: when `1 ≤ r`, a vector
`x : V → ℝ` belongs to `uniformDegreeCone r V` if and only if `0 ≤ x v` and
`(r : ℝ) * x v ≤ ∑ u : V, x u` for every `v : V`. -/
theorem mem_uniformDegreeCone_iff_nonneg_and_mul_le_sum (hr : 1 ≤ r) (x : V → ℝ) :
    x ∈ uniformDegreeCone r V ↔
      (∀ v : V, 0 ≤ x v) ∧ ∀ v : V, (r : ℝ) * x v ≤ ∑ u : V, x u :=
  ⟨nonneg_and_mul_le_sum_of_mem_uniformDegreeCone, fun ⟨hx0, hxle⟩ ↦
    mem_uniformDegreeCone_of_potential hr _ le_rfl hx0 hxle⟩

/-- **Sturmfels's unconditional hyperedge-cone normality theorem**: for every `r : ℕ` and every
finite vertex type `V`, the real `r`-uniform hyperedge semigroup equals the intersection of the
polyhedral hyperedge cone `uniformDegreeCone r V` with the degree lattice
`uniformDegreeLatticeReal r V`. -/
theorem mem_uniformDegreeSemigroupReal_iff_mem_cone_and_lattice (x : V → ℝ) :
    x ∈ (uniformDegreeSemigroupReal r V : Set (V → ℝ)) ↔
      x ∈ uniformDegreeCone r V ∧ x ∈ (uniformDegreeLatticeReal r V : Set (V → ℝ)) := by
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction ?_ ⟨zero_mem_uniformDegreeCone, zero_mem _⟩ ?_ hx
    · rintro _ ⟨S, hS, rfl⟩
      have hScard : #S = r := (mem_powersetCard.mp hS).2
      exact ⟨edgeIndicator_mem_uniformDegreeCone hScard,
        edgeIndicator_mem_uniformDegreeLatticeReal hScard⟩
    · intro a b _ _ ⟨ha_c, ha_l⟩ ⟨hb_c, hb_l⟩
      exact ⟨add_mem_uniformDegreeCone ha_c hb_c, add_mem ha_l hb_l⟩
  · rintro ⟨hx_cone, hx_lat⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rcases hx_cone with ⟨c, _, rfl⟩
      rw [powersetCard_zero, sum_singleton, edgeIndicator_empty, smul_zero]
      exact zero_mem _
    · rw [SetLike.mem_coe, uniformDegreeLatticeReal_eq_map, AddSubgroup.mem_map] at hx_lat
      rcases hx_lat with ⟨z, hz_mem, hz_eq⟩
      have hz_dvd : (r : ℤ) ∣ ∑ v : V, z v := dvd_sum_of_mem_uniformDegreeLatticeInt hz_mem
      obtain ⟨hx0, hxle⟩ := nonneg_and_mul_le_sum_of_mem_uniformDegreeCone hx_cone
      have hz_nonneg : ∀ v : V, 0 ≤ z v := fun v ↦ by
        have hv : 0 ≤ (z v : ℝ) := by simpa [← congrFun hz_eq v] using hx0 v
        exact_mod_cast hv
      let d : V → ℕ := fun v ↦ (z v).toNat
      have hd_int : ∀ v : V, (d v : ℤ) = z v := fun v ↦ Int.toNat_of_nonneg (hz_nonneg v)
      have hd_real : ∀ v : V, (d v : ℝ) = x v := fun v ↦ by
        have h1 : ((d v : ℤ) : ℝ) = (z v : ℝ) := by rw [hd_int v]
        simpa [← congrFun hz_eq v] using h1
      have hd_dvd : r ∣ ∑ v : V, d v := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_sum]; simpa [hd_int] using hz_dvd
      have hd_le : ∀ v : V, r * d v ≤ ∑ u : V, d u := fun v ↦ by
        have hreal : ((r * d v : ℕ) : ℝ) ≤ ((∑ u : V, d u : ℕ) : ℝ) := by
          push_cast; simpa [hd_real] using hxle v
        exact Nat.cast_le.mp hreal
      have hd_mem : d ∈ uniformDegreeSubmonoid r V :=
        (mem_uniformDegreeSubmonoid_iff hr d).mpr ⟨hd_dvd, hd_le⟩
      exact SetLike.mem_coe.mpr
        (mem_uniformDegreeSemigroupReal_iff_exists.mpr ⟨d, hd_mem, funext hd_real⟩)

end UniformDegreeConeAndNormality

/-! ### 5. Non-vacuity and separation witnesses on `Fin 3` -/

section Witnesses

/-- Nontrivial positive, negative, and boundary-sharpness witnesses on `Fin 3` for
`uniformDegreeLatticeInt`. -/
theorem exists_nontrivial_uniformDegreeLattice_witnesses :
    (fun i : Fin 3 ↦ if i = 2 then (2 : ℤ) else 1) ∈ uniformDegreeLatticeInt 2 (Fin 3) ∧
      Pi.single (0 : Fin 3) (1 : ℤ) ∉ uniformDegreeLatticeInt 2 (Fin 3) ∧
      ((3 : ℤ) ∣ ∑ i : Fin 3, (i.val : ℤ)) ∧
      (fun i : Fin 3 ↦ (i.val : ℤ)) ∉ uniformDegreeLatticeInt 3 (Fin 3) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · rw [mem_uniformDegreeLatticeInt_iff (by decide) (by decide)]; decide
  · rw [mem_uniformDegreeLatticeInt_iff (by decide) (by decide)]
    intro hdvd
    have hsum : (∑ i : Fin 3, Pi.single (0 : Fin 3) (1 : ℤ) i) = 1 := by simp
    rw [hsum] at hdvd; omega
  · intro hmem
    have hconst : ∀ d ∈ uniformDegreeLatticeInt 3 (Fin 3), d 0 = d 1 := fun d hd ↦
      AddSubgroup.closure_induction
        (fun _ ⟨S, hS, hEq⟩ ↦ by
          have hSu : S = univ := eq_univ_of_card S ((mem_powersetCard.mp hS).2.trans (by decide))
          subst hEq; simp [hSu])
        (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx]) hd
    have h01 := hconst _ hmem; omega

/-- Nontrivial witnesses on `Fin 3` (`r = 2`) separating both halves of Sturmfels's intersection
`uniformDegreeCone 2 (Fin 3) ∩ uniformDegreeLatticeReal 2 (Fin 3)`. -/
theorem exists_nontrivial_uniformDegreeCone_and_semigroup_witnesses :
    (fun i : Fin 3 ↦ if i = 2 then (2 : ℝ) else 1) ∈ uniformDegreeSemigroupReal 2 (Fin 3) ∧
      (1 / 2 : ℝ) • edgeIndicator ℝ ({0, 1} : Finset (Fin 3)) ∈ uniformDegreeCone 2 (Fin 3) ∧
      (1 / 2 : ℝ) • edgeIndicator ℝ ({0, 1} : Finset (Fin 3)) ∉
        (uniformDegreeLatticeReal 2 (Fin 3) : Set (Fin 3 → ℝ)) ∧
      Pi.single (0 : Fin 3) (2 : ℝ) ∈ (uniformDegreeLatticeReal 2 (Fin 3) : Set (Fin 3 → ℝ)) ∧
      Pi.single (0 : Fin 3) (2 : ℝ) ∉ uniformDegreeCone 2 (Fin 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hEq : (fun i : Fin 3 ↦ if i = 2 then (2 : ℝ) else 1) =
        edgeIndicator ℝ ({0, 2} : Finset (Fin 3)) +
          edgeIndicator ℝ ({1, 2} : Finset (Fin 3)) := by
      ext ⟨i, hi⟩
      match i, hi with
      | 0, _ => norm_num [edgeIndicator_apply, Fin.ext_iff]
      | 1, _ => norm_num [edgeIndicator_apply, Fin.ext_iff]
      | 2, _ => norm_num [edgeIndicator_apply, Fin.ext_iff]
    rw [hEq]
    exact add_mem (edgeIndicator_mem_uniformDegreeSemigroupReal (by decide))
      (edgeIndicator_mem_uniformDegreeSemigroupReal (by decide))
  · exact smul_mem_uniformDegreeCone (by norm_num)
      (edgeIndicator_mem_uniformDegreeCone (by decide))
  · intro hlat
    rw [SetLike.mem_coe, mem_uniformDegreeLatticeReal_iff (by decide) (by decide)] at hlat
    rcases hlat with ⟨d, hd, _⟩
    have hd0 := congrFun hd 0
    simp only [intVecCastHom_apply, Pi.smul_apply, smul_eq_mul, edgeIndicator_apply,
      mem_insert, zero_ne_one, mem_singleton, or_false, ↓reduceIte, mul_one] at hd0
    have h2 : ((2 * d 0 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h2' : 2 * d 0 = 1 := Int.cast_injective h2
    omega
  · rw [SetLike.mem_coe, mem_uniformDegreeLatticeReal_iff (by decide) (by decide)]
    exact ⟨Pi.single (0 : Fin 3) (2 : ℤ), by ext i; simp [Pi.single_apply], by simp⟩
  · intro hcone
    obtain ⟨_, hle⟩ := nonneg_and_mul_le_sum_of_mem_uniformDegreeCone hcone
    have h0 := hle 0
    have hsum : (∑ u : Fin 3, Pi.single (0 : Fin 3) (2 : ℝ) u) = 2 := by simp
    rw [hsum] at h0; simp only [Pi.single_eq_same] at h0; norm_num at h0

end Witnesses

end TauCeti.UniformHypergraph
