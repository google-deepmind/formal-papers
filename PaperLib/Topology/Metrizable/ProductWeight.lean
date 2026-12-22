module

public import PaperLib.Topology.Compactness.CountableNetwork
public import PaperLib.Topology.Metrizable.CardinalInvariants

import Mathlib.Topology.Metrizable.Basic

/-!
# Topological Weight Bounds for Embeddings, Pseudometrizable Spaces, and Products

This module develops universe-polymorphic bounds on the topological weight $w(X)$
(`TopologicalSpace.topologicalWeight`) under topological embeddings, for pseudometrizable spaces,
for binary Cartesian products, and for separable pseudometrizable spaces, together with an exact
formula for discrete spaces and concrete witnesses on $\mathbb{R}$ and `Bool`.

Specifically, we prove:
1. **Inducing and embedding monotonicity across universes**: any topology-inducing map
   $f : X \to Y$ (in particular any topological embedding) between spaces $X : \mathrm{Type}\ u$
   and $Y : \mathrm{Type}\ v$ satisfies $\mathrm{lift}_{v}(w(X)) \le \mathrm{lift}_{u}(w(Y))$
   (`TopologicalSpace.topologicalWeight_le_of_isInducing_lift`,
   `TopologicalSpace.topologicalWeight_le_of_isEmbedding_lift`).
2. **Pseudometrizable cardinality bound**: every pseudometrizable space $X$ satisfies
   $w(X) \le \max(\aleph_0, \#X)$
   (`TopologicalSpace.topologicalWeight_le_max_aleph0_card_of_pseudoMetrizableSpace`).
3. **Binary product weight bounds**: for spaces $X : \mathrm{Type}\ u$ and $Y : \mathrm{Type}\ v$,
   $w(X \times Y) \le \mathrm{lift}_{v}(w(X)) \cdot \mathrm{lift}_{u}(w(Y)) \le
   \max(\aleph_0, \max(\mathrm{lift}_{v}(w(X)), \mathrm{lift}_{u}(w(Y))))$,
   specializing in a common universe to $w(X \times Y) \le \max(\aleph_0, \max(w(X), w(Y)))$
   (`TopologicalSpace.topologicalWeight_prod_le_mul_lift`,
   `TopologicalSpace.topologicalWeight_prod_le_max_aleph0_lift`,
   `TopologicalSpace.topologicalWeight_prod_le_max_aleph0`).
4. **Separability and countable weight**: $w(X) \le \aleph_0$ implies `SeparableSpace X` in
   general, and the converse holds for every pseudometrizable space
   (`TopologicalSpace.separableSpace_of_topologicalWeight_le_aleph0`,
   `TopologicalSpace.topologicalWeight_le_aleph0_of_separableSpace`).
5. **Discrete formula and concrete witnesses**: $w(X) = \#X$ for any discrete space $X$,
   $w(\mathbb{R}) = w(\mathbb{R} \times \mathbb{R}) = \aleph_0$, and $w(\mathrm{Bool}) = 2 < 4 =
   w(\mathrm{Bool} \times \mathrm{Bool})$, demonstrating that the $\aleph_0$ floor in the binary
   product weight bound cannot be omitted on finite discrete factors.

## Main declarations

- `TopologicalSpace.topologicalWeight_le_of_isInducing_lift`
- `TopologicalSpace.topologicalWeight_le_of_isEmbedding_lift`
- `TopologicalSpace.topologicalWeight_le_max_aleph0_card_of_pseudoMetrizableSpace`
- `TopologicalSpace.topologicalWeight_prod_le_mul_lift`
- `TopologicalSpace.topologicalWeight_prod_le_max_aleph0_lift`
- `TopologicalSpace.topologicalWeight_prod_le_max_aleph0`
- `TopologicalSpace.separableSpace_of_topologicalWeight_le_aleph0`
- `TopologicalSpace.topologicalWeight_le_aleph0_of_separableSpace`
- `TopologicalSpace.topologicalWeight_eq_card_of_discreteTopology`
- `TopologicalSpace.topologicalWeight_real`
- `TopologicalSpace.topologicalWeight_prod_real`
- `TopologicalSpace.topologicalWeight_bool`
- `TopologicalSpace.topologicalWeight_prod_bool`
- `TopologicalSpace.max_topologicalWeight_bool_lt_prod`

## References

* Jerzy Dydak, Michael Levin, Jeremy Siegert, *Mardesic factorization theorem for asymptotic
  dimension*, arXiv:2203.03274 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

section WeightBounds

open Cardinal Set Topology

universe u v

/-- Monotonicity of `TopologicalSpace.topologicalWeight` across universes under topology-inducing
maps: if $f : X \to Y$ satisfies `Topology.IsInducing f` between topological spaces
$X : \mathrm{Type}\ u$ and $Y : \mathrm{Type}\ v$, then
$\mathrm{lift}_{v}(w(X)) \le \mathrm{lift}_{u}(w(Y))$. -/
theorem topologicalWeight_le_of_isInducing_lift {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsInducing f) :
    Cardinal.lift.{v} (topologicalWeight X) ≤ Cardinal.lift.{u} (topologicalWeight Y) := by
  obtain ⟨B, hB, hcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Y
  have hB' : IsTopologicalBasis ((Set.preimage f) '' B) := hf.isTopologicalBasis hB
  have hle : topologicalWeight X ≤ #((Set.preimage f) '' B) :=
    topologicalWeight_le_card_of_isTopologicalBasis hB'
  have hcard_le : Cardinal.lift.{v} #((Set.preimage f) '' B) ≤ Cardinal.lift.{u} #B :=
    Cardinal.mk_image_le_lift
  calc
    Cardinal.lift.{v} (topologicalWeight X) ≤ Cardinal.lift.{v} #((Set.preimage f) '' B) :=
      Cardinal.lift_le.mpr hle
    _ ≤ Cardinal.lift.{u} #B := hcard_le
    _ = Cardinal.lift.{u} (topologicalWeight Y) := by rw [hcard]

/-- Monotonicity of `TopologicalSpace.topologicalWeight` across universes under topological
embeddings: if $f : X \to Y$ is a topological embedding between topological spaces
$X : \mathrm{Type}\ u$ and $Y : \mathrm{Type}\ v$, then
$\mathrm{lift}_{v}(w(X)) \le \mathrm{lift}_{u}(w(Y))$. -/
theorem topologicalWeight_le_of_isEmbedding_lift {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f) :
    Cardinal.lift.{v} (topologicalWeight X) ≤ Cardinal.lift.{u} (topologicalWeight Y) :=
  topologicalWeight_le_of_isInducing_lift hf.toIsInducing

/-- Every pseudometrizable topological space $X$ has topological weight at most
$\max(\aleph_0, \#X)$. -/
theorem topologicalWeight_le_max_aleph0_card_of_pseudoMetrizableSpace (X : Type u)
    [TopologicalSpace X] [PseudoMetrizableSpace X] :
    topologicalWeight X ≤ max Cardinal.aleph0 #X := by
  let _instPM : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let B : Set (Set X) := Set.range fun p : X × ℕ ↦ Metric.ball p.1 (1 / ((p.2 : ℝ) + 1))
  have hB : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact Metric.isOpen_ball
    · intro x U hxU hUo
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨Metric.ball x (1 / ((n : ℝ) + 1)), ⟨(x, n), rfl⟩, Metric.mem_ball_self hpos, ?_⟩
      exact (Metric.ball_subset_ball hn.le).trans hball
  have hle_prod : #B ≤ #(X × ℕ) := Cardinal.mk_range_le
  have hprod : #(X × ℕ) ≤ max Cardinal.aleph0 #X := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0, max_comm]
    exact Cardinal.mul_le_max_of_aleph0_le_right le_rfl
  exact (topologicalWeight_le_card_of_isTopologicalBasis hB).trans (hle_prod.trans hprod)

/-- For any topological spaces $X : \mathrm{Type}\ u$ and $Y : \mathrm{Type}\ v$, the
topological weight of the product $X \times Y$ satisfies
$w(X \times Y) \le \mathrm{lift}_{v}(w(X)) \cdot \mathrm{lift}_{u}(w(Y))$. -/
theorem topologicalWeight_prod_le_mul_lift (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] :
    topologicalWeight (X × Y) ≤
      Cardinal.lift.{v} (topologicalWeight X) * Cardinal.lift.{u} (topologicalWeight Y) := by
  obtain ⟨BX, hBX, hBXcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  obtain ⟨BY, hBY, hBYcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight Y
  have hprod : IsTopologicalBasis (Set.image2 (· ×ˢ ·) BX BY) := hBX.prod hBY
  have heq : Set.image2 (· ×ˢ ·) BX BY = Set.range fun p : ↥BX × ↥BY ↦ p.1.val ×ˢ p.2.val := by
    ext s
    simp [Set.mem_image2]
  have hcard : #(Set.image2 (· ×ˢ ·) BX BY) ≤
      Cardinal.lift.{v} (topologicalWeight X) * Cardinal.lift.{u} (topologicalWeight Y) := by
    rw [heq]
    refine Cardinal.mk_range_le.trans ?_
    rw [Cardinal.mk_prod, hBXcard, hBYcard]
  exact (topologicalWeight_le_card_of_isTopologicalBasis hprod).trans hcard

/-- For any topological spaces $X : \mathrm{Type}\ u$ and $Y : \mathrm{Type}\ v$, the
topological weight of the product $X \times Y$ satisfies
$w(X \times Y) \le \max(\aleph_0, \max(\mathrm{lift}_{v}(w(X)), \mathrm{lift}_{u}(w(Y))))$. -/
theorem topologicalWeight_prod_le_max_aleph0_lift (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] :
    topologicalWeight (X × Y) ≤
      max Cardinal.aleph0
        (max (Cardinal.lift.{v} (topologicalWeight X))
          (Cardinal.lift.{u} (topologicalWeight Y))) := by
  refine (topologicalWeight_prod_le_mul_lift X Y).trans ?_
  rw [max_comm]
  exact Cardinal.mul_le_max _ _

/-- For topological spaces $X, Y : \mathrm{Type}\ u$ in a common universe, the topological weight
of the product satisfies $w(X \times Y) \le \max(\aleph_0, \max(w(X), w(Y)))$. -/
theorem topologicalWeight_prod_le_max_aleph0 (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] :
    topologicalWeight (X × Y) ≤
      max Cardinal.aleph0 (max (topologicalWeight X) (topologicalWeight Y)) := by
  simpa only [Cardinal.lift_id] using topologicalWeight_prod_le_max_aleph0_lift X Y

/-- Every topological space $X$ of countable topological weight ($w(X) \le \aleph_0$) is
separable. -/
theorem separableSpace_of_topologicalWeight_le_aleph0 {X : Type u} [TopologicalSpace X]
    (hw : topologicalWeight X ≤ Cardinal.aleph0) : SeparableSpace X := by
  have : SecondCountableTopology X :=
    secondCountableTopology_iff_topologicalWeight_le_aleph0.mpr hw
  exact inferInstance

/-- Every separable pseudometrizable topological space $X$ has countable topological weight:
$w(X) \le \aleph_0$. -/
theorem topologicalWeight_le_aleph0_of_separableSpace (X : Type u) [TopologicalSpace X]
    [PseudoMetrizableSpace X] [SeparableSpace X] :
    topologicalWeight X ≤ Cardinal.aleph0 := by
  let _instU : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have _instCG : (uniformity X).IsCountablyGenerated :=
    pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  exact secondCountableTopology_iff_topologicalWeight_le_aleph0.mp inferInstance

end WeightBounds

section Witnesses

open Cardinal Set Topology

universe u

/-- Every discrete topological space $X$ has topological weight equal to its cardinality:
$w(X) = \#X$. -/
theorem topologicalWeight_eq_card_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] :
    topologicalWeight X = #X := by
  refine le_antisymm ?_ ?_
  · have hB : IsTopologicalBasis (Set.range fun x : X ↦ ({x} : Set X)) := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact isOpen_discrete {x}
      · intro x U hxU _
        exact ⟨{x}, ⟨x, rfl⟩, Set.mem_singleton x, Set.singleton_subset_iff.mpr hxU⟩
    exact (topologicalWeight_le_card_of_isTopologicalBasis hB).trans Cardinal.mk_range_le
  · rw [topologicalWeight_def X]
    refine le_csInf (nonempty_topologicalWeight_set X) ?_
    rintro κ ⟨B, hB, rfl⟩
    have hsub : Set.range (fun x : X ↦ ({x} : Set X)) ⊆ B := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨U, hUB, hxU, hUx⟩ :=
        hB.exists_subset_of_mem_open (Set.mem_singleton x) (isOpen_discrete {x})
      have hUeq : U = {x} := Set.Subset.antisymm hUx (Set.singleton_subset_iff.mpr hxU)
      dsimp only
      exact hUeq ▸ hUB
    have hinj : Function.Injective (fun x : X ↦ ({x} : Set X)) := Set.singleton_injective
    calc
      #X = #(Set.range fun x : X ↦ ({x} : Set X)) := (Cardinal.mk_range_eq _ hinj).symm
      _ ≤ #B := Cardinal.mk_le_mk_of_subset hsub

/-- The Euclidean real line $\mathbb{R}$ has topological weight $\aleph_0$. -/
theorem topologicalWeight_real : topologicalWeight ℝ = Cardinal.aleph0 := by
  refine le_antisymm
    (secondCountableTopology_iff_topologicalWeight_le_aleph0.mp inferInstance) ?_
  by_contra! hlt
  have hd : topologicalDensity ℝ < Cardinal.aleph0 :=
    ((topologicalDensity_le_piWeight ℝ).trans (piWeight_le_topologicalWeight ℝ)).trans_lt hlt
  obtain ⟨D, hD, hcard⟩ := exists_dense_card_eq_topologicalDensity ℝ
  have hDfin : D.Finite := mk_set_lt_aleph0_iff.mp (hcard.trans_lt hd)
  have hUniv : D = Set.univ := by
    rw [← hDfin.isClosed.closure_eq, hD.closure_eq]
  have : Finite ℝ := Set.finite_univ_iff.mp (hUniv ▸ hDfin)
  exact not_finite ℝ

/-- The Euclidean plane $\mathbb{R} \times \mathbb{R}$ has topological weight $\aleph_0$. -/
theorem topologicalWeight_prod_real : topologicalWeight (ℝ × ℝ) = Cardinal.aleph0 := by
  refine le_antisymm ?_ ?_
  · have hle := topologicalWeight_prod_le_max_aleph0 ℝ ℝ
    rwa [topologicalWeight_real, max_self, max_self] at hle
  · have hli : Function.LeftInverse (Prod.fst : ℝ × ℝ → ℝ) (fun x : ℝ ↦ (x, (0 : ℝ))) :=
      fun _ ↦ rfl
    have hemb : Topology.IsEmbedding (fun x : ℝ ↦ (x, (0 : ℝ))) :=
      hli.isEmbedding continuous_fst (continuous_id.prodMk continuous_const)
    have hle := topologicalWeight_le_of_isEmbedding_lift hemb
    rw [Cardinal.lift_id, Cardinal.lift_id, topologicalWeight_real] at hle
    exact hle

/-- The finite discrete two-point space `Bool` has topological weight $2$. -/
theorem topologicalWeight_bool : topologicalWeight Bool = 2 := by
  rw [topologicalWeight_eq_card_of_discreteTopology]
  simp

/-- The finite discrete product space `Bool × Bool` has topological weight $4$. -/
theorem topologicalWeight_prod_bool : topologicalWeight (Bool × Bool) = 4 := by
  rw [topologicalWeight_eq_card_of_discreteTopology, Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.mk_bool]
  norm_num

/-- Sharpness witness for `TopologicalSpace.topologicalWeight_prod_le_max_aleph0`: on the finite
discrete space `Bool`, $\max(w(\mathrm{Bool}), w(\mathrm{Bool})) = 2 < 4 =
w(\mathrm{Bool} \times \mathrm{Bool})$, so the $\aleph_0$ floor cannot be omitted. -/
theorem max_topologicalWeight_bool_lt_prod :
    max (topologicalWeight Bool) (topologicalWeight Bool) < topologicalWeight (Bool × Bool) := by
  rw [topologicalWeight_bool, topologicalWeight_prod_bool]
  norm_num

end Witnesses

end TopologicalSpace
