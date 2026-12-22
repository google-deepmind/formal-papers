module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.DiagonalBraiding
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankOne
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.GroupTheory.OrderOfElement

/-!
# Generalized Dynkin Diagrams, Extended Multiplicative Orders, and Simple Chains

For a diagonal braiding matrix `q = (q_{i,j})_{i,j ∈ I}` over a commutative group `G` (typically
the unit group `Kˣ` of a field `K`), Heckenberger's generalized Dynkin diagram records the vertex
scalars `d_i = q_{i,i}` and the symmetric off-diagonal mutual braiding scalars
`m_{i,j} = q_{i,j} q_{j,i}` (`i ≠ j`), forgetting individual antisymmetric bicharacter twists.

This module constructs the canonical carrier `NicholsAlgebra.GeneralizedDynkinDiagram`, proves its
exact quotient-section correspondence with `NicholsAlgebra.IsTwistEquiv` and
`NicholsAlgebra.upperNormalize`, develops induced sub-diagrams, vertex omission, diagram
isomorphisms, `ℕ∞`-valued multiplicative orders `NicholsAlgebra.mulOrderENat` avoiding Mathlib's
`orderOf = 0` convention at infinite-order elements, and formalizes Heckenberger's labelled chains
and simple chains `C_{n, q, S}`.

## Main declarations

* `NicholsAlgebra.mulOrderENat`, `NicholsAlgebra.mulOrderENat_eq_one_iff`,
  `NicholsAlgebra.one_lt_mulOrderENat_iff`, `NicholsAlgebra.mulOrderENat_units_eq_coe_iff`
* `NicholsAlgebra.GeneralizedDynkinDiagram`, `NicholsAlgebra.GeneralizedDynkinDiagram.ofBraiding`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.ofBraiding_eq_iff_isTwistEquiv`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.toUpperBraiding`
* `NicholsAlgebra.GeneralizedDynkinDiagram.graph`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.IsConnected`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.Iso`, `NicholsAlgebra.GeneralizedDynkinDiagram.IsIso`
* `NicholsAlgebra.GeneralizedDynkinDiagram.induce`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.omitVertex`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.mkFin2`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.mkChain3`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.mkCycle3`
* `NicholsAlgebra.GeneralizedDynkinDiagram.IsLabelledChain`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.SimpleChainVertexCond`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.IsSimpleChain`,
  `NicholsAlgebra.GeneralizedDynkinDiagram.simpleChainGDD`

## References

* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NicholsAlgebra

/-! ### 1. Extended multiplicative order in `ℕ∞` -/

section MulOrderENat

/-- Extended multiplicative order of `u : G` in `ℕ∞`, equal to `(orderOf u : ℕ∞)` when
`IsOfFinOrder u` and `⊤` when `u` has infinite multiplicative order. -/
noncomputable def mulOrderENat {G : Type*} [Monoid G] (u : G) : ℕ∞ := by
  classical
  exact if IsOfFinOrder u then (orderOf u : ℕ∞) else ⊤

theorem mulOrderENat_def {G : Type*} [Monoid G] (u : G) :
    mulOrderENat u = by classical exact if IsOfFinOrder u then (orderOf u : ℕ∞) else ⊤ := by
  rfl

@[simp]
theorem mulOrderENat_of_isOfFinOrder {G : Type*} [Monoid G] {u : G} (hu : IsOfFinOrder u) :
    mulOrderENat u = (orderOf u : ℕ∞) := by
  classical simp [mulOrderENat, hu]

@[simp]
theorem mulOrderENat_of_not_isOfFinOrder {G : Type*} [Monoid G] {u : G} (hu : ¬ IsOfFinOrder u) :
    mulOrderENat u = ⊤ := by
  classical simp [mulOrderENat, hu]

theorem mulOrderENat_one {G : Type*} [Monoid G] : mulOrderENat (1 : G) = 1 := by
  have h1 : IsOfFinOrder (1 : G) := isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩
  rw [mulOrderENat_of_isOfFinOrder h1, orderOf_one, Nat.cast_one]

theorem one_le_mulOrderENat {G : Type*} [Monoid G] (u : G) : (1 : ℕ∞) ≤ mulOrderENat u := by
  by_cases hu : IsOfFinOrder u
  · rw [mulOrderENat_of_isOfFinOrder hu]
    exact Nat.one_le_cast.mpr (hu.orderOf_pos)
  · rw [mulOrderENat_of_not_isOfFinOrder hu]
    exact le_top

@[simp]
theorem mulOrderENat_ne_zero {G : Type*} [Monoid G] (u : G) : mulOrderENat u ≠ 0 := by
  have h := one_le_mulOrderENat u
  intro hz
  rw [hz] at h
  exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) h

/-- An element has extended multiplicative order `1` if and only if it equals `1`. -/
@[simp]
theorem mulOrderENat_eq_one_iff {G : Type*} [Monoid G] {u : G} :
    mulOrderENat u = 1 ↔ u = 1 := by
  constructor
  · intro h
    by_cases hu : IsOfFinOrder u
    · rw [mulOrderENat_of_isOfFinOrder hu, Nat.cast_eq_one] at h
      exact orderOf_eq_one_iff.mp h
    · rw [mulOrderENat_of_not_isOfFinOrder hu] at h
      exact absurd h ENat.top_ne_one
  · rintro rfl
    exact mulOrderENat_one

/-- An element has extended multiplicative order strictly greater than `1` iff it is not `1`. -/
@[simp]
theorem one_lt_mulOrderENat_iff {G : Type*} [Monoid G] {u : G} :
    (1 : ℕ∞) < mulOrderENat u ↔ u ≠ 1 := by
  rw [lt_iff_le_and_ne]
  simp [one_le_mulOrderENat, eq_comm, mulOrderENat_eq_one_iff]

@[simp]
theorem mulOrderENat_lt_top_iff {G : Type*} [Monoid G] {u : G} :
    mulOrderENat u < ⊤ ↔ IsOfFinOrder u := by
  by_cases hu : IsOfFinOrder u <;> simp [hu]

@[simp]
theorem mulOrderENat_eq_top_iff {G : Type*} [Monoid G] {u : G} :
    mulOrderENat u = ⊤ ↔ ¬ IsOfFinOrder u := by
  by_cases hu : IsOfFinOrder u <;> simp [hu]

@[simp]
theorem mulOrderENat_inv {G : Type*} [Group G] (u : G) :
    mulOrderENat u⁻¹ = mulOrderENat u := by
  by_cases hu : IsOfFinOrder u
  · have hinv : IsOfFinOrder u⁻¹ := isOfFinOrder_inv_iff.mpr hu
    rw [mulOrderENat_of_isOfFinOrder hinv, mulOrderENat_of_isOfFinOrder hu, orderOf_inv]
  · have hinv : ¬ IsOfFinOrder u⁻¹ := fun h ↦ hu (isOfFinOrder_inv_iff.mp h)
    rw [mulOrderENat_of_not_isOfFinOrder hinv, mulOrderENat_of_not_isOfFinOrder hu]

/-- Characterization of finite extended multiplicative order `n ≥ 1` via `IsPrimitiveRoot`. -/
theorem mulOrderENat_eq_coe_iff {G : Type*} [CommMonoid G] {u : G} {n : ℕ} (hn : 1 ≤ n) :
    mulOrderENat u = (n : ℕ∞) ↔ IsPrimitiveRoot u n := by
  constructor
  · intro h
    have hfin : IsOfFinOrder u := by
      rw [← mulOrderENat_lt_top_iff, h]
      exact ENat.natCast_lt_top n
    rw [mulOrderENat_of_isOfFinOrder hfin, Nat.cast_inj] at h
    rw [← h]
    exact IsPrimitiveRoot.orderOf u
  · intro hprim
    have hpow : u ^ n = 1 := hprim.pow_eq_one
    have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hpow⟩
    rw [mulOrderENat_of_isOfFinOrder hfin, Nat.cast_inj]
    exact hprim.eq_orderOf.symm

/-- For a unit `u : Rˣ` in a commutative ring, `mulOrderENat u = n` (`n ≥ 1`) iff `(u : R)` is a
primitive `n`-th root of unity. -/
theorem mulOrderENat_units_eq_coe_iff {R : Type*} [CommRing R] {u : Rˣ} {n : ℕ}
    (hn : 1 ≤ n) : mulOrderENat u = (n : ℕ∞) ↔ IsPrimitiveRoot (u : R) n := by
  rw [mulOrderENat_eq_coe_iff hn]
  constructor <;> intro h
  · refine IsPrimitiveRoot.mk_of_lt (u : R) (by omega) ?_ ?_
    · simpa using congrArg Units.val h.pow_eq_one
    · intro m hm hmlt hmpow
      exact h.pow_ne_one_of_pos_of_lt hm.ne' hmlt (Units.ext (by simpa using hmpow))
  · refine IsPrimitiveRoot.mk_of_lt u (by omega) ?_ ?_
    · exact Units.ext (by simpa using h.pow_eq_one)
    · intro m hm hmlt hmpow
      exact h.pow_ne_one_of_pos_of_lt hm.ne' hmlt (by simpa using congrArg Units.val hmpow)

/-- Over an integral domain `R`, for every `u : Rˣ` with `u ≠ 1`, `mulOrderENat u` agrees with
`quantumTruncOrder (u : R)`. -/
theorem mulOrderENat_units_eq_quantumTruncOrder_of_ne_one {R : Type*} [CommRing R] [IsDomain R]
    {u : Rˣ} (hu : u ≠ 1) : mulOrderENat u = quantumTruncOrder (u : R) := by
  have hval : (u : R) ≠ 1 := fun h ↦ hu (Units.ext h)
  by_cases hfin : IsOfFinOrder u
  · rw [mulOrderENat_of_isOfFinOrder hfin,
      quantumTruncOrder_units_eq_orderOf_of_isOfFinOrder hu hfin]
  · have hfinR : ¬ IsOfFinOrder (u : R) := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      rintro ⟨n, hn, hpow⟩
      exact hfin ⟨n, hn, Units.ext (by simpa using hpow)⟩
    rw [mulOrderENat_of_not_isOfFinOrder hfin,
      quantumTruncOrder_eq_top_of_not_isOfFinOrder hval hfinR]

/-- Over a characteristic-zero domain, a unit has extended multiplicative order `2` iff its value
is `-1`. -/
theorem mulOrderENat_units_eq_two_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {u : Rˣ} : mulOrderENat u = 2 ↔ (u : R) = -1 := by
  change mulOrderENat u = ((2 : ℕ) : ℕ∞) ↔ (u : R) = -1
  rw [mulOrderENat_units_eq_coe_iff (by omega : 1 ≤ 2)]
  constructor
  · intro h
    have hsq : (u : R) ^ 2 = 1 := h.pow_eq_one
    have hne1 : (u : R) ≠ 1 := h.ne_one (by omega)
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1
  · intro hm1
    refine IsPrimitiveRoot.mk_of_lt (u : R) (by decide) (by rw [hm1]; norm_num) ?_
    intro m hm hmlt
    obtain rfl : m = 1 := by omega
    rw [pow_one, hm1]
    norm_num

/-- Over a characteristic-zero domain, `(2 : ℕ∞) < mulOrderENat u` iff `(u : R) ^ 2 ≠ 1`. -/
theorem two_lt_mulOrderENat_units_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {u : Rˣ} : (2 : ℕ∞) < mulOrderENat u ↔ (u : R) ^ 2 ≠ 1 := by
  constructor
  · intro hgt hsq
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · have hu1 : u = 1 := Units.ext h1
      rw [hu1, mulOrderENat_one] at hgt
      exact absurd hgt (by decide)
    · have hu2 : mulOrderENat u = 2 := mulOrderENat_units_eq_two_iff.mpr hm1
      rw [hu2] at hgt
      exact lt_irrefl _ hgt
  · intro hsq
    have hne1 : u ≠ 1 := fun h ↦ hsq (by rw [h, Units.val_one, one_pow])
    have hnem1 : (u : R) ≠ -1 := fun h ↦ hsq (by rw [h]; norm_num)
    have hge1 : (1 : ℕ∞) < mulOrderENat u := one_lt_mulOrderENat_iff.mpr hne1
    have hne2 : mulOrderENat u ≠ 2 := mt mulOrderENat_units_eq_two_iff.mp hnem1
    by_cases hfin : IsOfFinOrder u
    · rw [mulOrderENat_of_isOfFinOrder hfin] at hge1 hne2 ⊢
      change ((1 : ℕ) : ℕ∞) < (orderOf u : ℕ∞) at hge1
      change (orderOf u : ℕ∞) ≠ ((2 : ℕ) : ℕ∞) at hne2
      change ((2 : ℕ) : ℕ∞) < (orderOf u : ℕ∞)
      rw [Nat.cast_lt] at hge1 ⊢
      rw [Ne, Nat.cast_inj] at hne2
      omega
    · rw [mulOrderENat_of_not_isOfFinOrder hfin]
      exact ENat.natCast_lt_top 2

/-- Over a characteristic-zero domain, `(3 : ℕ∞) < mulOrderENat u` iff `(u : R) ^ 2 ≠ 1` and
`(u : R) ^ 3 ≠ 1`. -/
theorem three_lt_mulOrderENat_units_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {u : Rˣ} : (3 : ℕ∞) < mulOrderENat u ↔ (u : R) ^ 2 ≠ 1 ∧ (u : R) ^ 3 ≠ 1 := by
  constructor
  · intro hgt
    have h2 : (2 : ℕ∞) < mulOrderENat u := lt_trans (by decide : (2 : ℕ∞) < 3) hgt
    refine ⟨two_lt_mulOrderENat_units_iff.mp h2, fun h3 ↦ ?_⟩
    have hu3 : u ^ 3 = 1 := Units.ext (by simpa using h3)
    have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by omega, hu3⟩
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hle : orderOf u ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    rw [mulOrderENat_of_isOfFinOrder hfin] at hgt
    change ((3 : ℕ) : ℕ∞) < (orderOf u : ℕ∞) at hgt
    rw [Nat.cast_lt] at hgt
    omega
  · rintro ⟨hsq, hcube⟩
    have hgt2 : (2 : ℕ∞) < mulOrderENat u := two_lt_mulOrderENat_units_iff.mpr hsq
    by_cases hfin : IsOfFinOrder u
    · rw [mulOrderENat_of_isOfFinOrder hfin] at hgt2 ⊢
      change ((2 : ℕ) : ℕ∞) < (orderOf u : ℕ∞) at hgt2
      rw [Nat.cast_lt] at hgt2
      have hne3 : orderOf u ≠ 3 := fun h3 ↦ hcube <| by
        have hp : u ^ 3 = 1 := by rw [← h3]; exact pow_orderOf_eq_one u
        simpa using congrArg Units.val hp
      change ((3 : ℕ) : ℕ∞) < (orderOf u : ℕ∞)
      rw [Nat.cast_lt]
      omega
    · rw [mulOrderENat_of_not_isOfFinOrder hfin]
      exact ENat.natCast_lt_top 3

end MulOrderENat

/-! ### 2. Generalized Dynkin diagrams and twist-equivalence section -/

/-- A generalized Dynkin diagram over a commutative group `G` on vertex index type `I`, recording
vertex scalars `vertexLabel i` (`q_{i,i}`) and symmetric off-diagonal mutual braiding scalars
`edgeLabel i j` (`q_{i,j} q_{j,i}` for `i ≠ j`, normalized to `1` on the diagonal). -/
@[ext]
structure GeneralizedDynkinDiagram (I G : Type*) [CommGroup G] where
  /-- Scalar label `q_{i,i}` at vertex `i`. -/
  vertexLabel : I → G
  /-- Symmetric mutual braiding label `\widetilde{q}_{i,j}` for `i ≠ j` (`1` when `i = j`). -/
  edgeLabel : I → I → G
  /-- Diagonal normalization `edgeLabel i i = 1`. -/
  edgeLabel_self : ∀ i : I, edgeLabel i i = 1
  /-- Symmetry `edgeLabel i j = edgeLabel j i`. -/
  edgeLabel_symm : ∀ i j : I, edgeLabel i j = edgeLabel j i

namespace GeneralizedDynkinDiagram

section Basic

variable {I J K_idx G : Type*} [CommGroup G]

attribute [simp] edgeLabel_self

/-- Generalized Dynkin diagram associated to a diagonal braiding matrix `q : Matrix I I G`. -/
noncomputable def ofBraiding (q : Matrix I I G) : GeneralizedDynkinDiagram I G where
  vertexLabel i := q i i
  edgeLabel i j := by classical exact if i = j then 1 else mutualBraiding q i j
  edgeLabel_self i := by classical simp
  edgeLabel_symm i j := by
    classical
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', mutualBraiding_symm]

@[simp]
theorem ofBraiding_vertexLabel (q : Matrix I I G) (i : I) :
    (ofBraiding q).vertexLabel i = q i i := by rfl

theorem ofBraiding_edgeLabel_def (q : Matrix I I G) (i j : I) :
    (ofBraiding q).edgeLabel i j = by classical exact if i = j then 1 else mutualBraiding q i j :=
  by rfl

@[simp]
theorem ofBraiding_edgeLabel_of_ne (q : Matrix I I G) {i j : I} (h : i ≠ j) :
    (ofBraiding q).edgeLabel i j = mutualBraiding q i j := by
  classical simp [ofBraiding, h]

/-- Two diagonal braiding matrices yield the same generalized Dynkin diagram if and only if they
are twist-equivalent (`IsTwistEquiv`). -/
theorem ofBraiding_eq_iff_isTwistEquiv {q₁ q₂ : Matrix I I G} :
    ofBraiding q₁ = ofBraiding q₂ ↔ IsTwistEquiv q₁ q₂ := by
  rw [GeneralizedDynkinDiagram.ext_iff, isTwistEquiv_iff, funext_iff]
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨fun i ↦ by simpa using hv i, fun i j ↦ ?_⟩
    by_cases h : i = j
    · subst h
      have hvi : q₁ i i = q₂ i i := by simpa using hv i
      rw [mutualBraiding_self, mutualBraiding_self, hvi]
    · have hij := congrFun (congrFun he i) j
      rwa [ofBraiding_edgeLabel_of_ne q₁ h, ofBraiding_edgeLabel_of_ne q₂ h] at hij
  · rintro ⟨hv, hm⟩
    refine ⟨fun i ↦ by simpa using hv i, ?_⟩
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [ofBraiding_edgeLabel_of_ne q₁ h, ofBraiding_edgeLabel_of_ne q₂ h, hm i j]

/-- Canonical upper-normalized diagonal braiding matrix realizing `D : GeneralizedDynkinDiagram I G`
on a linearly ordered index type `I`. -/
def toUpperBraiding [LinearOrder I] (D : GeneralizedDynkinDiagram I G) : Matrix I I G :=
  Matrix.of fun i j ↦ if i < j then 1 else if j < i then D.edgeLabel i j else D.vertexLabel i

theorem toUpperBraiding_def [LinearOrder I] (D : GeneralizedDynkinDiagram I G) :
    D.toUpperBraiding = Matrix.of fun i j ↦
      if i < j then 1 else if j < i then D.edgeLabel i j else D.vertexLabel i := by rfl

@[simp]
theorem toUpperBraiding_apply_of_lt [LinearOrder I] (D : GeneralizedDynkinDiagram I G) {i j : I}
    (h : i < j) : D.toUpperBraiding i j = 1 := by
  simp [toUpperBraiding, h]

@[simp]
theorem toUpperBraiding_apply_self [LinearOrder I] (D : GeneralizedDynkinDiagram I G) (i : I) :
    D.toUpperBraiding i i = D.vertexLabel i := by
  simp [toUpperBraiding]

@[simp]
theorem toUpperBraiding_apply_of_gt [LinearOrder I] (D : GeneralizedDynkinDiagram I G) {i j : I}
    (h : j < i) : D.toUpperBraiding i j = D.edgeLabel i j := by
  have hnot : ¬ i < j := lt_asymm h
  simp [toUpperBraiding, hnot, h]

theorem mutualBraiding_toUpperBraiding_of_ne [LinearOrder I] (D : GeneralizedDynkinDiagram I G)
    {i j : I} (h : i ≠ j) : mutualBraiding D.toUpperBraiding i j = D.edgeLabel i j := by
  rw [mutualBraiding_def]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [toUpperBraiding_apply_of_lt D hlt, toUpperBraiding_apply_of_gt D hlt, one_mul,
      D.edgeLabel_symm j i]
  · rw [toUpperBraiding_apply_of_gt D hgt, toUpperBraiding_apply_of_lt D hgt, mul_one]

/-- `ofBraiding` is a left inverse to `toUpperBraiding`. -/
@[simp]
theorem ofBraiding_toUpperBraiding [LinearOrder I] (D : GeneralizedDynkinDiagram I G) :
    ofBraiding D.toUpperBraiding = D := by
  ext i j
  · simp
  · by_cases h : i = j
    · subst h; simp
    · rw [ofBraiding_edgeLabel_of_ne _ h, mutualBraiding_toUpperBraiding_of_ne D h]

/-- `toUpperBraiding` on `ofBraiding q` coincides with `upperNormalize q`. -/
theorem toUpperBraiding_ofBraiding [LinearOrder I] (q : Matrix I I G) :
    (ofBraiding q).toUpperBraiding = upperNormalize q := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [toUpperBraiding_apply_of_lt _ hlt, upperNormalize_apply_of_lt _ hlt]
  · rw [toUpperBraiding_apply_self, ofBraiding_vertexLabel, upperNormalize_apply_self]
  · rw [toUpperBraiding_apply_of_gt _ hgt, ofBraiding_edgeLabel_of_ne _ (ne_of_gt hgt),
      upperNormalize_apply_of_gt _ hgt]

/-! ### 3. Underlying graph, connectedness, sub-diagrams, and diagram isomorphisms -/

/-- Underlying simple graph of `D : GeneralizedDynkinDiagram I G`, with an edge `{i, j}` iff
`D.edgeLabel i j ≠ 1`. -/
def graph (D : GeneralizedDynkinDiagram I G) : SimpleGraph I where
  Adj i j := D.edgeLabel i j ≠ 1
  symm := ⟨fun _ _ h ↦ by rwa [D.edgeLabel_symm]⟩
  loopless := ⟨fun i h ↦ h (D.edgeLabel_self i)⟩

@[simp]
theorem graph_adj (D : GeneralizedDynkinDiagram I G) (i j : I) :
    D.graph.Adj i j ↔ D.edgeLabel i j ≠ 1 := by rfl

theorem graph_adj_iff_ne_and_edgeLabel_ne_one (D : GeneralizedDynkinDiagram I G) (i j : I) :
    D.graph.Adj i j ↔ i ≠ j ∧ D.edgeLabel i j ≠ 1 := by
  rw [graph_adj]
  refine ⟨fun h ↦ ⟨fun heq ↦ h (heq ▸ D.edgeLabel_self i), h⟩, And.right⟩

/-- The underlying graph of `ofBraiding q` coincides with `NicholsAlgebra.diagramGraph q`. -/
@[simp]
theorem graph_ofBraiding (q : Matrix I I G) : (ofBraiding q).graph = diagramGraph q := by
  ext i j
  rw [graph_adj_iff_ne_and_edgeLabel_ne_one, diagramGraph_adj]
  by_cases h : i = j <;> simp [h]

/-- A generalized Dynkin diagram `D` is connected when its underlying simple graph is connected
(in particular `Nonempty I` holds). -/
def IsConnected (D : GeneralizedDynkinDiagram I G) : Prop :=
  D.graph.Connected

theorem isConnected_def (D : GeneralizedDynkinDiagram I G) :
    D.IsConnected = D.graph.Connected := by rfl

@[simp]
theorem isConnected_iff (D : GeneralizedDynkinDiagram I G) :
    D.IsConnected ↔ D.graph.Connected := by rfl

theorem IsConnected.nonempty {D : GeneralizedDynkinDiagram I G} (h : D.IsConnected) :
    Nonempty I :=
  SimpleGraph.Connected.nonempty h

theorem isConnected_ofBraiding_iff (q : Matrix I I G) :
    (ofBraiding q).IsConnected ↔ (diagramGraph q).Connected := by
  rw [isConnected_iff, graph_ofBraiding]

/-- Every vertex of a connected generalized Dynkin diagram on a nontrivial vertex set is adjacent
to at least one other vertex in `D.graph`. -/
theorem IsConnected.exists_graph_adj {D : GeneralizedDynkinDiagram I G} [Nontrivial I]
    (h : D.IsConnected) (i : I) : ∃ j : I, D.graph.Adj i j := by
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨w⟩ := h.preconnected i j
  cases w with
  | nil => exact absurd rfl hij
  | cons hadj _ => exact ⟨_, hadj⟩

/-- Every vertex of a connected generalized Dynkin diagram on a nontrivial vertex set has at least
one distinct neighbor with non-unit edge label. -/
theorem IsConnected.exists_edgeLabel_ne_one {D : GeneralizedDynkinDiagram I G} [Nontrivial I]
    (h : D.IsConnected) (i : I) : ∃ j : I, j ≠ i ∧ D.edgeLabel i j ≠ 1 := by
  obtain ⟨j, hadj⟩ := h.exists_graph_adj i
  exact ⟨j, ((D.graph_adj_iff_ne_and_edgeLabel_ne_one i j).mp hadj).1.symm,
    (D.graph_adj i j).mp hadj⟩

/-- A generalized Dynkin diagram on a nontrivial vertex set whose edge labels are all `1` is not
connected. -/
theorem not_isConnected_of_edgeLabel_eq_one {D : GeneralizedDynkinDiagram I G} [Nontrivial I]
    (h : ∀ i j : I, D.edgeLabel i j = 1) : ¬ D.IsConnected := by
  intro hconn
  obtain ⟨i⟩ := hconn.nonempty
  obtain ⟨j, _, hne⟩ := hconn.exists_edgeLabel_ne_one i
  exact hne (h i j)

/-- Isomorphism between two generalized Dynkin diagrams, given by a bijection of vertex sets
preserving vertex labels and edge labels. -/
structure Iso (D₁ : GeneralizedDynkinDiagram I G) (D₂ : GeneralizedDynkinDiagram J G) where
  /-- Underlying bijection of vertex index sets. -/
  equiv : I ≃ J
  /-- Preservation of vertex labels. -/
  vertexLabel_eq : ∀ i : I, D₂.vertexLabel (equiv i) = D₁.vertexLabel i
  /-- Preservation of mutual braiding edge labels. -/
  edgeLabel_eq : ∀ i₁ i₂ : I, D₂.edgeLabel (equiv i₁) (equiv i₂) = D₁.edgeLabel i₁ i₂

/-- Reflexive identity isomorphism of a generalized Dynkin diagram. -/
@[expose]
def Iso.refl (D : GeneralizedDynkinDiagram I G) : Iso D D where
  equiv := Equiv.refl I
  vertexLabel_eq _ := rfl
  edgeLabel_eq _ _ := rfl

/-- Symmetric inverse of a generalized Dynkin diagram isomorphism. -/
@[expose]
def Iso.symm {D₁ : GeneralizedDynkinDiagram I G} {D₂ : GeneralizedDynkinDiagram J G}
    (e : Iso D₁ D₂) : Iso D₂ D₁ where
  equiv := e.equiv.symm
  vertexLabel_eq j := by
    have h := e.vertexLabel_eq (e.equiv.symm j)
    rw [e.equiv.apply_symm_apply] at h
    exact h.symm
  edgeLabel_eq j₁ j₂ := by
    have h := e.edgeLabel_eq (e.equiv.symm j₁) (e.equiv.symm j₂)
    rw [e.equiv.apply_symm_apply, e.equiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of generalized Dynkin diagram isomorphisms. -/
@[expose]
def Iso.trans {D₁ : GeneralizedDynkinDiagram I G} {D₂ : GeneralizedDynkinDiagram J G}
    {D₃ : GeneralizedDynkinDiagram K_idx G} (e₁ : Iso D₁ D₂) (e₂ : Iso D₂ D₃) : Iso D₁ D₃ where
  equiv := e₁.equiv.trans e₂.equiv
  vertexLabel_eq i := by simp [e₂.vertexLabel_eq, e₁.vertexLabel_eq]
  edgeLabel_eq i₁ i₂ := by simp [e₂.edgeLabel_eq, e₁.edgeLabel_eq]

/-- Existence of a generalized Dynkin diagram isomorphism between `D₁` and `D₂`. -/
def IsIso (D₁ : GeneralizedDynkinDiagram I G) (D₂ : GeneralizedDynkinDiagram J G) : Prop :=
  Nonempty (Iso D₁ D₂)

theorem isIso_def (D₁ : GeneralizedDynkinDiagram I G) (D₂ : GeneralizedDynkinDiagram J G) :
    D₁.IsIso D₂ = Nonempty (Iso D₁ D₂) := by rfl

@[simp]
theorem isIso_iff {D₁ : GeneralizedDynkinDiagram I G} {D₂ : GeneralizedDynkinDiagram J G} :
    D₁.IsIso D₂ ↔ Nonempty (Iso D₁ D₂) := by rfl

theorem IsIso.refl (D : GeneralizedDynkinDiagram I G) : D.IsIso D := ⟨Iso.refl D⟩

theorem IsIso.symm {D₁ : GeneralizedDynkinDiagram I G} {D₂ : GeneralizedDynkinDiagram J G}
    (h : D₁.IsIso D₂) : D₂.IsIso D₁ := h.map Iso.symm

theorem IsIso.trans {D₁ : GeneralizedDynkinDiagram I G} {D₂ : GeneralizedDynkinDiagram J G}
    {D₃ : GeneralizedDynkinDiagram K_idx G} (h₁ : D₁.IsIso D₂) (h₂ : D₂.IsIso D₃) :
    D₁.IsIso D₃ := ⟨h₁.some.trans h₂.some⟩

/-- A generalized Dynkin diagram isomorphism induces a graph isomorphism of underlying simple
graphs. -/
@[expose]
def Iso.graphIso {D₁ : GeneralizedDynkinDiagram I G} {D₂ : GeneralizedDynkinDiagram J G}
    (e : Iso D₁ D₂) : D₁.graph ≃g D₂.graph where
  toEquiv := e.equiv
  map_rel_iff' {i₁ i₂} := by simp [graph_adj, e.edgeLabel_eq]

/-- Connectedness is invariant under generalized Dynkin diagram isomorphism. -/
theorem Iso.isConnected_iff {D₁ : GeneralizedDynkinDiagram I G}
    {D₂ : GeneralizedDynkinDiagram J G} (e : Iso D₁ D₂) :
    D₁.IsConnected ↔ D₂.IsConnected := by
  rw [GeneralizedDynkinDiagram.isConnected_iff, GeneralizedDynkinDiagram.isConnected_iff]
  exact e.graphIso.connected_iff

theorem IsIso.isConnected_iff {D₁ : GeneralizedDynkinDiagram I G}
    {D₂ : GeneralizedDynkinDiagram J G} (h : D₁.IsIso D₂) :
    D₁.IsConnected ↔ D₂.IsConnected :=
  h.some.isConnected_iff

/-- Reindexing a generalized Dynkin diagram along an equivalence `e : J ≃ I`. -/
def reindex (D : GeneralizedDynkinDiagram I G) (e : J ≃ I) : GeneralizedDynkinDiagram J G where
  vertexLabel j := D.vertexLabel (e j)
  edgeLabel j₁ j₂ := D.edgeLabel (e j₁) (e j₂)
  edgeLabel_self j := D.edgeLabel_self (e j)
  edgeLabel_symm j₁ j₂ := D.edgeLabel_symm (e j₁) (e j₂)

@[simp]
theorem reindex_vertexLabel (D : GeneralizedDynkinDiagram I G) (e : J ≃ I) (j : J) :
    (D.reindex e).vertexLabel j = D.vertexLabel (e j) := by rfl

@[simp]
theorem reindex_edgeLabel (D : GeneralizedDynkinDiagram I G) (e : J ≃ I) (j₁ j₂ : J) :
    (D.reindex e).edgeLabel j₁ j₂ = D.edgeLabel (e j₁) (e j₂) := by rfl

/-- Canonical isomorphism `D.reindex e ≃ D`. -/
@[expose]
def reindexIso (D : GeneralizedDynkinDiagram I G) (e : J ≃ I) : Iso (D.reindex e) D where
  equiv := e
  vertexLabel_eq j := (reindex_vertexLabel D e j).symm
  edgeLabel_eq j₁ j₂ := (reindex_edgeLabel D e j₁ j₂).symm

theorem isIso_reindex (D : GeneralizedDynkinDiagram I G) (e : J ≃ I) :
    (D.reindex e).IsIso D := ⟨D.reindexIso e⟩

/-- Induced sub-diagram along an embedding `emb : J ↪ I`. -/
def induce (D : GeneralizedDynkinDiagram I G) (emb : J ↪ I) : GeneralizedDynkinDiagram J G where
  vertexLabel j := D.vertexLabel (emb j)
  edgeLabel j₁ j₂ := D.edgeLabel (emb j₁) (emb j₂)
  edgeLabel_self j := D.edgeLabel_self (emb j)
  edgeLabel_symm j₁ j₂ := D.edgeLabel_symm (emb j₁) (emb j₂)

@[simp]
theorem induce_vertexLabel (D : GeneralizedDynkinDiagram I G) (emb : J ↪ I) (j : J) :
    (D.induce emb).vertexLabel j = D.vertexLabel (emb j) := by rfl

@[simp]
theorem induce_edgeLabel (D : GeneralizedDynkinDiagram I G) (emb : J ↪ I) (j₁ j₂ : J) :
    (D.induce emb).edgeLabel j₁ j₂ = D.edgeLabel (emb j₁) (emb j₂) := by rfl

/-- Compatibility of `ofBraiding` with principal submatrices along an embedding `emb : J ↪ I`. -/
@[simp]
theorem ofBraiding_submatrix (q : Matrix I I G) (emb : J ↪ I) :
    ofBraiding (q.submatrix emb emb) = (ofBraiding q).induce emb := by
  ext j₁ j₂
  · rfl
  · by_cases h : j₁ = j₂
    · subst h; simp
    · have hemb : emb j₁ ≠ emb j₂ := fun heq ↦ h (emb.injective heq)
      rw [ofBraiding_edgeLabel_of_ne _ h, induce_edgeLabel, ofBraiding_edgeLabel_of_ne _ hemb]
      simp [mutualBraiding_def]

/-- Sub-diagram obtained by omitting vertex `k : Fin (n + 1)` via `Fin.succAboveEmb k`. -/
def omitVertex {n : ℕ} (D : GeneralizedDynkinDiagram (Fin (n + 1)) G) (k : Fin (n + 1)) :
    GeneralizedDynkinDiagram (Fin n) G :=
  D.induce (Fin.succAboveEmb k)

theorem omitVertex_def {n : ℕ} (D : GeneralizedDynkinDiagram (Fin (n + 1)) G) (k : Fin (n + 1)) :
    D.omitVertex k = D.induce (Fin.succAboveEmb k) := by rfl

@[simp]
theorem omitVertex_vertexLabel {n : ℕ} (D : GeneralizedDynkinDiagram (Fin (n + 1)) G)
    (k : Fin (n + 1)) (i : Fin n) :
    (D.omitVertex k).vertexLabel i = D.vertexLabel (k.succAbove i) := by rfl

@[simp]
theorem omitVertex_edgeLabel {n : ℕ} (D : GeneralizedDynkinDiagram (Fin (n + 1)) G)
    (k : Fin (n + 1)) (i j : Fin n) :
    (D.omitVertex k).edgeLabel i j = D.edgeLabel (k.succAbove i) (k.succAbove j) := by rfl

/-- Any diagram isomorphism on `Fin (n + 1)` carries `D₁.omitVertex k` isomorphically onto
`D₂.omitVertex (e.equiv k)`. -/
@[expose]
noncomputable def Iso.omitVertex {n : ℕ} {D₁ D₂ : GeneralizedDynkinDiagram (Fin (n + 1)) G}
    (e : Iso D₁ D₂) (k : Fin (n + 1)) :
    Iso (D₁.omitVertex k) (D₂.omitVertex (e.equiv k)) := by
  let subEquiv : {x : Fin (n + 1) // x ≠ k} ≃ {y : Fin (n + 1) // y ≠ e.equiv k} :=
    { toFun := fun x ↦ ⟨e.equiv x.val, fun hy ↦ x.property (e.equiv.injective hy)⟩
      invFun := fun y ↦ ⟨e.equiv.symm y.val,
        fun hx ↦ y.property ((e.equiv.apply_symm_apply y.val).symm.trans (congrArg e.equiv hx))⟩
      left_inv := fun x ↦ Subtype.ext (e.equiv.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.equiv.apply_symm_apply y.val) }
  let embSub (m : Fin (n + 1)) : Fin n ≃ {x : Fin (n + 1) // x ≠ m} :=
    Equiv.ofBijective (fun i ↦ ⟨m.succAbove i, Fin.succAbove_ne m i⟩)
      ⟨fun i j hij ↦ Fin.succAbove_right_injective (congrArg Subtype.val hij),
        fun ⟨x, hx⟩ ↦ (Fin.exists_succAbove_eq hx).imp fun i hi ↦ Subtype.ext hi⟩
  refine
    { equiv := (embSub k).trans (subEquiv.trans (embSub (e.equiv k)).symm)
      vertexLabel_eq := fun i ↦ ?_
      edgeLabel_eq := fun i₁ i₂ ↦ ?_ }
  · have hval : (e.equiv k).succAbove ((embSub (e.equiv k)).symm (subEquiv (embSub k i))) =
        e.equiv (k.succAbove i) :=
      congrArg Subtype.val ((embSub (e.equiv k)).apply_symm_apply (subEquiv (embSub k i)))
    simp [hval, e.vertexLabel_eq]
  · have hval₁ : (e.equiv k).succAbove ((embSub (e.equiv k)).symm (subEquiv (embSub k i₁))) =
        e.equiv (k.succAbove i₁) :=
      congrArg Subtype.val ((embSub (e.equiv k)).apply_symm_apply (subEquiv (embSub k i₁)))
    have hval₂ : (e.equiv k).succAbove ((embSub (e.equiv k)).symm (subEquiv (embSub k i₂))) =
        e.equiv (k.succAbove i₂) :=
      congrArg Subtype.val ((embSub (e.equiv k)).apply_symm_apply (subEquiv (embSub k i₂)))
    simp [hval₁, hval₂, e.edgeLabel_eq]

/-! ### 4. Explicit constructors for rank 1, rank 2, and rank 3 diagrams -/

/-- Rank-1 generalized Dynkin diagram on `Fin 1` with vertex label `d₀`. -/
def mkFin1 (d₀ : G) : GeneralizedDynkinDiagram (Fin 1) G where
  vertexLabel _ := d₀
  edgeLabel _ _ := 1
  edgeLabel_self _ := rfl
  edgeLabel_symm _ _ := rfl

@[simp]
theorem mkFin1_vertexLabel (d₀ : G) (i : Fin 1) : (mkFin1 d₀).vertexLabel i = d₀ := by rfl

@[simp]
theorem mkFin1_edgeLabel (d₀ : G) (i j : Fin 1) : (mkFin1 d₀).edgeLabel i j = 1 := by rfl

theorem isConnected_mkFin1 (d₀ : G) : (mkFin1 d₀).IsConnected := by
  rw [isConnected_iff]
  exact ⟨fun i j ↦ by fin_cases i; fin_cases j; rfl⟩

/-- Rank-2 generalized Dynkin diagram `[d₀] —(e₀₁)— [d₁]` on `Fin 2`. -/
def mkFin2 (d₀ e₀₁ d₁ : G) : GeneralizedDynkinDiagram (Fin 2) G where
  vertexLabel := ![d₀, d₁]
  edgeLabel i j := if i = j then 1 else e₀₁
  edgeLabel_self i := by simp
  edgeLabel_symm i j := by by_cases h : i = j <;> simp [h, eq_comm]

@[simp]
theorem mkFin2_vertexLabel_zero (d₀ e₀₁ d₁ : G) : (mkFin2 d₀ e₀₁ d₁).vertexLabel 0 = d₀ := by rfl

@[simp]
theorem mkFin2_vertexLabel_one (d₀ e₀₁ d₁ : G) : (mkFin2 d₀ e₀₁ d₁).vertexLabel 1 = d₁ := by rfl

@[simp]
theorem mkFin2_edgeLabel_zero_one (d₀ e₀₁ d₁ : G) : (mkFin2 d₀ e₀₁ d₁).edgeLabel 0 1 = e₀₁ := by
  rfl

@[simp]
theorem mkFin2_edgeLabel_one_zero (d₀ e₀₁ d₁ : G) : (mkFin2 d₀ e₀₁ d₁).edgeLabel 1 0 = e₀₁ := by
  rfl

/-- Any rank-2 generalized Dynkin diagram `D` equals `mkFin2 (D.vertexLabel 0) (D.edgeLabel 0 1)
(D.vertexLabel 1)`. -/
theorem eq_mkFin2 (D : GeneralizedDynkinDiagram (Fin 2) G) :
    D = mkFin2 (D.vertexLabel 0) (D.edgeLabel 0 1) (D.vertexLabel 1) := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    · exact D.edgeLabel_self 0
    · rfl
    · exact D.edgeLabel_symm 1 0
    · exact D.edgeLabel_self 1

/-- Connectedness criterion on `Fin 2`: `D.IsConnected ↔ D.edgeLabel 0 1 ≠ 1`. -/
theorem isConnected_fin2_iff (D : GeneralizedDynkinDiagram (Fin 2) G) :
    D.IsConnected ↔ D.edgeLabel 0 1 ≠ 1 := by
  rw [isConnected_iff]
  constructor
  · intro h heq
    obtain ⟨w⟩ := h.preconnected 0 1
    cases w with
    | @cons _ w0 _ hadj _ =>
      rw [graph_adj] at hadj
      fin_cases w0
      · exact hadj (D.edgeLabel_self 0)
      · exact hadj heq
  · intro hne
    refine ⟨fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by rwa [graph_adj])
    · exact SimpleGraph.Adj.reachable (by rw [graph_adj, D.edgeLabel_symm]; exact hne)
    · exact SimpleGraph.Reachable.refl _

theorem isConnected_mkFin2_iff (d₀ e₀₁ d₁ : G) :
    (mkFin2 d₀ e₀₁ d₁).IsConnected ↔ e₀₁ ≠ 1 := by
  rw [isConnected_fin2_iff, mkFin2_edgeLabel_zero_one]

/-- Exact characterization of isomorphism between two `mkFin2` diagrams (`id` or `swap 0 1`). -/
theorem isIso_mkFin2_iff {d₀ e₀₁ d₁ d₀' e₀₁' d₁' : G} :
    (mkFin2 d₀ e₀₁ d₁).IsIso (mkFin2 d₀' e₀₁' d₁') ↔
      e₀₁ = e₀₁' ∧ ((d₀ = d₀' ∧ d₁ = d₁') ∨ (d₀ = d₁' ∧ d₁ = d₀')) := by
  constructor
  · rintro ⟨e⟩
    have h01 : e.equiv 0 ≠ e.equiv 1 := fun h ↦ absurd (e.equiv.injective h) (by decide)
    have hedge := e.edgeLabel_eq 0 1
    rw [mkFin2_edgeLabel_zero_one] at hedge
    have h0 := e.vertexLabel_eq 0
    have h1 := e.vertexLabel_eq 1
    have ha : e.equiv 0 = 0 ∨ e.equiv 0 = 1 := by
      generalize e.equiv 0 = x; fin_cases x <;> simp
    have hb : e.equiv 1 = 0 ∨ e.equiv 1 = 1 := by
      generalize e.equiv 1 = x; fin_cases x <;> simp
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) h01
    · rw [ha, hb] at hedge; rw [ha] at h0; rw [hb] at h1
      exact ⟨hedge.symm, Or.inl ⟨h0.symm, h1.symm⟩⟩
    · rw [ha, hb] at hedge; rw [ha] at h0; rw [hb] at h1
      exact ⟨hedge.symm, Or.inr ⟨h0.symm, h1.symm⟩⟩
    · exact absurd (ha.trans hb.symm) h01
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact IsIso.refl _
    · refine ⟨{ equiv := Equiv.swap 0 1, vertexLabel_eq := ?_, edgeLabel_eq := ?_ }⟩
      · intro i; fin_cases i <;> rfl
      · intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Rank-3 linear chain `[d₀] —(e₀₁)— [d₁] —(e₁₂)— [d₂]` on `Fin 3` (with `edgeLabel 0 2 = 1`). -/
def mkChain3 (d₀ e₀₁ d₁ e₁₂ d₂ : G) : GeneralizedDynkinDiagram (Fin 3) G where
  vertexLabel := ![d₀, d₁, d₂]
  edgeLabel i j := match i, j with
    | 0, 1 | 1, 0 => e₀₁
    | 1, 2 | 2, 1 => e₁₂
    | _, _ => 1
  edgeLabel_self i := by fin_cases i <;> rfl
  edgeLabel_symm i j := by fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkChain3_omitVertex_zero (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).omitVertex 0 = mkFin2 d₁ e₁₂ d₂ := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkChain3_omitVertex_one (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).omitVertex 1 = mkFin2 d₀ 1 d₂ := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkChain3_omitVertex_two (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).omitVertex 2 = mkFin2 d₀ e₀₁ d₁ := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

/-- Rank-3 triangle/cycle diagram on `Fin 3` with vertices `d₀, d₁, d₂` and edge labels
`e₀₁` (`0–1`), `e₁₂` (`1–2`), `e₀₂` (`0–2`). -/
def mkCycle3 (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) : GeneralizedDynkinDiagram (Fin 3) G where
  vertexLabel := ![d₀, d₁, d₂]
  edgeLabel i j := match i, j with
    | 0, 1 | 1, 0 => e₀₁
    | 1, 2 | 2, 1 => e₁₂
    | 0, 2 | 2, 0 => e₀₂
    | _, _ => 1
  edgeLabel_self i := by fin_cases i <;> rfl
  edgeLabel_symm i j := by fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkCycle3_omitVertex_zero (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).omitVertex 0 = mkFin2 d₁ e₁₂ d₂ := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkCycle3_omitVertex_one (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).omitVertex 1 = mkFin2 d₀ e₀₂ d₂ := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mkCycle3_omitVertex_two (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).omitVertex 2 = mkFin2 d₀ e₀₁ d₁ := by
  ext i j
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

end Basic

/-! ### 5. Labelled chains and Heckenberger's simple chains `C_{n, q, S}` -/

section SimpleChains

/-- A generalized Dynkin diagram on `Fin n` is a labelled chain when two distinct vertices `i, j`
are adjacent (`edgeLabel i j ≠ 1`) iff `|(j : ℤ) - (i : ℤ)| = 1`. -/
def IsLabelledChain {G : Type*} [CommGroup G] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) G) : Prop :=
  ∀ i j : Fin n, i ≠ j → (D.edgeLabel i j ≠ 1 ↔ |(j : ℤ) - (i : ℤ)| = 1)

theorem isLabelledChain_def {G : Type*} [CommGroup G] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) G) :
    D.IsLabelledChain =
      ∀ i j : Fin n, i ≠ j → (D.edgeLabel i j ≠ 1 ↔ |(j : ℤ) - (i : ℤ)| = 1) := by rfl

/-- Local simple-chain condition at vertex `k : Fin n` (`n ≥ 2`) over a ring `K`:
- at left endpoint `k = 0`: `(d_0 m_{0,1} - 1) (d_0 + 1) = 0`;
- at right endpoint `k = n - 1`: `(d_{n-1} m_{n-1,n-2} - 1) (d_{n-1} + 1) = 0`;
- at interior vertices `0 < k < n - 1`:
  `(d_k + 1 = 0 ∧ m_{k,k-1} m_{k,k+1} - 1 = 0) ∨ (d_k m_{k,k-1} = 1 ∧ d_k m_{k,k+1} = 1)`. -/
def SimpleChainVertexCond {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) (k : Fin n) : Prop :=
  if hk0 : k.val = 0 then
    ((D.vertexLabel k : K) * (D.edgeLabel k ⟨1, by omega⟩ : K) - 1) *
      ((D.vertexLabel k : K) + 1) = 0
  else if hkn : k.val = n - 1 then
    ((D.vertexLabel k : K) * (D.edgeLabel k ⟨n - 2, by omega⟩ : K) - 1) *
      ((D.vertexLabel k : K) + 1) = 0
  else
    ((D.vertexLabel k : K) + 1 = 0 ∧
      (D.edgeLabel k ⟨k.val - 1, by omega⟩ : K) *
        (D.edgeLabel k ⟨k.val + 1, by omega⟩ : K) - 1 = 0) ∨
    ((D.vertexLabel k : K) * (D.edgeLabel k ⟨k.val - 1, by omega⟩ : K) = 1 ∧
      (D.vertexLabel k : K) * (D.edgeLabel k ⟨k.val + 1, by omega⟩ : K) = 1)

/-- Heckenberger's simple chain predicate for `n ≥ 2`: `D` is a labelled chain satisfying
`SimpleChainVertexCond` at every vertex `k : Fin n`. -/
def IsSimpleChain {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : Prop :=
  D.IsLabelledChain ∧ ∀ k : Fin n, SimpleChainVertexCond hn D k

@[simp]
theorem simpleChainVertexCond_of_zero {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) {k : Fin n} (hk : k.val = 0) :
    SimpleChainVertexCond hn D k ↔
      ((D.vertexLabel k : K) * (D.edgeLabel k ⟨1, by omega⟩ : K) - 1) *
        ((D.vertexLabel k : K) + 1) = 0 := by
  simp only [SimpleChainVertexCond, hk, ↓reduceDIte]

@[simp]
theorem simpleChainVertexCond_of_last {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) {k : Fin n} (hk : k.val = n - 1) :
    SimpleChainVertexCond hn D k ↔
      ((D.vertexLabel k : K) * (D.edgeLabel k ⟨n - 2, by omega⟩ : K) - 1) *
        ((D.vertexLabel k : K) + 1) = 0 := by
  have hn1 : n - 1 ≠ 0 := by omega
  simp only [SimpleChainVertexCond, hk, hn1, ↓reduceDIte]

theorem simpleChainVertexCond_of_interior {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) {k : Fin n} (hk0 : k.val ≠ 0) (hkn : k.val ≠ n - 1) :
    SimpleChainVertexCond hn D k ↔
      ((D.vertexLabel k : K) + 1 = 0 ∧
        (D.edgeLabel k ⟨k.val - 1, by omega⟩ : K) *
          (D.edgeLabel k ⟨k.val + 1, by omega⟩ : K) - 1 = 0) ∨
      ((D.vertexLabel k : K) * (D.edgeLabel k ⟨k.val - 1, by omega⟩ : K) = 1 ∧
        (D.vertexLabel k : K) * (D.edgeLabel k ⟨k.val + 1, by omega⟩ : K) = 1) := by
  simp only [SimpleChainVertexCond, hk0, hkn, ↓reduceDIte]

@[simp]
theorem isSimpleChain_iff {K : Type*} [CommRing K] {n : ℕ} {hn : 2 ≤ n}
    {D : GeneralizedDynkinDiagram (Fin n) Kˣ} :
    IsSimpleChain hn D ↔ D.IsLabelledChain ∧ ∀ k : Fin n, SimpleChainVertexCond hn D k := by
  rfl

/-- Explicit construction of Heckenberger's simple chain `C_{n, q, S}` (`n ≥ 1`, `q : Kˣ`,
`S : Finset (Fin n)`) on `Fin n`:
- For `n = 1`: vertex `0` has label `-1` if `0 ∈ S` and `q` if `0 ∉ S`.
- For `n ≥ 2`: letting `ε_k = q` if `k ∈ S` else `q⁻¹`, consecutive edge `(k, k + 1)` carries
  `ε_{k+1}`, vertex `n - 1` carries `-1` if `n - 1 ∈ S` else `q`, and each vertex `k < n - 1`
  carries `-1` if `ε_k ≠ ε_{k+1}` (or `q = -1`) and `ε_{k+1}⁻¹` otherwise. -/
noncomputable def simpleChainGDD {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin n)) : GeneralizedDynkinDiagram (Fin n) Kˣ where
  vertexLabel k := by
    classical
    exact if hk : k.val + 1 < n then
      let εk : Kˣ := if k ∈ S then q else q⁻¹
      let εnext : Kˣ := if (⟨k.val + 1, hk⟩ : Fin n) ∈ S then q else q⁻¹
      if εk = εnext then εnext⁻¹ else -1
    else
      if k ∈ S then -1 else q
  edgeLabel i j := by
    classical
    exact if h1 : j.val = i.val + 1 then
      if j ∈ S then q else q⁻¹
    else if h2 : i.val = j.val + 1 then
      if i ∈ S then q else q⁻¹
    else 1
  edgeLabel_self i := by
    classical
    split_ifs <;> first | rfl | omega
  edgeLabel_symm i j := by
    classical
    split_ifs <;> first | rfl | omega

@[simp]
theorem simpleChainGDD_edgeLabel_succ {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin n)) {i j : Fin n} (h : j.val = i.val + 1) :
    (simpleChainGDD n q S).edgeLabel i j = if j ∈ S then q else q⁻¹ := by
  classical simp [simpleChainGDD, h]

@[simp]
theorem simpleChainGDD_edgeLabel_of_not_adj {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin n)) {i j : Fin n} (h1 : j.val ≠ i.val + 1) (h2 : i.val ≠ j.val + 1) :
    (simpleChainGDD n q S).edgeLabel i j = 1 := by
  classical simp [simpleChainGDD, h1, h2]

@[simp]
theorem simpleChainGDD_vertexLabel_of_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin n)) {k : Fin n} (hk : k.val + 1 < n) :
    (simpleChainGDD n q S).vertexLabel k = by
      classical
      exact
        let εk : Kˣ := if k ∈ S then q else q⁻¹
        let εnext : Kˣ := if (⟨k.val + 1, hk⟩ : Fin n) ∈ S then q else q⁻¹
        if εk = εnext then εnext⁻¹ else -1 := by
  classical simp [simpleChainGDD, hk]

@[simp]
theorem simpleChainGDD_vertexLabel_of_not_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin n)) {k : Fin n} (hk : ¬ k.val + 1 < n) :
    (simpleChainGDD n q S).vertexLabel k = if k ∈ S then -1 else q := by
  classical simp [simpleChainGDD, hk]

private lemma int_abs_sub_eq_one_iff (a b : ℕ) :
    |(a : ℤ) - (b : ℤ)| = 1 ↔ a = b + 1 ∨ b = a + 1 := by
  rcases abs_cases ((a : ℤ) - (b : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Whenever `q ≠ 1`, `simpleChainGDD n q S` (`n ≥ 2`) satisfies Heckenberger's simple chain
conditions (`IsSimpleChain`). -/
theorem isSimpleChain_simpleChainGDD {K : Type*} [CommRing K] {n : ℕ}
    (hn : 2 ≤ n) {q : Kˣ} (hq : q ≠ 1) (S : Finset (Fin n)) :
    IsSimpleChain hn (simpleChainGDD n q S) := by
  have hqinv : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · classical
    change (simpleChainGDD n q S).edgeLabel i j ≠ 1 ↔ |(j.val : ℤ) - (i.val : ℤ)| = 1
    rw [int_abs_sub_eq_one_iff]
    by_cases h1 : j.val = i.val + 1
    · rw [simpleChainGDD_edgeLabel_succ q S h1]
      simp only [h1, true_or, iff_true]
      split_ifs <;> assumption
    · by_cases h2 : i.val = j.val + 1
      · rw [(simpleChainGDD n q S).edgeLabel_symm, simpleChainGDD_edgeLabel_succ q S h2]
        simp only [h2, or_true, iff_true]
        split_ifs <;> assumption
      · simp [simpleChainGDD, h1, h2]
  · classical
    have hk_bound : k.val < n := k.isLt
    unfold SimpleChainVertexCond
    split_ifs with hk0 hkn
    · have hk_lt : k.val + 1 < n := by omega
      have hsucc : (⟨1, by omega⟩ : Fin n).val = k.val + 1 := by dsimp; omega
      have hedge := simpleChainGDD_edgeLabel_succ q S hsucc
      have hfin1 : (⟨k.val + 1, hk_lt⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; dsimp; omega
      rw [hedge]
      simp only [simpleChainGDD, hk_lt, ↓reduceDIte, hfin1]
      set ε0 : Kˣ := if k ∈ S then q else q⁻¹
      set ε1 : Kˣ := if (⟨1, by omega⟩ : Fin n) ∈ S then q else q⁻¹
      by_cases heq : ε0 = ε1 <;> simp [heq]
    · have hk_nlt : ¬ k.val + 1 < n := by omega
      have hprev : k.val = (⟨n - 2, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      have hedge : (simpleChainGDD n q S).edgeLabel k ⟨n - 2, by omega⟩ =
          if k ∈ S then q else q⁻¹ := by
        rw [(simpleChainGDD n q S).edgeLabel_symm]
        exact simpleChainGDD_edgeLabel_succ q S hprev
      rw [hedge]
      simp only [simpleChainGDD, hk_nlt, ↓reduceDIte]
      by_cases hmem : k ∈ S <;> simp [hmem]
    · have hk_lt : k.val + 1 < n := by omega
      have hprev : k.val = (⟨k.val - 1, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      have hnext : (⟨k.val + 1, by omega⟩ : Fin n).val = k.val + 1 := rfl
      have hedge_prev : (simpleChainGDD n q S).edgeLabel k ⟨k.val - 1, by omega⟩ =
          if k ∈ S then q else q⁻¹ := by
        rw [(simpleChainGDD n q S).edgeLabel_symm]
        exact simpleChainGDD_edgeLabel_succ q S hprev
      have hedge_next : (simpleChainGDD n q S).edgeLabel k ⟨k.val + 1, by omega⟩ =
          if (⟨k.val + 1, by omega⟩ : Fin n) ∈ S then q else q⁻¹ :=
        simpleChainGDD_edgeLabel_succ q S hnext
      rw [hedge_prev, hedge_next]
      simp only [simpleChainGDD, hk_lt, ↓reduceDIte]
      set εk : Kˣ := if k ∈ S then q else q⁻¹
      set εn : Kˣ := if (⟨k.val + 1, by omega⟩ : Fin n) ∈ S then q else q⁻¹
      by_cases heq : εk = εn
      · right
        simp [heq]
      · left
        have hprod : εk * εn = 1 := by
          dsimp [εk, εn] at heq ⊢
          split_ifs at heq ⊢ with h1 h2
          · exact absurd rfl heq
          · exact mul_inv_cancel q
          · exact inv_mul_cancel q
          · exact absurd rfl heq
        have hprodK : (εk : K) * (εn : K) = 1 := by simpa using congrArg Units.val hprod
        simp [heq, hprodK]

/-- Non-vacuity and sharpness witness on `Fin 2` over `ℚ`: `mkFin2 (-1) (-1) (-1)` is connected and
a simple chain, whereas `mkFin2 (-1) 1 (-1)` is neither connected nor a labelled chain. -/
theorem exists_connected_and_disconnected_fin2 :
    (mkFin2 (-1 : ℚˣ) (-1) (-1)).IsConnected ∧
      IsSimpleChain (by decide : 2 ≤ 2) (simpleChainGDD 2 (-1 : ℚˣ) Finset.univ) ∧
      ¬ (mkFin2 (-1 : ℚˣ) 1 (-1)).IsConnected := by
  refine ⟨?_, isSimpleChain_simpleChainGDD (by decide) ?_ Finset.univ, ?_⟩
  · rw [isConnected_mkFin2_iff]
    intro h
    have hval : ((-1 : ℚˣ) : ℚ) = 1 := congrArg Units.val h
    norm_num at hval
  · intro h
    have hval : ((-1 : ℚˣ) : ℚ) = 1 := congrArg Units.val h
    norm_num at hval
  · rw [isConnected_mkFin2_iff]
    exact not_not.mpr rfl

end SimpleChains

end GeneralizedDynkinDiagram

end NicholsAlgebra
