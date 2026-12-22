module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Algebra.TrivSqZeroExt.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# Directed and Undirected Zero-Divisor Graphs, Koh's Theorem, and Han's Unit-Action Theorem

This module develops the foundational theory of two-sided zero-divisors, Redmond's directed and
inclusive undirected zero-divisor graphs over arbitrary (possibly non-commutative) monoids with
zero and associative rings, true-twin bidirectional clique automorphism embeddings on general
digraphs, Koh's finiteness theorem, and Han's unit-action completeness theorem:

1. **Two-sided zero-divisors, nonzero nonunits, and regular unit actions**:
   `PaperLib.Ring.twoSidedZeroDivisors` ($Z_{\mathrm{ts}}(S)$),
   `PaperLib.Ring.nonZeroTwoSidedZeroDivisors` ($Z_{\mathrm{ts}}^*(S)$), and
   `PaperLib.Ring.nonZeroNonunits` ($X(S)$) on any `[MonoidWithZero S]`; coincidence with
   `Ring.zeroDivisors` and `Ring.nonZeroZeroDivisors` in the commutative setting; unit exclusion
   and inclusion $Z_{\mathrm{ts}}^*(S) \subseteq X(S)$; the canonical left regular action
   `MulAction Sˣ (PaperLib.Ring.nonZeroNonunits S)` via $(g, x) \mapsto g x$; and the right regular
   pretransitivity predicate `PaperLib.Ring.IsRightRegularPretransitive S` via
   $(g, x) \mapsto x g^{-1}$.
2. **Directed and undirected zero-divisor graphs (Redmond 2002)**:
   `PaperLib.Digraph.zeroDivisorDigraph S` ($\Gamma(S)$) on
   `PaperLib.Ring.nonZeroTwoSidedZeroDivisors S` with arcs `u ≠ v ∧ u.1 * v.1 = 0`, its
   looplessness, functoriality under `MulEquiv` and `RingEquiv`
   (`PaperLib.MulEquiv.zeroDivisorDigraphIso`, `PaperLib.RingEquiv.zeroDivisorDigraphIso`), its
   inclusive underlying simple graph `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S`
   ($\Gamma^{\mathrm{un}}(S)$), induced subdigraph compatibility
   `PaperLib.Digraph.toSimpleGraphInclusive_induce_zeroDivisorDigraph`, and the canonical
   commutative bridge `PaperLib.SimpleGraph.twoSidedZeroDivisorGraphCommIso`.
3. **Automorphism descent and true-twin bidirectional clique embeddings**:
   the injective group homomorphism `PaperLib.Digraph.autToSimpleGraphInclusiveHom` from `D.Iso D`
   into `D.toSimpleGraphInclusive.Aut`, and the injective group homomorphism
   `PaperLib.Digraph.twinCliquePermHom` embedding `Equiv.Perm T` into `D.Iso D` whenever
   $T \subseteq V$ is a bidirectional clique with uniform loop behavior and external true-twin
   symmetry (together with its loopless specialization
   `PaperLib.Digraph.twinCliquePermHomOfIsLoopless`).
4. **Koh's finiteness theorem (1967)**:
   `PaperLib.Ring.finite_of_finite_nonZeroTwoSidedZeroDivisors` and its subtype form
   `PaperLib.Ring.finite_of_nonempty_finite_nonZeroTwoSidedZeroDivisors`, proving that any
   associative ring $S$ with $Z_{\mathrm{ts}}^*(S)$ nonempty and finite is itself finite.
5. **Han's unit-action completeness theorem (2008) and square-zero benchmark witness**:
   `PaperLib.Ring.sq_eq_zero_of_isPretransitive_nonZeroNonunits`,
   `PaperLib.Digraph.isCompleteOn_zeroDivisorDigraph_of_isPretransitive_left`, and
   `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph_eq_top_of_isPretransitive_left` (plus
   right-regular duals under `PaperLib.Ring.IsRightRegularPretransitive S`), together with a
   non-vacuous `2`-vertex witness on `TrivSqZeroExt (ZMod 3) (ZMod 3)`.

## Main definitions

* `PaperLib.Ring.twoSidedZeroDivisors`, `PaperLib.Ring.nonZeroTwoSidedZeroDivisors`,
  `PaperLib.Ring.nonZeroNonunits`, `PaperLib.Ring.instMulActionUnitsNonZeroNonunits`,
  `PaperLib.Ring.IsRightRegularPretransitive`.
* `PaperLib.Digraph.zeroDivisorDigraph`, `PaperLib.MulEquiv.zeroDivisorDigraphIso`,
  `PaperLib.RingEquiv.zeroDivisorDigraphIso`, `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph`,
  `PaperLib.SimpleGraph.twoSidedZeroDivisorGraphCommIso`.
* `PaperLib.Digraph.autToSimpleGraphInclusiveHom`, `PaperLib.Digraph.twinCliquePermHom`,
  `PaperLib.Digraph.twinCliquePermHomOfIsLoopless`.

## Main results

* `PaperLib.Digraph.toSimpleGraphInclusive_induce_zeroDivisorDigraph`,
  `PaperLib.Digraph.autToSimpleGraphInclusiveHom_injective`,
  `PaperLib.Digraph.twinCliquePermHom_injective`,
  `PaperLib.Digraph.twinCliquePermHomOfIsLoopless_injective`.
* `PaperLib.Ring.finite_of_finite_nonZeroTwoSidedZeroDivisors`,
  `PaperLib.Ring.finite_of_nonempty_finite_nonZeroTwoSidedZeroDivisors`.
* `PaperLib.Ring.sq_eq_zero_of_isPretransitive_nonZeroNonunits`,
  `PaperLib.Ring.mul_eq_zero_of_isPretransitive_nonZeroNonunits`,
  `PaperLib.Digraph.isCompleteOn_zeroDivisorDigraph_of_isPretransitive_left`,
  `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph_eq_top_of_isPretransitive_left`,
  `PaperLib.Ring.sq_eq_zero_of_isRightRegularPretransitive`,
  `PaperLib.Digraph.isCompleteOn_zeroDivisorDigraph_of_isRightRegularPretransitive`,
  `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph_eq_top_of_isRightRegularPretransitive`,
  `PaperLib.TrivSqZeroExt.isPretransitive_units_nonZeroNonunits_zmod_three`,
  `PaperLib.TrivSqZeroExt.natCard_nonZeroTwoSidedZeroDivisors_zmod_three`.

## References

* I. Beck, *Coloring of commutative rings*, J. Algebra 116 (1988), 208–226.
* D. F. Anderson and P. S. Livingston, *The zero-divisor graph of a commutative ring*, J. Algebra
  217 (1999), 434–447.
* S. P. Redmond, *The zero-divisor graph of a non-commutative ring*, Internat. J. Commutative
  Rings 1 (2002), no. 4, 203–211.
* K. Koh, *On "Properties of rings with a finite number of zero-divisors"*, Math. Ann. 171 (1967),
  79–80.
* J. Han, *The zero-divisor graph under group actions in a noncommutative ring*, J. Korean Math.
  Soc. 45 (2008), no. 6, 1647–1659.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999.
* WonTae Hwang, Ei Thu Thu Kyaw, *Non-Jordaness of the automorphism group of the zero-divisor
  graph of a matrix ring over number rings*, arXiv:2403.08349 (2024) (source licensed under CC
  BY 4.0).
-/

public section

/-! ### 1. Two-Sided Zero-Divisors, Nonzero Nonunits, and Regular Unit Actions -/

namespace PaperLib.Ring

section MonoidWithZero

variable {S : Type*} [MonoidWithZero S]

variable (S) in
/-- The set $Z_{\mathrm{ts}}(S)$ of two-sided zero-divisors (elements that are either left or right
zero-divisors) of a monoid with zero $S$. -/
def twoSidedZeroDivisors : Set S :=
  {x : S | (∃ y ≠ 0, x * y = 0) ∨ (∃ y ≠ 0, y * x = 0)}

variable (S) in
/-- Definitional unfolding of `PaperLib.Ring.twoSidedZeroDivisors`. -/
theorem twoSidedZeroDivisors_def :
    twoSidedZeroDivisors S = {x : S | (∃ y ≠ 0, x * y = 0) ∨ (∃ y ≠ 0, y * x = 0)} := by
  rfl

@[grind =]
theorem mem_twoSidedZeroDivisors_iff {x : S} :
    x ∈ twoSidedZeroDivisors S ↔ (∃ y ≠ 0, x * y = 0) ∨ (∃ y ≠ 0, y * x = 0) := by
  rfl

variable (S) in
/-- The set $Z_{\mathrm{ts}}^*(S)$ of nonzero two-sided zero-divisors of a monoid with zero $S$. -/
def nonZeroTwoSidedZeroDivisors : Set S :=
  {x : S | x ≠ 0 ∧ ((∃ y ≠ 0, x * y = 0) ∨ (∃ y ≠ 0, y * x = 0))}

variable (S) in
/-- Definitional unfolding of `PaperLib.Ring.nonZeroTwoSidedZeroDivisors`. -/
theorem nonZeroTwoSidedZeroDivisors_def :
    nonZeroTwoSidedZeroDivisors S =
      {x : S | x ≠ 0 ∧ ((∃ y ≠ 0, x * y = 0) ∨ (∃ y ≠ 0, y * x = 0))} := by
  rfl

@[grind =]
theorem mem_nonZeroTwoSidedZeroDivisors_iff {x : S} :
    x ∈ nonZeroTwoSidedZeroDivisors S ↔
      x ≠ 0 ∧ ((∃ y ≠ 0, x * y = 0) ∨ (∃ y ≠ 0, y * x = 0)) := by
  rfl

/-- An element belongs to `PaperLib.Ring.nonZeroTwoSidedZeroDivisors S` if and only if it is nonzero
and belongs to `PaperLib.Ring.twoSidedZeroDivisors S`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors {x : S} :
    x ∈ nonZeroTwoSidedZeroDivisors S ↔ x ≠ 0 ∧ x ∈ twoSidedZeroDivisors S := by
  rfl

/-- Every nonzero two-sided zero-divisor is a two-sided zero-divisor. -/
theorem nonZeroTwoSidedZeroDivisors_subset_twoSidedZeroDivisors :
    nonZeroTwoSidedZeroDivisors S ⊆ twoSidedZeroDivisors S :=
  fun _ h ↦ h.2

/-- The set `PaperLib.Ring.nonZeroTwoSidedZeroDivisors S` equals
`PaperLib.Ring.twoSidedZeroDivisors S \ {0}`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_diff_zero :
    nonZeroTwoSidedZeroDivisors S = twoSidedZeroDivisors S \ {0} := by
  ext x; simp [mem_nonZeroTwoSidedZeroDivisors_iff, mem_twoSidedZeroDivisors_iff, and_comm]

/-- Zero lies in `PaperLib.Ring.twoSidedZeroDivisors S` if and only if $S$ is nontrivial. -/
theorem zero_mem_twoSidedZeroDivisors_iff :
    (0 : S) ∈ twoSidedZeroDivisors S ↔ Nontrivial S := by
  rw [mem_twoSidedZeroDivisors_iff, nontrivial_iff_exists_ne (0 : S)]; simp

/-- In a nontrivial monoid with zero $S$, $0 \in Z_{\mathrm{ts}}(S)$. -/
theorem zero_mem_twoSidedZeroDivisors [Nontrivial S] :
    (0 : S) ∈ twoSidedZeroDivisors S :=
  zero_mem_twoSidedZeroDivisors_iff.mpr ‹_›

/-- In a nontrivial monoid with zero $S$, $Z_{\mathrm{ts}}(S) = \{0\} \cup Z_{\mathrm{ts}}^*(S)$. -/
theorem twoSidedZeroDivisors_eq_insert_zero [Nontrivial S] :
    twoSidedZeroDivisors S = insert (0 : S) (nonZeroTwoSidedZeroDivisors S) := by
  ext x
  simp only [Set.mem_insert_iff, mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors]
  by_cases hx : x = 0
  · subst hx; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ zero_mem_twoSidedZeroDivisors⟩
  · exact ⟨fun h ↦ Or.inr ⟨hx, h⟩, fun h ↦ (h.resolve_left hx).2⟩

/-- In a subsingleton monoid with zero $S$, `PaperLib.Ring.twoSidedZeroDivisors S = ∅`. -/
@[simp]
theorem twoSidedZeroDivisors_of_subsingleton [Subsingleton S] :
    twoSidedZeroDivisors S = ∅ := by
  ext x; simp [mem_twoSidedZeroDivisors_iff, Subsingleton.elim _ (0 : S)]

/-- No two-sided zero-divisor of $S$ is a multiplicative unit. -/
theorem not_isUnit_of_mem_twoSidedZeroDivisors {x : S}
    (hx : x ∈ twoSidedZeroDivisors S) : ¬ IsUnit x := by
  intro hu
  rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, hyx⟩
  · exact hy (hu.mul_right_eq_zero.mp hxy)
  · exact hy (hu.mul_left_eq_zero.mp hyx)

variable (S) in
/-- The set $X(S) = \{x \in S \mid x \neq 0 \wedge \neg \mathrm{IsUnit}(x)\}$ of nonzero nonunits
of a monoid with zero $S$. -/
def nonZeroNonunits : Set S :=
  {x : S | x ≠ 0 ∧ ¬ IsUnit x}

variable (S) in
/-- Definitional unfolding of `PaperLib.Ring.nonZeroNonunits`. -/
theorem nonZeroNonunits_def : nonZeroNonunits S = {x : S | x ≠ 0 ∧ ¬ IsUnit x} := by rfl

@[simp, grind =]
theorem mem_nonZeroNonunits_iff {x : S} : x ∈ nonZeroNonunits S ↔ x ≠ 0 ∧ ¬ IsUnit x := by
  rfl

/-- Every nonzero two-sided zero-divisor of $S$ is a nonzero nonunit:
$Z_{\mathrm{ts}}^*(S) \subseteq X(S)$. -/
theorem nonZeroTwoSidedZeroDivisors_subset_nonZeroNonunits :
    nonZeroTwoSidedZeroDivisors S ⊆ nonZeroNonunits S :=
  fun _ ⟨hne, hzd⟩ ↦ ⟨hne, not_isUnit_of_mem_twoSidedZeroDivisors hzd⟩

/-- Left multiplication by a unit preserves `PaperLib.Ring.nonZeroNonunits S`. -/
theorem unit_mul_mem_nonZeroNonunits (g : Sˣ) {x : S} (hx : x ∈ nonZeroNonunits S) :
    (g : S) * x ∈ nonZeroNonunits S :=
  ⟨fun h0 ↦ hx.1 (g.isUnit.mul_right_eq_zero.mp h0),
    fun hu ↦ hx.2 (by simpa [mul_assoc] using g⁻¹.isUnit.mul hu)⟩

/-- Right multiplication by the inverse of a unit preserves `PaperLib.Ring.nonZeroNonunits S`. -/
theorem mul_inv_unit_mem_nonZeroNonunits (g : Sˣ) {x : S} (hx : x ∈ nonZeroNonunits S) :
    x * (g⁻¹ : Sˣ) ∈ nonZeroNonunits S :=
  ⟨fun h0 ↦ hx.1 (g⁻¹.isUnit.mul_left_eq_zero.mp h0),
    fun hu ↦ hx.2 (by simpa [mul_assoc] using hu.mul g.isUnit)⟩

/-- Canonical left regular action of $S^\times$ on `PaperLib.Ring.nonZeroNonunits S` via
$(g, x) \mapsto g x$. -/
instance instMulActionUnitsNonZeroNonunits : MulAction Sˣ (nonZeroNonunits S) where
  smul g x := ⟨(g : S) * x.val, unit_mul_mem_nonZeroNonunits g x.property⟩
  one_smul x := Subtype.ext (by change ((1 : Sˣ) : S) * x.val = x.val; rw [Units.val_one, one_mul])
  mul_smul g h x := Subtype.ext (by
    change ((g * h : Sˣ) : S) * x.val = (g : S) * ((h : S) * x.val)
    rw [Units.val_mul, mul_assoc])

@[simp, grind =]
theorem units_smul_nonZeroNonunits_coe (g : Sˣ) (x : nonZeroNonunits S) :
    ((g • x : nonZeroNonunits S) : S) = (g : S) * x.val := by rfl

variable (S) in
/-- Pretransitivity of the right regular action $(g, x) \mapsto x g^{-1}$ of $S^\times$ on
`PaperLib.Ring.nonZeroNonunits S`. -/
def IsRightRegularPretransitive : Prop :=
  ∀ x y : nonZeroNonunits S, ∃ g : Sˣ, x.val * (g⁻¹ : Sˣ) = y.val

variable (S) in
/-- Definitional unfolding of `PaperLib.Ring.IsRightRegularPretransitive`. -/
theorem isRightRegularPretransitive_def :
    IsRightRegularPretransitive S =
      ∀ x y : nonZeroNonunits S, ∃ g : Sˣ, x.val * (g⁻¹ : Sˣ) = y.val := by rfl

@[grind =]
theorem isRightRegularPretransitive_iff :
    IsRightRegularPretransitive S ↔
      ∀ x y : nonZeroNonunits S, ∃ g : Sˣ, x.val * (g⁻¹ : Sˣ) = y.val := by rfl

end MonoidWithZero

section CommMonoidWithZero
variable {R : Type*} [CommMonoidWithZero R]

/-- On a commutative monoid with zero $R$, `PaperLib.Ring.twoSidedZeroDivisors R` coincides with
`Ring.zeroDivisors R`. -/
theorem twoSidedZeroDivisors_eq_zeroDivisors :
    twoSidedZeroDivisors R = _root_.Ring.zeroDivisors R := by
  ext x; simp only [mem_twoSidedZeroDivisors_iff, _root_.Ring.mem_zeroDivisors_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, mul_comm y x ▸ hyx⟩, Or.inl⟩

/-- On a commutative monoid with zero $R$, `PaperLib.Ring.nonZeroTwoSidedZeroDivisors R` coincides
with `Ring.nonZeroZeroDivisors R`. -/
theorem nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors :
    nonZeroTwoSidedZeroDivisors R = _root_.Ring.nonZeroZeroDivisors R := by
  rw [nonZeroTwoSidedZeroDivisors_eq_diff_zero, _root_.Ring.nonZeroZeroDivisors_eq_diff_zero,
    twoSidedZeroDivisors_eq_zeroDivisors]

end CommMonoidWithZero
end PaperLib.Ring

/-! ### 2. Directed and Undirected Zero-Divisor Graphs (Redmond 2002) -/

namespace PaperLib.Digraph

/-- Redmond's directed zero-divisor graph $\Gamma(S)$ on
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors S`, with an arc $u \to v$ if and only if $u \neq v$ and
$u v = 0$. -/
def zeroDivisorDigraph (S : Type*) [MonoidWithZero S] :
    _root_.Digraph (PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) where
  Adj u v := u ≠ v ∧ u.val * v.val = 0

/-- Definitional characterization of adjacency in `PaperLib.Digraph.zeroDivisorDigraph`. -/
theorem zeroDivisorDigraph_def (S : Type*) [MonoidWithZero S]
    (u v : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) :
    (zeroDivisorDigraph S).Adj u v = (u ≠ v ∧ u.val * v.val = 0) := by rfl

@[simp, grind =]
theorem zeroDivisorDigraph_adj {S : Type*} [MonoidWithZero S]
    {u v : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S} :
    (zeroDivisorDigraph S).Adj u v ↔ u ≠ v ∧ u.val * v.val = 0 := by rfl

/-- Adjacency in `PaperLib.Digraph.zeroDivisorDigraph S` in terms of underlying elements of $S$. -/
theorem zeroDivisorDigraph_adj_iff_val_ne {S : Type*} [MonoidWithZero S]
    {u v : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S} :
    (zeroDivisorDigraph S).Adj u v ↔ u.val ≠ v.val ∧ u.val * v.val = 0 := by
  rw [zeroDivisorDigraph_adj, ne_eq, Subtype.ext_iff]

/-- The directed zero-divisor graph $\Gamma(S)$ is loopless. -/
theorem isLoopless_zeroDivisorDigraph (S : Type*) [MonoidWithZero S] :
    (zeroDivisorDigraph S).IsLoopless := fun _ ⟨hne, _⟩ ↦ hne rfl

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

/-- The underlying undirected zero-divisor graph $\Gamma^{\mathrm{un}}(S)$ on
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors S`, defined as
`(PaperLib.Digraph.zeroDivisorDigraph S).toSimpleGraphInclusive`. -/
@[expose] def twoSidedZeroDivisorGraph (S : Type*) [MonoidWithZero S] :
    _root_.SimpleGraph (PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) :=
  (PaperLib.Digraph.zeroDivisorDigraph S).toSimpleGraphInclusive

/-- Definitional unfolding of `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph`. -/
theorem twoSidedZeroDivisorGraph_def (S : Type*) [MonoidWithZero S] :
    twoSidedZeroDivisorGraph S =
      (PaperLib.Digraph.zeroDivisorDigraph S).toSimpleGraphInclusive := by rfl

@[simp, grind =]
theorem twoSidedZeroDivisorGraph_adj {S : Type*} [MonoidWithZero S]
    {u v : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S} :
    (twoSidedZeroDivisorGraph S).Adj u v ↔ u ≠ v ∧ (u.val * v.val = 0 ∨ v.val * u.val = 0) := by
  simp only [twoSidedZeroDivisorGraph_def, _root_.Digraph.toSimpleGraphInclusive,
    _root_.SimpleGraph.fromRel_adj, PaperLib.Digraph.zeroDivisorDigraph_adj, ne_eq]
  tauto

/-- On a commutative monoid with zero $S$, `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S` is
canonically isomorphic to `SimpleGraph.zeroDivisorGraph S`. -/
def twoSidedZeroDivisorGraphCommIso {S : Type*} [CommMonoidWithZero S] :
    twoSidedZeroDivisorGraph S ≃g _root_.SimpleGraph.zeroDivisorGraph S where
  toFun x := ⟨x.val,
    (Set.ext_iff.mp PaperLib.Ring.nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors x.val).mp
        x.property⟩
  invFun y := ⟨y.val,
    (Set.ext_iff.mp PaperLib.Ring.nonZeroTwoSidedZeroDivisors_eq_nonZeroZeroDivisors y.val).mpr
        y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    change (_root_.SimpleGraph.zeroDivisorGraph S).Adj ⟨u.val, _⟩ ⟨v.val, _⟩ ↔
      (twoSidedZeroDivisorGraph S).Adj u v
    simp only [_root_.SimpleGraph.zeroDivisorGraph_adj, twoSidedZeroDivisorGraph_adj, ne_eq,
      Subtype.ext_iff, mul_comm v.val u.val, or_self]

@[simp]
theorem twoSidedZeroDivisorGraphCommIso_apply_coe {S : Type*} [CommMonoidWithZero S]
    (x : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) :
    (twoSidedZeroDivisorGraphCommIso x).val = x.val := by
  rfl

@[simp]
theorem twoSidedZeroDivisorGraphCommIso_symm_apply_coe {S : Type*} [CommMonoidWithZero S]
    (y : _root_.Ring.nonZeroZeroDivisors S) :
    (twoSidedZeroDivisorGraphCommIso.symm y).val = y.val := by
  rfl

end PaperLib.SimpleGraph

namespace PaperLib.Digraph

/-- For every subset $U \subseteq Z_{\mathrm{ts}}^*(S)$, the inclusive underlying simple graph of
`(PaperLib.Digraph.zeroDivisorDigraph S).induce U` agrees with
`(PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S).induce U`. -/
theorem toSimpleGraphInclusive_induce_zeroDivisorDigraph {S : Type*} [MonoidWithZero S]
    (U : Set (PaperLib.Ring.nonZeroTwoSidedZeroDivisors S)) :
    ((zeroDivisorDigraph S).induce U).toSimpleGraphInclusive =
      (PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S).induce U := by
  ext u v
  simp only [_root_.Digraph.toSimpleGraphInclusive, _root_.SimpleGraph.fromRel_adj,
    _root_.Digraph.induce_adj, zeroDivisorDigraph_adj, _root_.SimpleGraph.induce_adj,
    PaperLib.SimpleGraph.twoSidedZeroDivisorGraph_adj, ne_eq, Subtype.ext_iff]
  tauto

end PaperLib.Digraph

namespace PaperLib.MulEquiv

section MonoidWithZero

variable {S T : Type*} [MonoidWithZero S] [MonoidWithZero T]

private lemma map_eq_zero_iff_of_monoidWithZero (e : S ≃* T) {x : S} : e x = 0 ↔ x = 0 := by
  have h0 : e 0 = 0 := by
    rw [← zero_mul (e.symm 0), map_mul, e.apply_symm_apply, mul_zero]
  rw [← h0, e.injective.eq_iff]

/-- A multiplicative equivalence between monoids with zero preserves and reflects membership in
`PaperLib.Ring.twoSidedZeroDivisors`. -/
theorem mem_twoSidedZeroDivisors_iff (e : S ≃* T) {x : S} :
    e x ∈ PaperLib.Ring.twoSidedZeroDivisors T ↔ x ∈ PaperLib.Ring.twoSidedZeroDivisors S := by
  simp only [PaperLib.Ring.mem_twoSidedZeroDivisors_iff, e.surjective.exists, ← map_mul, ne_eq,
    map_eq_zero_iff_of_monoidWithZero e]

/-- A multiplicative equivalence between monoids with zero preserves and reflects membership in
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_iff (e : S ≃* T) {x : S} :
    e x ∈ PaperLib.Ring.nonZeroTwoSidedZeroDivisors T ↔
      x ∈ PaperLib.Ring.nonZeroTwoSidedZeroDivisors S := by
  simp only [PaperLib.Ring.mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors,
    mem_twoSidedZeroDivisors_iff e, ne_eq, map_eq_zero_iff_of_monoidWithZero e]

/-- A multiplicative equivalence `e : S ≃* T` induces a digraph isomorphism between directed
zero-divisor graphs. -/
def zeroDivisorDigraphIso (e : S ≃* T) :
    (PaperLib.Digraph.zeroDivisorDigraph S).Iso (PaperLib.Digraph.zeroDivisorDigraph T) where
  toFun x := ⟨e x.val, (mem_nonZeroTwoSidedZeroDivisors_iff e).mpr x.property⟩
  invFun y := ⟨e.symm y.val, (mem_nonZeroTwoSidedZeroDivisors_iff e.symm).mpr y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' {u v} := by
    change (PaperLib.Digraph.zeroDivisorDigraph T).Adj ⟨e u.val, _⟩ ⟨e v.val, _⟩ ↔ _
    rw [PaperLib.Digraph.zeroDivisorDigraph_adj_iff_val_ne,
      PaperLib.Digraph.zeroDivisorDigraph_adj_iff_val_ne,
      ← map_mul, e.injective.ne_iff, map_eq_zero_iff_of_monoidWithZero e]

@[simp]
theorem zeroDivisorDigraphIso_apply (e : S ≃* T)
    (x : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) :
    zeroDivisorDigraphIso e x =
      ⟨e x.val, (mem_nonZeroTwoSidedZeroDivisors_iff e).mpr x.property⟩ := by rfl

@[simp]
theorem zeroDivisorDigraphIso_symm_apply (e : S ≃* T)
    (y : PaperLib.Ring.nonZeroTwoSidedZeroDivisors T) :
    (zeroDivisorDigraphIso e).symm y =
      ⟨e.symm y.val, (mem_nonZeroTwoSidedZeroDivisors_iff e.symm).mpr y.property⟩ := by rfl

/-- A multiplicative equivalence `e : S ≃* T` induces a simple-graph isomorphism between two-sided
undirected zero-divisor graphs. -/
def twoSidedZeroDivisorGraphIso (e : S ≃* T) :
    PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S ≃g
      PaperLib.SimpleGraph.twoSidedZeroDivisorGraph T where
  toEquiv := (zeroDivisorDigraphIso e).toEquiv
  map_rel_iff' {u v} := by
    change (PaperLib.SimpleGraph.twoSidedZeroDivisorGraph T).Adj
        (zeroDivisorDigraphIso e u) (zeroDivisorDigraphIso e v) ↔ _
    simp only [PaperLib.SimpleGraph.twoSidedZeroDivisorGraph_adj, zeroDivisorDigraphIso_apply,
      ne_eq, Subtype.ext_iff, e.injective.eq_iff, ← map_mul, map_eq_zero_iff_of_monoidWithZero e]

@[simp]
theorem twoSidedZeroDivisorGraphIso_apply (e : S ≃* T)
    (x : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) :
    twoSidedZeroDivisorGraphIso e x =
      ⟨e x.val, (mem_nonZeroTwoSidedZeroDivisors_iff e).mpr x.property⟩ := by rfl

@[simp]
theorem twoSidedZeroDivisorGraphIso_symm_apply (e : S ≃* T)
    (y : PaperLib.Ring.nonZeroTwoSidedZeroDivisors T) :
    (twoSidedZeroDivisorGraphIso e).symm y =
      ⟨e.symm y.val, (mem_nonZeroTwoSidedZeroDivisors_iff e.symm).mpr y.property⟩ := by rfl

end MonoidWithZero
end PaperLib.MulEquiv

namespace PaperLib.RingEquiv
variable {R S : Type*} [Semiring R] [Semiring S]

/-- A ring equivalence `e : R ≃+* S` between semirings induces a digraph isomorphism between
directed zero-divisor graphs. -/
def zeroDivisorDigraphIso (e : R ≃+* S) :
    (PaperLib.Digraph.zeroDivisorDigraph R).Iso (PaperLib.Digraph.zeroDivisorDigraph S) :=
  PaperLib.MulEquiv.zeroDivisorDigraphIso e.toMulEquiv

@[simp]
theorem zeroDivisorDigraphIso_apply (e : R ≃+* S)
    (x : PaperLib.Ring.nonZeroTwoSidedZeroDivisors R) :
    zeroDivisorDigraphIso e x =
      ⟨e x.val,
        (PaperLib.MulEquiv.mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.property⟩ :=
            by rfl

@[simp]
theorem zeroDivisorDigraphIso_symm_apply (e : R ≃+* S)
    (y : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) :
    (zeroDivisorDigraphIso e).symm y =
      ⟨e.symm y.val,
        (PaperLib.MulEquiv.mem_nonZeroTwoSidedZeroDivisors_iff
          e.symm.toMulEquiv).mpr y.property⟩ := by
  rfl

/-- A ring equivalence `e : R ≃+* S` between semirings induces a simple-graph isomorphism between
two-sided undirected zero-divisor graphs. -/
def twoSidedZeroDivisorGraphIso (e : R ≃+* S) :
    PaperLib.SimpleGraph.twoSidedZeroDivisorGraph R ≃g
      PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S :=
  PaperLib.MulEquiv.twoSidedZeroDivisorGraphIso e.toMulEquiv

@[simp]
theorem twoSidedZeroDivisorGraphIso_apply (e : R ≃+* S)
    (x : PaperLib.Ring.nonZeroTwoSidedZeroDivisors R) :
    twoSidedZeroDivisorGraphIso e x =
      ⟨e x.val,
        (PaperLib.MulEquiv.mem_nonZeroTwoSidedZeroDivisors_iff e.toMulEquiv).mpr x.property⟩ :=
            by rfl

@[simp]
theorem twoSidedZeroDivisorGraphIso_symm_apply (e : R ≃+* S)
    (y : PaperLib.Ring.nonZeroTwoSidedZeroDivisors S) :
    (twoSidedZeroDivisorGraphIso e).symm y =
      ⟨e.symm y.val,
        (PaperLib.MulEquiv.mem_nonZeroTwoSidedZeroDivisors_iff
          e.symm.toMulEquiv).mpr y.property⟩ := by
  rfl

end PaperLib.RingEquiv

/-! ### 3. Automorphism Descent and True-Twin Clique Embedding on General Digraphs -/

namespace PaperLib.Digraph

section TwinCliqueAut

variable {V : Type*}

/-- Canonical group homomorphism sending every digraph automorphism `φ : D.Iso D` to the induced
automorphism of its inclusive underlying simple graph `D.toSimpleGraphInclusive.Aut`. -/
def autToSimpleGraphInclusiveHom (D : _root_.Digraph V) :
    (D.Iso D) →* D.toSimpleGraphInclusive.Aut where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        change D.toSimpleGraphInclusive.Adj (φ u) (φ v) ↔ D.toSimpleGraphInclusive.Adj u v
        simp only [_root_.Digraph.toSimpleGraphInclusive, _root_.SimpleGraph.fromRel_adj, ne_eq,
          φ.injective.eq_iff, φ.map_rel_iff] }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional action of `PaperLib.Digraph.autToSimpleGraphInclusiveHom`. -/
theorem autToSimpleGraphInclusiveHom_def (D : _root_.Digraph V) (φ : D.Iso D) (v : V) :
    autToSimpleGraphInclusiveHom D φ v = φ v := by
  rfl

@[simp, grind =]
theorem autToSimpleGraphInclusiveHom_apply (D : _root_.Digraph V) (φ : D.Iso D) (v : V) :
    autToSimpleGraphInclusiveHom D φ v = φ v := by
  rfl

/-- The canonical descent homomorphism `D.Iso D →* D.toSimpleGraphInclusive.Aut` is injective. -/
theorem autToSimpleGraphInclusiveHom_injective (D : _root_.Digraph V) :
    Function.Injective (autToSimpleGraphInclusiveHom D) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ DFunLike.congr_fun h v

/-- Given a subset $T \subseteq V$ of a digraph $D$ with uniform loop behavior (`hloop`), pairwise
bidirectional arcs (`hcliq`), and identical incoming and outgoing external neighborhoods (`htwin`),
extending permutations of $T$ by the identity outside $T$ defines a group homomorphism
`Equiv.Perm T →* D.Iso D`. -/
noncomputable def twinCliquePermHom {D : _root_.Digraph V} {T : Set V}
    (hloop : ∀ u ∈ T, ∀ v ∈ T, (D.Adj u u ↔ D.Adj v v))
    (hcliq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.Adj u v)
    (htwin : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∉ T, (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v)) :
    Equiv.Perm T →* (D.Iso D) :=
  let inst : DecidablePred (· ∈ T) := Classical.decPred _
  have hrel : ∀ (σ : Equiv.Perm T) {x y : V},
      D.Adj (@Equiv.Perm.ofSubtype V (· ∈ T) inst σ x)
        (@Equiv.Perm.ofSubtype V (· ∈ T) inst σ y) ↔ D.Adj x y := by
    intro σ x y
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · rw [@Equiv.Perm.ofSubtype_apply_of_mem V (· ∈ T) inst _ σ hx,
        @Equiv.Perm.ofSubtype_apply_of_mem V (· ∈ T) inst _ σ hy]
      by_cases hxy : x = y
      · subst hxy
        exact hloop (σ ⟨x, hx⟩).val (σ ⟨x, hx⟩).property x hx
      · have hne' : ((σ ⟨x, hx⟩ : T) : V) ≠ (σ ⟨y, hy⟩ : T) := fun heq ↦
          hxy (congrArg Subtype.val (σ.injective (Subtype.ext heq)))
        exact iff_of_true (hcliq _ (σ ⟨x, hx⟩).property _ (σ ⟨y, hy⟩).property hne')
            (hcliq x hx y hy hxy)
    · rw [@Equiv.Perm.ofSubtype_apply_of_mem V (· ∈ T) inst _ σ hx,
        @Equiv.Perm.ofSubtype_apply_of_not_mem V (· ∈ T) inst _ σ hy]
      exact (htwin _ (σ ⟨x, hx⟩).property x hx y hy).1
    · rw [@Equiv.Perm.ofSubtype_apply_of_not_mem V (· ∈ T) inst _ σ hx,
        @Equiv.Perm.ofSubtype_apply_of_mem V (· ∈ T) inst _ σ hy]
      exact (htwin _ (σ ⟨y, hy⟩).property y hy x hx).2
    · rw [@Equiv.Perm.ofSubtype_apply_of_not_mem V (· ∈ T) inst _ σ hx,
        @Equiv.Perm.ofSubtype_apply_of_not_mem V (· ∈ T) inst _ σ hy]
  { toFun := fun σ ↦
      { toEquiv := @Equiv.Perm.ofSubtype V (· ∈ T) inst σ
        map_rel_iff' := hrel σ }
    map_one' := RelIso.ext fun x ↦ by
      change @Equiv.Perm.ofSubtype V (· ∈ T) inst 1 x = x
      rw [map_one]
      rfl
    map_mul' := fun σ τ ↦ RelIso.ext fun x ↦ by
      change @Equiv.Perm.ofSubtype V (· ∈ T) inst (σ * τ) x =
        @Equiv.Perm.ofSubtype V (· ∈ T) inst σ (@Equiv.Perm.ofSubtype V (· ∈ T) inst τ x)
      rw [map_mul]
      rfl }

@[simp]
theorem twinCliquePermHom_apply_of_mem {D : _root_.Digraph V} {T : Set V}
    (hloop : ∀ u ∈ T, ∀ v ∈ T, (D.Adj u u ↔ D.Adj v v))
    (hcliq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.Adj u v)
    (htwin : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∉ T, (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v))
    (σ : Equiv.Perm T) {u : V} (hu : u ∈ T) :
    twinCliquePermHom hloop hcliq htwin σ u = (σ ⟨u, hu⟩ : V) := by
  classical
  change Equiv.Perm.ofSubtype σ u = (σ ⟨u, hu⟩ : V)
  exact Equiv.Perm.ofSubtype_apply_of_mem σ hu

@[simp]
theorem twinCliquePermHom_apply_of_notMem {D : _root_.Digraph V} {T : Set V}
    (hloop : ∀ u ∈ T, ∀ v ∈ T, (D.Adj u u ↔ D.Adj v v))
    (hcliq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.Adj u v)
    (htwin : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∉ T, (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v))
    (σ : Equiv.Perm T) {w : V} (hw : w ∉ T) :
    twinCliquePermHom hloop hcliq htwin σ w = w := by
  classical
  change Equiv.Perm.ofSubtype σ w = w
  exact Equiv.Perm.ofSubtype_apply_of_not_mem σ hw

/-- The true-twin clique automorphism homomorphism `PaperLib.Digraph.twinCliquePermHom` is
injective. -/
theorem twinCliquePermHom_injective {D : _root_.Digraph V} {T : Set V}
    (hloop : ∀ u ∈ T, ∀ v ∈ T, (D.Adj u u ↔ D.Adj v v))
    (hcliq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.Adj u v)
    (htwin : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∉ T, (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v)) :
    Function.Injective (twinCliquePermHom hloop hcliq htwin) := by
  intro σ τ h
  ext ⟨u, hu⟩
  have hu_eq := DFunLike.congr_fun h u
  rwa [twinCliquePermHom_apply_of_mem hloop hcliq htwin σ hu,
    twinCliquePermHom_apply_of_mem hloop hcliq htwin τ hu] at hu_eq

/-- Specialization of `PaperLib.Digraph.twinCliquePermHom` to loopless digraphs, requiring only the
bidirectional clique and external true-twin hypotheses. -/
noncomputable def twinCliquePermHomOfIsLoopless {D : _root_.Digraph V} {T : Set V}
    (hD : D.IsLoopless)
    (hcliq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.Adj u v)
    (htwin : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∉ T, (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v)) :
    Equiv.Perm T →* (D.Iso D) :=
  twinCliquePermHom (fun u _ v _ ↦ iff_of_false (hD u) (hD v)) hcliq htwin

/-- Definitional unfolding of `PaperLib.Digraph.twinCliquePermHomOfIsLoopless`. -/
theorem twinCliquePermHomOfIsLoopless_def {D : _root_.Digraph V} {T : Set V}
    (hD : D.IsLoopless)
    (hcliq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.Adj u v)
    (htwin : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∉ T, (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v)) :
    twinCliquePermHomOfIsLoopless hD hcliq htwin =
      twinCliquePermHom (fun u _ v _ ↦ iff_of_false (hD u) (hD v)) hcliq htwin := by
  rfl

/-- `PaperLib.Digraph.twinCliquePermHomOfIsLoopless` is injective. -/
theorem twinCliquePermHomOfIsLoopless_injective {D : _root_.Digraph V} {T : Set V}
    (hD : D.IsLoopless)
    (hcliq : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → D.Adj u v)
    (htwin : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∉ T, (D.Adj u w ↔ D.Adj v w) ∧ (D.Adj w u ↔ D.Adj w v)) :
    Function.Injective (twinCliquePermHomOfIsLoopless hD hcliq htwin) :=
  twinCliquePermHom_injective _ hcliq htwin

end TwinCliqueAut

end PaperLib.Digraph

/-! ### 4. Koh's Finiteness Theorem (1967) -/

namespace PaperLib.Ring

section KohTheorem

private lemma finite_of_left_zeroDivisor_witness {S : Type*} [Ring S]
    (hfin : (nonZeroTwoSidedZeroDivisors S).Finite) {a b : S} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a * b = 0) : Finite S := by
  have : Nontrivial S := ⟨⟨a, 0, ha⟩⟩
  have hZfin : (twoSidedZeroDivisors S).Finite := by
    rw [twoSidedZeroDivisors_eq_insert_zero]
    exact hfin.insert 0
  let I : AddSubgroup S :=
    { carrier := {x : S | x * b = 0}
      add_mem' := fun {x y} hx hy ↦ by change (x + y) * b = 0; rw [add_mul, hx, hy, add_zero]
      zero_mem' := zero_mul b
      neg_mem' := fun {x} hx ↦ by change (-x) * b = 0; rw [neg_mul, hx, neg_zero] }
  have hI_sub : (I : Set S) ⊆ twoSidedZeroDivisors S :=
    fun x hx ↦ Or.inl ⟨b, hb, hx⟩
  have hI_fin : Finite I := (hZfin.subset hI_sub).to_subtype
  let φ : S →+ (I → I) :=
    { toFun := fun s x ↦ ⟨s * x.val, by
        change (s * x.val) * b = 0
        rw [mul_assoc, x.property, mul_zero]⟩
      map_zero' := by ext x; exact zero_mul x.val
      map_add' := fun s t ↦ by ext x; exact add_mul s t x.val }
  have haI : a ∈ I := hab
  have hker_sub : (φ.ker : Set S) ⊆ twoSidedZeroDivisors S := by
    intro k hk
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker] at hk
    have hka : k * a = 0 := congrArg Subtype.val (congrFun hk ⟨a, haI⟩)
    exact Or.inl ⟨a, ha, hka⟩
  have hker_fin : Finite φ.ker := (hZfin.subset hker_sub).to_subtype
  have hrange_fin : Finite φ.range := Subtype.finite
  exact φ.finite_iff_finite_ker_range.mpr ⟨hker_fin, hrange_fin⟩

/-- **Koh's theorem** (1967, Math. Ann. 171, Theorem II): if an associative ring $S$ admits at
least one and at most finitely many nonzero two-sided zero-divisors, then $S$ is finite. -/
theorem finite_of_finite_nonZeroTwoSidedZeroDivisors {S : Type*} [Ring S]
    (hne : (nonZeroTwoSidedZeroDivisors S).Nonempty)
    (hfin : (nonZeroTwoSidedZeroDivisors S).Finite) : Finite S := by
  obtain ⟨a, ha, hab_or⟩ := hne
  rcases hab_or with ⟨b, hb, hab⟩ | ⟨b, hb, hba⟩
  · exact finite_of_left_zeroDivisor_witness hfin ha hb hab
  · have hop_fin : (nonZeroTwoSidedZeroDivisors Sᵐᵒᵖ).Finite := by
      have himg : MulOpposite.op '' nonZeroTwoSidedZeroDivisors S =
          nonZeroTwoSidedZeroDivisors Sᵐᵒᵖ := by
        ext y
        obtain ⟨x, rfl⟩ := MulOpposite.op_surjective y
        simp only [Set.mem_image, MulOpposite.op_inj, exists_eq_right,
          mem_nonZeroTwoSidedZeroDivisors_iff, ne_eq, MulOpposite.op_eq_zero_iff,
          MulOpposite.op_surjective.exists, ← MulOpposite.op_mul, or_comm]
      exact himg ▸ hfin.image MulOpposite.op
    have hop : Finite Sᵐᵒᵖ :=
      finite_of_left_zeroDivisor_witness hop_fin
        (fun h ↦ ha (MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm)))
        (fun h ↦ hb (MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm)))
        (by rw [← MulOpposite.op_mul, hba, MulOpposite.op_zero])
    exact Finite.of_equiv Sᵐᵒᵖ MulOpposite.opEquiv.symm

/-- Subtype form of **Koh's theorem**: any associative ring $S$ whose subtype
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors S` is nonempty and finite is itself finite. -/
theorem finite_of_nonempty_finite_nonZeroTwoSidedZeroDivisors {S : Type*} [Ring S]
    [Nonempty (nonZeroTwoSidedZeroDivisors S)]
    [Finite (nonZeroTwoSidedZeroDivisors S)] : Finite S :=
  finite_of_finite_nonZeroTwoSidedZeroDivisors
    (Set.nonempty_coe_sort.mp ‹_›) (Set.toFinite _)

end KohTheorem

end PaperLib.Ring

/-! ### 5. Han's Unit-Action Completeness Theorem (2008) and Benchmark Witness -/

namespace PaperLib.Ring

section HanTheorem

private lemma isUnit_of_isUnit_sq {S : Type*} [Monoid S] {y : S} (h : IsUnit (y ^ 2)) :
    IsUnit y := by
  obtain ⟨u, hu⟩ := h
  have hl : ((u⁻¹ : Sˣ) * y) * y = 1 := by
    rw [mul_assoc, ← sq, ← hu, Units.inv_mul]
  have hr : y * (y * (u⁻¹ : Sˣ)) = 1 := by
    rw [← mul_assoc, ← sq, ← hu, Units.mul_inv]
  have heq : (u⁻¹ : Sˣ) * y = y * (u⁻¹ : Sˣ) := by
    calc
      (u⁻¹ : Sˣ) * y = ((u⁻¹ : Sˣ) * y) * (y * (y * (u⁻¹ : Sˣ))) := by rw [hr, mul_one]
      _ = (((u⁻¹ : Sˣ) * y) * y) * (y * (u⁻¹ : Sˣ)) := by simp [mul_assoc]
      _ = y * (u⁻¹ : Sˣ) := by rw [hl, one_mul]
  exact ⟨⟨y, y * (u⁻¹ : Sˣ), hr, heq ▸ hl⟩, rfl⟩

/-- **Han's theorem (square-zero property, left regular form)** (2008, J. Korean Math. Soc. 45,
Remark 1): if $S^\times$ acts pretransitively by left multiplication on
`PaperLib.Ring.nonZeroNonunits S`, then every nonzero nonunit $y \in X(S)$ satisfies $y^2 = 0$. -/
theorem sq_eq_zero_of_isPretransitive_nonZeroNonunits {S : Type*} [Ring S]
    [MulAction.IsPretransitive Sˣ (nonZeroNonunits S)]
    (y : nonZeroNonunits S) : y.val ^ 2 = 0 := by
  by_contra hy2_ne
  have hy2_mem : y.val ^ 2 ∈ nonZeroNonunits S :=
    ⟨hy2_ne, fun hu ↦ y.property.2 (isUnit_of_isUnit_sq hu)⟩
  obtain ⟨g, hg⟩ :=
    MulAction.exists_smul_eq (M := Sˣ) (⟨y.val ^ 2, hy2_mem⟩ : nonZeroNonunits S) y
  have hgy2 : (g : S) * y.val ^ 2 = y.val := congrArg Subtype.val hg
  have hann : (1 - (g : S) * y.val) * y.val = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← sq, hgy2, sub_self]
  have left_inv_unit {v : Sˣ} {z : S} (hvz : (v : S) * z = 1) : IsUnit z := by
    have hz_eq : z = ((v⁻¹ : Sˣ) : S) := by
      calc
        z = ((v⁻¹ : Sˣ) : S) * ((v : S) * z) := by simp [← mul_assoc]
        _ = ((v⁻¹ : Sˣ) : S) := by rw [hvz, mul_one]
    exact hz_eq ▸ v⁻¹.isUnit
  have hz_ne : 1 - (g : S) * y.val ≠ 0 :=
    fun hz0 ↦ y.property.2 (left_inv_unit (sub_eq_zero.mp hz0).symm)
  have hz_nu : ¬ IsUnit (1 - (g : S) * y.val) :=
    fun hu ↦ y.property.1 (hu.mul_right_eq_zero.mp hann)
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq (M := Sˣ) y ⟨1 - (g : S) * y.val, hz_ne, hz_nu⟩
  have hhy : (h : S) * y.val = 1 - (g : S) * y.val := congrArg Subtype.val hh
  have hay1 : ((g : S) + (h : S)) * y.val = 1 := by rw [add_mul, hhy, add_sub_cancel]
  have ha_ne : (g : S) + (h : S) ≠ 0 := fun ha0 ↦ by
    rw [ha0, zero_mul] at hay1
    have : Subsingleton S := subsingleton_of_zero_eq_one hay1
    exact y.property.1 (Subsingleton.elim y.val 0)
  have ha_nu : ¬ IsUnit ((g : S) + (h : S)) :=
    fun ⟨v, hv⟩ ↦ y.property.2 (left_inv_unit (hv ▸ hay1))
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (M := Sˣ) y ⟨(g : S) + (h : S), ha_ne, ha_nu⟩
  have huy : (u : S) * y.val = (g : S) + (h : S) := congrArg Subtype.val hu
  have huy2 : (u : S) * y.val ^ 2 = 1 := by rw [sq, ← mul_assoc, huy, hay1]
  exact hy2_mem.2 (left_inv_unit huy2)

/-- Under left-regular pretransitivity of $S^\times$ on `PaperLib.Ring.nonZeroNonunits S`, the
product of any two nonzero nonunits vanishes. -/
theorem mul_eq_zero_of_isPretransitive_nonZeroNonunits {S : Type*} [Ring S]
    [MulAction.IsPretransitive Sˣ (nonZeroNonunits S)]
    (x y : nonZeroNonunits S) : x.val * y.val = 0 := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (M := Sˣ) y x
  have hx : x.val = (g : S) * y.val := (congrArg Subtype.val hg).symm
  rw [hx, mul_assoc, ← sq, sq_eq_zero_of_isPretransitive_nonZeroNonunits y, mul_zero]

/-- Under left-regular pretransitivity of $S^\times$ on `PaperLib.Ring.nonZeroNonunits S`, the
product of any two nonzero two-sided zero-divisors vanishes. -/
theorem mul_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_of_isPretransitive_left {S : Type*} [Ring S]
    [MulAction.IsPretransitive Sˣ (nonZeroNonunits S)]
    (x y : nonZeroTwoSidedZeroDivisors S) : x.val * y.val = 0 :=
  mul_eq_zero_of_isPretransitive_nonZeroNonunits
    ⟨x.val, nonZeroTwoSidedZeroDivisors_subset_nonZeroNonunits x.property⟩
    ⟨y.val, nonZeroTwoSidedZeroDivisors_subset_nonZeroNonunits y.property⟩

private lemma isUnit_op_iff {S : Type*} [Monoid S] {x : S} :
    IsUnit (MulOpposite.op x) ↔ IsUnit x :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨⟨x, MulOpposite.unop (u⁻¹ : Sᵐᵒᵖˣ),
      MulOpposite.op_injective (by
        rw [MulOpposite.op_mul, MulOpposite.op_one, MulOpposite.op_unop, ← hu, Units.inv_mul]),
      MulOpposite.op_injective (by
        rw [MulOpposite.op_mul, MulOpposite.op_one, MulOpposite.op_unop, ← hu, Units.mul_inv])⟩,
    rfl⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨MulOpposite.op u, MulOpposite.op (u⁻¹ : Sˣ),
      by rw [← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one],
      by rw [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one]⟩,
      congrArg MulOpposite.op hu⟩⟩

private lemma op_mem_nonZeroNonunits {S : Type*} [MonoidWithZero S] (x : nonZeroNonunits S) :
    MulOpposite.op x.val ∈ nonZeroNonunits Sᵐᵒᵖ :=
  ⟨fun h0 ↦ x.property.1 (MulOpposite.op_injective (h0.trans MulOpposite.op_zero.symm)),
    fun hu ↦ x.property.2 (isUnit_op_iff.mp hu)⟩

private lemma isPretransitive_mulOpposite_of_isRightRegularPretransitive {S : Type*} [Ring S]
    (h : IsRightRegularPretransitive S) :
    MulAction.IsPretransitive Sᵐᵒᵖˣ (nonZeroNonunits Sᵐᵒᵖ) where
  exists_smul_eq := by
    rintro ⟨x_op, hx_ne, hx_nu⟩ ⟨y_op, hy_ne, hy_nu⟩
    obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x_op
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective y_op
    obtain ⟨g, hg⟩ := h
      ⟨x, fun h0 ↦ hx_ne (h0 ▸ MulOpposite.op_zero), fun hu ↦ hx_nu (isUnit_op_iff.mpr hu)⟩
      ⟨y, fun h0 ↦ hy_ne (h0 ▸ MulOpposite.op_zero), fun hu ↦ hy_nu (isUnit_op_iff.mpr hu)⟩
    refine ⟨⟨MulOpposite.op ((g⁻¹ : Sˣ) : S), MulOpposite.op (g : S),
      by rw [← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one],
      by rw [← MulOpposite.op_mul, Units.inv_mul, MulOpposite.op_one]⟩, Subtype.ext ?_⟩
    change MulOpposite.op ((g⁻¹ : Sˣ) : S) * MulOpposite.op x = MulOpposite.op y
    rw [← MulOpposite.op_mul, hg]

/-- **Han's theorem (square-zero property, right regular form)**: if `IsRightRegularPretransitive S`
holds, then every nonzero nonunit $y \in X(S)$ satisfies $y^2 = 0$. -/
theorem sq_eq_zero_of_isRightRegularPretransitive {S : Type*} [Ring S]
    (h : IsRightRegularPretransitive S) (y : nonZeroNonunits S) : y.val ^ 2 = 0 := by
  have hpre := isPretransitive_mulOpposite_of_isRightRegularPretransitive h
  have hop := sq_eq_zero_of_isPretransitive_nonZeroNonunits
    ⟨MulOpposite.op y.val, op_mem_nonZeroNonunits y⟩
  rw [← MulOpposite.op_pow] at hop
  exact MulOpposite.op_injective (hop.trans MulOpposite.op_zero.symm)

/-- Under `PaperLib.Ring.IsRightRegularPretransitive S`, the product of any two nonzero nonunits
vanishes. -/
theorem mul_eq_zero_of_isRightRegularPretransitive {S : Type*} [Ring S]
    (h : IsRightRegularPretransitive S) (x y : nonZeroNonunits S) : x.val * y.val = 0 := by
  have hpre := isPretransitive_mulOpposite_of_isRightRegularPretransitive h
  have hop := mul_eq_zero_of_isPretransitive_nonZeroNonunits
    ⟨MulOpposite.op y.val, op_mem_nonZeroNonunits y⟩ ⟨MulOpposite.op x.val, op_mem_nonZeroNonunits
        x⟩
  rw [← MulOpposite.op_mul] at hop
  exact MulOpposite.op_injective (hop.trans MulOpposite.op_zero.symm)

/-- Under `PaperLib.Ring.IsRightRegularPretransitive S`, the product of any two nonzero two-sided
zero-divisors vanishes. -/
theorem mul_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_of_isRightRegularPretransitive
    {S : Type*} [Ring S] (h : IsRightRegularPretransitive S)
    (x y : nonZeroTwoSidedZeroDivisors S) : x.val * y.val = 0 :=
  mul_eq_zero_of_isRightRegularPretransitive h
    ⟨x.val, nonZeroTwoSidedZeroDivisors_subset_nonZeroNonunits x.property⟩
    ⟨y.val, nonZeroTwoSidedZeroDivisors_subset_nonZeroNonunits y.property⟩

end HanTheorem

end PaperLib.Ring

namespace PaperLib.Digraph

/-- **Han's theorem (directed zero-divisor graph completeness, left regular form)** (2008,
J. Korean Math. Soc. 45, Proposition 2.1): if $S^\times$ acts pretransitively by left
multiplication on `PaperLib.Ring.nonZeroNonunits S`, then `PaperLib.Digraph.zeroDivisorDigraph S`
is bidirectionally complete on `Set.univ`. -/
theorem isCompleteOn_zeroDivisorDigraph_of_isPretransitive_left {S : Type*} [Ring S]
    [MulAction.IsPretransitive Sˣ (PaperLib.Ring.nonZeroNonunits S)] :
    (zeroDivisorDigraph S).IsCompleteOn Set.univ :=
  fun u _ v _ hne ↦
    ⟨hne, PaperLib.Ring.mul_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_of_isPretransitive_left u v⟩

/-- **Han's theorem (directed zero-divisor graph completeness, right regular form)**: if
`PaperLib.Ring.IsRightRegularPretransitive S` holds, then `PaperLib.Digraph.zeroDivisorDigraph S`
is bidirectionally complete on `Set.univ`. -/
theorem isCompleteOn_zeroDivisorDigraph_of_isRightRegularPretransitive {S : Type*} [Ring S]
    (h : PaperLib.Ring.IsRightRegularPretransitive S) :
    (zeroDivisorDigraph S).IsCompleteOn Set.univ :=
  fun u _ v _ hne ↦
    ⟨hne,
      PaperLib.Ring.mul_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_of_isRightRegularPretransitive
        h u v⟩

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

/-- **Han's theorem (undirected zero-divisor graph completeness, left regular form)**: if
$S^\times$ acts pretransitively by left multiplication on `PaperLib.Ring.nonZeroNonunits S`, then
`PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S = ⊤`. -/
theorem twoSidedZeroDivisorGraph_eq_top_of_isPretransitive_left {S : Type*} [Ring S]
    [MulAction.IsPretransitive Sˣ (PaperLib.Ring.nonZeroNonunits S)] :
    twoSidedZeroDivisorGraph S = ⊤ := by
  ext u v
  simp only [twoSidedZeroDivisorGraph_adj, _root_.SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun hne ↦
    ⟨hne, Or.inl
      (PaperLib.Ring.mul_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_of_isPretransitive_left
        u v)⟩⟩

/-- **Han's theorem (undirected zero-divisor graph completeness, right regular form)**: if
`PaperLib.Ring.IsRightRegularPretransitive S` holds, then
`PaperLib.SimpleGraph.twoSidedZeroDivisorGraph S = ⊤`. -/
theorem twoSidedZeroDivisorGraph_eq_top_of_isRightRegularPretransitive {S : Type*} [Ring S]
    (h : PaperLib.Ring.IsRightRegularPretransitive S) :
    twoSidedZeroDivisorGraph S = ⊤ := by
  ext u v
  simp only [twoSidedZeroDivisorGraph_adj, _root_.SimpleGraph.top_adj]
  exact ⟨fun h' ↦ h'.1, fun hne ↦ ⟨hne, Or.inl
    (PaperLib.Ring.mul_eq_zero_of_mem_nonZeroTwoSidedZeroDivisors_of_isRightRegularPretransitive
      h u v)⟩⟩

end PaperLib.SimpleGraph

namespace PaperLib.TrivSqZeroExt

section BenchmarkWitness

private abbrev Z3Dual := _root_.TrivSqZeroExt (ZMod 3) (ZMod 3)

private lemma isUnit_z3Dual_iff (x : Z3Dual) : IsUnit x ↔ x.fst ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [_root_.TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

private lemma mem_nonZeroNonunits_z3Dual_iff (x : Z3Dual) :
    x ∈ PaperLib.Ring.nonZeroNonunits Z3Dual ↔ x.fst = 0 ∧ x.snd ≠ 0 := by
  rw [PaperLib.Ring.mem_nonZeroNonunits_iff, isUnit_z3Dual_iff, not_not]
  refine ⟨fun ⟨hne, hfst⟩ ↦ ⟨hfst, fun hsnd ↦ hne (_root_.TrivSqZeroExt.ext hfst hsnd)⟩,
    fun ⟨hfst, hsnd⟩ ↦ ⟨fun h0 ↦ hsnd (by simpa using congrArg _root_.TrivSqZeroExt.snd h0), hfst⟩⟩

/-- Non-vacuous benchmark witness: on `TrivSqZeroExt (ZMod 3) (ZMod 3)`, the left regular action of
units on `PaperLib.Ring.nonZeroNonunits` is pretransitive. -/
theorem isPretransitive_units_nonZeroNonunits_zmod_three :
    MulAction.IsPretransitive (_root_.TrivSqZeroExt (ZMod 3) (ZMod 3))ˣ
      (PaperLib.Ring.nonZeroNonunits (_root_.TrivSqZeroExt (ZMod 3) (ZMod 3))) where
  exists_smul_eq x y := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨hx1, hx2⟩ := (mem_nonZeroNonunits_z3Dual_iff x.val).mp x.property
    obtain ⟨hy1, hy2⟩ := (mem_nonZeroNonunits_z3Dual_iff y.val).mp y.property
    let c : ZMod 3 := y.val.snd * x.val.snd⁻¹
    have hc : c ≠ 0 := mul_ne_zero hy2 (inv_ne_zero hx2)
    obtain ⟨g, hg⟩ := (isUnit_z3Dual_iff (_root_.TrivSqZeroExt.inl c)).mpr hc
    refine ⟨g, Subtype.ext ?_⟩
    change (g : Z3Dual) * x.val = y.val
    rw [hg]
    ext
    · simp [hx1, hy1]
    · simp only [_root_.TrivSqZeroExt.snd_mul, _root_.TrivSqZeroExt.fst_inl,
        _root_.TrivSqZeroExt.snd_inl, smul_zero, add_zero, smul_eq_mul, c]
      exact inv_mul_cancel_right₀ hx2 y.val.snd

/-- Non-vacuous benchmark witness: `TrivSqZeroExt (ZMod 3) (ZMod 3)` also satisfies
`PaperLib.Ring.IsRightRegularPretransitive`. -/
theorem isRightRegularPretransitive_zmod_three :
    PaperLib.Ring.IsRightRegularPretransitive (_root_.TrivSqZeroExt (ZMod 3) (ZMod 3)) := by
  have hpre := isPretransitive_units_nonZeroNonunits_zmod_three
  intro x y
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (M := Z3Dualˣ) x y
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv, mul_comm]
  exact congrArg Subtype.val hg

/-- The nonzero two-sided zero-divisor set of `TrivSqZeroExt (ZMod 3) (ZMod 3)` has exact
cardinality `2`. -/
theorem natCard_nonZeroTwoSidedZeroDivisors_zmod_three :
    Nat.card
      (PaperLib.Ring.nonZeroTwoSidedZeroDivisors (_root_.TrivSqZeroExt (ZMod 3) (ZMod 3))) = 2 := by
  have heq : PaperLib.Ring.nonZeroTwoSidedZeroDivisors Z3Dual =
      {_root_.TrivSqZeroExt.inr (1 : ZMod 3), _root_.TrivSqZeroExt.inr (2 : ZMod 3)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := (mem_nonZeroNonunits_z3Dual_iff x).mp
        (PaperLib.Ring.nonZeroTwoSidedZeroDivisors_subset_nonZeroNonunits hx)
      have hs12 : ∀ m : ZMod 3, m ≠ 0 → m = 1 ∨ m = 2 := by decide
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hs12 x.snd hx2 with hs | hs
      · exact Or.inl (_root_.TrivSqZeroExt.ext hx1 hs)
      · exact Or.inr (_root_.TrivSqZeroExt.ext hx1 hs)
    · have hinr : ∀ m : ZMod 3, m ≠ 0 →
          _root_.TrivSqZeroExt.inr m ∈ PaperLib.Ring.nonZeroTwoSidedZeroDivisors Z3Dual := by
        intro m hm
        refine ⟨fun h0 ↦ hm (by simpa using congrArg _root_.TrivSqZeroExt.snd h0),
          Or.inl ⟨_root_.TrivSqZeroExt.inr (1 : ZMod 3),
            fun h0 ↦ (by decide : (1 : ZMod 3) ≠ 0)
              (by simpa using congrArg _root_.TrivSqZeroExt.snd h0),
            ?_⟩⟩
        ext <;> simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hinr 1 (by decide)
      · exact hinr 2 (by decide)
  change Nat.card (PaperLib.Ring.nonZeroTwoSidedZeroDivisors Z3Dual) = 2
  rw [Nat.card_coe_set_eq, heq, Set.ncard_pair]
  intro h; have hs := congrArg _root_.TrivSqZeroExt.snd h
  simp only [_root_.TrivSqZeroExt.snd_inr] at hs
  exact absurd hs (by decide)

end BenchmarkWitness
end PaperLib.TrivSqZeroExt
