module

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import PaperLib.GroupTheory.Perm.Suborbit.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Defs

/-!
# Directed Higman's Criterion and Orbital Diameter

`PaperLib.GroupTheory.Perm.Suborbit.OrbitalDiameter` develops the metric theory of orbital
digraphs for group actions under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on `PaperLib.Digraph.orbitalDigraph` from
`PaperLib.GroupTheory.Perm.Suborbit.Basic` and the digraph metric API from
`PaperLib.Combinatorics.Digraph.Metric`:

1. **Undirected vs. directed diameter of digraphs (`namespace PaperLib.Digraph`)**:
   monotonicity `D.toSimpleGraphInclusive.edist u v ≤ D.edist u v` and
   `D.toSimpleGraphInclusive.ediam ≤ D.ediam`, together with connectivity
   `D.toSimpleGraphInclusive.Connected` and the finite diameter bound
   `D.toSimpleGraphInclusive.diam ≤ D.diam` for strongly connected digraphs.
2. **Orbital digraph structure and symmetries (`namespace PaperLib.Digraph`)**:
   pair-indexed characterizations for `PaperLib.Digraph.orbitalDigraph H (Quotient.mk'' p)`, arc
   reversal, looplessness, diagonal orbital digraphs, orbit invariance, scalar-action automorphisms
   `PaperLib.Digraph.isoOrbitalDigraphSMul`, and action-equivalence transport
   `PaperLib.Digraph.isoOrbitalDigraphOfEquiv`.
3. **Directed Higman's primitivity criterion (`namespace PaperLib.MulAction`)**:
   a group action of `H` on a finite type `Ω` is preprimitive if and only if it is pretransitive
   and every loopless (equivalently, every nondiagonal) orbital digraph is strongly connected.
4. **Directed orbital diameter (`namespace PaperLib.MulAction`)**:
   `PaperLib.MulAction.orbitalDiam H Ω`, defined as the supremum of directed diameters over all
   loopless orbital digraphs, with pair-indexed characterization, upper-bound criterion, invariance
   under permutational equivalence (`PaperLib.MulAction.IsPermActionEquiv.orbitalDiam_eq`), and
   finite evaluations for `Equiv.Perm (Fin 3)` (diameter `1`) and `Multiplicative (ZMod 3)`
   (diameter `2`).

## Main definitions

- `PaperLib.Digraph.isoOrbitalDigraphSMul`, `PaperLib.Digraph.isoOrbitalDigraphOfEquiv`
- `PaperLib.MulAction.orbitalDiam`

## Main results

- `PaperLib.Digraph.edist_toSimpleGraphInclusive_le`,
  `PaperLib.Digraph.ediam_toSimpleGraphInclusive_le`,
  `PaperLib.Digraph.IsStronglyConnected.connected_toSimpleGraphInclusive`,
  `PaperLib.Digraph.IsStronglyConnected.diam_toSimpleGraphInclusive_le`
- `PaperLib.Digraph.orbitalDigraph_mk_adj`,
  `PaperLib.Digraph.orbitalDigraph_mk_adj_iff_exists`,
  `PaperLib.Digraph.reverse_orbitalDigraph_mk`,
  `PaperLib.Digraph.isLoopless_orbitalDigraph_mk_iff`,
  `PaperLib.Digraph.orbitalDigraph_mk_self_le_diagDigraph`,
  `PaperLib.Digraph.orbitalDigraph_mk_self_eq_diagDigraph_of_isPretransitive`,
  `PaperLib.Digraph.orbitalDigraph_mk_eq_of_mem_orbit`,
  `PaperLib.Digraph.orbitalDigraph_mk_eq_iff`
- `PaperLib.MulAction.IsPermActionEquiv.exists_iso_orbitalDigraph`,
  `PaperLib.MulAction.connected_toSimpleGraphInclusive_orbitalDigraph`,
  `PaperLib.MulAction.diam_toSimpleGraphInclusive_orbitalDigraph_le`
- `PaperLib.MulAction.isPreprimitive_iff_forall_orbitalDigraph_isStronglyConnected`,
  `PaperLib.MulAction.isPreprimitive_iff_forall_isLoopless_orbitalDigraph_isStronglyConnected`,
  `PaperLib.MulAction.IsPreprimitive.isStronglyConnected_orbitalDigraph`,
  `PaperLib.MulAction.IsPreprimitive.isStronglyConnected_orbitalDigraph_of_isLoopless`,
  `PaperLib.MulAction.IsPreprimitive.connected_toSimpleGraphInclusive_orbitalDigraph`,
  `PaperLib.MulAction.IsPreprimitive.diam_toSimpleGraphInclusive_orbitalDigraph_le`
- `PaperLib.MulAction.orbitalDiam_eq_sSup_pairs`,
  `PaperLib.MulAction.orbitalDiam_eq_zero_of_subsingleton`,
  `PaperLib.MulAction.diam_orbitalDigraph_le_orbitalDiam`,
  `PaperLib.MulAction.diam_orbitalDigraph_le_orbitalDiam_of_isLoopless`,
  `PaperLib.MulAction.orbitalDiam_le_iff`,
  `PaperLib.MulAction.IsPermActionEquiv.orbitalDiam_eq`,
  `PaperLib.MulAction.orbitalDiam_perm_fin_three`,
  `PaperLib.MulAction.orbitalDiam_multiplicative_zmod_three`

## References

- D. G. Higman, *Intersection matrices for finite permutation groups*, J. Algebra **6** (1967),
  22--42, doi:10.1016/0021-8693(67)90011-7.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer-Verlag, New York, 1996, ISBN 978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN 978-0-12-749650-4.
* Saveliy V. Skresanov, *On a polynomial bound for the orbital diameter of primitive affine
  groups*, arXiv:2305.03460 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation Set
open scoped Pointwise

/-! ### 1. Undirected vs. directed distance and diameter for digraphs -/

namespace PaperLib.Digraph

open _root_.Digraph _root_.MulAction

section UndirectedComparison

variable {V : Type*}

/-- Ignoring arc orientations cannot increase extended distance: the extended distance in
`D.toSimpleGraphInclusive` is at most the extended directed distance in `D`. -/
theorem edist_toSimpleGraphInclusive_le (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.edist u v ≤ D.edist u v := by
  rw [edist_def]
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    by_cases hxy : x = y
    · subst hxy
      exact ih.trans (Nat.cast_le.mpr (Nat.le_succ _))
    · have hadj : D.toSimpleGraphInclusive.Adj x y := ⟨hxy, .inl e.down⟩
      have hstep : D.toSimpleGraphInclusive.edist x y ≤ 1 := by
        simpa using SimpleGraph.edist_le hadj.toWalk
      calc
        D.toSimpleGraphInclusive.edist u y
            ≤ D.toSimpleGraphInclusive.edist u x + D.toSimpleGraphInclusive.edist x y :=
          SimpleGraph.edist_triangle
        _ ≤ (TauCeti.ArrowWalk.length q : ℕ∞) + 1 := add_le_add ih hstep
        _ = ((TauCeti.ArrowWalk.cons q e).length : ℕ∞) := by
          change (TauCeti.ArrowWalk.length q : ℕ∞) + 1 =
            ((TauCeti.ArrowWalk.length q + 1 : ℕ) : ℕ∞)
          rw [Nat.cast_add, Nat.cast_one]

/-- The extended diameter of `D.toSimpleGraphInclusive` is bounded above by the extended directed
diameter of `D`. -/
theorem ediam_toSimpleGraphInclusive_le (D : Digraph V) :
    D.toSimpleGraphInclusive.ediam ≤ D.ediam := by
  rw [SimpleGraph.ediam_def, ediam_eq_iSup_prod]
  exact iSup_mono fun p ↦ edist_toSimpleGraphInclusive_le D p.1 p.2

/-- Every strongly connected digraph on a nonempty vertex type has a connected inclusive underlying
simple graph. -/
theorem IsStronglyConnected.connected_toSimpleGraphInclusive [Nonempty V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.toSimpleGraphInclusive.Connected :=
  { preconnected := hD.preconnected }

/-- In a strongly connected finite digraph, the undirected diameter of `D.toSimpleGraphInclusive`
is at most the directed diameter `D.diam`. -/
theorem IsStronglyConnected.diam_toSimpleGraphInclusive_le [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.toSimpleGraphInclusive.diam ≤ D.diam :=
  ENat.toNat_le_toNat (ediam_toSimpleGraphInclusive_le D)
    (isStronglyConnected_iff_ediam_ne_top.mp hD)

end UndirectedComparison

/-! ### 2. Orbital digraph pair characterizations and isomorphisms -/

section OrbitalDigraph

/-- Adjacency in `orbitalDigraph H (Quotient.mk'' p)` holds if and only if `(x, y)` lies in the
`H`-orbit of `p`. -/
theorem orbitalDigraph_mk_adj (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω] (p : Ω × Ω)
    (x y : Ω) :
    (orbitalDigraph H (Quotient.mk'' p)).Adj x y ↔ (x, y) ∈ orbit H p := by
  rw [orbitalDigraph_adj, orbitRel.Quotient.orbit_mk]

/-- Explicit group-element characterization of adjacency in
`orbitalDigraph H (Quotient.mk'' (x₀, y₀))`. -/
theorem orbitalDigraph_mk_adj_iff_exists (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω]
    (x₀ y₀ x y : Ω) :
    (orbitalDigraph H (Quotient.mk'' (x₀, y₀))).Adj x y ↔ ∃ h : H, h • x₀ = x ∧ h • y₀ = y := by
  simp only [orbitalDigraph_mk_adj, mem_orbit_iff, Prod.smul_mk, Prod.mk.injEq]

/-- Reversing all arcs of `orbitalDigraph H (Quotient.mk'' (x, y))` swaps the generating pair to
`(y, x)`. -/
theorem reverse_orbitalDigraph_mk (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω] (x y : Ω) :
    (orbitalDigraph H (Quotient.mk'' (x, y))).reverse =
      orbitalDigraph H (Quotient.mk'' (y, x)) := by
  ext u v
  simp only [reverse_adj, orbitalDigraph_mk_adj_iff_exists, and_comm]

/-- An orbital digraph `orbitalDigraph H (Quotient.mk'' p)` is loopless if and only if `p` lies
off the diagonal (`p.1 ≠ p.2`). -/
theorem isLoopless_orbitalDigraph_mk_iff {H : Type*} [Group H] {Ω : Type*} [MulAction H Ω]
    {p : Ω × Ω} :
    (orbitalDigraph H (Quotient.mk'' p)).IsLoopless ↔ p.1 ≠ p.2 := by
  rcases p with ⟨x, y⟩
  rw [isLoopless_iff]
  dsimp only
  refine ⟨fun h hxy ↦ h x ((orbitalDigraph_mk_adj H (x, y) x x).mpr
      (hxy ▸ mem_orbit_self (x, x))),
    fun hxy v hv ↦ hxy ?_⟩
  obtain ⟨g, hg1, hg2⟩ := (orbitalDigraph_mk_adj_iff_exists H x y v v).mp hv
  exact _root_.MulAction.injective g (hg1.trans hg2.symm)

/-- Every diagonal orbital digraph `orbitalDigraph H (Quotient.mk'' (x, x))` is a spanning
subdigraph of `Digraph.diagDigraph Ω`. -/
theorem orbitalDigraph_mk_self_le_diagDigraph (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω]
    (x : Ω) :
    orbitalDigraph H (Quotient.mk'' (x, x)) ≤ diagDigraph Ω := by
  intro u v huv
  obtain ⟨g, rfl, rfl⟩ := (orbitalDigraph_mk_adj_iff_exists H x x u v).mp huv
  rfl

/-- For a pretransitive group action, every diagonal orbital digraph
`orbitalDigraph H (Quotient.mk'' (x, x))` coincides with `Digraph.diagDigraph Ω`. -/
theorem orbitalDigraph_mk_self_eq_diagDigraph_of_isPretransitive (H : Type*) [Group H] {Ω : Type*}
    [MulAction H Ω] [IsPretransitive H Ω] (x : Ω) :
    orbitalDigraph H (Quotient.mk'' (x, x)) = diagDigraph Ω := by
  refine le_antisymm (orbitalDigraph_mk_self_le_diagDigraph H x) fun u v huv ↦ ?_
  rw [diagDigraph_adj] at huv
  subst huv
  obtain ⟨g, rfl⟩ := exists_smul_eq H x u
  exact (orbitalDigraph_mk_adj_iff_exists H x x (g • x) (g • x)).mpr ⟨g, rfl, rfl⟩

/-- Two pairs in the same `H`-orbit define the exact same orbital digraph. -/
theorem orbitalDigraph_mk_eq_of_mem_orbit {H : Type*} [Group H] {Ω : Type*} [MulAction H Ω]
    {p q : Ω × Ω} (h : p ∈ orbit H q) :
    orbitalDigraph H (Quotient.mk'' p) = orbitalDigraph H (Quotient.mk'' q) := by
  ext x y
  simp only [orbitalDigraph_mk_adj, orbit_eq_iff.mpr h]

/-- Two pair-indexed orbital digraphs `orbitalDigraph H (Quotient.mk'' p)` and
`orbitalDigraph H (Quotient.mk'' q)` coincide if and only if `p` belongs to the `H`-orbit of
`q`. -/
theorem orbitalDigraph_mk_eq_iff {H : Type*} [Group H] {Ω : Type*} [MulAction H Ω] {p q : Ω × Ω} :
    orbitalDigraph H (Quotient.mk'' p) = orbitalDigraph H (Quotient.mk'' q) ↔
      p ∈ orbit H q := by
  refine ⟨fun h ↦ ?_, orbitalDigraph_mk_eq_of_mem_orbit⟩
  have hp : (orbitalDigraph H (Quotient.mk'' p)).Adj p.1 p.2 :=
    (orbitalDigraph_mk_adj H p p.1 p.2).mpr (mem_orbit_self p)
  rwa [h, orbitalDigraph_mk_adj] at hp

/-- Scalar action of `h : H` as an explicit automorphism of `orbitalDigraph H ω`. -/
def isoOrbitalDigraphSMul (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω]
    (ω : orbitRel.Quotient H (Ω × Ω)) (h : H) :
    (orbitalDigraph H ω).Iso (orbitalDigraph H ω) where
  toEquiv := toPerm h
  map_rel_iff' := adj_orbitalDigraph_smul_iff H ω h _ _

/-- The underlying vertex permutation of `isoOrbitalDigraphSMul H ω h` is `MulAction.toPerm h`. -/
lemma isoOrbitalDigraphSMul_def (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω]
    (ω : orbitRel.Quotient H (Ω × Ω)) (h : H) :
    (isoOrbitalDigraphSMul H ω h).toEquiv = toPerm h := by rfl

/-- Evaluation of `isoOrbitalDigraphSMul H ω h` acts by scalar multiplication `h • x`. -/
@[simp] theorem isoOrbitalDigraphSMul_apply {H : Type*} [Group H] {Ω : Type*} [MulAction H Ω]
    (ω : orbitRel.Quotient H (Ω × Ω)) (h : H) (x : Ω) :
    isoOrbitalDigraphSMul H ω h x = h • x := by rfl

/-- Evaluation of `(isoOrbitalDigraphSMul H ω h).symm` acts by `h⁻¹ • x`. -/
@[simp] theorem isoOrbitalDigraphSMul_symm_apply {H : Type*} [Group H] {Ω : Type*} [MulAction H Ω]
    (ω : orbitRel.Quotient H (Ω × Ω)) (h : H) (x : Ω) :
    (isoOrbitalDigraphSMul H ω h).symm x = h⁻¹ • x := by rfl

/-- Acting by `1 : H` induces the identity automorphism of `orbitalDigraph H ω`. -/
@[simp] theorem isoOrbitalDigraphSMul_one (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω]
    (ω : orbitRel.Quotient H (Ω × Ω)) :
    isoOrbitalDigraphSMul H ω 1 = RelIso.refl _ := by
  ext x
  simp

/-- Group multiplication maps contravariantly to `RelIso.trans` of orbital digraph
automorphisms. -/
theorem isoOrbitalDigraphSMul_mul {H : Type*} [Group H] {Ω : Type*} [MulAction H Ω]
    (ω : orbitRel.Quotient H (Ω × Ω)) (g h : H) :
    isoOrbitalDigraphSMul H ω (g * h) =
      (isoOrbitalDigraphSMul H ω h).trans (isoOrbitalDigraphSMul H ω g) := by
  ext x
  simp [mul_smul]

/-- Explicit digraph isomorphism between corresponding orbital digraphs induced by a group
isomorphism `eH : H₁ ≃* H₂` and an action-intertwining bijection `eΩ : Ω₁ ≃ Ω₂`. -/
def isoOrbitalDigraphOfEquiv {H₁ Ω₁ H₂ Ω₂ : Type*} [Group H₁] [MulAction H₁ Ω₁]
    [Group H₂] [MulAction H₂ Ω₂] (eH : H₁ ≃* H₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (h : H₁) (ω : Ω₁), eΩ (h • ω) = eH h • eΩ ω) (p : Ω₁ × Ω₁) :
    (orbitalDigraph H₁ (Quotient.mk'' p)).Iso
      (orbitalDigraph H₂ (Quotient.mk'' (eΩ p.1, eΩ p.2))) where
  toEquiv := eΩ
  map_rel_iff' := by
    intro x y
    rcases p with ⟨x₀, y₀⟩
    simp only [orbitalDigraph_mk_adj_iff_exists]
    refine ⟨fun ⟨h₂, hx, hy⟩ ↦ ⟨eH.symm h₂, ?_, ?_⟩, fun ⟨h₁, hx, hy⟩ ↦ ⟨eH h₁, ?_, ?_⟩⟩
    · apply eΩ.injective
      rw [heq, MulEquiv.apply_symm_apply, hx]
    · apply eΩ.injective
      rw [heq, MulEquiv.apply_symm_apply, hy]
    · rw [← heq, hx]
    · rw [← heq, hy]

/-- The underlying vertex bijection of `isoOrbitalDigraphOfEquiv eH eΩ heq p` is `eΩ`. -/
lemma isoOrbitalDigraphOfEquiv_def {H₁ Ω₁ H₂ Ω₂ : Type*} [Group H₁] [MulAction H₁ Ω₁]
    [Group H₂] [MulAction H₂ Ω₂] (eH : H₁ ≃* H₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (h : H₁) (ω : Ω₁), eΩ (h • ω) = eH h • eΩ ω) (p : Ω₁ × Ω₁) :
    (isoOrbitalDigraphOfEquiv eH eΩ heq p).toEquiv = eΩ := by rfl

/-- Forward evaluation of `isoOrbitalDigraphOfEquiv` coincides with `eΩ`. -/
@[simp] theorem isoOrbitalDigraphOfEquiv_apply {H₁ Ω₁ H₂ Ω₂ : Type*} [Group H₁] [MulAction H₁ Ω₁]
    [Group H₂] [MulAction H₂ Ω₂] (eH : H₁ ≃* H₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (h : H₁) (ω : Ω₁), eΩ (h • ω) = eH h • eΩ ω) (p : Ω₁ × Ω₁) (x : Ω₁) :
    isoOrbitalDigraphOfEquiv eH eΩ heq p x = eΩ x := by rfl

/-- Inverse evaluation of `isoOrbitalDigraphOfEquiv` coincides with `eΩ.symm`. -/
@[simp] theorem isoOrbitalDigraphOfEquiv_symm_apply {H₁ Ω₁ H₂ Ω₂ : Type*} [Group H₁]
    [MulAction H₁ Ω₁] [Group H₂] [MulAction H₂ Ω₂] (eH : H₁ ≃* H₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (h : H₁) (ω : Ω₁), eΩ (h • ω) = eH h • eΩ ω) (p : Ω₁ × Ω₁) (y : Ω₂) :
    (isoOrbitalDigraphOfEquiv eH eΩ heq p).symm y = eΩ.symm y := by rfl

end OrbitalDigraph

end PaperLib.Digraph

/-! ### 3. Directed Higman's criterion and directed orbital diameter -/

namespace PaperLib.MulAction

open _root_.MulAction

section OrbitalDigraphTransport

/-- Permutation equivalence `IsPermActionEquiv H₁ Ω₁ H₂ Ω₂` yields a carrier bijection transporting
every orbital digraph of `(H₁, Ω₁)` isomorphically to the corresponding orbital digraph of
`(H₂, Ω₂)`. -/
theorem IsPermActionEquiv.exists_iso_orbitalDigraph {H₁ Ω₁ H₂ Ω₂ : Type*} [Group H₁]
    [MulAction H₁ Ω₁] [Group H₂] [MulAction H₂ Ω₂] (h : IsPermActionEquiv H₁ Ω₁ H₂ Ω₂) :
    ∃ eΩ : Ω₁ ≃ Ω₂, ∀ p : Ω₁ × Ω₁,
      Nonempty ((Digraph.orbitalDigraph H₁ (Quotient.mk'' p)).Iso
        (Digraph.orbitalDigraph H₂ (Quotient.mk'' (eΩ p.1, eΩ p.2)))) :=
  let ⟨eH, eΩ, heq⟩ := (isPermActionEquiv_iff H₁ Ω₁ H₂ Ω₂).mp h
  ⟨eΩ, fun p ↦ ⟨Digraph.isoOrbitalDigraphOfEquiv eH eΩ heq p⟩⟩

/-- Whenever `PaperLib.Digraph.orbitalDigraph H ω` is strongly connected, its inclusive underlying
simple graph is connected. -/
theorem connected_toSimpleGraphInclusive_orbitalDigraph {H : Type*} [Group H] {Ω : Type*}
    [MulAction H Ω] {ω : orbitRel.Quotient H (Ω × Ω)}
    (hsc : (Digraph.orbitalDigraph H ω).IsStronglyConnected) :
    (Digraph.orbitalDigraph H ω).toSimpleGraphInclusive.Connected :=
  have : Nonempty Ω := ⟨ω.out.1⟩
  Digraph.IsStronglyConnected.connected_toSimpleGraphInclusive hsc

/-- On a finite carrier `Ω`, whenever `PaperLib.Digraph.orbitalDigraph H ω` is strongly connected,
the undirected diameter of `(PaperLib.Digraph.orbitalDigraph H ω).toSimpleGraphInclusive` is at
most the directed diameter `(PaperLib.Digraph.orbitalDigraph H ω).diam`. -/
theorem diam_toSimpleGraphInclusive_orbitalDigraph_le {H : Type*} [Group H] {Ω : Type*}
    [MulAction H Ω] [Finite Ω] {ω : orbitRel.Quotient H (Ω × Ω)}
    (hsc : (Digraph.orbitalDigraph H ω).IsStronglyConnected) :
    (Digraph.orbitalDigraph H ω).toSimpleGraphInclusive.diam ≤ (Digraph.orbitalDigraph H ω).diam :=
  Digraph.IsStronglyConnected.diam_toSimpleGraphInclusive_le hsc

end OrbitalDigraphTransport

section HigmansCriterion

private lemma reflTransGen_orbitalDigraph_smul {H : Type*} [Group H] {Ω : Type*} [MulAction H Ω]
    {ω : orbitRel.Quotient H (Ω × Ω)} (g : H) {u v : Ω}
    (h : ReflTransGen (Digraph.orbitalDigraph H ω).Adj u v) :
    ReflTransGen (Digraph.orbitalDigraph H ω).Adj (g • u) (g • v) := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    exact ih.tail ((Digraph.isoOrbitalDigraphSMul H ω g).map_rel_iff.mpr hadj)

private lemma reflTransGen_iterate_of_forall_adj {Ω : Type*} {R : Ω → Ω → Prop} {f : Ω → Ω}
    (hf : ∀ w, R w (f w)) : ∀ (n : ℕ) (z : Ω), ReflTransGen R z (f^[n] z)
  | 0, _ => .refl
  | n + 1, z => (reflTransGen_iterate_of_forall_adj hf n (f z)).head (hf z)

/-- **Directed Higman's criterion**: a group action of `H` on a finite type `Ω` is preprimitive if
and only if `H` acts pretransitively on `Ω` and every nondiagonal orbital digraph
`PaperLib.Digraph.orbitalDigraph H (Quotient.mk'' (x, y))` (`x ≠ y`) is strongly connected. -/
theorem isPreprimitive_iff_forall_orbitalDigraph_isStronglyConnected (H Ω : Type*) [Group H]
    [MulAction H Ω] [Finite Ω] :
    IsPreprimitive H Ω ↔
      IsPretransitive H Ω ∧
        ∀ x y : Ω, x ≠ y →
          (Digraph.orbitalDigraph H (Quotient.mk'' (x, y))).IsStronglyConnected := by
  refine ⟨fun hprim ↦ ⟨hprim.toIsPretransitive, fun x₀ y₀ hxy ↦ ?_⟩, fun ⟨htrans, hsc⟩ ↦ ?_⟩
  · have : IsPretransitive H Ω := hprim.toIsPretransitive
    let D : Digraph Ω := Digraph.orbitalDigraph H (Quotient.mk'' (x₀, y₀))
    have hloop : D.IsLoopless := Digraph.isLoopless_orbitalDigraph_mk_iff.mpr hxy
    let C : Ω → Set Ω := fun a ↦ {w : Ω | ReflTransGen D.Adj a w ∧ ReflTransGen D.Adj w a}
    have hC_smul : ∀ (g : H) (a : Ω), g • C a = C (g • a) := by
      intro g a
      ext z
      refine ⟨fun ⟨w, ⟨h1, h2⟩, hgw⟩ ↦ hgw ▸
          ⟨reflTransGen_orbitalDigraph_smul g h1, reflTransGen_orbitalDigraph_smul g h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨g⁻¹ • z, ⟨?_, ?_⟩, smul_inv_smul g z⟩⟩
      · simpa only [inv_smul_smul] using reflTransGen_orbitalDigraph_smul g⁻¹ h1
      · simpa only [inv_smul_smul] using reflTransGen_orbitalDigraph_smul g⁻¹ h2
    have hC_eq : ∀ {a₁ a₂ z : Ω}, z ∈ C a₁ → z ∈ C a₂ → C a₁ = C a₂ := by
      intro a₁ a₂ z ⟨ha₁z, hza₁⟩ ⟨ha₂z, hza₂⟩
      ext w
      exact ⟨fun ⟨ha₁w, hwa₁⟩ ↦ ⟨ha₂z.trans (hza₁.trans ha₁w), hwa₁.trans (ha₁z.trans hza₂)⟩,
        fun ⟨ha₂w, hwa₂⟩ ↦ ⟨ha₁z.trans (hza₂.trans ha₂w), hwa₂.trans (ha₂z.trans hza₁)⟩⟩
    have hC_block : ∀ a : Ω, IsBlock H (C a) := fun a ↦
      isBlock_iff_smul_eq_of_nonempty.mpr fun g ⟨z, hz1, hz2⟩ ↦ by
        rw [hC_smul] at hz1 ⊢
        exact hC_eq hz1 hz2
    have hout : ∀ w : Ω, ∃ w' : Ω, D.Adj w w' := fun w ↦ by
      obtain ⟨g, rfl⟩ := exists_smul_eq H x₀ w
      exact ⟨g • y₀, (Digraph.orbitalDigraph_mk_adj_iff_exists H x₀ y₀ _ _).mpr ⟨g, rfl, rfl⟩⟩
    choose f hf using hout
    obtain ⟨i, j, hij_ne, hij_eq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ f^[n] x₀)
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hij_eq.symm (hij_ne.lt_or_gt.resolve_left hij)
    let a : Ω := f^[i] x₀
    let b : Ω := f a
    have hab_adj : D.Adj a b := hf a
    have hab_ne : a ≠ b := hloop.ne_of_adj hab_adj
    have hba_reach : ReflTransGen D.Adj b a := by
      have hk : f^[j - i - 1] b = a := by
        have hj : j - i - 1 + (i + 1) = j := by omega
        calc
          f^[j - i - 1] (f (f^[i] x₀))
              = f^[j - i - 1] (f^[i + 1] x₀) := by rw [Function.iterate_succ_apply']
          _ = f^[j - i - 1 + (i + 1)] x₀ := (Function.iterate_add_apply f _ _ x₀).symm
          _ = f^[j] x₀ := by rw [hj]
          _ = a := hij_eq.symm
      exact hk ▸ reflTransGen_iterate_of_forall_adj hf (j - i - 1) b
    have huniv : C a = Set.univ := (hC_block a).subsingleton_or_eq_univ.resolve_left
      fun hsub ↦ hab_ne (hsub ⟨.refl, .refl⟩ ⟨.single hab_adj, hba_reach⟩)
    intro u v
    exact (huniv.symm ▸ Set.mem_univ u).2.trans (huniv.symm ▸ Set.mem_univ v).1
  · refine { toIsPretransitive := htrans, isTrivialBlock_of_isBlock := fun {B} hB ↦ ?_ }
    rw [IsTrivialBlock, or_iff_not_imp_left]
    intro hnsub
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := Set.not_subsingleton_iff.mp hnsub
    have hclosed :
        ∀ {u v : Ω}, (Digraph.orbitalDigraph H (Quotient.mk'' (x₀, y₀))).Adj u v →
          u ∈ B → v ∈ B := by
      intro u v huv hu
      obtain ⟨g, rfl, rfl⟩ := (Digraph.orbitalDigraph_mk_adj_iff_exists H x₀ y₀ u v).mp huv
      exact (isBlock_iff_smul_eq_of_mem.mp hB hx₀ hu) ▸ Set.smul_mem_smul_set hy₀
    refine Set.eq_univ_of_forall fun w ↦ ?_
    have hw : ReflTransGen (Digraph.orbitalDigraph H (Quotient.mk'' (x₀, y₀))).Adj x₀ w :=
      hsc x₀ y₀ hxy x₀ w
    induction hw with
    | refl => exact hx₀
    | tail _ hadj ih => exact hclosed hadj ih

/-- **Directed Higman's criterion (orbital-quotient form)**: a group action of `H` on a finite
type `Ω` is preprimitive if and only if `H` acts pretransitively on `Ω` and every loopless
orbital digraph `PaperLib.Digraph.orbitalDigraph H ω` is strongly connected. -/
theorem isPreprimitive_iff_forall_isLoopless_orbitalDigraph_isStronglyConnected (H Ω : Type*)
    [Group H] [MulAction H Ω] [Finite Ω] :
    IsPreprimitive H Ω ↔
      IsPretransitive H Ω ∧
        ∀ ω : orbitRel.Quotient H (Ω × Ω),
          (Digraph.orbitalDigraph H ω).IsLoopless →
            (Digraph.orbitalDigraph H ω).IsStronglyConnected := by
  rw [isPreprimitive_iff_forall_orbitalDigraph_isStronglyConnected]
  refine and_congr_right fun _ ↦ ⟨fun h ω hloop ↦ ?_, fun h x y hxy ↦
    h (Quotient.mk'' (x, y)) (Digraph.isLoopless_orbitalDigraph_mk_iff.mpr hxy)⟩
  induction ω using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨x, y⟩
    exact h x y (Digraph.isLoopless_orbitalDigraph_mk_iff.mp hloop)

/-- Every nondiagonal orbital digraph of a preprimitive group action on a finite type is strongly
connected. -/
theorem IsPreprimitive.isStronglyConnected_orbitalDigraph {H Ω : Type*} [Group H] [MulAction H Ω]
    [Finite Ω] (h : IsPreprimitive H Ω) {x y : Ω} (hxy : x ≠ y) :
    (Digraph.orbitalDigraph H (Quotient.mk'' (x, y))).IsStronglyConnected :=
  ((isPreprimitive_iff_forall_orbitalDigraph_isStronglyConnected H Ω).mp h).2 x y hxy

/-- Every loopless orbital digraph of a preprimitive group action on a finite type is strongly
connected. -/
theorem IsPreprimitive.isStronglyConnected_orbitalDigraph_of_isLoopless {H Ω : Type*} [Group H]
    [MulAction H Ω] [Finite Ω] (h : IsPreprimitive H Ω) {ω : orbitRel.Quotient H (Ω × Ω)}
    (hω : (Digraph.orbitalDigraph H ω).IsLoopless) :
    (Digraph.orbitalDigraph H ω).IsStronglyConnected :=
  ((isPreprimitive_iff_forall_isLoopless_orbitalDigraph_isStronglyConnected H Ω).mp h).2 ω hω

/-- Under a preprimitive group action on a finite type `Ω`, the inclusive underlying simple graph
of every nondiagonal orbital digraph is connected. -/
theorem IsPreprimitive.connected_toSimpleGraphInclusive_orbitalDigraph {H Ω : Type*} [Group H]
    [MulAction H Ω] [Finite Ω] (h : IsPreprimitive H Ω) {x y : Ω} (hxy : x ≠ y) :
    (Digraph.orbitalDigraph H (Quotient.mk'' (x, y))).toSimpleGraphInclusive.Connected :=
  PaperLib.MulAction.connected_toSimpleGraphInclusive_orbitalDigraph
    (IsPreprimitive.isStronglyConnected_orbitalDigraph h hxy)

/-- Under a preprimitive group action on a finite type `Ω`, the undirected diameter of every
nondiagonal orbital digraph is at most its directed diameter. -/
theorem IsPreprimitive.diam_toSimpleGraphInclusive_orbitalDigraph_le {H Ω : Type*} [Group H]
    [MulAction H Ω] [Finite Ω] (h : IsPreprimitive H Ω) {x y : Ω} (hxy : x ≠ y) :
    (Digraph.orbitalDigraph H (Quotient.mk'' (x, y))).toSimpleGraphInclusive.diam ≤
      (Digraph.orbitalDigraph H (Quotient.mk'' (x, y))).diam :=
  PaperLib.MulAction.diam_toSimpleGraphInclusive_orbitalDigraph_le
    (IsPreprimitive.isStronglyConnected_orbitalDigraph h hxy)

end HigmansCriterion

section OrbitalDiameter

/-- The *directed orbital diameter* of a group `H` acting on `Ω`, defined as the supremum in `ℕ` of
the directed diameters `(PaperLib.Digraph.orbitalDigraph H ω).diam` over all loopless orbitals
`ω`. -/
noncomputable def orbitalDiam (H Ω : Type*) [Group H] [MulAction H Ω] : ℕ :=
  sSup {(Digraph.orbitalDigraph H ω).diam |
    ω ∈ {ω : orbitRel.Quotient H (Ω × Ω) | (Digraph.orbitalDigraph H ω).IsLoopless}}

/-- Definitional unfolding of `PaperLib.MulAction.orbitalDiam`. -/
lemma orbitalDiam_def (H Ω : Type*) [Group H] [MulAction H Ω] :
    orbitalDiam H Ω =
      sSup {(Digraph.orbitalDigraph H ω).diam |
        ω ∈ {ω : orbitRel.Quotient H (Ω × Ω) | (Digraph.orbitalDigraph H ω).IsLoopless}} := by
  rfl

/-- Pair-indexed characterization of `PaperLib.MulAction.orbitalDiam`: it equals the supremum of
directed diameters `(PaperLib.Digraph.orbitalDigraph H (Quotient.mk'' p)).diam` over all
nondiagonal pairs `p.1 ≠ p.2`. -/
theorem orbitalDiam_eq_sSup_pairs (H Ω : Type*) [Group H] [MulAction H Ω] :
    orbitalDiam H Ω =
      sSup {(Digraph.orbitalDigraph H (Quotient.mk'' p)).diam | p ∈ {q : Ω × Ω | q.1 ≠ q.2}} := by
  rw [orbitalDiam_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ω, hω, hEq⟩ ↦ ?_, fun ⟨p, hp, hEq⟩ ↦
    ⟨Quotient.mk'' p, Digraph.isLoopless_orbitalDigraph_mk_iff.mpr hp, hEq⟩⟩
  induction ω using Quotient.inductionOn with
  | h p => exact ⟨p, Digraph.isLoopless_orbitalDigraph_mk_iff.mp hω, hEq⟩

/-- On a subsingleton carrier `Ω`, there are no nondiagonal pairs and `orbitalDiam H Ω = 0`. -/
@[simp] theorem orbitalDiam_eq_zero_of_subsingleton (H Ω : Type*) [Group H] [MulAction H Ω]
    [Subsingleton Ω] : orbitalDiam H Ω = 0 := by
  have hempty :
      {(Digraph.orbitalDigraph H (Quotient.mk'' p)).diam | p ∈ {q : Ω × Ω | q.1 ≠ q.2}} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun p hp ↦ (hp (Subsingleton.elim p.1 p.2)).elim
  rw [orbitalDiam_eq_sSup_pairs, hempty]
  simp

/-- On a finite carrier `Ω`, every nondiagonal orbital digraph
`PaperLib.Digraph.orbitalDigraph H (Quotient.mk'' (x, y))` (`x ≠ y`) has directed diameter at most
`orbitalDiam H Ω`. -/
theorem diam_orbitalDigraph_le_orbitalDiam (H : Type*) [Group H] {Ω : Type*} [MulAction H Ω]
    [Finite Ω] {x y : Ω} (hxy : x ≠ y) :
    (Digraph.orbitalDigraph H (Quotient.mk'' (x, y))).diam ≤ orbitalDiam H Ω := by
  rw [orbitalDiam_eq_sSup_pairs]
  let S : Set ℕ :=
    {(Digraph.orbitalDigraph H (Quotient.mk'' p)).diam | p ∈ {q : Ω × Ω | q.1 ≠ q.2}}
  have hfin : S.Finite :=
    (Set.toFinite {q : Ω × Ω | q.1 ≠ q.2}).image
      (fun p ↦ (Digraph.orbitalDigraph H (Quotient.mk'' p)).diam)
  exact le_csSup hfin.bddAbove ⟨(x, y), hxy, rfl⟩

/-- On a finite carrier `Ω`, every loopless orbital digraph `PaperLib.Digraph.orbitalDigraph H ω`
has directed diameter at most `orbitalDiam H Ω`. -/
theorem diam_orbitalDigraph_le_orbitalDiam_of_isLoopless (H : Type*) [Group H] {Ω : Type*}
    [MulAction H Ω] [Finite Ω] {ω : orbitRel.Quotient H (Ω × Ω)}
    (hω : (Digraph.orbitalDigraph H ω).IsLoopless) :
    (Digraph.orbitalDigraph H ω).diam ≤ orbitalDiam H Ω := by
  induction ω using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨x, y⟩
    exact diam_orbitalDigraph_le_orbitalDiam H (Digraph.isLoopless_orbitalDigraph_mk_iff.mp hω)

/-- Upper-bound characterization of `PaperLib.MulAction.orbitalDiam` on a finite carrier `Ω`. -/
theorem orbitalDiam_le_iff {H Ω : Type*} [Group H] [MulAction H Ω] [Finite Ω] {B : ℕ} :
    orbitalDiam H Ω ≤ B ↔
      ∀ x y : Ω, x ≠ y → (Digraph.orbitalDigraph H (Quotient.mk'' (x, y))).diam ≤ B := by
  refine ⟨fun h x y hxy ↦ (diam_orbitalDigraph_le_orbitalDiam H hxy).trans h, fun h ↦ ?_⟩
  rw [orbitalDiam_eq_sSup_pairs]
  let S : Set ℕ :=
    {(Digraph.orbitalDigraph H (Quotient.mk'' p)).diam | p ∈ {q : Ω × Ω | q.1 ≠ q.2}}
  rcases S.eq_empty_or_nonempty with hS | hSne
  · change sSup S ≤ B
    rw [hS]
    simp
  · exact csSup_le hSne (by rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; exact h x y hxy)

/-- Permutationally equivalent group actions have equal directed orbital diameters. -/
theorem IsPermActionEquiv.orbitalDiam_eq {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁] [MulAction G₁ Ω₁]
    [Group G₂] [MulAction G₂ Ω₂] (h : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    orbitalDiam G₁ Ω₁ = orbitalDiam G₂ Ω₂ := by
  obtain ⟨eG, eΩ, heq⟩ := (isPermActionEquiv_iff G₁ Ω₁ G₂ Ω₂).mp h
  rw [orbitalDiam_eq_sSup_pairs, orbitalDiam_eq_sSup_pairs]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp, hEq⟩ ↦ ⟨(eΩ p.1, eΩ p.2), eΩ.injective.ne hp,
    hEq ▸ (Digraph.isoOrbitalDigraphOfEquiv eG eΩ heq p).diam_eq⟩, fun ⟨q, hq, hEq⟩ ↦ ?_⟩
  let p : Ω₁ × Ω₁ := (eΩ.symm q.1, eΩ.symm q.2)
  refine ⟨p, eΩ.symm.injective.ne hq, hEq ▸ ?_⟩
  simpa only [p, Equiv.apply_symm_apply] using
    (Digraph.isoOrbitalDigraphOfEquiv eG eΩ heq p).diam_eq.symm

end OrbitalDiameter

/-! ### 4. Concrete finite witnesses -/

section Witnesses

/-- The symmetric group `Equiv.Perm (Fin 3)` acting naturally on `Fin 3` has directed orbital
diameter `1`, since every nondiagonal orbital digraph is the complete loopless digraph. -/
theorem orbitalDiam_perm_fin_three : orbitalDiam (Equiv.Perm (Fin 3)) (Fin 3) = 1 := by
  have hadj_of_ne : ∀ {x y u v : Fin 3}, x ≠ y → u ≠ v →
      (Digraph.orbitalDigraph (Equiv.Perm (Fin 3)) (Quotient.mk'' (x, y))).Adj u v := by
    intro x y u v hxy huv
    rw [Digraph.orbitalDigraph_mk_adj_iff_exists]
    let σ : Equiv.Perm (Fin 3) :=
      (Equiv.swap x u).trans (Equiv.swap (Equiv.swap x u y) v)
    refine ⟨σ, ?_, ?_⟩
    · dsimp only [σ, Equiv.Perm.smul_def, Equiv.trans_apply]
      have h1 : Equiv.swap x u x = u := Equiv.swap_apply_left x u
      have h2 : Equiv.swap x u y ≠ u := by
        intro hEq
        exact hxy.symm ((Equiv.swap x u).injective (hEq.trans h1.symm))
      rw [h1, Equiv.swap_apply_of_ne_of_ne h2.symm huv]
    · dsimp only [σ, Equiv.Perm.smul_def, Equiv.trans_apply]
      exact Equiv.swap_apply_left _ _
  have hsc : ∀ {x y : Fin 3}, x ≠ y →
      (Digraph.orbitalDigraph (Equiv.Perm (Fin 3)) (Quotient.mk'' (x, y))).IsStronglyConnected := by
    intro x y hxy u v
    by_cases huv : u = v
    · subst huv
      exact .refl
    · exact .single (hadj_of_ne hxy huv)
  refine le_antisymm ?_ ?_
  · rw [orbitalDiam_le_iff]
    intro x y hxy
    rw [(hsc hxy).diam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · exact (hsc hxy).dist_le_of_adj (hadj_of_ne hxy huv)
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hpos :
        0 < (Digraph.orbitalDigraph (Equiv.Perm (Fin 3))
          (Quotient.mk'' ((0 : Fin 3), 1))).dist 0 1 :=
      (hsc h01).dist_pos_of_ne h01
    have hle1 :
        (Digraph.orbitalDigraph (Equiv.Perm (Fin 3))
          (Quotient.mk'' ((0 : Fin 3), 1))).dist 0 1 ≤
        (Digraph.orbitalDigraph (Equiv.Perm (Fin 3))
          (Quotient.mk'' ((0 : Fin 3), 1))).diam :=
      (hsc h01).dist_le_diam 0 1
    have hle2 :
        (Digraph.orbitalDigraph (Equiv.Perm (Fin 3))
          (Quotient.mk'' ((0 : Fin 3), 1))).diam ≤
          orbitalDiam (Equiv.Perm (Fin 3)) (Fin 3) :=
      diam_orbitalDigraph_le_orbitalDiam (Equiv.Perm (Fin 3)) h01
    omega

/-- The regular cyclic group `Multiplicative (ZMod 3)` acting by translation on `ZMod 3` has
directed orbital diameter `2`. -/
theorem orbitalDiam_multiplicative_zmod_three :
    orbitalDiam (Multiplicative (ZMod 3)) (ZMod 3) = 2 := by
  have hadj_iff : ∀ (x₀ y₀ u v : ZMod 3),
      (Digraph.orbitalDigraph (Multiplicative (ZMod 3)) (Quotient.mk'' (x₀, y₀))).Adj u v ↔
        v = u + (y₀ - x₀) := by
    intro x₀ y₀ u v
    rw [Digraph.orbitalDigraph_mk_adj_iff_exists]
    refine ⟨fun ⟨g, hg1, hg2⟩ ↦ ?_, fun h ↦ ⟨Multiplicative.ofAdd (u - x₀), ?_, ?_⟩⟩
    · change Multiplicative.toAdd g + x₀ = u at hg1
      change Multiplicative.toAdd g + y₀ = v at hg2
      rw [← hg1, ← hg2]
      abel
    · change (u - x₀) + x₀ = u
      abel
    · change (u - x₀) + y₀ = v
      rw [h]
      abel
  have hcases : ∀ (d u v : ZMod 3), d ≠ 0 → v = u ∨ v = u + d ∨ v = u + d + d := by
    decide
  have hsc : ∀ {x₀ y₀ : ZMod 3}, x₀ ≠ y₀ →
      (Digraph.orbitalDigraph (Multiplicative (ZMod 3))
        (Quotient.mk'' (x₀, y₀))).IsStronglyConnected := by
    intro x₀ y₀ hxy u v
    have hd : y₀ - x₀ ≠ 0 := sub_ne_zero.mpr hxy.symm
    rcases hcases (y₀ - x₀) u v hd with rfl | rfl | rfl
    · exact .refl
    · exact ReflTransGen.single ((hadj_iff x₀ y₀ u (u + (y₀ - x₀))).mpr rfl)
    · exact (ReflTransGen.single ((hadj_iff x₀ y₀ u (u + (y₀ - x₀))).mpr rfl)).tail
        ((hadj_iff x₀ y₀ (u + (y₀ - x₀)) (u + (y₀ - x₀) + (y₀ - x₀))).mpr rfl)
  refine le_antisymm ?_ ?_
  · rw [orbitalDiam_le_iff]
    intro x₀ y₀ hxy
    rw [(hsc hxy).diam_le_iff]
    intro u v
    have hd : y₀ - x₀ ≠ 0 := sub_ne_zero.mpr hxy.symm
    rcases hcases (y₀ - x₀) u v hd with rfl | rfl | rfl
    · simp
    · exact ((hsc hxy).dist_le_of_adj ((hadj_iff x₀ y₀ u (u + (y₀ - x₀))).mpr rfl)).trans
        (by decide)
    · have h1 := (hsc hxy).dist_le_of_adj ((hadj_iff x₀ y₀ u (u + (y₀ - x₀))).mpr rfl)
      have h2 := (hsc hxy).dist_le_of_adj
        ((hadj_iff x₀ y₀ (u + (y₀ - x₀)) (u + (y₀ - x₀) + (y₀ - x₀))).mpr rfl)
      have htri := (hsc hxy).dist_triangle u (u + (y₀ - x₀)) (u + (y₀ - x₀) + (y₀ - x₀))
      omega
  · have h01 : (0 : ZMod 3) ≠ 1 := by decide
    let D := Digraph.orbitalDigraph (Multiplicative (ZMod 3)) (Quotient.mk'' ((0 : ZMod 3), 1))
    have hDsc : D.IsStronglyConnected := hsc h01
    have hne0 : D.dist 0 2 ≠ 0 := fun h0 ↦ by
      have hEq : (0 : ZMod 3) = 2 := hDsc.dist_eq_zero_iff.mp h0
      revert hEq
      decide
    have hne1 : D.dist 0 2 ≠ 1 := fun h1 ↦ by
      have hadj : D.Adj 0 2 := (hDsc.dist_eq_one_iff.mp h1).1
      rw [hadj_iff] at hadj
      revert hadj
      decide
    have hle1 : D.dist 0 2 ≤ D.diam := hDsc.dist_le_diam 0 2
    have hle2 : D.diam ≤ orbitalDiam (Multiplicative (ZMod 3)) (ZMod 3) :=
      diam_orbitalDigraph_le_orbitalDiam (Multiplicative (ZMod 3)) h01
    omega

end Witnesses

end PaperLib.MulAction
