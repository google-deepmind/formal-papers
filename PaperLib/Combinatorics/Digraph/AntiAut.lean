module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.BipartiteCycle

/-!
# Digraph Anti-Automorphisms, SCC Symmetry, Cycle Containment, and Rank–Block Condensation

This module develops anti-automorphisms of directed graphs (`Digraph V`, permitting self-loops
unless excluded explicitly), their order-reversing action on strongly connected components,
containment and reversal of directed cycles inside SCCs, and a general rank–block condensation
criterion for certifying acyclicity, singleton SCCs, and cycle localization:

1. **Digraph anti-automorphisms and involutive anti-automorphisms**:
   canonical `Digraph.AntiAut` (`D.Iso D.reverse`), involutivity predicate
   `Digraph.AntiAut.IsInvolutive`, adjacency/reachability reversal laws, inverse anti-automorphism
   `Digraph.AntiAut.symmAntiAut`, automorphism composition `Digraph.AntiAut.compIso`, and finite
   outdegree–indegree swap laws (`Digraph.AntiAut.outDegree_eq_inDegree`,
   `Digraph.AntiAut.inDegree_eq_outDegree`).
2. **Action of isomorphisms and anti-automorphisms on SCCs**:
   reachability preservation and component order isomorphism `Digraph.Iso.sccOrderIso` for general
   digraph isomorphisms, and the order-reversing component bijection `Digraph.AntiAut.sccEquiv`
   for anti-automorphisms with carrier, finite-set, cardinality, and involutivity laws.
3. **SCC containment of directed cycles and cycle reversal**:
   vertex containment of `IsDirectedCycle` and `IndexedCycle` within a single SCC with finite
   length bounds, extraction of a length `≥ 2` directed cycle inside every nontrivial SCC
   (`Digraph.SCC.exists_isDirectedCycle_of_nontrivial`), and cycle reversal under
   anti-automorphisms (`Digraph.IsDirectedCycle.reverse_map_antiAut`,
   `Digraph.AntiAut.indexedCycleEquiv`).
4. **Rank–block condensation criterion**:
   strictly decreasing rank acyclicity certification (`Digraph.isAcyclic_of_lt_of_adj`),
   consequences for SCCs and cycles (`Digraph.IsAcyclic.toSCC_eq_iff`,
   `Digraph.IsAcyclic.not_isDirectedCycle`, `Digraph.IsAcyclic.card_scc_eq_card`), and the
   rank-or-block monotonicity, SCC-localization, singleton-SCC, and cycle-localization theorems
   (`Digraph.le_of_reflTransGen_of_adj_rank_or_block`,
   `Digraph.eq_of_toSCC_eq_of_adj_rank_or_block`,
   `Digraph.toSCC_eq_iff_of_block_eq_none`, `Digraph.mem_block_of_isDirectedCycle`).
5. **Non-vacuity and non-tautology witnesses on `Fin 3`**:
   an explicit involutive anti-automorphism of `directedCycle 3` (`1 ↔ 2` fixing `0`),
   nonexistence of anti-automorphisms for `outStarFinThree`, and rank-certified acyclicity of
   `outStarFinThree`.

## Main declarations

- `Digraph.AntiAut`, `Digraph.AntiAut.IsInvolutive`, `Digraph.AntiAut.map_rel_iff`,
  `Digraph.AntiAut.map_rel_iff_symm`, `Digraph.AntiAut.bijective`,
  `Digraph.AntiAut.reflTransGen_iff`, `Digraph.AntiAut.transGen_iff`,
  `Digraph.AntiAut.symmAntiAut`, `Digraph.AntiAut.compIso`,
  `Digraph.AntiAut.outDegree_eq_inDegree`, `Digraph.AntiAut.inDegree_eq_outDegree`
- `Digraph.Iso.toSCC_le_iff`, `Digraph.Iso.toSCC_eq_iff`, `Digraph.Iso.sccOrderIso`,
  `Digraph.Iso.carrier_sccOrderIso`, `Digraph.Iso.finset_sccOrderIso`,
  `Digraph.Iso.card_finset_sccOrderIso`, `Digraph.AntiAut.toSCC_le_iff`,
  `Digraph.AntiAut.toSCC_eq_iff`, `Digraph.AntiAut.sccEquiv`, `Digraph.AntiAut.sccEquiv_le_iff`,
  `Digraph.AntiAut.carrier_sccEquiv`, `Digraph.AntiAut.finset_sccEquiv`,
  `Digraph.AntiAut.card_finset_sccEquiv`, `Digraph.AntiAut.IsInvolutive.sccEquiv_involutive`
- `Digraph.IsDirectedCycle.toSCC_eq_of_mem`, `Digraph.IsDirectedCycle.exists_scc_subset`,
  `Digraph.IsDirectedCycle.length_le_card_scc_finset`, `Digraph.IndexedCycle.toSCC_eq`,
  `Digraph.IndexedCycle.length_le_card_scc_finset`,
  `Digraph.SCC.exists_isDirectedCycle_of_nontrivial`,
  `Digraph.IsDirectedCycle.reverse_map_antiAut`, `Digraph.AntiAut.indexedCycleEquiv`
- `Digraph.isAcyclic_of_lt_of_adj`, `Digraph.IsAcyclic.toSCC_eq_iff`,
  `Digraph.IsAcyclic.not_isDirectedCycle`, `Digraph.IsAcyclic.card_scc_eq_card`,
  `Digraph.le_of_reflTransGen_of_adj_rank_or_block`,
  `Digraph.eq_of_toSCC_eq_of_adj_rank_or_block`, `Digraph.toSCC_eq_iff_of_block_eq_none`,
  `Digraph.mem_block_of_isDirectedCycle`
- `Digraph.directedCycleThreeAntiAut`, `Digraph.exists_involutive_antiAut_directedCycle_fin3`,
  `Digraph.not_nonempty_antiAut_outStarFinThree`, `Digraph.isAcyclic_outStarFinThree`

## References

* Terry Easlick, *Computer-Assisted Results for $n$-Sided Non-Transitive Dice Taking Face Values
  in $[n]$*, arXiv:2610.40321 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Digraph Anti-Automorphisms and Involutions -/

section IsoReachability
variable {V W : Type*}

/-- Digraph isomorphisms preserve and reflect reflexive-transitive reachability. -/
theorem Iso.reflTransGen_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V} :
    ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · intro h
    have hback : ∀ {x y : W}, ReflTransGen E.Adj x y → ReflTransGen D.Adj (φ.symm x) (φ.symm y) :=
      fun hxy ↦ by
        induction hxy with
        | refl => exact .refl
        | tail _ hab ih => exact ih.tail (φ.symm.map_rel_iff.mpr hab)
    simpa [φ.symm_apply_apply] using hback h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail (φ.map_rel_iff.mpr hab)

/-- Digraph isomorphisms preserve and reflect positive-length transitive reachability. -/
theorem Iso.transGen_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V} :
    TransGen E.Adj (φ u) (φ v) ↔ TransGen D.Adj u v := by
  constructor
  · intro h
    have hback : ∀ {x y : W}, TransGen E.Adj x y → TransGen D.Adj (φ.symm x) (φ.symm y) :=
      fun hxy ↦ by
        induction hxy with
        | single hab => exact .single (φ.symm.map_rel_iff.mpr hab)
        | tail _ hab ih => exact ih.tail (φ.symm.map_rel_iff.mpr hab)
    simpa [φ.symm_apply_apply] using hback h
  · intro h
    induction h with
    | single hab => exact .single (φ.map_rel_iff.mpr hab)
    | tail _ hab ih => exact ih.tail (φ.map_rel_iff.mpr hab)

end IsoReachability

section AntiAutomorphisms
variable {V : Type*}

/-- A digraph anti-automorphism of `D` is an isomorphism from `D` to its arc-reversed converse
`D.reverse`. -/
abbrev AntiAut (D : Digraph V) := D.Iso D.reverse

/-- An anti-automorphism `f : D.AntiAut` is involutive if `f (f v) = v` for every vertex `v`. -/
def AntiAut.IsInvolutive {D : Digraph V} (f : D.AntiAut) : Prop := Function.Involutive f

/-- Definitional unfolding of `Digraph.AntiAut.IsInvolutive`. -/
lemma AntiAut.isInvolutive_def {D : Digraph V} (f : D.AntiAut) :
    f.IsInvolutive = Function.Involutive f := rfl

@[simp, grind =] theorem AntiAut.isInvolutive_iff {D : Digraph V} {f : D.AntiAut} :
    f.IsInvolutive ↔ ∀ v : V, f (f v) = v := .rfl

/-- Applying an involutive anti-automorphism twice returns the original vertex. -/
theorem AntiAut.IsInvolutive.apply_apply {D : Digraph V} {f : D.AntiAut} (hf : f.IsInvolutive)
    (v : V) : f (f v) = v := hf v

/-- An involutive anti-automorphism coincides with its own inverse. -/
theorem AntiAut.IsInvolutive.symm_apply {D : Digraph V} {f : D.AntiAut} (hf : f.IsInvolutive)
    (v : V) : f.symm v = f v :=
  f.injective (by rw [f.apply_symm_apply, hf v])

/-- An anti-automorphism reverses every directed arc of `D`. -/
@[simp] theorem AntiAut.map_rel_iff {D : Digraph V} (f : D.AntiAut) {u v : V} :
    D.Adj (f v) (f u) ↔ D.Adj u v :=
  f.map_rel_iff'

/-- The inverse of an anti-automorphism also reverses every directed arc of `D`. -/
theorem AntiAut.map_rel_iff_symm {D : Digraph V} (f : D.AntiAut) {u v : V} :
    D.Adj (f.symm v) (f.symm u) ↔ D.Adj u v :=
  f.symm.map_rel_iff'

/-- Every digraph anti-automorphism is a bijection on vertices. -/
theorem AntiAut.bijective {D : Digraph V} (f : D.AntiAut) : Bijective f := f.toEquiv.bijective

/-- An anti-automorphism reverses reflexive-transitive reachability in `D`. -/
theorem AntiAut.reflTransGen_iff {D : Digraph V} (f : D.AntiAut) {u v : V} :
    ReflTransGen D.Adj (f v) (f u) ↔ ReflTransGen D.Adj u v :=
  (reflTransGen_reverse_iff (D := D)).symm.trans (Iso.reflTransGen_iff f)

/-- An anti-automorphism reverses positive-length transitive reachability in `D`. -/
theorem AntiAut.transGen_iff {D : Digraph V} (f : D.AntiAut) {u v : V} :
    TransGen D.Adj (f v) (f u) ↔ TransGen D.Adj u v :=
  (transGen_reverse_iff (D := D)).symm.trans (Iso.transGen_iff f)

/-- The inverse of an anti-automorphism `f : D.AntiAut`, viewed again as an anti-automorphism of
`D`. -/
def AntiAut.symmAntiAut {D : Digraph V} (f : D.AntiAut) : D.AntiAut where
  toEquiv := f.toEquiv.symm
  map_rel_iff' := by
    intro u v
    exact f.map_rel_iff_symm

/-- Definitional unfolding of `Digraph.AntiAut.symmAntiAut`. -/
lemma AntiAut.symmAntiAut_def {D : Digraph V} (f : D.AntiAut) :
    f.symmAntiAut.toEquiv = f.toEquiv.symm := rfl

@[simp] theorem AntiAut.symmAntiAut_apply {D : Digraph V} (f : D.AntiAut) (v : V) :
    f.symmAntiAut v = f.symm v := rfl

@[simp] theorem AntiAut.symmAntiAut_symm_apply {D : Digraph V} (f : D.AntiAut) (v : V) :
    f.symmAntiAut.symm v = f v := rfl

@[simp] theorem AntiAut.symmAntiAut_symmAntiAut {D : Digraph V} (f : D.AntiAut) :
    f.symmAntiAut.symmAntiAut = f := by
  ext v; rfl

/-- An involutive anti-automorphism equals its own inverse anti-automorphism. -/
theorem AntiAut.IsInvolutive.symmAntiAut_eq {D : Digraph V} {f : D.AntiAut} (hf : f.IsInvolutive) :
    f.symmAntiAut = f := by
  ext v; exact hf.symm_apply v

/-- The composition `v ↦ f (g v)` of two anti-automorphisms of `D` is a digraph automorphism of
`D`. -/
def AntiAut.compIso {D : Digraph V} (f g : D.AntiAut) : D.Iso D where
  toEquiv := g.toEquiv.trans f.toEquiv
  map_rel_iff' := by
    intro u v
    change D.Adj (f (g u)) (f (g v)) ↔ D.Adj u v
    rw [f.map_rel_iff, g.map_rel_iff]

/-- Definitional unfolding of `Digraph.AntiAut.compIso`. -/
lemma AntiAut.compIso_def {D : Digraph V} (f g : D.AntiAut) :
    (f.compIso g).toEquiv = g.toEquiv.trans f.toEquiv := rfl

@[simp] theorem AntiAut.compIso_apply {D : Digraph V} (f g : D.AntiAut) (v : V) :
    f.compIso g v = f (g v) := rfl

@[simp] theorem AntiAut.compIso_symm_apply {D : Digraph V} (f g : D.AntiAut) (v : V) :
    (f.compIso g).symm v = g.symm (f.symm v) := rfl

@[simp] theorem AntiAut.compIso_symmAntiAut {D : Digraph V} (f : D.AntiAut) :
    f.compIso f.symmAntiAut = RelIso.refl D.Adj := by
  ext v; exact f.apply_symm_apply v

@[simp] theorem AntiAut.symmAntiAut_compIso {D : Digraph V} (f : D.AntiAut) :
    f.symmAntiAut.compIso f = RelIso.refl D.Adj := by
  ext v; exact f.symm_apply_apply v

/-- Composing an involutive anti-automorphism with itself yields the identity automorphism. -/
theorem AntiAut.IsInvolutive.compIso_self {D : Digraph V} {f : D.AntiAut} (hf : f.IsInvolutive) :
    f.compIso f = RelIso.refl D.Adj := by
  ext v; exact hf v

/-- On a finite vertex type, an anti-automorphism sends outdegree at `f v` to indegree at `v`. -/
theorem AntiAut.outDegree_eq_inDegree [Fintype V] {D : Digraph V} (f : D.AntiAut) (v : V) :
    D.outDegree (f v) = D.inDegree v := by
  simpa [inDegree_reverse] using f.inDegree_eq v

/-- On a finite vertex type, an anti-automorphism sends indegree at `f v` to outdegree at `v`. -/
theorem AntiAut.inDegree_eq_outDegree [Fintype V] {D : Digraph V} (f : D.AntiAut) (v : V) :
    D.inDegree (f v) = D.outDegree v := by
  simpa [outDegree_reverse] using f.outDegree_eq v

end AntiAutomorphisms

/-! ### Section 2: Action of Isomorphisms and Anti-Automorphisms on SCCs -/

section SCCAction
variable {V W : Type*}

/-- Digraph isomorphisms preserve and reflect the reachability partial order on SCCs. -/
theorem Iso.toSCC_le_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V} :
    E.toSCC (φ u) ≤ E.toSCC (φ v) ↔ D.toSCC u ≤ D.toSCC v := by
  rw [Digraph.toSCC_le_iff, Digraph.toSCC_le_iff, φ.reflTransGen_iff]

/-- Digraph isomorphisms preserve and reflect strong-component equivalence of vertices. -/
theorem Iso.toSCC_eq_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V} :
    E.toSCC (φ u) = E.toSCC (φ v) ↔ D.toSCC u = D.toSCC v := by
  rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff, φ.reflTransGen_iff, φ.reflTransGen_iff]

/-- The order isomorphism `D.SCC ≃o E.SCC` induced by a digraph isomorphism `φ : D.Iso E`. -/
def Iso.sccOrderIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : D.SCC ≃o E.SCC where
  toFun C := Quotient.liftOn C (fun v ↦ E.toSCC (φ v)) fun _ _ h ↦
    φ.toSCC_eq_iff.mpr (Digraph.toSCC_eq_iff.mpr
      ⟨nonempty_arrowWalk_iff_reflTransGen.mp h.1, nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  invFun C := Quotient.liftOn C (fun w ↦ D.toSCC (φ.symm w)) fun _ _ h ↦
    (Iso.toSCC_eq_iff φ.symm).mpr (Digraph.toSCC_eq_iff.mpr
      ⟨nonempty_arrowWalk_iff_reflTransGen.mp h.1, nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  left_inv C := by
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C
    exact congrArg D.toSCC (φ.symm_apply_apply v)
  right_inv C := by
    obtain ⟨w, rfl⟩ := E.toSCC_surjective C
    exact congrArg E.toSCC (φ.apply_symm_apply w)
  map_rel_iff' := by
    intro C₁ C₂
    obtain ⟨u, rfl⟩ := D.toSCC_surjective C₁
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C₂
    exact φ.toSCC_le_iff

@[simp] theorem Iso.sccOrderIso_toSCC {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    φ.sccOrderIso (D.toSCC v) = E.toSCC (φ v) := rfl

@[simp] theorem Iso.sccOrderIso_symm_toSCC {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (w : W) :
    φ.sccOrderIso.symm (E.toSCC w) = D.toSCC (φ.symm w) := rfl

/-- The carrier of `φ.sccOrderIso C` is the image `φ '' C.carrier`. -/
theorem Iso.carrier_sccOrderIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (C : D.SCC) :
    (φ.sccOrderIso C).carrier = φ '' C.carrier := by
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C
  ext w
  simp only [sccOrderIso_toSCC, SCC.mem_carrier, Set.mem_image]
  refine ⟨fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩, ?_⟩
  · exact φ.toSCC_eq_iff.mp (by simpa [φ.apply_symm_apply] using hw)
  · rintro ⟨u, hu, rfl⟩; exact φ.toSCC_eq_iff.mpr hu

/-- On finite vertex types, `(φ.sccOrderIso C).finset` is `C.finset` mapped along `φ`. -/
theorem Iso.finset_sccOrderIso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (C : D.SCC) :
    (φ.sccOrderIso C).finset = C.finset.map φ.toEquiv.toEmbedding := by
  ext w
  simp only [SCC.mem_finset, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  have hmem : w ∈ (φ.sccOrderIso C).carrier ↔ w ∈ φ '' C.carrier := by
    rw [φ.carrier_sccOrderIso C]
  simpa [SCC.mem_carrier, Set.mem_image] using hmem

/-- Digraph isomorphisms preserve the finite vertex cardinality of every SCC. -/
theorem Iso.card_finset_sccOrderIso [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (C : D.SCC) :
    (φ.sccOrderIso C).finset.card = C.finset.card := by
  rw [φ.finset_sccOrderIso C, Finset.card_map]

/-- An anti-automorphism reverses the reachability partial order on SCCs. -/
theorem AntiAut.toSCC_le_iff {D : Digraph V} (f : D.AntiAut) {u v : V} :
    D.toSCC (f v) ≤ D.toSCC (f u) ↔ D.toSCC u ≤ D.toSCC v := by
  rw [Digraph.toSCC_le_iff, Digraph.toSCC_le_iff, f.reflTransGen_iff]

/-- An anti-automorphism preserves and reflects strong-component equivalence of vertices. -/
theorem AntiAut.toSCC_eq_iff {D : Digraph V} (f : D.AntiAut) {u v : V} :
    D.toSCC (f u) = D.toSCC (f v) ↔ D.toSCC u = D.toSCC v := by
  rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff, f.reflTransGen_iff, f.reflTransGen_iff,
    and_comm]

/-- The order-reversing bijection `D.SCC ≃ D.SCC` induced by an anti-automorphism `f : D.AntiAut`,
built by composing `f.sccOrderIso` with `D.sccReverseEquiv`. -/
def AntiAut.sccEquiv {D : Digraph V} (f : D.AntiAut) : D.SCC ≃ D.SCC :=
  f.sccOrderIso.toEquiv.trans D.sccReverseEquiv

/-- Definitional unfolding of `Digraph.AntiAut.sccEquiv`. -/
lemma AntiAut.sccEquiv_def {D : Digraph V} (f : D.AntiAut) :
    f.sccEquiv = f.sccOrderIso.toEquiv.trans D.sccReverseEquiv := rfl

@[simp] theorem AntiAut.sccEquiv_toSCC {D : Digraph V} (f : D.AntiAut) (v : V) :
    f.sccEquiv (D.toSCC v) = D.toSCC (f v) := rfl

@[simp] theorem AntiAut.sccEquiv_symm_toSCC {D : Digraph V} (f : D.AntiAut) (v : V) :
    f.sccEquiv.symm (D.toSCC v) = D.toSCC (f.symm v) := rfl

/-- `f.sccEquiv` reverses the component reachability partial order on `D.SCC`. -/
theorem AntiAut.sccEquiv_le_iff {D : Digraph V} (f : D.AntiAut) {C₁ C₂ : D.SCC} :
    f.sccEquiv C₁ ≤ f.sccEquiv C₂ ↔ C₂ ≤ C₁ := by
  obtain ⟨u, rfl⟩ := D.toSCC_surjective C₁
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C₂
  exact f.toSCC_le_iff

/-- The carrier of `f.sccEquiv C` is the image `f '' C.carrier`. -/
theorem AntiAut.carrier_sccEquiv {D : Digraph V} (f : D.AntiAut) (C : D.SCC) :
    (f.sccEquiv C).carrier = f '' C.carrier := by
  rw [sccEquiv, Equiv.trans_apply, OrderIso.coe_toEquiv, carrier_sccReverseEquiv,
    f.carrier_sccOrderIso C]

/-- On a finite vertex type, `(f.sccEquiv C).finset` is `C.finset` mapped along `f`. -/
theorem AntiAut.finset_sccEquiv [Fintype V] {D : Digraph V} (f : D.AntiAut) (C : D.SCC) :
    (f.sccEquiv C).finset = C.finset.map f.toEquiv.toEmbedding := by
  ext w
  simp only [SCC.mem_finset, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  have hmem : w ∈ (f.sccEquiv C).carrier ↔ w ∈ f '' C.carrier := by
    rw [f.carrier_sccEquiv C]
  simpa [SCC.mem_carrier, Set.mem_image] using hmem

/-- An anti-automorphism preserves the finite vertex cardinality of every SCC. -/
theorem AntiAut.card_finset_sccEquiv [Fintype V] {D : Digraph V} (f : D.AntiAut) (C : D.SCC) :
    (f.sccEquiv C).finset.card = C.finset.card := by
  rw [f.finset_sccEquiv C, Finset.card_map]

/-- An involutive anti-automorphism induces an involutive bijection on `D.SCC`. -/
theorem AntiAut.IsInvolutive.sccEquiv_involutive {D : Digraph V} {f : D.AntiAut}
    (hf : f.IsInvolutive) : Involutive f.sccEquiv := by
  intro C
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C
  simp [hf v]

end SCCAction

/-! ### Section 3: SCC Containment of Directed Cycles and Cycle Reversal -/

section CyclesAndSCCs
variable {V W : Type*}

private lemma reflTransGen_getElem_of_isChain {D : Digraph V} {L : List V}
    (hchain : L.IsChain D.Adj) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    ReflTransGen D.Adj L[i] L[j] := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact .refl
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him; exact .refl
    · exact (ih (by omega) (by omega)).tail (List.isChain_iff_getElem.mp hchain m hj)

/-- All vertices of a directed cycle lie in the same strongly connected component. -/
theorem IsDirectedCycle.toSCC_eq_of_mem {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) : D.toSCC u = D.toSCC v := by
  have htoHead : ∀ w ∈ C, D.toSCC w = D.toSCC (C.head hC.ne_nil) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hpos : 0 < C.length := List.length_pos_iff.mpr hC.ne_nil
    have hfrom : ReflTransGen D.Adj (C.head hC.ne_nil) C[i] := by
      rw [List.head_eq_getElem_zero]
      exact reflTransGen_getElem_of_isChain hC.isChain (Nat.zero_le i) hi
    have hto : ReflTransGen D.Adj C[i] (C.head hC.ne_nil) := by
      have hlast : ReflTransGen D.Adj C[i] (C.getLast hC.ne_nil) := by
        rw [List.getLast_eq_getElem]
        exact reflTransGen_getElem_of_isChain hC.isChain (by omega) (by omega)
      exact hlast.tail hC.adj_getLast_head
    exact toSCC_eq_iff.mpr ⟨hto, hfrom⟩
  exact (htoHead u hu).trans (htoHead v hv).symm

/-- Every directed cycle is contained in the carrier of a single strongly connected component. -/
theorem IsDirectedCycle.exists_scc_subset {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    ∃ C₀ : D.SCC, ∀ v ∈ C, v ∈ C₀.carrier :=
  ⟨D.toSCC (C.head hC.ne_nil), fun _ hv ↦ hC.toSCC_eq_of_mem hv (List.head_mem hC.ne_nil)⟩

/-- On a finite vertex type, the length of any directed cycle containing `v` is bounded above by
the cardinality of `v`'s strongly connected component. -/
theorem IsDirectedCycle.length_le_card_scc_finset [Fintype V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {v : V} (hv : v ∈ C) :
    C.length ≤ (D.toSCC v).finset.card := by
  classical
  rw [← List.toFinset_card_of_nodup hC.nodup]
  exact Finset.card_le_card fun _ hu ↦
    SCC.mem_finset.mpr (hC.toSCC_eq_of_mem (List.mem_toFinset.mp hu) hv)

/-- Any two vertices on an `IndexedCycle` reach one another along `ReflTransGen D.Adj`. -/
theorem IndexedCycle.reflTransGen {D : Digraph V} {t : ℕ} (C : D.IndexedCycle t) (i j : Fin t) :
    ReflTransGen D.Adj (C.vertex i) (C.vertex j) := by
  have ht : 0 < t := Nat.zero_lt_of_lt i.isLt
  have hstep : ∀ k : ℕ,
      ReflTransGen D.Adj (C.vertex i) (C.vertex ⟨(i.val + k) % t, Nat.mod_lt _ ht⟩) := by
    intro k
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt i.isLt] using ReflTransGen.refl
    | succ m ih =>
      have hadj := C.adj_step ⟨(i.val + m) % t, Nat.mod_lt _ ht⟩
      have hidx : ((i.val + m) % t + 1) % t = (i.val + (m + 1)) % t := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      exact ih.tail (by simpa [hidx] using hadj)
  have hmod : (i.val + (t - i.val + j.val)) % t = j.val := by
    rw [show i.val + (t - i.val + j.val) = t + j.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt j.isLt]
  simpa [hmod] using hstep (t - i.val + j.val)

/-- All vertices of an `IndexedCycle` lie in the same strongly connected component. -/
theorem IndexedCycle.toSCC_eq {D : Digraph V} {t : ℕ} (C : D.IndexedCycle t) (i j : Fin t) :
    D.toSCC (C.vertex i) = D.toSCC (C.vertex j) :=
  toSCC_eq_iff.mpr ⟨C.reflTransGen i j, C.reflTransGen j i⟩

/-- On a finite vertex type, the length `t > 0` of any `IndexedCycle` is at most the cardinality
of its enclosing strongly connected component. -/
theorem IndexedCycle.length_le_card_scc_finset [Fintype V] {D : Digraph V} {t : ℕ} (ht : 0 < t)
    (C : D.IndexedCycle t) :
    t ≤ (D.toSCC (C.vertex ⟨0, ht⟩)).finset.card := by
  calc
    t = (Finset.univ.map ⟨C.vertex, C.injective⟩).card := by simp
    _ ≤ (D.toSCC (C.vertex ⟨0, ht⟩)).finset.card := Finset.card_le_card fun _ hv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
      exact SCC.mem_finset.mpr (C.toSCC_eq i ⟨0, ht⟩)

private lemma reflTransGen_loopless_iff {D : Digraph V} {u v : V} :
    ReflTransGen D.loopless.Adj u v ↔ ReflTransGen D.Adj u v := by
  constructor
  · exact fun h ↦ ReflTransGen.mono D.loopless_le u v h
  · intro h
    induction h with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      by_cases hEq : x = y
      · exact hEq ▸ ih
      · exact ih.tail ⟨hxy, hEq⟩

private lemma exists_closed_chain_of_transGen_self {D : Digraph V} {v : V}
    (hvv : TransGen D.Adj v v) :
    ∃ (w : List V) (h : w ≠ []), w.IsChain D.Adj ∧ D.Adj (w.getLast h) (w.head h) := by
  have hpath : ∀ {a b : V}, TransGen D.Adj a b →
      ∃ (w : List V) (h : w ≠ []), w.head h = a ∧ w.IsChain D.Adj ∧ D.Adj (w.getLast h) b := by
    intro a b hab
    induction hab with
    | single h1 =>
      exact ⟨[a], List.cons_ne_nil _ _, rfl, List.isChain_singleton a, h1⟩
    | @tail x y _ hxy ih =>
      obtain ⟨w, hne, hhead, hchain, hlast⟩ := ih
      have hne' : w ++ [x] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [x]
      have hchain' : (w ++ [x]).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton x, fun p hp q hq ↦ ?_⟩
        have hp' : w.getLast hne = p := by simpa [List.getLast?_eq_some_getLast hne] using hp
        have hq' : x = q := by simpa using hq
        rw [← hp', ← hq']; exact hlast
      refine ⟨w ++ [x], hne', ?_, hchain', ?_⟩
      · rw [List.head_append_of_ne_nil hne, hhead]
      · rw [List.getLast_append_singleton]; exact hxy
  obtain ⟨w, hne, hhead, hchain, hlast⟩ := hpath hvv
  exact ⟨w, hne, hchain, hhead.symm ▸ hlast⟩

private lemma exists_isDirectedCycle_of_transGen_self {D : Digraph V} {v : V}
    (hvv : TransGen D.Adj v v) : ∃ C : List V, D.IsDirectedCycle C := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (w : List V) (h : w ≠ []), w.length = n ∧ w.IsChain D.Adj ∧ D.Adj (w.getLast h) (w.head h)
  have hex : ∃ n, P n := by
    obtain ⟨w, hne, hchain, hclose⟩ := exists_closed_chain_of_transGen_self hvv
    exact ⟨w.length, w, hne, rfl, hchain, hclose⟩
  let n := Nat.find hex
  obtain ⟨w, hne, hlen, hchain, hclose⟩ := Nat.find_spec hex
  have hnd : w.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_injective_getElem] at hdup
    have hex_dup : ∃ i j : Fin w.length, w[i.val] = w[j.val] ∧ i ≠ j := by
      by_contra hall
      push Not at hall
      exact hdup fun i j h ↦ hall i j h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hij⟩ := hex_dup
    have hlt : i < j ∨ j < i := lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h))
    have hsub : ∀ {a b : ℕ} (ha : a < w.length) (hb : b < w.length),
        a < b → w[a]'ha = w[b]'hb → False := by
      intro a b ha hb hab hEq
      let w' : List V := (w.drop a).take (b - a)
      have hlen' : w'.length = b - a := by simp only [w', List.length_take, List.length_drop]; omega
      have hne' : w' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hchain' : w'.IsChain D.Adj := (hchain.drop a).take (b - a)
      have hhead' : w'.head hne' = w[a]'ha := by
        rw [List.head_eq_getElem_zero]
        simp [w']
      have hlast' : w'.getLast hne' = w[b - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        simp only [w', hlen', List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hclose' : D.Adj (w'.getLast hne') (w'.head hne') := by
        rw [hlast', hhead', hEq]
        have hstep := List.isChain_iff_getElem.mp hchain (b - 1) (by omega)
        simpa [show b - 1 + 1 = b by omega] using hstep
      exact Nat.find_min hex (show b - a < n by omega) ⟨w', hne', hlen', hchain', hclose'⟩
    rcases hlt with h | h
    · exact hsub hi hj h heq
    · exact hsub hj hi h heq.symm
  exact ⟨w, hne, hnd, hchain, hclose⟩

/-- Every strongly connected component containing at least two distinct vertices contains a
directed cycle of length at least `2` inside its carrier. -/
theorem SCC.exists_isDirectedCycle_of_nontrivial {D : Digraph V} {C₀ : D.SCC} {u v : V}
    (hu : u ∈ C₀.carrier) (hv : v ∈ C₀.carrier) (hne : u ≠ v) :
    ∃ C : List V, D.IsDirectedCycle C ∧ 2 ≤ C.length ∧ ∀ w ∈ C, w ∈ C₀.carrier := by
  let D' : Digraph C₀.carrier := (D.induce C₀.carrier).loopless
  have hsc : (D.induce C₀.carrier).IsStronglyConnected := isStronglyConnected_induce_scc C₀
  have huv_rt : ReflTransGen D'.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    reflTransGen_loopless_iff.mpr (hsc ⟨u, hu⟩ ⟨v, hv⟩)
  have hvu_rt : ReflTransGen D'.Adj ⟨v, hv⟩ ⟨u, hu⟩ :=
    reflTransGen_loopless_iff.mpr (hsc ⟨v, hv⟩ ⟨u, hu⟩)
  have hsub_ne : (⟨u, hu⟩ : C₀.carrier) ≠ ⟨v, hv⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have huv_t : TransGen D'.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
    (reflTransGen_iff_eq_or_transGen.mp huv_rt).resolve_left hsub_ne.symm
  have hvu_t : TransGen D'.Adj ⟨v, hv⟩ ⟨u, hu⟩ :=
    (reflTransGen_iff_eq_or_transGen.mp hvu_rt).resolve_left hsub_ne
  obtain ⟨C', hC'⟩ := exists_isDirectedCycle_of_transGen_self (huv_t.trans hvu_t)
  have hlen : 2 ≤ C'.length := hC'.two_le_length_of_isLoopless (isLoopless_loopless _)
  have hC_ind : (D.induce C₀.carrier).IsDirectedCycle C' := hC'.mono (loopless_le _)
  refine ⟨C'.map Subtype.val, hC_ind.map_subtypeVal, by simpa using hlen, ?_⟩
  intro w hw
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw
  exact x.property

/-- Mapping a directed cycle along a digraph isomorphism yields a directed cycle in the target. -/
theorem Iso.isDirectedCycle_map {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {C : List V}
    (hC : D.IsDirectedCycle C) : E.IsDirectedCycle (C.map φ) := by
  have hne : C.map φ ≠ [] := fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h)
  refine ⟨hne, hC.nodup.map φ.injective, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hC.isChain.imp fun _ _ hadj ↦ φ.map_rel_iff.mpr hadj
  · rw [List.getLast_map, List.head_map]
    exact φ.map_rel_iff.mpr hC.adj_getLast_head

/-- Reversing the vertex order of a directed cycle yields a directed cycle in `D.reverse`. -/
theorem IsDirectedCycle.reverse {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    D.reverse.IsDirectedCycle C.reverse := by
  have hne : C.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hC.ne_nil
  refine ⟨hne, List.nodup_reverse.mpr hC.nodup, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact hC.isChain.imp fun _ _ hadj ↦ hadj
  · rw [List.getLast_reverse, List.head_reverse]
    exact hC.adj_getLast_head

/-- Applying an anti-automorphism `f : D.AntiAut` and reversing the vertex list sends every
directed cycle of `D` to a directed cycle of `D`. -/
theorem IsDirectedCycle.reverse_map_antiAut {D : Digraph V} (f : D.AntiAut) {C : List V}
    (hC : D.IsDirectedCycle C) : D.IsDirectedCycle (C.map f).reverse :=
  (f.isDirectedCycle_map hC).reverse

private lemma succMod_rev_succMod {t : ℕ} (i : Fin t) :
    ((⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin t).rev.val + 1) % t =
      i.rev.val := by
  have hi := i.isLt
  simp only [Fin.val_rev]
  by_cases hlast : i.val + 1 < t
  · rw [Nat.mod_eq_of_lt hlast, show t - (i.val + 1 + 1) + 1 = t - (i.val + 1) by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + 1 = t by omega, Nat.mod_self, show t - (0 + 1) + 1 = t by omega,
      Nat.mod_self]; omega

/-- Reversing the cyclic index order and applying an anti-automorphism `f : D.AntiAut` defines a
canonical self-bijection on `D.IndexedCycle t`. -/
def AntiAut.indexedCycleEquiv {D : Digraph V} (f : D.AntiAut) (t : ℕ) :
    D.IndexedCycle t ≃ D.IndexedCycle t where
  toFun C :=
    { vertex := fun i ↦ f (C.vertex i.rev)
      injective := f.injective.comp (C.injective.comp Fin.rev_injective)
      adj_step := fun i ↦ by
        rw [f.map_rel_iff]
        have hstep := C.adj_step
          (⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin t).rev
        have hEq : (⟨((⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
            Fin t).rev.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin t) = i.rev :=
          Fin.ext (succMod_rev_succMod i)
        exact hEq ▸ hstep }
  invFun C :=
    { vertex := fun i ↦ f.symm (C.vertex i.rev)
      injective := f.symm.injective.comp (C.injective.comp Fin.rev_injective)
      adj_step := fun i ↦ by
        rw [f.map_rel_iff_symm]
        have hstep := C.adj_step
          (⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin t).rev
        have hEq : (⟨((⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
            Fin t).rev.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin t) = i.rev :=
          Fin.ext (succMod_rev_succMod i)
        exact hEq ▸ hstep }
  left_inv C := by ext i; simp
  right_inv C := by ext i; simp

@[simp] theorem AntiAut.indexedCycleEquiv_apply_vertex {D : Digraph V} (f : D.AntiAut) {t : ℕ}
    (C : D.IndexedCycle t) (i : Fin t) :
    (f.indexedCycleEquiv t C).vertex i = f (C.vertex i.rev) := rfl

@[simp] theorem AntiAut.indexedCycleEquiv_symm_apply_vertex {D : Digraph V} (f : D.AntiAut)
    {t : ℕ} (C : D.IndexedCycle t) (i : Fin t) :
    ((f.indexedCycleEquiv t).symm C).vertex i = f.symm (C.vertex i.rev) := rfl

/-- An involutive anti-automorphism acts involutively on `D.IndexedCycle t`. -/
theorem AntiAut.IsInvolutive.indexedCycleEquiv_involutive {D : Digraph V} {f : D.AntiAut}
    (hf : f.IsInvolutive) (t : ℕ) : Involutive (f.indexedCycleEquiv t) := by
  intro C; ext i; simp [hf.apply_apply]

end CyclesAndSCCs

/-! ### Section 4: Rank and Block Condensation Criteria -/

section RankBlockCondensation
variable {V : Type*}

/-- Any digraph admitting a strictly decreasing `ℕ`-valued vertex rank function along every arc is
acyclic. -/
theorem isAcyclic_of_lt_of_adj {D : Digraph V} {r : V → ℕ}
    (hr : ∀ u v, D.Adj u v → r v < r u) : D.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen D.Adj u v → r v < r u := by
    intro u v huv
    induction huv with
    | single hadj => exact hr _ _ hadj
    | tail _ hadj ih => exact (hr _ _ hadj).trans ih
  exact fun v hvv ↦ Nat.lt_irrefl (r v) (hlt hvv)

/-- In an acyclic digraph, two vertices lie in the same SCC if and only if they are equal. -/
theorem IsAcyclic.toSCC_eq_iff {D : Digraph V} (hD : D.IsAcyclic) {u v : V} :
    D.toSCC u = D.toSCC v ↔ u = v :=
  ⟨fun h ↦ let ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp h; hD.eq_of_reflTransGen h1 h2,
    congrArg D.toSCC⟩

/-- An acyclic digraph contains no directed cycle (`IsDirectedCycle`). -/
theorem IsAcyclic.not_isDirectedCycle {D : Digraph V} (hD : D.IsAcyclic) {C : List V} :
    ¬ D.IsDirectedCycle C := by
  intro hC
  have hpos : 0 < C.length := List.length_pos_iff.mpr hC.ne_nil
  have hrt : ReflTransGen D.Adj (C.head hC.ne_nil) (C.getLast hC.ne_nil) := by
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    exact reflTransGen_getElem_of_isChain hC.isChain (Nat.zero_le _) (by omega)
  exact hD (C.head hC.ne_nil) (TransGen.tail' hrt hC.adj_getLast_head)

/-- On a finite vertex type, an acyclic digraph has as many SCCs as vertices. -/
theorem IsAcyclic.card_scc_eq_card [Fintype V] {D : Digraph V} [Fintype D.SCC]
    (hD : D.IsAcyclic) : Fintype.card D.SCC = Fintype.card V :=
  (Fintype.card_of_bijective ⟨fun _ _ ↦ hD.toSCC_eq_iff.mp, D.toSCC_surjective⟩).symm

/-- If every directed arc either strictly decreases a rank `r : V → ℕ` or preserves `r` within a
common optional block `b : V → Option ι`, then reachability never increases `r`. -/
theorem le_of_reflTransGen_of_adj_rank_or_block {D : Digraph V} {ι : Type*} {r : V → ℕ}
    {b : V → Option ι}
    (h : ∀ u v, D.Adj u v → r v < r u ∨ (r v = r u ∧ ∃ k, b u = some k ∧ b v = some k))
    {u v : V} (huv : ReflTransGen D.Adj u v) : r v ≤ r u := by
  induction huv with
  | refl => exact le_rfl
  | @tail x y _ hxy ih =>
    rcases h x y hxy with hlt | ⟨heq, _⟩ <;> omega

/-- Under the rank-or-block arc condition, any two distinct vertices in the same strongly connected
component share the same rank and belong to the same `some k` block. -/
theorem eq_of_toSCC_eq_of_adj_rank_or_block {D : Digraph V} {ι : Type*} {r : V → ℕ}
    {b : V → Option ι}
    (h : ∀ u v, D.Adj u v → r v < r u ∨ (r v = r u ∧ ∃ k, b u = some k ∧ b v = some k))
    {u v : V} (huv : D.toSCC u = D.toSCC v) (hne : u ≠ v) :
    r u = r v ∧ ∃ k, b u = some k ∧ b v = some k := by
  obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp huv
  have hle1 : r v ≤ r u := le_of_reflTransGen_of_adj_rank_or_block h h1
  have hle2 : r u ≤ r v := le_of_reflTransGen_of_adj_rank_or_block h h2
  have hreq : r u = r v := le_antisymm hle2 hle1
  have haux : ∀ {x y : V}, TransGen D.Adj x y → r y = r x → ∃ k, b x = some k ∧ b y = some k := by
    intro x y hxy
    induction hxy with
    | single hadj =>
      intro hr
      rcases h _ _ hadj with hlt | ⟨-, hk⟩
      · omega
      · exact hk
    | @tail z y hxz hzy ih =>
      intro hr
      have hrz : r z ≤ r x := le_of_reflTransGen_of_adj_rank_or_block h hxz.to_reflTransGen
      have hry : r y ≤ r z := le_of_reflTransGen_of_adj_rank_or_block h (.single hzy)
      obtain ⟨k₁, hbx, hbz₁⟩ := ih (by omega)
      rcases h z y hzy with hlt | ⟨-, k₂, hbz₂, hby⟩
      · omega
      · have hk : k₁ = k₂ := Option.some.inj (hbz₁.symm.trans hbz₂)
        exact ⟨k₁, hbx, hk ▸ hby⟩
  have ht : TransGen D.Adj u v := (reflTransGen_iff_eq_or_transGen.mp h1).resolve_left hne.symm
  exact ⟨hreq, haux ht hreq.symm⟩

/-- Under the rank-or-block arc condition, every unblocked vertex (`b u = none`) forms a singleton
strongly connected component. -/
theorem toSCC_eq_iff_of_block_eq_none {D : Digraph V} {ι : Type*} {r : V → ℕ} {b : V → Option ι}
    (h : ∀ u v, D.Adj u v → r v < r u ∨ (r v = r u ∧ ∃ k, b u = some k ∧ b v = some k))
    {u v : V} (hu : b u = none) :
    D.toSCC u = D.toSCC v ↔ u = v := by
  refine ⟨fun huv ↦ ?_, congrArg D.toSCC⟩
  by_contra hne
  obtain ⟨-, k, hbu, -⟩ := eq_of_toSCC_eq_of_adj_rank_or_block h huv hne
  simp [hu] at hbu

/-- Under the rank-or-block arc condition, every directed cycle is completely contained in a single
`some k` block. -/
theorem mem_block_of_isDirectedCycle {D : Digraph V} {ι : Type*} {r : V → ℕ} {b : V → Option ι}
    (h : ∀ u v, D.Adj u v → r v < r u ∨ (r v = r u ∧ ∃ k, b u = some k ∧ b v = some k))
    {C : List V} (hC : D.IsDirectedCycle C) :
    ∃ k, ∀ v ∈ C, b v = some k := by
  let u : V := C.head hC.ne_nil
  let w : V := C.getLast hC.ne_nil
  have huC : u ∈ C := List.head_mem hC.ne_nil
  have hwC : w ∈ C := List.getLast_mem hC.ne_nil
  have hwu_scc : D.toSCC w = D.toSCC u := hC.toSCC_eq_of_mem hwC huC
  obtain ⟨hwu_rt, huw_rt⟩ := Digraph.toSCC_eq_iff.mp hwu_scc
  have hrw : r u ≤ r w := le_of_reflTransGen_of_adj_rank_or_block h hwu_rt
  have hru : r w ≤ r u := le_of_reflTransGen_of_adj_rank_or_block h huw_rt
  rcases h w u hC.adj_getLast_head with hlt | ⟨-, k, -, hbu⟩
  · omega
  · refine ⟨k, fun v hv ↦ ?_⟩
    by_cases hvu : v = u
    · exact hvu ▸ hbu
    · obtain ⟨-, k', hbu', hbv⟩ := eq_of_toSCC_eq_of_adj_rank_or_block h
        (hC.toSCC_eq_of_mem huC hv) (Ne.symm hvu)
      have hk : k = k' := Option.some.inj (hbu.symm.trans hbu')
      exact hk ▸ hbv

end RankBlockCondensation

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses on `Fin 3` -/

section Witnesses

/-- Explicit involutive anti-automorphism of `directedCycle 3` swapping `1 ↔ 2` and fixing `0`. -/
def directedCycleThreeAntiAut : (directedCycle 3).AntiAut where
  toEquiv := Equiv.swap (1 : Fin 3) 2
  map_rel_iff' := by
    intro u v
    simp only [reverse_adj, directedCycle_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Evaluation of `directedCycleThreeAntiAut` as `Equiv.swap 1 2`. -/
@[simp] theorem directedCycleThreeAntiAut_apply (v : Fin 3) :
    directedCycleThreeAntiAut v = Equiv.swap (1 : Fin 3) 2 v := rfl

/-- Evaluation of `directedCycleThreeAntiAut.symm` as `Equiv.swap 1 2`. -/
@[simp] theorem directedCycleThreeAntiAut_symm_apply (v : Fin 3) :
    directedCycleThreeAntiAut.symm v = Equiv.swap (1 : Fin 3) 2 v := rfl

/-- `directedCycleThreeAntiAut` is involutive. -/
theorem isInvolutive_directedCycleThreeAntiAut : directedCycleThreeAntiAut.IsInvolutive :=
  fun v ↦ Equiv.swap_apply_self 1 2 v

/-- Positive non-vacuity witness on `Fin 3`: `directedCycle 3` admits an involutive
anti-automorphism. -/
theorem exists_involutive_antiAut_directedCycle_fin3 :
    ∃ f : (directedCycle 3).AntiAut, f.IsInvolutive :=
  ⟨directedCycleThreeAntiAut, isInvolutive_directedCycleThreeAntiAut⟩

/-- Negative non-tautology witness on `Fin 3`: the out-star `outStarFinThree` (`0 → 1, 0 → 2`)
admits no anti-automorphism, because vertex `0` has outdegree `2` while every vertex has indegree
at most `1`. -/
theorem not_nonempty_antiAut_outStarFinThree : ¬ Nonempty outStarFinThree.AntiAut := by
  rintro ⟨f⟩
  have hdeg : outStarFinThree.inDegree (f 0) = outStarFinThree.outDegree 0 :=
    f.inDegree_eq_outDegree 0
  have houtSet : outStarFinThree.outNeighborSet 0 = ({1, 2} : Set (Fin 3)) := by
    ext v
    simp [outNeighborSet_def, outStarFinThree_adj]
  have hout : outStarFinThree.outDegree 0 = 2 := by
    rw [outDegree_def, houtSet, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hin : ∀ w : Fin 3, outStarFinThree.inDegree w ≤ 1 := fun w ↦ by
    rw [inDegree_def]
    calc
      (outStarFinThree.inNeighborSet w).ncard ≤ ({0} : Set (Fin 3)).ncard :=
        Set.ncard_le_ncard (fun u hu ↦ by
          rw [mem_inNeighborSet_iff, outStarFinThree_adj] at hu
          exact hu.elim (fun h ↦ h.1) (fun h ↦ h.1)) (Set.toFinite _)
      _ = 1 := Set.ncard_singleton 0
  have := hin (f 0)
  omega

/-- Non-vacuity witness for `isAcyclic_of_lt_of_adj` on `Fin 3`: `outStarFinThree` is acyclic via
the vertex rank `0 ↦ 1`, `1 ↦ 0`, `2 ↦ 0`. -/
theorem isAcyclic_outStarFinThree : outStarFinThree.IsAcyclic :=
  isAcyclic_of_lt_of_adj (r := fun v : Fin 3 ↦ if v = 0 then 1 else 0) fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp at huv ⊢

end Witnesses

end Digraph
