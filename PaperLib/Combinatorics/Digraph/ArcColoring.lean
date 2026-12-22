module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Frucht
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Order.UpperLower.Dilworth
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Proper and Distinguishing Arc-Colourings of Directed Graphs

This module develops the theory of proper and symmetry-breaking (distinguishing) arc-colourings of
directed graphs (`Digraph V`) and bidirected simple graphs (`G.toDigraph`) on arbitrary vertex
types, proved under standard Lean axioms:

1. **Proper arc-colourings (`IsTypeIArcColoring`, `IsTwoPathFreeArcColoring`,
   `IsTwoCycleFreeArcColoring`)**:
   Following Behzad (1965) and Harner and Entringer (1972), an arc-colouring `c : D.arcSet → α` is
   of *type I* (proper) if any two consecutive arcs `(u, v)` and `(v, w)` receive distinct
   colours; it is *two-path-free* if consecutive arcs `(u, v)` and `(v, w)` with `u ≠ w` receive
   distinct colours; and *two-cycle-free* if opposite arcs `(u, v)` and `(v, u)` receive distinct
   colours. Type I arc-colourings decompose into two-cycle-free and two-path-free arc-colourings
   (`isTypeIArcColoring_iff_twoCycleFree_and_twoPathFree`).
2. **Automorphism preservation and distinguishing arc-colourings (`ArcColoringPreservedBy`,
   `IsFixedByArcColoring`, `IsDistinguishingArcColoring`)**:
   Following Kalinowski and Pilśniak (2022) and Kalinowski, Pilśniak, and Prorok (2026), an
   arc-colouring `c` is *distinguishing* if the identity is the unique digraph automorphism
   preserving `c`, equivalently if every vertex is fixed by all `c`-preserving automorphisms
   (`isDistinguishingArcColoring_iff_forall_fixed`). On a bidirected simple graph `G.toDigraph`,
   this condition translates directly to `G.Aut` via `SimpleGraph.toDigraphAutEquiv`
   (`SimpleGraph.isDistinguishingArcColoring_toDigraph_iff`).
3. **Extended (`ℕ∞`) and finite (`ℕ`) arc-chromatic indices**:
   `k`-colorability predicates (`TypeIArcColorable`, `TwoPathArcColorable`,
   `DistTypeIArcColorable`, `DistTwoPathArcColorable`), `ℕ∞`-valued and `ℕ`-valued arc-chromatic
   indices (`typeIArcChromaticIndex`, `twoPathArcChromaticIndex`, `distTypeIArcChromaticIndex`,
   `distTwoPathArcChromaticIndex`), threshold and equality characterizations, isomorphism
   invariance, monotonicity inequalities, and finiteness on finite loopless digraphs and finite
   connected simple graphs.
4. **Poljak–Rödl theorem (`SimpleGraph.typeIArcColorable_toDigraph_iff`,
   `SimpleGraph.typeIArcChromaticIndex_toDigraph`)**:
   Poljak and Rödl (1981) proved that the bidirected digraph `G.toDigraph` of a simple graph `G`
   is type I `k`-arc-colorable if and only if `G` is properly `k.choose (k / 2)`-vertex-colorable,
   established here on arbitrary (possibly infinite) vertex types via Sperner's theorem
   (`IsAntichain.sperner`) and Dilworth's chain-partition theorem
   (`Finset.exists_chain_partition_of_forall_antichain_le`).
5. **Open conjecture and separation witnesses**:
   The open conjecture `Digraph.DistTwoPathCompleteConjecture` of Kalinowski, Pilśniak, and
   Prorok (2026) on complete symmetric digraphs of order `n ≥ 5`, together with exact evaluations
   on `(completeGraph (Fin 2)).toDigraph` separating `twoPathArcChromaticIndex = 1` from
   `typeIArcChromaticIndex = 2` and `distTwoPathArcChromaticIndex = 2`.

## References

* M. Behzad, *Graphs and their chromatic numbers*, Ph.D. thesis, Michigan State University (1965).
* C. C. Harner and R. C. Entringer, *Arc colorings of digraphs*, J. Combin. Theory Ser. B **13**
  (1972), 219–225.
* S. Poljak and V. Rödl, *On the arc-chromatic number of a digraph*, J. Combin. Theory Ser. B
  **31** (1981), 190–198.
* R. Kalinowski and M. Pilśniak, *Proper distinguishing arc-colourings of symmetric digraphs*,
  Appl. Math. Comput. **421** (2022), 126939.
* R. Kalinowski, M. Pilśniak, and M. Prorok, *Distinguishing symmetric digraphs by proper
  arc-colourings of type I*, Discrete Math. (2026), DOI `10.1016/j.disc.2025.114816`.
* Rafał Kalinowski, Monika Pilśniak, Magdalena Prorok, *Distinguishing symmetric digraphs by
  proper arc-colourings of type I*, arXiv:2506.13979 (2025) (source licensed under CC BY 4.0).

## Main declarations

- `Digraph.IsTypeIArcColoring`, `Digraph.IsTwoPathFreeArcColoring`,
  `Digraph.IsTwoCycleFreeArcColoring`,
  `Digraph.isTypeIArcColoring_iff_twoCycleFree_and_twoPathFree`
- `Digraph.ArcColoringPreservedBy`, `Digraph.IsFixedByArcColoring`,
  `Digraph.IsDistinguishingArcColoring`, `Digraph.isDistinguishingArcColoring_iff_forall_fixed`
- `Digraph.TypeIArcColorable`, `Digraph.TwoPathArcColorable`, `Digraph.DistTypeIArcColorable`,
  `Digraph.DistTwoPathArcColorable`
- `Digraph.etypeIArcChromaticIndex`, `Digraph.typeIArcChromaticIndex`,
  `Digraph.etwoPathArcChromaticIndex`, `Digraph.twoPathArcChromaticIndex`,
  `Digraph.edistTypeIArcChromaticIndex`, `Digraph.distTypeIArcChromaticIndex`,
  `Digraph.edistTwoPathArcChromaticIndex`, `Digraph.distTwoPathArcChromaticIndex`
- `SimpleGraph.toDigraph_isTypeIArcColoring_of_mem_sdiff`,
  `SimpleGraph.typeIArcColorable_toDigraph_iff`,
  `SimpleGraph.typeIArcChromaticIndex_toDigraph_of_chromaticNumber_ne_top`,
  `SimpleGraph.typeIArcChromaticIndex_toDigraph`
- `Digraph.DistTwoPathCompleteConjecture`,
  `Digraph.typeIArcChromaticIndex_completeGraph_fin_two`,
  `Digraph.twoPathArcChromaticIndex_completeGraph_fin_two`,
  `Digraph.distTwoPathArcChromaticIndex_completeGraph_fin_two`,
  `Digraph.distTypeIArcChromaticIndex_completeGraph_fin_two`
-/

public section

open Finset Function

namespace Digraph

section ProperArcColoring
variable {V W α β : Type*}

/-- An arc-colouring `c : D.arcSet → α` of a digraph `D` is of *type I* (proper in the sense of
Harner and Entringer) if any two consecutive arcs `(u, v)` and `(v, w)` have distinct colours,
forbidding both monochromatic directed `2`-paths and monochromatic directed `2`-cycles. -/
def IsTypeIArcColoring (D : Digraph V) (c : D.arcSet → α) : Prop :=
  ∀ ⦃u v w : V⦄ (huv : D.Adj u v) (hvw : D.Adj v w), c ⟨(u, v), huv⟩ ≠ c ⟨(v, w), hvw⟩

theorem isTypeIArcColoring_def (D : Digraph V) (c : D.arcSet → α) :
    D.IsTypeIArcColoring c =
      ∀ ⦃u v w : V⦄ (huv : D.Adj u v) (hvw : D.Adj v w),
        c ⟨(u, v), huv⟩ ≠ c ⟨(v, w), hvw⟩ := by rfl

@[simp, grind =] theorem isTypeIArcColoring_iff {D : Digraph V} {c : D.arcSet → α} :
    D.IsTypeIArcColoring c ↔
      ∀ ⦃u v w : V⦄ (huv : D.Adj u v) (hvw : D.Adj v w), c ⟨(u, v), huv⟩ ≠ c ⟨(v, w), hvw⟩ := .rfl

/-- An arc-colouring `c : D.arcSet → α` of a digraph `D` is *two-path-free* if any two consecutive
arcs `(u, v)` and `(v, w)` with `u ≠ w` receive distinct colours, permitting opposite arcs of a
symmetric `2`-cycle to share a colour. -/
def IsTwoPathFreeArcColoring (D : Digraph V) (c : D.arcSet → α) : Prop :=
  ∀ ⦃u v w : V⦄ (huv : D.Adj u v) (hvw : D.Adj v w), u ≠ w → c ⟨(u, v), huv⟩ ≠ c ⟨(v, w), hvw⟩

theorem isTwoPathFreeArcColoring_def (D : Digraph V) (c : D.arcSet → α) :
    D.IsTwoPathFreeArcColoring c =
      ∀ ⦃u v w : V⦄ (huv : D.Adj u v) (hvw : D.Adj v w),
        u ≠ w → c ⟨(u, v), huv⟩ ≠ c ⟨(v, w), hvw⟩ := by rfl

@[simp, grind =] theorem isTwoPathFreeArcColoring_iff {D : Digraph V} {c : D.arcSet → α} :
    D.IsTwoPathFreeArcColoring c ↔
      ∀ ⦃u v w : V⦄ (huv : D.Adj u v) (hvw : D.Adj v w),
        u ≠ w → c ⟨(u, v), huv⟩ ≠ c ⟨(v, w), hvw⟩ := .rfl

/-- An arc-colouring `c : D.arcSet → α` of a digraph `D` is *two-cycle-free* if no two opposite
arcs `(u, v)` and `(v, u)` receive the same colour. -/
def IsTwoCycleFreeArcColoring (D : Digraph V) (c : D.arcSet → α) : Prop :=
  ∀ ⦃u v : V⦄ (huv : D.Adj u v) (hvu : D.Adj v u), c ⟨(u, v), huv⟩ ≠ c ⟨(v, u), hvu⟩

theorem isTwoCycleFreeArcColoring_def (D : Digraph V) (c : D.arcSet → α) :
    D.IsTwoCycleFreeArcColoring c =
      ∀ ⦃u v : V⦄ (huv : D.Adj u v) (hvu : D.Adj v u),
        c ⟨(u, v), huv⟩ ≠ c ⟨(v, u), hvu⟩ := by rfl

@[simp, grind =] theorem isTwoCycleFreeArcColoring_iff {D : Digraph V} {c : D.arcSet → α} :
    D.IsTwoCycleFreeArcColoring c ↔
      ∀ ⦃u v : V⦄ (huv : D.Adj u v) (hvu : D.Adj v u), c ⟨(u, v), huv⟩ ≠ c ⟨(v, u), hvu⟩ := .rfl

/-- Every type I arc-colouring is two-cycle-free. -/
theorem IsTypeIArcColoring.isTwoCycleFreeArcColoring {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsTypeIArcColoring c) : D.IsTwoCycleFreeArcColoring c :=
  fun _ _ huv hvu ↦ hc huv hvu

/-- Every type I arc-colouring is two-path-free. -/
theorem IsTypeIArcColoring.isTwoPathFreeArcColoring {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsTypeIArcColoring c) : D.IsTwoPathFreeArcColoring c :=
  fun _ _ _ huv hvw _ ↦ hc huv hvw

/-- An arc-colouring is of type I if and only if it is both two-cycle-free and two-path-free. -/
theorem isTypeIArcColoring_iff_twoCycleFree_and_twoPathFree {D : Digraph V} {c : D.arcSet → α} :
    D.IsTypeIArcColoring c ↔ D.IsTwoCycleFreeArcColoring c ∧ D.IsTwoPathFreeArcColoring c := by
  refine ⟨fun hc ↦ ⟨hc.isTwoCycleFreeArcColoring, hc.isTwoPathFreeArcColoring⟩,
    fun ⟨h2c, h2p⟩ u v w huv hvw ↦ ?_⟩
  by_cases huw : u = w
  · subst huw; exact h2c huv hvw
  · exact h2p huv hvw huw

/-- Any digraph admitting a two-cycle-free arc-colouring is loopless. -/
theorem IsTwoCycleFreeArcColoring.isLoopless {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsTwoCycleFreeArcColoring c) : D.IsLoopless :=
  fun _ hvv ↦ hc hvv hvv rfl

/-- Any digraph admitting a type I arc-colouring is loopless. -/
theorem IsTypeIArcColoring.isLoopless {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsTypeIArcColoring c) : D.IsLoopless :=
  hc.isTwoCycleFreeArcColoring.isLoopless

/-- Post-composing a type I arc-colouring with an injective map preserves the type I property. -/
theorem IsTypeIArcColoring.comp_injective {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsTypeIArcColoring c) {f : α → β} (hf : Injective f) :
    D.IsTypeIArcColoring (f ∘ c) :=
  fun _ _ _ huv hvw ↦ hf.ne (hc huv hvw)

/-- Post-composing a two-path-free arc-colouring with an injective map preserves
two-path-freeness. -/
theorem IsTwoPathFreeArcColoring.comp_injective {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsTwoPathFreeArcColoring c) {f : α → β} (hf : Injective f) :
    D.IsTwoPathFreeArcColoring (f ∘ c) :=
  fun _ _ _ huv hvw huw ↦ hf.ne (hc huv hvw huw)

/-- Post-composing a two-cycle-free arc-colouring with an injective map preserves
two-cycle-freeness. -/
theorem IsTwoCycleFreeArcColoring.comp_injective {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsTwoCycleFreeArcColoring c) {f : α → β} (hf : Injective f) :
    D.IsTwoCycleFreeArcColoring (f ∘ c) :=
  fun _ _ huv hvu ↦ hf.ne (hc huv hvu)

end ProperArcColoring

section DistinguishingArcColoring
variable {V W α β : Type*}

/-- A digraph automorphism `φ : D.Iso D` *preserves* an arc-colouring `c : D.arcSet → α` if every
arc `(u, v)` has the same colour as its image `(φ u, φ v)`. -/
def ArcColoringPreservedBy (D : Digraph V) (c : D.arcSet → α) (φ : D.Iso D) : Prop :=
  ∀ ⦃u v : V⦄ (huv : D.Adj u v), c ⟨(φ u, φ v), φ.map_rel_iff.mpr huv⟩ = c ⟨(u, v), huv⟩

theorem arcColoringPreservedBy_def (D : Digraph V) (c : D.arcSet → α) (φ : D.Iso D) :
    D.ArcColoringPreservedBy c φ =
      ∀ ⦃u v : V⦄ (huv : D.Adj u v),
        c ⟨(φ u, φ v), φ.map_rel_iff.mpr huv⟩ = c ⟨(u, v), huv⟩ := by rfl

@[simp, grind =] theorem arcColoringPreservedBy_iff {D : Digraph V} {c : D.arcSet → α}
    {φ : D.Iso D} :
    D.ArcColoringPreservedBy c φ ↔
      ∀ ⦃u v : V⦄ (huv : D.Adj u v),
        c ⟨(φ u, φ v), φ.map_rel_iff.mpr huv⟩ = c ⟨(u, v), huv⟩ := .rfl

/-- The identity automorphism preserves every arc-colouring. -/
theorem arcColoringPreservedBy_refl (D : Digraph V) (c : D.arcSet → α) :
    D.ArcColoringPreservedBy c (RelIso.refl _) :=
  fun _ _ _ ↦ rfl

/-- Composition of `c`-preserving digraph automorphisms preserves `c`. -/
theorem ArcColoringPreservedBy.trans {D : Digraph V} {c : D.arcSet → α} {φ ψ : D.Iso D}
    (hφ : D.ArcColoringPreservedBy c φ) (hψ : D.ArcColoringPreservedBy c ψ) :
    D.ArcColoringPreservedBy c (φ.trans ψ) :=
  fun _ _ huv ↦ (hψ (φ.map_rel_iff.mpr huv)).trans (hφ huv)

/-- The inverse of a `c`-preserving digraph automorphism preserves `c`. -/
theorem ArcColoringPreservedBy.symm {D : Digraph V} {c : D.arcSet → α} {φ : D.Iso D}
    (hφ : D.ArcColoringPreservedBy c φ) : D.ArcColoringPreservedBy c φ.symm := by
  intro u v huv
  have h' : D.Adj (φ.symm u) (φ.symm v) := φ.symm.map_rel_iff.mpr huv
  refine (hφ h').symm.trans (congrArg c ?_)
  exact Subtype.ext (Prod.ext (φ.apply_symm_apply u) (φ.apply_symm_apply v))

/-- Post-composing an arc-colouring with an injective map neither creates nor destroys
automorphism preservation. -/
theorem arcColoringPreservedBy_comp_injective_iff {D : Digraph V} {c : D.arcSet → α}
    {φ : D.Iso D} {f : α → β} (hf : Injective f) :
    D.ArcColoringPreservedBy (f ∘ c) φ ↔ D.ArcColoringPreservedBy c φ := by
  simp only [arcColoringPreservedBy_iff, comp_apply, hf.eq_iff]

/-- A vertex `v : V` is *fixed* by an arc-colouring `c` of `D` if every `c`-preserving digraph
automorphism of `D` fixes `v`. -/
def IsFixedByArcColoring (D : Digraph V) (c : D.arcSet → α) (v : V) : Prop :=
  ∀ φ : D.Iso D, D.ArcColoringPreservedBy c φ → φ v = v

theorem isFixedByArcColoring_def (D : Digraph V) (c : D.arcSet → α) (v : V) :
    D.IsFixedByArcColoring c v =
      ∀ φ : D.Iso D, D.ArcColoringPreservedBy c φ → φ v = v := by rfl

@[simp, grind =] theorem isFixedByArcColoring_iff {D : Digraph V} {c : D.arcSet → α} {v : V} :
    D.IsFixedByArcColoring c v ↔ ∀ φ : D.Iso D, D.ArcColoringPreservedBy c φ → φ v = v := .rfl

/-- An arc-colouring `c` of `D` is *distinguishing* if the identity is the unique digraph
automorphism of `D` preserving `c`. -/
def IsDistinguishingArcColoring (D : Digraph V) (c : D.arcSet → α) : Prop :=
  ∀ φ : D.Iso D, D.ArcColoringPreservedBy c φ → φ = RelIso.refl _

theorem isDistinguishingArcColoring_def (D : Digraph V) (c : D.arcSet → α) :
    D.IsDistinguishingArcColoring c =
      ∀ φ : D.Iso D, D.ArcColoringPreservedBy c φ → φ = RelIso.refl _ := by rfl

@[simp, grind =] theorem isDistinguishingArcColoring_iff {D : Digraph V} {c : D.arcSet → α} :
    D.IsDistinguishingArcColoring c ↔
      ∀ φ : D.Iso D, D.ArcColoringPreservedBy c φ → φ = RelIso.refl _ := .rfl

/-- An arc-colouring is distinguishing if and only if every vertex is fixed by all
colour-preserving automorphisms. -/
theorem isDistinguishingArcColoring_iff_forall_fixed {D : Digraph V} {c : D.arcSet → α} :
    D.IsDistinguishingArcColoring c ↔ ∀ v : V, D.IsFixedByArcColoring c v := by
  simp only [isDistinguishingArcColoring_iff, isFixedByArcColoring_iff, RelIso.ext_iff,
    RelIso.refl_apply]
  exact ⟨fun h v φ hφ ↦ h φ hφ v, fun h φ hφ v ↦ h v φ hφ⟩

/-- Post-composing an arc-colouring with an injective map preserves and reflects the
distinguishing property. -/
theorem isDistinguishingArcColoring_comp_injective_iff {D : Digraph V} {c : D.arcSet → α}
    {f : α → β} (hf : Injective f) :
    D.IsDistinguishingArcColoring (f ∘ c) ↔ D.IsDistinguishingArcColoring c := by
  simp only [isDistinguishingArcColoring_iff, arcColoringPreservedBy_comp_injective_iff hf]

/-- Post-composing a distinguishing arc-colouring with an injective map yields a distinguishing
arc-colouring. -/
theorem IsDistinguishingArcColoring.comp_injective {D : Digraph V} {c : D.arcSet → α}
    (hc : D.IsDistinguishingArcColoring c) {f : α → β} (hf : Injective f) :
    D.IsDistinguishingArcColoring (f ∘ c) :=
  (isDistinguishingArcColoring_comp_injective_iff hf).mpr hc

end DistinguishingArcColoring

section ArcColorable
variable {V W : Type*}

/-- A digraph `D` is *type I `k`-arc-colorable* if it admits a type I arc-colouring with `k`
colours. -/
def TypeIArcColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : D.arcSet → Fin k, D.IsTypeIArcColoring c

theorem typeIArcColorable_def (D : Digraph V) (k : ℕ) :
    D.TypeIArcColorable k = ∃ c : D.arcSet → Fin k, D.IsTypeIArcColoring c := by rfl

@[simp, grind =] theorem typeIArcColorable_iff {D : Digraph V} {k : ℕ} :
    D.TypeIArcColorable k ↔ ∃ c : D.arcSet → Fin k, D.IsTypeIArcColoring c := .rfl

/-- A digraph `D` is *two-path `k`-arc-colorable* if it admits a two-path-free arc-colouring with
`k` colours. -/
def TwoPathArcColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : D.arcSet → Fin k, D.IsTwoPathFreeArcColoring c

theorem twoPathArcColorable_def (D : Digraph V) (k : ℕ) :
    D.TwoPathArcColorable k = ∃ c : D.arcSet → Fin k, D.IsTwoPathFreeArcColoring c := by rfl

@[simp, grind =] theorem twoPathArcColorable_iff {D : Digraph V} {k : ℕ} :
    D.TwoPathArcColorable k ↔ ∃ c : D.arcSet → Fin k, D.IsTwoPathFreeArcColoring c := .rfl

/-- A digraph `D` is *distinguishing type I `k`-arc-colorable* if it admits a distinguishing
type I arc-colouring with `k` colours. -/
def DistTypeIArcColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : D.arcSet → Fin k, D.IsTypeIArcColoring c ∧ D.IsDistinguishingArcColoring c

theorem distTypeIArcColorable_def (D : Digraph V) (k : ℕ) :
    D.DistTypeIArcColorable k =
      ∃ c : D.arcSet → Fin k, D.IsTypeIArcColoring c ∧ D.IsDistinguishingArcColoring c := by rfl

@[simp, grind =] theorem distTypeIArcColorable_iff {D : Digraph V} {k : ℕ} :
    D.DistTypeIArcColorable k ↔
      ∃ c : D.arcSet → Fin k, D.IsTypeIArcColoring c ∧ D.IsDistinguishingArcColoring c := .rfl

/-- A digraph `D` is *distinguishing two-path `k`-arc-colorable* if it admits a distinguishing
two-path-free arc-colouring with `k` colours. -/
def DistTwoPathArcColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : D.arcSet → Fin k, D.IsTwoPathFreeArcColoring c ∧ D.IsDistinguishingArcColoring c

theorem distTwoPathArcColorable_def (D : Digraph V) (k : ℕ) :
    D.DistTwoPathArcColorable k =
      ∃ c : D.arcSet → Fin k,
        D.IsTwoPathFreeArcColoring c ∧ D.IsDistinguishingArcColoring c := by rfl

@[simp, grind =] theorem distTwoPathArcColorable_iff {D : Digraph V} {k : ℕ} :
    D.DistTwoPathArcColorable k ↔
      ∃ c : D.arcSet → Fin k,
        D.IsTwoPathFreeArcColoring c ∧ D.IsDistinguishingArcColoring c := .rfl

/-- Monotonicity of `TypeIArcColorable` in the palette size. -/
theorem TypeIArcColorable.mono {D : Digraph V} {k m : ℕ} (h : D.TypeIArcColorable k)
    (hle : k ≤ m) : D.TypeIArcColorable m :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

/-- Monotonicity of `TwoPathArcColorable` in the palette size. -/
theorem TwoPathArcColorable.mono {D : Digraph V} {k m : ℕ} (h : D.TwoPathArcColorable k)
    (hle : k ≤ m) : D.TwoPathArcColorable m :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

/-- Monotonicity of `DistTypeIArcColorable` in the palette size. -/
theorem DistTypeIArcColorable.mono {D : Digraph V} {k m : ℕ} (h : D.DistTypeIArcColorable k)
    (hle : k ≤ m) : D.DistTypeIArcColorable m :=
  let ⟨c, hc, hd⟩ := h
  ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle),
    hd.comp_injective (Fin.castLE_injective hle)⟩

/-- Monotonicity of `DistTwoPathArcColorable` in the palette size. -/
theorem DistTwoPathArcColorable.mono {D : Digraph V} {k m : ℕ} (h : D.DistTwoPathArcColorable k)
    (hle : k ≤ m) : D.DistTwoPathArcColorable m :=
  let ⟨c, hc, hd⟩ := h
  ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle),
    hd.comp_injective (Fin.castLE_injective hle)⟩

/-- Every distinguishing type I `k`-arc-colorable digraph is type I `k`-arc-colorable. -/
theorem DistTypeIArcColorable.typeIArcColorable {D : Digraph V} {k : ℕ}
    (h : D.DistTypeIArcColorable k) : D.TypeIArcColorable k :=
  let ⟨c, hc, _⟩ := h; ⟨c, hc⟩

/-- Every distinguishing type I `k`-arc-colorable digraph is distinguishing two-path
`k`-arc-colorable. -/
theorem DistTypeIArcColorable.distTwoPathArcColorable {D : Digraph V} {k : ℕ}
    (h : D.DistTypeIArcColorable k) : D.DistTwoPathArcColorable k :=
  let ⟨c, hc, hd⟩ := h; ⟨c, hc.isTwoPathFreeArcColoring, hd⟩

/-- Every type I `k`-arc-colorable digraph is two-path `k`-arc-colorable. -/
theorem TypeIArcColorable.twoPathArcColorable {D : Digraph V} {k : ℕ}
    (h : D.TypeIArcColorable k) : D.TwoPathArcColorable k :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isTwoPathFreeArcColoring⟩

/-- Every distinguishing two-path `k`-arc-colorable digraph is two-path `k`-arc-colorable. -/
theorem DistTwoPathArcColorable.twoPathArcColorable {D : Digraph V} {k : ℕ}
    (h : D.DistTwoPathArcColorable k) : D.TwoPathArcColorable k :=
  let ⟨c, hc, _⟩ := h; ⟨c, hc⟩

private def pullArcColoring {α : Type*} {D : Digraph V} {E : Digraph W} (ψ : D.Iso E)
    (c : E.arcSet → α) : D.arcSet → α :=
  fun e ↦ c ⟨(ψ e.val.1, ψ e.val.2), ψ.map_rel_iff.mpr e.property⟩

private lemma pullArcColoring_isTypeI {α : Type*} {D : Digraph V} {E : Digraph W} (ψ : D.Iso E)
    {c : E.arcSet → α} (hc : E.IsTypeIArcColoring c) :
    D.IsTypeIArcColoring (pullArcColoring ψ c) :=
  fun _ _ _ huv hvw ↦ hc (ψ.map_rel_iff.mpr huv) (ψ.map_rel_iff.mpr hvw)

private lemma pullArcColoring_isTwoPathFree {α : Type*} {D : Digraph V} {E : Digraph W}
    (ψ : D.Iso E) {c : E.arcSet → α} (hc : E.IsTwoPathFreeArcColoring c) :
    D.IsTwoPathFreeArcColoring (pullArcColoring ψ c) :=
  fun _ _ _ huv hvw huw ↦ hc (ψ.map_rel_iff.mpr huv) (ψ.map_rel_iff.mpr hvw) (ψ.injective.ne huw)

private lemma pullArcColoring_isDistinguishing {α : Type*} {D : Digraph V} {E : Digraph W}
    (ψ : D.Iso E) {c : E.arcSet → α} (hc : E.IsDistinguishingArcColoring c) :
    D.IsDistinguishingArcColoring (pullArcColoring ψ c) := by
  intro φ hφ
  let φ' : E.Iso E := ψ.symm.trans (φ.trans ψ)
  have hφ' : E.ArcColoringPreservedBy c φ' := by
    intro x y hxy
    have huv : D.Adj (ψ.symm x) (ψ.symm y) := ψ.symm.map_rel_iff.mpr hxy
    refine (hφ huv).trans (congrArg c ?_)
    exact Subtype.ext (Prod.ext (ψ.apply_symm_apply x) (ψ.apply_symm_apply y))
  have hid := hc φ' hφ'
  ext u
  have hu : φ' (ψ u) = ψ u := congrArg (fun f : E.Iso E ↦ f (ψ u)) hid
  exact ψ.injective ((congrArg (fun x ↦ ψ (φ x)) (ψ.symm_apply_apply u)).symm.trans hu)

/-- Digraph isomorphism invariance of `TypeIArcColorable`. -/
theorem Iso.typeIArcColorable_iff {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) {k : ℕ} :
    D.TypeIArcColorable k ↔ E.TypeIArcColorable k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨pullArcColoring ψ.symm c, pullArcColoring_isTypeI ψ.symm hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨pullArcColoring ψ c, pullArcColoring_isTypeI ψ hc⟩⟩

/-- Digraph isomorphism invariance of `TwoPathArcColorable`. -/
theorem Iso.twoPathArcColorable_iff {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) {k : ℕ} :
    D.TwoPathArcColorable k ↔ E.TwoPathArcColorable k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨pullArcColoring ψ.symm c, pullArcColoring_isTwoPathFree ψ.symm hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨pullArcColoring ψ c, pullArcColoring_isTwoPathFree ψ hc⟩⟩

/-- Digraph isomorphism invariance of `DistTypeIArcColorable`. -/
theorem Iso.distTypeIArcColorable_iff {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) {k : ℕ} :
    D.DistTypeIArcColorable k ↔ E.DistTypeIArcColorable k :=
  ⟨fun ⟨c, hc, hd⟩ ↦ ⟨pullArcColoring ψ.symm c, pullArcColoring_isTypeI ψ.symm hc,
      pullArcColoring_isDistinguishing ψ.symm hd⟩,
    fun ⟨c, hc, hd⟩ ↦ ⟨pullArcColoring ψ c, pullArcColoring_isTypeI ψ hc,
      pullArcColoring_isDistinguishing ψ hd⟩⟩

/-- Digraph isomorphism invariance of `DistTwoPathArcColorable`. -/
theorem Iso.distTwoPathArcColorable_iff {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) {k : ℕ} :
    D.DistTwoPathArcColorable k ↔ E.DistTwoPathArcColorable k :=
  ⟨fun ⟨c, hc, hd⟩ ↦ ⟨pullArcColoring ψ.symm c, pullArcColoring_isTwoPathFree ψ.symm hc,
      pullArcColoring_isDistinguishing ψ.symm hd⟩,
    fun ⟨c, hc, hd⟩ ↦ ⟨pullArcColoring ψ c, pullArcColoring_isTwoPathFree ψ hc,
      pullArcColoring_isDistinguishing ψ hd⟩⟩

/-- A digraph is type I `0`-arc-colorable if and only if its arc set is empty. -/
theorem typeIArcColorable_zero_iff {D : Digraph V} :
    D.TypeIArcColorable 0 ↔ IsEmpty D.arcSet :=
  ⟨fun ⟨c, _⟩ ↦ ⟨fun e ↦ Fin.elim0 (c e)⟩,
    fun h ↦ ⟨fun e ↦ h.elim e, fun _ _ _ huv _ ↦ h.elim ⟨(_, _), huv⟩⟩⟩

/-- A digraph is two-path `0`-arc-colorable if and only if its arc set is empty. -/
theorem twoPathArcColorable_zero_iff {D : Digraph V} :
    D.TwoPathArcColorable 0 ↔ IsEmpty D.arcSet :=
  ⟨fun ⟨c, _⟩ ↦ ⟨fun e ↦ Fin.elim0 (c e)⟩,
    fun h ↦ ⟨fun e ↦ h.elim e, fun _ _ _ huv _ _ ↦ h.elim ⟨(_, _), huv⟩⟩⟩

private lemma subsingleton_of_isEmpty_arcSet_of_dist {D : Digraph V} {c : D.arcSet → Fin 0}
    (hemp : IsEmpty D.arcSet) (hd : D.IsDistinguishingArcColoring c) : Subsingleton V := by
  classical
  refine ⟨fun x y ↦ ?_⟩
  have hno : ∀ a b : V, ¬ D.Adj a b := fun a b h ↦ hemp.false ⟨(a, b), h⟩
  let φ : D.Iso D :=
    { toEquiv := Equiv.swap x y
      map_rel_iff' := by simp [hno] }
  have hpres : D.ArcColoringPreservedBy c φ := fun u v huv ↦ (hno u v huv).elim
  have hid := congrArg (fun f : D.Iso D ↦ f x) (hd φ hpres)
  simpa [φ] using hid.symm

/-- A digraph is distinguishing type I `0`-arc-colorable if and only if its arc set is empty and
its vertex type is a subsingleton. -/
theorem distTypeIArcColorable_zero_iff {D : Digraph V} :
    D.DistTypeIArcColorable 0 ↔ IsEmpty D.arcSet ∧ Subsingleton V := by
  refine ⟨fun ⟨c, _, hd⟩ ↦ ?_, fun ⟨hemp, hsub⟩ ↦ ?_⟩
  · have hemp : IsEmpty D.arcSet := ⟨fun e ↦ Fin.elim0 (c e)⟩
    exact ⟨hemp, subsingleton_of_isEmpty_arcSet_of_dist hemp hd⟩
  · refine ⟨fun e ↦ hemp.elim e, fun _ _ _ huv _ ↦ hemp.elim ⟨(_, _), huv⟩, fun φ _ ↦ ?_⟩
    ext v; exact hsub.elim _ _

/-- A digraph is distinguishing two-path `0`-arc-colorable if and only if its arc set is empty and
its vertex type is a subsingleton. -/
theorem distTwoPathArcColorable_zero_iff {D : Digraph V} :
    D.DistTwoPathArcColorable 0 ↔ IsEmpty D.arcSet ∧ Subsingleton V := by
  refine ⟨fun ⟨c, _, hd⟩ ↦ ?_, fun ⟨hemp, hsub⟩ ↦ ?_⟩
  · have hemp : IsEmpty D.arcSet := ⟨fun e ↦ Fin.elim0 (c e)⟩
    exact ⟨hemp, subsingleton_of_isEmpty_arcSet_of_dist hemp hd⟩
  · refine ⟨fun e ↦ hemp.elim e, fun _ _ _ huv _ _ ↦ hemp.elim ⟨(_, _), huv⟩, fun φ _ ↦ ?_⟩
    ext v; exact hsub.elim _ _

end ArcColorable

section ArcChromaticIndices
variable {V W : Type*}

private noncomputable def eidx (P : ℕ → Prop) : ℕ∞ := ⨅ k ∈ {k : ℕ | P k}, (k : ℕ∞)

private lemma eidx_ne_top_iff {P : ℕ → Prop} : eidx P ≠ ⊤ ↔ ∃ m, P m := by
  simp [eidx]

private lemma eidx_eq_sInf {P : ℕ → Prop} (h : ∃ m, P m) :
    eidx P = (sInf {k : ℕ | P k} : ℕ) := by
  rw [ENat.natCast_sInf h, eidx]

private lemma eidx_le_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m) {k : ℕ} :
    eidx P ≤ (k : ℕ∞) ↔ P k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ biInf_le (fun m : ℕ ↦ (m : ℕ∞)) hk⟩
  have hne : eidx P ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := eidx_ne_top_iff.mp hne
  rw [eidx_eq_sInf ⟨m, hm⟩, Nat.cast_le] at h
  exact hmono (Nat.sInf_mem (s := {n : ℕ | P n}) ⟨m, hm⟩) h

private lemma le_eidx_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m) {k : ℕ} :
    (k : ℕ∞) ≤ eidx P ↔ ∀ m < k, ¬ P m := by
  refine ⟨fun h m hm hPm ↦ ?_, fun h ↦ le_iInf₂ fun m hPm ↦ ?_⟩
  · exact not_le_of_gt (Nat.cast_lt.mpr hm) (h.trans ((eidx_le_iff hmono).mpr hPm))
  · exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ h m hlt hPm)

private lemma natCast_toNat_eidx {P : ℕ → Prop} (h : ∃ m, P m) :
    ((eidx P).toNat : ℕ∞) = eidx P :=
  ENat.natCast_toNat (eidx_ne_top_iff.mpr h)

private lemma toNat_eidx_mem {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m)
    (h : ∃ m, P m) : P (eidx P).toNat := by
  rw [← eidx_le_iff hmono, natCast_toNat_eidx h]

private lemma toNat_eidx_le_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m)
    (h : ∃ m, P m) {k : ℕ} : (eidx P).toNat ≤ k ↔ P k := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_toNat_eidx h, eidx_le_iff hmono]

private lemma le_toNat_eidx_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m)
    (h : ∃ m, P m) {k : ℕ} : k ≤ (eidx P).toNat ↔ ∀ m < k, ¬ P m := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_toNat_eidx h, le_eidx_iff hmono]

private lemma toNat_eidx_eq_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, P k → k ≤ m → P m)
    (h : ∃ m, P m) {k : ℕ} : (eidx P).toNat = k ↔ P k ∧ ∀ m < k, ¬ P m := by
  rw [le_antisymm_iff, toNat_eidx_le_iff hmono h, le_toNat_eidx_iff hmono h]

private lemma toNat_eidx_eq_sInf {P : ℕ → Prop} (h : ∃ m, P m) :
    (eidx P).toNat = sInf {k : ℕ | P k} :=
  Nat.cast_injective (R := ℕ∞) ((natCast_toNat_eidx h).trans (eidx_eq_sInf h))

private lemma eidx_mono {P Q : ℕ → Prop} (hPQ : ∀ k, Q k → P k) : eidx P ≤ eidx Q :=
  le_iInf₂ fun k hk ↦ biInf_le (fun m : ℕ ↦ (m : ℕ∞)) (hPQ k hk)

private lemma toNat_eidx_mono {P Q : ℕ → Prop} (hPQ : ∀ k, Q k → P k) (hQ : ∃ m, Q m) :
    (eidx P).toNat ≤ (eidx Q).toNat := by
  have hP : ∃ m, P m := let ⟨m, hm⟩ := hQ; ⟨m, hPQ m hm⟩
  rw [← Nat.cast_le (α := ℕ∞), natCast_toNat_eidx hP, natCast_toNat_eidx hQ]
  exact eidx_mono hPQ

/-- Extended (`ℕ∞`) type I arc-chromatic index of a digraph `D`. -/
noncomputable def etypeIArcChromaticIndex (D : Digraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | D.TypeIArcColorable k}, (k : ℕ∞)

theorem etypeIArcChromaticIndex_def (D : Digraph V) :
    D.etypeIArcChromaticIndex = ⨅ k ∈ {k : ℕ | D.TypeIArcColorable k}, (k : ℕ∞) := by rfl

/-- Finite (`ℕ`) type I arc-chromatic index of a digraph `D`. -/
noncomputable def typeIArcChromaticIndex (D : Digraph V) : ℕ :=
  D.etypeIArcChromaticIndex.toNat

theorem typeIArcChromaticIndex_def (D : Digraph V) :
    D.typeIArcChromaticIndex = D.etypeIArcChromaticIndex.toNat := by rfl

/-- Extended (`ℕ∞`) two-path arc-chromatic index of a digraph `D`. -/
noncomputable def etwoPathArcChromaticIndex (D : Digraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | D.TwoPathArcColorable k}, (k : ℕ∞)

theorem etwoPathArcChromaticIndex_def (D : Digraph V) :
    D.etwoPathArcChromaticIndex = ⨅ k ∈ {k : ℕ | D.TwoPathArcColorable k}, (k : ℕ∞) := by rfl

/-- Finite (`ℕ`) two-path arc-chromatic index of a digraph `D`. -/
noncomputable def twoPathArcChromaticIndex (D : Digraph V) : ℕ :=
  D.etwoPathArcChromaticIndex.toNat

theorem twoPathArcChromaticIndex_def (D : Digraph V) :
    D.twoPathArcChromaticIndex = D.etwoPathArcChromaticIndex.toNat := by rfl

/-- Extended (`ℕ∞`) distinguishing type I arc-chromatic index of a digraph `D`. -/
noncomputable def edistTypeIArcChromaticIndex (D : Digraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | D.DistTypeIArcColorable k}, (k : ℕ∞)

theorem edistTypeIArcChromaticIndex_def (D : Digraph V) :
    D.edistTypeIArcChromaticIndex = ⨅ k ∈ {k : ℕ | D.DistTypeIArcColorable k}, (k : ℕ∞) := by rfl

/-- Finite (`ℕ`) distinguishing type I arc-chromatic index of a digraph `D`. -/
noncomputable def distTypeIArcChromaticIndex (D : Digraph V) : ℕ :=
  D.edistTypeIArcChromaticIndex.toNat

theorem distTypeIArcChromaticIndex_def (D : Digraph V) :
    D.distTypeIArcChromaticIndex = D.edistTypeIArcChromaticIndex.toNat := by rfl

/-- Extended (`ℕ∞`) distinguishing two-path arc-chromatic index of a digraph `D`. -/
noncomputable def edistTwoPathArcChromaticIndex (D : Digraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | D.DistTwoPathArcColorable k}, (k : ℕ∞)

theorem edistTwoPathArcChromaticIndex_def (D : Digraph V) :
    D.edistTwoPathArcChromaticIndex =
      ⨅ k ∈ {k : ℕ | D.DistTwoPathArcColorable k}, (k : ℕ∞) := by rfl

/-- Finite (`ℕ`) distinguishing two-path arc-chromatic index of a digraph `D`. -/
noncomputable def distTwoPathArcChromaticIndex (D : Digraph V) : ℕ :=
  D.edistTwoPathArcChromaticIndex.toNat

theorem distTwoPathArcChromaticIndex_def (D : Digraph V) :
    D.distTwoPathArcChromaticIndex = D.edistTwoPathArcChromaticIndex.toNat := by rfl

-- API for `etypeIArcChromaticIndex` and `typeIArcChromaticIndex`

theorem etypeIArcChromaticIndex_ne_top_iff {D : Digraph V} :
    D.etypeIArcChromaticIndex ≠ ⊤ ↔ ∃ m, D.TypeIArcColorable m :=
  eidx_ne_top_iff

theorem etypeIArcChromaticIndex_le_iff {D : Digraph V} {k : ℕ} :
    D.etypeIArcChromaticIndex ≤ (k : ℕ∞) ↔ D.TypeIArcColorable k :=
  eidx_le_iff fun _ _ h hle ↦ h.mono hle

theorem le_etypeIArcChromaticIndex_iff {D : Digraph V} {k : ℕ} :
    (k : ℕ∞) ≤ D.etypeIArcChromaticIndex ↔ ∀ m < k, ¬ D.TypeIArcColorable m :=
  le_eidx_iff fun _ _ h hle ↦ h.mono hle

/-- Coercion of `D.typeIArcChromaticIndex` to `ℕ∞` when `D` is type I arc-colorable. -/
theorem natCast_typeIArcChromaticIndex_eq {D : Digraph V} (h : ∃ m, D.TypeIArcColorable m) :
    (D.typeIArcChromaticIndex : ℕ∞) = D.etypeIArcChromaticIndex :=
  natCast_toNat_eidx h

/-- When `D` is type I arc-colorable, `D` achieves `D.typeIArcChromaticIndex`. -/
theorem typeIArcColorable_typeIArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.TypeIArcColorable m) : D.TypeIArcColorable D.typeIArcChromaticIndex :=
  toNat_eidx_mem (fun _ _ hc hle ↦ hc.mono hle) h

theorem typeIArcChromaticIndex_le_iff {D : Digraph V} (h : ∃ m, D.TypeIArcColorable m) {k : ℕ} :
    D.typeIArcChromaticIndex ≤ k ↔ D.TypeIArcColorable k :=
  toNat_eidx_le_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem le_typeIArcChromaticIndex_iff {D : Digraph V} (h : ∃ m, D.TypeIArcColorable m) {k : ℕ} :
    k ≤ D.typeIArcChromaticIndex ↔ ∀ m < k, ¬ D.TypeIArcColorable m :=
  le_toNat_eidx_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem typeIArcChromaticIndex_eq_iff {D : Digraph V} (h : ∃ m, D.TypeIArcColorable m) {k : ℕ} :
    D.typeIArcChromaticIndex = k ↔ D.TypeIArcColorable k ∧ ∀ m < k, ¬ D.TypeIArcColorable m :=
  toNat_eidx_eq_iff (fun _ _ hc hle ↦ hc.mono hle) h

-- API for `etwoPathArcChromaticIndex` and `twoPathArcChromaticIndex`

theorem etwoPathArcChromaticIndex_ne_top_iff {D : Digraph V} :
    D.etwoPathArcChromaticIndex ≠ ⊤ ↔ ∃ m, D.TwoPathArcColorable m :=
  eidx_ne_top_iff

theorem etwoPathArcChromaticIndex_le_iff {D : Digraph V} {k : ℕ} :
    D.etwoPathArcChromaticIndex ≤ (k : ℕ∞) ↔ D.TwoPathArcColorable k :=
  eidx_le_iff fun _ _ h hle ↦ h.mono hle

theorem le_etwoPathArcChromaticIndex_iff {D : Digraph V} {k : ℕ} :
    (k : ℕ∞) ≤ D.etwoPathArcChromaticIndex ↔ ∀ m < k, ¬ D.TwoPathArcColorable m :=
  le_eidx_iff fun _ _ h hle ↦ h.mono hle

/-- Coercion of `D.twoPathArcChromaticIndex` to `ℕ∞` when `D` is two-path arc-colorable. -/
theorem natCast_twoPathArcChromaticIndex_eq {D : Digraph V} (h : ∃ m, D.TwoPathArcColorable m) :
    (D.twoPathArcChromaticIndex : ℕ∞) = D.etwoPathArcChromaticIndex :=
  natCast_toNat_eidx h

/-- When `D` is two-path arc-colorable, `D` achieves `D.twoPathArcChromaticIndex`. -/
theorem twoPathArcColorable_twoPathArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.TwoPathArcColorable m) : D.TwoPathArcColorable D.twoPathArcChromaticIndex :=
  toNat_eidx_mem (fun _ _ hc hle ↦ hc.mono hle) h

theorem twoPathArcChromaticIndex_le_iff {D : Digraph V} (h : ∃ m, D.TwoPathArcColorable m)
    {k : ℕ} : D.twoPathArcChromaticIndex ≤ k ↔ D.TwoPathArcColorable k :=
  toNat_eidx_le_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem le_twoPathArcChromaticIndex_iff {D : Digraph V} (h : ∃ m, D.TwoPathArcColorable m)
    {k : ℕ} : k ≤ D.twoPathArcChromaticIndex ↔ ∀ m < k, ¬ D.TwoPathArcColorable m :=
  le_toNat_eidx_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem twoPathArcChromaticIndex_eq_iff {D : Digraph V} (h : ∃ m, D.TwoPathArcColorable m)
    {k : ℕ} :
    D.twoPathArcChromaticIndex = k ↔
      D.TwoPathArcColorable k ∧ ∀ m < k, ¬ D.TwoPathArcColorable m :=
  toNat_eidx_eq_iff (fun _ _ hc hle ↦ hc.mono hle) h

-- API for `edistTypeIArcChromaticIndex` and `distTypeIArcChromaticIndex`

theorem edistTypeIArcChromaticIndex_ne_top_iff {D : Digraph V} :
    D.edistTypeIArcChromaticIndex ≠ ⊤ ↔ ∃ m, D.DistTypeIArcColorable m :=
  eidx_ne_top_iff

theorem edistTypeIArcChromaticIndex_le_iff {D : Digraph V} {k : ℕ} :
    D.edistTypeIArcChromaticIndex ≤ (k : ℕ∞) ↔ D.DistTypeIArcColorable k :=
  eidx_le_iff fun _ _ h hle ↦ h.mono hle

theorem le_edistTypeIArcChromaticIndex_iff {D : Digraph V} {k : ℕ} :
    (k : ℕ∞) ≤ D.edistTypeIArcChromaticIndex ↔ ∀ m < k, ¬ D.DistTypeIArcColorable m :=
  le_eidx_iff fun _ _ h hle ↦ h.mono hle

/-- Coercion of `D.distTypeIArcChromaticIndex` to `ℕ∞` when `D` is distinguishing type I
arc-colorable. -/
theorem natCast_distTypeIArcChromaticIndex_eq {D : Digraph V}
    (h : ∃ m, D.DistTypeIArcColorable m) :
    (D.distTypeIArcChromaticIndex : ℕ∞) = D.edistTypeIArcChromaticIndex :=
  natCast_toNat_eidx h

/-- When `D` is distinguishing type I arc-colorable, `D` achieves
`D.distTypeIArcChromaticIndex`. -/
theorem distTypeIArcColorable_distTypeIArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.DistTypeIArcColorable m) :
    D.DistTypeIArcColorable D.distTypeIArcChromaticIndex :=
  toNat_eidx_mem (fun _ _ hc hle ↦ hc.mono hle) h

theorem distTypeIArcChromaticIndex_le_iff {D : Digraph V} (h : ∃ m, D.DistTypeIArcColorable m)
    {k : ℕ} : D.distTypeIArcChromaticIndex ≤ k ↔ D.DistTypeIArcColorable k :=
  toNat_eidx_le_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem le_distTypeIArcChromaticIndex_iff {D : Digraph V} (h : ∃ m, D.DistTypeIArcColorable m)
    {k : ℕ} : k ≤ D.distTypeIArcChromaticIndex ↔ ∀ m < k, ¬ D.DistTypeIArcColorable m :=
  le_toNat_eidx_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem distTypeIArcChromaticIndex_eq_iff {D : Digraph V} (h : ∃ m, D.DistTypeIArcColorable m)
    {k : ℕ} :
    D.distTypeIArcChromaticIndex = k ↔
      D.DistTypeIArcColorable k ∧ ∀ m < k, ¬ D.DistTypeIArcColorable m :=
  toNat_eidx_eq_iff (fun _ _ hc hle ↦ hc.mono hle) h

-- API for `edistTwoPathArcChromaticIndex` and `distTwoPathArcChromaticIndex`

theorem edistTwoPathArcChromaticIndex_ne_top_iff {D : Digraph V} :
    D.edistTwoPathArcChromaticIndex ≠ ⊤ ↔ ∃ m, D.DistTwoPathArcColorable m :=
  eidx_ne_top_iff

theorem edistTwoPathArcChromaticIndex_le_iff {D : Digraph V} {k : ℕ} :
    D.edistTwoPathArcChromaticIndex ≤ (k : ℕ∞) ↔ D.DistTwoPathArcColorable k :=
  eidx_le_iff fun _ _ h hle ↦ h.mono hle

theorem le_edistTwoPathArcChromaticIndex_iff {D : Digraph V} {k : ℕ} :
    (k : ℕ∞) ≤ D.edistTwoPathArcChromaticIndex ↔ ∀ m < k, ¬ D.DistTwoPathArcColorable m :=
  le_eidx_iff fun _ _ h hle ↦ h.mono hle

/-- Coercion of `D.distTwoPathArcChromaticIndex` to `ℕ∞` when `D` is distinguishing two-path
arc-colorable. -/
theorem natCast_distTwoPathArcChromaticIndex_eq {D : Digraph V}
    (h : ∃ m, D.DistTwoPathArcColorable m) :
    (D.distTwoPathArcChromaticIndex : ℕ∞) = D.edistTwoPathArcChromaticIndex :=
  natCast_toNat_eidx h

/-- When `D` is distinguishing two-path arc-colorable, `D` achieves
`D.distTwoPathArcChromaticIndex`. -/
theorem distTwoPathArcColorable_distTwoPathArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.DistTwoPathArcColorable m) :
    D.DistTwoPathArcColorable D.distTwoPathArcChromaticIndex :=
  toNat_eidx_mem (fun _ _ hc hle ↦ hc.mono hle) h

theorem distTwoPathArcChromaticIndex_le_iff {D : Digraph V}
    (h : ∃ m, D.DistTwoPathArcColorable m) {k : ℕ} :
    D.distTwoPathArcChromaticIndex ≤ k ↔ D.DistTwoPathArcColorable k :=
  toNat_eidx_le_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem le_distTwoPathArcChromaticIndex_iff {D : Digraph V}
    (h : ∃ m, D.DistTwoPathArcColorable m) {k : ℕ} :
    k ≤ D.distTwoPathArcChromaticIndex ↔ ∀ m < k, ¬ D.DistTwoPathArcColorable m :=
  le_toNat_eidx_iff (fun _ _ hc hle ↦ hc.mono hle) h

theorem distTwoPathArcChromaticIndex_eq_iff {D : Digraph V}
    (h : ∃ m, D.DistTwoPathArcColorable m) {k : ℕ} :
    D.distTwoPathArcChromaticIndex = k ↔
      D.DistTwoPathArcColorable k ∧ ∀ m < k, ¬ D.DistTwoPathArcColorable m :=
  toNat_eidx_eq_iff (fun _ _ hc hle ↦ hc.mono hle) h

-- Isomorphism invariance of arc-chromatic indices

/-- Digraph isomorphisms preserve `etypeIArcChromaticIndex`. -/
theorem Iso.etypeIArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.etypeIArcChromaticIndex = E.etypeIArcChromaticIndex := by
  simp only [etypeIArcChromaticIndex, Set.mem_ofPred_eq, ψ.typeIArcColorable_iff]

/-- Digraph isomorphisms preserve `typeIArcChromaticIndex`. -/
theorem Iso.typeIArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.typeIArcChromaticIndex = E.typeIArcChromaticIndex :=
  congrArg ENat.toNat ψ.etypeIArcChromaticIndex_eq

/-- Digraph isomorphisms preserve `etwoPathArcChromaticIndex`. -/
theorem Iso.etwoPathArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.etwoPathArcChromaticIndex = E.etwoPathArcChromaticIndex := by
  simp only [etwoPathArcChromaticIndex, Set.mem_ofPred_eq, ψ.twoPathArcColorable_iff]

/-- Digraph isomorphisms preserve `twoPathArcChromaticIndex`. -/
theorem Iso.twoPathArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.twoPathArcChromaticIndex = E.twoPathArcChromaticIndex :=
  congrArg ENat.toNat ψ.etwoPathArcChromaticIndex_eq

/-- Digraph isomorphisms preserve `edistTypeIArcChromaticIndex`. -/
theorem Iso.edistTypeIArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.edistTypeIArcChromaticIndex = E.edistTypeIArcChromaticIndex := by
  simp only [edistTypeIArcChromaticIndex, Set.mem_ofPred_eq, ψ.distTypeIArcColorable_iff]

/-- Digraph isomorphisms preserve `distTypeIArcChromaticIndex`. -/
theorem Iso.distTypeIArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.distTypeIArcChromaticIndex = E.distTypeIArcChromaticIndex :=
  congrArg ENat.toNat ψ.edistTypeIArcChromaticIndex_eq

/-- Digraph isomorphisms preserve `edistTwoPathArcChromaticIndex`. -/
theorem Iso.edistTwoPathArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.edistTwoPathArcChromaticIndex = E.edistTwoPathArcChromaticIndex := by
  simp only [edistTwoPathArcChromaticIndex, Set.mem_ofPred_eq, ψ.distTwoPathArcColorable_iff]

/-- Digraph isomorphisms preserve `distTwoPathArcChromaticIndex`. -/
theorem Iso.distTwoPathArcChromaticIndex_eq {D : Digraph V} {E : Digraph W} (ψ : D.Iso E) :
    D.distTwoPathArcChromaticIndex = E.distTwoPathArcChromaticIndex :=
  congrArg ENat.toNat ψ.edistTwoPathArcChromaticIndex_eq

-- Monotonicity inequalities among the four arc-chromatic indices

/-- Extended two-path arc-chromatic index is at most extended type I arc-chromatic index. -/
theorem etwoPathArcChromaticIndex_le_etypeIArcChromaticIndex (D : Digraph V) :
    D.etwoPathArcChromaticIndex ≤ D.etypeIArcChromaticIndex :=
  eidx_mono fun _ h ↦ h.twoPathArcColorable

/-- Extended distinguishing two-path arc-chromatic index is at most extended distinguishing
type I arc-chromatic index. -/
theorem edistTwoPathArcChromaticIndex_le_edistTypeIArcChromaticIndex (D : Digraph V) :
    D.edistTwoPathArcChromaticIndex ≤ D.edistTypeIArcChromaticIndex :=
  eidx_mono fun _ h ↦ h.distTwoPathArcColorable

/-- Extended type I arc-chromatic index is at most extended distinguishing type I arc-chromatic
index. -/
theorem etypeIArcChromaticIndex_le_edistTypeIArcChromaticIndex (D : Digraph V) :
    D.etypeIArcChromaticIndex ≤ D.edistTypeIArcChromaticIndex :=
  eidx_mono fun _ h ↦ h.typeIArcColorable

/-- Extended two-path arc-chromatic index is at most extended distinguishing two-path
arc-chromatic index. -/
theorem etwoPathArcChromaticIndex_le_edistTwoPathArcChromaticIndex (D : Digraph V) :
    D.etwoPathArcChromaticIndex ≤ D.edistTwoPathArcChromaticIndex :=
  eidx_mono fun _ h ↦ h.twoPathArcColorable

/-- When `D` is type I arc-colorable, `D.twoPathArcChromaticIndex ≤ D.typeIArcChromaticIndex`. -/
theorem twoPathArcChromaticIndex_le_typeIArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.TypeIArcColorable m) :
    D.twoPathArcChromaticIndex ≤ D.typeIArcChromaticIndex :=
  toNat_eidx_mono (fun _ hc ↦ hc.twoPathArcColorable) h

/-- When `D` is distinguishing type I arc-colorable,
`D.distTwoPathArcChromaticIndex ≤ D.distTypeIArcChromaticIndex`. -/
theorem distTwoPathArcChromaticIndex_le_distTypeIArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.DistTypeIArcColorable m) :
    D.distTwoPathArcChromaticIndex ≤ D.distTypeIArcChromaticIndex :=
  toNat_eidx_mono (fun _ hc ↦ hc.distTwoPathArcColorable) h

/-- When `D` is distinguishing type I arc-colorable,
`D.typeIArcChromaticIndex ≤ D.distTypeIArcChromaticIndex`. -/
theorem typeIArcChromaticIndex_le_distTypeIArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.DistTypeIArcColorable m) :
    D.typeIArcChromaticIndex ≤ D.distTypeIArcChromaticIndex :=
  toNat_eidx_mono (fun _ hc ↦ hc.typeIArcColorable) h

/-- When `D` is distinguishing two-path arc-colorable,
`D.twoPathArcChromaticIndex ≤ D.distTwoPathArcChromaticIndex`. -/
theorem twoPathArcChromaticIndex_le_distTwoPathArcChromaticIndex {D : Digraph V}
    (h : ∃ m, D.DistTwoPathArcColorable m) :
    D.twoPathArcChromaticIndex ≤ D.distTwoPathArcChromaticIndex :=
  toNat_eidx_mono (fun _ hc ↦ hc.twoPathArcColorable) h

-- Finiteness on finite loopless digraphs

private lemma isTypeIArcColoring_of_injective {α : Type*} {D : Digraph V} (hD : D.IsLoopless)
    {c : D.arcSet → α} (hc : Injective c) : D.IsTypeIArcColoring c := by
  intro u v w huv hvw heq
  have hpair : (u, v) = (v, w) := congrArg Subtype.val (hc heq)
  exact hD.ne_of_adj huv (Prod.mk.inj hpair).1

/-- Every loopless digraph with finite arc set is type I arc-colorable using
`Fintype.card D.arcSet` colours by assigning pairwise distinct colours to all arcs. -/
theorem IsLoopless.typeIArcColorable_card_arcSet {D : Digraph V}
    (hD : D.IsLoopless) [Fintype D.arcSet] : D.TypeIArcColorable (Fintype.card D.arcSet) :=
  ⟨Fintype.equivFin D.arcSet,
    isTypeIArcColoring_of_injective hD (Fintype.equivFin D.arcSet).injective⟩

/-- Every loopless digraph on a `Fintype` vertex set is type I arc-colorable using `D.arcCount`
colours. -/
theorem IsLoopless.typeIArcColorable_arcCount [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.TypeIArcColorable D.arcCount := by
  classical
  have hcard : Fintype.card D.arcSet = D.arcCount := by
    rw [arcCount_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hcard ▸ hD.typeIArcColorable_card_arcSet

/-- Every loopless digraph on a finite vertex type admits a finite type I arc-colouring. -/
theorem IsLoopless.exists_typeIArcColorable [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ k, D.TypeIArcColorable k := by
  cases nonempty_fintype V
  exact ⟨D.arcCount, hD.typeIArcColorable_arcCount⟩

/-- On a finite vertex type, a loopless digraph has finite `etypeIArcChromaticIndex`. -/
theorem IsLoopless.etypeIArcChromaticIndex_ne_top [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : D.etypeIArcChromaticIndex ≠ ⊤ :=
  etypeIArcChromaticIndex_ne_top_iff.mpr hD.exists_typeIArcColorable

/-- On a finite vertex type, a loopless digraph has finite `etwoPathArcChromaticIndex`. -/
theorem IsLoopless.etwoPathArcChromaticIndex_ne_top [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : D.etwoPathArcChromaticIndex ≠ ⊤ :=
  etwoPathArcChromaticIndex_ne_top_iff.mpr <|
    let ⟨k, hk⟩ := hD.exists_typeIArcColorable; ⟨k, hk.twoPathArcColorable⟩

end ArcChromaticIndices

end Digraph

namespace SimpleGraph

section SymmetricDigraphArcColoring
variable {V α : Type*}

/-- On the bidirected digraph `G.toDigraph` of a simple graph `G`, a vertex `v` is fixed by an
arc-colouring `c` if and only if every graph automorphism `ψ : G.Aut` whose induced digraph
automorphism `G.toDigraphAutEquiv.symm ψ` preserves `c` fixes `v`. -/
theorem isFixedByArcColoring_toDigraph_iff {G : SimpleGraph V} {c : G.toDigraph.arcSet → α}
    {v : V} :
    G.toDigraph.IsFixedByArcColoring c v ↔
      ∀ ψ : G.Aut, G.toDigraph.ArcColoringPreservedBy c (G.toDigraphAutEquiv.symm ψ) →
        ψ v = v := by
  rw [Digraph.isFixedByArcColoring_iff]
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · simpa [toDigraphAutEquiv_symm_apply] using h (G.toDigraphAutEquiv.symm ψ) hψ
  · have h' := h (G.toDigraphAutEquiv φ) (by simpa using hφ)
    simpa [toDigraphAutEquiv_apply] using h'

/-- On the bidirected digraph `G.toDigraph` of a simple graph `G`, an arc-colouring `c` is
distinguishing if and only if the identity `1 : G.Aut` is the unique graph automorphism whose
induced digraph automorphism preserves `c`. -/
theorem isDistinguishingArcColoring_toDigraph_iff {G : SimpleGraph V}
    {c : G.toDigraph.arcSet → α} :
    G.toDigraph.IsDistinguishingArcColoring c ↔
      ∀ ψ : G.Aut, G.toDigraph.ArcColoringPreservedBy c (G.toDigraphAutEquiv.symm ψ) →
        ψ = 1 := by
  rw [Digraph.isDistinguishingArcColoring_iff_forall_fixed]
  refine ⟨fun h ψ hψ ↦ ?_, fun h v ↦ isFixedByArcColoring_toDigraph_iff.mpr fun ψ hψ ↦ ?_⟩
  · ext v; exact isFixedByArcColoring_toDigraph_iff.mp (h v) ψ hψ
  · exact congrArg (fun f : G.Aut ↦ f v) (h ψ hψ)

/-- For any simple graph `G` on a finite vertex type, `G.toDigraph` admits a finite type I
arc-colouring. -/
theorem exists_typeIArcColorable_toDigraph [Finite V] (G : SimpleGraph V) :
    ∃ k, G.toDigraph.TypeIArcColorable k :=
  G.isLoopless_toDigraph.exists_typeIArcColorable

/-- For any simple graph `G` on a finite vertex type, `G.toDigraph` admits a finite two-path-free
arc-colouring. -/
theorem exists_twoPathArcColorable_toDigraph [Finite V] (G : SimpleGraph V) :
    ∃ k, G.toDigraph.TwoPathArcColorable k :=
  let ⟨k, hk⟩ := G.exists_typeIArcColorable_toDigraph; ⟨k, hk.twoPathArcColorable⟩

/-- For any simple graph `G` on a finite vertex type,
`G.toDigraph.etypeIArcChromaticIndex ≠ ⊤`. -/
theorem etypeIArcChromaticIndex_toDigraph_ne_top [Finite V] (G : SimpleGraph V) :
    G.toDigraph.etypeIArcChromaticIndex ≠ ⊤ :=
  G.isLoopless_toDigraph.etypeIArcChromaticIndex_ne_top

/-- For any simple graph `G` on a finite vertex type,
`G.toDigraph.etwoPathArcChromaticIndex ≠ ⊤`. -/
theorem etwoPathArcChromaticIndex_toDigraph_ne_top [Finite V] (G : SimpleGraph V) :
    G.toDigraph.etwoPathArcChromaticIndex ≠ ⊤ :=
  G.isLoopless_toDigraph.etwoPathArcChromaticIndex_ne_top

/-- For any simple graph `G` on a finite vertex type, `G.toDigraph` achieves its finite type I
arc-chromatic index. -/
theorem typeIArcColorable_toDigraph_typeIArcChromaticIndex [Finite V] (G : SimpleGraph V) :
    G.toDigraph.TypeIArcColorable G.toDigraph.typeIArcChromaticIndex :=
  Digraph.typeIArcColorable_typeIArcChromaticIndex G.exists_typeIArcColorable_toDigraph

/-- For any simple graph `G` on a finite vertex type, `G.toDigraph` achieves its finite two-path
arc-chromatic index. -/
theorem twoPathArcColorable_toDigraph_twoPathArcChromaticIndex [Finite V] (G : SimpleGraph V) :
    G.toDigraph.TwoPathArcColorable G.toDigraph.twoPathArcChromaticIndex :=
  Digraph.twoPathArcColorable_twoPathArcChromaticIndex G.exists_twoPathArcColorable_toDigraph

/-- For any simple graph `G` on a finite vertex type, the two-path arc-chromatic index of
`G.toDigraph` is at most its type I arc-chromatic index. -/
theorem twoPathArcChromaticIndex_toDigraph_le_typeIArcChromaticIndex [Finite V]
    (G : SimpleGraph V) :
    G.toDigraph.twoPathArcChromaticIndex ≤ G.toDigraph.typeIArcChromaticIndex :=
  Digraph.twoPathArcChromaticIndex_le_typeIArcChromaticIndex G.exists_typeIArcColorable_toDigraph

/-- For any connected simple graph `G` on a finite vertex type, `G.toDigraph` admits a finite
distinguishing type I arc-colouring. -/
theorem Connected.exists_distTypeIArcColorable_toDigraph [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ k, G.toDigraph.DistTypeIArcColorable k := by
  classical
  cases nonempty_fintype V
  by_cases hsub : Subsingleton V
  · refine ⟨0, Digraph.distTypeIArcColorable_zero_iff.mpr ⟨?_, hsub⟩⟩
    exact ⟨fun e ↦ e.property.ne (hsub.elim e.val.1 e.val.2)⟩
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let e := Fintype.equivFin G.toDigraph.arcSet
    refine ⟨Fintype.card G.toDigraph.arcSet, e, ?_, ?_⟩
    · intro u v w huv hvw heq
      have hpair : (u, v) = (v, w) := congrArg Subtype.val (e.injective heq)
      exact G.isLoopless_toDigraph.ne_of_adj huv (Prod.mk.inj hpair).1
    · rw [Digraph.isDistinguishingArcColoring_iff_forall_fixed]
      intro v φ hφ
      obtain ⟨u, huv_ne⟩ := exists_ne v
      obtain ⟨w, hvw⟩ : ∃ w, G.Adj v w := by
        obtain ⟨p⟩ := hG v u
        match p with
        | .nil => exact absurd rfl huv_ne.symm
        | .cons hvw _ => exact ⟨_, hvw⟩
      have heq := e.injective (hφ hvw)
      exact (Prod.mk.inj (congrArg Subtype.val heq)).1

/-- For any connected simple graph `G` on a finite vertex type, `G.toDigraph` admits a finite
distinguishing two-path-free arc-colouring. -/
theorem Connected.exists_distTwoPathArcColorable_toDigraph [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ k, G.toDigraph.DistTwoPathArcColorable k :=
  let ⟨k, hk⟩ := hG.exists_distTypeIArcColorable_toDigraph; ⟨k, hk.distTwoPathArcColorable⟩

/-- For any connected simple graph `G` on a finite vertex type,
`G.toDigraph.edistTypeIArcChromaticIndex ≠ ⊤`. -/
theorem Connected.edistTypeIArcChromaticIndex_toDigraph_ne_top [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.toDigraph.edistTypeIArcChromaticIndex ≠ ⊤ :=
  Digraph.edistTypeIArcChromaticIndex_ne_top_iff.mpr hG.exists_distTypeIArcColorable_toDigraph

/-- For any connected simple graph `G` on a finite vertex type,
`G.toDigraph.edistTwoPathArcChromaticIndex ≠ ⊤`. -/
theorem Connected.edistTwoPathArcChromaticIndex_toDigraph_ne_top [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.toDigraph.edistTwoPathArcChromaticIndex ≠ ⊤ :=
  Digraph.edistTwoPathArcChromaticIndex_ne_top_iff.mpr hG.exists_distTwoPathArcColorable_toDigraph

/-- For any connected simple graph `G` on a finite vertex type, `G.toDigraph` achieves its finite
distinguishing type I arc-chromatic index. -/
theorem Connected.distTypeIArcColorable_toDigraph_distTypeIArcChromaticIndex [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.toDigraph.DistTypeIArcColorable G.toDigraph.distTypeIArcChromaticIndex :=
  Digraph.distTypeIArcColorable_distTypeIArcChromaticIndex
    hG.exists_distTypeIArcColorable_toDigraph

/-- For any connected simple graph `G` on a finite vertex type, `G.toDigraph` achieves its finite
distinguishing two-path arc-chromatic index. -/
theorem Connected.distTwoPathArcColorable_toDigraph_distTwoPathArcChromaticIndex [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.toDigraph.DistTwoPathArcColorable G.toDigraph.distTwoPathArcChromaticIndex :=
  Digraph.distTwoPathArcColorable_distTwoPathArcChromaticIndex
    hG.exists_distTwoPathArcColorable_toDigraph

/-- For any connected simple graph `G` on a finite vertex type,
`G.toDigraph.distTwoPathArcChromaticIndex ≤ G.toDigraph.distTypeIArcChromaticIndex`. -/
theorem Connected.distTwoPathArcChromaticIndex_toDigraph_le_distTypeIArcChromaticIndex
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.toDigraph.distTwoPathArcChromaticIndex ≤ G.toDigraph.distTypeIArcChromaticIndex :=
  Digraph.distTwoPathArcChromaticIndex_le_distTypeIArcChromaticIndex
    hG.exists_distTypeIArcColorable_toDigraph

/-- For any connected simple graph `G` on a finite vertex type,
`G.toDigraph.typeIArcChromaticIndex ≤ G.toDigraph.distTypeIArcChromaticIndex`. -/
theorem Connected.typeIArcChromaticIndex_toDigraph_le_distTypeIArcChromaticIndex
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.toDigraph.typeIArcChromaticIndex ≤ G.toDigraph.distTypeIArcChromaticIndex :=
  Digraph.typeIArcChromaticIndex_le_distTypeIArcChromaticIndex
    hG.exists_distTypeIArcColorable_toDigraph

/-- For any connected simple graph `G` on a finite vertex type,
`G.toDigraph.twoPathArcChromaticIndex ≤ G.toDigraph.distTwoPathArcChromaticIndex`. -/
theorem Connected.twoPathArcChromaticIndex_toDigraph_le_distTwoPathArcChromaticIndex
    [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.toDigraph.twoPathArcChromaticIndex ≤ G.toDigraph.distTwoPathArcChromaticIndex :=
  Digraph.twoPathArcChromaticIndex_le_distTwoPathArcChromaticIndex
    hG.exists_distTwoPathArcColorable_toDigraph

end SymmetricDigraphArcColoring

section PoljakRodl
variable {V : Type*}

/-- **Set-difference list rule for type I arc-colourings**: if each vertex `v` of a simple graph
`G` is assigned a finite colour list `L v` such that every arc `(u, v)` receives a colour in
`L v \ L u`, then `c` is a type I arc-colouring of `G.toDigraph`. -/
theorem toDigraph_isTypeIArcColoring_of_mem_sdiff {α : Type*} [DecidableEq α]
    (G : SimpleGraph V) (L : V → Finset α) {c : G.toDigraph.arcSet → α}
    (hc : ∀ ⦃u v : V⦄ (huv : G.Adj u v), c ⟨(u, v), huv⟩ ∈ L v \ L u) :
    G.toDigraph.IsTypeIArcColoring c := by
  rw [Digraph.isTypeIArcColoring_iff]
  intro u v w huv hvw heq
  exact (mem_sdiff.mp (hc hvw)).2 (heq ▸ (mem_sdiff.mp (hc huv)).1)

/-- **Poljak–Rödl Theorem (1981)** on arbitrary simple graphs: the bidirected digraph
`G.toDigraph` is type I `k`-arc-colorable if and only if `G` is properly
`k.choose (k / 2)`-vertex-colorable. -/
theorem typeIArcColorable_toDigraph_iff (G : SimpleGraph V) (k : ℕ) :
    G.toDigraph.TypeIArcColorable k ↔ G.Colorable (k.choose (k / 2)) := by
  classical
  rw [Digraph.typeIArcColorable_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [Digraph.isTypeIArcColoring_iff] at hc
    have hsperner :
        ∀ A : Finset (Finset (Fin k)),
          A ⊆ Finset.univ →
          IsAntichain (· ≤ ·) (A : Set (Finset (Fin k))) →
          #A ≤ k.choose (k / 2) := by
      intro A _ hA
      simpa using hA.sperner
    obtain ⟨𝒞, h𝒞_card, h𝒞_chain, _, h𝒞_union⟩ :=
      Finset.exists_chain_partition_of_forall_antichain_le
        (Finset.univ : Finset (Finset (Fin k))) hsperner
    let outCols : V → Finset (Fin k) := fun v ↦
      Finset.univ.filter fun a : Fin k ↦ ∃ w : V, ∃ hvw : G.Adj v w, c ⟨(v, w), hvw⟩ = a
    have hincomp : ∀ ⦃u v : V⦄, G.Adj u v → ¬ outCols u ≤ outCols v := by
      intro u v huv hsub
      have hmem : c ⟨(u, v), huv⟩ ∈ outCols u := by
        simp only [outCols, mem_filter, mem_univ, true_and]
        exact ⟨v, huv, rfl⟩
      obtain ⟨w, hvw, heq⟩ := (mem_filter.mp (hsub hmem)).2
      exact hc huv hvw heq.symm
    have hexC : ∀ v : V, ∃ C : 𝒞, outCols v ∈ C.val := by
      intro v
      have hmem : outCols v ∈ 𝒞.biUnion id := by
        rw [h𝒞_union]; exact mem_univ _
      obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp hmem
      exact ⟨⟨C, hC⟩, hvC⟩
    let col : G.Coloring 𝒞 := Coloring.mk (fun v ↦ (hexC v).choose) fun {u v} huv heq ↦ by
      have hu : outCols u ∈ (hexC u).choose.val := (hexC u).choose_spec
      have hv : outCols v ∈ (hexC u).choose.val := heq ▸ (hexC v).choose_spec
      have hchain := (h𝒞_chain _ (hexC u).choose.property).2.2
      rcases hchain.total hu hv with hle | hle
      · exact hincomp huv hle
      · exact hincomp huv.symm hle
    have hcol_card : G.Colorable (Fintype.card 𝒞) := col.colorable
    rw [Fintype.card_coe] at hcol_card
    exact hcol_card.mono h𝒞_card
  · intro hcol
    let P : Finset (Finset (Fin k)) := powersetCard (k / 2) Finset.univ
    have hcard : k.choose (k / 2) ≤ Fintype.card P := by
      simp [P]
    let L : G.Coloring P := hcol.toColoring hcard
    have hex : ∀ e : G.toDigraph.arcSet, ((L e.val.2).val \ (L e.val.1).val).Nonempty := by
      intro e
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have hsub : (L e.val.2).val ⊆ (L e.val.1).val := sdiff_eq_empty_iff_subset.mp hemp
      have hc1 : #(L e.val.1).val = k / 2 := (mem_powersetCard.mp (L e.val.1).property).2
      have hc2 : #(L e.val.2).val = k / 2 := (mem_powersetCard.mp (L e.val.2).property).2
      have heq : (L e.val.2).val = (L e.val.1).val :=
        eq_of_subset_of_card_le hsub (hc1.trans hc2.symm).le
      exact L.valid e.property.symm (Subtype.ext heq)
    refine ⟨fun e ↦ (hex e).choose,
      toDigraph_isTypeIArcColoring_of_mem_sdiff G (fun v ↦ (L v).val) fun u v huv ↦ ?_⟩
    exact (hex ⟨(u, v), huv⟩).choose_spec

private lemma le_centralBinom (n : ℕ) : n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ (2 * n + 1).choose n := Nat.choose_pos (by omega)
    have h1 : (2 * (n + 1)).choose (n + 1) =
        (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) := by
      simpa [Nat.mul_add] using Nat.choose_succ_succ (2 * n + 1) n
    have h2 : (2 * n + 1).choose (n + 1) =
        (2 * n).choose n + (2 * n).choose (n + 1) :=
      Nat.choose_succ_succ (2 * n) n
    omega

/-- **Poljak–Rödl Chromatic Index Formula** for any simple graph `G` with finite chromatic number:
`G.toDigraph.typeIArcChromaticIndex` equals the least `k : ℕ` with
`G.chromaticNumber ≤ k.choose (k / 2)`. -/
theorem typeIArcChromaticIndex_toDigraph_of_chromaticNumber_ne_top {G : SimpleGraph V}
    (hχ : G.chromaticNumber ≠ ⊤) :
    G.toDigraph.typeIArcChromaticIndex =
      sInf {k : ℕ | G.chromaticNumber ≤ (k.choose (k / 2) : ℕ∞)} := by
  obtain ⟨n, hn⟩ := G.chromaticNumber_ne_top_iff_exists.mp hχ
  have hdiv : (2 * n) / 2 = n := by omega
  have hex : ∃ m, G.toDigraph.TypeIArcColorable m :=
    ⟨2 * n, (G.typeIArcColorable_toDigraph_iff (2 * n)).mpr
      (hn.mono (hdiv.symm ▸ le_centralBinom n))⟩
  have hcast := Digraph.natCast_typeIArcChromaticIndex_eq hex
  have heq_set :
      {k : ℕ | G.toDigraph.TypeIArcColorable k} =
        {k : ℕ | G.chromaticNumber ≤ (k.choose (k / 2) : ℕ∞)} := by
    ext k
    simp only [Set.mem_ofPred_eq, typeIArcColorable_toDigraph_iff,
      chromaticNumber_le_iff_colorable]
  have hsInf : G.toDigraph.etypeIArcChromaticIndex =
      (sInf {k : ℕ | G.toDigraph.TypeIArcColorable k} : ℕ) := by
    rw [ENat.natCast_sInf (s := {k : ℕ | G.toDigraph.TypeIArcColorable k}) hex,
      Digraph.etypeIArcChromaticIndex_def]
  exact (Nat.cast_injective (R := ℕ∞) (hcast.trans hsInf)).trans (congrArg sInf heq_set)

/-- **Poljak–Rödl Chromatic Index Formula** for any simple graph `G` on a finite vertex type:
`G.toDigraph.typeIArcChromaticIndex` equals the least `k : ℕ` with
`G.chromaticNumber ≤ k.choose (k / 2)`. -/
theorem typeIArcChromaticIndex_toDigraph [Finite V] (G : SimpleGraph V) :
    G.toDigraph.typeIArcChromaticIndex =
      sInf {k : ℕ | G.chromaticNumber ≤ (k.choose (k / 2) : ℕ∞)} := by
  cases nonempty_fintype V
  exact typeIArcChromaticIndex_toDigraph_of_chromaticNumber_ne_top
    (G.chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩)

end PoljakRodl

end SimpleGraph

namespace Digraph

section ConjectureAndWitnesses
open SimpleGraph (completeGraph)

/-- **Conjecture (Kalinowski, Pilśniak, and Prorok, *Discrete Mathematics*, 2026,
DOI `10.1016/j.disc.2025.114816`)**: for every integer `n ≥ 5`, the distinguishing two-path
arc-chromatic index of the complete symmetric digraph `(completeGraph (Fin n)).toDigraph` equals
one plus the two-path arc-chromatic index of `(completeGraph (Fin ((n + 1) / 2))).toDigraph`. -/
def DistTwoPathCompleteConjecture : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    (completeGraph (Fin n)).toDigraph.distTwoPathArcChromaticIndex =
      (completeGraph (Fin ((n + 1) / 2))).toDigraph.twoPathArcChromaticIndex + 1

theorem distTwoPathCompleteConjecture_def :
    DistTwoPathCompleteConjecture =
      ∀ n : ℕ, 5 ≤ n →
        (completeGraph (Fin n)).toDigraph.distTwoPathArcChromaticIndex =
          (completeGraph (Fin ((n + 1) / 2))).toDigraph.twoPathArcChromaticIndex + 1 := by rfl

@[simp, grind =] theorem distTwoPathCompleteConjecture_iff :
    DistTwoPathCompleteConjecture ↔
      ∀ n : ℕ, 5 ≤ n →
        (completeGraph (Fin n)).toDigraph.distTwoPathArcChromaticIndex =
          (completeGraph (Fin ((n + 1) / 2))).toDigraph.twoPathArcChromaticIndex + 1 := .rfl

private lemma connected_completeGraph_fin_two : (completeGraph (Fin 2)).Connected where
  preconnected u v := by
    by_cases huv : u = v
    · subst huv; exact .rfl
    · exact SimpleGraph.Adj.reachable huv
  nonempty := ⟨0⟩

private lemma not_isEmpty_arcSet_completeGraph_fin_two :
    ¬ IsEmpty (completeGraph (Fin 2)).toDigraph.arcSet :=
  fun h ↦ h.false ⟨(0, 1), Fin.zero_ne_one⟩

private lemma distTypeIArcColorable_completeGraph_fin_two :
    (completeGraph (Fin 2)).toDigraph.DistTypeIArcColorable 2 := by
  refine ⟨fun e ↦ e.val.1, ?_, ?_⟩
  · rw [isTypeIArcColoring_iff]
    intro u v _ huv _
    exact huv
  · rw [isDistinguishingArcColoring_iff_forall_fixed]
    intro v
    rw [isFixedByArcColoring_iff]
    intro φ hφ
    fin_cases v
    · exact hφ (v := 1) Fin.zero_ne_one
    · exact hφ (v := 0) Fin.zero_ne_one.symm

/-- On `(completeGraph (Fin 2)).toDigraph`, the type I arc-chromatic index is `2`. -/
theorem typeIArcChromaticIndex_completeGraph_fin_two :
    (completeGraph (Fin 2)).toDigraph.typeIArcChromaticIndex = 2 := by
  rw [typeIArcChromaticIndex_eq_iff
    (SimpleGraph.exists_typeIArcColorable_toDigraph (completeGraph (Fin 2)))]
  refine ⟨distTypeIArcColorable_completeGraph_fin_two.typeIArcColorable, fun m hm ↦ ?_⟩
  interval_cases m
  · rw [typeIArcColorable_zero_iff]; exact not_isEmpty_arcSet_completeGraph_fin_two
  · rintro ⟨c, hc⟩
    rw [isTypeIArcColoring_iff] at hc
    exact hc (u := 0) (v := 1) (w := 0) Fin.zero_ne_one Fin.zero_ne_one.symm
      (Subsingleton.elim _ _)

/-- On `(completeGraph (Fin 2)).toDigraph`, the two-path arc-chromatic index is `1`, strictly
smaller than its type I and distinguishing two-path arc-chromatic indices (`2`). -/
theorem twoPathArcChromaticIndex_completeGraph_fin_two :
    (completeGraph (Fin 2)).toDigraph.twoPathArcChromaticIndex = 1 := by
  rw [twoPathArcChromaticIndex_eq_iff
    (SimpleGraph.exists_twoPathArcColorable_toDigraph (completeGraph (Fin 2)))]
  refine ⟨⟨fun _ ↦ 0, ?_⟩, fun m hm ↦ ?_⟩
  · rw [isTwoPathFreeArcColoring_iff]
    intro u v w huv hvw huw
    have huv' : u ≠ v := huv
    have hvw' : v ≠ w := hvw
    omega
  · interval_cases m
    rw [twoPathArcColorable_zero_iff]; exact not_isEmpty_arcSet_completeGraph_fin_two

/-- On `(completeGraph (Fin 2)).toDigraph`, the distinguishing two-path arc-chromatic index is
`2`, strictly larger than its non-distinguishing two-path arc-chromatic index (`1`). -/
theorem distTwoPathArcChromaticIndex_completeGraph_fin_two :
    (completeGraph (Fin 2)).toDigraph.distTwoPathArcChromaticIndex = 2 := by
  rw [distTwoPathArcChromaticIndex_eq_iff
    connected_completeGraph_fin_two.exists_distTwoPathArcColorable_toDigraph]
  refine ⟨distTypeIArcColorable_completeGraph_fin_two.distTwoPathArcColorable, fun m hm ↦ ?_⟩
  interval_cases m
  · rw [distTwoPathArcColorable_zero_iff]
    exact fun h ↦ not_isEmpty_arcSet_completeGraph_fin_two h.1
  · rintro ⟨c, _, hd⟩
    rw [isDistinguishingArcColoring_iff] at hd
    let φ : (completeGraph (Fin 2)).toDigraph.Iso (completeGraph (Fin 2)).toDigraph :=
      { toEquiv := Equiv.swap 0 1
        map_rel_iff' := by simp [completeGraph] }
    have hpres : (completeGraph (Fin 2)).toDigraph.ArcColoringPreservedBy c φ :=
      fun _ _ _ ↦ Subsingleton.elim _ _
    have hid := congrArg (fun f : (completeGraph (Fin 2)).toDigraph.Iso _ ↦ f 0) (hd φ hpres)
    simp [φ] at hid

/-- On `(completeGraph (Fin 2)).toDigraph`, the distinguishing type I arc-chromatic index is
`2`. -/
theorem distTypeIArcChromaticIndex_completeGraph_fin_two :
    (completeGraph (Fin 2)).toDigraph.distTypeIArcChromaticIndex = 2 := by
  apply le_antisymm
  · exact (distTypeIArcChromaticIndex_le_iff
      connected_completeGraph_fin_two.exists_distTypeIArcColorable_toDigraph).mpr
      distTypeIArcColorable_completeGraph_fin_two
  · have h2 := connected_completeGraph_fin_two
    calc
      2 = (completeGraph (Fin 2)).toDigraph.distTwoPathArcChromaticIndex :=
        distTwoPathArcChromaticIndex_completeGraph_fin_two.symm
      _ ≤ (completeGraph (Fin 2)).toDigraph.distTypeIArcChromaticIndex :=
        h2.distTwoPathArcChromaticIndex_toDigraph_le_distTypeIArcChromaticIndex

end ConjectureAndWitnesses

end Digraph
