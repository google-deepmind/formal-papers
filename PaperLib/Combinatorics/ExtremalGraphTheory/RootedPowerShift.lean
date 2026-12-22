module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.ExtremalGraphTheory.AlmostRegular
import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
import PaperLib.Combinatorics.ExtremalGraphTheory.BukhConlon

/-!
# Kang–Kim–Liu Rooted-Power Shifting Theorem and Realisable Turán Exponents

This module formalizes the rooted color-shift operation on `2`-colored finite simple graphs and the
Kang–Kim–Liu rooted-power shifting theorem on canonical Mathlib `SimpleGraph` carriers under
standard Lean axioms:

1. **Rooted color-shift (`SimpleGraph.rootedColorShift`, `SimpleGraph.rootedColorShiftRoots`)**:
   for a `2`-colored graph `(H, c)` on `V` with root set `R : Finset V`, we form the graph
   `H.rootedColorShift c` on `V ⊕ Fin 2` by adjoining two new roots `.inr 0` and `.inr 1` joined
   respectively to the color classes `{u | c u = 1}` and `{u | c u = 0}`, with root set
   `rootedColorShiftRoots R = R.map .inl ∪ {.inr 0, .inr 1}`. We establish decidability,
   `2`-coloring bipartiteness, connectedness for connected graphs on `[Nontrivial V]`, the exact
   density shift `rootedDensity = H.rootedDensity R + 1` (when `Finset.univ \ R` is nonempty), and
   balancedness equivalence `IsBalancedRooted` (when `R` is nonempty).
2. **Kang–Kim–Liu Rooted-Power Shifting Theorem
   (`SimpleGraph.exists_extremalNumber_rootedPower_rootedColorShift_le`)**:
   if `H` is connected with nonempty root set, `1 ≤ H.rootedDensity R`, `1 ≤ t`, and
   $\mathrm{ex}(n, H^t) \le C\, n^{2 - 1/\rho(H, R)}$, then passing through
   `exists_almostRegular_inducedSubgraph` at $\varepsilon = \rho / (\rho + 1)$, taking a maximum cut
   via `exists_isMaxCut`, counting quadruples $(r_0, r_1, u, w)$ to isolate a dense bipartite
   common-neighborhood subgraph, extracting a copy of $H^t$, and aligning its `2`-coloring via
   connectedness yields
   $\mathrm{ex}(n, (H_{\mathrm{shift}})^t) \le C'\, n^{2 - 1/(\rho(H, R) + 1)}$.
3. **Iterated shifts and realisable Turán exponent families**:
   iterating `p` color-shifts produces explicit connected balanced bipartite rooted graphs
   (`SimpleGraph.rootedColorShiftIter`) on `V ⊕ (Fin p × Fin 2)` of rooted density `ρ + p`,
   transferring upper bounds (`SimpleGraph.exists_extremalNumber_rootedPower_shiftIter_le`) and,
   via `SimpleGraph.exists_le_extremalNumber_rootedPower`, matching two-sided asymptotic bounds
   $\Theta(n^{2 - 1/(\rho + p)})$ (`SimpleGraph.exists_shift_realisable_family`).
4. **Non-vacuity and sharpness witnesses**:
   explicit realization of `2 - 1 / (1 + p)` on shifted powers of `(K_2, {0})`, together with
   sharpness counterexamples on `∅`, `Finset.univ`, and `Fin 1`.

## Main declarations

- `SimpleGraph.rootedColorShift`, `SimpleGraph.rootedColorShiftRoots`,
  `SimpleGraph.rootedColorShiftColoring`, `SimpleGraph.rootedColorShift_isBipartite`,
  `SimpleGraph.rootedColorShift_connected`, `SimpleGraph.rootedDensity_rootedColorShift`,
  `SimpleGraph.isBalancedRooted_rootedColorShift_iff`.
- `SimpleGraph.exists_extremalNumber_rootedPower_rootedColorShift_le`,
  `SimpleGraph.exists_extremalNumber_rootedPower_rootedColorShift_le_of_pos`.
- `SimpleGraph.RootedColorShiftIterVertex`, `SimpleGraph.rootedColorShiftIter`,
  `SimpleGraph.rootedColorShiftRootsIter`, `SimpleGraph.rootedColorShiftIterColoring`,
  `SimpleGraph.extremalNumber_rootedPower_shiftIter_le`,
  `SimpleGraph.exists_extremalNumber_rootedPower_shiftIter_le`,
  `SimpleGraph.exists_shift_realisable_family`.
- `SimpleGraph.exists_realisable_exponent_one_add_inv`,
  `SimpleGraph.isBalancedRooted_rootedColorShift_empty_completeGraph_fin_two`,
  `SimpleGraph.rootedDensity_rootedColorShift_univ_completeGraph_fin_two`,
  `SimpleGraph.not_connected_rootedColorShift_bot_fin_one`.

## References

* David Conlon, Oliver Janzer, *Rational exponents near two*, arXiv:2203.03375 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

universe u

namespace SimpleGraph

private lemma fin_two_dichotomy (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma fin_two_ne_iff_eq_one_sub {a b : Fin 2} : a ≠ b ↔ b = 1 - a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin_two_ne_one_sub (a : Fin 2) : a ≠ 1 - a := by
  fin_cases a <;> decide

/-! ### 1. Rooted Color-Shift Graph and Root Set -/

section RootedColorShift

variable {V : Type*}

/-- The **rooted color-shift** of a simple graph `H : SimpleGraph V` equipped with a `2`-coloring
`c : H.Coloring (Fin 2)` is the graph on `V ⊕ Fin 2` obtained by joining each new vertex `.inr b`
to every `.inl u` with `c u ≠ b`. -/
def rootedColorShift (H : SimpleGraph V) (c : H.Coloring (Fin 2)) :
    SimpleGraph (V ⊕ Fin 2) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr b => c u ≠ b
    | .inr b, .inl u => c u ≠ b
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x with | inl u => exact H.loopless.irrefl u h | inr _ => exact h⟩

lemma rootedColorShift_def (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (x y : V ⊕ Fin 2) :
    (H.rootedColorShift c).Adj x y ↔
      match x, y with
      | .inl u, .inl v => H.Adj u v
      | .inl u, .inr b => c u ≠ b
      | .inr b, .inl u => c u ≠ b
      | .inr _, .inr _ => False := by
  cases x <;> cases y <;> rfl

/-- Decidability of adjacency in `H.rootedColorShift c`. -/
instance instDecidableRelRootedColorShift (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : H.Coloring (Fin 2)) : DecidableRel (H.rootedColorShift c).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl u, .inr b => inferInstanceAs (Decidable (c u ≠ b))
  | .inr b, .inl u => inferInstanceAs (Decidable (c u ≠ b))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

@[simp, grind =]
lemma rootedColorShift_adj_inl_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {u v : V} :
    (H.rootedColorShift c).Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  rfl

@[simp, grind =]
lemma rootedColorShift_adj_inl_inr {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {u : V}
    {b : Fin 2} :
    (H.rootedColorShift c).Adj (.inl u) (.inr b) ↔ c u ≠ b := by
  rfl

@[simp, grind =]
lemma rootedColorShift_adj_inr_inl {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {b : Fin 2}
    {u : V} :
    (H.rootedColorShift c).Adj (.inr b) (.inl u) ↔ c u ≠ b := by
  rfl

@[simp]
lemma rootedColorShift_adj_inr_inr {H : SimpleGraph V} {c : H.Coloring (Fin 2)} {b₁ b₂ : Fin 2} :
    ¬(H.rootedColorShift c).Adj (.inr b₁) (.inr b₂) := by
  exact id

/-- The shifted root set `R.map .inl ∪ {.inr 0, .inr 1}` inside `V ⊕ Fin 2`. -/
def rootedColorShiftRoots (R : Finset V) : Finset (V ⊕ Fin 2) :=
  (R.map Function.Embedding.inl).disjUnion
    ((Finset.univ : Finset (Fin 2)).map Function.Embedding.inr)
    (Finset.disjoint_left.mpr fun _ hx hy ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy
      cases h)

lemma rootedColorShiftRoots_def (R : Finset V) :
    rootedColorShiftRoots R =
      (R.map Function.Embedding.inl).disjUnion
        ((Finset.univ : Finset (Fin 2)).map Function.Embedding.inr)
        (Finset.disjoint_left.mpr fun _ hx hy ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy
          cases h) := by
  rfl

/-- Union description of `rootedColorShiftRoots R` as `R.map .inl ∪ {Sum.inr 0, Sum.inr 1}`. -/
theorem rootedColorShiftRoots_eq_union [DecidableEq V] (R : Finset V) :
    rootedColorShiftRoots R = R.map Function.Embedding.inl ∪ {Sum.inr 0, Sum.inr 1} := by
  ext x
  rcases x with v | b
  · simp [rootedColorShiftRoots]
  · fin_cases b <;> simp [rootedColorShiftRoots]

@[simp, grind =]
lemma mem_rootedColorShiftRoots_inl (R : Finset V) (v : V) :
    .inl v ∈ rootedColorShiftRoots R ↔ v ∈ R := by
  simp [rootedColorShiftRoots]

@[simp]
lemma mem_rootedColorShiftRoots_inr (R : Finset V) (b : Fin 2) :
    .inr b ∈ rootedColorShiftRoots R := by
  simp [rootedColorShiftRoots]

/-- Membership characterization for `rootedColorShiftRoots R`. -/
theorem mem_rootedColorShiftRoots_iff (R : Finset V) (x : V ⊕ Fin 2) :
    x ∈ rootedColorShiftRoots R ↔ (∃ v ∈ R, x = .inl v) ∨ ∃ b : Fin 2, x = .inr b := by
  rcases x with v | b
  · simp
  · simp

/-- `rootedColorShiftRoots R` is always nonempty since it contains `.inr 0` and `.inr 1`. -/
theorem rootedColorShiftRoots_nonempty (R : Finset V) : (rootedColorShiftRoots R).Nonempty :=
  ⟨.inr 0, mem_rootedColorShiftRoots_inr R 0⟩

@[simp]
lemma card_rootedColorShiftRoots (R : Finset V) : #(rootedColorShiftRoots R) = #R + 2 := by
  simp [rootedColorShiftRoots]

/-- Non-root vertices of `rootedColorShiftRoots R` are precisely the `.inl`-images of `V \ R`. -/
theorem univ_sdiff_rootedColorShiftRoots [Fintype V] [DecidableEq V] (R : Finset V) :
    Finset.univ \ rootedColorShiftRoots R = (Finset.univ \ R).map Function.Embedding.inl := by
  ext x
  rcases x with v | b
  · simp
  · simp

@[simp]
lemma card_univ_sdiff_rootedColorShiftRoots [Fintype V] [DecidableEq V] (R : Finset V) :
    #(Finset.univ \ rootedColorShiftRoots R) = #(Finset.univ \ R) := by
  rw [univ_sdiff_rootedColorShiftRoots, Finset.card_map]

/-- `Finset.univ \ rootedColorShiftRoots R` is nonempty iff `Finset.univ \ R` is nonempty. -/
theorem univ_sdiff_rootedColorShiftRoots_nonempty_iff [Fintype V] [DecidableEq V] (R : Finset V) :
    (Finset.univ \ rootedColorShiftRoots R).Nonempty ↔ (Finset.univ \ R).Nonempty := by
  rw [univ_sdiff_rootedColorShiftRoots, Finset.map_nonempty]

/-- Canonical proper `2`-coloring of `H.rootedColorShift c` extending `c` via `.inr b ↦ b`. -/
def rootedColorShiftColoring (H : SimpleGraph V) (c : H.Coloring (Fin 2)) :
    (H.rootedColorShift c).Coloring (Fin 2) :=
  Coloring.mk
    (fun
      | .inl v => c v
      | .inr b => b)
    (fun {x y} hadj ↦ by
      rcases x with u | b₁ <;> rcases y with v | b₂
      · exact c.valid hadj
      · exact rootedColorShift_adj_inl_inr.mp hadj
      · exact (rootedColorShift_adj_inr_inl.mp hadj).symm
      · exact False.elim (rootedColorShift_adj_inr_inr hadj))

@[simp]
lemma rootedColorShiftColoring_apply_inl (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (v : V) :
    H.rootedColorShiftColoring c (.inl v) = c v := by
  rfl

@[simp]
lemma rootedColorShiftColoring_apply_inr (H : SimpleGraph V) (c : H.Coloring (Fin 2))
    (b : Fin 2) : H.rootedColorShiftColoring c (.inr b) = b := by
  rfl

/-- Every rooted color-shift `H.rootedColorShift c` is bipartite. -/
theorem rootedColorShift_isBipartite (H : SimpleGraph V) (c : H.Coloring (Fin 2)) :
    (H.rootedColorShift c).IsBipartite :=
  ⟨H.rootedColorShiftColoring c⟩

/-- If `H` is connected on a nontrivial vertex type, then `H.rootedColorShift c` is connected. -/
theorem rootedColorShift_connected [Nontrivial V] {H : SimpleGraph V} (hH : H.Connected)
    (c : H.Coloring (Fin 2)) : (H.rootedColorShift c).Connected := by
  obtain ⟨v₀, w₀, hvw₀⟩ := exists_pair_ne V
  have hmem : v₀ ∈ H.support := mem_support_of_reachable hvw₀ (hH.preconnected v₀ w₀)
  obtain ⟨u₀, hadj₀⟩ := (mem_support H).mp hmem
  let ι : H →g H.rootedColorShift c := ⟨Sum.inl, fun h ↦ rootedColorShift_adj_inl_inl.mpr h⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl v₀, fun z ↦ ?_⟩
  rcases z with v | b
  · exact (hH.preconnected v₀ v).map ι
  · by_cases hb : c v₀ = b
    · have hu₀b : c u₀ ≠ b := by
        have hne : c v₀ ≠ c u₀ := c.valid hadj₀
        rw [hb] at hne
        exact hne.symm
      exact (Adj.reachable (rootedColorShift_adj_inl_inl.mpr hadj₀)).trans
        (Adj.reachable (rootedColorShift_adj_inl_inr.mpr hu₀b))
    · exact Adj.reachable (rootedColorShift_adj_inl_inr.mpr hb)

/-- If `H` is connected and both `R` and `Finset.univ \ R` are nonempty, then
`H.rootedColorShift c` is connected. -/
theorem rootedColorShift_connected_of_sdiff_nonempty [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) {R : Finset V} (hR : R.Nonempty)
    (hU : (Finset.univ \ R).Nonempty) (c : H.Coloring (Fin 2)) :
    (H.rootedColorShift c).Connected := by
  obtain ⟨r, hr⟩ := hR
  obtain ⟨u, hu⟩ := hU
  have hne : r ≠ u := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hr)
  have : Nontrivial V := ⟨⟨r, u, hne⟩⟩
  exact rootedColorShift_connected hH c

/-- Incident edges of `S₀.map .inl` in `H.rootedColorShift c` split into the `.inl`-images of
`H.incidentEdgeFinset S₀` together with one new edge `s(.inl u, .inr (1 - c u))` per `u ∈ S₀`. -/
theorem card_incidentEdgeFinset_rootedColorShift_map [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) (S₀ : Finset V) :
    #((H.rootedColorShift c).incidentEdgeFinset (S₀.map Function.Embedding.inl)) =
      #(H.incidentEdgeFinset S₀) + #S₀ := by
  let E₁ : Finset (Sym2 (V ⊕ Fin 2)) := (H.incidentEdgeFinset S₀).image (Sym2.map Sum.inl)
  let E₂ : Finset (Sym2 (V ⊕ Fin 2)) := S₀.image fun u ↦ s(Sum.inl u, Sum.inr (1 - c u))
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp he₂
    induction e₀ using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have heq : (H.rootedColorShift c).incidentEdgeFinset (S₀.map Function.Embedding.inl) =
      E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [Finset.mem_union, mem_incidentEdgeFinset]
    constructor
    · rintro ⟨he, z, hzS, hze⟩
      obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hzS
      simp only [Function.Embedding.inl_apply] at hze
      have hsub : ∀ {y' : V ⊕ Fin 2}, (H.rootedColorShift c).Adj (.inl u) y' →
          s(Sum.inl u, y') ∈ E₁ ∨ s(Sum.inl u, y') ∈ E₂ := by
        intro y' hadj
        rcases y' with v | b
        · left
          refine Finset.mem_image.mpr ⟨s(u, v), mem_incidentEdgeFinset.mpr ?_, rfl⟩
          exact ⟨mem_edgeFinset.mpr (rootedColorShift_adj_inl_inl.mp hadj), u, huS,
            Sym2.mem_mk_left u v⟩
        · right
          have hb : b = 1 - c u :=
            fin_two_ne_iff_eq_one_sub.mp (rootedColorShift_adj_inl_inr.mp hadj)
          subst hb
          exact Finset.mem_image.mpr ⟨u, huS, rfl⟩
      rcases Sym2.mem_iff.mp hze with hzx | hzy
      · have hs : s(x, y) = s(Sum.inl u, y) := by rw [← hzx]
        rw [hs] at he ⊢
        exact hsub (mem_edgeFinset.mp he)
      · have hs : s(x, y) = s(Sum.inl u, x) := by rw [← hzy, Sym2.eq_swap]
        rw [hs] at he ⊢
        exact hsub (mem_edgeFinset.mp he)
    · rintro (he₁ | he₂)
      · obtain ⟨e₀, he₀, heq₀⟩ := Finset.mem_image.mp he₁
        obtain ⟨he₀H, u, huS, hue₀⟩ := mem_incidentEdgeFinset.mp he₀
        induction e₀ using Sym2.ind with | _ a b =>
        rw [← heq₀, Sym2.map_mk]
        refine ⟨mem_edgeFinset.mpr
          ((rootedColorShift_adj_inl_inl (c := c)).mpr (mem_edgeFinset.mp he₀H)),
          .inl u, Finset.mem_map.mpr ⟨u, huS, rfl⟩, ?_⟩
        rcases Sym2.mem_iff.mp hue₀ with rfl | rfl <;> simp
      · obtain ⟨u, huS, heq₂⟩ := Finset.mem_image.mp he₂
        rw [← heq₂]
        exact ⟨mem_edgeFinset.mpr
          ((rootedColorShift_adj_inl_inr (c := c)).mpr (fin_two_ne_one_sub (c u))),
          .inl u, Finset.mem_map.mpr ⟨u, huS, rfl⟩, Sym2.mem_mk_left _ _⟩
  have hc₁ : #E₁ = #(H.incidentEdgeFinset S₀) :=
    Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
  have hc₂ : #E₂ = #S₀ := Finset.card_image_of_injOn fun u₁ _ u₂ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact Sum.inl.inj hu
    · cases hu
  rw [heq, Finset.card_union_of_disjoint hdisj, hc₁, hc₂]

/-- Incident edge density on a nonempty subset shifts by exactly `+ 1` under `rootedColorShift`. -/
theorem rootedDensityOn_rootedColorShift_map [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) {S₀ : Finset V}
    (hS₀ : S₀.Nonempty) :
    (H.rootedColorShift c).rootedDensityOn (S₀.map Function.Embedding.inl) =
      H.rootedDensityOn S₀ + 1 := by
  have hpos : (0 : ℝ) < (#S₀ : ℝ) := Nat.cast_pos.mpr hS₀.card_pos
  rw [rootedDensityOn_def, rootedDensityOn_def, card_incidentEdgeFinset_rootedColorShift_map,
    Finset.card_map, Nat.cast_add, add_div, div_self hpos.ne']

/-- If `Finset.univ \ R` is nonempty, then shifting `(H, c, R)` increases the rooted density by
exactly `1`. -/
@[simp]
theorem rootedDensity_rootedColorShift [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) {R : Finset V}
    (hU : (Finset.univ \ R).Nonempty) :
    (H.rootedColorShift c).rootedDensity (rootedColorShiftRoots R) = H.rootedDensity R + 1 := by
  rw [rootedDensity_def, rootedDensity_def, univ_sdiff_rootedColorShiftRoots,
    rootedDensityOn_rootedColorShift_map H c hU]

/-- Assuming `R.Nonempty`, `(H.rootedColorShift c, rootedColorShiftRoots R)` is balanced if and
only if `(H, R)` is balanced. -/
theorem isBalancedRooted_rootedColorShift_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) {R : Finset V}
    (hR : R.Nonempty) :
    (H.rootedColorShift c).IsBalancedRooted (rootedColorShiftRoots R) ↔ H.IsBalancedRooted R := by
  rw [isBalancedRooted_iff, isBalancedRooted_iff, univ_sdiff_rootedColorShiftRoots_nonempty_iff]
  refine ⟨fun ⟨_, hU, hbal⟩ ↦ ⟨hR, hU, fun S hSne hS ↦ ?_⟩,
    fun ⟨_, hU, hbal⟩ ↦ ⟨rootedColorShiftRoots_nonempty R, hU, fun S' hS'ne hS' ↦ ?_⟩⟩
  · have h := hbal (S.map Function.Embedding.inl) (Finset.map_nonempty.mpr hSne)
      (by rw [univ_sdiff_rootedColorShiftRoots]; exact Finset.map_subset_map.mpr hS)
    rw [rootedDensity_rootedColorShift H c hU,
      rootedDensityOn_rootedColorShift_map H c hSne] at h
    linarith
  · rw [univ_sdiff_rootedColorShiftRoots] at hS'
    let S : Finset V := (Finset.univ \ R).filter fun v ↦ .inl v ∈ S'
    have hS_sub : S ⊆ Finset.univ \ R := Finset.filter_subset _ _
    have hS_map : S.map Function.Embedding.inl = S' := by
      ext x
      rcases x with v | b
      · simp only [S, Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
          Finset.mem_filter, exists_eq_right, and_iff_right_iff_imp]
        intro hvS'
        obtain ⟨w, hwU, hw⟩ := Finset.mem_map.mp (hS' hvS')
        exact Sum.inl.inj hw ▸ hwU
      · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
          exists_false, false_iff]
        intro hbS'
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp (hS' hbS')
        cases h
    have hSne : S.Nonempty := by
      rw [← Finset.map_nonempty (f := Function.Embedding.inl), hS_map]
      exact hS'ne
    have h := hbal S hSne hS_sub
    rw [← hS_map, rootedDensity_rootedColorShift H c hU,
      rootedDensityOn_rootedColorShift_map H c hSne]
    linarith

/-- Rooted color-shift preserves balancedness of any balanced `2`-colored rooted graph `(H, R)`. -/
theorem IsBalancedRooted.rootedColorShift [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {R : Finset V} (hbal : H.IsBalancedRooted R)
    (c : H.Coloring (Fin 2)) :
    (H.rootedColorShift c).IsBalancedRooted (rootedColorShiftRoots R) :=
  (isBalancedRooted_rootedColorShift_iff H c hbal.1).mpr hbal

end RootedColorShift

/-! ### 2. Kang–Kim–Liu Rooted-Power Shifting Theorem -/

section RootedPowerShiftStep

private lemma copy_rootedPower_rootedColorShift_of_bipartite_copy
    {V W : Type*} [DecidableEq W] {H : SimpleGraph V} {R : Finset V} {t : ℕ}
    (hconn : H.Connected) (hR : R.Nonempty) (ht : 1 ≤ t) (c : H.Coloring (Fin 2))
    {G₁ : SimpleGraph W} {A B : Finset W} (hdisj : Disjoint A B)
    {r₀ r₁ : W} (hr₀A : r₀ ∉ A) (hr₀B : r₀ ∉ B) (hr₁A : r₁ ∉ A) (hr₁B : r₁ ∉ B) (hr₀₁ : r₀ ≠ r₁)
    (hAdjA : ∀ a ∈ A, G₁.Adj a r₁) (hAdjB : ∀ b ∈ B, G₁.Adj b r₀)
    (φ : (H.rootedPower R t).Copy ((G₁.between (A : Set W) (B : Set W)).induce
      ((A ∪ B : Finset W) : Set W))) :
    (H.rootedColorShift c).rootedPower (rootedColorShiftRoots R) t ⊑ G₁ := by
  classical
  let φ₁ : RootedPowerVertex R t → W := fun z ↦ (φ z).val
  have hφ₁_inj : Function.Injective φ₁ := fun z₁ z₂ h ↦ φ.injective (Subtype.ext h)
  have hφ₁_mem (z : RootedPowerVertex R t) : φ₁ z ∈ A ∪ B := (φ z).property
  have hφ₁_adj {z₁ z₂ : RootedPowerVertex R t} (h : (H.rootedPower R t).Adj z₁ z₂) :
      G₁.Adj (φ₁ z₁) (φ₁ z₂) ∧ ((φ₁ z₁ ∈ A ∧ φ₁ z₂ ∈ B) ∨ (φ₁ z₁ ∈ B ∧ φ₁ z₂ ∈ A)) := by
    have hadj := φ.toHom.map_rel h
    exact ⟨hadj.1, by simpa [φ₁] using hadj.2⟩
  let κ : (H.rootedPower R t).Coloring (Fin 2) :=
    Coloring.mk (fun z ↦ if φ₁ z ∈ A then 0 else 1) (fun {z₁ z₂} h ↦ by
      rcases (hφ₁_adj h).2 with ⟨h1A, h2B⟩ | ⟨h1B, h2A⟩
      · simp [h1A, Finset.disjoint_right.mp hdisj h2B]
      · simp [Finset.disjoint_right.mp hdisj h1B, h2A])
  let cPow : (H.rootedPower R t).Coloring (Fin 2) := rootedPowerColoring c R t
  have hconnPow : (H.rootedPower R t).Connected := rootedPower_connected hconn hR ht
  have hcase := eq_or_eq_swapColoring_of_connected hconnPow cPow κ
  let hub0 : W := if κ = cPow then r₀ else r₁
  let hub1 : W := if κ = cPow then r₁ else r₀
  have hhub_ne : hub0 ≠ hub1 := by
    dsimp only [hub0, hub1]; split_ifs <;> [exact hr₀₁; exact hr₀₁.symm]
  have hhub0_not : hub0 ∉ A ∪ B := by
    dsimp only [hub0]; split_ifs <;> simp [hr₀A, hr₀B, hr₁A, hr₁B]
  have hhub1_not : hub1 ∉ A ∪ B := by
    dsimp only [hub1]; split_ifs <;> simp [hr₀A, hr₀B, hr₁A, hr₁B]
  have hAdjHub : ∀ (z : RootedPowerVertex R t) (b : Fin 2), cPow z ≠ b →
      G₁.Adj (φ₁ z) (if b = 0 then hub0 else hub1) := by
    intro z b hne
    have hκA (h0 : κ z = 0) : φ₁ z ∈ A := by
      by_contra hnot
      change (if φ₁ z ∈ A then (0 : Fin 2) else 1) = 0 at h0
      simp [hnot] at h0
    have hκB (h1 : κ z = 1) : φ₁ z ∈ B := by
      by_cases hA : φ₁ z ∈ A
      · change (if φ₁ z ∈ A then (0 : Fin 2) else 1) = 1 at h1
        simp [hA] at h1
      · exact (Finset.mem_union.mp (hφ₁_mem z)).resolve_left hA
    rcases hcase with hEq | hSwap
    · have hκz : κ z = cPow z := congrArg (fun f ↦ f z) hEq
      rcases fin_two_dichotomy (cPow z) with hz0 | hz1 <;>
        rcases fin_two_dichotomy b with rfl | rfl
      · exact False.elim (hne hz0)
      · simpa [hub1, hEq] using hAdjA (φ₁ z) (hκA (hκz.trans hz0))
      · simpa [hub0, hEq] using hAdjB (φ₁ z) (hκB (hκz.trans hz1))
      · exact False.elim (hne hz1)
    · have hcs : κ ≠ cPow := fun h ↦ by
        obtain ⟨z₀⟩ := hconnPow.nonempty
        exact fin_two_ne_one_sub (cPow z₀)
          ((congrArg (fun f ↦ f z₀) h).symm.trans (congrArg (fun f ↦ f z₀) hSwap))
      have hκz : κ z = 1 - cPow z := congrArg (fun f ↦ f z) hSwap
      rcases fin_two_dichotomy (cPow z) with hz0 | hz1 <;>
        rcases fin_two_dichotomy b with rfl | rfl
      · exact False.elim (hne hz0)
      · simpa [hub1, hcs] using hAdjB (φ₁ z) (hκB (by rw [hκz, hz0]; rfl))
      · simpa [hub0, hcs] using hAdjA (φ₁ z) (hκA (by rw [hκz, hz1]; rfl))
      · exact False.elim (hne hz1)
  let f : RootedPowerVertex (rootedColorShiftRoots R) t → W
    | .inl ⟨.inl v, hv⟩ => φ₁ (.inl ⟨v, (mem_rootedColorShiftRoots_inl R v).mp hv⟩)
    | .inl ⟨.inr b, _⟩ => if b = 0 then hub0 else hub1
    | .inr (i, ⟨.inl v, hv⟩) =>
        φ₁ (.inr (i, ⟨v, fun h ↦ hv ((mem_rootedColorShiftRoots_inl R v).mpr h)⟩))
    | .inr (_, ⟨.inr b, hb⟩) => False.elim (hb (mem_rootedColorShiftRoots_inr R b))
  have hnot_hub (z : RootedPowerVertex R t) (b : Fin 2) :
      φ₁ z ≠ if b = 0 then hub0 else hub1 := fun h ↦ by
    split_ifs at h <;> [exact hhub0_not (h ▸ hφ₁_mem z); exact hhub1_not (h ▸ hφ₁_mem z)]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    rcases x with ⟨u | b₁, hx⟩ | ⟨i, ⟨u | b₁, hx⟩⟩ <;>
      rcases y with ⟨v | b₂, hy⟩ | ⟨j, ⟨v | b₂, hy⟩⟩
    · exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl
        (Subtype.mk.inj (Sum.inl.inj (hφ₁_inj hxy)))))
    · exact False.elim (hnot_hub _ b₂ hxy)
    · cases hφ₁_inj hxy
    · exact False.elim (hy (mem_rootedColorShiftRoots_inr R b₂))
    · exact False.elim (hnot_hub _ b₁ hxy.symm)
    · dsimp only [f] at hxy
      rcases fin_two_dichotomy b₁ with rfl | rfl <;> rcases fin_two_dichotomy b₂ with rfl | rfl
      · rfl
      · exact False.elim (hhub_ne hxy)
      · exact False.elim (hhub_ne.symm hxy)
      · rfl
    · exact False.elim (hnot_hub _ b₁ hxy.symm)
    · exact False.elim (hy (mem_rootedColorShiftRoots_inr R b₂))
    · cases hφ₁_inj hxy
    · exact False.elim (hnot_hub _ b₂ hxy)
    · obtain ⟨rfl, hv⟩ := Prod.mk.inj (Sum.inr.inj (hφ₁_inj hxy))
      obtain rfl := Subtype.mk.inj hv
      rfl
    · exact False.elim (hy (mem_rootedColorShiftRoots_inr R b₂))
    all_goals exact False.elim (hx (mem_rootedColorShiftRoots_inr R _))
  refine ⟨⟨⟨f, fun {x y} hadj ↦ ?_⟩, hf_inj⟩⟩
  rcases x with ⟨u | b₁, hx⟩ | ⟨i, ⟨u | b₁, hx⟩⟩ <;>
    rcases y with ⟨v | b₂, hy⟩ | ⟨j, ⟨v | b₂, hy⟩⟩
  · exact (hφ₁_adj (show (H.rootedPower R t).Adj
      (.inl ⟨u, (mem_rootedColorShiftRoots_inl R u).mp hx⟩)
      (.inl ⟨v, (mem_rootedColorShiftRoots_inl R v).mp hy⟩) from hadj)).1
  · exact hAdjHub (.inl ⟨u, (mem_rootedColorShiftRoots_inl R u).mp hx⟩) b₂ hadj
  · exact (hφ₁_adj (show (H.rootedPower R t).Adj
      (.inl ⟨u, (mem_rootedColorShiftRoots_inl R u).mp hx⟩)
      (.inr (j, ⟨v, fun h ↦ hy ((mem_rootedColorShiftRoots_inl R v).mpr h)⟩)) from hadj)).1
  · exact False.elim (hy (mem_rootedColorShiftRoots_inr R b₂))
  · rw [adj_comm]
    exact hAdjHub (.inl ⟨v, (mem_rootedColorShiftRoots_inl R v).mp hy⟩) b₁ hadj
  · exact False.elim hadj
  · rw [adj_comm]
    exact hAdjHub (.inr (j, ⟨v, fun h ↦ hy ((mem_rootedColorShiftRoots_inl R v).mpr h)⟩)) b₁ hadj
  · exact False.elim (hy (mem_rootedColorShiftRoots_inr R b₂))
  · exact (hφ₁_adj (show (H.rootedPower R t).Adj
      (.inr (i, ⟨u, fun h ↦ hx ((mem_rootedColorShiftRoots_inl R u).mpr h)⟩))
      (.inl ⟨v, (mem_rootedColorShiftRoots_inl R v).mp hy⟩) from hadj)).1
  · exact hAdjHub (.inr (i, ⟨u, fun h ↦ hx ((mem_rootedColorShiftRoots_inl R u).mpr h)⟩)) b₂ hadj
  · exact (hφ₁_adj (show (H.rootedPower R t).Adj
      (.inr (i, ⟨u, fun h ↦ hx ((mem_rootedColorShiftRoots_inl R u).mpr h)⟩))
      (.inr (j, ⟨v, fun h ↦ hy ((mem_rootedColorShiftRoots_inl R v).mpr h)⟩)) from hadj)).1
  · exact False.elim (hy (mem_rootedColorShiftRoots_inr R b₂))
  all_goals exact False.elim (hx (mem_rootedColorShiftRoots_inr R _))

private lemma exists_common_neighbor_bipartite_cut {W : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph W} [DecidableRel G₁.Adj] {K d : ℕ}
    (hAR : G₁.IsAlmostRegular K d) (hd4 : 4 ≤ d) (hm : 0 < Fintype.card W) :
    ∃ (r₀ r₁ : W) (A B : Finset W),
      Disjoint A B ∧ r₀ ∉ A ∧ r₀ ∉ B ∧ r₁ ∉ A ∧ r₁ ∉ B ∧ r₀ ≠ r₁ ∧
      (∀ a ∈ A, G₁.Adj a r₁) ∧ (∀ b ∈ B, G₁.Adj b r₀) ∧
      #(A ∪ B) ≤ 2 * K * d ∧
      d ^ 3 ≤ 64 * Fintype.card W * G₁.cutEdgeCount A B := by
  set m := Fintype.card W
  obtain ⟨X, Y, hXY⟩ := G₁.exists_isMaxCut
  have hdegY (u : W) (hu : u ∈ X) : d ≤ 2 * G₁.degreeIn Y u := by
    have h1 := hAR.le_degree u; have h2 := hXY.1.degreeIn_add_degreeIn (G := G₁) u
    have h3 := hXY.degreeIn_le_degreeIn_other hu; omega
  have hdegX (w : W) (hw : w ∈ Y) : d ≤ 2 * G₁.degreeIn X w := by
    have h1 := hAR.le_degree w; have h2 := hXY.1.degreeIn_add_degreeIn (G := G₁) w
    have h3 := hXY.degreeIn_le_degreeIn_other_right hw; omega
  have hcut_lb : m * d ≤ 4 * G₁.cutEdgeCount X Y := by
    have hsumX : #X * d ≤ 2 * G₁.cutEdgeCount X Y := by
      rw [G₁.cutEdgeCount_eq_sum_degreeIn_left, Finset.mul_sum]
      calc #X * d = ∑ _u ∈ X, d := by simp
        _ ≤ ∑ u ∈ X, 2 * G₁.degreeIn Y u := Finset.sum_le_sum fun u hu ↦ hdegY u hu
    have hsumY : #Y * d ≤ 2 * G₁.cutEdgeCount X Y := by
      rw [G₁.cutEdgeCount_eq_sum_degreeIn_right, Finset.mul_sum]
      calc #Y * d = ∑ _w ∈ Y, d := by simp
        _ ≤ ∑ w ∈ Y, 2 * G₁.degreeIn X w := Finset.sum_le_sum fun w hw ↦ hdegX w hw
    have hcard : #X + #Y = m := hXY.1.card_add_card
    nlinarith
  let P (rr uw : W × W) : Prop :=
    G₁.Adj uw.1 uw.2 ∧ G₁.Adj uw.2 rr.1 ∧ G₁.Adj uw.1 rr.2 ∧ uw.1 ≠ rr.1 ∧ uw.2 ≠ rr.2
  let E_XY : Finset (W × W) := (X ×ˢ Y).filter fun uw ↦ G₁.Adj uw.1 uw.2
  have hE_XY_card : #E_XY = G₁.cutEdgeCount X Y := by
    rw [G₁.cutEdgeCount_eq_sum_degreeIn_left]
    simp only [E_XY, Finset.card_filter, Finset.sum_product, degreeIn_def, neighborFinsetIn_def]
  let Aof (r₀ r₁ : W) : Finset W := (G₁.neighborFinsetIn X r₁).erase r₀
  let Bof (r₀ r₁ : W) : Finset W := (G₁.neighborFinsetIn Y r₀).erase r₁
  let S_Q : ℕ := ∑ rr ∈ X ×ˢ Y, ∑ uw ∈ X ×ˢ Y, if P rr uw then 1 else 0
  have hQ_lb : m * d ^ 3 ≤ 64 * S_Q := by
    have hQ_eq : S_Q = ∑ uw ∈ E_XY,
        #(((G₁.neighborFinsetIn X uw.2).erase uw.1) ×ˢ
          ((G₁.neighborFinsetIn Y uw.1).erase uw.2)) := by
      dsimp only [S_Q]; rw [Finset.sum_comm]
      rw [← Finset.sum_filter_add_sum_filter_not (X ×ˢ Y) (fun uw ↦ G₁.Adj uw.1 uw.2)]
      have hzero : ∑ uw ∈ (X ×ˢ Y).filter (fun uw ↦ ¬G₁.Adj uw.1 uw.2),
          ∑ rr ∈ X ×ˢ Y, (if P rr uw then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun uw huw ↦ Finset.sum_eq_zero fun rr _ ↦
          ite_eq_right_iff.mpr fun hp ↦ False.elim ((Finset.mem_filter.mp huw).2 hp.1)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun uw huw ↦ ?_
      have hadj := (Finset.mem_filter.mp huw).2
      rw [← Finset.card_filter]
      congr 1; ext ⟨r₀, r₁⟩
      simp only [P, hadj, true_and, Finset.mem_filter, Finset.mem_product, mem_erase,
        mem_neighborFinsetIn]
      tauto
    have hterm_lb : ∀ uw ∈ E_XY, d ^ 2 ≤ 16 *
        #(((G₁.neighborFinsetIn X uw.2).erase uw.1) ×ˢ
          ((G₁.neighborFinsetIn Y uw.1).erase uw.2)) := by
      intro ⟨u, w⟩ huw
      obtain ⟨huwXY, hadj⟩ := Finset.mem_filter.mp huw
      obtain ⟨huX, hwY⟩ := Finset.mem_product.mp huwXY
      have h1 : d ≤ 4 * #((G₁.neighborFinsetIn X w).erase u) := by
        rw [Finset.card_erase_of_mem (mem_neighborFinsetIn.mpr ⟨huX, hadj.symm⟩),
          ← G₁.degreeIn_def X w]
        have := hdegX w hwY; omega
      have h2 : d ≤ 4 * #((G₁.neighborFinsetIn Y u).erase w) := by
        rw [Finset.card_erase_of_mem (mem_neighborFinsetIn.mpr ⟨hwY, hadj⟩),
          ← G₁.degreeIn_def Y u]
        have := hdegY u huX; omega
      rw [Finset.card_product]; nlinarith
    have hsum_lb : #E_XY * d ^ 2 ≤ 16 * S_Q := by
      rw [hQ_eq, Finset.mul_sum]
      calc #E_XY * d ^ 2 = ∑ _uw ∈ E_XY, d ^ 2 := by simp
        _ ≤ ∑ uw ∈ E_XY, 16 * #(((G₁.neighborFinsetIn X uw.2).erase uw.1) ×ˢ
              ((G₁.neighborFinsetIn Y uw.1).erase uw.2)) :=
            Finset.sum_le_sum fun uw huw ↦ hterm_lb uw huw
    rw [hE_XY_card] at hsum_lb
    calc m * d ^ 3 = (m * d) * d ^ 2 := by ring
      _ ≤ (4 * G₁.cutEdgeCount X Y) * d ^ 2 := Nat.mul_le_mul_right _ hcut_lb
      _ = 4 * (G₁.cutEdgeCount X Y * d ^ 2) := by ring
      _ ≤ 4 * (16 * S_Q) := Nat.mul_le_mul_left 4 hsum_lb
      _ = 64 * S_Q := by ring
  have hQ_ub : S_Q = ∑ rr ∈ X ×ˢ Y, G₁.cutEdgeCount (Aof rr.1 rr.2) (Bof rr.1 rr.2) := by
    refine Finset.sum_congr rfl fun ⟨r₀, r₁⟩ _ ↦ ?_
    rw [← Finset.card_filter, G₁.cutEdgeCount_eq_sum_degreeIn_left]
    have hcut_eq : ∑ x ∈ Aof r₀ r₁, G₁.degreeIn (Bof r₀ r₁) x =
        #((Aof r₀ r₁ ×ˢ Bof r₀ r₁).filter fun uw ↦ G₁.Adj uw.1 uw.2) := by
      simp only [Finset.card_filter, Finset.sum_product, degreeIn_def, neighborFinsetIn_def]
    rw [hcut_eq]
    congr 1; ext ⟨u, w⟩
    simp only [P, Aof, Bof, Finset.mem_filter, Finset.mem_product, mem_erase, mem_neighborFinsetIn,
      adj_comm]
    tauto
  have hXY_ne : (X ×ˢ Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hQ_ub
    have : 0 < m * d ^ 3 := Nat.mul_pos hm (pow_pos (by omega) 3)
    omega
  obtain ⟨⟨r₀, r₁⟩, hrr_mem, hrr_max⟩ :=
    Finset.exists_max_image (X ×ˢ Y) (fun rr ↦ G₁.cutEdgeCount (Aof rr.1 rr.2) (Bof rr.1 rr.2))
      hXY_ne
  obtain ⟨hr₀X, hr₁Y⟩ := Finset.mem_product.mp hrr_mem
  have hQ_le_max : S_Q ≤ #(X ×ˢ Y) * G₁.cutEdgeCount (Aof r₀ r₁) (Bof r₀ r₁) := by
    rw [hQ_ub]
    calc ∑ rr ∈ X ×ˢ Y, G₁.cutEdgeCount (Aof rr.1 rr.2) (Bof rr.1 rr.2)
        ≤ ∑ _rr ∈ X ×ˢ Y, G₁.cutEdgeCount (Aof r₀ r₁) (Bof r₀ r₁) :=
          Finset.sum_le_sum fun rr hrr ↦ hrr_max rr hrr
      _ = #(X ×ˢ Y) * G₁.cutEdgeCount (Aof r₀ r₁) (Bof r₀ r₁) := by simp
  have hXY_card_le : #(X ×ˢ Y) ≤ m ^ 2 := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (Finset.card_le_univ X) (Finset.card_le_univ Y)
  have hd3_le : d ^ 3 ≤ 64 * m * G₁.cutEdgeCount (Aof r₀ r₁) (Bof r₀ r₁) := by
    refine Nat.le_of_mul_le_mul_left ?_ hm
    calc m * d ^ 3 ≤ 64 * S_Q := hQ_lb
      _ ≤ 64 * (#(X ×ˢ Y) * G₁.cutEdgeCount (Aof r₀ r₁) (Bof r₀ r₁)) :=
          Nat.mul_le_mul_left 64 hQ_le_max
      _ ≤ 64 * (m ^ 2 * G₁.cutEdgeCount (Aof r₀ r₁) (Bof r₀ r₁)) :=
          Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right _ hXY_card_le)
      _ = m * (64 * m * G₁.cutEdgeCount (Aof r₀ r₁) (Bof r₀ r₁)) := by ring
  have hdisj_AB : Disjoint (Aof r₀ r₁) (Bof r₀ r₁) :=
    hXY.1.1.mono ((Finset.erase_subset _ _).trans (G₁.neighborFinsetIn_subset X r₁))
      ((Finset.erase_subset _ _).trans (G₁.neighborFinsetIn_subset Y r₀))
  have hr₀₁ : r₀ ≠ r₁ := fun h ↦ Finset.disjoint_left.mp hXY.1.1 hr₀X (h ▸ hr₁Y)
  have hr₀A : r₀ ∉ Aof r₀ r₁ := Finset.notMem_erase r₀ _
  have hr₀B : r₀ ∉ Bof r₀ r₁ := fun h ↦ Finset.disjoint_left.mp hXY.1.1 hr₀X
    (G₁.neighborFinsetIn_subset Y r₀ (Finset.mem_erase.mp h).2)
  have hr₁A : r₁ ∉ Aof r₀ r₁ := fun h ↦ Finset.disjoint_right.mp hXY.1.1 hr₁Y
    (G₁.neighborFinsetIn_subset X r₁ (Finset.mem_erase.mp h).2)
  have hr₁B : r₁ ∉ Bof r₀ r₁ := Finset.notMem_erase r₁ _
  have hcard_AB : #(Aof r₀ r₁ ∪ Bof r₀ r₁) ≤ 2 * K * d := by
    have hA_le : #(Aof r₀ r₁) ≤ K * d :=
      Finset.card_erase_le.trans <| (G₁.degreeIn_mono_set (Finset.subset_univ X) r₁).trans <|
        by rw [G₁.degreeIn_univ]; exact hAR.degree_le r₁
    have hB_le : #(Bof r₀ r₁) ≤ K * d :=
      Finset.card_erase_le.trans <| (G₁.degreeIn_mono_set (Finset.subset_univ Y) r₀).trans <|
        by rw [G₁.degreeIn_univ]; exact hAR.degree_le r₀
    rw [Finset.card_union_of_disjoint hdisj_AB, Nat.mul_assoc, two_mul]
    exact Nat.add_le_add hA_le hB_le
  exact ⟨r₀, r₁, Aof r₀ r₁, Bof r₀ r₁, hdisj_AB, hr₀A, hr₀B, hr₁A, hr₁B, hr₀₁,
    fun a ha ↦ ((mem_neighborFinsetIn.mp (Finset.mem_erase.mp ha).2).2).symm,
    fun b hb ↦ ((mem_neighborFinsetIn.mp (Finset.mem_erase.mp hb).2).2).symm,
    hcard_AB, hd3_le⟩

private lemma card_edgeFinset_induce_between_eq_cutEdgeCount {W : Type*} [Finite W] [DecidableEq W]
    (G₁ : SimpleGraph W) [DecidableRel G₁.Adj] {A B : Finset W} (hdisj : Disjoint A B)
    [DecidableRel ((G₁.between (A : Set W) (B : Set W)).induce ((A ∪ B : Finset W) : Set W)).Adj] :
    ((G₁.between (A : Set W) (B : Set W)).induce ((A ∪ B : Finset W) : Set W)).edgeFinset.card =
      G₁.cutEdgeCount A B := by
  classical
  let _ := Fintype.ofFinite W
  rw [G₁.cutEdgeCount_eq_card_edgeFinset_between hdisj]
  let H_bet := G₁.between (A : Set W) (B : Set W)
  have hsub : ∀ {x y : W}, H_bet.Adj x y → x ∈ A ∪ B ∧ y ∈ A ∪ B := fun h ↦ by
    rcases h.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨Finset.mem_union_left B hx, Finset.mem_union_right A hy⟩
    · exact ⟨Finset.mem_union_right A hx, Finset.mem_union_left B hy⟩
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at he ⊢
    exact he
  · intro _ _ _ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hadj : H_bet.Adj x y := mem_edgeFinset.mp he
    obtain ⟨hx, hy⟩ := hsub hadj
    exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), mem_edgeFinset.mpr hadj, rfl⟩

private lemma extremalNumber_zero_eq {W : Type*} (F : SimpleGraph W) :
    extremalNumber 0 F = 0 := by
  rw [← Nat.le_zero, ← Fintype.card_fin 0, extremalNumber_le_iff]
  intro G _ _
  simp [Subsingleton.elim G ⊥]

/-- **Kang–Kim–Liu Rooted-Power Shifting Theorem (single step)**:
if `(H, R)` is a `2`-colored connected finite simple graph with nonempty root set and
`1 ≤ H.rootedDensity R` (which automatically forces `Finset.univ \ R` to be nonempty), and
`ex(n, H^t) ≤ C * n^{2 - 1 / ρ(H, R)}` for a fixed `t ≥ 1`, then its rooted color-shift satisfies
`ex(n, (H.rootedColorShift c)^t) ≤ C' * n^{2 - 1 / (ρ(H, R) + 1)}`. -/
theorem exists_extremalNumber_rootedPower_rootedColorShift_le
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V) (hconn : H.Connected) (hR : R.Nonempty)
    (hρ : 1 ≤ H.rootedDensity R) (c : H.Coloring (Fin 2)) {t : ℕ} (ht : 1 ≤ t)
    (hEx : ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (H.rootedPower R t) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / H.rootedDensity R)) :
    ∃ C' > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((H.rootedColorShift c).rootedPower (rootedColorShiftRoots R) t) : ℝ) ≤
        C' * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + 1)) := by
  obtain ⟨C, hCpos, hCbound⟩ := hEx
  set ρ := H.rootedDensity R
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  set ε : ℝ := ρ / (ρ + 1)
  have hε0 : 0 < ε := div_pos hρ_pos (by linarith)
  have hε1 : ε < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1ε : 1 + ε = 2 - 1 / (ρ + 1) := by dsimp only [ε]; field_simp; ring
  set α : ℝ := 2 - 1 / ρ
  set β : ℝ := 1 + 1 / ρ
  have hα_nonneg : 0 ≤ α := by
    have : 1 / ρ ≤ 1 := div_le_one_of_le₀ hρ hρ_pos.le
    dsimp only [α]; linarith
  have hβ_gt_one : 1 < β := by
    have : 0 < 1 / ρ := one_div_pos.mpr hρ_pos
    dsimp only [β]; linarith
  have hαβ_eq : α + β = 3 := by dsimp only [α, β]; ring
  have hεβ_eq : ε * β = 1 := by dsimp only [ε, β]; field_simp
  obtain ⟨K, δ, hK1, hδ0, hAR_all⟩ := exists_almostRegular_inducedSubgraph hε0 hε1
  let M₁ : ℝ := max 4 (64 * C * (2 * (K : ℝ)) ^ α + 1)
  have hM₁_4 : 4 ≤ M₁ := le_max_left _ _
  have hM₁_gt : 64 * C * (2 * (K : ℝ)) ^ α < M₁ :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let C₀ : ℝ := M₁ / δ
  have hC₀_pos : 0 < C₀ := div_pos (by linarith) hδ0
  obtain ⟨N₀, hN₀⟩ := hAR_all hC₀_pos
  let N₁ : ℕ := max N₀ 1
  let C' : ℝ := max C₀ ((N₁ : ℝ) ^ 2 + 1)
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C', hC'_pos, fun n ↦ ?_⟩
  let F' := (H.rootedColorShift c).rootedPower (rootedColorShiftRoots R) t
  by_cases hn : N₁ ≤ n
  · by_contra! hlt
    rw [← h1ε] at hlt
    have hlt' : C' * (n : ℝ) ^ (1 + ε) < (extremalNumber (Fintype.card (Fin n)) F' : ℝ) := by
      simpa using hlt
    obtain ⟨G, _, hfree, hGedges⟩ := (lt_extremalNumber_iff_of_nonneg F' (by positivity)).mp hlt'
    have hGedges' : C₀ * (Fintype.card (Fin n) : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ) := by
      rw [Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (by positivity)).trans hGedges.le
    obtain ⟨S, d, hSne, _, _, hd_lb, hAR⟩ :=
      hN₀ G (by rw [Fintype.card_fin]; exact (le_max_left N₀ 1).trans hn) hGedges'
    let G₁ := G.induce (S : Set (Fin n))
    have hm_posN : 0 < Fintype.card ↥(S : Set (Fin n)) := by simpa using hSne.card_pos
    have hm_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSne.card_pos
    have hd_lb' : M₁ * (S.card : ℝ) ^ ε ≤ (d : ℝ) := by
      have hMC : δ * C₀ = M₁ := by dsimp only [C₀]; field_simp [hδ0.ne']
      rwa [hMC] at hd_lb
    have hd4 : 4 ≤ d := by
      have h1 : (4 : ℝ) ≤ M₁ * (S.card : ℝ) ^ ε :=
        calc (4 : ℝ) ≤ M₁ := hM₁_4
          _ = M₁ * 1 := (mul_one M₁).symm
          _ ≤ M₁ * (S.card : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hm_ge1 hε0.le) (by linarith)
      exact_mod_cast h1.trans hd_lb'
    obtain ⟨r₀, r₁, A, B, hdisj, hr₀A, hr₀B, hr₁A, hr₁B, hr₀₁, hAdjA, hAdjB, hcard_AB, hd3_le⟩ :=
      exists_common_neighbor_bipartite_cut hAR hd4 hm_posN
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hM₁_pow : 64 * C * (2 * (K : ℝ)) ^ α < M₁ ^ β :=
      hM₁_gt.trans_le (by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ M₁) hβ_gt_one.le)
    have hd_beta : M₁ ^ β * (S.card : ℝ) ≤ (d : ℝ) ^ β := by
      have h1 := Real.rpow_le_rpow (by positivity) hd_lb' (by positivity : 0 ≤ β)
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
        hεβ_eq, Real.rpow_one] at h1
    have hcut_gt : C * (2 * (K : ℝ) * (d : ℝ)) ^ α < (G₁.cutEdgeCount A B : ℝ) := by
      have hd3_R : (d : ℝ) ^ 3 ≤ 64 * (S.card : ℝ) * (G₁.cutEdgeCount A B : ℝ) := by
        have hF : Fintype.card ↥(S : Set (Fin n)) = S.card := Fintype.card_coe S
        rw [hF] at hd3_le; exact_mod_cast hd3_le
      have hmul_strict :
          64 * (S.card : ℝ) * (C * (2 * (K : ℝ) * (d : ℝ)) ^ α) < (d : ℝ) ^ 3 := by
        calc 64 * (S.card : ℝ) * (C * (2 * (K : ℝ) * (d : ℝ)) ^ α)
            = (64 * C * (2 * (K : ℝ)) ^ α) * (S.card : ℝ) * (d : ℝ) ^ α := by
                rw [Real.mul_rpow (by positivity) hd_posR.le]; ring
          _ < M₁ ^ β * (S.card : ℝ) * (d : ℝ) ^ α := by gcongr
          _ ≤ (d : ℝ) ^ β * (d : ℝ) ^ α := by gcongr
          _ = (d : ℝ) ^ (β + α) := (Real.rpow_add hd_posR _ _).symm
          _ = (d : ℝ) ^ (3 : ℝ) := by rw [add_comm β α, hαβ_eq]
          _ = (d : ℝ) ^ 3 := Real.rpow_ofNat (d : ℝ) 3
      by_contra! hle
      have hprod : 64 * (S.card : ℝ) * (G₁.cutEdgeCount A B : ℝ) ≤
          64 * (S.card : ℝ) * (C * (2 * (K : ℝ) * (d : ℝ)) ^ α) := by gcongr
      linarith
    classical
    let G_AB := (G₁.between (A : Set ↥(S : Set (Fin n))) (B : Set ↥(S : Set (Fin n)))).induce
      ((A ∪ B : Finset ↥(S : Set (Fin n))) : Set ↥(S : Set (Fin n)))
    have hcard_GAB : #(G_AB.edgeFinset) = G₁.cutEdgeCount A B :=
      card_edgeFinset_induce_between_eq_cutEdgeCount G₁ hdisj
    have hex_le_cut : (extremalNumber (Fintype.card ↥(A ∪ B : Finset ↥(S : Set (Fin n))))
        (H.rootedPower R t) : ℝ) < (G_AB.edgeFinset.card : ℝ) := by
      rw [hcard_GAB, Fintype.card_coe]
      calc (extremalNumber (#(A ∪ B)) (H.rootedPower R t) : ℝ)
          ≤ C * (#(A ∪ B) : ℝ) ^ α := hCbound (#(A ∪ B))
        _ ≤ C * (2 * (K : ℝ) * (d : ℝ)) ^ α := by gcongr; exact_mod_cast hcard_AB
        _ < (G₁.cutEdgeCount A B : ℝ) := hcut_gt
    obtain ⟨φ⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset (by exact_mod_cast hex_le_cut)
    exact hfree ((copy_rootedPower_rootedColorShift_of_bipartite_copy hconn hR ht c hdisj hr₀A hr₀B
      hr₁A hr₁B hr₀₁ hAdjA hAdjB φ).trans ⟨(Embedding.induce (S : Set (Fin n))).toCopy⟩)
  · have hn_lt : n < N₁ := lt_of_not_ge hn
    by_cases hn0 : n = 0
    · subst hn0; rw [extremalNumber_zero_eq, Nat.cast_zero]; positivity
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have h1 : 0 ≤ 2 - 1 / (ρ + 1) := by
        have : 1 / (ρ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith); linarith
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (ρ + 1)) :=
        Real.one_le_rpow (by exact_mod_cast hn1) h1
      have hex_le : extremalNumber n F' ≤ N₁ ^ 2 := by
        rw [← Fintype.card_fin n, extremalNumber_le_iff]
        intro G _ _
        have hch := G.card_edgeFinset_le_card_choose_two
        rw [Fintype.card_fin, Nat.choose_two_right] at hch
        calc #G.edgeFinset ≤ n * (n - 1) / 2 := hch
          _ ≤ n * n := (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
          _ ≤ N₁ * N₁ := Nat.mul_le_mul hn_lt.le hn_lt.le
          _ = N₁ ^ 2 := (sq N₁).symm
      have hC_ge : (N₁ : ℝ) ^ 2 ≤ C' :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right C₀ _)
      calc (extremalNumber n F' : ℝ) ≤ (N₁ : ℝ) ^ 2 := by exact_mod_cast hex_le
        _ ≤ C' := hC_ge
        _ = C' * 1 := (mul_one C').symm
        _ ≤ C' * (n : ℝ) ^ (2 - 1 / (ρ + 1)) := mul_le_mul_of_nonneg_left hpow1 hC'_pos.le

/-- Variant of `exists_extremalNumber_rootedPower_rootedColorShift_le` assuming the upper bound
for `1 ≤ n` (handling `n = 0` automatically). -/
theorem exists_extremalNumber_rootedPower_rootedColorShift_le_of_pos
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V) (hconn : H.Connected) (hR : R.Nonempty)
    (hρ : 1 ≤ H.rootedDensity R) (c : H.Coloring (Fin 2)) {t : ℕ} (ht : 1 ≤ t)
    (hEx : ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (extremalNumber n (H.rootedPower R t) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / H.rootedDensity R)) :
    ∃ C' > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((H.rootedColorShift c).rootedPower (rootedColorShiftRoots R) t) : ℝ) ≤
        C' * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + 1)) := by
  obtain ⟨C, hC, hb⟩ := hEx
  refine exists_extremalNumber_rootedPower_rootedColorShift_le H R hconn hR hρ c ht
    ⟨C, hC, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; rw [extremalNumber_zero_eq, Nat.cast_zero]; positivity
  · exact hb n (Nat.one_le_iff_ne_zero.mpr hn)

end RootedPowerShiftStep

/-! ### 3. Iterated Rooted Color-Shift and Realisable Turán Exponent Families -/

section RootedPowerShiftIter

/-- The vertex type `V ⊕ (Fin p × Fin 2)` of the `p`-fold iterated rooted color-shift starting
from `V`. -/
abbrev RootedColorShiftIterVertex (V : Type*) (p : ℕ) : Type _ :=
  V ⊕ (Fin p × Fin 2)

private def rootedColorShiftIterColorFun {V : Type*} (c : V → Fin 2) (p : ℕ) :
    RootedColorShiftIterVertex V p → Fin 2
  | .inl v => c v
  | .inr (_, b) => b

/-- The `p`-fold iterated rooted color-shift graph starting from `(H, c)` on
`RootedColorShiftIterVertex V p = V ⊕ (Fin p × Fin 2)`. -/
def rootedColorShiftIter {V : Type*} (H : SimpleGraph V) (c : H.Coloring (Fin 2)) (p : ℕ) :
    SimpleGraph (RootedColorShiftIterVertex V p) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr (_, b) => c u ≠ b
    | .inr (_, b), .inl u => c u ≠ b
    | .inr (i, b₁), .inr (j, b₂) => i ≠ j ∧ b₁ ≠ b₂
  symm := ⟨fun x y h ↦ by
    rcases x with u | ⟨i, b₁⟩ <;> rcases y with v | ⟨j, b₂⟩
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | ⟨i, b⟩
    · exact H.loopless.irrefl u h
    · exact h.1 rfl⟩

/-- Decidability of adjacency in `H.rootedColorShiftIter c p`. -/
instance instDecidableRelRootedColorShiftIter {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) (p : ℕ) :
    DecidableRel (H.rootedColorShiftIter c p).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl u, .inr (_, b) => inferInstanceAs (Decidable (c u ≠ b))
  | .inr (_, b), .inl u => inferInstanceAs (Decidable (c u ≠ b))
  | .inr (i, b₁), .inr (j, b₂) => inferInstanceAs (Decidable (i ≠ j ∧ b₁ ≠ b₂))

@[simp, grind =]
lemma rootedColorShiftIter_adj_inl_inl {V : Type*} {H : SimpleGraph V} {c : H.Coloring (Fin 2)}
    {p : ℕ} {u v : V} :
    (H.rootedColorShiftIter c p).Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  rfl

@[simp, grind =]
lemma rootedColorShiftIter_adj_inl_inr {V : Type*} {H : SimpleGraph V} {c : H.Coloring (Fin 2)}
    {p : ℕ} {u : V} {j : Fin p} {b : Fin 2} :
    (H.rootedColorShiftIter c p).Adj (.inl u) (.inr (j, b)) ↔ c u ≠ b := by
  rfl

@[simp, grind =]
lemma rootedColorShiftIter_adj_inr_inl {V : Type*} {H : SimpleGraph V} {c : H.Coloring (Fin 2)}
    {p : ℕ} {i : Fin p} {b : Fin 2} {u : V} :
    (H.rootedColorShiftIter c p).Adj (.inr (i, b)) (.inl u) ↔ c u ≠ b := by
  rfl

@[simp, grind =]
lemma rootedColorShiftIter_adj_inr_inr {V : Type*} {H : SimpleGraph V} {c : H.Coloring (Fin 2)}
    {p : ℕ} {i j : Fin p} {b₁ b₂ : Fin 2} :
    (H.rootedColorShiftIter c p).Adj (.inr (i, b₁)) (.inr (j, b₂)) ↔ i ≠ j ∧ b₁ ≠ b₂ := by
  rfl

/-- The `p`-fold iterated shifted root set `R.map .inl ∪ univ.map .inr`. -/
def rootedColorShiftRootsIter {V : Type*} (R : Finset V) (p : ℕ) :
    Finset (RootedColorShiftIterVertex V p) :=
  (R.map Function.Embedding.inl).disjUnion
    ((Finset.univ : Finset (Fin p × Fin 2)).map Function.Embedding.inr)
    (Finset.disjoint_left.mpr fun _ hx hy ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy
      cases h)

@[simp, grind =]
lemma mem_rootedColorShiftRootsIter_inl {V : Type*} (R : Finset V) (p : ℕ) (v : V) :
    .inl v ∈ rootedColorShiftRootsIter R p ↔ v ∈ R := by
  simp [rootedColorShiftRootsIter]

@[simp]
lemma mem_rootedColorShiftRootsIter_inr {V : Type*} (R : Finset V) (p : ℕ) (jb : Fin p × Fin 2) :
    .inr jb ∈ rootedColorShiftRootsIter R p := by
  simp [rootedColorShiftRootsIter]

/-- Canonical proper `2`-coloring of `H.rootedColorShiftIter c p`. -/
def rootedColorShiftIterColoring {V : Type*} (H : SimpleGraph V) (c : H.Coloring (Fin 2))
    (p : ℕ) : (H.rootedColorShiftIter c p).Coloring (Fin 2) :=
  Coloring.mk (rootedColorShiftIterColorFun c p) (fun {x y} hadj ↦ by
    rcases x with u | ⟨i, b₁⟩ <;> rcases y with v | ⟨j, b₂⟩
    · exact c.valid (rootedColorShiftIter_adj_inl_inl.mp hadj)
    · exact rootedColorShiftIter_adj_inl_inr.mp hadj
    · exact (rootedColorShiftIter_adj_inr_inl.mp hadj).symm
    · exact (rootedColorShiftIter_adj_inr_inr.mp hadj).2)

@[simp]
lemma rootedColorShiftIterColoring_apply_inl {V : Type*} (H : SimpleGraph V)
    (c : H.Coloring (Fin 2)) (p : ℕ) (v : V) :
    H.rootedColorShiftIterColoring c p (.inl v) = c v := by
  rfl

@[simp]
lemma rootedColorShiftIterColoring_apply_inr {V : Type*} (H : SimpleGraph V)
    (c : H.Coloring (Fin 2)) (p : ℕ) (i : Fin p) (b : Fin 2) :
    H.rootedColorShiftIterColoring c p (.inr (i, b)) = b := by
  rfl

private def shiftIterZeroEquiv (V : Type*) : RootedColorShiftIterVertex V 0 ≃ V where
  toFun
    | .inl v => v
    | .inr (i, _) => Fin.elim0 i
  invFun v := .inl v
  left_inv x := by
    rcases x with v | ⟨i, _⟩
    · rfl
    · exact Fin.elim0 i
  right_inv _ := rfl

private def shiftIterSuccEquiv (V : Type*) (p : ℕ) :
    RootedColorShiftIterVertex V (p + 1) ≃ RootedColorShiftIterVertex V p ⊕ Fin 2 where
  toFun
    | .inl v => .inl (.inl v)
    | .inr (i, b) => Fin.lastCases (.inr b) (fun j ↦ .inl (.inr (j, b))) i
  invFun
    | .inl (.inl v) => .inl v
    | .inl (.inr (j, b)) => .inr (j.castSucc, b)
    | .inr b => .inr (Fin.last p, b)
  left_inv x := by
    rcases x with v | ⟨i, b⟩
    · rfl
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv y := by
    rcases y with (v | ⟨j, b⟩) | b
    · rfl
    · simp
    · simp

/-- Graph isomorphism identifying `H.rootedColorShiftIter c 0` with `H`. -/
def rootedColorShiftIterZeroIso {V : Type*} (H : SimpleGraph V) (c : H.Coloring (Fin 2)) :
    H.rootedColorShiftIter c 0 ≃g H where
  toEquiv := shiftIterZeroEquiv V
  map_rel_iff' {x y} := by
    rcases x with u | ⟨i, _⟩
    · rcases y with v | ⟨j, _⟩
      · rfl
      · exact Fin.elim0 j
    · exact Fin.elim0 i

/-- Graph isomorphism identifying `H.rootedColorShiftIter c (p + 1)` with one `rootedColorShift`
step applied to `H.rootedColorShiftIter c p`. -/
def rootedColorShiftIterSuccIso {V : Type*} (H : SimpleGraph V) (c : H.Coloring (Fin 2))
    (p : ℕ) :
    H.rootedColorShiftIter c (p + 1) ≃g
      (H.rootedColorShiftIter c p).rootedColorShift (H.rootedColorShiftIterColoring c p) where
  toEquiv := shiftIterSuccEquiv V p
  map_rel_iff' {x y} := by
    rcases x with u | ⟨i, b₁⟩ <;> rcases y with v | ⟨j, b₂⟩
    · rfl
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [shiftIterSuccEquiv]
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp [shiftIterSuccEquiv]
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [shiftIterSuccEquiv]
      · simp only [shiftIterSuccEquiv, Equiv.coe_fn_mk, Fin.lastCases_last,
          Fin.lastCases_castSucc, rootedColorShift_adj_inr_inl,
          rootedColorShiftIterColoring_apply_inr, rootedColorShiftIter_adj_inr_inr, ne_eq]
        exact ⟨fun h ↦ ⟨(Fin.ne_of_lt (Fin.castSucc_lt_last j')).symm, Ne.symm h⟩,
          fun h ↦ Ne.symm h.2⟩
      · simp [shiftIterSuccEquiv, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
      · simp [shiftIterSuccEquiv, Fin.castSucc_inj]

private lemma map_rootedColorShiftRootsIter_zero {V : Type*} (H : SimpleGraph V)
    (c : H.Coloring (Fin 2)) (R : Finset V) :
    (rootedColorShiftRootsIter R 0).map (H.rootedColorShiftIterZeroIso c).toEquiv.toEmbedding =
      R := by
  ext v
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨?_, fun hv ↦ ⟨.inl v, (mem_rootedColorShiftRootsIter_inl R 0 v).mpr hv, rfl⟩⟩
  rintro ⟨u | ⟨i, _⟩, hx, rfl⟩
  · exact (mem_rootedColorShiftRootsIter_inl R 0 u).mp hx
  · exact Fin.elim0 i

private lemma map_rootedColorShiftRootsIter_succ {V : Type*} (H : SimpleGraph V)
    (c : H.Coloring (Fin 2)) (R : Finset V) (p : ℕ) :
    (rootedColorShiftRootsIter R (p + 1)).map
        (H.rootedColorShiftIterSuccIso c p).toEquiv.toEmbedding =
      rootedColorShiftRoots (rootedColorShiftRootsIter R p) := by
  ext z
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases x with v | ⟨i, b⟩
    · simp only [rootedColorShiftIterSuccIso, shiftIterSuccEquiv, Equiv.coe_fn_mk,
        mem_rootedColorShiftRoots_inl]
      exact (mem_rootedColorShiftRootsIter_inl R p v).mpr
        ((mem_rootedColorShiftRootsIter_inl R (p + 1) v).mp hx)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [rootedColorShiftIterSuccIso, shiftIterSuccEquiv]
  · intro hz
    rcases z with (v | ⟨j, b⟩) | b
    · exact ⟨.inl v, (mem_rootedColorShiftRootsIter_inl R (p + 1) v).mpr
        ((mem_rootedColorShiftRootsIter_inl R p v).mp ((mem_rootedColorShiftRoots_inl _ _).mp hz)),
        rfl⟩
    · exact ⟨.inr (j.castSucc, b), mem_rootedColorShiftRootsIter_inr R (p + 1) _,
        by simp [rootedColorShiftIterSuccIso, shiftIterSuccEquiv]⟩
    · exact ⟨.inr (Fin.last p, b), mem_rootedColorShiftRootsIter_inr R (p + 1) _,
        by simp [rootedColorShiftIterSuccIso, shiftIterSuccEquiv]⟩

/-- Every iterate `H.rootedColorShiftIter c p` is bipartite. -/
theorem rootedColorShiftIter_isBipartite {V : Type*} (H : SimpleGraph V)
    (c : H.Coloring (Fin 2)) (p : ℕ) : (H.rootedColorShiftIter c p).IsBipartite :=
  ⟨H.rootedColorShiftIterColoring c p⟩

/-- Iterated rooted color-shifts preserve connectedness on `[Nontrivial V]`. -/
theorem rootedColorShiftIter_connected {V : Type*} [Nontrivial V] {H : SimpleGraph V}
    (hH : H.Connected) (c : H.Coloring (Fin 2)) (p : ℕ) :
    (H.rootedColorShiftIter c p).Connected := by
  induction p with
  | zero => exact (H.rootedColorShiftIterZeroIso c).connected_iff.mpr hH
  | succ p ih =>
    have : Nontrivial (RootedColorShiftIterVertex V p) := ⟨⟨.inl (Classical.arbitrary V),
      .inl (exists_ne (Classical.arbitrary V)).choose,
      fun h ↦ (exists_ne (Classical.arbitrary V)).choose_spec.symm (Sum.inl.inj h)⟩⟩
    exact (H.rootedColorShiftIterSuccIso c p).connected_iff.mpr
      (rootedColorShift_connected ih (H.rootedColorShiftIterColoring c p))

/-- The non-root vertex count `#(Finset.univ \ rootedColorShiftRootsIter R p)` is invariant under
iteration and equals `#(Finset.univ \ R)`. -/
theorem card_univ_sdiff_rootedColorShiftRootsIter {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (p : ℕ) :
    #(Finset.univ \ rootedColorShiftRootsIter R p) = #(Finset.univ \ R) := by
  have hmap : (Finset.univ \ R).map Function.Embedding.inl =
      Finset.univ \ rootedColorShiftRootsIter R p := by
    ext x; rcases x with v | ⟨i, b⟩ <;> simp
  rw [← hmap, Finset.card_map]

/-- Iterating `p` rooted color-shifts increases the rooted density by `p` whenever
`(Finset.univ \ R).Nonempty`. -/
theorem rootedDensity_rootedColorShiftIter {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) {R : Finset V}
    (hU : (Finset.univ \ R).Nonempty) (p : ℕ) :
    (H.rootedColorShiftIter c p).rootedDensity (rootedColorShiftRootsIter R p) =
      H.rootedDensity R + p := by
  induction p with
  | zero =>
    let φ := H.rootedColorShiftIterZeroIso c
    rw [← φ.rootedDensity_map (rootedColorShiftRootsIter R 0),
      map_rootedColorShiftRootsIter_zero H c R]
    simp
  | succ p ih =>
    have hUp : (Finset.univ \ rootedColorShiftRootsIter R p).Nonempty := by
      rw [← Finset.card_pos, card_univ_sdiff_rootedColorShiftRootsIter]; exact hU.card_pos
    let φ := H.rootedColorShiftIterSuccIso c p
    rw [← φ.rootedDensity_map (rootedColorShiftRootsIter R (p + 1)),
      map_rootedColorShiftRootsIter_succ H c R p,
      rootedDensity_rootedColorShift _ _ hUp, ih, Nat.cast_succ]
    ring

/-- Iterating `p` rooted color-shifts preserves `IsBalancedRooted` whenever `R.Nonempty`. -/
theorem isBalancedRooted_rootedColorShiftIter_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : H.Coloring (Fin 2)) {R : Finset V}
    (hR : R.Nonempty) (p : ℕ) :
    (H.rootedColorShiftIter c p).IsBalancedRooted (rootedColorShiftRootsIter R p) ↔
      H.IsBalancedRooted R := by
  induction p with
  | zero =>
    let φ := H.rootedColorShiftIterZeroIso c
    rw [← φ.isBalancedRooted_map_iff (rootedColorShiftRootsIter R 0),
      map_rootedColorShiftRootsIter_zero H c R]
  | succ p ih =>
    have hRp : (rootedColorShiftRootsIter R p).Nonempty := by
      cases p with
      | zero => exact ⟨.inl hR.choose, (mem_rootedColorShiftRootsIter_inl R 0 _).mpr hR.choose_spec⟩
      | succ q => exact ⟨.inr (0, 0), mem_rootedColorShiftRootsIter_inr R (q + 1) _⟩
    let φ := H.rootedColorShiftIterSuccIso c p
    rw [← φ.isBalancedRooted_map_iff (rootedColorShiftRootsIter R (p + 1)),
      map_rootedColorShiftRootsIter_succ H c R p,
      isBalancedRooted_rootedColorShift_iff _ _ hRp, ih]

private lemma nontrivial_of_isBalancedRooted {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {R : Finset V} (hbal : H.IsBalancedRooted R) :
    Nontrivial V := by
  obtain ⟨r, hr⟩ := hbal.1
  obtain ⟨u, hu⟩ := hbal.2.1
  exact ⟨⟨r, u, fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hr)⟩⟩

/-- **Iterated Kang–Kim–Liu Rooted-Power Shifting Theorem (explicit iterate)**:
for every `p : ℕ` and `t ≥ 1`, if `(H, c, R)` is connected, balanced, has `1 ≤ H.rootedDensity R`,
and satisfies $\mathrm{ex}(n, H^t) \le C\, n^{2 - 1/\rho(H, R)}$, then the `p`-fold iterated color
shift `H_p = H.rootedColorShiftIter c p` satisfies
$\mathrm{ex}(n, H_p^t) \le C'\, n^{2 - 1/(\rho(H, R) + p)}$. -/
theorem extremalNumber_rootedPower_shiftIter_le
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V) (hconn : H.Connected) (hbal : H.IsBalancedRooted R)
    (hρ : 1 ≤ H.rootedDensity R) (c : H.Coloring (Fin 2)) (p : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hEx : ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (H.rootedPower R t) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / H.rootedDensity R)) :
    ∃ C' > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((H.rootedColorShiftIter c p).rootedPower
        (rootedColorShiftRootsIter R p) t) : ℝ) ≤
        C' * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + p)) := by
  have hNontriv := nontrivial_of_isBalancedRooted hbal
  induction p with
  | zero =>
    let φ := H.rootedColorShiftIterZeroIso c
    obtain ⟨C, hC, hCb⟩ := hEx
    refine ⟨C, hC, fun n ↦ ?_⟩
    rw [extremalNumber_congr_right (φ.rootedPowerMap (rootedColorShiftRootsIter R 0) t),
      map_rootedColorShiftRootsIter_zero H c R]
    simpa using hCb n
  | succ p ih =>
    obtain ⟨C, hCpos, hCb⟩ := ih
    let Hp := H.rootedColorShiftIter c p
    let Rp := rootedColorShiftRootsIter R p
    let cp := H.rootedColorShiftIterColoring c p
    have hconnp : Hp.Connected := rootedColorShiftIter_connected hconn c p
    have hbalp : Hp.IsBalancedRooted Rp :=
      (isBalancedRooted_rootedColorShiftIter_iff H c hbal.1 p).mpr hbal
    have hρp_eq : Hp.rootedDensity Rp = H.rootedDensity R + p :=
      rootedDensity_rootedColorShiftIter H c hbal.2.1 p
    have hρp : 1 ≤ Hp.rootedDensity Rp := by rw [hρp_eq]; linarith
    obtain ⟨C', hC'pos, hC'b⟩ :=
      exists_extremalNumber_rootedPower_rootedColorShift_le Hp Rp hconnp hbalp.1 hρp cp ht
        ⟨C, hCpos, fun n ↦ by simpa [hρp_eq] using hCb n⟩
    let φ := H.rootedColorShiftIterSuccIso c p
    refine ⟨C', hC'pos, fun n ↦ ?_⟩
    rw [extremalNumber_congr_right (φ.rootedPowerMap (rootedColorShiftRootsIter R (p + 1)) t),
      map_rootedColorShiftRootsIter_succ H c R p]
    have hle := hC'b n
    rw [hρp_eq, add_assoc] at hle
    simpa [Nat.cast_succ] using hle

/-- Existential wrapper of `extremalNumber_rootedPower_shiftIter_le` returning a connected
balanced bipartite rooted graph `(W, H', R')` of rooted density `H.rootedDensity R + p` and the
same non-root size. -/
theorem exists_extremalNumber_rootedPower_shiftIter_le
    {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V) (hconn : H.Connected) (hbal : H.IsBalancedRooted R)
    (hρ : 1 ≤ H.rootedDensity R) (c : H.Coloring (Fin 2)) (p : ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hEx : ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (H.rootedPower R t) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / H.rootedDensity R)) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H' : SimpleGraph W)
      (_ : DecidableRel H'.Adj) (R' : Finset W),
      H'.Connected ∧ H'.IsBipartite ∧ H'.IsBalancedRooted R' ∧
      H'.rootedDensity R' = H.rootedDensity R + p ∧
      #(Finset.univ \ R') = #(Finset.univ \ R) ∧
      ∃ C' > (0 : ℝ), ∀ n : ℕ,
        (extremalNumber n (H'.rootedPower R' t) : ℝ) ≤
          C' * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + p)) := by
  have hNontriv := nontrivial_of_isBalancedRooted hbal
  exact ⟨RootedColorShiftIterVertex V p, instFintypeSum V (Fin p × Fin 2), instDecidableEqSum,
    H.rootedColorShiftIter c p, H.instDecidableRelRootedColorShiftIter c p,
    rootedColorShiftRootsIter R p,
    rootedColorShiftIter_connected hconn c p, rootedColorShiftIter_isBipartite H c p,
    (isBalancedRooted_rootedColorShiftIter_iff H c hbal.1 p).mpr hbal,
    rootedDensity_rootedColorShiftIter H c hbal.2.1 p,
    card_univ_sdiff_rootedColorShiftRootsIter R p,
    extremalNumber_rootedPower_shiftIter_le H R hconn hbal hρ c p ht hEx⟩

/-- **Kang–Kim–Liu Realisable Turán Exponent Family Theorem**:
given a connected balanced `2`-colored finite rooted graph `(H, c, R)` with `1 ≤ H.rootedDensity R`
satisfying $\mathrm{ex}(n, H^t) = O_t(n^{2 - 1/\rho(H, R)})$ for every `t ≥ 1`, for every `p : ℕ`
there exists a connected balanced bipartite rooted graph `(W, H', R')` with
`H'.rootedDensity R' = H.rootedDensity R + p` and `t₀ ≥ 1` such that for all `t ≥ t₀`,
$\mathrm{ex}(n, (H')^t) = \Theta(n^{2 - 1/(\rho(H, R) + p)})$. -/
theorem exists_shift_realisable_family
    {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V) (hconn : H.Connected) (hbal : H.IsBalancedRooted R)
    (hρ : 1 ≤ H.rootedDensity R) (c : H.Coloring (Fin 2))
    (hEx : ∀ t : ℕ, 1 ≤ t → ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (H.rootedPower R t) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / H.rootedDensity R))
    (p : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H' : SimpleGraph W)
      (_ : DecidableRel H'.Adj) (R' : Finset W),
      H'.Connected ∧ H'.IsBipartite ∧ H'.IsBalancedRooted R' ∧
      H'.rootedDensity R' = H.rootedDensity R + p ∧
      #(Finset.univ \ R') = #(Finset.univ \ R) ∧
      ∃ t₀ ≥ 1, ∀ t ≥ t₀, ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
        c₁ * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + p)) ≤
          (extremalNumber n (H'.rootedPower R' t) : ℝ) ∧
        (extremalNumber n (H'.rootedPower R' t) : ℝ) ≤
          c₂ * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + p)) := by
  have hNontriv := nontrivial_of_isBalancedRooted hbal
  have hbal' : (H.rootedColorShiftIter c p).IsBalancedRooted (rootedColorShiftRootsIter R p) :=
    (isBalancedRooted_rootedColorShiftIter_iff H c hbal.1 p).mpr hbal
  have hρ'_eq :
      (H.rootedColorShiftIter c p).rootedDensity (rootedColorShiftRootsIter R p) =
        H.rootedDensity R + p :=
    rootedDensity_rootedColorShiftIter H c hbal.2.1 p
  have hρ' : 1 ≤ (H.rootedColorShiftIter c p).rootedDensity (rootedColorShiftRootsIter R p) := by
    rw [hρ'_eq]; linarith
  obtain ⟨t₀, ht₀, hBC⟩ := exists_le_extremalNumber_rootedPower hbal' hρ'
  have hTheta : ∀ t ≥ t₀, ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c₁ * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + p)) ≤
        (extremalNumber n ((H.rootedColorShiftIter c p).rootedPower
          (rootedColorShiftRootsIter R p) t) : ℝ) ∧
      (extremalNumber n ((H.rootedColorShiftIter c p).rootedPower
        (rootedColorShiftRootsIter R p) t) : ℝ) ≤
        c₂ * (n : ℝ) ^ (2 - 1 / (H.rootedDensity R + p)) := by
    intro t ht
    obtain ⟨c₁, hc₁, N₀, hlow⟩ := hBC t ht
    obtain ⟨c₂, hc₂, hup⟩ :=
      extremalNumber_rootedPower_shiftIter_le H R hconn hbal hρ c p (ht₀.trans ht)
        (hEx t (ht₀.trans ht))
    exact ⟨c₁, hc₁, c₂, hc₂, N₀, fun n hn ↦ ⟨by simpa [hρ'_eq] using hlow n hn, hup n⟩⟩
  exact ⟨RootedColorShiftIterVertex V p, instFintypeSum V (Fin p × Fin 2), instDecidableEqSum,
    H.rootedColorShiftIter c p, H.instDecidableRelRootedColorShiftIter c p,
    rootedColorShiftRootsIter R p,
    rootedColorShiftIter_connected hconn c p, rootedColorShiftIter_isBipartite H c p,
    hbal', hρ'_eq, card_univ_sdiff_rootedColorShiftRootsIter R p, t₀, ht₀, hTheta⟩

end RootedPowerShiftIter

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `(K_2, {0})` -/

section Witnesses

/-- Standard `2`-coloring of `completeGraph (Fin 2)` sending vertex `i` to color `i`. -/
def completeGraphFinTwoColoring : (completeGraph (Fin 2)).Coloring (Fin 2) :=
  Coloring.mk id (fun {_ _} h ↦ h)

@[simp]
lemma completeGraphFinTwoColoring_apply (i : Fin 2) : completeGraphFinTwoColoring i = i := by
  rfl

private lemma completeGraph_fin_two_connected : (completeGraph (Fin 2)).Connected :=
  ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.rfl⟩

/-- Positive witness: the rooted color-shift of `(completeGraph (Fin 2), {0})` has rooted density
`2`. -/
theorem rootedDensity_rootedColorShift_completeGraph_fin_two :
    ((completeGraph (Fin 2)).rootedColorShift completeGraphFinTwoColoring).rootedDensity
      (rootedColorShiftRoots ({0} : Finset (Fin 2))) = 2 := by
  have hU : ((Finset.univ : Finset (Fin 2)) \ {0}).Nonempty := ⟨1, by decide⟩
  rw [rootedDensity_rootedColorShift _ _ hU, rootedDensity_completeGraph_fin_two]
  norm_num

/-- Positive witness: the rooted color-shift of `(completeGraph (Fin 2), {0})` is balanced. -/
theorem isBalancedRooted_rootedColorShift_completeGraph_fin_two :
    ((completeGraph (Fin 2)).rootedColorShift completeGraphFinTwoColoring).IsBalancedRooted
      (rootedColorShiftRoots ({0} : Finset (Fin 2))) :=
  isBalancedRooted_completeGraph_fin_two.rootedColorShift completeGraphFinTwoColoring

/-- Positive witness: the rooted color-shift of `(completeGraph (Fin 2), {0})` is connected. -/
theorem rootedColorShift_completeGraph_fin_two_connected :
    ((completeGraph (Fin 2)).rootedColorShift completeGraphFinTwoColoring).Connected :=
  rootedColorShift_connected completeGraph_fin_two_connected completeGraphFinTwoColoring

private lemma completeGraph_fin_two_rootedPower_ex {t : ℕ} (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((completeGraph (Fin 2)).rootedPower ({0} : Finset (Fin 2)) t) : ℝ) ≤
        C * (n : ℝ) ^ (2 - 1 / (completeGraph (Fin 2)).rootedDensity ({0} : Finset (Fin 2))) := by
  refine ⟨(t : ℝ), by exact_mod_cast ht, fun n ↦ ?_⟩
  rw [rootedDensity_completeGraph_fin_two, show (2 : ℝ) - 1 / 1 = 1 by norm_num, Real.rpow_one]
  have hstar := extremalNumber_completeBipartiteGraph_one_le n t
  rw [← extremalNumber_congr_right (rootedPowerCompleteGraphFinTwoIsoStar t)] at hstar
  exact_mod_cast hstar

/-- Positive single-step Turán bound on `(K_2, {0})`: for every `t ≥ 1`, the `t`-th rooted power
of the shifted graph satisfies `ex(n, H_shift^t) ≤ C' * n ^ (3 / 2)`. -/
theorem exists_extremalNumber_rootedPower_rootedColorShift_completeGraph_fin_two_le
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ C' > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (((completeGraph (Fin 2)).rootedColorShift
        completeGraphFinTwoColoring).rootedPower
        (rootedColorShiftRoots ({0} : Finset (Fin 2))) t) : ℝ) ≤
        C' * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hρ1 : 1 ≤ (completeGraph (Fin 2)).rootedDensity ({0} : Finset (Fin 2)) := by
    rw [rootedDensity_completeGraph_fin_two]
  obtain ⟨C', hC', hbound⟩ := exists_extremalNumber_rootedPower_rootedColorShift_le
    (completeGraph (Fin 2)) {0} completeGraph_fin_two_connected (by simp) hρ1
    completeGraphFinTwoColoring ht (completeGraph_fin_two_rootedPower_ex ht)
  refine ⟨C', hC', fun n ↦ ?_⟩
  have h := hbound n
  rw [rootedDensity_completeGraph_fin_two] at h
  norm_num at h
  exact h

/-- **Unconditional Realisation of All Turán Exponents `2 - 1 / (1 + p)`**:
for every `p : ℕ`, there exists a connected balanced bipartite finite rooted graph `(W, H', R')` of
rooted density `1 + p` and `t₀ ≥ 1` such that for all `t ≥ t₀`,
$\mathrm{ex}(n, (H')^t) = \Theta(n^{2 - 1 / (1 + p)})$. -/
theorem exists_realisable_exponent_one_add_inv (p : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H' : SimpleGraph W)
      (_ : DecidableRel H'.Adj) (R' : Finset W),
      H'.Connected ∧ H'.IsBipartite ∧ H'.IsBalancedRooted R' ∧
      H'.rootedDensity R' = 1 + p ∧
      ∃ t₀ ≥ 1, ∀ t ≥ t₀, ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
        c₁ * (n : ℝ) ^ (2 - 1 / (1 + (p : ℝ))) ≤ (extremalNumber n (H'.rootedPower R' t) : ℝ) ∧
        (extremalNumber n (H'.rootedPower R' t) : ℝ) ≤ c₂ * (n : ℝ) ^ (2 - 1 / (1 + (p : ℝ))) := by
  let iso : completeGraph (ULift.{u} (Fin 2)) ≃g completeGraph (Fin 2) :=
    { toEquiv := Equiv.ulift, map_rel_iff' := by simp }
  let R₀ : Finset (ULift.{u} (Fin 2)) := {.up 0}
  have hR₀ : R₀.map iso.toEquiv.toEmbedding = ({0} : Finset (Fin 2)) := by simp [R₀, iso]
  have hρ_eq : (completeGraph (ULift.{u} (Fin 2))).rootedDensity R₀ = 1 := by
    rw [← iso.rootedDensity_map R₀, hR₀, rootedDensity_completeGraph_fin_two]
  have hbal₀ : (completeGraph (ULift.{u} (Fin 2))).IsBalancedRooted R₀ := by
    rw [← iso.isBalancedRooted_map_iff R₀, hR₀]; exact isBalancedRooted_completeGraph_fin_two
  have hEx : ∀ t : ℕ, 1 ≤ t → ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((completeGraph (ULift.{u} (Fin 2))).rootedPower R₀ t) : ℝ) ≤
        C * (n : ℝ) ^ (2 - 1 / (completeGraph (ULift.{u} (Fin 2))).rootedDensity R₀) := by
    intro t ht; obtain ⟨C, hC, hCb⟩ := completeGraph_fin_two_rootedPower_ex ht
    refine ⟨C, hC, fun n ↦ ?_⟩
    rw [extremalNumber_congr_right (iso.rootedPowerMap R₀ t), hR₀, hρ_eq]
    simpa [rootedDensity_completeGraph_fin_two] using hCb n
  obtain ⟨W, iFW, iDW, H', iDH, R', hconn, hbip, hbal, hρ, _, t₀, ht₀, hTheta⟩ :=
    exists_shift_realisable_family (completeGraph (ULift.{u} (Fin 2))) R₀
      (iso.connected_iff.mpr completeGraph_fin_two_connected) hbal₀ (by rw [hρ_eq])
      (completeGraphFinTwoColoring.comp iso.toHom) hEx p
  rw [hρ_eq] at hρ hTheta
  exact ⟨W, iFW, iDW, H', iDH, R', hconn, hbip, hbal, hρ, t₀, ht₀, hTheta⟩

/-- Sharpness witness for `R.Nonempty` in `isBalancedRooted_rootedColorShift_iff`:
on `(completeGraph (Fin 2), ∅)`, the original rooted graph fails `IsBalancedRooted` (as `R = ∅`),
yet its rooted color-shift IS balanced on `rootedColorShiftRoots ∅ = {.inr 0, .inr 1}`. -/
theorem isBalancedRooted_rootedColorShift_empty_completeGraph_fin_two :
    ¬(completeGraph (Fin 2)).IsBalancedRooted (∅ : Finset (Fin 2)) ∧
      ((completeGraph (Fin 2)).rootedColorShift completeGraphFinTwoColoring).IsBalancedRooted
        (rootedColorShiftRoots (∅ : Finset (Fin 2))) := by
  refine ⟨fun h ↦ by simp at h, ⟨rootedColorShiftRoots_nonempty ∅,
    (univ_sdiff_rootedColorShiftRoots_nonempty_iff _).mpr ⟨0, by simp⟩, fun S hSne hS ↦ ?_⟩⟩
  have hU : ((Finset.univ : Finset (Fin 2)) \ ∅).Nonempty := ⟨0, by simp⟩
  let S₀ : Finset (Fin 2) := Finset.univ.filter fun v ↦ .inl v ∈ S
  have hS₀_eq : S₀.map Function.Embedding.inl = S := by
    ext x
    rcases x with v | b
    · simp [S₀]
    · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
        exists_false, false_iff]
      intro hb
      have hb' := hS hb
      rw [univ_sdiff_rootedColorShiftRoots] at hb'
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hb'
      cases h
  have hS₀_ne : S₀.Nonempty := by
    rw [← Finset.map_nonempty (f := Function.Embedding.inl), hS₀_eq]; exact hSne
  rw [rootedDensity_rootedColorShift _ _ hU, ← hS₀_eq,
    rootedDensityOn_rootedColorShift_map _ _ hS₀_ne]
  have hρU : (completeGraph (Fin 2)).rootedDensity (∅ : Finset (Fin 2)) = 1 / 2 := by
    rw [rootedDensity_def, show (Finset.univ : Finset (Fin 2)) \ ∅ = {0, 1} by decide,
      rootedDensityOn_def, show #((completeGraph (Fin 2)).incidentEdgeFinset {0, 1}) = 1 by decide,
      show #({0, 1} : Finset (Fin 2)) = 2 by decide]
    norm_num
  rw [hρU]
  have h01 : S₀ = {0} ∨ S₀ = {1} ∨ S₀ = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ S₀ <;> by_cases h1 : (1 : Fin 2) ∈ S₀
    · right; right; ext x; fin_cases x <;> simp [h0, h1]
    · left; ext x; fin_cases x <;> simp [h0, h1]
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · exfalso; obtain ⟨x, hx⟩ := hS₀_ne; fin_cases x <;> [exact h0 hx; exact h1 hx]
  rcases h01 with hS0 | hS0 | hS0 <;> rw [hS0]
  · rw [rootedDensityOn_def,
      show #((completeGraph (Fin 2)).incidentEdgeFinset ({0} : Finset (Fin 2))) = 1 by decide]
    norm_num
  · rw [rootedDensityOn_def,
      show #((completeGraph (Fin 2)).incidentEdgeFinset ({1} : Finset (Fin 2))) = 1 by decide]
    norm_num
  · rw [rootedDensityOn_def,
      show #((completeGraph (Fin 2)).incidentEdgeFinset ({0, 1} : Finset (Fin 2))) = 1 by decide,
      show #({0, 1} : Finset (Fin 2)) = 2 by decide]
    norm_num

/-- Sharpness witness for `(Finset.univ \ R).Nonempty` in `rootedDensity_rootedColorShift`:
when `R = Finset.univ` on `Fin 2`, both `H` and its rooted color-shift have empty non-root set,
so both rooted densities equal `0` rather than `0 + 1`. -/
theorem rootedDensity_rootedColorShift_univ_completeGraph_fin_two :
    (completeGraph (Fin 2)).rootedDensity Finset.univ = 0 ∧
      ((completeGraph (Fin 2)).rootedColorShift completeGraphFinTwoColoring).rootedDensity
        (rootedColorShiftRoots (Finset.univ : Finset (Fin 2))) = 0 := by
  have h1 : (Finset.univ : Finset (Fin 2)) \ Finset.univ = ∅ := by simp
  have h2 : Finset.univ \ rootedColorShiftRoots (Finset.univ : Finset (Fin 2)) = ∅ := by
    rw [univ_sdiff_rootedColorShiftRoots, h1, Finset.map_empty]
  simp [rootedDensity_def, h2]

/-- Sharpness witness for `[Nontrivial V]` in `rootedColorShift_connected`:
the unique graph on `Fin 1` is connected, but its rooted color-shift is disconnected because one
new root in `Fin 2` receives no incident edges. -/
theorem not_connected_rootedColorShift_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      ¬((⊥ : SimpleGraph (Fin 1)).rootedColorShift
        (Coloring.mk (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun h ↦ False.elim h))).Connected := by
  refine ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩, fun hconn ↦ ?_⟩
  let c₁ : (⊥ : SimpleGraph (Fin 1)).Coloring (Fin 2) :=
    Coloring.mk (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun h ↦ False.elim h)
  have hreach := (hconn.preconnected (.inr 0) (.inl 0)).some
  cases hreach with
  | @cons _ y _ hadj _ =>
    rcases y with u | b
    · exact hadj rfl
    · exact hadj

end Witnesses

end SimpleGraph
