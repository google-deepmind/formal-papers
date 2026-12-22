module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
public import TauCeti.Combinatorics.Graph.Matching.Basic

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Graph.Simple

/-!
# GHZ Edge-Colored Multigraphs, Matching Index, and Krenn--Gu Conjecture

This module develops the theory of GHZ edge-colored, edge-weighted multigraphs introduced by
Krenn--Gu--Zeilinger (2017) and further studied by Krenn--Gu--Soltész (2019), together with the
matching index $\mu(G)$, the Krenn--Gu conjecture (`Graph.KrennGuConjecture`), structural
matching-index witnesses (the banana multigraph $K_2^{(t)}$ with $\mu = t$ and disconnected
multigraphs with $\mu \le 1$, attaining $\mu = 1$ iff a perfect matching exists), and the bridge
to finite `SimpleGraph`s.

## Main declarations

* Edge-weighted matching sums & GHZ colorings: `Graph.matchingWeight`,
  `Graph.inheritedColoring`, `Graph.matchingsOfColoring`, `Graph.coloringWeight`,
  `Graph.IsMonochromaticColoring`, `Graph.feasibleMonochromaticColorings`, `Graph.IsGhzGraph`,
  `Graph.ghzDimension`, `Graph.matchingIndex`, `Graph.Iso.matchingIndex_eq`.
* Krenn--Gu conjecture: `Graph.KrennGuConjectureAt`, `Graph.KrennGuConjecture`,
  `Graph.krennGuConjecture_iff_forall`.
* Structural witnesses: `Graph.one_le_matchingIndex_of_exists_perfectMatching`,
  `Graph.matchingIndex_banana_eq`, `Graph.matchingIndex_le_one_of_not_connected`,
  `Graph.matchingIndex_eq_one_iff_exists_perfectMatching_of_not_connected`.
* Simple-graph bridge: `SimpleGraph.matchingIndex`, `SimpleGraph.Iso.matchingIndex_eq`,
  `SimpleGraph.KrennGuConjectureAt`, `SimpleGraph.krennGuConjectureAt_iff_ofSimpleGraph`.

## References

* L. Sunil Chandran, Rishikesh Gajjala, *Connectivity Bounds for GHZ Graphs*, arXiv:2610.22190
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Finset

universe u v u' v'

namespace Graph

/-! ### 1. GHZ Edge-Colored Weights and Matching Index -/

section GhzDefinitions

variable {V : Type u} {E : Type v}

/-- The product of the edge weights `w e.1` over all edges `e` in a matching `M`. -/
noncomputable def matchingWeight (G : Graph V E) [Finite E(G)] (w : E → ℂ)
    (M : Set E(G)) : ℂ :=
  ∏ e ∈ (Set.toFinite M).toFinset, w e.val

/-- Definitional unfolding of `Graph.matchingWeight`. -/
theorem matchingWeight_def (G : Graph V E) [Finite E(G)] (w : E → ℂ) (M : Set E(G)) :
    G.matchingWeight w M = ∏ e ∈ (Set.toFinite M).toFinset, w e.val := by rfl

/-- The empty edge set has matching weight `1`. -/
@[simp]
theorem matchingWeight_empty (G : Graph V E) [Finite E(G)] (w : E → ℂ) :
    G.matchingWeight w ∅ = 1 := by
  rw [matchingWeight_def]; simp

/-- If every edge weight on `E(G)` is nonzero, then every matching weight is nonzero. -/
theorem matchingWeight_ne_zero (G : Graph V E) [Finite E(G)] {w : E → ℂ}
    (hw : ∀ e ∈ E(G), w e ≠ 0) (M : Set E(G)) : G.matchingWeight w M ≠ 0 := by
  rw [matchingWeight_def, Finset.prod_ne_zero_iff]; exact fun e _ ↦ hw e.val e.property

/-- Inserting a fresh edge multiplies the matching weight by its weight. -/
theorem matchingWeight_insert (G : Graph V E) [Finite E(G)] (w : E → ℂ)
    {e : E(G)} {M : Set E(G)} (he : e ∉ M) :
    G.matchingWeight w (insert e M) = w e.val * G.matchingWeight w M := by
  classical
  rw [matchingWeight_def, matchingWeight_def,
    show (Set.toFinite (insert e M)).toFinset = insert e (Set.toFinite M).toFinset by ext; simp,
    Finset.prod_insert (by simpa only [Set.Finite.mem_toFinset] using he)]

/-- The vertex coloring induced on `V(G)` by a perfect matching `M` and edge coloring `c`:
each vertex receives the color of the unique edge of `M` incident to it. -/
noncomputable def inheritedColoring (G : Graph V E) (c : E → ℕ) {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (v : V(G)) : ℕ :=
  c (Classical.choose (hM.existsUnique_inc v)).val

/-- A vertex receives color `k` under `inheritedColoring` iff the unique edge of `M` incident
to it has color `k`. -/
@[simp]
theorem inheritedColoring_eq_iff (G : Graph V E) (c : E → ℕ) {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (v : V(G)) (k : ℕ) :
    G.inheritedColoring c hM v = k ↔ ∃ e ∈ M, G.Inc e.val v.val ∧ c e.val = k := by
  refine ⟨fun hk ↦ let hs := (Classical.choose_spec (hM.existsUnique_inc v)).1
    ⟨_, hs.1, hs.2, hk⟩, fun ⟨e, heM, hev, hec⟩ ↦ ?_⟩
  rw [inheritedColoring, (hM.existsUnique_inc v).unique
    (Classical.choose_spec (hM.existsUnique_inc v)).1 ⟨heM, hev⟩, hec]

/-- The set of perfect matchings of `G` whose induced vertex coloring equals `vc`. -/
def matchingsOfColoring (G : Graph V E) (c : E → ℕ) (vc : V(G) → ℕ) : Set (Set E(G)) :=
  {M | G.IsPerfectMatching M ∧ ∀ v : V(G), ∃ e ∈ M, G.Inc e.val v.val ∧ c e.val = vc v}

/-- Membership characterization for `Graph.matchingsOfColoring`. -/
@[simp]
theorem mem_matchingsOfColoring_iff (G : Graph V E) (c : E → ℕ) (vc : V(G) → ℕ)
    (M : Set E(G)) :
    M ∈ G.matchingsOfColoring c vc ↔
      G.IsPerfectMatching M ∧ ∀ v : V(G), ∃ e ∈ M, G.Inc e.val v.val ∧ c e.val = vc v := Iff.rfl

/-- A matching belongs to `matchingsOfColoring c vc` iff it is a perfect matching whose
inherited coloring equals `vc`. -/
theorem mem_matchingsOfColoring_iff_inheritedColoring (G : Graph V E) (c : E → ℕ)
    (vc : V(G) → ℕ) (M : Set E(G)) :
    M ∈ G.matchingsOfColoring c vc ↔
      ∃ hM : G.IsPerfectMatching M, G.inheritedColoring c hM = vc :=
  ⟨fun ⟨hM, hv⟩ ↦ ⟨hM, funext fun v ↦ (G.inheritedColoring_eq_iff c hM v (vc v)).2 (hv v)⟩,
    fun ⟨hM, h⟩ ↦ h ▸ ⟨hM, fun v ↦ (G.inheritedColoring_eq_iff c hM v _).1 rfl⟩⟩

/-- The total weight of all perfect matchings realizing the vertex coloring `vc`. -/
noncomputable def coloringWeight (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (vc : V(G) → ℕ) : ℂ :=
  ∑ M ∈ (Set.toFinite (G.matchingsOfColoring c vc)).toFinset, G.matchingWeight w M

/-- Definitional unfolding of `Graph.coloringWeight`. -/
theorem coloringWeight_def (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (vc : V(G) → ℕ) :
    G.coloringWeight c w vc =
      ∑ M ∈ (Set.toFinite (G.matchingsOfColoring c vc)).toFinset, G.matchingWeight w M := by rfl

/-- If no perfect matching realizes `vc`, then `coloringWeight` vanishes at `vc`. -/
theorem coloringWeight_eq_zero_of_empty (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    {vc : V(G) → ℕ} (h : G.matchingsOfColoring c vc = ∅) :
    G.coloringWeight c w vc = 0 := by simp [coloringWeight_def, h]

/-- If a unique perfect matching `M` realizes `vc`, then `coloringWeight` equals the weight
of `M`. -/
theorem coloringWeight_eq_single (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    {vc : V(G) → ℕ} {M : Set E(G)} (h : G.matchingsOfColoring c vc = {M}) :
    G.coloringWeight c w vc = G.matchingWeight w M := by
  classical
  rw [coloringWeight_def, show (Set.toFinite (G.matchingsOfColoring c vc)).toFinset = {M} by
    ext N; simp [h], Finset.sum_singleton]

/-- A vertex coloring `vc : α → ℕ` is monochromatic when it takes the same value at every
vertex. -/
def IsMonochromaticColoring {α : Type*} (vc : α → ℕ) : Prop :=
  ∀ u v : α, vc u = vc v

/-- Definitional unfolding of `Graph.IsMonochromaticColoring`. -/
theorem isMonochromaticColoring_def {α : Type*} (vc : α → ℕ) :
    IsMonochromaticColoring vc ↔ ∀ u v : α, vc u = vc v := Iff.rfl

/-- Every constant vertex coloring is monochromatic. -/
@[simp]
theorem isMonochromaticColoring_const (α : Type*) (k : ℕ) :
    IsMonochromaticColoring (fun _ : α ↦ k) := fun _ _ ↦ rfl

/-- A coloring is monochromatic iff it equals a constant function. -/
theorem isMonochromaticColoring_iff_exists_const {α : Type*} (vc : α → ℕ) :
    IsMonochromaticColoring vc ↔ ∃ k : ℕ, vc = fun _ ↦ k :=
  ⟨fun h ↦ (isEmpty_or_nonempty α).elim (fun _ ↦ ⟨0, funext fun a ↦ isEmptyElim a⟩)
      fun ⟨a⟩ ↦ ⟨vc a, funext fun b ↦ h b a⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ isMonochromaticColoring_const α k⟩

/-- The set of monochromatic vertex colorings realized by at least one perfect matching under
the edge coloring `c`. -/
def feasibleMonochromaticColorings (G : Graph V E) (c : E → ℕ) : Set (V(G) → ℕ) :=
  {vc | (G.matchingsOfColoring c vc).Nonempty ∧ IsMonochromaticColoring vc}

/-- Membership characterization for `Graph.feasibleMonochromaticColorings`. -/
@[simp]
theorem mem_feasibleMonochromaticColorings_iff (G : Graph V E) (c : E → ℕ) (vc : V(G) → ℕ) :
    vc ∈ G.feasibleMonochromaticColorings c ↔
      (G.matchingsOfColoring c vc).Nonempty ∧ IsMonochromaticColoring vc := Iff.rfl

private theorem feasibleMonochromaticColorings_subset_range (G : Graph V E) (c : E → ℕ)
    (hV : V(G).Nonempty) :
    G.feasibleMonochromaticColorings c ⊆ Set.range (fun e : E(G) ↦ fun _ : V(G) ↦ c e.val) := by
  obtain ⟨v₀, hv₀⟩ := hV; rintro vc ⟨⟨M, hM⟩, hmono⟩
  obtain ⟨e, -, -, hec⟩ := (G.mem_matchingsOfColoring_iff c vc M).1 hM |>.2 ⟨v₀, hv₀⟩
  exact ⟨e, funext fun v ↦ hec.trans (hmono ⟨v₀, hv₀⟩ v)⟩

/-- When `E(G)` is finite, there are only finitely many feasible monochromatic vertex
colorings. -/
theorem finite_feasibleMonochromaticColorings (G : Graph V E) [Finite E(G)] (c : E → ℕ) :
    (G.feasibleMonochromaticColorings c).Finite := by
  by_cases hV : V(G).Nonempty
  · exact (Set.finite_range _).subset (G.feasibleMonochromaticColorings_subset_range c hV)
  · have : IsEmpty V(G) := ⟨fun v ↦ hV ⟨v.val, v.property⟩⟩; exact Set.toFinite _

/-- `(G, c, w)` is a GHZ edge-colored, edge-weighted multigraph when every actual edge has
nonzero weight, every feasible monochromatic vertex coloring has total weight `1`, and every
non-monochromatic vertex coloring has total weight `0`. -/
def IsGhzGraph (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) : Prop :=
  (∀ e ∈ E(G), w e ≠ 0) ∧
    (∀ vc : V(G) → ℕ, (G.matchingsOfColoring c vc).Nonempty →
      IsMonochromaticColoring vc → G.coloringWeight c w vc = 1) ∧
    (∀ vc : V(G) → ℕ, ¬ IsMonochromaticColoring vc → G.coloringWeight c w vc = 0)

/-- Definitional unfolding of `Graph.IsGhzGraph`. -/
theorem isGhzGraph_def (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    G.IsGhzGraph c w ↔
      (∀ e ∈ E(G), w e ≠ 0) ∧
      (∀ vc : V(G) → ℕ, (G.matchingsOfColoring c vc).Nonempty →
        IsMonochromaticColoring vc → G.coloringWeight c w vc = 1) ∧
      (∀ vc : V(G) → ℕ, ¬ IsMonochromaticColoring vc → G.coloringWeight c w vc = 0) := Iff.rfl

/-- Every actual edge weight in a GHZ graph is nonzero. -/
theorem IsGhzGraph.weight_ne_zero {G : Graph V E} [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    (h : G.IsGhzGraph c w) {e : E} (he : e ∈ E(G)) : w e ≠ 0 := h.1 e he

/-- Every feasible monochromatic coloring in a GHZ graph has total weight `1`. -/
theorem IsGhzGraph.monochromatic_weight_eq_one {G : Graph V E} [Finite E(G)] {c : E → ℕ}
    {w : E → ℂ} (h : G.IsGhzGraph c w) {vc : V(G) → ℕ}
    (hne : (G.matchingsOfColoring c vc).Nonempty) (hmono : IsMonochromaticColoring vc) :
    G.coloringWeight c w vc = 1 := h.2.1 vc hne hmono

/-- Every non-monochromatic vertex coloring in a GHZ graph has total weight `0`. -/
theorem IsGhzGraph.nonmonochromatic_weight_eq_zero {G : Graph V E} [Finite E(G)] {c : E → ℕ}
    {w : E → ℂ} (h : G.IsGhzGraph c w) {vc : V(G) → ℕ}
    (hnon : ¬ IsMonochromaticColoring vc) : G.coloringWeight c w vc = 0 := h.2.2 vc hnon

/-- A monochromatic vertex coloring with nonzero weight in a GHZ graph is feasible. -/
theorem IsGhzGraph.feasible_of_monochromatic_weight_ne_zero {G : Graph V E} [Finite E(G)]
    {c : E → ℕ} {w : E → ℂ} (_ : G.IsGhzGraph c w) {vc : V(G) → ℕ}
    (hmono : IsMonochromaticColoring vc) (hw : G.coloringWeight c w vc ≠ 0) :
    vc ∈ G.feasibleMonochromaticColorings c :=
  ⟨Set.ne_empty_iff_nonempty.1 fun hemp ↦ hw (G.coloringWeight_eq_zero_of_empty c w hemp), hmono⟩

/-- The GHZ dimension of an edge coloring `c` on `G`: the number of feasible monochromatic
vertex colorings. -/
noncomputable def ghzDimension (G : Graph V E) (c : E → ℕ) : ℕ :=
  (G.feasibleMonochromaticColorings c).ncard

/-- Definitional unfolding of `Graph.ghzDimension`. -/
theorem ghzDimension_def (G : Graph V E) (c : E → ℕ) :
    G.ghzDimension c = (G.feasibleMonochromaticColorings c).ncard := by rfl

/-- When `G` has at least one actual vertex, `ghzDimension c` equals the number of edge colors
appearing as constant inherited colorings of perfect matchings. -/
theorem ghzDimension_eq_ncard_colors (G : Graph V E) (c : E → ℕ) (hV : V(G).Nonempty) :
    G.ghzDimension c =
      {k : ℕ | (G.matchingsOfColoring c (fun _ ↦ k)).Nonempty}.ncard := by
  rw [ghzDimension_def]; symm
  refine Set.ncard_congr (fun k _ _ ↦ k) (fun k hk ↦ ⟨hk, isMonochromaticColoring_const _ k⟩)
    (fun _ _ _ _ heq ↦ let ⟨v₀, hv₀⟩ := hV; congrFun heq ⟨v₀, hv₀⟩) ?_
  rintro vc ⟨hne, hmono⟩
  obtain ⟨k, rfl⟩ := (isMonochromaticColoring_iff_exists_const vc).1 hmono; exact ⟨k, hne, rfl⟩

private theorem ghzDimension_le_max_one_card (G : Graph V E) [Finite E(G)] (c : E → ℕ) :
    G.ghzDimension c ≤ max 1 (Nat.card E(G)) := by
  rw [ghzDimension_def]
  by_cases hV : V(G).Nonempty
  · refine ((Set.ncard_le_ncard (G.feasibleMonochromaticColorings_subset_range c hV)
      (Set.finite_range _)).trans ?_).trans (le_max_right _ _)
    rw [← Set.image_univ, ← Set.ncard_univ E(G)]; exact Set.ncard_image_le (Set.toFinite _)
  · have : IsEmpty V(G) := ⟨fun v ↦ hV ⟨v.val, v.property⟩⟩
    have hle := Set.ncard_le_ncard (Set.subset_univ (G.feasibleMonochromaticColorings c))
      (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩] at hle
    exact hle.trans (le_max_left _ _)

/-- The matching index $\mu(G)$ of a multigraph with finitely many actual edges: the supremum
of `G.ghzDimension c` over all GHZ edge colorings and edge weights `(c, w)`. -/
noncomputable def matchingIndex (G : Graph V E) [Finite E(G)] : ℕ :=
  sSup {d : ℕ | ∃ c w, G.IsGhzGraph c w ∧ G.ghzDimension c = d}

/-- Definitional unfolding of `Graph.matchingIndex`. -/
theorem matchingIndex_def (G : Graph V E) [Finite E(G)] :
    G.matchingIndex = sSup {d : ℕ | ∃ c w, G.IsGhzGraph c w ∧ G.ghzDimension c = d} := by rfl

private theorem bddAbove_ghzDimensions (G : Graph V E) [Finite E(G)] :
    BddAbove {d : ℕ | ∃ c w, G.IsGhzGraph c w ∧ G.ghzDimension c = d} :=
  ⟨max 1 (Nat.card E(G)), fun _ ⟨c, _, _, hc⟩ ↦ hc ▸ G.ghzDimension_le_max_one_card c⟩

/-- Every GHZ realization `(c, w)` of `G` has GHZ dimension at most `G.matchingIndex`. -/
theorem ghzDimension_le_matchingIndex {G : Graph V E} [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    (h : G.IsGhzGraph c w) : G.ghzDimension c ≤ G.matchingIndex :=
  le_csSup G.bddAbove_ghzDimensions ⟨c, w, h, rfl⟩

private theorem exists_isGhzGraph_of_exists_perfectMatching (G : Graph V E) [Finite E(G)]
    (hpm : ∃ M : Set E(G), G.IsPerfectMatching M) :
    ∃ c w, G.IsGhzGraph c w ∧ 1 ≤ G.ghzDimension c := by
  classical
  let c : E → ℕ := fun _ ↦ 0
  have hdim1 (hne : (G.matchingsOfColoring c (fun _ ↦ 0)).Nonempty) : 1 ≤ G.ghzDimension c := by
    rw [ghzDimension_def, Nat.succ_le_iff,
      Set.ncard_pos (G.finite_feasibleMonochromaticColorings c)]
    exact ⟨_, hne, isMonochromaticColoring_const _ 0⟩
  by_cases hV : V(G).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hV; let v0 : V(G) := ⟨v₀, hv₀⟩
    let pms : Set (Set E(G)) := {M | G.IsPerfectMatching M}; let N : ℕ := pms.ncard
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((Set.ncard_pos (Set.toFinite pms)).2 hpm).ne'
    let w : E → ℂ := fun e ↦ if G.Inc e v0.val then (N : ℂ)⁻¹ else 1
    have hmc (vc : V(G) → ℕ) :
        G.matchingsOfColoring c vc = if vc = (fun _ ↦ 0) then pms else ∅ := by
      split_ifs with hvc
      · subst hvc; exact Set.ext fun M ↦ ⟨And.left, fun hM ↦ ⟨hM, fun v ↦
          let ⟨e, heM, hev⟩ := (isPerfectMatching_def.1 hM).2 v; ⟨e, heM, hev, rfl⟩⟩⟩
      · exact Set.ext fun M ↦ iff_of_false (fun ⟨_, hc⟩ ↦
          hvc (funext fun v ↦ (hc v).elim fun _ h ↦ h.2.2.symm)) id
    have hmw (M : Set E(G)) (hM : M ∈ pms) : G.matchingWeight w M = (N : ℂ)⁻¹ := by
      obtain ⟨e₀, ⟨he₀M, he₀v⟩, he₀u⟩ := hM.existsUnique_inc v0
      rw [matchingWeight_def, ← Finset.mul_prod_erase _ _ ((Set.Finite.mem_toFinset _).2 he₀M),
        Finset.prod_eq_one fun e he ↦ by simp [w, show ¬ G.Inc e.val v0.val from fun hi ↦
          (Finset.mem_erase.1 he).1
            (he₀u e ⟨(Set.Finite.mem_toFinset _).1 (Finset.mem_erase.1 he).2, hi⟩)]]
      simp [w, he₀v]
    have hcw0 : G.coloringWeight c w (fun _ ↦ 0) = 1 := by
      rw [coloringWeight_def, show (Set.toFinite (G.matchingsOfColoring c (fun _ ↦ 0))).toFinset =
          (Set.toFinite pms).toFinset by ext M; simp [hmc],
        Finset.sum_congr rfl fun M hM ↦ hmw M ((Set.Finite.mem_toFinset _).1 hM),
        Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset]
      simpa [N] using mul_inv_cancel₀ hN_ne
    refine ⟨c, w, ⟨fun e _ ↦ by dsimp [w]; split_ifs <;> simp [hN_ne], fun vc hne _ ↦ ?_,
      fun vc hnon ↦ G.coloringWeight_eq_zero_of_empty c w (by
        rw [hmc vc]; split_ifs with h
        exacts [absurd (h ▸ isMonochromaticColoring_const _ 0) hnon, rfl])⟩,
      hdim1 (by rw [hmc]; simp only [↓reduceIte]; exact hpm)⟩
    have hvc : vc = fun _ ↦ 0 := by_contra fun h0 ↦
      hne.ne_empty (by rw [hmc vc, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim])
    exact hvc ▸ hcw0
  · have hempV : V(G) = ∅ := Set.not_nonempty_iff_eq_empty.1 hV
    have : IsEmpty V(G) := ⟨fun v ↦ hV ⟨v.val, v.property⟩⟩
    have : IsEmpty E(G) := ⟨fun e ↦ let ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
      Set.eq_empty_iff_forall_notMem.1 hempV x hxy.left_mem⟩
    have hmc (vc : V(G) → ℕ) : G.matchingsOfColoring c vc = {∅} := Set.ext fun M ↦
      ⟨fun _ ↦ Set.eq_empty_of_isEmpty M,
        fun h ↦ h ▸ ⟨isPerfectMatching_empty_iff.mpr hempV, fun v ↦ isEmptyElim v⟩⟩
    exact ⟨c, fun _ ↦ 1, ⟨fun _ _ ↦ one_ne_zero,
      fun vc _ _ ↦ by rw [G.coloringWeight_eq_single c _ (hmc vc), G.matchingWeight_empty],
      fun _ hnon ↦ absurd (fun u ↦ isEmptyElim u) hnon⟩,
      hdim1 (by rw [hmc]; exact Set.singleton_nonempty ∅)⟩

/-- Every multigraph with finitely many edges admits a GHZ realization achieving its matching
index. -/
theorem exists_isGhzGraph_ghzDimension_eq_matchingIndex (G : Graph V E) [Finite E(G)] :
    ∃ c w, G.IsGhzGraph c w ∧ G.ghzDimension c = G.matchingIndex := by
  have hne : {d : ℕ | ∃ c w, G.IsGhzGraph c w ∧ G.ghzDimension c = d}.Nonempty := by
    by_cases hpm : ∃ M : Set E(G), G.IsPerfectMatching M
    · obtain ⟨c, w, hghz, _⟩ := G.exists_isGhzGraph_of_exists_perfectMatching hpm
      exact ⟨_, c, w, hghz, rfl⟩
    · have hemp (vc) : G.matchingsOfColoring (fun _ ↦ 0) vc = ∅ := Set.eq_empty_of_forall_notMem
        fun M hM ↦ hpm ⟨M, ((G.mem_matchingsOfColoring_iff _ _ _).1 hM).1⟩
      exact ⟨0, fun _ ↦ 0, fun _ ↦ 1, ⟨fun _ _ ↦ one_ne_zero,
        fun vc hne _ ↦ absurd hne (by simp [hemp]),
        fun vc _ ↦ G.coloringWeight_eq_zero_of_empty _ _ (hemp vc)⟩,
        by rw [ghzDimension_def, show G.feasibleMonochromaticColorings (fun _ ↦ 0) = ∅ from
          Set.eq_empty_of_forall_notMem fun vc ⟨hne, _⟩ ↦ by simp [hemp] at hne, Set.ncard_empty]⟩
  rw [matchingIndex_def]; exact Nat.sSup_mem hne G.bddAbove_ghzDimensions

/-- If `G` has no perfect matching, then its matching index is `0`. -/
theorem matchingIndex_eq_zero_of_no_perfectMatching (G : Graph V E) [Finite E(G)]
    (hpm : ¬ ∃ M : Set E(G), G.IsPerfectMatching M) : G.matchingIndex = 0 := by
  obtain ⟨c, _, _, hc⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  rw [← hc, ghzDimension_def, show G.feasibleMonochromaticColorings c = ∅ from
    Set.eq_empty_of_forall_notMem fun _ ⟨⟨M, hM⟩, _⟩ ↦
      hpm ⟨M, ((G.mem_matchingsOfColoring_iff _ _ _).1 hM).1⟩, Set.ncard_empty]

private theorem Iso.isPerfectMatching_image {V' : Type u'} {E' : Type v'} {G : Graph V E}
    {H : Graph V' E'} (φ : G.Iso H) {M : Set E(G)} (hM : G.IsPerfectMatching M) :
    H.IsPerfectMatching (φ.edgeEquiv '' M) := by
  rw [isPerfectMatching_def, isMatching_def] at hM ⊢
  have hxy (y : V(H)) : (φ.vertexEquiv (φ.vertexEquiv.symm y)).val = y.val :=
    congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply y)
  refine ⟨⟨?_, ?_⟩, fun w ↦ let ⟨e, heM, hev⟩ := hM.2 (φ.vertexEquiv.symm w)
    ⟨φ.edgeEquiv e, ⟨e, heM, rfl⟩,
      by simpa only [Equiv.apply_symm_apply] using (φ.map_inc_iff e _).2 hev⟩⟩
  · rintro _ ⟨e, he, rfl⟩ y hy
    by_cases hyH : y ∈ V(H)
    · exact hM.1.1 e he (φ.vertexEquiv.symm ⟨y, hyH⟩).val <| by
        rw [← Graph.isLink_self_iff, ← φ.map_isLink_iff, Graph.isLink_self_iff, hxy ⟨y, hyH⟩]
        exact hy
    · exact hyH hy.vertex_mem
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hef y ⟨hey, hfy⟩
    let x := φ.vertexEquiv.symm ⟨y, hey.vertex_mem⟩
    exact hM.1.2 e he f hf (fun h ↦ hef (congrArg φ.edgeEquiv h)) x.val
      ⟨(φ.map_inc_iff e x).1 ((hxy ⟨y, hey.vertex_mem⟩).symm ▸ hey),
       (φ.map_inc_iff f x).1 ((hxy ⟨y, hey.vertex_mem⟩).symm ▸ hfy)⟩

private theorem Iso.isPerfectMatching_image_iff {V' : Type u'} {E' : Type v'} {G : Graph V E}
    {H : Graph V' E'} (φ : G.Iso H) (M : Set E(G)) :
    H.IsPerfectMatching (φ.edgeEquiv '' M) ↔ G.IsPerfectMatching M :=
  ⟨fun h ↦ by simpa [Set.image_image, Iso.symm_edgeEquiv_apply_edgeEquiv] using
    φ.symm.isPerfectMatching_image h, φ.isPerfectMatching_image⟩

private theorem Iso.matchingIndex_le {V' : Type u'} {E' : Type v'} {G : Graph V E}
    {H : Graph V' E'} [Finite E(G)] [Finite E(H)] (φ : G.Iso H) :
    G.matchingIndex ≤ H.matchingIndex := by
  classical
  obtain ⟨c, w, hghz, hc⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex; rw [← hc]
  let c' : E' → ℕ := fun e ↦ if he : e ∈ E(H) then c (φ.edgeEquiv.symm ⟨e, he⟩).val else 0
  let w' : E' → ℂ := fun e ↦ if he : e ∈ E(H) then w (φ.edgeEquiv.symm ⟨e, he⟩).val else 0
  have hc'_eq (e : E(G)) : c' (φ.edgeEquiv e).val = c e.val := by
    simp [c', (φ.edgeEquiv e).property]
  have hw'_eq (e : E(G)) : w' (φ.edgeEquiv e).val = w e.val := by
    simp [w', (φ.edgeEquiv e).property]
  have hmw (M : Set E(G)) : H.matchingWeight w' (φ.edgeEquiv '' M) = G.matchingWeight w M := by
    rw [matchingWeight_def, matchingWeight_def, show (Set.toFinite (φ.edgeEquiv '' M)).toFinset =
        (Set.toFinite M).toFinset.image φ.edgeEquiv by
      ext e; simp only [Set.Finite.mem_toFinset, Finset.mem_image]; rfl,
      Finset.prod_image fun _ _ _ _ h ↦ φ.edgeEquiv.injective h]
    exact Finset.prod_congr rfl fun e _ ↦ hw'_eq e
  have hmc (vc : V(G) → ℕ) : H.matchingsOfColoring c' (vc ∘ φ.vertexEquiv.symm) =
      (fun M ↦ φ.edgeEquiv '' M) '' G.matchingsOfColoring c vc := by
    ext M'
    refine ⟨fun ⟨hpm', hcov'⟩ ↦ ⟨φ.edgeEquiv.symm '' M',
        ⟨(φ.isPerfectMatching_image_iff _).1 (by simpa [Set.image_image] using hpm'),
          fun v ↦ ?_⟩, by ext; simp⟩,
      fun ⟨M, ⟨hpm, hcov⟩, hMM'⟩ ↦ ?_⟩
    · obtain ⟨e', he', he'v, he'c⟩ := hcov' (φ.vertexEquiv v)
      have hc'' := hc'_eq (φ.edgeEquiv.symm e'); simp only [Equiv.apply_symm_apply] at hc''
      exact ⟨φ.edgeEquiv.symm e', ⟨e', he', rfl⟩,
        (φ.map_inc_iff _ v).1 (by simpa using he'v), by simpa using hc''.symm.trans he'c⟩
    · dsimp only at hMM'; subst hMM'
      refine ⟨(φ.isPerfectMatching_image_iff M).2 hpm, fun v' ↦ ?_⟩
      obtain ⟨e, heM, hev, hec⟩ := hcov (φ.vertexEquiv.symm v')
      exact ⟨φ.edgeEquiv e, ⟨e, heM, rfl⟩,
        by simpa only [Equiv.apply_symm_apply] using (φ.map_inc_iff e _).2 hev,
        by rw [hc'_eq e, hec]; rfl⟩
  have hcw (vc : V(G) → ℕ) :
      H.coloringWeight c' w' (vc ∘ φ.vertexEquiv.symm) = G.coloringWeight c w vc := by
    rw [coloringWeight_def, coloringWeight_def, hmc vc, show (Set.toFinite
        ((fun M ↦ φ.edgeEquiv '' M) '' G.matchingsOfColoring c vc)).toFinset =
        (Set.toFinite (G.matchingsOfColoring c vc)).toFinset.image (fun M ↦ φ.edgeEquiv '' M) by
      ext; simp, Finset.sum_image fun _ _ _ _ h ↦ φ.edgeEquiv.injective.image_injective h]
    exact Finset.sum_congr rfl fun M _ ↦ hmw M
  have hmono_iff (vc : V(G) → ℕ) :
      IsMonochromaticColoring (vc ∘ φ.vertexEquiv.symm) ↔ IsMonochromaticColoring vc :=
    ⟨fun h u v ↦ by simpa [Equiv.symm_apply_apply] using h (φ.vertexEquiv u) (φ.vertexEquiv v),
      fun h _ _ ↦ h _ _⟩
  have hcomp (vc' : V(H) → ℕ) :
      vc' = (vc' ∘ φ.vertexEquiv) ∘ φ.vertexEquiv.symm := by ext v'; simp
  have hghz' : H.IsGhzGraph c' w' := ⟨fun e he ↦ by
      simp only [w', he, ↓reduceDIte]; exact hghz.weight_ne_zero (φ.edgeEquiv.symm ⟨e,
        he⟩).property,
    fun vc' hne' hmono' ↦ by
      rw [hcomp vc'] at hne' hmono' ⊢; rw [hcw]
      obtain ⟨_, M, hM, _⟩ := hmc (vc' ∘ φ.vertexEquiv) ▸ hne'
      exact hghz.monochromatic_weight_eq_one ⟨M, hM⟩ ((hmono_iff _).1 hmono'),
    fun vc' hnon' ↦ by
      rw [hcomp vc'] at hnon' ⊢; rw [hcw]
      exact hghz.nonmonochromatic_weight_eq_zero fun h ↦ hnon' ((hmono_iff _).2 h)⟩
  have hdim : G.ghzDimension c = H.ghzDimension c' := by
    rw [ghzDimension_def, ghzDimension_def]
    refine Set.ncard_congr (fun vc _ ↦ vc ∘ φ.vertexEquiv.symm)
      (fun vc ⟨⟨M, hM⟩, hmono⟩ ↦ ⟨by rw [hmc]; exact ⟨_, M, hM, rfl⟩, (hmono_iff vc).2 hmono⟩)
      (fun _ _ _ _ heq ↦ funext fun v ↦ by
        simpa [Equiv.symm_apply_apply] using congrFun heq (φ.vertexEquiv v))
      fun vc' ⟨hne', hmono'⟩ ↦ ⟨vc' ∘ φ.vertexEquiv, ⟨?_, (hmono_iff _).1 (hcomp vc' ▸ hmono')⟩,
        (hcomp vc').symm⟩
    rw [hcomp vc', hmc] at hne'; obtain ⟨_, M, hM, _⟩ := hne'; exact ⟨M, hM⟩
  exact hdim ▸ H.ghzDimension_le_matchingIndex hghz'

/-- Isomorphic multigraphs have the same matching index. -/
theorem Iso.matchingIndex_eq {V' : Type u'} {E' : Type v'} {G : Graph V E}
    {H : Graph V' E'} [Finite E(G)] [Finite E(H)] (φ : G.Iso H) :
    G.matchingIndex = H.matchingIndex :=
  le_antisymm φ.matchingIndex_le φ.symm.matchingIndex_le

end GhzDefinitions

/-! ### 2. The Krenn--Gu Conjecture -/

section KrennGu

/-- The Krenn--Gu conjecture specialized to a single multigraph `G`: if `G` is loopless, finite,
and has strictly more than `4` actual vertices, then `G.matchingIndex ≤ 2`. -/
def KrennGuConjectureAt {V : Type u} {E : Type v} (G : Graph V E) [Finite E(G)] : Prop :=
  G.Loopless → Finite V(G) → 4 < V(G).ncard → G.matchingIndex ≤ 2

/-- Definitional unfolding of `Graph.KrennGuConjectureAt`. -/
theorem krennGuConjectureAt_def {V : Type u} {E : Type v} (G : Graph V E) [Finite E(G)] :
    G.KrennGuConjectureAt ↔ (G.Loopless → Finite V(G) → 4 < V(G).ncard → G.matchingIndex ≤ 2) :=
  Iff.rfl

/-- The Krenn--Gu conjecture: every finite loopless multigraph with strictly more than `4`
actual vertices has matching index at most `2`. -/
def KrennGuConjecture : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), G.Loopless → 4 < V(G).ncard → G.matchingIndex ≤ 2

/-- Definitional unfolding of `Graph.KrennGuConjecture`. -/
theorem krennGuConjecture_def :
    KrennGuConjecture ↔
      ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
        G.Loopless → 4 < V(G).ncard → G.matchingIndex ≤ 2 := Iff.rfl

private def mapEquiv {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}
    (G : Graph V E) (eV : V(G) ≃ V') (eE : E(G) ≃ E') : Graph V' E' where
  vertexSet := Set.univ; edgeSet := Set.univ
  IsLink e' x' y' := G.IsLink (eE.symm e').val (eV.symm x').val (eV.symm y').val
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := (h1.left_eq_or_eq h2).elim
    (fun h ↦ Or.inl (eV.symm.injective (Subtype.ext h)))
    (fun h ↦ Or.inr (eV.symm.injective (Subtype.ext h)))
  edge_mem_iff_exists_isLink e' := ⟨fun _ ↦ by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm e').property
    exact ⟨eV ⟨x, hxy.left_mem⟩, eV ⟨y, hxy.right_mem⟩, by simpa using hxy⟩, fun _ ↦ trivial⟩

private def isoMapEquiv {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}
    (G : Graph V E) (eV : V(G) ≃ V') (eE : E(G) ≃ E') : G.Iso (G.mapEquiv eV eE) where
  vertexEquiv := eV.trans (Equiv.Set.univ V').symm; edgeEquiv := eE.trans (Equiv.Set.univ E').symm
  map_isLink_iff e x y := by
    change G.IsLink (eE.symm (eE e)).val (eV.symm (eV x)).val (eV.symm (eV y)).val ↔
      G.IsLink e.val x.val y.val
    simp only [Equiv.symm_apply_apply]

private theorem mapEquiv_loopless_ncard {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}
    (G : Graph V E) [G.Loopless] (eV : V(G) ≃ V') (eE : E(G) ≃ E') :
    (G.mapEquiv eV eE).Loopless ∧ V(G.mapEquiv eV eE).ncard = V(G).ncard :=
  ⟨⟨fun e' x' hx' ↦ G.not_isLoopAt (eE.symm e').val (eV.symm x').val hx'⟩, by
    rw [show V(G.mapEquiv eV eE).ncard = Nat.card V' from Set.ncard_univ _,
      ← Nat.card_congr eV, ← Set.ncard_univ, Set.ncard_coe]⟩

/-- `Graph.KrennGuConjecture` on finite `Fin n` graphs is equivalent to
`Graph.KrennGuConjectureAt` across all multigraphs in arbitrary universes `Type u`, `Type v`. -/
theorem krennGuConjecture_iff_forall :
    KrennGuConjecture ↔
      ∀ {V : Type u} {E : Type v} (G : Graph V E) [Finite E(G)], G.KrennGuConjectureAt := by
  refine ⟨fun hKG V E G _ hloop hfinV hcard ↦ ?_, fun hforall n m G hloop hcard ↦ ?_⟩
  · let eV : V(G) ≃ Fin (Nat.card V(G)) := Finite.equivFinOfCardEq rfl
    let eE : E(G) ≃ Fin (Nat.card E(G)) := Finite.equivFinOfCardEq rfl
    have ⟨hl, hnc⟩ := G.mapEquiv_loopless_ncard eV eE
    simpa only [(G.isoMapEquiv eV eE).matchingIndex_eq] using
      hKG _ _ (G.mapEquiv eV eE) hl (by rwa [hnc])
  · let eV : V(G) ≃ ULift.{u} V(G) := Equiv.ulift.symm
    let eE : E(G) ≃ ULift.{v} E(G) := Equiv.ulift.symm
    have ⟨hl, hnc⟩ := G.mapEquiv_loopless_ncard eV eE
    simpa only [(G.isoMapEquiv eV eE).matchingIndex_eq] using
      hforall (G.mapEquiv eV eE) hl Subtype.finite (by rwa [hnc])

end KrennGu

/-! ### 3. Structural Witnesses -/

section Witnesses

variable {V : Type u} {E : Type v}

private theorem isMatching_union_of_disjoint_support {G : Graph V E} {A B : Set E(G)}
    (hA : G.IsMatching A) (hB : G.IsMatching B)
    (hdisj : Disjoint (G.matchingSupport A) (G.matchingSupport B)) : G.IsMatching (A ∪ B) := by
  rw [isMatching_def] at hA hB ⊢
  refine ⟨fun e he x hx ↦ he.elim (fun h ↦ hA.1 e h x hx) (fun h ↦ hB.1 e h x hx),
    fun e he f hf hef x ⟨hex, hfx⟩ ↦ ?_⟩
  rcases he with he | he <;> rcases hf with hf | hf
  exacts [hA.2 e he f hf hef x ⟨hex, hfx⟩,
    hdisj.notMem_of_mem_left (mem_matchingSupport.2 ⟨_, he, hex⟩)
      (mem_matchingSupport.2 ⟨_, hf, hfx⟩),
    hdisj.notMem_of_mem_right (mem_matchingSupport.2 ⟨_, he, hex⟩)
      (mem_matchingSupport.2 ⟨_, hf, hfx⟩),
    hB.2 e he f hf hef x ⟨hex, hfx⟩]

/-- Every multigraph admitting a perfect matching has matching index at least `1`. -/
theorem one_le_matchingIndex_of_exists_perfectMatching (G : Graph V E) [Finite E(G)]
    (hpm : ∃ M : Set E(G), G.IsPerfectMatching M) :
    1 ≤ G.matchingIndex :=
  let ⟨_, _, hghz, hdim⟩ := G.exists_isGhzGraph_of_exists_perfectMatching hpm
  hdim.trans (G.ghzDimension_le_matchingIndex hghz)

/-- The banana multigraph $K_2^{(t)}$ with `t` parallel edges between two distinct vertices has
matching index equal to `t`. -/
theorem matchingIndex_banana_eq (t : ℕ) :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin t))).matchingIndex = t := by
  let B := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin t))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h0V : (0 : Fin 2) ∈ V(B) := by simp [B]
  have hB_inc (e : E(B)) (v : V(B)) : B.Inc e.val v.val :=
    (by simpa [B] using v.property : v.val = 0 ∨ v.val = 1).elim
      (fun hv ↦ ⟨1, by simp [B, hv]⟩) (fun hv ↦ ⟨0, by simp [B, hv]⟩)
  have hpm_iff (M : Set E(B)) : B.IsPerfectMatching M ↔ ∃ e : E(B), M = {e} :=
    ⟨fun hM ↦ let ⟨e, heM, _⟩ := (isPerfectMatching_def.1 hM).2 ⟨0, h0V⟩
      ⟨e, Set.eq_singleton_iff_unique_mem.2 ⟨heM, fun f hfM ↦
        (isPerfectMatching_def.1 hM).1.eq_of_inc hfM heM (hB_inc f ⟨0, h0V⟩)
          (hB_inc e ⟨0, h0V⟩)⟩⟩,
    fun ⟨e, he⟩ ↦ he ▸ isPerfectMatching_def.2 ⟨isMatching_def.2
      ⟨fun _ _ x hx ↦ h01 (by simp only [B, banana_isLoopAt] at hx; exact hx.2.2),
       fun _ hf _ hg hfg _ _ ↦ hfg (hf.trans hg.symm)⟩, fun v ↦ ⟨e, rfl, hB_inc e v⟩⟩⟩
  have hcol_of {c : Fin t → ℕ} {vc : V(B) → ℕ} {M : Set E(B)}
      (hM : M ∈ B.matchingsOfColoring c vc) : ∃ e : E(B), M = {e} ∧ c e.val = vc ⟨0, h0V⟩ := by
    obtain ⟨e, rfl⟩ := (hpm_iff M).1 hM.1
    obtain ⟨f, hf, _, hfc⟩ := hM.2 ⟨0, h0V⟩; exact ⟨e, rfl, Set.mem_singleton_iff.1 hf ▸ hfc⟩
  apply le_antisymm
  · obtain ⟨c, _, _, hc⟩ := B.exists_isGhzGraph_ghzDimension_eq_matchingIndex
    rw [← hc, B.ghzDimension_eq_ncard_colors c ⟨0, h0V⟩]
    have hsub : {k : ℕ | (B.matchingsOfColoring c (fun _ ↦ k)).Nonempty} ⊆
        Set.range (fun e : E(B) ↦ c e.val) := fun k ⟨_, hM⟩ ↦
      let ⟨e, _, hec⟩ := hcol_of hM; ⟨e, hec⟩
    refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [B, Set.ncard_univ])
  · let c : Fin t → ℕ := Fin.val; let w : Fin t → ℂ := fun _ ↦ 1
    have hmc (k : Fin t) : B.matchingsOfColoring c (fun _ ↦ k.val) = {{⟨k, trivial⟩}} :=
      Set.ext fun M ↦ ⟨fun hM ↦ let ⟨_, heq, hec⟩ := hcol_of hM
        heq ▸ congrArg singleton (Subtype.ext (Fin.ext hec)),
        fun h ↦ h ▸ ⟨(hpm_iff {⟨k, trivial⟩}).2 ⟨⟨k, trivial⟩, rfl⟩,
          fun v ↦ ⟨⟨k, trivial⟩, rfl, hB_inc _ v, rfl⟩⟩⟩
    have hghz : B.IsGhzGraph c w := ⟨fun _ _ ↦ one_ne_zero, fun vc ⟨M, hM⟩ hmono ↦ by
        obtain ⟨k, rfl⟩ := (isMonochromaticColoring_iff_exists_const vc).1 hmono
        obtain ⟨e, _, hec⟩ := hcol_of hM
        rw [← hec, B.coloringWeight_eq_single c w (hmc e.val), matchingWeight_def]; simp [w],
      fun vc hnon ↦ by
        rw [B.coloringWeight_eq_zero_of_empty]
        refine Set.eq_empty_of_forall_notMem fun M ⟨hpm, hcov⟩ ↦ hnon fun u v ↦ ?_
        obtain ⟨e, rfl⟩ := (hpm_iff M).1 hpm
        obtain ⟨f, hf, _, hfu⟩ := hcov u; obtain ⟨g, hg, _, hgv⟩ := hcov v
        exact (Set.mem_singleton_iff.1 hf ▸ hfu).symm.trans (Set.mem_singleton_iff.1 hg ▸ hgv)⟩
    have hle := Set.ncard_le_ncard (s := Set.range (Fin.val : Fin t → ℕ))
      (t := {k : ℕ | (B.matchingsOfColoring c (fun _ ↦ k)).Nonempty})
      (by rintro _ ⟨k, rfl⟩; rw [Set.mem_ofPred_eq, hmc k]; exact Set.singleton_nonempty _)
      ((B.finite_feasibleMonochromaticColorings c).image (fun vc ↦ vc ⟨0, h0V⟩) |>.subset
        fun k hk ↦ ⟨fun _ ↦ k, ⟨hk, isMonochromaticColoring_const _ k⟩, rfl⟩)
    rw [Set.ncard_range_of_injective Fin.val_injective, Nat.card_fin,
      ← B.ghzDimension_eq_ncard_colors c ⟨0, h0V⟩] at hle
    exact hle.trans (B.ghzDimension_le_matchingIndex hghz)

private theorem matchingWeight_union_of_disjoint {G : Graph V E} [Finite E(G)] (w : E → ℂ)
    {A B : Set E(G)} (hAB : Disjoint A B) :
    G.matchingWeight w (A ∪ B) = G.matchingWeight w A * G.matchingWeight w B := by
  classical
  rw [matchingWeight_def, matchingWeight_def, matchingWeight_def,
    show (Set.toFinite (A ∪ B)).toFinset = (Set.toFinite A).toFinset ∪ (Set.toFinite B).toFinset
      by ext; simp, Finset.prod_union (Finset.disjoint_left.2 fun _ ha hb ↦
      hAB.notMem_of_mem_left ((Set.Finite.mem_toFinset _).1 ha)
        ((Set.Finite.mem_toFinset _).1 hb))]

/-- Every nonempty disconnected multigraph with finitely many edges has matching index at most
`1`. -/
theorem matchingIndex_le_one_of_not_connected (G : Graph V E) [Finite E(G)]
    (hV : V(G).Nonempty) (hdisc : ¬ G.Connected) :
    G.matchingIndex ≤ 1 := by
  classical
  by_contra hgt; rw [G.connected_iff_forall_closed hV] at hdisc; push Not at hdisc
  obtain ⟨H, hH, ⟨v₁_val, hv₁⟩, hH_ne_G⟩ := hdisc
  obtain ⟨v₂_val, hv₂G, hv₂H⟩ : ∃ v₂ ∈ V(G), v₂ ∉ V(H) := by_contra fun h ↦ by
    push Not at h
    exact hH_ne_G
      (hH.isInducedSubgraph.ext_of_vertexSet (Set.Subset.antisymm hH.le.vertexSet_mono h))
  let v₁ : V(G) := ⟨v₁_val, hH.le.vertexSet_mono hv₁⟩; let v₂ : V(G) := ⟨v₂_val, hv₂G⟩
  obtain ⟨c, w, hghz, hc⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  obtain ⟨vc₁, vc₂, hvc1, hvc2, h12⟩ := (Set.one_lt_ncard_iff
    (G.finite_feasibleMonochromaticColorings c)).1 (by rw [← ghzDimension_def, hc]; omega)
  obtain ⟨k₁, rfl⟩ := (isMonochromaticColoring_iff_exists_const vc₁).1 hvc1.2
  obtain ⟨k₂, rfl⟩ := (isMonochromaticColoring_iff_exists_const vc₂).1 hvc2.2
  have hk12 : k₁ ≠ k₂ := fun h ↦ h12 (h ▸ rfl)
  let pmH (k : ℕ) : Set (Set E(G)) := {A | (∀ e ∈ A, e.val ∈ E(H)) ∧ G.IsMatching A ∧
    ∀ x ∈ V(H), ∃ e ∈ A, G.Inc e.val x ∧ c e.val = k}
  let pmC (k : ℕ) : Set (Set E(G)) := {B | (∀ e ∈ B, e.val ∉ E(H)) ∧ G.IsMatching B ∧
    ∀ x ∈ V(G), x ∉ V(H) → ∃ e ∈ B, G.Inc e.val x ∧ c e.val = k}
  let sumH (k : ℕ) : ℂ := ∑ A ∈ (Set.toFinite (pmH k)).toFinset, G.matchingWeight w A
  let sumC (k : ℕ) : ℂ := ∑ B ∈ (Set.toFinite (pmC k)).toFinset, G.matchingWeight w B
  have hedge_H {e : E(G)} {x : V} (heH : e.val ∈ E(H)) : G.Inc e.val x → x ∈ V(H) :=
    fun ⟨_, hl⟩ ↦ ((hH.le.isLink_iff heH).2 hl).left_mem
  have hsplit (a b : ℕ) :
      G.coloringWeight c w (fun v ↦ if v.val ∈ V(H) then a else b) = sumH a * sumC b := by
    let vc : V(G) → ℕ := fun v ↦ if v.val ∈ V(H) then a else b
    rw [Finset.sum_mul_sum, ← Finset.sum_product', coloringWeight_def]; symm
    refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨A, B⟩ hp; obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
      obtain ⟨hAe, hAm, hAc⟩ := (Set.Finite.mem_toFinset _).1 hA
      obtain ⟨hBe, hBm, hBc⟩ := (Set.Finite.mem_toFinset _).1 hB
      rw [Set.Finite.mem_toFinset, mem_matchingsOfColoring_iff, isPerfectMatching_def]
      have hcov (v : V(G)) : ∃ e ∈ A ∪ B, G.Inc e.val v.val ∧ c e.val = vc v := by
        by_cases hv : v.val ∈ V(H)
        · obtain ⟨e, heA, hev, hec⟩ := hAc v.val hv; exact ⟨e, Or.inl heA, hev, by simpa [vc, hv]⟩
        · obtain ⟨e, heB, hev, hec⟩ := hBc v.val v.property hv
          exact ⟨e, Or.inr heB, hev, by simpa [vc, hv]⟩
      refine ⟨⟨isMatching_union_of_disjoint_support hAm hBm (Set.disjoint_left.2 fun x hxA hxB ↦
        let ⟨_, heA, hex⟩ := mem_matchingSupport.1 hxA
        let ⟨_, hfB, hfx⟩ := mem_matchingSupport.1 hxB
        hBe _ hfB (hH.closed hfx (hedge_H (hAe _ heA) hex))),
        fun v ↦ let ⟨e, he, hev, _⟩ := hcov v; ⟨e, he, hev⟩⟩, hcov⟩
    · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
      have hpart {A B : Set E(G)} (hA : ∀ e ∈ A, e.val ∈ E(H)) (hB : ∀ e ∈ B, e.val ∉ E(H)) :
          {e ∈ A ∪ B | e.val ∈ E(H)} = A ∧ {e ∈ A ∪ B | e.val ∉ E(H)} = B :=
        ⟨Set.ext fun e ↦ ⟨fun ⟨h, he⟩ ↦ h.elim id fun hb ↦ absurd he (hB e hb),
            fun h ↦ ⟨Or.inl h, hA e h⟩⟩,
         Set.ext fun e ↦ ⟨fun ⟨h, he⟩ ↦ h.elim (fun ha ↦ absurd (hA e ha) he) id,
            fun h ↦ ⟨Or.inr h, hB e h⟩⟩⟩
      obtain ⟨hA1, hB1⟩ := Finset.mem_product.1 hp₁; obtain ⟨hA2, hB2⟩ := Finset.mem_product.1 hp₂
      have p1 := hpart ((Set.Finite.mem_toFinset _).1 hA1).1 ((Set.Finite.mem_toFinset _).1 hB1).1
      have p2 := hpart ((Set.Finite.mem_toFinset _).1 hA2).1 ((Set.Finite.mem_toFinset _).1 hB2).1
      exact Prod.ext (p1.1.symm.trans (heq ▸ p2.1)) (p1.2.symm.trans (heq ▸ p2.2))
    · intro M hM; obtain ⟨hpm, hcov⟩ :=
        (G.mem_matchingsOfColoring_iff _ _ _).1 ((Set.Finite.mem_toFinset _).1 hM)
      refine ⟨({e ∈ M | e.val ∈ E(H)}, {e ∈ M | e.val ∉ E(H)}),
        Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2
          ⟨fun _ he ↦ he.2, (isPerfectMatching_def.1 hpm).1.mono fun _ h ↦ h.1, fun x hxH ↦
            let ⟨e, heM, hex, hec⟩ := hcov ⟨x, hH.le.vertexSet_mono hxH⟩
            ⟨e, ⟨heM, hH.closed hex hxH⟩, hex, by simpa [vc, hxH] using hec⟩⟩,
          (Set.Finite.mem_toFinset _).2 ⟨fun _ he ↦ he.2, (isPerfectMatching_def.1 hpm).1.mono
            fun _ h ↦ h.1, fun x hxG hxH ↦ let ⟨e, heM, hex, hec⟩ := hcov ⟨x, hxG⟩
            ⟨e, ⟨heM, fun heH ↦ hxH (hedge_H heH hex)⟩, hex, by simpa [vc, hxH] using hec⟩⟩⟩,
        Set.ext fun e ↦ ⟨fun h ↦ h.elim And.left And.left, fun heM ↦ by
          by_cases heH : e.val ∈ E(H) <;> [exact Or.inl ⟨heM, heH⟩; exact Or.inr ⟨heM, heH⟩]⟩⟩
    · rintro ⟨A, B⟩ hp; refine (G.matchingWeight_union_of_disjoint w (Set.disjoint_left.2
        fun e heA heB ↦ ((Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 hp).2).1 e heB
          (((Set.Finite.mem_toFinset _).1 (Finset.mem_product.1 hp).1).1 e heA))).symm
  have hconst_eq (k : ℕ) : sumH k * sumC k = G.coloringWeight c w (fun _ ↦ k) := by
    rw [← hsplit k k]; congr 1; ext v; split_ifs <;> rfl
  have h1 := (hconst_eq k₁).trans
    (hghz.monochromatic_weight_eq_one hvc1.1 (isMonochromaticColoring_const _ k₁))
  have h2 := (hconst_eq k₂).trans
    (hghz.monochromatic_weight_eq_one hvc2.1 (isMonochromaticColoring_const _ k₂))
  have h12 : sumH k₁ * sumC k₂ = 0 := by
    rw [← hsplit k₁ k₂]
    exact hghz.nonmonochromatic_weight_eq_zero fun hmono ↦ hk12 <| by
      have heq := hmono v₁ v₂; simp only [v₁, v₂, hv₁, ↓reduceIte, hv₂H] at heq; exact heq
  rcases mul_eq_zero.1 h12 with hp | hq
  exacts [one_ne_zero (by rw [hp, zero_mul] at h1; exact h1.symm),
    one_ne_zero (by rw [hq, mul_zero] at h2; exact h2.symm)]

/-- A nonempty disconnected multigraph with finitely many edges has matching index `1` iff it
admits a perfect matching. -/
theorem matchingIndex_eq_one_iff_exists_perfectMatching_of_not_connected (G : Graph V E)
    [Finite E(G)] (hV : V(G).Nonempty) (hdisc : ¬ G.Connected) :
    G.matchingIndex = 1 ↔ ∃ M : Set E(G), G.IsPerfectMatching M :=
  ⟨fun h1 ↦ by by_contra hno; rw [G.matchingIndex_eq_zero_of_no_perfectMatching hno] at h1; omega,
    fun hpm ↦ le_antisymm (G.matchingIndex_le_one_of_not_connected hV hdisc)
      (G.one_le_matchingIndex_of_exists_perfectMatching hpm)⟩

end Witnesses

end Graph

/-! ### 4. Simple-Graph Bridge -/

namespace SimpleGraph

/-- The matching index of a finite simple graph, defined via `Graph.ofSimpleGraph`. -/
noncomputable def matchingIndex {V : Type u} (G : SimpleGraph V) [Finite V] : ℕ :=
  (Graph.ofSimpleGraph G).matchingIndex

/-- Definitional unfolding of `SimpleGraph.matchingIndex`. -/
theorem matchingIndex_def {V : Type u} (G : SimpleGraph V) [Finite V] :
    G.matchingIndex = (Graph.ofSimpleGraph G).matchingIndex := by rfl

/-- Isomorphic finite simple graphs have the same matching index. -/
theorem Iso.matchingIndex_eq {V : Type u} {V' : Type u'} {G : SimpleGraph V}
    {H : SimpleGraph V'} [Finite V] [Finite V'] (φ : G ≃g H) :
    G.matchingIndex = H.matchingIndex :=
  Graph.Iso.matchingIndex_eq
    { vertexEquiv := ⟨fun x ↦ ⟨φ x.val, by simp⟩, fun y ↦ ⟨φ.symm y.val, by simp⟩,
        fun _ ↦ Subtype.ext (φ.symm_apply_apply _), fun _ ↦ Subtype.ext (φ.apply_symm_apply _)⟩
      edgeEquiv := (Graph.ofSimpleGraphEdgeSetEquiv G).trans
        (φ.mapEdgeSet.trans (Graph.ofSimpleGraphEdgeSetEquiv H).symm)
      map_isLink_iff := fun e x y ↦ by
        simp only [Equiv.trans_apply, Graph.ofSimpleGraph_isLink, Equiv.coe_fn_mk]
        have hval : ((Graph.ofSimpleGraphEdgeSetEquiv H).symm
            (φ.mapEdgeSet (Graph.ofSimpleGraphEdgeSetEquiv G e))).val = Sym2.map φ e.val := by
          rw [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply]
          simp [Graph.coe_ofSimpleGraphEdgeSetEquiv_apply, SimpleGraph.Iso.mapEdgeSet_apply,
            SimpleGraph.Hom.mapEdgeSet]
        rw [hval, show s(φ x.val, φ y.val) = Sym2.map φ s(x.val, y.val) from rfl,
          (Sym2.map.injective φ.injective).eq_iff]
        exact ⟨fun h ↦ ⟨h.1, e.property⟩, fun h ↦ ⟨h.1,
          hval ▸ ((Graph.ofSimpleGraphEdgeSetEquiv H).symm
          (φ.mapEdgeSet (Graph.ofSimpleGraphEdgeSetEquiv G e))).property⟩⟩ }

/-- The Krenn--Gu conjecture specialized to a finite simple graph `G`: if `G` has strictly more
than `4` vertices, then `G.matchingIndex ≤ 2`. -/
def KrennGuConjectureAt {V : Type u} (G : SimpleGraph V) [Finite V] : Prop :=
  4 < Nat.card V → G.matchingIndex ≤ 2

/-- Definitional unfolding of `SimpleGraph.KrennGuConjectureAt`. -/
theorem krennGuConjectureAt_def {V : Type u} (G : SimpleGraph V) [Finite V] :
    G.KrennGuConjectureAt ↔ (4 < Nat.card V → G.matchingIndex ≤ 2) := Iff.rfl

/-- `SimpleGraph.KrennGuConjectureAt` is equivalent to `Graph.KrennGuConjectureAt` on
`Graph.ofSimpleGraph G`. -/
theorem krennGuConjectureAt_iff_ofSimpleGraph {V : Type u} (G : SimpleGraph V) [Finite V] :
    G.KrennGuConjectureAt ↔ (Graph.ofSimpleGraph G).KrennGuConjectureAt := by
  have hcard : (Graph.ofSimpleGraph G).vertexSet.ncard = Nat.card V := by
    simp only [Graph.vertexSet_ofSimpleGraph, Set.ncard_univ]
  rw [krennGuConjectureAt_def, Graph.krennGuConjectureAt_def, matchingIndex_def, hcard]
  exact ⟨fun h _ _ hlt ↦ h hlt, fun h hlt ↦ h inferInstance Subtype.finite hlt⟩

end SimpleGraph
