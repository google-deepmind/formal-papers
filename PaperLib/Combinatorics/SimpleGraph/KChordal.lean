module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation

import Mathlib.Combinatorics.SimpleGraph.Trails
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $k$-Chordal Graphs, Connected-Quotient Preservation, and Transitively Closed Reduction

This module develops the general theory of $k$-chordal simple graphs
(`PaperLib.SimpleGraph.IsKChordal`), proving their exact equivalence with chordal graphs at
`k = 3`, closure under induced embeddings, connected-quotient preservation (`IsConnectedSetoid`),
SCC condensation preservation on chordal digraphs, and odd-to-even reduction on transitively closed
oriented digraphs (`IsKChordal D.toSimpleGraphInclusive (2 * k + 1) ↔
IsKChordal D.toSimpleGraphInclusive (2 * k)` for `2 ≤ k`), building on
`PaperLib.Combinatorics.SimpleGraph.Chordal.Defs`, `SmallInducedCycle`, `TransitiveOrientation`,
and `GraphMinor.Contraction`:

1. **`k`-chordality (`PaperLib.SimpleGraph.IsKChordal`) and chordal equivalence**:
   a simple graph `G` is `$k$-chordal` (`IsKChordal G k`) if no simple cycle of length strictly
   greater than `k` is chordless; `isKChordal_three_iff_isChordal`,
   `isKChordal_iff_forall_isEmpty_cycleGraph_embedding`, monotonicity in `k`, closure under
   `Embedding`, `induce`, `Iso`, and disjoint sums `G ⊕g H`, plus edgeless/complete/acyclic
   specializations.
2. **Preservation under connected-partition quotients and SCC condensation**:
   if `IsKChordal G k` with `3 ≤ k` and `s` is any $G$-connected equivalence relation
   (`G.IsConnectedSetoid s`), then `IsKChordal (G.quotientGraph s) k`
   (`PaperLib.SimpleGraph.IsConnectedSetoid.isKChordal_quotientGraph`); specializing to `k = 3`
   gives `PaperLib.SimpleGraph.IsConnectedSetoid.isChordal_quotientGraph`, and applying this to the
   strongly connected component partition `toSCC` yields
   `PaperLib.Digraph.isChordal_condensation_of_isChordal` and
   `PaperLib.Digraph.isKChordal_condensation_of_isKChordal` for any digraph whose inclusive
   underlying simple graph is `$k$-chordal`.
3. **Odd-to-even reduction on transitively closed digraphs**:
   if `D` is oriented and transitive (`D.IsOriented`, `D.IsTransitive`) and `2 ≤ k`, then any
   induced cycle of length `2 * k + 1` in `D.toSimpleGraphInclusive` is ruled out by $P_3$-forcing
   around an odd cycle (`IsTransitiveOrientationOf.adj_iff_of_p3`), establishing
   `PaperLib.Digraph.IsTransitive.isKChordal_odd_iff_even` and
   `PaperLib.Digraph.IsTransitive.isKChordal_five_iff_four`.
4. **Cycle witnesses**:
   exact cycle classification `PaperLib.SimpleGraph.isKChordal_cycleGraph_iff` separating `C₄`,
   `C₅`, and `C₆`.

## Main declarations

- `PaperLib.SimpleGraph.IsKChordal`, `PaperLib.SimpleGraph.isKChordal_three_iff_isChordal`,
  `PaperLib.SimpleGraph.isKChordal_iff_forall_isEmpty_cycleGraph_embedding`,
  `PaperLib.SimpleGraph.IsKChordal.mono`, `PaperLib.SimpleGraph.Embedding.isKChordal`,
  `PaperLib.SimpleGraph.IsKChordal.induce`, `PaperLib.SimpleGraph.Iso.isKChordal_iff`,
  `PaperLib.SimpleGraph.IsKChordal.sum`
- `PaperLib.SimpleGraph.IsConnectedSetoid.isKChordal_quotientGraph`,
  `PaperLib.SimpleGraph.IsConnectedSetoid.isChordal_quotientGraph`,
  `PaperLib.Digraph.isKChordal_condensation_of_isKChordal`,
  `PaperLib.Digraph.isChordal_condensation_of_isChordal`
- `PaperLib.Digraph.IsTransitive.not_hasInducedCycle_odd_of_isOriented`,
  `PaperLib.Digraph.IsTransitive.isKChordal_odd_iff_even`,
  `PaperLib.Digraph.IsTransitive.isKChordal_five_iff_four`
- `PaperLib.SimpleGraph.isKChordal_cycleGraph_iff`,
  `PaperLib.SimpleGraph.isKChordal_four_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isKChordal_four_cycleGraph_five`,
  `PaperLib.SimpleGraph.isKChordal_six_cycleGraph_six`,
  `PaperLib.SimpleGraph.not_isKChordal_five_cycleGraph_six`

## References

- G. A. Dirac, *On rigid circuit graphs*, Abh. Math. Sem. Univ. Hamburg **25** (1961), 71–76,
  doi:10.1007/bf02992776.
- G. Cornuéjols, S. Liu, and R. Ravi, *A Min-Max Relation on Dicuts and Dijoins in Weighted
  Chordal Digraphs*, J. Graph Theory (2026), doi:10.1002/jgt.70076.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DefinitionsAndHereditary

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is `$k$-chordal` if no simple cycle of length strictly greater than `k` in
`G` is chordless. At `k = 3`, this coincides with `SimpleGraph.IsChordal`. -/
def IsKChordal (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → k < c.length → ¬ c.IsChordless

/-- Logical characterization of `PaperLib.SimpleGraph.IsKChordal`. -/
@[grind =] theorem isKChordal_iff (G : SimpleGraph V) (k : ℕ) :
    IsKChordal G k ↔ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → k < c.length → ¬ c.IsChordless :=
  .rfl

/-- A simple graph is `3`-chordal if and only if it is chordal (`SimpleGraph.IsChordal`). -/
@[simp] theorem isKChordal_three_iff_isChordal {G : SimpleGraph V} :
    IsKChordal G 3 ↔ G.IsChordal := by
  simp only [isKChordal_iff, _root_.SimpleGraph.isChordal_iff]
  refine ⟨fun h u c hc hlen ↦ h hc (by omega), fun h u c hc hlen ↦ h hc (by omega)⟩

/-- `$k$-chordality` is monotone upward in `k`. -/
theorem IsKChordal.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : IsKChordal G k₁) : IsKChordal G k₂ :=
  fun _ _ hc hlen ↦ h hc (lt_of_le_of_lt hle hlen)

/-- Every chordal simple graph is `$k$-chordal` for every `k ≥ 3`. -/
theorem IsChordal.isKChordal {G : SimpleGraph V} (h : G.IsChordal) {k : ℕ} (hk : 3 ≤ k) :
    IsKChordal G k :=
  (isKChordal_three_iff_isChordal.mpr h).mono hk

/-- Every acyclic simple graph is `$k$-chordal` for every `k : ℕ`. -/
theorem IsAcyclic.isKChordal {G : SimpleGraph V} (hG : G.IsAcyclic) (k : ℕ) :
    IsKChordal G k := fun _ _ hc _ _ ↦ hG _ hc

/-- The edgeless simple graph `⊥` is `$k$-chordal` for every `k : ℕ`. -/
@[simp] theorem isKChordal_bot (k : ℕ) : IsKChordal (⊥ : SimpleGraph V) k :=
  IsAcyclic.isKChordal isAcyclic_bot k

/-- The complete simple graph `⊤` is `$k$-chordal` for every `k ≥ 3`. -/
@[simp] theorem isKChordal_top {k : ℕ} (hk : 3 ≤ k) : IsKChordal (⊤ : SimpleGraph V) k :=
  IsChordal.isKChordal isChordal_top hk

/-- Pulling back along an induced graph embedding preserves `$k$-chordality`. -/
theorem Embedding.isKChordal {k : ℕ} (f : G ↪g H) (hH : IsKChordal H k) : IsKChordal G k := by
  intro u c hc hlen hcl
  exact hH (hc.map f.injective) (by simpa using hlen) (hcl.map f)

/-- Every induced subgraph of a `$k$-chordal` graph is `$k$-chordal`. -/
theorem IsKChordal.induce {k : ℕ} (hG : IsKChordal G k) (S : Set V) :
    IsKChordal (G.induce S) k :=
  Embedding.isKChordal (Embedding.induce S) hG

/-- Graph isomorphisms preserve and reflect `$k$-chordality`. -/
theorem Iso.isKChordal_iff {k : ℕ} (e : G ≃g H) : IsKChordal G k ↔ IsKChordal H k :=
  ⟨Embedding.isKChordal e.symm.toEmbedding, Embedding.isKChordal e.toEmbedding⟩

private def embeddingCycleGraphOfIsChordless' {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) : cycleGraph c.length ↪g G :=
  have hinj : Function.Injective (fun i : Fin c.length ↦ c.getVert i.val) :=
    fun i j hij ↦ Fin.ext (hc.getVert_injOn' i.isLt j.isLt hij)
  have hmap : ∀ i j : Fin c.length,
      G.Adj (c.getVert i.val) (c.getVert j.val) ↔ (cycleGraph c.length).Adj i j := by
    intro i j
    have hlen := hc.three_le_length
    have hi := i.isLt
    have hj := j.isLt
    have h0 : c.getVert 0 = c.getVert c.length := by simp
    rw [TauCeti.cycleGraph_adj_iff_val (by omega)]
    refine ⟨fun hadj ↦ ?_, fun hcg ↦ ?_⟩
    · obtain ⟨k, hk, hkij⟩ := c.mk_mem_edges_iff_exists.mp
        (hcl.mem_edges (c.getVert_mem_support _) (c.getVert_mem_support _) hadj)
      obtain ⟨l, hl, hkl, hl'⟩ : ∃ l < c.length,
          c.getVert (k + 1) = c.getVert l ∧ (l = k + 1 ∨ l = 0 ∧ k + 1 = c.length) := by
        rcases Nat.lt_or_ge (k + 1) c.length with h1 | h1
        · exact ⟨k + 1, h1, rfl, .inl rfl⟩
        · exact ⟨0, by omega, by rw [h0, show k + 1 = c.length by omega], .inr ⟨rfl, by omega⟩⟩
      rw [hkl, Sym2.eq_iff] at hkij
      have : k = i ∧ l = j ∨ k = j ∧ l = i :=
        hkij.imp (fun h ↦ ⟨hc.getVert_injOn' hk hi h.1, hc.getVert_injOn' hl hj h.2⟩)
          (fun h ↦ ⟨hc.getVert_injOn' hk hj h.1, hc.getVert_injOn' hl hi h.2⟩)
      omega
    · rcases hcg with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h]; exact c.adj_getVert_succ (by omega)
      · rw [h]; exact (c.adj_getVert_succ (by omega)).symm
      · simpa [h1, h2] using (c.adj_getVert_succ (i := j.val) (by omega)).symm
      · simpa [h1, h2] using c.adj_getVert_succ (i := i.val) (by omega)
  ⟨⟨fun i ↦ c.getVert i.val, hinj⟩, hmap _ _⟩

/-- A simple graph `G` is `$k$-chordal` if and only if it has no induced `cycleGraph m` for any
`m > k` (with `3 ≤ m`). -/
theorem isKChordal_iff_forall_isEmpty_cycleGraph_embedding {G : SimpleGraph V} {k : ℕ} :
    IsKChordal G k ↔ ∀ m : ℕ, k < m → 3 ≤ m → IsEmpty (cycleGraph m ↪g G) := by
  refine ⟨fun hG m hkm hm3 ↦ ⟨fun f ↦ ?_⟩, fun h u c hc hlen hcl ↦ ?_⟩
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
    have hc : ((cycleGraph.cycle d).map f.toHom).IsCycle :=
      cycleGraph.isCycle_cycle.map f.injective
    have hlen : k < ((cycleGraph.cycle d).map f.toHom).length := by simpa using hkm
    exact hG hc hlen (cycleGraph.isEulerian_cycle.isChordless.map f)
  · exact (h c.length hlen hc.three_le_length).false (embeddingCycleGraphOfIsChordless' hc hcl)

/-- Equivalent formulation using `SimpleGraph.HasInducedCycle`: `IsKChordal G k` iff no `m > k`
with `m ≥ 3` satisfies `G.HasInducedCycle m`. -/
theorem isKChordal_iff_forall_not_hasInducedCycle {G : SimpleGraph V} {k : ℕ} :
    IsKChordal G k ↔ ∀ m : ℕ, k < m → 3 ≤ m → ¬ G.HasInducedCycle m := by
  simp only [isKChordal_iff_forall_isEmpty_cycleGraph_embedding, hasInducedCycle_iff,
    not_nonempty_iff]

/-- Every induced cycle of length `m` in a graph with `3 ≤ m` certifies `¬ IsKChordal G k` for
`k < m`. -/
theorem HasInducedCycle.not_isKChordal {G : SimpleGraph V} {m k : ℕ}
    (hcyc : G.HasInducedCycle m) (hm3 : 3 ≤ m) (hkm : k < m) : ¬ IsKChordal G k :=
  fun h ↦ (isKChordal_iff_forall_not_hasInducedCycle.mp h m hkm hm3) hcyc

private lemma mem_range_sumInl_of_mem_support' {u : V} :
    ∀ {x : V ⊕ W} (p : (G ⊕g H).Walk (.inl u) x) {z : V ⊕ W},
      z ∈ p.support → z ∈ Set.range (Embedding.sumInl : G ↪g G ⊕g H)
  | _, .nil, _, hz => by rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ⟨u, rfl⟩
  | _, .cons (v := .inl _) _ p, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨u, rfl⟩
    · exact mem_range_sumInl_of_mem_support' p hz'
  | _, .cons (v := .inr _) hadj _, _, _ => (not_adj_sum_inl_inr _ _ hadj).elim

private lemma not_isChordless_sum_inl' {k : ℕ} (hG : IsKChordal G k) {u : V}
    {c : (G ⊕g H).Walk (.inl u) (.inl u)} (hc : c.IsCycle) (hlen : k < c.length) :
    ¬ c.IsChordless := by
  intro hcl
  let S : Set (V ⊕ W) := Set.range (Embedding.sumInl : G ↪g G ⊕g H)
  have hsub : ∀ z ∈ c.support, z ∈ S := fun _ hz ↦ mem_range_sumInl_of_mem_support' c hz
  let cS := c.induce S hsub
  have hmap : cS.map (Embedding.induce S).toHom = c := Walk.map_induce c hsub
  have hc' : (cS.map (Embedding.induce S).toHom).IsCycle := by rwa [hmap]
  have hcS : cS.IsCycle := Walk.IsCycle.of_map hc'
  have hlenS : k < cS.length := by
    have h1 : (cS.map (Embedding.induce S).toHom).length = c.length := congrArg Walk.length hmap
    rw [Walk.length_map] at h1; omega
  have hcl' : (cS.map (Embedding.induce S).toHom).IsChordless := by rwa [hmap]
  have hclS : cS.IsChordless := Walk.isChordless_map_iff.mp hcl'
  have hS : IsKChordal ((G ⊕g H).induce S) k :=
    (Iso.isKChordal_iff Embedding.sumInl.isoInduceRange).1 hG
  exact hS hcS hlenS hclS

/-- The disjoint sum `G ⊕g H` of two `$k$-chordal` graphs is `$k$-chordal`. -/
theorem IsKChordal.sum {k : ℕ} (hG : IsKChordal G k) (hH : IsKChordal H k) :
    IsKChordal (G ⊕g H) k := by
  rintro (u | u) c hc hlen hcl
  · exact not_isChordless_sum_inl' hG hc hlen hcl
  · have hc' : (c.map Iso.sumComm.toHom).IsCycle := hc.map Iso.sumComm.injective
    have hlen' : k < (c.map Iso.sumComm.toHom).length := by simpa using hlen
    have hcl' : (c.map Iso.sumComm.toHom).IsChordless := hcl.map Iso.sumComm.toEmbedding
    exact not_isChordless_sum_inl' hH hc' hlen' hcl'

end DefinitionsAndHereditary

/-! ### 2. Preservation under Connected Quotients and SCC Condensation -/

section ConnectedQuotientPreservation

variable {V : Type*}

private lemma exists_walk_in_fiber_union {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) {a b : Quotient s} (hab : (G.quotientGraph s).Adj a b)
    (u v : V) (hu : Quotient.mk s u = a) (hv : Quotient.mk s v = b) :
    ∃ p : G.Walk u v, ∀ z ∈ p.support, Quotient.mk s z = a ∨ Quotient.mk s z = b := by
  obtain ⟨_, x, y, hxy, hx, hy⟩ := quotientGraph_adj_iff.mp hab
  have hux' : ∃ p₁ : G.Walk u x, ∀ z ∈ p₁.support, Quotient.mk s z = a := by
    have hsux : u ∈ {w | s.r w x} := Quotient.eq.mp (hu.trans hx.symm)
    have hsxx : x ∈ {w | s.r w x} := s.refl x
    obtain ⟨q⟩ := (hs x).preconnected ⟨u, hsux⟩ ⟨x, hsxx⟩
    refine ⟨q.map (Embedding.induce {w | s.r w x}).toHom, fun z hz ↦ ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp (Walk.support_map _ q ▸ hz)
    exact (Quotient.sound w.property).trans hx
  have hyy' : ∃ p₂ : G.Walk y v, ∀ z ∈ p₂.support, Quotient.mk s z = b := by
    have hsy : y ∈ {w | s.r w y} := s.refl y
    have hsv : v ∈ {w | s.r w y} := Quotient.eq.mp (hv.trans hy.symm)
    obtain ⟨q⟩ := (hs y).preconnected ⟨y, hsy⟩ ⟨v, hsv⟩
    refine ⟨q.map (Embedding.induce {w | s.r w y}).toHom, fun z hz ↦ ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp (Walk.support_map _ q ▸ hz)
    exact (Quotient.sound w.property).trans hy
  obtain ⟨p₁, hp₁⟩ := hux'
  obtain ⟨p₂, hp₂⟩ := hyy'
  refine ⟨p₁.append (.cons hxy p₂), fun z hz ↦ ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
  rcases hz with hz₁ | rfl | hz₂
  · exact .inl (hp₁ z hz₁)
  · exact .inl hx
  · exact .inr (hp₂ z hz₂)

private lemma fin_ofNat_succ (m r : ℕ) [NeZero m] :
    Fin.ofNat m (r + 1) = Fin.ofNat m r + 1 :=
  Fin.ext (by simp only [Fin.val_ofNat, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod,
    Nat.add_mod_mod])

private lemma fin_ofNat_val_eq (m : ℕ) [NeZero m] (i : Fin m) : Fin.ofNat m i.val = i :=
  Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_eq_of_lt i.isLt])

private lemma fin_add_ofNat {m : ℕ} [NeZero m] (i : Fin m) (k : ℕ) :
    i + Fin.ofNat m k = Fin.ofNat m (i.val + k) :=
  Fin.ext (by simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod])

private lemma fin_add_one_add_one {m : ℕ} [NeZero m] (i : Fin m) : (i + 1) + 1 = i + 2 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod])

private lemma fin_add_two_add_one {m : ℕ} [NeZero m] (i : Fin m) : (i + 2) + 1 = i + 3 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod])

private lemma fin_add_one_add_two {m : ℕ} [NeZero m] (i : Fin m) : (i + 1) + 2 = i + 3 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod])

private lemma fin_add_two_add_two {m : ℕ} [NeZero m] (i : Fin m) : (i + 2) + 2 = i + 4 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod])

private lemma fin_add_three_add_one {m : ℕ} [NeZero m] (i : Fin m) : (i + 3) + 1 = i + 4 := by
  rw [add_assoc]; congr 1
  exact Fin.ext (by
    simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_add_mod, Nat.add_mod_mod])

private lemma fin_ofNat_ne_of_lt {m a b : ℕ} [NeZero m] (hab : a < b) (hbm : b < a + m) :
    Fin.ofNat m a ≠ Fin.ofNat m b := by
  intro h
  have hv : a % m = b % m := by simpa only [Fin.val_ofNat] using congrArg Fin.val h
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  rcases lt_trichotomy (a / m) (b / m) with hlt | heq | hgt
  · have hmul : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · rw [heq, hv] at ha; omega
  · have hmul : m * (b / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega

private lemma fin_add_ne_self {m : ℕ} [NeZero m] {a : ℕ} (ha0 : 0 < a) (ham : a < m)
    (i : Fin m) : i + Fin.ofNat m a ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt ham] at hv
  have hi := i.isLt
  by_cases hlt : i.val + a < m
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hlt2 : i.val + a - m < m := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hv; omega

private structure QuotientCycleModel {V : Type*} (G : SimpleGraph V) (s : Setoid V)
    {m : ℕ} [NeZero m] (f : cycleGraph m ↪g G.quotientGraph s) where
  u : Fin m → V
  hu : ∀ i, Quotient.mk s (u i) = f i
  P : ∀ i : Fin m, G.Walk (u i) (u (i + 1))
  hP : ∀ i z, z ∈ (P i).support → Quotient.mk s z = f i ∨ Quotient.mk s z = f (i + 1)

private def QuotientCycleModel.totalLen {G : SimpleGraph V} {s : Setoid V}
    {m : ℕ} [NeZero m] {f : cycleGraph m ↪g G.quotientGraph s}
    (sc : QuotientCycleModel G s f) : ℕ :=
  ∑ i : Fin m, (sc.P i).length

private def QuotientCycleModel.walkUpTo {G : SimpleGraph V} {s : Setoid V}
    {m : ℕ} [NeZero m] {f : cycleGraph m ↪g G.quotientGraph s}
    (sc : QuotientCycleModel G s f) :
    ∀ r : ℕ, G.Walk (sc.u 0) (sc.u (Fin.ofNat m (r + 1)))
  | 0 => (sc.P 0).copy rfl (by
      congr 1; rw [zero_add]
      exact Fin.ext (by simp only [Fin.coe_ofNat_eq_mod, Fin.val_ofNat, zero_add]))
  | r + 1 =>
    (sc.walkUpTo r).append
      ((sc.P (Fin.ofNat m (r + 1))).copy rfl (by congr 1; exact (fin_ofNat_succ m (r + 1)).symm))

private lemma QuotientCycleModel.walkUpTo_length {G : SimpleGraph V} {s : Setoid V}
    {m : ℕ} [NeZero m] {f : cycleGraph m ↪g G.quotientGraph s}
    (sc : QuotientCycleModel G s f) :
    ∀ r : ℕ, (sc.walkUpTo r).length = ∑ t ∈ Finset.range (r + 1), (sc.P (Fin.ofNat m t)).length
  | 0 => by
    simp only [QuotientCycleModel.walkUpTo, Walk.length_copy, zero_add,
      Finset.range_one, Finset.sum_singleton, Fin.ofNat_zero]
  | r + 1 => by
    simp [QuotientCycleModel.walkUpTo, sc.walkUpTo_length r, Finset.sum_range_succ]

private lemma QuotientCycleModel.mem_walkUpTo_support {G : SimpleGraph V} {s : Setoid V}
    {m : ℕ} [NeZero m] {f : cycleGraph m ↪g G.quotientGraph s}
    (sc : QuotientCycleModel G s f) :
    ∀ {r : ℕ} {z : V}, z ∈ (sc.walkUpTo r).support →
      ∃ t ≤ r, z ∈ (sc.P (Fin.ofNat m t)).support
  | 0, z, hz => by
    simp only [QuotientCycleModel.walkUpTo, Walk.support_copy] at hz
    exact ⟨0, le_rfl, by rwa [Fin.ofNat_zero]⟩
  | r + 1, z, hz => by
    simp only [QuotientCycleModel.walkUpTo, Walk.mem_support_append_iff, Walk.support_copy] at hz
    rcases hz with hz₁ | hz₂
    · obtain ⟨t, htr, hzt⟩ := sc.mem_walkUpTo_support hz₁
      exact ⟨t, Nat.le_succ_of_le htr, hzt⟩
    · exact ⟨r + 1, le_rfl, hz₂⟩

private lemma QuotientCycleModel.edges_segment_subset_walkUpTo {G : SimpleGraph V} {s : Setoid V}
    {m : ℕ} [NeZero m] {f : cycleGraph m ↪g G.quotientGraph s}
    (sc : QuotientCycleModel G s f) :
    ∀ {r t : ℕ}, t ≤ r → ∀ e ∈ (sc.P (Fin.ofNat m t)).edges, e ∈ (sc.walkUpTo r).edges
  | 0, t, htr, e, he => by
    obtain rfl : t = 0 := Nat.le_zero.mp htr
    simp only [QuotientCycleModel.walkUpTo, Walk.edges_copy]
    rwa [Fin.ofNat_zero] at he
  | r + 1, t, htr, e, he => by
    simp only [QuotientCycleModel.walkUpTo, Walk.edges_append, Walk.edges_copy, List.mem_append]
    rcases Nat.of_le_succ htr with hle | rfl
    · exact .inl (sc.edges_segment_subset_walkUpTo hle e he)
    · exact .inr he

private lemma fin_add_one_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) : i + 1 ≠ i :=
  fin_add_ne_self (a := 1) (by omega) (by omega) i

private lemma fin_add_two_ne_self {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) : i + 2 ≠ i :=
  fin_add_ne_self (a := 2) (by omega) (by omega) i

private lemma fin_add_two_ne_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : Fin m) :
    i + 2 ≠ i + 1 := by
  intro h
  have h1 : (i + 1) + 1 = i + 1 := (fin_add_one_add_one i).trans h
  exact fin_add_one_ne_self hm (i + 1) h1

private lemma cycleGraph_not_adj_add_two {m : ℕ} [NeZero m] (hm : 4 ≤ m) (i : Fin m) :
    ¬ (cycleGraph m).Adj i (i + 2) := by
  intro hadj
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
  · exact fin_add_two_ne_add_one (by omega) i h1
  · have h3 : Fin.ofNat m (i.val + 3) = Fin.ofNat m i.val := by
      rw [← fin_add_ofNat, fin_ofNat_val_eq]
      exact (fin_add_two_add_one i).symm.trans h2.symm
    exact fin_ofNat_ne_of_lt (by omega) (by omega) h3.symm

private lemma cycleGraph_not_adj_add_three_of_five_le {m : ℕ} [NeZero m] (hm : 5 ≤ m) (i : Fin m) :
    ¬ (cycleGraph m).Adj i (i + 3) := by
  intro hadj
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
  · have h2' : (i + 1) + 2 = i + 1 := (fin_add_one_add_two i).trans h1
    exact fin_add_two_ne_self (by omega) (i + 1) h2'
  · have h4 : Fin.ofNat m (i.val + 4) = Fin.ofNat m i.val := by
      rw [← fin_add_ofNat, fin_ofNat_val_eq]
      exact (fin_add_three_add_one i).symm.trans h2.symm
    exact fin_ofNat_ne_of_lt (by omega) (by omega) h4.symm

private lemma walk_isPath_append_of_disjoint {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = v) : (p.append q).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, List.disjoint_left.mpr fun z hzp hzq ↦ ?_⟩
  have hzv : z = v := hdisj z hzp (List.mem_of_mem_tail hzq)
  cases q with
  | nil => simp at hzq
  | cons hadj q' =>
    simp only [Walk.support_cons, List.tail_cons] at hzq
    exact ((Walk.cons_isPath_iff hadj q').mp hq).2 (hzv ▸ hzq)

private lemma walk_start_notMem_tail_support {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons hadj p' =>
    simp only [Walk.support_cons, List.tail_cons]
    exact ((Walk.cons_isPath_iff hadj p').mp hp).2

/-- **Quotient preservation of `$k$-chordality`**: for any `3 ≤ k`, contracting any `G`-connected
equivalence relation `s` preserves `$k$-chordality`. -/
theorem IsConnectedSetoid.isKChordal_quotientGraph {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) {k : ℕ} (hk : 3 ≤ k) (hG : IsKChordal G k) :
    IsKChordal (G.quotientGraph s) k := by
  classical
  rw [isKChordal_iff_forall_not_hasInducedCycle]
  intro m hkm hm3 ⟨f⟩
  have hm4 : 4 ≤ m := by omega
  let _ : NeZero m := ⟨by omega⟩
  have hAdj : ∀ i : Fin m, (G.quotientGraph s).Adj (f i) (f (i + 1)) := fun i ↦
    f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)
  have hex0 : ∃ n, ∃ sc : QuotientCycleModel G s f, sc.totalLen = n := by
    let u₀ : Fin m → V := fun i ↦ (f i).out
    have hu₀ : ∀ i, Quotient.mk s (u₀ i) = f i := fun i ↦ Quotient.out_eq (f i)
    let P₀ : ∀ i : Fin m, G.Walk (u₀ i) (u₀ (i + 1)) := fun i ↦
      (exists_walk_in_fiber_union hs (hAdj i) (u₀ i) (u₀ (i + 1)) (hu₀ i) (hu₀ (i + 1))).choose
    have hP₀ : ∀ i z, z ∈ (P₀ i).support → Quotient.mk s z = f i ∨ Quotient.mk s z = f (i + 1) :=
      fun i ↦ (exists_walk_in_fiber_union hs (hAdj i) (u₀ i) (u₀ (i + 1))
        (hu₀ i) (hu₀ (i + 1))).choose_spec
    exact ⟨_, ⟨u₀, hu₀, P₀, hP₀⟩, rfl⟩
  obtain ⟨sc, hsc_len⟩ := Nat.find_spec hex0
  have hmin : ∀ sc' : QuotientCycleModel G s f, sc.totalLen ≤ sc'.totalLen :=
    fun sc' ↦ hsc_len ▸ Nat.find_min' hex0 ⟨sc', rfl⟩
  have hseg_path : ∀ i : Fin m, (sc.P i).IsPath := by
    intro i
    let P' : ∀ r : Fin m, G.Walk (sc.u r) (sc.u (r + 1)) := fun r ↦
      if hr : r = i then hr ▸ (sc.P i).bypass else sc.P r
    have hP' : ∀ r z, z ∈ (P' r).support → Quotient.mk s z = f r ∨ Quotient.mk s z = f (r + 1) := by
      intro r z hz
      dsimp only [P'] at hz
      split_ifs at hz with hr
      · subst hr
        exact sc.hP r z ((sc.P r).support_bypass_subset_support hz)
      · exact sc.hP r z hz
    have hle := hmin ⟨sc.u, sc.hu, P', hP'⟩
    have hsum : ∑ r : Fin m, (P' r).length + (sc.P i).length =
        ∑ r : Fin m, (sc.P r).length + (sc.P i).bypass.length := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi_eq : (P' i).length = (sc.P i).bypass.length := by simp [P']
      have hrest : ∑ r ∈ Finset.univ.erase i, (P' r).length =
          ∑ r ∈ Finset.univ.erase i, (sc.P r).length :=
        Finset.sum_congr rfl fun r hr ↦ by
          simp [P', (Finset.ne_of_mem_erase hr)]
      rw [hi_eq, hrest]; omega
    have hbyp : (sc.P i).length ≤ (sc.P i).bypass.length := by
      dsimp only [QuotientCycleModel.totalLen] at hle; omega
    exact (sc.P i).bypass_eq_self_iff_isPath.mp ((sc.P i).length_le_bypass_length_iff.mp hbyp)
  have hseg_chordless : ∀ i : Fin m, (sc.P i).IsChordless := by
    intro i
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hadj
    by_contra hnotMem
    obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    wlog hle_idx : ia ≤ ib generalizing a b ia ib
    · rw [Sym2.eq_swap] at hnotMem
      exact this hb ha hadj.symm hnotMem ib hib_eq hib_le ia hia_eq hia_le (by omega)
    have hlt_idx : ia + 1 < ib := by
      rcases eq_or_lt_of_le hle_idx with rfl | hlt'
      · exact (hadj.ne (hia_eq.symm.trans hib_eq)).elim
      · by_cases heq : ia + 1 = ib
        · exact (hnotMem (hia_eq ▸ hib_eq ▸ heq ▸
            (sc.P i).mk_mem_edges_iff_exists.mpr ⟨ia, by omega, rfl⟩)).elim
        · omega
    let q : G.Walk (sc.u i) (sc.u (i + 1)) :=
      (((sc.P i).take ia).copy rfl hia_eq).append
        (Walk.cons hadj (((sc.P i).drop ib).copy hib_eq rfl))
    have hq_supp : ∀ z ∈ q.support, Quotient.mk s z = f i ∨ Quotient.mk s z = f (i + 1) := by
      intro z hz
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
      rcases hz with hz1 | hza | hz2
      · exact sc.hP i z (((sc.P i).isSubwalk_take ia).support_subset (by simpa using hz1))
      · exact hza ▸ sc.hP i a ha
      · exact sc.hP i z (((sc.P i).isSubwalk_drop ib).support_subset (by simpa using hz2))
    let P' : ∀ r : Fin m, G.Walk (sc.u r) (sc.u (r + 1)) := fun r ↦
      if hr : r = i then hr ▸ q else sc.P r
    have hP' : ∀ r z, z ∈ (P' r).support → Quotient.mk s z = f r ∨ Quotient.mk s z = f (r + 1) := by
      intro r z hz
      dsimp only [P'] at hz
      split_ifs at hz with hr
      · subst hr; exact hq_supp z hz
      · exact sc.hP r z hz
    have hle := hmin ⟨sc.u, sc.hu, P', hP'⟩
    have hsum : ∑ r : Fin m, (P' r).length + (sc.P i).length =
        ∑ r : Fin m, (sc.P r).length + q.length := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi_eq : (P' i).length = q.length := by simp [P']
      have hrest : ∑ r ∈ Finset.univ.erase i, (P' r).length =
          ∑ r ∈ Finset.univ.erase i, (sc.P r).length :=
        Finset.sum_congr rfl fun r hr ↦ by simp [P', (Finset.ne_of_mem_erase hr)]
      rw [hi_eq, hrest]; omega
    have hq_len : q.length < (sc.P i).length := by
      simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.take_length,
        Walk.drop_length]; omega
    dsimp only [QuotientCycleModel.totalLen] at hle; omega
  have hconsec_inter : ∀ {i : Fin m} {z : V},
      z ∈ (sc.P i).support → z ∈ (sc.P (i + 1)).support → z = sc.u (i + 1) := by
    intro i z hzi hzi1
    obtain ⟨p, hp_eq, hp_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzi
    obtain ⟨q, hq_eq, hq_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzi1
    have hmkz : Quotient.mk s z = f (i + 1) := by
      rcases sc.hP i z hzi with h1 | h2
      · rcases sc.hP (i + 1) z hzi1 with h3 | h4
        · exact absurd (f.injective (h1.symm.trans h3)) (fin_add_one_ne_self hm3 i).symm
        · have h2' : i = i + 2 := (f.injective (h1.symm.trans h4)).trans (fin_add_one_add_one i)
          exact absurd h2' (fin_add_two_ne_self hm3 i).symm
      · exact h2
    have hi_ne : i + 1 ≠ i := fin_add_one_ne_self hm3 i
    let u' : Fin m → V := fun r ↦ if r = i + 1 then z else sc.u r
    have hu' : ∀ r, Quotient.mk s (u' r) = f r := fun r ↦ by
      dsimp only [u']; split_ifs with hr <;> simp [hr, hmkz, sc.hu]
    let Pi' : G.Walk (u' i) (u' (i + 1)) :=
      (((sc.P i).take p).copy (by simp [u', hi_ne.symm]) (by simp [u', hp_eq]))
    let Pi1' : G.Walk (u' (i + 1)) (u' ((i + 1) + 1)) :=
      (((sc.P (i + 1)).drop q).copy (by simp [u', hq_eq])
        (by simp [u', fin_add_one_ne_self hm3 (i + 1)]))
    let P' : ∀ r : Fin m, G.Walk (u' r) (u' (r + 1)) := fun r ↦
      if hr : r = i then hr ▸ Pi'
      else if hr1 : r = i + 1 then hr1 ▸ Pi1'
      else (sc.P r).copy (by simp [u', hr1])
        (by simp [u', show r + 1 ≠ i + 1 from fun h ↦ hr (add_right_cancel h)])
    have hP' : ∀ r w, w ∈ (P' r).support → Quotient.mk s w = f r ∨ Quotient.mk s w = f (r + 1) := by
      intro r w hw
      dsimp only [P'] at hw
      split_ifs at hw with hr hr1
      · subst hr; simp only [Pi', Walk.support_copy] at hw
        exact sc.hP r w (((sc.P r).isSubwalk_take p).support_subset (by simpa using hw))
      · subst hr1; simp only [Pi1', Walk.support_copy] at hw
        exact sc.hP (i + 1) w (((sc.P (i + 1)).isSubwalk_drop q).support_subset (by simpa using hw))
      · simp only [Walk.support_copy] at hw
        exact sc.hP r w hw
    have hle := hmin ⟨u', hu', P', hP'⟩
    let S2 : Finset (Fin m) := {i, i + 1}
    have hS2_sub : S2 ⊆ Finset.univ := Finset.subset_univ _
    have hsum_new : ∑ r : Fin m, (P' r).length =
        ∑ r ∈ Finset.univ \ S2, (sc.P r).length + Pi'.length + Pi1'.length := by
      rw [← Finset.sum_sdiff hS2_sub]
      have hpair : ∑ r ∈ S2, (P' r).length = Pi'.length + Pi1'.length := by
        simp [S2, Finset.sum_pair hi_ne.symm, P', hi_ne]
      have hrest : ∑ r ∈ Finset.univ \ S2, (P' r).length =
          ∑ r ∈ Finset.univ \ S2, (sc.P r).length :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hnot : r ∉ S2 := (Finset.mem_sdiff.mp hr).2
          simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [P', hnot.1, hnot.2]
      rw [hrest, hpair]; ring
    have hsum_old : ∑ r : Fin m, (sc.P r).length =
        ∑ r ∈ Finset.univ \ S2, (sc.P r).length + (sc.P i).length + (sc.P (i + 1)).length := by
      rw [← Finset.sum_sdiff hS2_sub]
      have hpair : ∑ r ∈ S2, (sc.P r).length = (sc.P i).length + (sc.P (i + 1)).length := by
        simp [S2, Finset.sum_pair hi_ne.symm]
      rw [hpair]; ring
    dsimp only [QuotientCycleModel.totalLen] at hle
    rw [hsum_old, hsum_new] at hle
    simp only [Pi', Pi1', Walk.length_copy, Walk.take_length, Walk.drop_length] at hle
    have hp_end : p = (sc.P i).length := by omega
    rw [← hp_eq, hp_end, Walk.getVert_length]
  have hinter_cases : ∀ {i j : Fin m} {z : V},
      z ∈ (sc.P i).support → z ∈ (sc.P j).support →
      i = j ∨ (j = i + 1 ∧ z = sc.u (i + 1)) ∨ (i = j + 1 ∧ z = sc.u (j + 1)) := by
    intro i j z hzi hzj
    rcases sc.hP i z hzi with h1 | h2 <;> rcases sc.hP j z hzj with h3 | h4
    · exact .inl (f.injective (h1.symm.trans h3))
    · have hij : i = j + 1 := f.injective (h1.symm.trans h4)
      subst hij
      exact .inr (.inr ⟨rfl, hconsec_inter hzj hzi⟩)
    · have hji : j = i + 1 := f.injective (h3.symm.trans h2)
      subst hji
      exact .inr (.inl ⟨rfl, hconsec_inter hzi hzj⟩)
    · exact .inl (add_right_cancel (f.injective (h2.symm.trans h4)))
  have hwalk_path : ∀ r : ℕ, r + 1 < m → (sc.walkUpTo r).IsPath := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [QuotientCycleModel.walkUpTo, Walk.isPath_copy]
      exact hseg_path 0
    | succ r ih =>
      intro hr
      simp only [QuotientCycleModel.walkUpTo]
      refine walk_isPath_append_of_disjoint (ih (by omega))
        ((Walk.isPath_copy _ _ _).mpr (hseg_path _)) fun z hz₁ hz₂ ↦ ?_
      rw [Walk.support_copy] at hz₂
      obtain ⟨t, htr, hzt⟩ := sc.mem_walkUpTo_support hz₁
      have hne_fin : Fin.ofNat m t ≠ Fin.ofNat m (r + 1) :=
        fin_ofNat_ne_of_lt (by omega) (by omega)
      rcases hinter_cases hzt hz₂ with heq | ⟨hnext, hzu⟩ | ⟨hback, _⟩
      · exact (hne_fin heq).elim
      · have hv := congrArg Fin.val hnext
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), ← fin_ofNat_succ,
          Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at hv
        have ht_eq : t = r := by omega
        rw [hzu, ht_eq, fin_ofNat_succ]
      · exact (fin_ofNat_ne_of_lt (by omega) (by omega)
          (hback.trans (fin_ofNat_succ m (r + 1)).symm)).elim
  let pref := sc.walkUpTo (m - 2)
  have hpref_end : Fin.ofNat m (m - 2 + 1) = Fin.ofNat m (m - 1) := by
    congr 1; omega
  let lastSeg : G.Walk (sc.u (Fin.ofNat m (m - 2 + 1))) (sc.u 0) :=
    (sc.P (Fin.ofNat m (m - 1))).copy (congrArg sc.u hpref_end.symm) (by
      congr 1
      have : Fin.ofNat m (m - 1) + 1 = Fin.ofNat m m := by
        rw [← fin_ofNat_succ, show m - 1 + 1 = m by omega]
      rw [this, Fin.ofNat_self])
  let C : G.Walk (sc.u 0) (sc.u 0) := pref.append lastSeg
  have hC_cycle : C.IsCycle := by
    have hlast_path : lastSeg.IsPath := (Walk.isPath_copy _ _ _).mpr (hseg_path _)
    refine (hwalk_path (m - 2) (by omega)).isCycle_append hlast_path
      (List.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_) (.inl ?_)
    · have hz₂' : z ∈ (sc.P (Fin.ofNat m (m - 1))).support := by
        have := List.mem_of_mem_tail hz₂
        simpa only [lastSeg, Walk.support_copy] using this
      obtain ⟨t, htm2, hzt⟩ := sc.mem_walkUpTo_support (List.mem_of_mem_tail hz₁)
      have hne_fin : Fin.ofNat m t ≠ Fin.ofNat m (m - 1) :=
        fin_ofNat_ne_of_lt (by omega) (by omega)
      rcases hinter_cases hzt hz₂' with heq | ⟨hnext, hzu⟩ | ⟨hback, hzu⟩
      · exact (hne_fin heq).elim
      · have hv := congrArg Fin.val hnext
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), ← fin_ofNat_succ,
          Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at hv
        have ht_eq : t = m - 2 := by omega
        have hzu' : z = sc.u (Fin.ofNat m (m - 2 + 1)) := by
          rw [hzu, ht_eq, fin_ofNat_succ]
        exact walk_start_notMem_tail_support hlast_path (hzu' ▸ hz₂)
      · have h0 : Fin.ofNat m (m - 1) + 1 = 0 := by
          rw [← fin_ofNat_succ, show m - 1 + 1 = m by omega, Fin.ofNat_self]
        rw [h0] at hzu
        exact walk_start_notMem_tail_support (hwalk_path (m - 2) (by omega)) (hzu ▸ hz₁)
    · have hpos_seg : ∀ i : Fin m, 1 ≤ (sc.P i).length := by
        intro i
        rcases eq_or_lt_of_le (Nat.zero_le (sc.P i).length) with h0 | hpos
        · have heq_u := Walk.eq_of_length_eq_zero h0.symm
          exact absurd (f.injective ((sc.hu i).symm.trans
            ((congrArg (Quotient.mk s) heq_u).trans (sc.hu (i + 1)))))
            (fin_add_one_ne_self hm3 i).symm
        · exact hpos
      have hlen01 : (sc.P (Fin.ofNat m 0)).length + (sc.P (Fin.ofNat m 1)).length ≤
          pref.length := by
        dsimp only [pref]
        rw [sc.walkUpTo_length]
        have hsub01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (m - 2 + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        have hle01 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun t ↦ (sc.P (Fin.ofNat m t)).length) hsub01 fun _ _ _ ↦ Nat.zero_le _
        rw [Finset.sum_pair (by decide)] at hle01
        exact hle01
      have h0 := hpos_seg 0
      have h1 := hpos_seg 1
      have h1_ofNat : Fin.ofNat m 1 = 1 := rfl
      rw [Fin.ofNat_zero, h1_ofNat] at hlen01
      exact Nat.lt_of_lt_of_le (by omega) hlen01
  have hC_len : k < C.length := by
    have hlen_eq : C.length = sc.totalLen := by
      dsimp only [C, pref, lastSeg, QuotientCycleModel.totalLen]
      rw [Walk.length_append, sc.walkUpTo_length, Walk.length_copy]
      have hm1 : m - 2 + 1 = m - 1 := by omega
      rw [hm1, ← Finset.sum_range_succ, show m - 1 + 1 = m by omega, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fin_ofNat_val_eq]
    have hpos_each : ∀ i : Fin m, 1 ≤ (sc.P i).length := by
      intro i
      rcases eq_or_lt_of_le (Nat.zero_le (sc.P i).length) with h0 | hpos
      · have heq_u := Walk.eq_of_length_eq_zero h0.symm
        exact absurd (f.injective ((sc.hu i).symm.trans
          ((congrArg (Quotient.mk s) heq_u).trans (sc.hu (i + 1)))))
          (fin_add_one_ne_self hm3 i).symm
      · exact hpos
    have hm_le : m ≤ sc.totalLen := by
      calc m = ∑ _ : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, (sc.P i).length := Finset.sum_le_sum fun i _ ↦ hpos_each i
    omega
  have hseg_edges_sub_C : ∀ i : Fin m, ∀ e ∈ (sc.P i).edges, e ∈ C.edges := by
    intro i e he
    dsimp only [C, pref, lastSeg]
    rw [Walk.edges_append, Walk.edges_copy, List.mem_append]
    have hi_eq : i = Fin.ofNat m i.val := (fin_ofNat_val_eq m i).symm
    by_cases hlast : i.val = m - 1
    · exact .inr (by rwa [hi_eq, hlast] at he)
    · exact .inl (sc.edges_segment_subset_walkUpTo (by omega) e (hi_eq ▸ he))
  have hC_mem_seg : ∀ z ∈ C.support, ∃ i : Fin m, z ∈ (sc.P i).support := by
    intro z hz
    dsimp only [C, pref, lastSeg] at hz
    rw [Walk.mem_support_append_iff, Walk.support_copy] at hz
    rcases hz with hz1 | hz2
    · obtain ⟨t, _, hzt⟩ := sc.mem_walkUpTo_support hz1
      exact ⟨Fin.ofNat m t, hzt⟩
    · exact ⟨Fin.ofNat m (m - 1), hz2⟩
  have hconsec_chord : ∀ {i : Fin m} {a b : V},
      a ∈ (sc.P i).support → b ∈ (sc.P (i + 1)).support → G.Adj a b →
      s(a, b) ∈ C.edges := by
    intro i a b ha hb hadj
    obtain ⟨p, hp_eq, hp_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    obtain ⟨q, hq_eq, hq_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    have hnot_far : ¬ (Quotient.mk s a = f i ∧ Quotient.mk s b = f (i + 2)) := by
      rintro ⟨hfa, hfb⟩
      have hne_ab : Quotient.mk s a ≠ Quotient.mk s b := by
        rw [hfa, hfb]
        exact f.injective.ne (fin_add_two_ne_self hm3 i).symm
      have hq_adj : (G.quotientGraph s).Adj (f i) (f (i + 2)) := by
        rw [← hfa, ← hfb]
        exact quotientGraph_adj_iff.mpr ⟨hne_ab, a, b, hadj, rfl, rfl⟩
      exact cycleGraph_not_adj_add_two hm4 i (f.map_adj_iff.mp hq_adj)
    have hi_ne : i + 1 ≠ i := fin_add_one_ne_self hm3 i
    let S2 : Finset (Fin m) := {i, i + 1}
    have hS2_sub : S2 ⊆ Finset.univ := Finset.subset_univ _
    rcases sc.hP (i + 1) b hb with hfb1 | hfb2
    · let u' : Fin m → V := fun r ↦ if r = i + 1 then b else sc.u r
      have hu' : ∀ r, Quotient.mk s (u' r) = f r := fun r ↦ by
        dsimp only [u']; split_ifs with hr <;> simp [hr, hfb1, sc.hu]
      let Pi' : G.Walk (u' i) (u' (i + 1)) :=
        ((((sc.P i).take p).copy rfl hp_eq).concat hadj).copy
          (by simp [u', hi_ne.symm]) (by simp [u'])
      let Pi1' : G.Walk (u' (i + 1)) (u' ((i + 1) + 1)) :=
        (((sc.P (i + 1)).drop q).copy (by simp [u', hq_eq])
          (by simp [u', fin_add_one_ne_self hm3 (i + 1)]))
      let P' : ∀ r : Fin m, G.Walk (u' r) (u' (r + 1)) := fun r ↦
        if hr : r = i then hr ▸ Pi'
        else if hr1 : r = i + 1 then hr1 ▸ Pi1'
        else (sc.P r).copy (by simp [u', hr1])
          (by simp [u', show r + 1 ≠ i + 1 from fun h ↦ hr (add_right_cancel h)])
      have hP' : ∀ r w, w ∈ (P' r).support →
          Quotient.mk s w = f r ∨ Quotient.mk s w = f (r + 1) := by
        intro r w hw
        dsimp only [P'] at hw
        split_ifs at hw with hr hr1
        · subst hr
          simp only [Pi', Walk.support_copy, Walk.concat_eq_append, Walk.mem_support_append_iff,
            Walk.support_cons, Walk.support_nil, List.mem_cons] at hw
          rcases hw with hw1 | hwa | hwb | hnil
          · exact sc.hP r w (((sc.P r).isSubwalk_take p).support_subset (by simpa using hw1))
          · exact hwa ▸ sc.hP r a ha
          · exact .inr (hwb ▸ hfb1)
          · exact (List.not_mem_nil hnil).elim
        · subst hr1; simp only [Pi1', Walk.support_copy] at hw
          exact sc.hP (i + 1) w
            (((sc.P (i + 1)).isSubwalk_drop q).support_subset (by simpa using hw))
        · simp only [Walk.support_copy] at hw
          exact sc.hP r w hw
      have hle := hmin ⟨u', hu', P', hP'⟩
      have hsum_new : ∑ r : Fin m, (P' r).length =
          ∑ r ∈ Finset.univ \ S2, (sc.P r).length + Pi'.length + Pi1'.length := by
        rw [← Finset.sum_sdiff hS2_sub]
        have hpair : ∑ r ∈ S2, (P' r).length = Pi'.length + Pi1'.length := by
          simp [S2, Finset.sum_pair hi_ne.symm, P', hi_ne]
        have hrest : ∑ r ∈ Finset.univ \ S2, (P' r).length =
            ∑ r ∈ Finset.univ \ S2, (sc.P r).length :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hnot : r ∉ S2 := (Finset.mem_sdiff.mp hr).2
            simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [P', hnot.1, hnot.2]
        rw [hrest, hpair]; ring
      have hsum_old : ∑ r : Fin m, (sc.P r).length =
          ∑ r ∈ Finset.univ \ S2, (sc.P r).length + (sc.P i).length + (sc.P (i + 1)).length := by
        rw [← Finset.sum_sdiff hS2_sub]
        have hpair : ∑ r ∈ S2, (sc.P r).length = (sc.P i).length + (sc.P (i + 1)).length := by
          simp [S2, Finset.sum_pair hi_ne.symm]
        rw [hpair]; ring
      dsimp only [QuotientCycleModel.totalLen] at hle
      rw [hsum_old, hsum_new] at hle
      simp only [Pi', Pi1', Walk.length_concat, Walk.length_copy, Walk.take_length,
        Walk.drop_length] at hle
      by_cases hp_end : p = (sc.P i).length
      · have ha_end : a = (sc.P (i + 1)).getVert 0 := by
          rw [← hp_eq, hp_end, Walk.getVert_length, Walk.getVert_zero]
        have hq_one : q = 1 := by
          by_cases hq0 : q = 0
          · exact (hadj.ne (ha_end.trans (by rw [← hq_eq, hq0]))).elim
          · omega
        refine hseg_edges_sub_C (i + 1) _
          ((sc.P (i + 1)).mk_mem_edges_iff_exists.mpr ⟨0, by omega, ?_⟩)
        rw [← ha_end, ← hq_eq, hq_one]
      · have hp_pen : p + 1 = (sc.P i).length := by omega
        have hq0 : q = 0 := by omega
        have hb_end : b = (sc.P i).getVert (p + 1) := by
          rw [← hq_eq, hq0, Walk.getVert_zero, hp_pen, Walk.getVert_length]
        refine hseg_edges_sub_C i _ ((sc.P i).mk_mem_edges_iff_exists.mpr ⟨p, by omega, ?_⟩)
        rw [← hp_eq, ← hb_end]
    · have hfb2' : Quotient.mk s b = f (i + 2) := hfb2.trans (congrArg f (fin_add_one_add_one i))
      have hfa1 : Quotient.mk s a = f (i + 1) :=
        (sc.hP i a ha).resolve_left fun hfa0 ↦ hnot_far ⟨hfa0, hfb2'⟩
      let u' : Fin m → V := fun r ↦ if r = i + 1 then a else sc.u r
      have hu' : ∀ r, Quotient.mk s (u' r) = f r := fun r ↦ by
        dsimp only [u']; split_ifs with hr <;> simp [hr, hfa1, sc.hu]
      let Pi' : G.Walk (u' i) (u' (i + 1)) :=
        (((sc.P i).take p).copy (by simp [u', hi_ne.symm]) (by simp [u', hp_eq]))
      let Pi1' : G.Walk (u' (i + 1)) (u' ((i + 1) + 1)) :=
        (Walk.cons hadj (((sc.P (i + 1)).drop q).copy hq_eq rfl)).copy
          (by simp [u']) (by simp [u', fin_add_one_ne_self hm3 (i + 1)])
      let P' : ∀ r : Fin m, G.Walk (u' r) (u' (r + 1)) := fun r ↦
        if hr : r = i then hr ▸ Pi'
        else if hr1 : r = i + 1 then hr1 ▸ Pi1'
        else (sc.P r).copy (by simp [u', hr1])
          (by simp [u', show r + 1 ≠ i + 1 from fun h ↦ hr (add_right_cancel h)])
      have hP' : ∀ r w, w ∈ (P' r).support →
          Quotient.mk s w = f r ∨ Quotient.mk s w = f (r + 1) := by
        intro r w hw
        dsimp only [P'] at hw
        split_ifs at hw with hr hr1
        · subst hr; simp only [Pi', Walk.support_copy] at hw
          exact sc.hP r w (((sc.P r).isSubwalk_take p).support_subset (by simpa using hw))
        · subst hr1
          simp only [Pi1', Walk.support_copy, Walk.support_cons, List.mem_cons] at hw
          rcases hw with hwa | hw2
          · exact .inl (hwa ▸ hfa1)
          · exact sc.hP (i + 1) w
              (((sc.P (i + 1)).isSubwalk_drop q).support_subset (by simpa using hw2))
        · simp only [Walk.support_copy] at hw
          exact sc.hP r w hw
      have hle := hmin ⟨u', hu', P', hP'⟩
      have hsum_new : ∑ r : Fin m, (P' r).length =
          ∑ r ∈ Finset.univ \ S2, (sc.P r).length + Pi'.length + Pi1'.length := by
        rw [← Finset.sum_sdiff hS2_sub]
        have hpair : ∑ r ∈ S2, (P' r).length = Pi'.length + Pi1'.length := by
          simp [S2, Finset.sum_pair hi_ne.symm, P', hi_ne]
        have hrest : ∑ r ∈ Finset.univ \ S2, (P' r).length =
            ∑ r ∈ Finset.univ \ S2, (sc.P r).length :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hnot : r ∉ S2 := (Finset.mem_sdiff.mp hr).2
            simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [P', hnot.1, hnot.2]
        rw [hrest, hpair]; ring
      have hsum_old : ∑ r : Fin m, (sc.P r).length =
          ∑ r ∈ Finset.univ \ S2, (sc.P r).length + (sc.P i).length + (sc.P (i + 1)).length := by
        rw [← Finset.sum_sdiff hS2_sub]
        have hpair : ∑ r ∈ S2, (sc.P r).length = (sc.P i).length + (sc.P (i + 1)).length := by
          simp [S2, Finset.sum_pair hi_ne.symm]
        rw [hpair]; ring
      dsimp only [QuotientCycleModel.totalLen] at hle
      rw [hsum_old, hsum_new] at hle
      simp only [Pi', Pi1', Walk.length_cons, Walk.length_copy, Walk.take_length,
        Walk.drop_length] at hle
      by_cases hp_end : p = (sc.P i).length
      · have ha_end : a = (sc.P (i + 1)).getVert 0 := by
          rw [← hp_eq, hp_end, Walk.getVert_length, Walk.getVert_zero]
        have hq_one : q = 1 := by
          by_cases hq0 : q = 0
          · exact (hadj.ne (ha_end.trans (by rw [← hq_eq, hq0]))).elim
          · omega
        refine hseg_edges_sub_C (i + 1) _
          ((sc.P (i + 1)).mk_mem_edges_iff_exists.mpr ⟨0, by omega, ?_⟩)
        rw [← ha_end, ← hq_eq, hq_one]
      · have hp_pen : p + 1 = (sc.P i).length := by omega
        have hq0 : q = 0 := by omega
        have hb_end : b = (sc.P i).getVert (p + 1) := by
          rw [← hq_eq, hq0, Walk.getVert_zero, hp_pen, Walk.getVert_length]
        refine hseg_edges_sub_C i _ ((sc.P i).mk_mem_edges_iff_exists.mpr ⟨p, by omega, ?_⟩)
        rw [← hp_eq, ← hb_end]
  have htwo_apart_chord : ∀ {i : Fin m} {a b : V},
      a ∈ (sc.P i).support → b ∈ (sc.P (i + 2)).support →
      Quotient.mk s a = f (i + 1) → Quotient.mk s b = f (i + 2) → G.Adj a b →
      s(a, b) ∈ C.edges := by
    intro i a b ha hb hfa1 hfb2 hadj
    obtain ⟨p, hp_eq, hp_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    obtain ⟨q, hq_eq, hq_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    have h01 : i ≠ i + 1 := (fin_add_one_ne_self hm3 i).symm
    have h02 : i ≠ i + 2 := (fin_add_two_ne_self hm3 i).symm
    have h12 : i + 1 ≠ i + 2 := (fin_add_two_ne_add_one hm3 i).symm
    have h23 : i + 2 ≠ (i + 2) + 1 := (fin_add_one_ne_self hm3 (i + 2)).symm
    have h13 : i + 1 ≠ (i + 2) + 1 := by
      rw [fin_add_two_add_one, ← fin_add_one_add_two]
      exact (fin_add_two_ne_self hm3 (i + 1)).symm
    let u' : Fin m → V := fun r ↦
      if r = i + 1 then a else if r = i + 2 then b else sc.u r
    have hu' : ∀ r, Quotient.mk s (u' r) = f r := fun r ↦ by
      dsimp only [u']; split_ifs <;> simp_all [sc.hu]
    let Pi' : G.Walk (u' i) (u' (i + 1)) :=
      (((sc.P i).take p).copy (by simp [u', h01, h02]) (by simp [u', hp_eq]))
    let Pi1' : G.Walk (u' (i + 1)) (u' ((i + 1) + 1)) :=
      (Walk.cons hadj .nil).copy (by simp [u']) (by simp [u', fin_add_one_add_one i, h12.symm])
    let Pi2' : G.Walk (u' (i + 2)) (u' ((i + 2) + 1)) :=
      (((sc.P (i + 2)).drop q).copy (by simp [u', h12.symm, hq_eq])
        (by simp [u', h13.symm, h23.symm]))
    let P' : ∀ r : Fin m, G.Walk (u' r) (u' (r + 1)) := fun r ↦
      if hr : r = i then hr ▸ Pi'
      else if hr1 : r = i + 1 then hr1 ▸ Pi1'
      else if hr2 : r = i + 2 then hr2 ▸ Pi2'
      else (sc.P r).copy (by simp [u', hr1, hr2])
        (by
          have hne1 : r + 1 ≠ i + 1 := fun h ↦ hr (add_right_cancel h)
          have hne2 : r + 1 ≠ i + 2 := fun h ↦
            hr1 (add_right_cancel (h.trans (fin_add_one_add_one i).symm))
          simp [u', hne1, hne2])
    have hP' : ∀ r w, w ∈ (P' r).support →
        Quotient.mk s w = f r ∨ Quotient.mk s w = f (r + 1) := by
      intro r w hw
      dsimp only [P'] at hw
      split_ifs at hw with hr hr1 hr2
      · subst hr; simp only [Pi', Walk.support_copy] at hw
        exact sc.hP r w (((sc.P r).isSubwalk_take p).support_subset (by simpa using hw))
      · subst hr1
        simp only [Pi1', Walk.support_copy, Walk.support_cons, Walk.support_nil,
          List.mem_cons] at hw
        rcases hw with hwa | hwb | hnil
        · exact .inl (hwa ▸ hfa1)
        · exact .inr (hwb ▸ (hfb2.trans (congrArg f (fin_add_one_add_one _).symm)))
        · exact (List.not_mem_nil hnil).elim
      · subst hr2; simp only [Pi2', Walk.support_copy] at hw
        exact sc.hP (i + 2) w (((sc.P (i + 2)).isSubwalk_drop q).support_subset (by simpa using hw))
      · simp only [Walk.support_copy] at hw
        exact sc.hP r w hw
    have hle := hmin ⟨u', hu', P', hP'⟩
    let S3 : Finset (Fin m) := {i, i + 1, i + 2}
    have hS3_sub : S3 ⊆ Finset.univ := Finset.subset_univ _
    have hsum_new : ∑ r : Fin m, (P' r).length =
        ∑ r ∈ Finset.univ \ S3, (sc.P r).length + Pi'.length + Pi1'.length + Pi2'.length := by
      rw [← Finset.sum_sdiff hS3_sub]
      have htriple : ∑ r ∈ S3, (P' r).length = Pi'.length + Pi1'.length + Pi2'.length := by
        have hnot0 : i ∉ ({i + 1, i + 2} : Finset (Fin m)) := by
          simp [h01, h02]
        rw [Finset.sum_insert hnot0, Finset.sum_pair h12]
        have hPi : P' i = Pi' := by simp [P']
        have hPi1 : P' (i + 1) = Pi1' := by simp [P', h01.symm]
        have hPi2 : P' (i + 2) = Pi2' := by simp [P', h02.symm, h12.symm]
        rw [hPi, hPi1, hPi2]; ring
      have hrest : ∑ r ∈ Finset.univ \ S3, (P' r).length =
          ∑ r ∈ Finset.univ \ S3, (sc.P r).length :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hnot : r ∉ S3 := (Finset.mem_sdiff.mp hr).2
          simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [P', hnot.1, hnot.2.1, hnot.2.2]
      rw [hrest, htriple]; ring
    have hsum_old : ∑ r : Fin m, (sc.P r).length =
        ∑ r ∈ Finset.univ \ S3, (sc.P r).length + (sc.P i).length +
          (sc.P (i + 1)).length + (sc.P (i + 2)).length := by
      rw [← Finset.sum_sdiff hS3_sub]
      have htriple : ∑ r ∈ S3, (sc.P r).length =
          (sc.P i).length + (sc.P (i + 1)).length + (sc.P (i + 2)).length := by
        have hnot0 : i ∉ ({i + 1, i + 2} : Finset (Fin m)) := by
          simp [h01, h02]
        rw [Finset.sum_insert hnot0, Finset.sum_pair h12]
        ring
      rw [htriple]; ring
    have hlen_i1 : 1 ≤ (sc.P (i + 1)).length := by
      rcases eq_or_lt_of_le (Nat.zero_le (sc.P (i + 1)).length) with h0 | hpos
      · have heq_u := Walk.eq_of_length_eq_zero h0.symm
        exact absurd (f.injective ((sc.hu (i + 1)).symm.trans
          ((congrArg (Quotient.mk s) heq_u).trans (sc.hu ((i + 1) + 1)))))
          (fin_add_one_ne_self hm3 (i + 1)).symm
      · exact hpos
    dsimp only [QuotientCycleModel.totalLen] at hle
    rw [hsum_old, hsum_new] at hle
    simp only [Pi', Pi1', Pi2', Walk.length_copy, Walk.length_cons, Walk.length_nil,
      Walk.take_length, Walk.drop_length] at hle
    have hp_end : p = (sc.P i).length := by omega
    have hlen_eq1 : (sc.P (i + 1)).length = 1 := by omega
    have hq0 : q = 0 := by omega
    have ha_u : a = sc.u (i + 1) := by rw [← hp_eq, hp_end, Walk.getVert_length]
    have hb_u : b = sc.u (i + 2) := by rw [← hq_eq, hq0, Walk.getVert_zero]
    refine hseg_edges_sub_C (i + 1) _ ((sc.P (i + 1)).mk_mem_edges_iff_exists.mpr ⟨0, by omega, ?_⟩)
    rw [Walk.getVert_zero, show 0 + 1 = (sc.P (i + 1)).length by omega,
      Walk.getVert_length, ← ha_u, fin_add_one_add_one, ← hb_u]
  refine hG hC_cycle hC_len (Walk.isChordless_iff_forall_mem_edges.mpr fun a b ha hb hadj ↦ ?_)
  obtain ⟨i, hai⟩ := hC_mem_seg a ha
  obtain ⟨j, hbj⟩ := hC_mem_seg b hb
  by_cases hij : j = i
  · subst hij
    exact hseg_edges_sub_C j _ ((hseg_chordless j).mem_edges hai hbj hadj)
  by_cases hji1 : j = i + 1
  · subst hji1
    exact hconsec_chord hai hbj hadj
  by_cases hij1 : i = j + 1
  · subst hij1
    rw [Sym2.eq_swap]
    exact hconsec_chord hbj hai hadj.symm
  have hmk_ne : Quotient.mk s a ≠ Quotient.mk s b := by
    intro heq
    rcases sc.hP i a hai with hfa | hfa <;> rcases sc.hP j b hbj with hfb | hfb
    · exact hij (f.injective (hfb.symm.trans (heq ▸ hfa)))
    · exact hij1 (f.injective (hfa.symm.trans (heq.trans hfb)))
    · exact hji1 (f.injective (hfb.symm.trans (heq.symm.trans hfa)))
    · exact hij (add_right_cancel (f.injective (hfb.symm.trans (heq ▸ hfa))))
  have hq_adj : (G.quotientGraph s).Adj (Quotient.mk s a) (Quotient.mk s b) :=
    quotientGraph_adj_iff.mpr ⟨hmk_ne, a, b, hadj, rfl, rfl⟩
  by_cases hji2 : j = i + 2
  · subst hji2
    rcases sc.hP i a hai with hfa0 | hfa1 <;> rcases sc.hP (i + 2) b hbj with hfb2 | hfb3
    · have hcg : (cycleGraph m).Adj i (i + 2) := f.map_adj_iff.mp (hfa0 ▸ hfb2 ▸ hq_adj)
      exact (cycleGraph_not_adj_add_two hm4 i hcg).elim
    · have hfb3' : Quotient.mk s b = f (i + 3) := hfb3.trans (congrArg f (fin_add_two_add_one i))
      have hcg : (cycleGraph m).Adj i (i + 3) := f.map_adj_iff.mp (hfa0 ▸ hfb3' ▸ hq_adj)
      by_cases hm5 : 5 ≤ m
      · exact (cycleGraph_not_adj_add_three_of_five_le hm5 i hcg).elim
      · have hm_eq4 : m = 4 := by omega
        have hi_eq : (i + 2) + 2 = i := by
          have h4 : (4 : Fin m) = 0 := Fin.ext (by simp [hm_eq4])
          rw [fin_add_two_add_two, h4, add_zero]
        rw [Sym2.eq_swap]
        refine htwo_apart_chord (i := i + 2) hbj (hi_eq.symm ▸ hai) hfb3 ?_ hadj.symm
        rwa [hi_eq]
    · exact htwo_apart_chord hai hbj hfa1 hfb2 hadj
    · have hfb3' : Quotient.mk s b = f ((i + 1) + 2) :=
        hfb3.trans (congrArg f ((fin_add_two_add_one i).trans (fin_add_one_add_two i).symm))
      have hcg : (cycleGraph m).Adj (i + 1) ((i + 1) + 2) :=
        f.map_adj_iff.mp (hfa1 ▸ hfb3' ▸ hq_adj)
      exact (cycleGraph_not_adj_add_two hm4 (i + 1) hcg).elim
  by_cases hij2 : i = j + 2
  · subst hij2
    rcases sc.hP j b hbj with hfb0 | hfb1 <;> rcases sc.hP (j + 2) a hai with hfa2 | hfa3
    · have hcg : (cycleGraph m).Adj j (j + 2) := f.map_adj_iff.mp (hfb0 ▸ hfa2 ▸ hq_adj.symm)
      exact (cycleGraph_not_adj_add_two hm4 j hcg).elim
    · have hfa3' : Quotient.mk s a = f (j + 3) := hfa3.trans (congrArg f (fin_add_two_add_one j))
      have hcg : (cycleGraph m).Adj j (j + 3) := f.map_adj_iff.mp (hfb0 ▸ hfa3' ▸ hq_adj.symm)
      by_cases hm5 : 5 ≤ m
      · exact (cycleGraph_not_adj_add_three_of_five_le hm5 j hcg).elim
      · have hm_eq4 : m = 4 := by omega
        have hj_eq : (j + 2) + 2 = j := by
          have h4 : (4 : Fin m) = 0 := Fin.ext (by simp [hm_eq4])
          rw [fin_add_two_add_two, h4, add_zero]
        refine htwo_apart_chord (i := j + 2) hai (hj_eq.symm ▸ hbj) hfa3 ?_ hadj
        rwa [hj_eq]
    · rw [Sym2.eq_swap]
      exact htwo_apart_chord hbj hai hfb1 hfa2 hadj.symm
    · have hfa3' : Quotient.mk s a = f ((j + 1) + 2) :=
        hfa3.trans (congrArg f ((fin_add_two_add_one j).trans (fin_add_one_add_two j).symm))
      have hcg : (cycleGraph m).Adj (j + 1) ((j + 1) + 2) :=
        f.map_adj_iff.mp (hfb1 ▸ hfa3' ▸ hq_adj.symm)
      exact (cycleGraph_not_adj_add_two hm4 (j + 1) hcg).elim
  have hnot_adj : ∀ x y : Fin m, (x = i ∨ x = i + 1) → (y = j ∨ y = j + 1) →
      ¬ (cycleGraph m).Adj x y := by
    intro x y hx hy hcg
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg with h1 | h2
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hji1 h1
      · exact hij (add_right_cancel h1)
      · exact hji2 (h1.trans (fin_add_one_add_one i))
      · exact hji1 (add_right_cancel h1)
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hij1 h2
      · exact hij2 (h2.trans (fin_add_one_add_one j))
      · exact hij (add_right_cancel h2).symm
      · exact hij1 (add_right_cancel h2)
  rcases sc.hP i a hai with hfa | hfa <;> rcases sc.hP j b hbj with hfb | hfb
  · exact (hnot_adj i j (.inl rfl) (.inl rfl) (f.map_adj_iff.mp (hfa ▸ hfb ▸ hq_adj))).elim
  · exact (hnot_adj i (j + 1) (.inl rfl) (.inr rfl)
      (f.map_adj_iff.mp (hfa ▸ hfb ▸ hq_adj))).elim
  · exact (hnot_adj (i + 1) j (.inr rfl) (.inl rfl)
      (f.map_adj_iff.mp (hfa ▸ hfb ▸ hq_adj))).elim
  · exact (hnot_adj (i + 1) (j + 1) (.inr rfl) (.inr rfl)
      (f.map_adj_iff.mp (hfa ▸ hfb ▸ hq_adj))).elim

/-- **Quotient preservation of chordality**: contracting any `G`-connected equivalence relation `s`
preserves `SimpleGraph.IsChordal`. -/
theorem IsConnectedSetoid.isChordal_quotientGraph {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) (hG : G.IsChordal) :
    (G.quotientGraph s).IsChordal :=
  isKChordal_three_iff_isChordal.mp
    (IsConnectedSetoid.isKChordal_quotientGraph hs le_rfl (isKChordal_three_iff_isChordal.mpr hG))

end ConnectedQuotientPreservation

end PaperLib.SimpleGraph

namespace PaperLib.Digraph

open _root_.Digraph

section CondensationChordality

variable {V : Type*}

private def sccSetoid (D : Digraph V) : Setoid V where
  r u v := D.toSCC u = D.toSCC v
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

private lemma isConnectedSetoid_sccSetoid (D : Digraph V) :
    D.toSimpleGraphInclusive.IsConnectedSetoid (sccSetoid D) := by
  intro v
  have hpre : (D.induce {x | D.toSCC x = D.toSCC v}).toSimpleGraphInclusive.Preconnected :=
    (D.isStronglyConnected_induce_scc (D.toSCC v)).preconnected
  have heq : (D.induce {x | D.toSCC x = D.toSCC v}).toSimpleGraphInclusive =
      D.toSimpleGraphInclusive.induce {x | (sccSetoid D).r x v} := by
    ext a b
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.induce_adj]
    exact and_congr_left' Subtype.ext_iff.ne
  rw [heq] at hpre
  exact { preconnected := hpre, nonempty := ⟨⟨v, rfl⟩⟩ }

private noncomputable def quotientSccIsoCondensation (D : Digraph V) :
    (D.toSimpleGraphInclusive.quotientGraph (sccSetoid D)) ≃g
      D.condensation.toSimpleGraphInclusive where
  toFun := Quotient.lift D.toSCC fun _ _ h ↦ h
  invFun C := Quotient.mk (sccSetoid D) (D.toSCC_surjective C).choose
  left_inv q := Quotient.inductionOn q fun v ↦
    Quotient.sound (D.toSCC_surjective (D.toSCC v)).choose_spec
  right_inv C := (D.toSCC_surjective C).choose_spec
  map_rel_iff' {q₁ q₂} := by
    refine Quotient.inductionOn₂ q₁ q₂ fun u v ↦ ?_
    change D.condensation.toSimpleGraphInclusive.Adj (D.toSCC u) (D.toSCC v) ↔
      (D.toSimpleGraphInclusive.quotientGraph (sccSetoid D)).Adj ⟦u⟧ ⟦v⟧
    rw [SimpleGraph.quotientGraph_adj_iff]
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      Digraph.condensation_adj, ne_eq, Quotient.eq, sccSetoid]
    refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, u', v', ⟨_, h1⟩, hu', hv'⟩ ↦ ⟨hne, ?_⟩⟩
    · rcases h with ⟨_, u', v', hu', hv', huv⟩ | ⟨_, v', u', hv', hu', hvu⟩
      · exact ⟨u', v', ⟨fun heq ↦ hne (hu'.symm.trans ((congrArg D.toSCC heq).trans hv')),
          .inl huv⟩, hu', hv'⟩
      · exact ⟨u', v', ⟨fun heq ↦ hne (hu'.symm.trans ((congrArg D.toSCC heq).trans hv')),
          .inr hvu⟩, hu', hv'⟩
    · rcases h1 with huv | hvu
      · exact .inl ⟨hne, u', v', hu', hv', huv⟩
      · exact .inr ⟨Ne.symm hne, v', u', hv', hu', hvu⟩

/-- **SCC condensation preserves `$k$-chordality`**: for any `3 ≤ k`, if `D.toSimpleGraphInclusive`
is `$k$-chordal`, then so is `D.condensation.toSimpleGraphInclusive`. -/
theorem isKChordal_condensation_of_isKChordal {D : Digraph V} {k : ℕ} (hk : 3 ≤ k)
    (hD : PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive k) :
    PaperLib.SimpleGraph.IsKChordal D.condensation.toSimpleGraphInclusive k :=
  (PaperLib.SimpleGraph.Iso.isKChordal_iff (quotientSccIsoCondensation D)).mp
    (PaperLib.SimpleGraph.IsConnectedSetoid.isKChordal_quotientGraph
      (isConnectedSetoid_sccSetoid D) hk hD)

/-- **SCC condensation preserves chordality**: if `D.toSimpleGraphInclusive` is chordal, then
`D.condensation.toSimpleGraphInclusive` is chordal. -/
theorem isChordal_condensation_of_isChordal {D : Digraph V}
    (hD : D.toSimpleGraphInclusive.IsChordal) :
    D.condensation.toSimpleGraphInclusive.IsChordal :=
  (SimpleGraph.Iso.isChordal_iff (quotientSccIsoCondensation D)).mp
    (PaperLib.SimpleGraph.IsConnectedSetoid.isChordal_quotientGraph
      (isConnectedSetoid_sccSetoid D) hD)

end CondensationChordality

/-! ### 3. Odd-to-Even Reduction on Transitively Closed Digraphs -/

section TransitiveOddChordal

variable {V : Type*}

private lemma isOrientationOf_toSimpleGraphInclusive_of_isOriented {D : Digraph V}
    (hori : D.IsOriented) : D.IsOrientationOf D.toSimpleGraphInclusive := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]
    exact hori.not_adj_symm
  · ext u v
    simp only [sup_adj, reverse_adj, toSimpleGraphInclusive]
    refine ⟨fun h ↦ h.elim (fun huv ↦ ⟨fun heq ↦ hori.not_adj_symm huv (heq ▸ huv), .inl huv⟩)
        (fun hvu ↦ ⟨fun heq ↦ hori.not_adj_symm hvu (heq ▸ hvu), .inr hvu⟩),
      fun ⟨_, h⟩ ↦ h⟩

/-- **No odd induced cycles of length `2 * k + 1` (`2 ≤ k`) in transitive oriented digraphs**:
$P_3$-forcing alternates arc orientations along any induced cycle, which is impossible on an odd
cycle. -/
theorem IsTransitive.not_hasInducedCycle_odd_of_isOriented {D : Digraph V}
    (htrans : D.IsTransitive) (hori : D.IsOriented) {k : ℕ} (hk : 2 ≤ k) :
    ¬ D.toSimpleGraphInclusive.HasInducedCycle (2 * k + 1) := by
  rintro ⟨f⟩
  have hD : D.IsTransitiveOrientationOf D.toSimpleGraphInclusive :=
    ⟨isOrientationOf_toSimpleGraphInclusive_of_isOriented hori, htrans⟩
  have hm : 5 ≤ 2 * k + 1 := by omega
  have hstep : ∀ i : Fin (2 * k + 1),
      (D.Adj (f (i + 1)) (f (i + 2)) ↔ ¬ D.Adj (f i) (f (i + 1))) := by
    intro i
    have h01 : D.toSimpleGraphInclusive.Adj (f i) (f (i + 1)) :=
      f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)
    have h12 : D.toSimpleGraphInclusive.Adj (f (i + 1)) (f (i + 2)) := by
      rw [← PaperLib.SimpleGraph.fin_add_one_add_one]
      exact f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) (i + 1))
    have hn02 : ¬ D.toSimpleGraphInclusive.Adj (f i) (f (i + 2)) :=
      mt f.map_adj_iff.mp (PaperLib.SimpleGraph.cycleGraph_not_adj_add_two (by omega) i)
    have hp3 := hD.adj_iff_of_p3 h01 h12 hn02
    refine ⟨fun h21 h01' ↦ hori.not_adj_symm h21 (hp3.mp h01'), fun hn01 ↦ ?_⟩
    rcases hD.adj_or_adj_of_adj h12 with h12' | h21
    · exact h12'
    · exact absurd (hp3.mpr h21) hn01
  have halt : ∀ r : ℕ,
      D.Adj (f (Fin.ofNat (2 * k + 1) r)) (f (Fin.ofNat (2 * k + 1) (r + 1))) ↔
        (Even r ↔ D.Adj (f 0) (f 1)) := by
    intro r
    induction r with
    | zero =>
      have h0 : Fin.ofNat (2 * k + 1) 0 = 0 := Fin.ofNat_zero _
      have h1 : Fin.ofNat (2 * k + 1) (0 + 1) = 1 := rfl
      rw [h0, h1]
      simp
    | succ r ih =>
      rw [PaperLib.SimpleGraph.fin_ofNat_succ (2 * k + 1) (r + 1)]
      have h1 : Fin.ofNat (2 * k + 1) (r + 1) = Fin.ofNat (2 * k + 1) r + 1 :=
        PaperLib.SimpleGraph.fin_ofNat_succ (2 * k + 1) r
      rw [h1] at ih ⊢
      rw [PaperLib.SimpleGraph.fin_add_one_add_one, hstep, ih, Nat.even_add_one]
      tauto
  have hwrap := halt (2 * k + 1)
  have h2k1_zero : Fin.ofNat (2 * k + 1) (2 * k + 1) = 0 := Fin.ofNat_self
  have h2k2_one : Fin.ofNat (2 * k + 1) (2 * k + 1 + 1) = 1 := by
    rw [PaperLib.SimpleGraph.fin_ofNat_succ, h2k1_zero, zero_add]
  have hnot_even : ¬ Even (2 * k + 1) := by simp
  rw [h2k1_zero, h2k2_one] at hwrap
  tauto

/-- **Odd-to-even reduction on transitively closed digraphs**: for `2 ≤ k`, a transitively closed
oriented digraph has a `(2 * k + 1)`-chordal underlying graph iff it has a `(2 * k)`-chordal
underlying graph. -/
theorem IsTransitive.isKChordal_odd_iff_even {D : Digraph V}
    (htrans : D.IsTransitive) (hori : D.IsOriented) {k : ℕ} (hk : 2 ≤ k) :
    PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive (2 * k + 1) ↔
      PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive (2 * k) := by
  refine ⟨fun h2k1 ↦ ?_, fun h2k ↦ h2k.mono (by omega)⟩
  rw [PaperLib.SimpleGraph.isKChordal_iff_forall_not_hasInducedCycle] at h2k1 ⊢
  intro m hm hm3
  by_cases heq : m = 2 * k + 1
  · subst heq
    exact IsTransitive.not_hasInducedCycle_odd_of_isOriented htrans hori hk
  · exact h2k1 m (by omega) hm3

/-- **5-chordal to 4-chordal equivalence on transitively closed digraphs**: a transitively closed
oriented digraph has a `5`-chordal underlying graph iff it has a `4`-chordal underlying graph. -/
theorem IsTransitive.isKChordal_five_iff_four {D : Digraph V}
    (htrans : D.IsTransitive) (hori : D.IsOriented) :
    PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 5 ↔
      PaperLib.SimpleGraph.IsKChordal D.toSimpleGraphInclusive 4 :=
  IsTransitive.isKChordal_odd_iff_even htrans hori le_rfl

end TransitiveOddChordal

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CycleWitnesses

/-- For `3 ≤ n`, `cycleGraph n` is `$k$-chordal` iff `n ≤ k`. -/
theorem isKChordal_cycleGraph_iff {n k : ℕ} (hn : 3 ≤ n) :
    IsKChordal (cycleGraph n) k ↔ n ≤ k := by
  rw [isKChordal_iff_forall_not_hasInducedCycle]
  refine ⟨fun h ↦ by_contra fun hlt ↦ h n (by omega) hn (HasInducedCycle.self n), ?_⟩
  intro hnk m hkm hm3 ⟨f⟩
  have hcard : m ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  omega

/-- `cycleGraph 4` is `4`-chordal. -/
theorem isKChordal_four_cycleGraph_four : IsKChordal (cycleGraph 4) 4 :=
  (isKChordal_cycleGraph_iff (by omega)).mpr le_rfl

/-- `cycleGraph 5` is not `4`-chordal. -/
theorem not_isKChordal_four_cycleGraph_five : ¬ IsKChordal (cycleGraph 5) 4 := by
  rw [isKChordal_cycleGraph_iff (by omega)]; omega

/-- `cycleGraph 6` is `6`-chordal. -/
theorem isKChordal_six_cycleGraph_six : IsKChordal (cycleGraph 6) 6 :=
  (isKChordal_cycleGraph_iff (by omega)).mpr le_rfl

/-- `cycleGraph 6` is not `5`-chordal. -/
theorem not_isKChordal_five_cycleGraph_six : ¬ IsKChordal (cycleGraph 6) 5 := by
  rw [isKChordal_cycleGraph_iff (by omega)]; omega

end CycleWitnesses

end PaperLib.SimpleGraph
