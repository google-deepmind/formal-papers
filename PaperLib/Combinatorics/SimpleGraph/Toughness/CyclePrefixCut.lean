module

public import PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.NeighborChoice
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Longest-Cycle Prefix Splicing and Toughness Cutset Bounds

This module develops longest-cycle external-path gap and prefix cross-edge/cross-path splicing
lemmas on `SimpleGraph.Walk.IsCycle`, the extremal minimum-component-order longest cycle
predicate `SimpleGraph.IsMinCompLongestCycle`, a cyclic run-exit lemma on cycle subsets, and
two toughness cutset lower bounds for prefix families and two-step subfamilies of attachment
vertices, all proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.Walk.IsCycle.length_ge_of_extPath`, `SimpleGraph.Walk.IsCycle.splice_crossEdge`,
  `SimpleGraph.Walk.IsCycle.add_ge_of_adj_prefix`, `SimpleGraph.Walk.IsCycle.splice_crossPath`,
  `SimpleGraph.Walk.IsCycle.exists_next_notMem_of_ssubset`: external-path gap, cross-edge and
  cross-path splicing, and cyclic run-exit lemmas on cycles.
* `SimpleGraph.IsMinCompLongestCycle`, `SimpleGraph.isMinCompLongestCycle_def`,
  `SimpleGraph.isMinCompLongestCycle_iff`, `SimpleGraph.exists_isMinCompLongestCycle`:
  extremal longest cycles minimizing the order of a component of `G - V(c)`.
* `SimpleGraph.card_ge_of_isTough_of_pairwise_no_adj`,
  `SimpleGraph.card_ge_of_isTough_of_prefixFamily`,
  `SimpleGraph.card_ge_of_isTough_of_twoStepSubfamily`: toughness cutset lower bounds for
  pairwise non-adjacent families, attachment prefix families, and two-step attachment
  subfamilies.

## References

* Lingjuan Shi, Songling Shan, *A note on hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free
  graphs*, arXiv:2202.06192 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Longest-Cycle External-Path Gap, Splicing, and Cyclic Run-Exit Lemmas -/

namespace Walk

section ModularHelpers

private lemma mod_add_sub_eq {L a b : ℕ} (ha : a < L) (hb : b < L) :
    (a + (b + L - a) % L) % L = b := by
  have h1 : (a + (b + L - a)) % L = b := by
    rw [show a + (b + L - a) = b + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  simpa [Nat.add_mod] using h1

private lemma mod_sub_pos {L a b : ℕ} (ha : a < L) (hb : b < L) (hab : a ≠ b) :
    1 ≤ (b + L - a) % L := by
  by_contra h0
  have hd0 : (b + L - a) % L = 0 := by omega
  have h := mod_add_sub_eq ha hb
  rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h
  exact hab h

private lemma mod_sub_compl_eq {L a b : ℕ} (ha : a < L) (hb : b < L) (hab : a ≠ b) :
    (a + L - b) % L = L - (b + L - a) % L := by
  let d := (b + L - a) % L
  change (a + L - b) % L = L - d
  have hd_pos : 1 ≤ d := mod_sub_pos ha hb hab
  have hd_lt : d < L := Nat.mod_lt _ (by omega)
  have hmod : (a + d) % L = b := mod_add_sub_eq ha hb
  have hsum : (b + (L - d)) % L = a := by
    rw [← hmod, Nat.mod_add_mod, show a + d + (L - d) = a + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have h2 : (b + (a + L - b)) % L = (b + (L - d)) % L := by
    rw [show b + (a + L - b) = a + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha, hsum]
  have hlt1 : (a + L - b) % L < L := Nat.mod_lt _ (by omega)
  rcases le_total ((a + L - b) % L) (L - d) with hle | hle
  · have h3 : (b + (a + L - b) % L) % L = (b + (L - d)) % L := by simpa [Nat.add_mod] using h2
    have hdvd : L ∣ (L - d - (a + L - b) % L) := by
      simpa [show b + (L - d) - (b + (a + L - b) % L) = L - d - (a + L - b) % L by omega] using
        (Nat.modEq_iff_dvd' (by omega : b + (a + L - b) % L ≤ b + (L - d))).mp h3
    by_contra hne; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  · have h3 : (b + (L - d)) % L = (b + (a + L - b) % L) % L := by
      simpa [Nat.add_mod] using h2.symm
    have hdvd : L ∣ ((a + L - b) % L - (L - d)) := by
      simpa [show b + (a + L - b) % L - (b + (L - d)) = (a + L - b) % L - (L - d) by omega] using
        (Nat.modEq_iff_dvd' (by omega : b + (L - d) ≤ b + (a + L - b) % L)).mp h3
    by_contra hne; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma eq_of_add_mod_eq {L a i j : ℕ} (hij : i ≤ j) (hdiff : j - i < L)
    (hmod : (a + i) % L = (a + j) % L) : i = j := by
  have hdvd : L ∣ (j - i) := by
    simpa [show a + j - (a + i) = j - i by omega] using
      (Nat.modEq_iff_dvd' (by omega : a + i ≤ a + j)).mp hmod
  by_contra hne
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma mod_eq_of_getVert_mod_eq {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {i j : ℕ}
    (heq : c.getVert (i % c.length) = c.getVert (j % c.length)) :
    i % c.length = j % c.length := by
  have hL := hc.three_le_length
  exact hc.getVert_injOn' (Nat.mod_lt i (by omega)) (Nat.mod_lt j (by omega)) heq

end ModularHelpers

section ExternalPathAndSplicing

variable {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}

/-- **Longest-cycle external-path gap lemma**: if `c` is a longest cycle and `Q` is an external
path in a set `U` disjoint from `V(c)` joining neighbors of `c.getVert a` and `c.getVert b`
(`a ≠ b`), then the forward modular distance from `a` to `b` along `c` is at least
`Q.length + 2`. -/
theorem IsCycle.length_ge_of_extPath (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {U : Set V} (hdisj : Disjoint U {x | x ∈ c.support})
    {a b : ℕ} (ha : a < c.length) (hb : b < c.length) (hab : a ≠ b)
    {w₁ w₂ : V} (hw₁ : G.Adj (c.getVert a) w₁) (hw₂ : G.Adj (c.getVert b) w₂)
    {Q : G.Walk w₁ w₂} (hQ : Q.IsPath) (hQU : ∀ z ∈ Q.support, z ∈ U) :
    Q.length + 2 ≤ (b + c.length - a) % c.length := by
  have hL := hc.three_le_length
  let d := (b + c.length - a) % c.length
  have hd_pos : 1 ≤ d := mod_sub_pos ha hb hab
  have hd_lt : d < c.length := Nat.mod_lt _ (by omega)
  have hab_mod : (a + d) % c.length = b := mod_add_sub_eq ha hb
  have hba_mod : (b + (c.length - d)) % c.length = a := by
    rw [← hab_mod, Nat.mod_add_mod, show a + d + (c.length - d) = a + c.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  let A := (hc.arc b (c.length - d)).copy (by rw [Nat.mod_eq_of_lt hb]) (by rw [hba_mod])
  have hP_path : A.reverse.IsPath :=
    ((Walk.isPath_copy _ _ _).mpr (hc.arc_isPath b (c.length - d) (by omega))).reverse
  have hPQ : A.reverse.support.Disjoint Q.support := fun z hzP hzQ ↦ by
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hzP
    obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hzP
    exact Set.disjoint_left.mp hdisj (hQU _ hzQ) (c.getVert_mem_support _)
  have hne_edge : s(c.getVert a, w₁) ≠ s(w₂, c.getVert b) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨haw₂, -⟩ | ⟨hab_v, -⟩
    · exact Set.disjoint_left.mp hdisj (hQU w₂ Q.end_mem_support)
        (haw₂ ▸ c.getVert_mem_support a)
    · exact hab (hc.getVert_injOn' ha hb hab_v)
  let C' := Walk.cons hw₁ (Q.append (Walk.cons hw₂.symm A.reverse.reverse))
  have hlen_le := hmax _ C'
    (hP_path.isCycle_cons_append_cons_reverse hQ hPQ hw₁ hw₂.symm hne_edge)
  simp only [C', A, Walk.length_cons, Walk.length_append, Walk.length_reverse, Walk.length_copy,
    hc.arc_length] at hlen_le
  omega

/-- **Cross-edge prefix splicing lemma**: given an external path `Q` between neighbors of
`c.getVert a` and `c.getVert b` and a chord between `c.getVert ((a + r) % c.length)` and
`c.getVert ((b + s) % c.length)` inside the two complementary arcs, splicing yields a cycle `C'`
of length `c.length + Q.length + 3 - r - s` whose vertex set is `V(Q)` together with `V(c)` minus
the open `r`-prefix after `a` and open `s`-prefix after `b`. -/
theorem IsCycle.splice_crossEdge (hc : c.IsCycle)
    {U : Set V} (hdisj : Disjoint U {x | x ∈ c.support})
    {a b : ℕ} (ha : a < c.length) (hb : b < c.length) (hab : a ≠ b)
    {w₁ w₂ : V} (hw₁ : G.Adj (c.getVert a) w₁) (hw₂ : G.Adj (c.getVert b) w₂)
    {Q : G.Walk w₁ w₂} (hQ : Q.IsPath) (hQU : ∀ z ∈ Q.support, z ∈ U)
    {r s : ℕ} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s)
    (hr : r < (b + c.length - a) % c.length)
    (hs : s < c.length - (b + c.length - a) % c.length)
    (hadj : G.Adj (c.getVert ((a + r) % c.length)) (c.getVert ((b + s) % c.length))) :
    ∃ (C' : G.Walk (c.getVert b) (c.getVert b)),
      C'.IsCycle ∧
      C'.length + r + s = c.length + Q.length + 3 ∧
      ∀ z : V, z ∈ C'.support ↔
        z ∈ Q.support ∨
          (z ∈ c.support ∧
            (∀ j : ℕ, 1 ≤ j → j < r → z ≠ c.getVert ((a + j) % c.length)) ∧
            (∀ j : ℕ, 1 ≤ j → j < s → z ≠ c.getVert ((b + j) % c.length))) := by
  have hL := hc.three_le_length
  let d := (b + c.length - a) % c.length
  have hd_lt : d < c.length := Nat.mod_lt _ (by omega)
  have hab_mod : (a + d) % c.length = b := mod_add_sub_eq ha hb
  have hbs_eq : (b + s) % c.length = (a + d + s) % c.length := by
    rw [← hab_mod, Nat.mod_add_mod]
  let A₁ := (hc.arc (a + r) (d - r)).copy rfl
    (by rw [show a + r + (d - r) = a + d by omega, hab_mod])
  let A₂ := (hc.arc (a + d + s) (c.length - d - s)).copy rfl
    (by rw [show a + d + s + (c.length - d - s) = a + c.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha])
  have hA₁_path : A₁.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath (a + r) (d - r) (by omega))
  have hA₂_path : A₂.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath (a + d + s) (c.length - d - s) (by omega))
  have hchord : G.Adj (c.getVert ((a + r) % c.length)) (c.getVert ((a + d + s) % c.length)) :=
    hbs_eq ▸ hadj
  have hA_disj : A₁.support.Disjoint A₂.support := fun z hz₁ hz₂ ↦ by
    rw [Walk.support_copy] at hz₁ hz₂
    obtain ⟨j₁, hj₁, rfl⟩ := hc.mem_arc_support.mp hz₁
    obtain ⟨j₂, hj₂, heq⟩ := hc.mem_arc_support.mp hz₂
    have hmod := mod_eq_of_getVert_mod_eq hc heq
    have hdiff : (a + d + s + j₂) - (a + r + j₁) < c.length := by omega
    have hle : r + j₁ ≤ d + s + j₂ := by omega
    have hmod' : (a + (r + j₁)) % c.length = (a + (d + s + j₂)) % c.length := by
      simpa [Nat.add_assoc] using hmod
    have heq' := eq_of_add_mod_eq hle (by omega) hmod'
    omega
  let R := Walk.cons hchord A₂
  have hR_path : R.IsPath :=
    (Walk.cons_isPath_iff hchord A₂).mpr ⟨hA₂_path, fun hmem ↦ hA_disj A₁.start_mem_support hmem⟩
  let P := A₁.reverse.append R
  have hP_path : P.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hA₁_path.reverse, hR_path.tail, fun z hz₁ hz₂ ↦
      hA_disj (by simpa using hz₁) (by simpa [R] using hz₂)⟩
  have hP_supp_iff : ∀ z : V, z ∈ P.support ↔ z ∈ A₁.support ∨ z ∈ A₂.support := fun z ↦ by
    simp only [P, R, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
      Walk.support_cons, List.mem_cons]
    constructor
    · rintro (h₁ | rfl | h₂)
      · exact .inl h₁
      · exact .inl A₁.start_mem_support
      · exact .inr h₂
    · rintro (h₁ | h₂)
      · exact .inl h₁
      · exact .inr (.inr h₂)
  have hPQ : P.support.Disjoint Q.reverse.support := fun z hzP hzQ ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hzQ
    have hz_c : z ∈ c.support := by
      rcases (hP_supp_iff z).mp hzP with hz₁ | hz₂
      · rw [Walk.support_copy] at hz₁
        obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz₁; exact c.getVert_mem_support _
      · rw [Walk.support_copy] at hz₂
        obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz₂; exact c.getVert_mem_support _
    exact Set.disjoint_left.mp hdisj (hQU _ hzQ) hz_c
  have hne_edge : s(c.getVert b, w₂) ≠ s(w₁, c.getVert a) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hbw₁, -⟩ | ⟨hba, -⟩
    · exact Set.disjoint_left.mp hdisj (hQU w₁ Q.start_mem_support)
        (hbw₁ ▸ c.getVert_mem_support b)
    · exact hab (hc.getVert_injOn' ha hb hba.symm)
  let C' := Walk.cons hw₂ (Q.reverse.append (Walk.cons hw₁.symm P.reverse))
  refine ⟨C', hP_path.isCycle_cons_append_cons_reverse hQ.reverse hPQ hw₂ hw₁.symm hne_edge, ?_, ?_⟩
  · simp only [C', P, R, A₁, A₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.length_copy, hc.arc_length]
    omega
  · intro z
    have hC'_iff : z ∈ C'.support ↔ z ∈ Q.support ∨ z ∈ A₁.support ∨ z ∈ A₂.support := by
      simp only [C', Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse, hP_supp_iff]
      constructor
      · rintro (rfl | hQ' | rfl | hP')
        · exact .inr (.inl A₁.end_mem_support)
        · exact .inl hQ'
        · exact .inl Q.start_mem_support
        · exact .inr hP'
      · rintro (hQ' | h₁ | h₂)
        · exact .inr (.inl hQ')
        · exact .inr (.inr (.inr (.inl h₁)))
        · exact .inr (.inr (.inr (.inr h₂)))
    rw [hC'_iff]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (hz₁ | hz₂)
      · rw [Walk.support_copy] at hz₁
        obtain ⟨j₁, hj₁, rfl⟩ := hc.mem_arc_support.mp hz₁
        refine ⟨c.getVert_mem_support _, fun j hj1 hjr heq ↦ ?_, fun j hj1 hjs heq ↦ ?_⟩
        · have hmod := mod_eq_of_getVert_mod_eq hc heq
          have hmod' : (a + j) % c.length = (a + (r + j₁)) % c.length := by
            simpa [Nat.add_assoc] using hmod.symm
          have := eq_of_add_mod_eq (by omega) (by omega) hmod'
          omega
        · have hbj : (b + j) % c.length = (a + (d + j)) % c.length := by
            rw [← hab_mod, Nat.mod_add_mod, Nat.add_assoc]
          rw [hbj] at heq
          have hmod := mod_eq_of_getVert_mod_eq hc heq
          have hmod' : (a + (r + j₁)) % c.length = (a + (d + j)) % c.length := by
            simpa [Nat.add_assoc] using hmod
          have := eq_of_add_mod_eq (by omega) (by omega) hmod'
          omega
      · rw [Walk.support_copy] at hz₂
        obtain ⟨j₂, hj₂, rfl⟩ := hc.mem_arc_support.mp hz₂
        refine ⟨c.getVert_mem_support _, fun j hj1 hjr heq ↦ ?_, fun j hj1 hjs heq ↦ ?_⟩
        · have hmod := mod_eq_of_getVert_mod_eq hc heq
          have hmod' : (a + j) % c.length = (a + (d + s + j₂)) % c.length := by
            simpa [Nat.add_assoc] using hmod.symm
          have := eq_of_add_mod_eq (by omega) (by omega) hmod'
          omega
        · have hbj : (b + j) % c.length = (a + (d + j)) % c.length := by
            rw [← hab_mod, Nat.mod_add_mod, Nat.add_assoc]
          rw [hbj] at heq
          have hmod := mod_eq_of_getVert_mod_eq hc heq
          have hmod' : (a + (d + j)) % c.length = (a + (d + s + j₂)) % c.length := by
            simpa [Nat.add_assoc] using hmod.symm
          have := eq_of_add_mod_eq (by omega) (by omega) hmod'
          omega
    · rintro ⟨hz_c, hnot_a, hnot_b⟩
      obtain ⟨k, hk, rfl⟩ := hc.exists_getVert_eq hz_c
      let t := (k + c.length - a) % c.length
      have ht_lt : t < c.length := Nat.mod_lt _ (by omega)
      have hat : (a + t) % c.length = k := mod_add_sub_eq ha hk
      by_cases ht0 : t = 0
      · right
        rw [Walk.support_copy, hc.mem_arc_support]
        refine ⟨c.length - d - s, le_rfl, ?_⟩
        rw [show a + d + s + (c.length - d - s) = a + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt ha]
        rw [ht0, Nat.add_zero, Nat.mod_eq_of_lt ha] at hat
        rw [hat]
      · by_cases htr : t < r
        · exact (hnot_a t (by omega) htr (by rw [hat])).elim
        · by_cases htd : t ≤ d
          · left
            rw [Walk.support_copy, hc.mem_arc_support]
            refine ⟨t - r, by omega, ?_⟩
            rw [show a + r + (t - r) = a + t by omega, hat]
          · by_cases htds : t < d + s
            · have hbj : (b + (t - d)) % c.length = k := by
                rw [← hab_mod, Nat.mod_add_mod, show a + d + (t - d) = a + t by omega, hat]
              exact (hnot_b (t - d) (by omega) (by omega) (by rw [hbj])).elim
            · right
              rw [Walk.support_copy, hc.mem_arc_support]
              refine ⟨t - d - s, by omega, ?_⟩
              rw [show a + d + s + (t - d - s) = a + t by omega, hat]

/-- Corollary of `SimpleGraph.Walk.IsCycle.splice_crossEdge` for a longest cycle: any chord
between the `r`-th successor of `a` and the `s`-th successor of `b` forces
`Q.length + 3 ≤ r + s`. -/
theorem IsCycle.add_ge_of_adj_prefix (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {U : Set V} (hdisj : Disjoint U {x | x ∈ c.support})
    {a b : ℕ} (ha : a < c.length) (hb : b < c.length) (hab : a ≠ b)
    {w₁ w₂ : V} (hw₁ : G.Adj (c.getVert a) w₁) (hw₂ : G.Adj (c.getVert b) w₂)
    {Q : G.Walk w₁ w₂} (hQ : Q.IsPath) (hQU : ∀ z ∈ Q.support, z ∈ U)
    {r s : ℕ} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s)
    (hr : r < (b + c.length - a) % c.length)
    (hs : s < c.length - (b + c.length - a) % c.length)
    (hadj : G.Adj (c.getVert ((a + r) % c.length)) (c.getVert ((b + s) % c.length))) :
    Q.length + 3 ≤ r + s := by
  obtain ⟨C', hC', hlen, -⟩ :=
    hc.splice_crossEdge hdisj ha hb hab hw₁ hw₂ hQ hQU hr1 hs1 hr hs hadj
  have hle := hmax _ C' hC'
  omega

/-- **Cross-path prefix splicing lemma**: if `c` is a longest cycle, `Q` is an external path in
`U` joining neighbors of `c.getVert a` and `c.getVert b`, and `Q'` is a vertex-disjoint external
path in `U'` joining neighbors of `c.getVert ((a + r) % c.length)` and
`c.getVert ((b + s) % c.length)` inside the two complementary arcs, then
`Q.length + 4 ≤ r + s`. -/
theorem IsCycle.splice_crossPath (hc : c.IsCycle)
    (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {U U' : Set V} (hdisjU : Disjoint U {x | x ∈ c.support})
    (hdisjU' : Disjoint U' {x | x ∈ c.support}) (hUU' : Disjoint U U')
    {a b : ℕ} (ha : a < c.length) (hb : b < c.length) (hab : a ≠ b)
    {w₁ w₂ : V} (hw₁ : G.Adj (c.getVert a) w₁) (hw₂ : G.Adj (c.getVert b) w₂)
    {Q : G.Walk w₁ w₂} (hQ : Q.IsPath) (hQU : ∀ z ∈ Q.support, z ∈ U)
    {r s : ℕ} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s)
    (hr : r < (b + c.length - a) % c.length)
    (hs : s < c.length - (b + c.length - a) % c.length)
    {z₁ z₂ : V} (hz₁ : G.Adj (c.getVert ((a + r) % c.length)) z₁)
    (hz₂ : G.Adj (c.getVert ((b + s) % c.length)) z₂)
    {Q' : G.Walk z₁ z₂} (hQ' : Q'.IsPath) (hQ'U' : ∀ z ∈ Q'.support, z ∈ U') :
    Q.length + 4 ≤ r + s := by
  have hL := hc.three_le_length
  let d := (b + c.length - a) % c.length
  have hd_lt : d < c.length := Nat.mod_lt _ (by omega)
  have hab_mod : (a + d) % c.length = b := mod_add_sub_eq ha hb
  have hbs_eq : (b + s) % c.length = (a + d + s) % c.length := by
    rw [← hab_mod, Nat.mod_add_mod]
  let A₁ := (hc.arc (a + r) (d - r)).copy rfl
    (by rw [show a + r + (d - r) = a + d by omega, hab_mod])
  let A₂ := (hc.arc (a + d + s) (c.length - d - s)).copy rfl
    (by rw [show a + d + s + (c.length - d - s) = a + c.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha])
  have hA₁_path : A₁.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath (a + r) (d - r) (by omega))
  have hA₂_path : A₂.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (hc.arc_isPath (a + d + s) (c.length - d - s) (by omega))
  have hA₁_c : ∀ z ∈ A₁.support, z ∈ c.support := fun z hz ↦ by
    rw [Walk.support_copy] at hz
    obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz; exact c.getVert_mem_support _
  have hA₂_c : ∀ z ∈ A₂.support, z ∈ c.support := fun z hz ↦ by
    rw [Walk.support_copy] at hz
    obtain ⟨_, _, rfl⟩ := hc.mem_arc_support.mp hz; exact c.getVert_mem_support _
  have hA_disj : A₁.support.Disjoint A₂.support := fun z hz₁ hz₂ ↦ by
    rw [Walk.support_copy] at hz₁ hz₂
    obtain ⟨j₁, hj₁, rfl⟩ := hc.mem_arc_support.mp hz₁
    obtain ⟨j₂, hj₂, heq⟩ := hc.mem_arc_support.mp hz₂
    have hmod := mod_eq_of_getVert_mod_eq hc heq
    have hmod' : (a + (r + j₁)) % c.length = (a + (d + s + j₂)) % c.length := by
      simpa [Nat.add_assoc] using hmod
    have := eq_of_add_mod_eq (by omega) (by omega) hmod'
    omega
  have hz₂' : G.Adj z₂ (c.getVert ((a + d + s) % c.length)) := (hbs_eq ▸ hz₂).symm
  let T := Walk.cons hz₂' A₂
  have hT_path : T.IsPath := (Walk.cons_isPath_iff hz₂' A₂).mpr
    ⟨hA₂_path, fun hmem ↦ Set.disjoint_left.mp hdisjU' (hQ'U' z₂ Q'.end_mem_support) (hA₂_c _ hmem)⟩
  let M := Q'.append T
  have hM_path : M.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hQ', hT_path.tail, fun z hzQ' hzA₂ ↦
      Set.disjoint_left.mp hdisjU' (hQ'U' z hzQ') (hA₂_c z (by simpa [T] using hzA₂))⟩
  let B := Walk.cons hz₁ M
  have hB_path : B.IsPath := (Walk.cons_isPath_iff hz₁ M).mpr
    ⟨hM_path, fun hmem ↦ by
      rw [Walk.mem_support_append_iff] at hmem
      rcases hmem with hQ'm | hTm
      · exact Set.disjoint_left.mp hdisjU' (hQ'U' _ hQ'm) (c.getVert_mem_support _)
      · simp only [T, Walk.support_cons, List.mem_cons] at hTm
        rcases hTm with heq | hA₂m
        · exact Set.disjoint_left.mp hdisjU' (hQ'U' z₂ Q'.end_mem_support)
            (heq ▸ c.getVert_mem_support _)
        · exact hA_disj A₁.start_mem_support hA₂m⟩
  let P := A₁.reverse.append B
  have hP_path : P.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hA₁_path.reverse, hB_path.tail, fun z hz₁ hzM ↦ by
      have hzA₁ : z ∈ A₁.support := by simpa using hz₁
      have hzM' : z ∈ M.support := by simpa [B] using hzM
      rw [Walk.mem_support_append_iff] at hzM'
      rcases hzM' with hzQ' | hzT
      · exact Set.disjoint_left.mp hdisjU' (hQ'U' z hzQ') (hA₁_c z hzA₁)
      · simp only [T, Walk.support_cons, List.mem_cons] at hzT
        rcases hzT with heq | hzA₂
        · exact Set.disjoint_left.mp hdisjU' (hQ'U' z₂ Q'.end_mem_support) (heq ▸ hA₁_c z hzA₁)
        · exact hA_disj hzA₁ hzA₂⟩
  have hPQ : P.support.Disjoint Q.reverse.support := fun z hzP hzQ ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hzQ
    have hzU : z ∈ U := hQU z hzQ
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzP
    rcases hzP with hzA₁ | hzB
    · exact Set.disjoint_left.mp hdisjU hzU (hA₁_c z hzA₁)
    · simp only [B, M, T, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff] at hzB
      rcases hzB with rfl | hzQ' | heq | hzA₂
      · exact Set.disjoint_left.mp hdisjU hzU (c.getVert_mem_support _)
      · exact Set.disjoint_left.mp hUU' hzU (hQ'U' z hzQ')
      · exact Set.disjoint_left.mp hUU' hzU (heq ▸ hQ'U' z₂ Q'.end_mem_support)
      · exact Set.disjoint_left.mp hdisjU hzU (hA₂_c z hzA₂)
  have hne_edge : s(c.getVert b, w₂) ≠ s(w₁, c.getVert a) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hbw₁, -⟩ | ⟨hba, -⟩
    · exact Set.disjoint_left.mp hdisjU (hQU w₁ Q.start_mem_support)
        (hbw₁ ▸ c.getVert_mem_support b)
    · exact hab (hc.getVert_injOn' ha hb hba.symm)
  let C' := Walk.cons hw₂ (Q.reverse.append (Walk.cons hw₁.symm P.reverse))
  have hlen_le := hmax _ C'
    (hP_path.isCycle_cons_append_cons_reverse hQ.reverse hPQ hw₂ hw₁.symm hne_edge)
  simp only [C', P, B, M, T, A₁, A₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
    Walk.length_copy, hc.arc_length] at hlen_le
  omega

/-- **Cyclic run-exit lemma**: if `A` is a nonempty proper subset of a subset `X ⊆ V(c)` along a
cycle `c`, then there is an index `a < c.length` with `c.getVert a ∈ A` whose next `X`-vertex
forward along `c` lies in `X \ A`. -/
theorem IsCycle.exists_next_notMem_of_ssubset (hc : c.IsCycle) {X A : Set V}
    (hX : X ⊆ {x | x ∈ c.support}) (hAX : A ⊆ X)
    (hAne : A.Nonempty) (hXdiff : (X \ A).Nonempty) :
    ∃ a < c.length, c.getVert a ∈ A ∧
      ∃ d : ℕ, 1 ≤ d ∧ d < c.length ∧
        c.getVert ((a + d) % c.length) ∈ X \ A ∧
        ∀ j : ℕ, 1 ≤ j → j < d → c.getVert ((a + j) % c.length) ∉ X := by
  classical
  have hL := hc.three_le_length
  obtain ⟨x₀, hx₀A⟩ := hAne
  obtain ⟨y₀, hy₀X, hy₀nA⟩ := hXdiff
  obtain ⟨a₀, ha₀, rfl⟩ := hc.exists_getVert_eq (hX (hAX hx₀A))
  obtain ⟨b₀, hb₀, rfl⟩ := hc.exists_getVert_eq (hX hy₀X)
  have hab : a₀ ≠ b₀ := fun heq ↦ hy₀nA (heq ▸ hx₀A)
  let k₀ := (b₀ + c.length - a₀) % c.length
  have hk₀_pos : 1 ≤ k₀ := mod_sub_pos ha₀ hb₀ hab
  have hk₀_lt : k₀ < c.length := Nat.mod_lt _ (by omega)
  have hk₀_mem : c.getVert ((a₀ + k₀) % c.length) ∈ X \ A := by
    rw [mod_add_sub_eq ha₀ hb₀]; exact ⟨hy₀X, hy₀nA⟩
  have hex : ∃ k, 1 ≤ k ∧ c.getVert ((a₀ + k) % c.length) ∈ X \ A := ⟨k₀, hk₀_pos, hk₀_mem⟩
  let k := Nat.find hex
  obtain ⟨hk1, hk_mem⟩ := Nat.find_spec hex
  have hk_le : k ≤ k₀ := Nat.find_min' hex ⟨hk₀_pos, hk₀_mem⟩
  let S : Finset ℕ := (Finset.range k).filter fun m ↦ c.getVert ((a₀ + m) % c.length) ∈ X
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by simpa [Nat.mod_eq_of_lt ha₀] using hAX hx₀A⟩
  let m := S.max' ⟨0, h0S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmS
  obtain ⟨hm_lt, hmX⟩ := hmS
  have hmA : c.getVert ((a₀ + m) % c.length) ∈ A := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simpa [hm0, Nat.mod_eq_of_lt ha₀] using hx₀A
    · by_contra hnotA
      exact Nat.find_min hex hm_lt ⟨hmpos, hmX, hnotA⟩
  refine ⟨(a₀ + m) % c.length, Nat.mod_lt _ (by omega), hmA, k - m, by omega, by omega, ?_, ?_⟩
  · rwa [Nat.mod_add_mod, show a₀ + m + (k - m) = a₀ + k by omega]
  · intro j hj1 hjd hmemX
    have hmj_lt : m + j < k := by omega
    have hmjS : m + j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨hmj_lt, ?_⟩
      rwa [Nat.mod_add_mod, Nat.add_assoc] at hmemX
    have hle := Finset.le_max' S (m + j) hmjS
    omega

end ExternalPathAndSplicing

end Walk

/-! ### 2. Minimum-Component-Order Extremal Longest Cycles -/

section MinCompLongestCycle

/-- A cycle `c` and a connected component `K` of `G - V(c)` form a **minimum-component-order
longest cycle** if `c` has maximum length among all cycles of `G`, and `|V(K)|` is minimum among
all components of `G - V(c')` over all maximum-length cycles `c'` of `G`. -/
def IsMinCompLongestCycle {V : Type*} (G : SimpleGraph V) {u : V} (c : G.Walk u u)
    (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) : Prop :=
  c.IsCycle ∧
    (∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) ∧
    ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length = c.length →
      ∀ (K' : (G.induce {x | x ∈ c'.support}ᶜ).ConnectedComponent),
        (c.componentVerts K).ncard ≤ (c'.componentVerts K').ncard

/-- Definitional expansion of `SimpleGraph.IsMinCompLongestCycle`. -/
theorem isMinCompLongestCycle_def {V : Type*} (G : SimpleGraph V) {u : V} (c : G.Walk u u)
    (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent) :
    G.IsMinCompLongestCycle c K =
      (c.IsCycle ∧
        (∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) ∧
        ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length = c.length →
          ∀ (K' : (G.induce {x | x ∈ c'.support}ᶜ).ConnectedComponent),
            (c.componentVerts K).ncard ≤ (c'.componentVerts K').ncard) := by rfl

/-- Characterization of `SimpleGraph.IsMinCompLongestCycle`. -/
@[simp]
theorem isMinCompLongestCycle_iff {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent} :
    G.IsMinCompLongestCycle c K ↔
      c.IsCycle ∧
        (∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length) ∧
        ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length = c.length →
          ∀ (K' : (G.induce {x | x ∈ c'.support}ᶜ).ConnectedComponent),
            (c.componentVerts K).ncard ≤ (c'.componentVerts K').ncard := by rfl

/-- Every finite non-Hamiltonian simple graph containing at least one cycle admits a
minimum-component-order longest cycle. -/
theorem exists_isMinCompLongestCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcyc : ∃ (u : V) (c : G.Walk u u), c.IsCycle)
    (hnot : ¬ G.IsHamiltonian) :
    ∃ (u : V) (c : G.Walk u u) (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent),
      G.IsMinCompLongestCycle c K := by
  classical
  obtain ⟨u₀, c₀, hc₀, hmax₀⟩ := exists_isCycle_forall_isCycle_length_le hcyc
  have hex_off : ∃ w₀ : V, w₀ ∉ c₀.support := by
    by_contra! hall
    exact hnot (Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc₀, hall⟩
      |>.isHamiltonian)
  obtain ⟨w₀, hw₀⟩ := hex_off
  let K₀ : (G.induce {x | x ∈ c₀.support}ᶜ).ConnectedComponent :=
    (G.induce {x | x ∈ c₀.support}ᶜ).connectedComponentMk ⟨w₀, hw₀⟩
  let P : ℕ → Prop := fun m ↦
    ∃ (u : V) (c : G.Walk u u) (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent),
      c.IsCycle ∧ c.length = c₀.length ∧ (c.componentVerts K).ncard = m
  have hexP : ∃ m, P m := ⟨(c₀.componentVerts K₀).ncard, u₀, c₀, K₀, hc₀, rfl, rfl⟩
  obtain ⟨u, c, K, hc, hlen, hcard⟩ := Nat.find_spec hexP
  refine ⟨u, c, K, hc, fun v c' hc' ↦ hlen ▸ hmax₀ v c' hc', fun v c' hc' hlen' K' ↦ ?_⟩
  rw [hcard]
  exact Nat.find_min' hexP ⟨v, c', K', hc', hlen'.trans hlen, rfl⟩

end MinCompLongestCycle

/-! ### 3. Toughness Cutset Lower Bounds for Prefix Families -/

section ToughnessCutsetBounds

private lemma mem_support_map_induce {V : Type*} {G : SimpleGraph V} {T : Set V}
    {a b : ↑T} (p : (G.induce T).Walk a b) {z : V}
    (hz : z ∈ (p.map (Embedding.induce T).toHom).support) : z ∈ T := by
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, _, rfl⟩ := hz
  exact y.property

/-- **General toughness cutset lower bound**: if `G` is `t`-tough (`0 ≤ t`) and `U : ι → Set V`
is a finite family of at least two nonempty, pairwise disjoint vertex sets with no edges between
distinct blocks, then `t * |ι| + ∑ i, |U i| ≤ |V|`. -/
theorem card_ge_of_isTough_of_pairwise_no_adj {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t) (htough : G.IsTough t)
    (hι : 2 ≤ Fintype.card ι) {U : ι → Set V}
    (hne : ∀ i : ι, (U i).Nonempty)
    (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hnoadj : ∀ i j : ι, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, ¬ G.Adj x y) :
    t * (Fintype.card ι : ℝ) + ∑ i : ι, ((U i).ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
  classical
  let W : Set V := ⋃ i : ι, U i
  let S : Set V := Wᶜ
  have hSc : Sᶜ = W := compl_compl W
  choose rep hrep using hne
  have hrepW : ∀ i : ι, rep i ∈ Sᶜ := fun i ↦ by rw [hSc]; exact Set.mem_iUnion.mpr ⟨i, hrep i⟩
  let f : ι → (G.induce Sᶜ).ConnectedComponent :=
    fun i ↦ (G.induce Sᶜ).connectedComponentMk ⟨rep i, hrepW i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨p⟩ := ConnectedComponent.exact hij
    let q : G.Walk (rep i) (rep j) := p.map (Embedding.induce Sᶜ).toHom
    have hqW : ∀ z ∈ q.support, z ∈ W := fun _ hz ↦ hSc ▸ mem_support_map_induce p hz
    have hrepj_not : rep j ∉ U i := Set.disjoint_right.mp (hdisj hne_ij) (hrep j)
    obtain ⟨d, hd, hfst, hsnd⟩ := q.exists_boundary_dart (U i) (hrep i) hrepj_not
    have hsndW : d.snd ∈ W := hqW d.snd (q.dart_snd_mem_support_of_mem_darts hd)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hsndW
    have hik : i ≠ k := fun heq ↦ hsnd (heq ▸ hk)
    exact hnoadj i k hik d.fst hfst d.snd hk d.adj
  have hcard_le : Fintype.card ι ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf_inj
  have hS_ge : t * (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) ≤ (S.ncard : ℝ) :=
    (isTough_iff.mp htough) S (hι.trans hcard_le)
  have ht_le : t * (Fintype.card ι : ℝ) ≤ (S.ncard : ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) ht).trans hS_ge
  have hW_finset : W.toFinset = Finset.univ.biUnion fun i : ι ↦ (U i).toFinset := by
    ext x; simp [W]
  have hW_ncard : W.ncard = ∑ i : ι, (U i).ncard := by
    have h1 : W.ncard = W.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [h1, hW_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    · intro i _ j _ hij
      change Disjoint (U i).toFinset (U j).toFinset
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact Set.disjoint_left.mp (hdisj hij) (Set.mem_toFinset.mp hxi) (Set.mem_toFinset.mp hxj)
  have hsum_nat : W.ncard + S.ncard = Fintype.card V := by
    simpa [S, Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl W
  have hsum_real : (∑ i : ι, ((U i).ncard : ℝ)) + (S.ncard : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast (hW_ncard ▸ hsum_nat)
  linarith

section PrefixCutHelpers

private lemma ncard_support_of_isPath {V : Type*} {G : SimpleGraph V} {w₁ w₂ : V}
    {Q : G.Walk w₁ w₂} (hQ : Q.IsPath) :
    ({z : V | z ∈ Q.support} : Set V).ncard = Q.length + 1 := by
  classical
  have hcoe : (Q.support.toFinset : Set V) = {z : V | z ∈ Q.support} := by
    ext z; simp
  rw [← hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hQ.support_nodup,
    Walk.length_support]

private lemma disjoint_componentVerts_of_ne {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} {K₁ K₂ : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hne : K₁ ≠ K₂) : Disjoint (c.componentVerts K₁) (c.componentVerts K₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨hw_c, h1⟩ := Walk.mem_componentVerts_iff.mp hw₁
  obtain ⟨_, h2⟩ := Walk.mem_componentVerts_iff.mp hw₂
  exact hne (h1.symm.trans h2)

private lemma not_adj_componentVerts_of_ne {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} {K₁ K₂ : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hne : K₁ ≠ K₂) {x y : V} (hx : x ∈ c.componentVerts K₁) (hy : y ∈ c.componentVerts K₂) :
    ¬ G.Adj x y := fun hadj ↦ by
  obtain ⟨hx_c, h1⟩ := Walk.mem_componentVerts_iff.mp hx
  obtain ⟨hy_c, h2⟩ := Walk.mem_componentVerts_iff.mp hy
  have hadj' : (G.induce {z | z ∈ c.support}ᶜ).Adj ⟨x, hx_c⟩ ⟨y, hy_c⟩ := hadj
  exact hne (h1.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj').trans h2))

private lemma exists_path_in_componentVerts {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ c.componentVerts K) (hw₂ : w₂ ∈ c.componentVerts K) :
    ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ ∀ z ∈ Q.support, z ∈ c.componentVerts K := by
  obtain ⟨q, hq⟩ := (c.preconnected_induce_componentVerts K ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩).exists_isPath
  let emb : G.induce (c.componentVerts K) ↪g G := Embedding.induce _
  exact ⟨q.map emb.toHom, hq.map emb.injective, fun _ hz ↦ mem_support_map_induce q hz⟩

private lemma false_of_splice_nonempty_diff {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    {a b r s : ℕ} {w₁ w₂ : V} {Q : G.Walk w₁ w₂}
    (hQ : Q.IsPath) (hQH : ∀ z ∈ Q.support, z ∈ c.componentVerts K)
    {vC : V} {C' : G.Walk vC vC} (hC' : C'.IsCycle) (hC'len : C'.length = c.length)
    (hC'supp : ∀ z : V, z ∈ C'.support ↔
      z ∈ Q.support ∨
        (z ∈ c.support ∧
          (∀ j : ℕ, 1 ≤ j → j < r → z ≠ c.getVert ((a + j) % c.length)) ∧
          (∀ j : ℕ, 1 ≤ j → j < s → z ≠ c.getVert ((b + j) % c.length))))
    (hnot_a : ∀ j : ℕ, 1 ≤ j → j < r →
      c.getVert ((a + j) % c.length) ∉ c.cycleAttachSet (c.componentVerts K))
    (hnot_b : ∀ j : ℕ, 1 ≤ j → j < s →
      c.getVert ((b + j) % c.length) ∉ c.cycleAttachSet (c.componentVerts K))
    {y : V} (hyH : y ∈ c.componentVerts K) (hyQ : y ∉ Q.support) : False := by
  have hy_c : y ∉ c.support := Set.disjoint_left.mp (c.disjoint_componentVerts_support K) hyH
  have hyC' : y ∉ C'.support := by
    rw [hC'supp]; rintro (h | ⟨hc', -⟩); exacts [hyQ h, hy_c hc']
  let Ky : (G.induce {z | z ∈ C'.support}ᶜ).ConnectedComponent :=
    (G.induce {z | z ∈ C'.support}ᶜ).connectedComponentMk ⟨y, hyC'⟩
  have hsub : C'.componentVerts Ky ⊆ c.componentVerts K \ {z : V | z ∈ Q.support} := by
    intro z hz
    obtain ⟨hzC', hmk⟩ := Walk.mem_componentVerts_iff.mp hz
    have hzQ : z ∉ Q.support := fun h ↦ hzC' ((hC'supp z).mpr (.inl h))
    refine ⟨?_, hzQ⟩
    by_contra hzH
    obtain ⟨p⟩ := ConnectedComponent.exact hmk.symm
    let q : G.Walk y z := p.map (Embedding.induce _).toHom
    have hqC' : ∀ w ∈ q.support, w ∉ C'.support := fun _ hw ↦ mem_support_map_induce p hw
    obtain ⟨d, hd, hfstH, hsndH⟩ := q.exists_boundary_dart (c.componentVerts K) hyH hzH
    have hsndC' : d.snd ∉ C'.support := hqC' d.snd (q.dart_snd_mem_support_of_mem_darts hd)
    by_cases hsnd_c : d.snd ∈ c.support
    · have hnot := mt (hC'supp d.snd).mpr hsndC'
      push Not at hnot
      obtain ⟨_, hfail⟩ := hnot
      have hfail' := hfail hsnd_c
      by_cases ha_all : ∀ j : ℕ, 1 ≤ j → j < r → d.snd ≠ c.getVert ((a + j) % c.length)
      · obtain ⟨j, hj1, hjs, heq⟩ := hfail' ha_all
        exact hnot_b j hj1 hjs (Walk.mem_cycleAttachSet_iff.mpr
          ⟨heq ▸ hsnd_c, d.fst, hfstH, heq ▸ d.adj.symm⟩)
      · push Not at ha_all
        obtain ⟨j, hj1, hjr, heq⟩ := ha_all
        exact hnot_a j hj1 hjr (Walk.mem_cycleAttachSet_iff.mpr
          ⟨heq ▸ hsnd_c, d.fst, hfstH, heq ▸ d.adj.symm⟩)
    · obtain ⟨hfst_c, hfstK⟩ := Walk.mem_componentVerts_iff.mp hfstH
      have hadj_ind : (G.induce {w | w ∈ c.support}ᶜ).Adj ⟨d.fst, hfst_c⟩ ⟨d.snd, hsnd_c⟩ := d.adj
      have hsndK : (G.induce {w | w ∈ c.support}ᶜ).connectedComponentMk ⟨d.snd, hsnd_c⟩ = K :=
        hfstK ▸ (ConnectedComponent.connectedComponentMk_eq_of_adj hadj_ind).symm
      exact hsndH (Walk.mem_componentVerts_iff.mpr ⟨hsnd_c, hsndK⟩)
  have hQsub : {z : V | z ∈ Q.support} ⊆ c.componentVerts K := fun z hz ↦ hQH z hz
  have hQcard : ({z : V | z ∈ Q.support} : Set V).ncard = Q.length + 1 :=
    ncard_support_of_isPath hQ
  have hdiff : (c.componentVerts K \ {z : V | z ∈ Q.support}).ncard +
      ({z : V | z ∈ Q.support} : Set V).ncard = (c.componentVerts K).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hQsub (Set.toFinite _)
  have hle1 : (C'.componentVerts Ky).ncard ≤
      (c.componentVerts K \ {z : V | z ∈ Q.support}).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 : (c.componentVerts K).ncard ≤ (C'.componentVerts Ky).ncard :=
    hmin.2.2 _ C' hC' hC'len Ky
  omega

private lemma ncard_prefix_eq {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (a m : ℕ) (hm : m < c.length) :
    ({v : V | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ v = c.getVert ((a + j) % c.length)} : Set V).ncard = m := by
  have hL := hc.three_le_length
  let f : Fin m → V := fun j ↦ c.getVert ((a + (j.val + 1)) % c.length)
  have hrange : Set.range f =
      {v : V | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ v = c.getVert ((a + j) % c.length)} := by
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j + 1, by omega, by omega, rfl⟩
    · rintro ⟨j, hj1, hjm, rfl⟩
      refine ⟨⟨j - 1, by omega⟩, ?_⟩
      dsimp only; congr 2; omega
  have hinj : Function.Injective f := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hmod : (a + (i + 1)) % c.length = (a + (j + 1)) % c.length :=
      Walk.mod_eq_of_getVert_mod_eq hc heq
    rcases le_total (i + 1) (j + 1) with hle | hle
    · have := Walk.eq_of_add_mod_eq hle (by omega) hmod
      exact Fin.ext (by dsimp only; omega)
    · have := Walk.eq_of_add_mod_eq hle (by omega) hmod.symm
      exact Fin.ext (by dsimp only; omega)
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

end PrefixCutHelpers

/-- **Toughness prefix-cutset lower bound**: let `(c, K)` be a minimum-component-order longest
cycle in a `t`-tough finite graph `G` (`0 ≤ t`), and let `X' ⊆ N_C(K)` be a nonempty attachment
subset such that every `x ∈ X'` has a `p`-vertex forward gap free of `N_C(K)` along `c` and every
distinct pair in `X'` is joined by an internal path of order at least `p` in `K`
(`2 ≤ p ≤ |V(K)|`). Then
`t * (|X'| + 1) + |V(K)| + |X'| * ⌊(p + 2) / 2⌋ ≤ |V(G)|`. -/
theorem card_ge_of_isTough_of_prefixFamily {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t) (htough : G.IsTough t)
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    {X' : Finset V} (hX'_sub : (X' : Set V) ⊆ c.cycleAttachSet (c.componentVerts K))
    (hX'_ne : X'.Nonempty)
    {p : ℕ} (hp2 : 2 ≤ p) (hph : p ≤ (c.componentVerts K).ncard)
    (hgap : ∀ x ∈ X', ∀ a < c.length, c.getVert a = x →
      ∀ j : ℕ, 1 ≤ j → j ≤ p →
        c.getVert ((a + j) % c.length) ∉ c.cycleAttachSet (c.componentVerts K))
    (hpath : ∀ x₁ ∈ X', ∀ x₂ ∈ X', x₁ ≠ x₂ →
      ∃ w₁ ∈ c.componentVerts K, ∃ w₂ ∈ c.componentVerts K,
        G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ ∧
        ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ c.componentVerts K) ∧
          p ≤ Q.length + 1) :
    t * ((X'.card : ℝ) + 1) + ((c.componentVerts K).ncard : ℝ) +
      (X'.card : ℝ) * ((((p + 2) / 2 : ℕ) : ℝ)) ≤ (Fintype.card V : ℝ) := by
  classical
  have hc : c.IsCycle := hmin.1
  have hmax := hmin.2.1
  have hL := hc.three_le_length
  let H : Set V := c.componentVerts K
  let k : ℕ := (p + 2) / 2
  have hk2 : 2 ≤ k := by omega
  have hkp : k ≤ p := by omega
  have h2k_le : 2 * k ≤ p + 2 := by omega
  have hp_lt_L : p < c.length := by
    obtain ⟨x₀, hx₀⟩ := hX'_ne
    obtain ⟨a₀, ha₀, hax₀⟩ := hc.exists_getVert_eq (c.cycleAttachSet_subset_support _ (hX'_sub hx₀))
    by_contra hle
    have hnot := hgap x₀ hx₀ a₀ ha₀ hax₀ c.length (by omega) (by omega)
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha₀, hax₀] at hnot
    exact hnot (hX'_sub hx₀)
  have hex_idx : ∀ x : X', ∃ a < c.length, c.getVert a = x.val := fun x ↦
    hc.exists_getVert_eq (c.cycleAttachSet_subset_support _ (hX'_sub x.property))
  choose idx hidx_lt hidx_eq using hex_idx
  have hidx_inj : Function.Injective idx := fun x₁ x₂ heq ↦
    Subtype.ext (by rw [← hidx_eq x₁, ← hidx_eq x₂, heq])
  have hdist_ge : ∀ x₁ x₂ : X', x₁ ≠ x₂ → p + 1 ≤ (idx x₂ + c.length - idx x₁) % c.length := by
    intro x₁ x₂ hne
    have hab : idx x₁ ≠ idx x₂ := fun h ↦ hne (hidx_inj h)
    let d := (idx x₂ + c.length - idx x₁) % c.length
    have hd_pos : 1 ≤ d := Walk.mod_sub_pos (hidx_lt x₁) (hidx_lt x₂) hab
    by_contra hlt
    have hnot := hgap x₁.val x₁.property (idx x₁) (hidx_lt x₁) (hidx_eq x₁) d hd_pos (by omega)
    rw [Walk.mod_add_sub_eq (hidx_lt x₁) (hidx_lt x₂), hidx_eq x₂] at hnot
    exact hnot (hX'_sub x₂.property)
  let P : X' → Set V := fun x ↦
    {v : V | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ v = c.getVert ((idx x + j) % c.length)}
  let Pm : X' → Set V := fun x ↦
    {v : V | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k - 1 ∧ v = c.getVert ((idx x + j) % c.length)}
  have hPm_sub_P : ∀ x : X', Pm x ⊆ P x := fun x v ⟨j, hj1, hjk, hv⟩ ↦ ⟨j, hj1, by omega, hv⟩
  have hP_sub_c : ∀ x : X', P x ⊆ {v | v ∈ c.support} := fun x v ⟨_, _, _, hv⟩ ↦
    hv ▸ c.getVert_mem_support _
  have hP_not_attach : ∀ x : X', ∀ v ∈ P x, v ∉ c.cycleAttachSet H := by
    rintro x v ⟨j, hj1, hjk, rfl⟩
    exact hgap x.val x.property (idx x) (hidx_lt x) (hidx_eq x) j hj1 (by omega)
  have hP_disj : ∀ x₁ x₂ : X', x₁ ≠ x₂ → Disjoint (P x₁) (P x₂) := by
    intro x₁ x₂ hne
    rw [Set.disjoint_left]
    intro v ⟨j₁, hj₁1, hj₁k, hv₁⟩ ⟨j₂, hj₂1, hj₂k, hv₂⟩
    have hab : idx x₁ ≠ idx x₂ := fun h ↦ hne (hidx_inj h)
    let d := (idx x₂ + c.length - idx x₁) % c.length
    have hd_ge : p + 1 ≤ d := hdist_ge x₁ x₂ hne
    have hcd_ge : p + 1 ≤ c.length - d := by
      rw [← Walk.mod_sub_compl_eq (hidx_lt x₁) (hidx_lt x₂) hab]; exact hdist_ge x₂ x₁ hne.symm
    have hmod_x₂ : (idx x₂ + j₂) % c.length = (idx x₁ + (d + j₂)) % c.length := by
      rw [← Walk.mod_add_sub_eq (hidx_lt x₁) (hidx_lt x₂), Nat.mod_add_mod, Nat.add_assoc]
    have hmod := Walk.mod_eq_of_getVert_mod_eq hc (hv₁.symm.trans hv₂)
    rw [hmod_x₂] at hmod
    have := Walk.eq_of_add_mod_eq (by omega) (by omega) hmod
    omega
  let IsBad : X' → Prop := fun x ↦
    ∃ K' : (G.induce {z | z ∈ c.support}ᶜ).ConnectedComponent,
      K' ≠ K ∧ ∃ v ∈ Pm x, ∃ w ∈ c.componentVerts K', G.Adj v w
  let U : Option X' → Set V := fun o ↦
    match o with
    | none => H
    | some x =>
      if h : IsBad x then Pm x ∪ c.componentVerts h.choose else P x
  have hbad_edge : ∀ x₁ x₂ : X', x₁ ≠ x₂ →
      ∀ (K' : (G.induce {z | z ∈ c.support}ᶜ).ConnectedComponent), K' ≠ K →
      (∃ v₂ ∈ Pm x₂, ∃ z₂ ∈ c.componentVerts K', G.Adj v₂ z₂) →
      ∀ v₁ ∈ P x₁, ∀ z₁ ∈ c.componentVerts K', ¬ G.Adj v₁ z₁ := by
    rintro x₁ x₂ hne K' hK'ne ⟨v₂, ⟨s, hs1, hsk, rfl⟩, z₂, hz₂K', hadj₂⟩
      v₁ ⟨r, hr1, hrk, rfl⟩ z₁ hz₁K' hadj₁
    have hab : idx x₁ ≠ idx x₂ := fun h ↦ hne (hidx_inj h)
    let d := (idx x₂ + c.length - idx x₁) % c.length
    have hd_ge : p + 1 ≤ d := hdist_ge x₁ x₂ hne
    have hcd_ge : p + 1 ≤ c.length - d := by
      rw [← Walk.mod_sub_compl_eq (hidx_lt x₁) (hidx_lt x₂) hab]; exact hdist_ge x₂ x₁ hne.symm
    obtain ⟨w₁, hw₁H, w₂, hw₂H, hadj_x₁, hadj_x₂, Q, hQ, hQH, hQlen⟩ :=
      hpath x₁.val x₁.property x₂.val x₂.property (Subtype.coe_ne_coe.mpr hne)
    rw [← hidx_eq x₁] at hadj_x₁
    rw [← hidx_eq x₂] at hadj_x₂
    obtain ⟨Q', hQ', hQ'K'⟩ := exists_path_in_componentVerts K' hz₁K' hz₂K'
    have hle := hc.splice_crossPath hmax (c.disjoint_componentVerts_support K)
      (c.disjoint_componentVerts_support K') (disjoint_componentVerts_of_ne hK'ne.symm)
      (hidx_lt x₁) (hidx_lt x₂) hab hadj_x₁ hadj_x₂ hQ hQH
      hr1 hs1 (by omega) (by omega) hadj₁ hadj₂ hQ' hQ'K'
    omega
  have hno_P_edge : ∀ x₁ x₂ : X', x₁ ≠ x₂ →
      ∀ v₁ ∈ P x₁, ∀ v₂ ∈ P x₂,
        (IsBad x₁ → v₁ ∈ Pm x₁) → (IsBad x₂ → v₂ ∈ Pm x₂) → ¬ G.Adj v₁ v₂ := by
    intro x₁ x₂ hne v₁ hv₁ v₂ hv₂ hbad₁ hbad₂ hadj
    have hab : idx x₁ ≠ idx x₂ := fun h ↦ hne (hidx_inj h)
    let d := (idx x₂ + c.length - idx x₁) % c.length
    have hd_ge : p + 1 ≤ d := hdist_ge x₁ x₂ hne
    have hcd_ge : p + 1 ≤ c.length - d := by
      rw [← Walk.mod_sub_compl_eq (hidx_lt x₁) (hidx_lt x₂) hab]; exact hdist_ge x₂ x₁ hne.symm
    obtain ⟨r, hr1, hrk, rfl⟩ := hv₁
    obtain ⟨s, hs1, hsk, rfl⟩ := hv₂
    obtain ⟨w₁, hw₁H, w₂, hw₂H, hadj_x₁, hadj_x₂, Q, hQ, hQH, hQlen⟩ :=
      hpath x₁.val x₁.property x₂.val x₂.property (Subtype.coe_ne_coe.mpr hne)
    rw [← hidx_eq x₁] at hadj_x₁
    rw [← hidx_eq x₂] at hadj_x₂
    obtain ⟨C', hC', hC'len, hC'supp⟩ := hc.splice_crossEdge (c.disjoint_componentVerts_support K)
      (hidx_lt x₁) (hidx_lt x₂) hab hadj_x₁ hadj_x₂ hQ hQH hr1 hs1 (by omega) (by omega) hadj
    have hC'le : C'.length ≤ c.length := hmax _ C' hC'
    have hr_eq : r = k := by omega
    have hs_eq : s = k := by omega
    have hQlen_eq : Q.length + 1 = p := by omega
    have hC'len_eq : C'.length = c.length := by omega
    have h2k_eq : 2 * k = p + 2 := by omega
    have hnotBad₁ : ¬ IsBad x₁ := fun hb₁ ↦ by
      obtain ⟨r', hr'1, hr'k, heq⟩ := hbad₁ hb₁
      have hmod := Walk.mod_eq_of_getVert_mod_eq hc heq
      have := Walk.eq_of_add_mod_eq (by omega) (by omega) hmod.symm
      omega
    by_cases hex_y : ∃ y ∈ H, y ∉ Q.support
    · obtain ⟨y, hyH, hyQ⟩ := hex_y
      exact false_of_splice_nonempty_diff hmin hQ hQH hC' hC'len_eq hC'supp
        (fun j hj1 hjr ↦
          hgap x₁.val x₁.property (idx x₁) (hidx_lt x₁) (hidx_eq x₁) j hj1 (by omega))
        (fun j hj1 hjs ↦
          hgap x₂.val x₂.property (idx x₂) (hidx_lt x₂) (hidx_eq x₂) j hj1 (by omega))
        hyH hyQ
    · push Not at hex_y
      have hH_sub_Q : H ⊆ {z : V | z ∈ Q.support} := fun y hy ↦ hex_y y hy
      have hH_le_p : H.ncard ≤ p := by
        have h1 := Set.ncard_le_ncard hH_sub_Q (Set.toFinite _)
        rw [ncard_support_of_isPath hQ] at h1
        omega
      have hH_eq_p : H.ncard = p := le_antisymm hH_le_p hph
      let v₀ := c.getVert ((idx x₁ + 1) % c.length)
      have hv₀Pm : v₀ ∈ Pm x₁ := ⟨1, le_rfl, by omega, rfl⟩
      have hv₀C' : v₀ ∉ C'.support := by
        rw [hC'supp]
        rintro (hv₀Q | ⟨-, hnot_a, -⟩)
        · exact Set.disjoint_left.mp (c.disjoint_componentVerts_support K) (hQH v₀ hv₀Q)
            (c.getVert_mem_support _)
        · exact hnot_a 1 le_rfl (by omega) rfl
      let K₀ : (G.induce {z | z ∈ C'.support}ᶜ).ConnectedComponent :=
        (G.induce {z | z ∈ C'.support}ᶜ).connectedComponentMk ⟨v₀, hv₀C'⟩
      have hK₀_sub : C'.componentVerts K₀ ⊆ Pm x₁ := by
        intro z hz
        by_contra hzPm
        obtain ⟨hzC', hmk⟩ := Walk.mem_componentVerts_iff.mp hz
        obtain ⟨p'⟩ := ConnectedComponent.exact hmk.symm
        let q' : G.Walk v₀ z := p'.map (Embedding.induce _).toHom
        have hq'C' : ∀ w ∈ q'.support, w ∉ C'.support := fun _ hw ↦ mem_support_map_induce p' hw
        obtain ⟨dt, hdt, hfstPm, hsndPm⟩ := q'.exists_boundary_dart (Pm x₁) hv₀Pm hzPm
        have hsndC' : dt.snd ∉ C'.support := hq'C' dt.snd (q'.dart_snd_mem_support_of_mem_darts hdt)
        by_cases hsnd_c : dt.snd ∈ c.support
        · have hnot := mt (hC'supp dt.snd).mpr hsndC'
          push Not at hnot
          have hfail := hnot.2 hsnd_c
          have hnot_a : ∀ j : ℕ, 1 ≤ j → j < r → dt.snd ≠ c.getVert ((idx x₁ + j) % c.length) :=
            fun j hj1 hjr heq ↦ hsndPm ⟨j, hj1, by omega, heq⟩
          obtain ⟨s', hs'1, hs's, hsnd_eq⟩ := hfail hnot_a
          obtain ⟨r', hr'1, hr'k, hfst_eq⟩ := hfstPm
          have hadj' : G.Adj (c.getVert ((idx x₁ + r') % c.length))
              (c.getVert ((idx x₂ + s') % c.length)) := by
            rw [← hfst_eq, ← hsnd_eq]; exact dt.adj
          have hge := hc.add_ge_of_adj_prefix hmax (c.disjoint_componentVerts_support K)
            (hidx_lt x₁) (hidx_lt x₂) hab hadj_x₁ hadj_x₂ hQ hQH
            hr'1 hs'1 (by omega) (by omega) hadj'
          omega
        · let Ksnd : (G.induce {w | w ∈ c.support}ᶜ).ConnectedComponent :=
            (G.induce {w | w ∈ c.support}ᶜ).connectedComponentMk ⟨dt.snd, hsnd_c⟩
          have hKsnd_ne : Ksnd ≠ K := fun heq ↦ by
            have hmemH : dt.snd ∈ H := Walk.mem_componentVerts_iff.mpr ⟨hsnd_c, heq⟩
            exact hsndC' ((hC'supp dt.snd).mpr (.inl (hH_sub_Q hmemH)))
          exact hnotBad₁ ⟨Ksnd, hKsnd_ne, dt.fst, hfstPm, dt.snd,
            Walk.mem_componentVerts_iff.mpr ⟨hsnd_c, rfl⟩, dt.adj⟩
      have hPm_card : (Pm x₁).ncard = k - 1 := ncard_prefix_eq hc (idx x₁) (k - 1) (by omega)
      have hle1 : (C'.componentVerts K₀).ncard ≤ (Pm x₁).ncard :=
        Set.ncard_le_ncard hK₀_sub (Set.toFinite _)
      have hle2 : H.ncard ≤ (C'.componentVerts K₀).ncard :=
        hmin.2.2 _ C' hC' hC'len_eq K₀
      omega
  have hU_ne : ∀ o : Option X', (U o).Nonempty := by
    rintro (rfl | x)
    · exact c.nonempty_componentVerts K
    · dsimp only [U]
      split_ifs with h
      · exact ⟨c.getVert ((idx x + 1) % c.length), .inl ⟨1, le_rfl, by omega, rfl⟩⟩
      · exact ⟨c.getVert ((idx x + 1) % c.length), ⟨1, le_rfl, by omega, rfl⟩⟩
  have hU_disj_H : ∀ x : X', Disjoint H (U (some x)) := by
    intro x
    dsimp only [U]
    split_ifs with h
    · exact Set.disjoint_union_right.mpr
        ⟨(c.disjoint_componentVerts_support K).mono_right ((hPm_sub_P x).trans (hP_sub_c x)),
          disjoint_componentVerts_of_ne h.choose_spec.1.symm⟩
    · exact (c.disjoint_componentVerts_support K).mono_right (hP_sub_c x)
  have hU_noadj_H : ∀ x : X', ∀ y ∈ H, ∀ z ∈ U (some x), ¬ G.Adj y z := by
    intro x y hy z hz hadj
    dsimp only [U] at hz
    split_ifs at hz with h
    · rcases hz with hzPm | hzK'
      · exact hP_not_attach x z (hPm_sub_P x hzPm)
          (Walk.mem_cycleAttachSet_iff.mpr ⟨hP_sub_c x (hPm_sub_P x hzPm), y, hy, hadj.symm⟩)
      · exact not_adj_componentVerts_of_ne h.choose_spec.1.symm hy hzK' hadj
    · exact hP_not_attach x z hz (Walk.mem_cycleAttachSet_iff.mpr ⟨hP_sub_c x hz, y, hy, hadj.symm⟩)
  have hU_disj : Pairwise fun o₁ o₂ : Option X' ↦ Disjoint (U o₁) (U o₂) := by
    rintro (rfl | x₁) (rfl | x₂) hne
    · exact (hne rfl).elim
    · exact hU_disj_H x₂
    · exact (hU_disj_H x₁).symm
    · have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg some h)
      dsimp only [U]
      by_cases h₁ : IsBad x₁ <;> by_cases h₂ : IsBad x₂ <;> simp only [h₁, h₂, ↓reduceDIte]
      · refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩,
          Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
        · exact (hP_disj x₁ x₂ hxne).mono (hPm_sub_P x₁) (hPm_sub_P x₂)
        · exact (c.disjoint_componentVerts_support h₂.choose).symm.mono_left
            ((hPm_sub_P x₁).trans (hP_sub_c x₁))
        · exact (c.disjoint_componentVerts_support h₁.choose).mono_right
            ((hPm_sub_P x₂).trans (hP_sub_c x₂))
        · have hKne : h₁.choose ≠ h₂.choose := fun heq ↦ by
            obtain ⟨_, v₁, hv₁, z₁, hz₁, hadj₁⟩ := h₁.choose_spec
            exact hbad_edge x₁ x₂ hxne h₂.choose h₂.choose_spec.1 h₂.choose_spec.2
              v₁ (hPm_sub_P x₁ hv₁) z₁ (heq ▸ hz₁) hadj₁
          exact disjoint_componentVerts_of_ne hKne
      · exact Set.disjoint_union_left.mpr
          ⟨(hP_disj x₁ x₂ hxne).mono_left (hPm_sub_P x₁),
            (c.disjoint_componentVerts_support h₁.choose).mono_right (hP_sub_c x₂)⟩
      · exact Set.disjoint_union_right.mpr
          ⟨(hP_disj x₁ x₂ hxne).mono_right (hPm_sub_P x₂),
            (c.disjoint_componentVerts_support h₂.choose).symm.mono_left (hP_sub_c x₁)⟩
      · exact hP_disj x₁ x₂ hxne
  have hU_noadj : ∀ o₁ o₂ : Option X', o₁ ≠ o₂ → ∀ v₁ ∈ U o₁, ∀ v₂ ∈ U o₂, ¬ G.Adj v₁ v₂ := by
    rintro (rfl | x₁) (rfl | x₂) hne v₁ hv₁ v₂ hv₂
    · exact (hne rfl).elim
    · exact hU_noadj_H x₂ v₁ hv₁ v₂ hv₂
    · exact fun hadj ↦ hU_noadj_H x₁ v₂ hv₂ v₁ hv₁ hadj.symm
    · have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg some h)
      dsimp only [U] at hv₁ hv₂
      by_cases h₁ : IsBad x₁ <;> by_cases h₂ : IsBad x₂ <;>
        simp only [h₁, h₂, ↓reduceDIte] at hv₁ hv₂
      · rcases hv₁ with hv₁ | hv₁ <;> rcases hv₂ with hv₂ | hv₂
        · exact hno_P_edge x₁ x₂ hxne v₁ (hPm_sub_P x₁ hv₁) v₂ (hPm_sub_P x₂ hv₂)
            (fun _ ↦ hv₁) (fun _ ↦ hv₂)
        · exact hbad_edge x₁ x₂ hxne h₂.choose h₂.choose_spec.1 h₂.choose_spec.2
            v₁ (hPm_sub_P x₁ hv₁) v₂ hv₂
        · exact fun hadj ↦ hbad_edge x₂ x₁ hxne.symm h₁.choose h₁.choose_spec.1 h₁.choose_spec.2
            v₂ (hPm_sub_P x₂ hv₂) v₁ hv₁ hadj.symm
        · have hKne : h₁.choose ≠ h₂.choose := fun heq ↦ by
            obtain ⟨_, v₁', hv₁', z₁', hz₁', hadj₁'⟩ := h₁.choose_spec
            exact hbad_edge x₁ x₂ hxne h₂.choose h₂.choose_spec.1 h₂.choose_spec.2
              v₁' (hPm_sub_P x₁ hv₁') z₁' (heq ▸ hz₁') hadj₁'
          exact not_adj_componentVerts_of_ne hKne hv₁ hv₂
      · rcases hv₁ with hv₁ | hv₁
        · exact hno_P_edge x₁ x₂ hxne v₁ (hPm_sub_P x₁ hv₁) v₂ hv₂
            (fun _ ↦ hv₁) (fun hb₂ ↦ (h₂ hb₂).elim)
        · exact fun hadj ↦ hbad_edge x₂ x₁ hxne.symm h₁.choose h₁.choose_spec.1 h₁.choose_spec.2
            v₂ hv₂ v₁ hv₁ hadj.symm
      · rcases hv₂ with hv₂ | hv₂
        · exact hno_P_edge x₁ x₂ hxne v₁ hv₁ v₂ (hPm_sub_P x₂ hv₂)
            (fun hb₁ ↦ (h₁ hb₁).elim) (fun _ ↦ hv₂)
        · exact hbad_edge x₁ x₂ hxne h₂.choose h₂.choose_spec.1 h₂.choose_spec.2 v₁ hv₁ v₂ hv₂
      · exact hno_P_edge x₁ x₂ hxne v₁ hv₁ v₂ hv₂
          (fun hb₁ ↦ (h₁ hb₁).elim) (fun hb₂ ↦ (h₂ hb₂).elim)
  have hU_card_ge : ∀ x : X', k ≤ (U (some x)).ncard := by
    intro x
    dsimp only [U]
    split_ifs with h
    · have hdisj_union : Disjoint (Pm x) (c.componentVerts h.choose) :=
        (c.disjoint_componentVerts_support h.choose).symm.mono_left
          ((hPm_sub_P x).trans (hP_sub_c x))
      rw [Set.ncard_union_eq hdisj_union (Set.toFinite _) (Set.toFinite _),
        ncard_prefix_eq hc (idx x) (k - 1) (by omega)]
      have hK'_ge : (c.componentVerts K).ncard ≤ (c.componentVerts h.choose).ncard :=
        hmin.2.2 u c hc rfl h.choose
      omega
    · rw [ncard_prefix_eq hc (idx x) k (by omega)]
  have hcard_opt : Fintype.card (Option X') = X'.card + 1 := by simp
  have hι2 : 2 ≤ Fintype.card (Option X') := by
    rw [hcard_opt]; exact Nat.succ_le_succ hX'_ne.card_pos
  have hbound := card_ge_of_isTough_of_pairwise_no_adj ht htough hι2 hU_ne hU_disj hU_noadj
  rw [hcard_opt, Fintype.sum_option] at hbound
  have hsum_ge : (X'.card : ℝ) * (k : ℝ) ≤ ∑ x : X', ((U (some x)).ncard : ℝ) := by
    calc (X'.card : ℝ) * (k : ℝ)
        = ∑ _x : X', (k : ℝ) := by simp
      _ ≤ ∑ x : X', ((U (some x)).ncard : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ Nat.cast_le.mpr (hU_card_ge x)
  push_cast at hbound
  linarith

/-- **Toughness two-step subfamily cutset lower bound**: let `(c, K)` be a
minimum-component-order longest cycle with `3 ≤ |V(K)|` in a `t`-tough finite graph `G`
(`0 ≤ t`), let `X = N_C(K)` be nonempty, and let `Y ⊆ X` be a subfamily such that every `x ∈ Y`
is joined to every other `x' ∈ X` by an internal path of order at least `2` in `K`. Then
`t * (|X| + 1) + |V(K)| + |X| + |Y| ≤ |V(G)|`. -/
theorem card_ge_of_isTough_of_twoStepSubfamily {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t) (htough : G.IsTough t)
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    (hh3 : 3 ≤ (c.componentVerts K).ncard)
    {X : Finset V} (hX_eq : (X : Set V) = c.cycleAttachSet (c.componentVerts K))
    (hX_ne : X.Nonempty)
    {Y : Finset V} (hYX : Y ⊆ X)
    (hpath : ∀ x ∈ Y, ∀ x' ∈ X, x' ≠ x →
      ∃ w₁ ∈ c.componentVerts K, ∃ w₂ ∈ c.componentVerts K,
        G.Adj x w₁ ∧ G.Adj x' w₂ ∧
        ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ c.componentVerts K) ∧
          2 ≤ Q.length + 1) :
    t * ((X.card : ℝ) + 1) + ((c.componentVerts K).ncard : ℝ) +
      (X.card : ℝ) + (Y.card : ℝ) ≤ (Fintype.card V : ℝ) := by
  classical
  have hc : c.IsCycle := hmin.1
  have hmax := hmin.2.1
  have hL := hc.three_le_length
  let H : Set V := c.componentVerts K
  have hX_mem : ∀ x : X, x.val ∈ c.cycleAttachSet H := fun x ↦ hX_eq ▸ x.property
  have hex_idx : ∀ x : X, ∃ a < c.length, c.getVert a = x.val := fun x ↦
    hc.exists_getVert_eq (c.cycleAttachSet_subset_support _ (hX_mem x))
  choose idx hidx_lt hidx_eq using hex_idx
  have hidx_inj : Function.Injective idx := fun x₁ x₂ heq ↦
    Subtype.ext (by rw [← hidx_eq x₁, ← hidx_eq x₂, heq])
  have hsucc_notX : ∀ x : X, c.getVert ((idx x + 1) % c.length) ∉ c.cycleAttachSet H := by
    intro x
    rw [← hc.cycleSucc_getVert (hidx_lt x), hidx_eq x]
    exact hc.cycleSucc_notMem_cycleAttachSet hmax (c.disjoint_componentVerts_support K)
      (c.preconnected_induce_componentVerts K) (hX_mem x)
  have hdist_ge3 : ∀ x : X, x.val ∈ Y → ∀ x' : X, x' ≠ x →
      3 ≤ (idx x' + c.length - idx x) % c.length ∧
      3 ≤ (idx x + c.length - idx x') % c.length := by
    intro x hxY x' hne
    have hab : idx x ≠ idx x' := fun h ↦ hne (hidx_inj h).symm
    obtain ⟨w₁, hw₁H, w₂, hw₂H, hadj₁, hadj₂, Q, hQ, hQH, hQlen⟩ :=
      hpath x.val hxY x'.val x'.property (Subtype.coe_ne_coe.mpr hne)
    rw [← hidx_eq x] at hadj₁
    rw [← hidx_eq x'] at hadj₂
    have h1 := hc.length_ge_of_extPath hmax (c.disjoint_componentVerts_support K)
      (hidx_lt x) (hidx_lt x') hab hadj₁ hadj₂ hQ hQH
    have h2 := hc.length_ge_of_extPath hmax (c.disjoint_componentVerts_support K)
      (hidx_lt x') (hidx_lt x) hab.symm hadj₂ hadj₁ hQ.reverse
      (fun z hz ↦ hQH z (by simpa using hz))
    rw [Walk.length_reverse] at h2
    omega
  have hsucc2_notX : ∀ x : X, x.val ∈ Y →
      c.getVert ((idx x + 2) % c.length) ∉ c.cycleAttachSet H := by
    intro x hxY hmem
    have hx'X : c.getVert ((idx x + 2) % c.length) ∈ X := by
      rw [← Finset.mem_coe, hX_eq]; exact hmem
    let x' : X := ⟨c.getVert ((idx x + 2) % c.length), hx'X⟩
    have hne : x' ≠ x := fun heq ↦ by
      have hval : c.getVert ((idx x + 2) % c.length) = c.getVert (idx x % c.length) := by
        rw [Nat.mod_eq_of_lt (hidx_lt x), hidx_eq x]; exact congrArg Subtype.val heq
      have hmod := Walk.mod_eq_of_getVert_mod_eq hc hval
      have := Walk.eq_of_add_mod_eq (L := c.length) (a := idx x) (i := 0) (j := 2)
        (by omega) (by omega) (by simpa using hmod.symm)
      omega
    have hmod_x' : (idx x + 2) % c.length = idx x' := by
      have hval : c.getVert ((idx x + 2) % c.length) = c.getVert (idx x' % c.length) := by
        rw [Nat.mod_eq_of_lt (hidx_lt x'), hidx_eq x']
      have hmod := Walk.mod_eq_of_getVert_mod_eq hc hval
      rwa [Nat.mod_eq_of_lt (hidx_lt x')] at hmod
    have hd3 := (hdist_ge3 x hxY x' hne).1
    have hd_eq : (idx x' + c.length - idx x) % c.length = 2 := by
      have h1 : (idx x + (idx x' + c.length - idx x) % c.length) % c.length =
          (idx x + 2) % c.length := by
        rw [Walk.mod_add_sub_eq (hidx_lt x) (hidx_lt x'), hmod_x']
      have hlt : (idx x' + c.length - idx x) % c.length < c.length := Nat.mod_lt _ (by omega)
      rcases le_total ((idx x' + c.length - idx x) % c.length) 2 with hle | hle
      · exact Walk.eq_of_add_mod_eq hle (by omega) h1
      · exact (Walk.eq_of_add_mod_eq hle (by omega) h1.symm).symm
    omega
  let U : Option X → Set V := fun o ↦
    match o with
    | none => H
    | some x =>
      if x.val ∈ Y then
        {c.getVert ((idx x + 1) % c.length), c.getVert ((idx x + 2) % c.length)}
      else {c.getVert ((idx x + 1) % c.length)}
  have hU_sub_c : ∀ x : X, U (some x) ⊆ {v | v ∈ c.support} := by
    intro x v hv
    dsimp only [U] at hv
    split_ifs at hv with hxY
    · rcases hv with rfl | rfl <;> exact c.getVert_mem_support _
    · rcases hv with rfl; exact c.getVert_mem_support _
  have hU_not_attach : ∀ x : X, ∀ v ∈ U (some x), v ∉ c.cycleAttachSet H := by
    intro x v hv
    dsimp only [U] at hv
    split_ifs at hv with hxY
    · rcases hv with rfl | rfl
      · exact hsucc_notX x
      · exact hsucc2_notX x hxY
    · rcases hv with rfl; exact hsucc_notX x
  have hU_ne : ∀ o : Option X, (U o).Nonempty := by
    rintro (rfl | x)
    · exact c.nonempty_componentVerts K
    · dsimp only [U]; split_ifs <;> exact ⟨c.getVert ((idx x + 1) % c.length), by simp⟩
  have hnot_adj_11 : ∀ x₁ x₂ : X, x₁ ≠ x₂ →
      ¬ G.Adj (c.getVert ((idx x₁ + 1) % c.length)) (c.getVert ((idx x₂ + 1) % c.length)) := by
    intro x₁ x₂ hne
    rw [← hc.cycleSucc_getVert (hidx_lt x₁), ← hc.cycleSucc_getVert (hidx_lt x₂),
      hidx_eq x₁, hidx_eq x₂]
    exact hc.isIndepSet_image_cycleSucc_cycleAttachSet hmax (c.disjoint_componentVerts_support K)
      (c.preconnected_induce_componentVerts K) ⟨x₁.val, hX_mem x₁, rfl⟩ ⟨x₂.val, hX_mem x₂, rfl⟩
      (fun h ↦ hne (Subtype.ext (hc.cycleSucc_injective h)))
  have hnot_adj_21 : ∀ x₁ x₂ : X, x₁.val ∈ Y → x₁ ≠ x₂ →
      ¬ G.Adj (c.getVert ((idx x₁ + 2) % c.length)) (c.getVert ((idx x₂ + 1) % c.length)) := by
    intro x₁ x₂ hx₁Y hne hadj
    have hab : idx x₁ ≠ idx x₂ := fun h ↦ hne (hidx_inj h)
    obtain ⟨hd1, hd2⟩ := hdist_ge3 x₁ hx₁Y x₂ hne.symm
    rw [Walk.mod_sub_compl_eq (hidx_lt x₁) (hidx_lt x₂) hab] at hd2
    obtain ⟨w₁, hw₁H, w₂, hw₂H, hadj₁, hadj₂, Q, hQ, hQH, hQlen⟩ :=
      hpath x₁.val hx₁Y x₂.val x₂.property (Subtype.coe_ne_coe.mpr hne.symm)
    rw [← hidx_eq x₁] at hadj₁
    rw [← hidx_eq x₂] at hadj₂
    have hge := hc.add_ge_of_adj_prefix hmax (c.disjoint_componentVerts_support K)
      (hidx_lt x₁) (hidx_lt x₂) hab hadj₁ hadj₂ hQ hQH (by omega) (by omega)
      (by omega) (by omega) hadj
    omega
  have hnot_adj_22 : ∀ x₁ x₂ : X, x₁.val ∈ Y → x₂.val ∈ Y → x₁ ≠ x₂ →
      ¬ G.Adj (c.getVert ((idx x₁ + 2) % c.length)) (c.getVert ((idx x₂ + 2) % c.length)) := by
    intro x₁ x₂ hx₁Y _hx₂Y hne hadj
    have hab : idx x₁ ≠ idx x₂ := fun h ↦ hne (hidx_inj h)
    obtain ⟨hd1, hd2⟩ := hdist_ge3 x₁ hx₁Y x₂ hne.symm
    rw [Walk.mod_sub_compl_eq (hidx_lt x₁) (hidx_lt x₂) hab] at hd2
    obtain ⟨w₁, hw₁H, w₂, hw₂H, hadj₁, hadj₂, Q, hQ, hQH, hQlen⟩ :=
      hpath x₁.val hx₁Y x₂.val x₂.property (Subtype.coe_ne_coe.mpr hne.symm)
    rw [← hidx_eq x₁] at hadj₁
    rw [← hidx_eq x₂] at hadj₂
    obtain ⟨C', hC', hC'len, hC'supp⟩ := hc.splice_crossEdge (c.disjoint_componentVerts_support K)
      (hidx_lt x₁) (hidx_lt x₂) hab hadj₁ hadj₂ hQ hQH (by omega) (by omega)
      (by omega) (by omega) hadj
    have hC'le : C'.length ≤ c.length := hmax _ C' hC'
    have hQlen_eq : Q.length = 1 := by omega
    have hC'len_eq : C'.length = c.length := by omega
    have hQsub : {z : V | z ∈ Q.support} ⊆ c.componentVerts K := fun z hz ↦ hQH z hz
    have hdiff_pos : 0 < (c.componentVerts K \ {z : V | z ∈ Q.support}).ncard := by
      have h1 := Set.ncard_sdiff_add_ncard_of_subset hQsub (Set.toFinite _)
      rw [ncard_support_of_isPath hQ, hQlen_eq] at h1
      omega
    obtain ⟨y, hyH, hyQ⟩ := Set.nonempty_of_ncard_ne_zero hdiff_pos.ne'
    exact false_of_splice_nonempty_diff hmin hQ hQH hC' hC'len_eq hC'supp
      (fun j hj1 hj2 ↦ by rw [show j = 1 by omega]; exact hsucc_notX x₁)
      (fun j hj1 hj2 ↦ by rw [show j = 1 by omega]; exact hsucc_notX x₂)
      hyH hyQ
  have hU_disj_X : ∀ x₁ x₂ : X, x₁ ≠ x₂ → Disjoint (U (some x₁)) (U (some x₂)) := by
    intro x₁ x₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have hne11 : c.getVert ((idx x₁ + 1) % c.length) ≠ c.getVert ((idx x₂ + 1) % c.length) := by
      rw [← hc.cycleSucc_getVert (hidx_lt x₁), ← hc.cycleSucc_getVert (hidx_lt x₂),
        hidx_eq x₁, hidx_eq x₂]
      exact fun h ↦ hne (Subtype.ext (hc.cycleSucc_injective h))
    have hne21 : ∀ a b : X, a.val ∈ Y → a ≠ b →
        c.getVert ((idx a + 2) % c.length) ≠ c.getVert ((idx b + 1) % c.length) := by
      intro a b haY hab_ne heq
      have hmod := Walk.mod_eq_of_getVert_mod_eq hc heq
      have hsucc : c.getVert ((idx a + 1) % c.length) = c.getVert (idx b) := by
        have hstep : ((idx a + 1) % c.length + 1) % c.length = (idx b + 1) % c.length := by
          rwa [Nat.mod_add_mod, show idx a + 1 + 1 = idx a + 2 by omega]
        apply hc.cycleSucc_injective
        rw [hc.cycleSucc_getVert (Nat.mod_lt _ (by omega)), hc.cycleSucc_getVert (hidx_lt b), hstep]
      exact hsucc_notX a (hsucc ▸ hidx_eq b ▸ hX_mem b)
    have hne22 : c.getVert ((idx x₁ + 2) % c.length) ≠ c.getVert ((idx x₂ + 2) % c.length) := by
      intro heq
      have hmod := Walk.mod_eq_of_getVert_mod_eq hc heq
      have hstep : ((idx x₁ + 1) % c.length + 1) % c.length =
          ((idx x₂ + 1) % c.length + 1) % c.length := by
        simpa [Nat.mod_add_mod, Nat.add_assoc] using hmod
      have h1 : c.getVert ((idx x₁ + 1) % c.length) = c.getVert ((idx x₂ + 1) % c.length) := by
        apply hc.cycleSucc_injective
        rw [hc.cycleSucc_getVert (Nat.mod_lt _ (by omega)),
          hc.cycleSucc_getVert (Nat.mod_lt _ (by omega)), hstep]
      exact hne11 h1
    dsimp only [U] at hv₁ hv₂
    by_cases hx₁Y : x₁.val ∈ Y <;> by_cases hx₂Y : x₂.val ∈ Y <;>
      simp only [hx₁Y, hx₂Y, ↓reduceIte] at hv₁ hv₂
    · rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact hne11 h
      · exact hne21 x₂ x₁ hx₂Y hne.symm h.symm
      · exact hne21 x₁ x₂ hx₁Y hne h
      · exact hne22 h
    · rcases hv₁ with rfl | rfl
      · exact hne11 hv₂
      · exact hne21 x₁ x₂ hx₁Y hne hv₂
    · rcases hv₂ with h | h
      · exact hne11 (hv₁.symm.trans h)
      · exact hne21 x₂ x₁ hx₂Y hne.symm (h.symm.trans hv₁)
    · exact hne11 (hv₁.symm.trans hv₂)
  have hU_disj : Pairwise fun o₁ o₂ : Option X ↦ Disjoint (U o₁) (U o₂) := by
    rintro (rfl | x₁) (rfl | x₂) hne
    · exact (hne rfl).elim
    · exact (c.disjoint_componentVerts_support K).mono_right (hU_sub_c x₂)
    · exact ((c.disjoint_componentVerts_support K).mono_right (hU_sub_c x₁)).symm
    · exact hU_disj_X x₁ x₂ (fun h ↦ hne (congrArg some h))
  have hU_noadj : ∀ o₁ o₂ : Option X, o₁ ≠ o₂ → ∀ v₁ ∈ U o₁, ∀ v₂ ∈ U o₂, ¬ G.Adj v₁ v₂ := by
    rintro (rfl | x₁) (rfl | x₂) hne v₁ hv₁ v₂ hv₂
    · exact (hne rfl).elim
    · exact fun hadj ↦ hU_not_attach x₂ v₂ hv₂
        (Walk.mem_cycleAttachSet_iff.mpr ⟨hU_sub_c x₂ hv₂, v₁, hv₁, hadj.symm⟩)
    · exact fun hadj ↦ hU_not_attach x₁ v₁ hv₁
        (Walk.mem_cycleAttachSet_iff.mpr ⟨hU_sub_c x₁ hv₁, v₂, hv₂, hadj⟩)
    · have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg some h)
      dsimp only [U] at hv₁ hv₂
      by_cases hx₁Y : x₁.val ∈ Y <;> by_cases hx₂Y : x₂.val ∈ Y <;>
        simp only [hx₁Y, hx₂Y, ↓reduceIte] at hv₁ hv₂
      · rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
        · exact hnot_adj_11 x₁ x₂ hxne
        · exact fun hadj ↦ hnot_adj_21 x₂ x₁ hx₂Y hxne.symm hadj.symm
        · exact hnot_adj_21 x₁ x₂ hx₁Y hxne
        · exact hnot_adj_22 x₁ x₂ hx₁Y hx₂Y hxne
      · rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl
        · exact hnot_adj_11 x₁ x₂ hxne
        · exact hnot_adj_21 x₁ x₂ hx₁Y hxne
      · rcases hv₁ with rfl; rcases hv₂ with rfl | rfl
        · exact hnot_adj_11 x₁ x₂ hxne
        · exact fun hadj ↦ hnot_adj_21 x₂ x₁ hx₂Y hxne.symm hadj.symm
      · rcases hv₁ with rfl; rcases hv₂ with rfl; exact hnot_adj_11 x₁ x₂ hxne
  have hU_card : ∀ x : X, (U (some x)).ncard = if x.val ∈ Y then 2 else 1 := by
    intro x
    dsimp only [U]
    split_ifs with hxY
    · have hne12 : c.getVert ((idx x + 1) % c.length) ≠ c.getVert ((idx x + 2) % c.length) := by
        intro heq
        have hmod := Walk.mod_eq_of_getVert_mod_eq hc heq
        have := Walk.eq_of_add_mod_eq (by omega) (by omega) hmod
        omega
      exact Set.ncard_pair hne12
    · exact Set.ncard_singleton _
  have hcard_opt : Fintype.card (Option X) = X.card + 1 := by simp
  have hι2 : 2 ≤ Fintype.card (Option X) := by
    rw [hcard_opt]; exact Nat.succ_le_succ hX_ne.card_pos
  have hbound := card_ge_of_isTough_of_pairwise_no_adj ht htough hι2 hU_ne hU_disj hU_noadj
  rw [hcard_opt, Fintype.sum_option] at hbound
  have hsum_eq : ∑ x : X, ((U (some x)).ncard : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
    calc ∑ x : X, ((U (some x)).ncard : ℝ)
        = ∑ x : X, (1 + if x.val ∈ Y then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hU_card x]; split_ifs <;> norm_num
      _ = (∑ _x : X, (1 : ℝ)) + ∑ x : X, (if x.val ∈ Y then (1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = (X.card : ℝ) + (X.filter (· ∈ Y)).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one,
              Finset.sum_coe_sort X (fun v ↦ if v ∈ Y then (1 : ℝ) else 0),
              Finset.sum_boole]
      _ = (X.card : ℝ) + (Y.card : ℝ) := by
            congr 1
            exact_mod_cast congrArg Finset.card
              (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hYX))
  rw [hsum_eq] at hbound
  push_cast at hbound
  linarith

end ToughnessCutsetBounds

end SimpleGraph
