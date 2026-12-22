module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Nat

/-!
# Matching Book Embeddings, Matching Book Thickness, and Overbay's Lemma

This module develops chord crossings on linearly ordered vertex spines, noncrossing edge
colorings, matching book embeddings, matching book thickness, dispersable and nearly dispersable
graphs, Overbay's lemma for regular graphs, and exact matching book thickness evaluations on cycle
graphs.

## Main declarations

- `SimpleGraph.chordLo`, `SimpleGraph.chordHi`, `SimpleGraph.IsChordCrossing`: spine endpoints of
  a chord `Sym2 V` under a linear order and the alternating-endpoint crossing relation, with
  symmetry, irreflexivity, endpoint disjointness, order/shift/reversal invariance, and the
  interval crossing criterion `IsChordCrossing.of_mem_Ioo_of_not_mem_Icc`.
- `SimpleGraph.IsNoncrossingEdgeColoring`: proper edge colorings in which crossing chords receive
  distinct colors, with composition, pullback, subgraph monotonicity, shift, and reversal lemmas.
- `SimpleGraph.IsMatchingBookEmbedding`, `SimpleGraph.matchingBookThickness`: `k`-page matching
  book embeddings (surjective noncrossing `Fin k`-edge colorings along a vertex ordering `V ≃ Fin
  |V|`) and the matching book thickness `mbt(G)`, with existence, edge-count upper bound,
  line-graph chromatic index bound, maximum-degree lower bound `Δ(G) ≤ mbt(G)`, empty-graph
  characterization, and isomorphism invariance.
- `SimpleGraph.IsDispersable`, `SimpleGraph.IsNearlyDispersable`: graphs achieving
  `mbt(G) = Δ(G)` and `mbt(G) = Δ(G) + 1` (Bernhart–Kainen 1979; Kainen 2011).
- `SimpleGraph.IsRegularOfDegree.isBipartite_of_isNoncrossingEdgeColoring`,
  `SimpleGraph.IsRegularOfDegree.isBipartite_of_isDispersable`,
  `SimpleGraph.IsRegularOfDegree.maxDegree_add_one_le_matchingBookThickness`,
  `SimpleGraph.two_le_of_isRegularOfDegree_of_not_isBipartite`: Overbay's lemma (Overbay 1998)
  that every dispersable regular graph is bipartite, equivalently `Δ(G) + 1 ≤ mbt(G)` for every
  non-bipartite regular graph.
- `SimpleGraph.matchingBookThickness_cycleGraph_two`,
  `SimpleGraph.isDispersable_cycleGraph_of_even`,
  `SimpleGraph.matchingBookThickness_cycleGraph_of_even_four`,
  `SimpleGraph.matchingBookThickness_cycleGraph_of_odd`,
  `SimpleGraph.isNearlyDispersable_cycleGraph_of_odd`, and explicit witnesses on `cycleGraph 4`
  and `cycleGraph 3`.

## References

* Samuel S. Joslin, Paul C. Kainen, Shannon Overbay, *On dispersability of some products of
  cycles*, arXiv:2108.11839 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Chord crossings and noncrossing edge colorings -/

section ChordCrossing

variable {V W α γ : Type*}

/-- Lower endpoint of a chord `e : Sym2 V` with respect to a spine placement `pos : V → α`. -/
def chordLo [LinearOrder α] (pos : V → α) : Sym2 V → α :=
  Sym2.lift ⟨fun u v ↦ min (pos u) (pos v), fun _ _ ↦ min_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.chordLo`. -/
theorem chordLo_def [LinearOrder α] (pos : V → α) :
    chordLo pos = Sym2.lift ⟨fun u v ↦ min (pos u) (pos v), fun _ _ ↦ min_comm _ _⟩ := by
  rfl

/-- Evaluation of `SimpleGraph.chordLo` on a pair `s(u, v)`. -/
@[simp]
theorem chordLo_mk [LinearOrder α] (pos : V → α) (u v : V) :
    chordLo pos s(u, v) = min (pos u) (pos v) :=
  Sym2.lift_mk _ _ _

/-- Upper endpoint of a chord `e : Sym2 V` with respect to a spine placement `pos : V → α`. -/
def chordHi [LinearOrder α] (pos : V → α) : Sym2 V → α :=
  Sym2.lift ⟨fun u v ↦ max (pos u) (pos v), fun _ _ ↦ max_comm _ _⟩

/-- Definitional expansion of `SimpleGraph.chordHi`. -/
theorem chordHi_def [LinearOrder α] (pos : V → α) :
    chordHi pos = Sym2.lift ⟨fun u v ↦ max (pos u) (pos v), fun _ _ ↦ max_comm _ _⟩ := by
  rfl

/-- Evaluation of `SimpleGraph.chordHi` on a pair `s(u, v)`. -/
@[simp]
theorem chordHi_mk [LinearOrder α] (pos : V → α) (u v : V) :
    chordHi pos s(u, v) = max (pos u) (pos v) :=
  Sym2.lift_mk _ _ _

private lemma chordLo_map [LinearOrder α] (pos : V → α) (f : W → V) (e : Sym2 W) :
    chordLo pos (e.map f) = chordLo (pos ∘ f) e := by
  induction e using Sym2.ind with | _ u v => simp

private lemma chordHi_map [LinearOrder α] (pos : V → α) (f : W → V) (e : Sym2 W) :
    chordHi pos (e.map f) = chordHi (pos ∘ f) e := by
  induction e using Sym2.ind with | _ u v => simp

private lemma chordLo_comp_strictMono [LinearOrder α] [LinearOrder γ]
    (pos : V → α) {f : α → γ} (hf : StrictMono f) (e : Sym2 V) :
    chordLo (f ∘ pos) e = f (chordLo pos e) := by
  induction e using Sym2.ind with | _ u v => simp [hf.monotone.map_min]

private lemma chordHi_comp_strictMono [LinearOrder α] [LinearOrder γ]
    (pos : V → α) {f : α → γ} (hf : StrictMono f) (e : Sym2 V) :
    chordHi (f ∘ pos) e = f (chordHi pos e) := by
  induction e using Sym2.ind with | _ u v => simp [hf.monotone.map_max]

private lemma chordLo_comp_strictAnti [LinearOrder α] [LinearOrder γ]
    (pos : V → α) {f : α → γ} (hf : StrictAnti f) (e : Sym2 V) :
    chordLo (f ∘ pos) e = f (chordHi pos e) := by
  induction e using Sym2.ind with | _ u v => simp [hf.antitone.map_max]

private lemma chordHi_comp_strictAnti [LinearOrder α] [LinearOrder γ]
    (pos : V → α) {f : α → γ} (hf : StrictAnti f) (e : Sym2 V) :
    chordHi (f ∘ pos) e = f (chordLo pos e) := by
  induction e using Sym2.ind with | _ u v => simp [hf.antitone.map_min]

/-- Two chords `e₁, e₂ : Sym2 V` *cross* under a spine placement `pos : V → α` if their endpoint
intervals interleave strictly: either `lo(e₁) < lo(e₂) < hi(e₁) < hi(e₂)` or symmetrically
`lo(e₂) < lo(e₁) < hi(e₂) < hi(e₁)`. -/
def IsChordCrossing [LinearOrder α] (pos : V → α) (e₁ e₂ : Sym2 V) : Prop :=
  (chordLo pos e₁ < chordLo pos e₂ ∧ chordLo pos e₂ < chordHi pos e₁ ∧
    chordHi pos e₁ < chordHi pos e₂) ∨
  (chordLo pos e₂ < chordLo pos e₁ ∧ chordLo pos e₁ < chordHi pos e₂ ∧
    chordHi pos e₂ < chordHi pos e₁)

/-- Definitional expansion of `SimpleGraph.IsChordCrossing`. -/
theorem isChordCrossing_def [LinearOrder α] (pos : V → α) (e₁ e₂ : Sym2 V) :
    IsChordCrossing pos e₁ e₂ =
      ((chordLo pos e₁ < chordLo pos e₂ ∧ chordLo pos e₂ < chordHi pos e₁ ∧
        chordHi pos e₁ < chordHi pos e₂) ∨
      (chordLo pos e₂ < chordLo pos e₁ ∧ chordLo pos e₁ < chordHi pos e₂ ∧
        chordHi pos e₂ < chordHi pos e₁)) := by
  rfl

/-- Characterization of `SimpleGraph.IsChordCrossing` in terms of `chordLo` and `chordHi`. -/
theorem isChordCrossing_iff [LinearOrder α] (pos : V → α) (e₁ e₂ : Sym2 V) :
    IsChordCrossing pos e₁ e₂ ↔
      (chordLo pos e₁ < chordLo pos e₂ ∧ chordLo pos e₂ < chordHi pos e₁ ∧
        chordHi pos e₁ < chordHi pos e₂) ∨
      (chordLo pos e₂ < chordLo pos e₁ ∧ chordLo pos e₁ < chordHi pos e₂ ∧
        chordHi pos e₂ < chordHi pos e₁) :=
  Iff.rfl

/-- Decidability of chord crossing for any linear order on the spine. -/
instance instDecidableRelIsChordCrossing [LinearOrder α] (pos : V → α) :
    DecidableRel (IsChordCrossing pos) :=
  fun e₁ e₂ ↦ decidable_of_iff' _ (isChordCrossing_iff pos e₁ e₂)

/-- Symmetry of the chord-crossing relation `SimpleGraph.IsChordCrossing`. -/
theorem isChordCrossing_symm [LinearOrder α] {pos : V → α} {e₁ e₂ : Sym2 V}
    (h : IsChordCrossing pos e₁ e₂) : IsChordCrossing pos e₂ e₁ := by
  rw [isChordCrossing_iff] at h ⊢
  exact h.symm

/-- Irreflexivity of the chord-crossing relation `SimpleGraph.IsChordCrossing`. -/
theorem isChordCrossing_irrefl [LinearOrder α] (pos : V → α) (e : Sym2 V) :
    ¬ IsChordCrossing pos e e := by
  rw [isChordCrossing_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h

/-- Crossing chords share no endpoint vertices. -/
theorem IsChordCrossing.disjoint_endpoints [LinearOrder α] {pos : V → α} {e₁ e₂ : Sym2 V}
    (h : IsChordCrossing pos e₁ e₂) : Disjoint (e₁ : Set V) (e₂ : Set V) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  have hmem : ∀ {e : Sym2 V}, v ∈ e → pos v = chordLo pos e ∨ pos v = chordHi pos e := by
    intro e hv
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hv
    rcases le_total (pos a) (pos b) with hab | hba
    · rcases hv with rfl | rfl
      · exact Or.inl (by simp [min_eq_left hab])
      · exact Or.inr (by simp [max_eq_right hab])
    · rcases hv with rfl | rfl
      · exact Or.inr (by simp [max_eq_left hba])
      · exact Or.inl (by simp [min_eq_right hba])
  have hdisj : ∀ {a₁ a₂ b₁ b₂ : α}, a₁ < a₂ → a₂ < b₁ → b₁ < b₂ →
      (pos v = a₁ ∨ pos v = b₁) → (pos v = a₂ ∨ pos v = b₂) → False := by
    intro a₁ a₂ b₁ b₂ h12 h23 h34 hL hR
    rcases hL with hL | hL <;> rcases hR with hR | hR <;>
      have hEq := hL.symm.trans hR
    · exact h12.ne hEq
    · exact ((h12.trans h23).trans h34).ne hEq
    · exact h23.ne' hEq
    · exact h34.ne hEq
  rw [isChordCrossing_iff] at h
  rcases h with ⟨hlo, hmid, hhi⟩ | ⟨hlo, hmid, hhi⟩
  · exact hdisj hlo hmid hhi (hmem hv₁) (hmem hv₂)
  · exact hdisj hlo hmid hhi (hmem hv₂) (hmem hv₁)

/-- Crossing chords are necessarily distinct. -/
theorem ne_of_isChordCrossing [LinearOrder α] {pos : V → α} {e₁ e₂ : Sym2 V}
    (h : IsChordCrossing pos e₁ e₂) : e₁ ≠ e₂ := by
  rintro rfl
  exact isChordCrossing_irrefl pos e₁ h

/-- Strictly monotone reparametrizations of the spine preserve chord crossings. -/
theorem IsChordCrossing.comp_strictMono [LinearOrder α] [LinearOrder γ]
    {pos : V → α} {e₁ e₂ : Sym2 V} (h : IsChordCrossing pos e₁ e₂)
    {f : α → γ} (hf : StrictMono f) :
    IsChordCrossing (f ∘ pos) e₁ e₂ := by
  rw [isChordCrossing_iff] at h ⊢
  simp only [chordLo_comp_strictMono _ hf, chordHi_comp_strictMono _ hf]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hf h1, hf h2, hf h3⟩
  · exact Or.inr ⟨hf h1, hf h2, hf h3⟩

/-- Strictly antitone reparametrizations of the spine preserve chord crossings. -/
theorem IsChordCrossing.comp_strictAnti [LinearOrder α] [LinearOrder γ]
    {pos : V → α} {e₁ e₂ : Sym2 V} (h : IsChordCrossing pos e₁ e₂)
    {f : α → γ} (hf : StrictAnti f) :
    IsChordCrossing (f ∘ pos) e₁ e₂ := by
  rw [isChordCrossing_iff] at h ⊢
  simp only [chordLo_comp_strictAnti _ hf, chordHi_comp_strictAnti _ hf]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨hf h3, hf h2, hf h1⟩
  · exact Or.inl ⟨hf h3, hf h2, hf h1⟩

private lemma fin_add_one_crossing_aux {n : ℕ} [NeZero n] (a₁ a₂ b₁ b₂ : Fin n)
    (h12 : a₁ < a₂) (h23 : a₂ < b₁) (h34 : b₁ < b₂) :
    (min (a₁ + 1) (b₁ + 1) < min (a₂ + 1) (b₂ + 1) ∧
      min (a₂ + 1) (b₂ + 1) < max (a₁ + 1) (b₁ + 1) ∧
      max (a₁ + 1) (b₁ + 1) < max (a₂ + 1) (b₂ + 1)) ∨
    (min (a₂ + 1) (b₂ + 1) < min (a₁ + 1) (b₁ + 1) ∧
      min (a₁ + 1) (b₁ + 1) < max (a₂ + 1) (b₂ + 1) ∧
      max (a₂ + 1) (b₂ + 1) < max (a₁ + 1) (b₁ + 1)) := by
  have h1n : a₁.val < a₂.val := h12
  have h2n : a₂.val < b₁.val := h23
  have h3n : b₁.val < b₂.val := h34
  have hb2 : b₂.val < n := b₂.isLt
  have hn1 : 1 < n := by omega
  have hv1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt hn1
  have hadd : ∀ x : Fin n, x.val + 1 < n → (x + 1).val = x.val + 1 := fun x hx ↦ by
    rw [Fin.val_add, hv1, Nat.mod_eq_of_lt hx]
  have ha1 := hadd a₁ (by omega)
  have ha2 := hadd a₂ (by omega)
  have hb1 := hadd b₁ (by omega)
  by_cases hwrap : b₂.val + 1 < n
  · have hb2' := hadd b₂ hwrap
    have hlt1 : a₁ + 1 < a₂ + 1 := Fin.lt_def.mpr (by omega)
    have hlt2 : a₂ + 1 < b₁ + 1 := Fin.lt_def.mpr (by omega)
    have hlt3 : b₁ + 1 < b₂ + 1 := Fin.lt_def.mpr (by omega)
    rw [min_eq_left (hlt1.trans hlt2).le, min_eq_left (hlt2.trans hlt3).le,
      max_eq_right (hlt1.trans hlt2).le, max_eq_right (hlt2.trans hlt3).le]
    exact Or.inl ⟨hlt1, hlt2, hlt3⟩
  · have hb2eq : b₂.val + 1 = n := by omega
    have hb2' : (b₂ + 1).val = 0 := by rw [Fin.val_add, hv1, hb2eq, Nat.mod_self]
    have hlt1 : b₂ + 1 < a₁ + 1 := Fin.lt_def.mpr (by omega)
    have hlt2 : a₁ + 1 < a₂ + 1 := Fin.lt_def.mpr (by omega)
    have hlt3 : a₂ + 1 < b₁ + 1 := Fin.lt_def.mpr (by omega)
    rw [min_eq_left (hlt2.trans hlt3).le, min_eq_right (hlt1.trans hlt2).le,
      max_eq_right (hlt2.trans hlt3).le, max_eq_left (hlt1.trans hlt2).le]
    exact Or.inr ⟨hlt1, hlt2, hlt3⟩

private lemma isChordCrossing_comp_finAdd_one {n : ℕ} [NeZero n] {pos : V → Fin n}
    {e₁ e₂ : Sym2 V} (h : IsChordCrossing pos e₁ e₂) :
    IsChordCrossing (fun v ↦ pos v + 1) e₁ e₂ := by
  have hord : ∀ u v : V, ∃ a b : V, s(u, v) = s(a, b) ∧ pos a ≤ pos b := fun u v ↦ by
    rcases le_total (pos u) (pos v) with huv | hvu
    · exact ⟨u, v, rfl, huv⟩
    · exact ⟨v, u, Sym2.eq_swap, hvu⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  obtain ⟨a₁, b₁, he₁, hab₁⟩ := hord u₁ v₁
  obtain ⟨a₂, b₂, he₂, hab₂⟩ := hord u₂ v₂
  rw [he₁, he₂] at h ⊢
  rw [isChordCrossing_iff] at h ⊢
  simp only [chordLo_mk, chordHi_mk, min_eq_left hab₁, max_eq_right hab₁,
    min_eq_left hab₂, max_eq_right hab₂] at h
  simp only [chordLo_mk, chordHi_mk]
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact fin_add_one_crossing_aux _ _ _ _ h1 h2 h3
  · exact (fin_add_one_crossing_aux _ _ _ _ h1 h2 h3).symm

/-- Cyclic shifts `(· + d)` on `Fin n` preserve chord crossings. -/
theorem IsChordCrossing.comp_finAdd {n : ℕ} {pos : V → Fin n}
    {e₁ e₂ : Sym2 V} (h : IsChordCrossing pos e₁ e₂) (d : Fin n) :
    IsChordCrossing (fun v ↦ pos v + d) e₁ e₂ := by
  have hn : NeZero n := ⟨d.pos.ne'⟩
  have aux : ∀ k : ℕ, ∀ p : V → Fin n, IsChordCrossing p e₁ e₂ →
      IsChordCrossing (fun v ↦ p v + ⟨k % n, Nat.mod_lt k d.pos⟩) e₁ e₂ := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hzero : (⟨0 % n, Nat.mod_lt 0 d.pos⟩ : Fin n) = 0 := by ext; simp
      simpa [hzero] using hp
    | succ k ih =>
      intro p hp
      have hstep := isChordCrossing_comp_finAdd_one (ih p hp)
      have hsucc : ∀ x : Fin n, x + ⟨k % n, Nat.mod_lt k d.pos⟩ + 1 =
          x + ⟨(k + 1) % n, Nat.mod_lt (k + 1) d.pos⟩ := fun x ↦ by
        ext; simp [Fin.val_add, Nat.add_assoc, Nat.mod_add_mod, Nat.add_mod_mod]
      simpa [hsucc] using hstep
  have hd : (⟨d.val % n, Nat.mod_lt d.val d.pos⟩ : Fin n) = d := by
    ext; exact Nat.mod_eq_of_lt d.isLt
  simpa [hd] using aux d.val pos h

/-- Spine reversal `Fin.rev` on `Fin n` preserves chord crossings. -/
theorem IsChordCrossing.comp_finRev {n : ℕ} {pos : V → Fin n}
    {e₁ e₂ : Sym2 V} (h : IsChordCrossing pos e₁ e₂) :
    IsChordCrossing (Fin.rev ∘ pos) e₁ e₂ :=
  h.comp_strictAnti fun _ _ hlt ↦ Fin.rev_lt_rev.mpr hlt

/-- A chord with one endpoint strictly inside `(lo(e), hi(e))` and the other outside `[lo(e),
hi(e)]` crosses `e`. -/
theorem IsChordCrossing.of_mem_Ioo_of_not_mem_Icc [LinearOrder α] {pos : V → α} {e : Sym2 V}
    {x y : V} (hx : pos x ∈ Set.Ioo (chordLo pos e) (chordHi pos e))
    (hy : pos y ∉ Set.Icc (chordLo pos e) (chordHi pos e)) :
    IsChordCrossing pos e s(x, y) := by
  rw [Set.mem_Ioo] at hx
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
  rw [isChordCrossing_iff, chordLo_mk, chordHi_mk]
  rcases hy with hy | hy
  · have hyx : pos y < pos x := hy.trans hx.1
    rw [min_eq_right hyx.le, max_eq_left hyx.le]
    exact Or.inr ⟨hy, hx.1, hx.2⟩
  · have hxy : pos x < pos y := hx.2.trans hy
    rw [min_eq_left hxy.le, max_eq_right hxy.le]
    exact Or.inl ⟨hx.1, hx.2, hy⟩

/-- An edge labeling `c : G.EdgeLabeling β` is a *noncrossing edge coloring* of `G` relative to a
spine placement `pos : V → α` if it is a proper edge coloring and assigns distinct colors to any
two crossing edges. -/
def IsNoncrossingEdgeColoring {V α β : Type*} [LinearOrder α] (G : SimpleGraph V)
    (pos : V → α) (c : G.EdgeLabeling β) : Prop :=
  G.IsProperEdgeColoring c ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, IsChordCrossing pos e₁.val e₂.val → c e₁ ≠ c e₂

/-- Definitional expansion of `SimpleGraph.IsNoncrossingEdgeColoring`. -/
theorem isNoncrossingEdgeColoring_def {V α β : Type*} [LinearOrder α] (G : SimpleGraph V)
    (pos : V → α) (c : G.EdgeLabeling β) :
    G.IsNoncrossingEdgeColoring pos c =
      (G.IsProperEdgeColoring c ∧
        ∀ ⦃e₁ e₂ : G.edgeSet⦄, IsChordCrossing pos e₁.val e₂.val → c e₁ ≠ c e₂) := by
  rfl

/-- Characterization of `SimpleGraph.IsNoncrossingEdgeColoring`. -/
theorem isNoncrossingEdgeColoring_iff {V α β : Type*} [LinearOrder α] {G : SimpleGraph V}
    {pos : V → α} {c : G.EdgeLabeling β} :
    G.IsNoncrossingEdgeColoring pos c ↔
      G.IsProperEdgeColoring c ∧
        ∀ ⦃e₁ e₂ : G.edgeSet⦄, IsChordCrossing pos e₁.val e₂.val → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- A noncrossing edge coloring is in particular a proper edge coloring. -/
theorem IsNoncrossingEdgeColoring.isProperEdgeColoring {V α β : Type*} [LinearOrder α]
    {G : SimpleGraph V} {pos : V → α} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) : G.IsProperEdgeColoring c :=
  hc.1

/-- Crossing edges under a noncrossing edge coloring receive distinct colors. -/
theorem IsNoncrossingEdgeColoring.ne_of_isChordCrossing {V α β : Type*} [LinearOrder α]
    {G : SimpleGraph V} {pos : V → α} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) {e₁ e₂ : G.edgeSet}
    (hcross : IsChordCrossing pos e₁.val e₂.val) : c e₁ ≠ c e₂ :=
  hc.2 hcross

/-- Every edge labeling on the edgeless graph `⊥` is vacuously a noncrossing edge coloring. -/
theorem isNoncrossingEdgeColoring_bot {V α β : Type*} [LinearOrder α] (pos : V → α)
    (c : (⊥ : SimpleGraph V).EdgeLabeling β) :
    (⊥ : SimpleGraph V).IsNoncrossingEdgeColoring pos c :=
  ⟨isProperEdgeColoring_bot c, fun e₁ _ _ ↦ False.elim (by simpa using e₁.property)⟩

/-- Post-composing a noncrossing edge coloring with an injective color map remains noncrossing. -/
theorem IsNoncrossingEdgeColoring.compRight_of_injective {V α β δ : Type*} [LinearOrder α]
    {G : SimpleGraph V} {pos : V → α} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) {f : β → δ} (hf : Function.Injective f) :
    G.IsNoncrossingEdgeColoring pos (c.compRight f) :=
  ⟨hc.1.compRight_of_injective hf, fun _ _ hcross hcol ↦ hc.2 hcross (hf hcol)⟩

/-- Pulling back a noncrossing edge coloring along an injective graph homomorphism `f : G' →g G`
yields a noncrossing edge coloring relative to `pos ∘ f`. -/
theorem IsNoncrossingEdgeColoring.pullback_of_injective_order {V W α β : Type*} [LinearOrder α]
    {G : SimpleGraph V} {G' : SimpleGraph W} {pos : V → α} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) (f : G' →g G) (hf : Function.Injective f) :
    G'.IsNoncrossingEdgeColoring (pos ∘ f) (c.pullback f) := by
  refine ⟨hc.1.pullback_of_injective f hf, fun e₁ e₂ hcross ↦ ?_⟩
  have hcross' : IsChordCrossing pos (f.mapEdgeSet e₁).val (f.mapEdgeSet e₂).val := by
    rw [isChordCrossing_iff] at hcross
    rw [isChordCrossing_iff]
    simpa [Hom.mapEdgeSet, chordLo_map, chordHi_map] using hcross
  exact hc.2 hcross'

/-- Restricting a noncrossing edge coloring of `G` to a spanning subgraph `H ≤ G` preserves
noncrossing edge colorings. -/
theorem IsNoncrossingEdgeColoring.mono {V α β : Type*} [LinearOrder α]
    {G H : SimpleGraph V} (h : H ≤ G) {pos : V → α} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) :
    H.IsNoncrossingEdgeColoring pos (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective_order (Hom.ofLE h) Function.injective_id

/-- Strictly monotone reparametrizations of the spine preserve noncrossing edge colorings. -/
theorem IsNoncrossingEdgeColoring.comp_strictMono {V α β δ : Type*}
    [LinearOrder α] [LinearOrder δ] {G : SimpleGraph V} {pos : V → α} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) {f : α → δ} (hf : StrictMono f) :
    G.IsNoncrossingEdgeColoring (f ∘ pos) c := by
  refine ⟨hc.1, fun e₁ e₂ hcross ↦ hc.2 ?_⟩
  rw [isChordCrossing_iff] at hcross
  rw [isChordCrossing_iff]
  simp only [chordLo_comp_strictMono _ hf, chordHi_comp_strictMono _ hf] at hcross
  rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hf.lt_iff_lt.mp h1, hf.lt_iff_lt.mp h2, hf.lt_iff_lt.mp h3⟩
  · exact Or.inr ⟨hf.lt_iff_lt.mp h1, hf.lt_iff_lt.mp h2, hf.lt_iff_lt.mp h3⟩

/-- Strictly antitone reparametrizations of the spine preserve noncrossing edge colorings. -/
theorem IsNoncrossingEdgeColoring.comp_strictAnti {V α β δ : Type*}
    [LinearOrder α] [LinearOrder δ] {G : SimpleGraph V} {pos : V → α} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) {f : α → δ} (hf : StrictAnti f) :
    G.IsNoncrossingEdgeColoring (f ∘ pos) c := by
  refine ⟨hc.1, fun e₁ e₂ hcross ↦ hc.2 ?_⟩
  rw [isChordCrossing_iff] at hcross
  rw [isChordCrossing_iff]
  simp only [chordLo_comp_strictAnti _ hf, chordHi_comp_strictAnti _ hf] at hcross
  rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨hf.lt_iff_gt.mp h3, hf.lt_iff_gt.mp h2, hf.lt_iff_gt.mp h1⟩
  · exact Or.inl ⟨hf.lt_iff_gt.mp h3, hf.lt_iff_gt.mp h2, hf.lt_iff_gt.mp h1⟩

/-- Cyclic shifts `(· + d)` on `Fin n` preserve noncrossing edge colorings. -/
theorem IsNoncrossingEdgeColoring.comp_finAdd {V β : Type*} {n : ℕ}
    {G : SimpleGraph V} {pos : V → Fin n} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) (d : Fin n) :
    G.IsNoncrossingEdgeColoring (fun v ↦ pos v + d) c := by
  have : NeZero n := ⟨d.pos.ne'⟩
  refine ⟨hc.1, fun e₁ e₂ hcross ↦ hc.2 ?_⟩
  have hback := hcross.comp_finAdd (-d)
  have hfn : (fun v ↦ pos v + d + -d) = pos := by
    funext v
    exact add_neg_cancel_right (pos v) d
  rwa [hfn] at hback

/-- Spine reversal `Fin.rev` on `Fin n` preserves noncrossing edge colorings. -/
theorem IsNoncrossingEdgeColoring.comp_finRev {V β : Type*} {n : ℕ}
    {G : SimpleGraph V} {pos : V → Fin n} {c : G.EdgeLabeling β}
    (hc : G.IsNoncrossingEdgeColoring pos c) :
    G.IsNoncrossingEdgeColoring (Fin.rev ∘ pos) c :=
  hc.comp_strictAnti fun _ _ hlt ↦ Fin.rev_lt_rev.mpr hlt

end ChordCrossing

/-! ### Matching book embeddings, matching book thickness, and dispersability -/

section MatchingBookEmbedding

/-- Cyclic shift permutation `x ↦ x + d` on `Fin n`. -/
def finAddPerm {n : ℕ} (d : Fin n) : Equiv.Perm (Fin n) where
  toFun x := x + d
  invFun x := x - d
  left_inv x := by
    have : NeZero n := ⟨d.pos.ne'⟩
    exact add_sub_cancel_right x d
  right_inv x := by
    have : NeZero n := ⟨d.pos.ne'⟩
    exact sub_add_cancel x d

/-- Evaluation of `SimpleGraph.finAddPerm`. -/
@[simp]
theorem finAddPerm_apply {n : ℕ} (d x : Fin n) : finAddPerm d x = x + d := by
  rfl

/-- Inverse evaluation of `SimpleGraph.finAddPerm`. -/
@[simp]
theorem finAddPerm_symm_apply {n : ℕ} (d x : Fin n) : (finAddPerm d).symm x = x - d := by
  rfl

/-- A *`k`-page matching book embedding* of a finite simple graph `G` consists of a vertex
ordering `ω : V ≃ Fin (Fintype.card V)` and a surjective noncrossing `Fin k`-edge coloring `c`. -/
def IsMatchingBookEmbedding {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin k)) : Prop :=
  G.IsNoncrossingEdgeColoring ω c ∧ Function.Surjective c

/-- Definitional expansion of `SimpleGraph.IsMatchingBookEmbedding`. -/
theorem isMatchingBookEmbedding_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin k)) :
    G.IsMatchingBookEmbedding k ω c =
      (G.IsNoncrossingEdgeColoring ω c ∧ Function.Surjective c) := by
  rfl

/-- Characterization of `SimpleGraph.IsMatchingBookEmbedding`. -/
theorem isMatchingBookEmbedding_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)} :
    G.IsMatchingBookEmbedding k ω c ↔
      G.IsNoncrossingEdgeColoring ω c ∧ Function.Surjective c :=
  Iff.rfl

/-- Every matching book embedding is a proper edge coloring. -/
theorem IsMatchingBookEmbedding.isProperEdgeColoring {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsMatchingBookEmbedding k ω c) : G.IsProperEdgeColoring c :=
  hc.1.isProperEdgeColoring

/-- Every matching book embedding is a noncrossing edge coloring. -/
theorem IsMatchingBookEmbedding.isNoncrossing {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsMatchingBookEmbedding k ω c) : G.IsNoncrossingEdgeColoring ω c :=
  hc.1

/-- Every matching book embedding uses all `k` pages surjectively. -/
theorem IsMatchingBookEmbedding.surjective {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsMatchingBookEmbedding k ω c) : Function.Surjective c :=
  hc.2

/-- Transporting a matching book embedding along a graph isomorphism `e : G ≃g G'`. -/
theorem IsMatchingBookEmbedding.iso_transport {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ}
    {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsMatchingBookEmbedding k ω c) (e : G ≃g G') :
    G'.IsMatchingBookEmbedding k (e.symm.toEquiv.trans (ω.trans (finCongr e.card_eq)))
      (c.pullback e.symm.toHom) := by
  refine ⟨?_, ?_⟩
  · have h1 := hc.1.pullback_of_injective_order e.symm.toHom e.symm.injective
    have hmono : StrictMono (finCongr e.card_eq) := fun _ _ hlt ↦ hlt
    exact h1.comp_strictMono hmono
  · intro col
    obtain ⟨edge, hedge⟩ := hc.2 col
    refine ⟨e.mapEdgeSet edge, ?_⟩
    rw [EdgeLabeling.pullback_apply, ← hedge]
    congr 1
    ext1
    simp [Hom.mapEdgeSet, Sym2.map_map]

/-- Cyclic shifts of the spine ordering preserve matching book embeddings. -/
theorem IsMatchingBookEmbedding.comp_finAdd {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsMatchingBookEmbedding k ω c) (d : Fin (Fintype.card V)) :
    G.IsMatchingBookEmbedding k (ω.trans (finAddPerm d)) c :=
  ⟨hc.1.comp_finAdd d, hc.2⟩

/-- Reversing the spine ordering preserves matching book embeddings. -/
theorem IsMatchingBookEmbedding.comp_finRev {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsMatchingBookEmbedding k ω c) :
    G.IsMatchingBookEmbedding k (ω.trans Fin.revPerm) c :=
  ⟨hc.1.comp_finRev, hc.2⟩

/-- Every noncrossing `k`-edge coloring yields a matching book embedding with at most `k` pages
by restricting the color palette to its image. -/
theorem exists_isMatchingBookEmbedding_le_of_isNoncrossingEdgeColoring {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsNoncrossingEdgeColoring ω c) :
    ∃ k' ≤ k, ∃ c' : G.EdgeLabeling (Fin k'), G.IsMatchingBookEmbedding k' ω c' := by
  classical
  cases isEmpty_or_nonempty G.edgeSet with
  | inl =>
    refine ⟨0, Nat.zero_le k, fun e ↦ isEmptyElim e, ⟨?_, fun x ↦ Fin.elim0 x⟩⟩
    exact ⟨fun e₁ _ _ ↦ isEmptyElim e₁, fun e₁ _ _ ↦ isEmptyElim e₁⟩
  | inr =>
    let S : Finset (Fin k) := Finset.univ.image c
    let k' := S.card
    have hk' : k' ≤ k := by
      simpa [k', S] using (Finset.card_le_univ S)
    let eS : S ≃ Fin k' := S.equivFin
    let c' : G.EdgeLabeling (Fin k') :=
      fun e ↦ eS ⟨c e, Finset.mem_image_of_mem c (Finset.mem_univ e)⟩
    have hinj : ∀ e₁ e₂ : G.edgeSet, c' e₁ = c' e₂ → c e₁ = c e₂ := by
      intro e₁ e₂ heq
      exact congrArg Subtype.val (eS.injective heq)
    refine ⟨k', hk', c', ⟨⟨fun e₁ e₂ hadj hcol ↦ hc.1 hadj (hinj e₁ e₂ hcol),
      fun e₁ e₂ hcross hcol ↦ hc.2 hcross (hinj e₁ e₂ hcol)⟩, fun y ↦ ?_⟩⟩
    obtain ⟨x, hx⟩ := Finset.mem_image.mp (eS.symm y).property
    refine ⟨x, ?_⟩
    have hsub : (⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩ : S) = eS.symm y :=
      Subtype.ext hx.2
    rw [show c' x = eS ⟨c x, Finset.mem_image_of_mem c (Finset.mem_univ x)⟩ from rfl, hsub,
      eS.apply_symm_apply]

/-- Every finite simple graph `G` admits a matching book embedding with `#G.edgeFinset` pages by
assigning each edge its own distinct page. -/
theorem exists_isMatchingBookEmbedding_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin #G.edgeFinset)),
      G.IsMatchingBookEmbedding #G.edgeFinset ω c := by
  let ω := Fintype.equivFin V
  let eEdge : G.edgeSet ≃ G.edgeFinset :=
    { toFun := fun e ↦ ⟨e.val, mem_edgeFinset.mpr e.property⟩
      invFun := fun e ↦ ⟨e.val, mem_edgeFinset.mp e.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eC : G.edgeSet ≃ Fin #G.edgeFinset := eEdge.trans G.edgeFinset.equivFin
  let c : G.EdgeLabeling (Fin #G.edgeFinset) := ⇑eC
  refine ⟨ω, c, ⟨⟨fun e₁ e₂ hadj hcol ↦ ?_, fun e₁ e₂ hcross hcol ↦ ?_⟩, eC.surjective⟩⟩
  · have he : e₁ = e₂ := eC.injective hcol
    exact G.lineGraph.ne_of_adj hadj he
  · have he : e₁ = e₂ := eC.injective hcol
    exact ne_of_isChordCrossing hcross (congrArg Subtype.val he)

/-- The *matching book thickness* `mbt(G)` of a finite simple graph `G` is the minimum number of
pages in a matching book embedding of `G`. -/
noncomputable def matchingBookThickness {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin k)),
    G.IsMatchingBookEmbedding k ω c}

/-- Definitional expansion of `SimpleGraph.matchingBookThickness`. -/
theorem matchingBookThickness_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.matchingBookThickness =
      sInf {k : ℕ | ∃ (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin k)),
        G.IsMatchingBookEmbedding k ω c} := by
  rfl

/-- The set of page counts admitting a matching book embedding of `G` is nonempty. -/
theorem matchingBookThickness_nonempty_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {k : ℕ | ∃ (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin k)),
      G.IsMatchingBookEmbedding k ω c}.Nonempty := by
  classical
  obtain ⟨ω, c, hc⟩ := G.exists_isMatchingBookEmbedding_card_edgeFinset
  exact ⟨#G.edgeFinset, ω, c, hc⟩

/-- Every finite simple graph admits an optimal matching book embedding achieving
`G.matchingBookThickness` pages. -/
theorem exists_isMatchingBookEmbedding_matchingBookThickness {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin G.matchingBookThickness)),
      G.IsMatchingBookEmbedding G.matchingBookThickness ω c :=
  Nat.sInf_mem G.matchingBookThickness_nonempty_set

/-- Any `k`-page matching book embedding certifies `G.matchingBookThickness ≤ k`. -/
theorem matchingBookThickness_le_of_isMatchingBookEmbedding {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsMatchingBookEmbedding k ω c) : G.matchingBookThickness ≤ k :=
  Nat.sInf_le ⟨ω, c, hc⟩

/-- Any noncrossing `k`-edge coloring certifies `G.matchingBookThickness ≤ k`. -/
theorem matchingBookThickness_le_of_isNoncrossingEdgeColoring {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {ω : V ≃ Fin (Fintype.card V)} {c : G.EdgeLabeling (Fin k)}
    (hc : G.IsNoncrossingEdgeColoring ω c) : G.matchingBookThickness ≤ k := by
  obtain ⟨k', hk', c', hc'⟩ := exists_isMatchingBookEmbedding_le_of_isNoncrossingEdgeColoring hc
  exact (matchingBookThickness_le_of_isMatchingBookEmbedding hc').trans hk'

/-- The matching book thickness of a finite graph is at most its number of edges. -/
theorem matchingBookThickness_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] : G.matchingBookThickness ≤ #G.edgeFinset := by
  obtain ⟨ω, c, hc⟩ := G.exists_isMatchingBookEmbedding_card_edgeFinset
  exact matchingBookThickness_le_of_isMatchingBookEmbedding hc

/-- Every edgeless finite graph has matching book thickness `0`. -/
@[simp]
theorem matchingBookThickness_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).matchingBookThickness = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  refine matchingBookThickness_le_of_isNoncrossingEdgeColoring (k := 0)
    (ω := Fintype.equivFin V) (c := fun e ↦ False.elim (by simpa using e.property)) ?_
  exact isNoncrossingEdgeColoring_bot _ _

/-- A finite simple graph has matching book thickness `0` if and only if it is edgeless (`⊥`). -/
theorem matchingBookThickness_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.matchingBookThickness = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matchingBookThickness_bot⟩
  obtain ⟨ω, c, hc⟩ := G.exists_isMatchingBookEmbedding_matchingBookThickness
  rw [h] at c
  exact eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ Fin.elim0 (c ⟨s(u, v), hadj⟩)

/-- The chromatic index `χ'(G) = G.lineGraph.chromaticNumber` is at most the matching book
thickness `mbt(G)`. -/
theorem chromaticNumber_lineGraph_le_matchingBookThickness {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ (G.matchingBookThickness : ℕ∞) := by
  obtain ⟨_, c, hc⟩ := G.exists_isMatchingBookEmbedding_matchingBookThickness
  exact (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
    ⟨c, hc.isProperEdgeColoring⟩).chromaticNumber_le

/-- The maximum degree `Δ(G)` is a lower bound on the matching book thickness `mbt(G)`. -/
theorem maxDegree_le_matchingBookThickness {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDegree ≤ G.matchingBookThickness :=
  Nat.cast_le.mp (G.maxDegree_le_chromaticNumber_lineGraph.trans
    G.chromaticNumber_lineGraph_le_matchingBookThickness)

/-- Graph isomorphisms preserve matching book thickness. -/
theorem Iso.matchingBookThickness_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.matchingBookThickness = G'.matchingBookThickness := by
  obtain ⟨ω, c, hc⟩ := G.exists_isMatchingBookEmbedding_matchingBookThickness
  obtain ⟨ω', c', hc'⟩ := G'.exists_isMatchingBookEmbedding_matchingBookThickness
  exact le_antisymm
    (matchingBookThickness_le_of_isMatchingBookEmbedding (hc'.iso_transport e.symm))
    (matchingBookThickness_le_of_isMatchingBookEmbedding (hc.iso_transport e))

/-- A finite simple graph `G` is *dispersable* if its matching book thickness equals its maximum
degree (`mbt(G) = Δ(G)`), i.e., its edges decompose into `Δ(G)` noncrossing matchings along a
single linear vertex order (Bernhart–Kainen 1979). -/
def IsDispersable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.matchingBookThickness = G.maxDegree

/-- Definitional expansion of `SimpleGraph.IsDispersable`. -/
theorem isDispersable_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsDispersable = (G.matchingBookThickness = G.maxDegree) := by
  rfl

/-- Characterization of `SimpleGraph.IsDispersable`. -/
theorem isDispersable_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsDispersable ↔ G.matchingBookThickness = G.maxDegree :=
  Iff.rfl

/-- Graph isomorphisms preserve dispersability. -/
theorem Iso.isDispersable_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') : G.IsDispersable ↔ G'.IsDispersable := by
  rw [SimpleGraph.isDispersable_iff, SimpleGraph.isDispersable_iff, e.matchingBookThickness_eq,
    e.maxDegree_eq]

/-- Every edgeless finite graph is dispersable. -/
theorem IsDispersable.bot {V : Type*} [Fintype V] : (⊥ : SimpleGraph V).IsDispersable := by
  rw [isDispersable_iff (G := (⊥ : SimpleGraph V)), matchingBookThickness_bot,
    maxDegree_bot_eq_zero]

/-- A finite simple graph `G` is *nearly dispersable* if `mbt(G) = Δ(G) + 1` (Kainen 2011). -/
def IsNearlyDispersable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  G.matchingBookThickness = G.maxDegree + 1

/-- Definitional expansion of `SimpleGraph.IsNearlyDispersable`. -/
theorem isNearlyDispersable_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsNearlyDispersable = (G.matchingBookThickness = G.maxDegree + 1) := by
  rfl

/-- Characterization of `SimpleGraph.IsNearlyDispersable`. -/
theorem isNearlyDispersable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsNearlyDispersable ↔ G.matchingBookThickness = G.maxDegree + 1 :=
  Iff.rfl

/-- Graph isomorphisms preserve near dispersability. -/
theorem Iso.isNearlyDispersable_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (e : G ≃g G') : G.IsNearlyDispersable ↔ G'.IsNearlyDispersable := by
  rw [SimpleGraph.isNearlyDispersable_iff, SimpleGraph.isNearlyDispersable_iff,
    e.matchingBookThickness_eq, e.maxDegree_eq]

end MatchingBookEmbedding

/-! ### Overbay's Lemma -/

section OverbayLemma

private lemma even_card_of_involution {V : Type*} (f : V → V) :
    ∀ n : ℕ, ∀ s : Finset V, s.card = n →
      (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) → Even s.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hf
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨hfx, hffx, hne⟩ := hf x hx
      let s' := (s.erase x).erase (f x)
      have hfx_mem : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem
        have h3 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hlt : s'.card < n := by omega
      have hf' : ∀ y ∈ s', f y ∈ s' ∧ f (f y) = y ∧ f y ≠ y := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy
        obtain ⟨hyfx, hyx, hys⟩ := hy
        obtain ⟨hfys, hffy, hfyne⟩ := hf y hys
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfys⟩⟩, hffy, hfyne⟩
        · intro heq; exact hyx (by rw [← hffx, ← heq, hffy])
        · intro heq; exact hyfx (by rw [← hffy, heq])
      have heven' : Even s'.card := ih s'.card hlt s' rfl hf'
      rw [← hcard']
      exact heven'.add ⟨1, rfl⟩

/-- Any non-bipartite `t`-regular locally finite simple graph has `2 ≤ t`. -/
theorem two_le_of_isRegularOfDegree_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {t : ℕ} (hreg : G.IsRegularOfDegree t) (hnb : ¬ G.IsBipartite) :
    2 ≤ t := by
  classical
  by_contra hlt
  have ht : t = 0 ∨ t = 1 := by omega
  rcases ht with rfl | rfl
  · apply hnb
    have hbot : G = ⊥ := by
      rw [eq_bot_iff_forall_not_adj]
      intro u v hadj
      have hpos : 0 < G.degree u := by
        rw [← card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨v, hadj⟩⟩
      have hu0 := hreg u
      omega
    rw [hbot]
    exact IsBipartite.bot V
  · apply hnb
    refine ⟨Coloring.mk
      (fun v ↦ if ∃ w, G.Adj v w ∧ WellOrderingRel v w then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hunique : ∀ x y z : V, G.Adj x y → G.Adj x z → y = z := by
      intro x y z hxy hxz
      have hcard : Fintype.card (G.neighborSet x) = 1 := by
        rw [card_neighborSet_eq_degree, hreg x]
      have heq := Fintype.card_le_one_iff.mp hcard.le ⟨y, hxy⟩ ⟨z, hxz⟩
      exact congrArg Subtype.val heq
    rcases trichotomous_of WellOrderingRel u v with hlt' | rfl | hgt
    · have hu : ∃ w, G.Adj u w ∧ WellOrderingRel u w := ⟨v, huv, hlt'⟩
      have hv : ¬ ∃ w, G.Adj v w ∧ WellOrderingRel v w := by
        rintro ⟨w, hvw, hlt''⟩
        have hwu : w = u := hunique v w u hvw huv.symm
        subst hwu
        exact asymm hlt' hlt''
      simp [hu, hv]
    · exact False.elim (G.loopless.irrefl u huv)
    · have hv : ∃ w, G.Adj v w ∧ WellOrderingRel v w := ⟨u, huv.symm, hgt⟩
      have hu : ¬ ∃ w, G.Adj u w ∧ WellOrderingRel u w := by
        rintro ⟨w, huw, hlt''⟩
        have hwv : w = v := hunique u w v huw huv
        subst hwv
        exact asymm hgt hlt''
      simp [hu, hv]

/-- **Overbay's lemma (edge-coloring form, 1998)**: if a finite `t`-regular simple graph admits a
noncrossing `t`-edge coloring along a spine ordering `ω`, then the graph is bipartite. -/
theorem IsRegularOfDegree.isBipartite_of_isNoncrossingEdgeColoring {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {t : ℕ} (hreg : G.IsRegularOfDegree t)
    (ω : V ≃ Fin (Fintype.card V)) (c : G.EdgeLabeling (Fin t))
    (hc : G.IsNoncrossingEdgeColoring ω c) :
    G.IsBipartite := by
  classical
  have step : ∀ u w : V, G.Adj u w → ω u < ω w → (ω u).val % 2 ≠ (ω w).val % 2 := by
    intro u w hadj hlt
    let k : Fin t := c ⟨s(u, w), hadj⟩
    have hbij :
        ∀ x : V, Function.Bijective (fun y : G.neighborSet x ↦ c ⟨s(x, y.val), y.property⟩) := by
      intro x
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · intro y₁ y₂ heq
        have hprop := isProperEdgeColoring_iff_forall_adj.mp hc.isProperEdgeColoring
        exact Subtype.ext (hprop x y₁.val y₂.val y₁.property y₂.property heq)
      · rw [card_neighborSet_eq_degree, hreg x, Fintype.card_fin]
    let mate : V → V := fun x ↦ ((hbij x).2 k).choose.val
    have hmate_adj : ∀ x, G.Adj x (mate x) := fun x ↦ ((hbij x).2 k).choose.property
    have hmate_col : ∀ x, c ⟨s(x, mate x), hmate_adj x⟩ = k :=
      fun x ↦ ((hbij x).2 k).choose_spec
    have hmate_uniq : ∀ x y (hxy : G.Adj x y), c ⟨s(x, y), hxy⟩ = k → y = mate x := by
      intro x y hxy hcoly
      have hinj := (hbij x).1 (a₁ := ⟨y, hxy⟩) (a₂ := ⟨mate x, hmate_adj x⟩)
        (hcoly.trans (hmate_col x).symm)
      exact congrArg Subtype.val hinj
    have hmate_inv : ∀ x, mate (mate x) = x := by
      intro x
      symm
      refine hmate_uniq (mate x) x (hmate_adj x).symm ?_
      rw [← hmate_col x]
      congr 1
      ext1
      exact Sym2.eq_swap
    have hmate_u : mate u = w := (hmate_uniq u w hadj rfl).symm
    have hmate_w : mate w = u := by
      symm
      refine hmate_uniq w u hadj.symm ?_
      dsimp [k]
      congr 1
      ext1
      exact Sym2.eq_swap
    let S : Finset V := Finset.univ.filter fun x ↦ ω u < ω x ∧ ω x < ω w
    have hS_inv : ∀ x ∈ S, mate x ∈ S ∧ mate (mate x) = x ∧ mate x ≠ x := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨_, hux, hxw⟩ := hx
      have hne_u : mate x ≠ u := fun h ↦ hxw.ne (congrArg ω (by
        have := congrArg mate h; rwa [hmate_inv x, hmate_u] at this))
      have hne_w : mate x ≠ w := fun h ↦ hux.ne' (congrArg ω (by
        have := congrArg mate h; rwa [hmate_inv x, hmate_w] at this))
      have hIcc : ω (mate x) ∈ Set.Icc (chordLo ω s(u, w)) (chordHi ω s(u, w)) := by
        by_contra hnot
        have hxIoo : ω x ∈ Set.Ioo (chordLo ω s(u, w)) (chordHi ω s(u, w)) := by
          simp [chordLo_mk, chordHi_mk, min_eq_left hlt.le, max_eq_right hlt.le, hux, hxw]
        have hcross := IsChordCrossing.of_mem_Ioo_of_not_mem_Icc hxIoo hnot
        exact hc.ne_of_isChordCrossing (e₁ := ⟨s(u, w), hadj⟩)
          (e₂ := ⟨s(x, mate x), hmate_adj x⟩) hcross (hmate_col x).symm
      rw [Set.mem_Icc, chordLo_mk, chordHi_mk, min_eq_left hlt.le, max_eq_right hlt.le] at hIcc
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne hIcc.1 (ω.injective.ne hne_u).symm,
        lt_of_le_of_ne hIcc.2 (ω.injective.ne hne_w)⟩,
        hmate_inv x, (G.ne_of_adj (hmate_adj x)).symm⟩
    have heven : Even S.card := even_card_of_involution mate S.card S rfl hS_inv
    have hScard : S.card = (Finset.Ioo (ω u).val (ω w).val).card := by
      refine Finset.card_bij (fun x _ ↦ (ω x).val) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp hx.2.1, Fin.lt_def.mp hx.2.2⟩
      · intro x₁ _ x₂ _ heq
        exact ω.injective (Fin.ext heq)
      · intro m hm
        rw [Finset.mem_Ioo] at hm
        have hm_lt : m < Fintype.card V := hm.2.trans (ω w).isLt
        refine ⟨ω.symm ⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · simpa [Fin.lt_def] using hm.1
        · simpa [Fin.lt_def] using hm.2
        · simp
    rw [hScard, Nat.card_Ioo] at heven
    have hval_lt : (ω u).val < (ω w).val := hlt
    obtain ⟨r, hr⟩ := heven
    omega
  refine ⟨Coloring.mk (fun v ↦ ⟨(ω v).val % 2, Nat.mod_lt _ two_pos⟩) ?_⟩
  intro u w hadj hcol
  have hmod_eq : (ω u).val % 2 = (ω w).val % 2 := Fin.mk.inj hcol
  rcases lt_trichotomy (ω u) (ω w) with hlt | heq | hgt
  · exact step u w hadj hlt hmod_eq
  · exact G.ne_of_adj hadj (ω.injective heq)
  · exact step w u hadj.symm hgt hmod_eq.symm

/-- **Overbay's lemma (dispersability form, 1998)**: every dispersable regular finite graph is
bipartite. -/
theorem IsRegularOfDegree.isBipartite_of_isDispersable {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hreg : G.IsRegularOfDegree t) (hdisp : G.IsDispersable) :
    G.IsBipartite := by
  cases isEmpty_or_nonempty V with
  | inl => exact ⟨Coloring.ofIsEmpty⟩
  | inr =>
    have hmt : G.matchingBookThickness = t :=
      (isDispersable_iff.mp hdisp).trans hreg.maxDegree_eq
    obtain ⟨ω, c, hc⟩ := G.exists_isMatchingBookEmbedding_matchingBookThickness
    let c' : G.EdgeLabeling (Fin t) := c.compRight (finCongr hmt)
    have hc' : G.IsNoncrossingEdgeColoring ω c' :=
      hc.isNoncrossing.compRight_of_injective (finCongr hmt).injective
    exact hreg.isBipartite_of_isNoncrossingEdgeColoring ω c' hc'

/-- **Overbay's lemma (lower bound form, 1998)**: every non-bipartite regular finite graph has
matching book thickness at least `Δ(G) + 1`. -/
theorem IsRegularOfDegree.maxDegree_add_one_le_matchingBookThickness {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hreg : G.IsRegularOfDegree t) (hnb : ¬ G.IsBipartite) :
    G.maxDegree + 1 ≤ G.matchingBookThickness := by
  have hle : G.maxDegree ≤ G.matchingBookThickness := G.maxDegree_le_matchingBookThickness
  by_contra hlt
  have heq : G.matchingBookThickness = G.maxDegree := by omega
  exact hnb (hreg.isBipartite_of_isDispersable (isDispersable_iff.mpr heq))

end OverbayLemma

/-! ### Matching book thickness of cycle graphs -/

section CycleGraphs

private lemma isRegularOfDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  intro v
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma maxDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).maxDegree = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (isRegularOfDegree_cycleGraph hn).maxDegree_eq

private lemma not_isChordCrossing_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {e₁ e₂ : (cycleGraph n).edgeSet} :
    ¬ IsChordCrossing (finCongr (Fintype.card_fin n).symm) e₁.val e₂.val := by
  let ω : Fin n → Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hsub : ∀ {a b : Fin n}, (a - b).val = 1 →
      (min (ω a) (ω b)).val + 1 = (max (ω a) (ω b)).val ∨
      ((min (ω a) (ω b)).val = 0 ∧ (max (ω a) (ω b)).val = n - 1) := by
    intro a b hab
    by_cases hle : b ≤ a
    · have hle' : ω b ≤ ω a := hle
      rw [min_eq_right hle', max_eq_left hle']
      have hval : (a - b).val = a.val - b.val := Fin.sub_val_of_le hle
      rw [hab] at hval
      exact Or.inl (by change b.val + 1 = a.val; omega)
    · have hlt : a < b := lt_of_not_ge hle
      have hval : (a - b).val = n + a.val - b.val := Fin.coe_sub_iff_lt.mpr hlt
      rw [hab] at hval
      have hle' : ω a ≤ ω b := hlt.le
      rw [min_eq_left hle', max_eq_right hle']
      exact Or.inr ⟨by change a.val = 0; omega, by change b.val = n - 1; omega⟩
  have hstep : ∀ {e : Sym2 (Fin n)}, e ∈ (cycleGraph n).edgeSet →
      (chordHi ω e).val = (chordLo ω e).val + 1 ∨
      ((chordLo ω e).val = 0 ∧ (chordHi ω e).val = n - 1) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, cycleGraph_adj'] at he
    simp only [chordLo_mk, chordHi_mk]
    rcases he with huv | hvu
    · rcases hsub huv with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rw [min_comm (ω u) (ω v), max_comm (ω u) (ω v)]
      rcases hsub hvu with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  have hno : ∀ {a b : (cycleGraph n).edgeSet},
      ¬ (chordLo ω a.val < chordLo ω b.val ∧ chordLo ω b.val < chordHi ω a.val ∧
         chordHi ω a.val < chordHi ω b.val) := by
    intro a b ⟨h1, h2, h3⟩
    rcases hstep a.property with ha | ⟨_, ha⟩
    · have : (chordLo ω a.val).val < (chordLo ω b.val).val := h1
      have : (chordLo ω b.val).val < (chordHi ω a.val).val := h2
      omega
    · have h3' : (chordHi ω a.val).val < (chordHi ω b.val).val := h3
      have hb : (chordHi ω b.val).val < n := by
        simpa [Fintype.card_fin] using (chordHi ω b.val).isLt
      omega
  rw [isChordCrossing_iff]
  rintro (h | h) <;> exact hno h

private def cycleStepColor {n k : ℕ} (hk : 2 ≤ k) (cLast : Fin k) : Sym2 (Fin n) → Fin k :=
  Sym2.lift ⟨fun u v ↦
    if max u.val v.val = min u.val v.val + 1 then
      ⟨min u.val v.val % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ two_pos) hk⟩
    else cLast,
    fun u v ↦ by simp [min_comm, max_comm]⟩

private lemma cycleStepColor_val {n k : ℕ} (hk : 2 ≤ k) (cLast : Fin k) (u v : Fin n) :
    (cycleStepColor hk cLast s(u, v)).val =
      if max u.val v.val = min u.val v.val + 1 then min u.val v.val % 2 else cLast.val := by
  change (if max u.val v.val = min u.val v.val + 1 then
    ⟨min u.val v.val % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ two_pos) hk⟩ else cLast).val = _
  split_ifs <;> rfl

private def cycleStepLabeling (n k : ℕ) (hk : 2 ≤ k) (cLast : Fin k) :
    (cycleGraph n).EdgeLabeling (Fin k) :=
  fun e ↦ cycleStepColor hk cLast e.val

private lemma isProperEdgeColoring_cycleStepLabeling {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (cLast : Fin k) (hlast : (n - 2) % 2 ≠ cLast.val ∧ 0 ≠ cLast.val) :
    (cycleGraph n).IsProperEdgeColoring (cycleStepLabeling n k hk cLast) := by
  have hn_nz : NeZero n := ⟨by omega⟩
  have h1val : (1 : Fin n).val = 1 := by
    change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have hnb : ∀ {v w : Fin n}, (cycleGraph n).Adj v w → w = v - 1 ∨ w = v + 1 := by
    intro v w hw
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hmem : w ∈ (cycleGraph (m + 2)).neighborSet v := hw
    rw [cycleGraph_neighborSet] at hmem
    simpa using hmem
  have hsub_val : ∀ v : Fin n, (v - 1).val = if v.val = 0 then n - 1 else v.val - 1 := fun v ↦ by
    split_ifs with hv0
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), h1val, hv0]; omega
    · rw [Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (by omega)), h1val]
  have hadd_val : ∀ v : Fin n, (v + 1).val = if v.val = n - 1 then 0 else v.val + 1 := fun v ↦ by
    split_ifs with hvlast
    · rw [Fin.val_add, h1val, hvlast, show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
  have hdiff : ∀ v : Fin n,
      cycleStepColor hk cLast s(v, v - 1) ≠ cycleStepColor hk cLast s(v, v + 1) := by
    intro v hcol
    have hval := congrArg Fin.val hcol
    rw [cycleStepColor_val, cycleStepColor_val, hsub_val, hadd_val] at hval
    rcases eq_or_ne v.val 0 with hv0 | hv0
    · rw [hv0] at hval
      split_ifs at hval <;> omega
    · by_cases hvlast : v.val = n - 1
      · rw [hvlast] at hval
        split_ifs at hval <;> omega
      · split_ifs at hval <;> omega
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  rcases hnb h₁ with rfl | rfl <;> rcases hnb h₂ with rfl | rfl
  · rfl
  · exact False.elim (hdiff v hcol)
  · exact False.elim (hdiff v hcol.symm)
  · rfl

/-- The `2`-cycle `cycleGraph 2` (equivalently `K_2`) has matching book thickness `1`. -/
theorem matchingBookThickness_cycleGraph_two : (cycleGraph 2).matchingBookThickness = 1 := by
  have hsub : Subsingleton (cycleGraph 2).edgeSet := by
    refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ Subtype.ext ?_⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    simp only [mem_edgeSet, cycleGraph_adj] at he₁ he₂
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [Sym2.eq_swap]
  apply le_antisymm
  · refine matchingBookThickness_le_of_isNoncrossingEdgeColoring (k := 1)
      (ω := finCongr (Fintype.card_fin 2).symm) (c := fun _ ↦ (0 : Fin 1)) ⟨?_, ?_⟩
    · intro e₁ e₂ hadj _
      exact (cycleGraph 2).lineGraph.ne_of_adj hadj (Subsingleton.elim e₁ e₂)
    · intro e₁ e₂ hcross
      exfalso
      rw [Subsingleton.elim e₁ e₂] at hcross
      exact isChordCrossing_irrefl _ _ hcross
  · have hmax : (cycleGraph 2).maxDegree = 1 := by
      simp [cycleGraph_two_eq_top]
    simpa [hmax] using (cycleGraph 2).maxDegree_le_matchingBookThickness

/-- The `2`-cycle `cycleGraph 2` is dispersable. -/
theorem isDispersable_cycleGraph_two : (cycleGraph 2).IsDispersable := by
  rw [isDispersable_iff, matchingBookThickness_cycleGraph_two]
  simp [cycleGraph_two_eq_top]

/-- Every even cycle `cycleGraph n` of length `n ≥ 4` has matching book thickness `2`. -/
theorem matchingBookThickness_cycleGraph_of_even_four {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    (cycleGraph n).matchingBookThickness = 2 := by
  apply le_antisymm
  · have hmod : (n - 2) % 2 = 0 := by
      obtain ⟨k, hk⟩ := he
      omega
    refine matchingBookThickness_le_of_isNoncrossingEdgeColoring
      (ω := finCongr (Fintype.card_fin n).symm)
      (c := cycleStepLabeling n 2 (le_refl 2) 1)
      ⟨isProperEdgeColoring_cycleStepLabeling (by omega) (le_refl 2) 1 ⟨by simp [hmod], by simp⟩,
        fun e₁ e₂ hcross ↦ False.elim (not_isChordCrossing_cycleGraph (by omega) hcross)⟩
  · have hmax : (cycleGraph n).maxDegree = 2 := maxDegree_cycleGraph (by omega)
    simpa [hmax] using (cycleGraph n).maxDegree_le_matchingBookThickness

/-- Every even cycle `cycleGraph n` of length `n ≥ 2` is dispersable. -/
theorem isDispersable_cycleGraph_of_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (cycleGraph n).IsDispersable := by
  rcases eq_or_ne n 2 with rfl | hne
  · exact isDispersable_cycleGraph_two
  · have hn4 : 4 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    rw [isDispersable_iff, matchingBookThickness_cycleGraph_of_even_four hn4 he,
      maxDegree_cycleGraph (by omega)]

/-- Every odd cycle `cycleGraph n` of length `n ≥ 3` has matching book thickness `3`. -/
theorem matchingBookThickness_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    (cycleGraph n).matchingBookThickness = 3 := by
  apply le_antisymm
  · refine matchingBookThickness_le_of_isNoncrossingEdgeColoring
      (ω := finCongr (Fintype.card_fin n).symm)
      (c := cycleStepLabeling n 3 (by omega) 2)
      ⟨isProperEdgeColoring_cycleStepLabeling hn (by omega) 2 ⟨by simp; omega, by simp⟩,
        fun e₁ e₂ hcross ↦ False.elim (not_isChordCrossing_cycleGraph hn hcross)⟩
  · have hnb : ¬ (cycleGraph n).IsBipartite := by
      intro hbip
      have hle : (cycleGraph n).chromaticNumber ≤ 2 :=
        chromaticNumber_le_two_iff_isBipartite.mpr hbip
      have h3 : (cycleGraph n).chromaticNumber = 3 :=
        chromaticNumber_cycleGraph_of_odd n (by omega) ho
      rw [h3] at hle
      exact absurd hle (by decide)
    have hlb := (isRegularOfDegree_cycleGraph hn).maxDegree_add_one_le_matchingBookThickness hnb
    rwa [maxDegree_cycleGraph hn] at hlb

/-- Every odd cycle `cycleGraph n` of length `n ≥ 3` is nearly dispersable. -/
theorem isNearlyDispersable_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    (cycleGraph n).IsNearlyDispersable := by
  rw [isNearlyDispersable_iff, matchingBookThickness_cycleGraph_of_odd hn ho,
    maxDegree_cycleGraph hn]

/-- Non-vacuity witness for dispersability: the `4`-cycle `cycleGraph 4` is dispersable. -/
theorem isDispersable_cycleGraph_four : (cycleGraph 4).IsDispersable :=
  isDispersable_cycleGraph_of_even (by omega) ⟨2, rfl⟩

/-- Sharpness witness for near dispersability: the `3`-cycle `cycleGraph 3` is nearly
dispersable. -/
theorem isNearlyDispersable_cycleGraph_three : (cycleGraph 3).IsNearlyDispersable :=
  isNearlyDispersable_cycleGraph_of_odd (le_refl 3) ⟨1, rfl⟩

/-- Non-tautology witness for dispersability: the `3`-cycle `cycleGraph 3` is not dispersable. -/
theorem not_isDispersable_cycleGraph_three : ¬ (cycleGraph 3).IsDispersable := by
  rw [isDispersable_iff, matchingBookThickness_cycleGraph_of_odd (le_refl 3) ⟨1, rfl⟩,
    maxDegree_cycleGraph (le_refl 3)]
  decide

end CycleGraphs

end SimpleGraph
