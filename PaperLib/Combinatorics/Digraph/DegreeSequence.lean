module

public import PaperLib.Combinatorics.Digraph.Basic

import TauCeti.Combinatorics.Network.Hoffman

/-!
# Directed Degree Sequences: Fulkerson–Chen–Anstee and Berger's Theorem

Characterizations of realizable outdegree and indegree sequence pairs `(c, d)` by loopless
directed graphs (`Digraph V`) on finite vertex types:

1. **Digraphic degree pairs (`Digraph.IsDigraphic`)**:
   equivalence transport (`Digraph.isDigraphic_comp_equiv`), arc-reversal symmetry
   (`Digraph.IsDigraphic.reverse`, `Digraph.isDigraphic_reverse_iff`), zero realization
   (`Digraph.isDigraphic_zero`), handshaking sum equality (`Digraph.IsDigraphic.sum_eq`),
   strict capacity bounds (`Digraph.IsDigraphic.outDegree_lt_card`,
   `Digraph.IsDigraphic.inDegree_lt_card`), and subset necessity
   (`Digraph.IsDigraphic.subset_ineq`).
2. **Fulkerson–Chen–Anstee theorem (`Digraph.isDigraphic_iff_forall_subset`)**:
   full subset characterization on an arbitrary finite vertex type `V`, proved via Hoffman's
   integral prescribed-excess feasibility theorem (`TauCeti.ExcessFlow.exists_mem_iff`) on the
   bipartite duplicate `V ⊕ V`.
3. **Berger's theorem (2014)**:
   right-hand threshold function `Digraph.bergerLHS` and drop-index predicate
   `Digraph.IsBergerIndex`; reduction of the `2^n` subset inequalities for antitone outdegree
   sequence `c` and arbitrary indegree sequence `d` to the Berger drop indices
   (`Digraph.isDigraphic_iff_berger`) and to all prefix lengths `1 ≤ k ≤ n`
   (`Digraph.isDigraphic_iff_berger_all`); plus monotonicity under sorting `d` into nonincreasing
   order (`Digraph.bergerLHS_antitone_le`).
4. **Concrete witnesses on `Fin 3`**:
   a realizable balanced sequence via the directed `3`-cycle (`Digraph.isDigraphic_fin3_witness`)
   and a sharp non-realizable sequence satisfying sum equality, `< 3` bounds, and Berger
   inequalities at `k = 1` and `k = 3` while failing at `k = 2`
   (`Digraph.not_isDigraphic_fin3_witness`).

## Main declarations

- `Digraph.IsDigraphic`, `Digraph.isDigraphic_def`, `Digraph.isDigraphic_comp_equiv`,
  `Digraph.IsDigraphic.reverse`, `Digraph.isDigraphic_reverse_iff`, `Digraph.isDigraphic_zero`,
  `Digraph.IsDigraphic.sum_eq`, `Digraph.IsDigraphic.outDegree_lt_card`,
  `Digraph.IsDigraphic.inDegree_lt_card`, `Digraph.IsDigraphic.subset_ineq`
- `Digraph.isDigraphic_iff_forall_subset`
- `Digraph.bergerLHS`, `Digraph.bergerLHS_def`, `Digraph.bergerLHS_zero`,
  `Digraph.bergerLHS_eq_sum_min_sub_card`, `Digraph.IsBergerIndex`, `Digraph.isBergerIndex_def`,
  `Digraph.isBergerIndex_iff`, `Digraph.isDigraphic_iff_berger`,
  `Digraph.isDigraphic_iff_berger_all`, `Digraph.bergerLHS_antitone_le`
- `Digraph.isDigraphic_fin3_witness`, `Digraph.not_isDigraphic_fin3_witness`

## References

* Péter L. Erdős, Gábor Lippner, Na'ama Nevo, Lajos Soukup, *P-stable degree sequence regions
  for bipartite and directed graphs*, arXiv:2610.35777 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Digraph

/-! ### 1. Digraphic Degree Pairs -/

section IsDigraphic

/-- A pair of degree functions `(c, d)` on a finite vertex type `V` is *digraphic* if there
exists a loopless digraph `G` on `V` with `G.outDegree v = c v` and `G.inDegree v = d v` for every
`v: V`. -/
def IsDigraphic {V : Type*} [Fintype V] (c d : V → ℕ) : Prop :=
  ∃ G : Digraph V, G.IsLoopless ∧ (∀ v, G.outDegree v = c v) ∧ (∀ v, G.inDegree v = d v)

/-- Definitional characterization of `Digraph.IsDigraphic`. -/
theorem isDigraphic_def {V : Type*} [Fintype V] (c d : V → ℕ) :
    IsDigraphic c d ↔
      ∃ G : Digraph V, G.IsLoopless ∧ (∀ v, G.outDegree v = c v) ∧ (∀ v, G.inDegree v = d v) :=
  Iff.rfl

/-- Being digraphic is invariant under relabeling vertices along an equivalence. -/
@[simp, grind =]
theorem isDigraphic_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (c d : W → ℕ) :
    IsDigraphic (c ∘ e) (d ∘ e) ↔ IsDigraphic c d := by
  constructor
  · rintro ⟨G, hloop, hout, hin⟩
    let G' : Digraph W := ⟨fun w₁ w₂ ↦ G.Adj (e.symm w₁) (e.symm w₂)⟩
    let φ : G.Iso G' := ⟨e, by intro a b; simp [G']⟩
    refine ⟨G', φ.isLoopless_iff.mp hloop, fun w ↦ ?_, fun w ↦ ?_⟩
    · have h := φ.outDegree_eq (e.symm w)
      simp only [φ, RelIso.coe_fn_mk, e.apply_symm_apply] at h
      simpa using h.trans (hout (e.symm w))
    · have h := φ.inDegree_eq (e.symm w)
      simp only [φ, RelIso.coe_fn_mk, e.apply_symm_apply] at h
      simpa using h.trans (hin (e.symm w))
  · rintro ⟨G, hloop, hout, hin⟩
    let G' : Digraph V := ⟨fun u v ↦ G.Adj (e u) (e v)⟩
    let φ : G'.Iso G := ⟨e, by intro a b; rfl⟩
    refine ⟨G', φ.isLoopless_iff.mpr hloop, fun v ↦ ?_, fun v ↦ ?_⟩
    · exact (φ.outDegree_eq v).symm.trans (hout (e v))
    · exact (φ.inDegree_eq v).symm.trans (hin (e v))

/-- Reversing all arcs swaps the outdegree and indegree sequences of a digraphic pair. -/
theorem IsDigraphic.reverse {V : Type*} [Fintype V] {c d : V → ℕ} (h : IsDigraphic c d) :
    IsDigraphic d c := by
  rcases h with ⟨G, hloop, hout, hin⟩
  exact ⟨G.reverse, isLoopless_reverse_iff.mpr hloop,
    fun v ↦ (outDegree_reverse G v).trans (hin v),
    fun v ↦ (inDegree_reverse G v).trans (hout v)⟩

/-- A pair `(d, c)` is digraphic if and only if `(c, d)` is digraphic. -/
theorem isDigraphic_reverse_iff {V : Type*} [Fintype V] (c d : V → ℕ) :
    IsDigraphic d c ↔ IsDigraphic c d :=
  ⟨IsDigraphic.reverse, IsDigraphic.reverse⟩

/-- The all-zero degree pair on any finite vertex type is digraphic (realized by `⊥`). -/
@[simp]
theorem isDigraphic_zero {V : Type*} [Fintype V] : IsDigraphic (0 : V → ℕ) 0 :=
  ⟨⊥, isLoopless_bot, fun v ↦ outDegree_bot v, fun v ↦ inDegree_bot v⟩

/-- Directed handshaking: every digraphic pair `(c, d)` has equal total outdegree and indegree. -/
theorem IsDigraphic.sum_eq {V : Type*} [Fintype V] {c d : V → ℕ} (h : IsDigraphic c d) :
    ∑ v, c v = ∑ v, d v := by
  rcases h with ⟨G, _, hout, hin⟩
  calc
    ∑ v, c v = ∑ v, G.outDegree v := Finset.sum_congr rfl fun v _ ↦ (hout v).symm
    _ = ∑ v, G.inDegree v := G.sum_outDegree_eq_sum_inDegree
    _ = ∑ v, d v := Finset.sum_congr rfl fun v _ ↦ hin v

/-- Every outdegree in a digraphic pair on `V` is strictly less than `Fintype.card V`. -/
theorem IsDigraphic.outDegree_lt_card {V : Type*} [Fintype V] {c d : V → ℕ}
    (h : IsDigraphic c d) (v : V) : c v < Fintype.card V := by
  classical
  rcases h with ⟨G, hloop, hout, _⟩
  rw [← hout v, outDegree_eq_card_filter]
  have hsub : univ.filter (fun w ↦ G.Adj v w) ⊆ univ.erase v := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    exact mem_erase.mpr ⟨fun heq ↦ hloop v (heq ▸ hw), mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [card_erase_of_mem (mem_univ v), card_univ] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Every indegree in a digraphic pair on `V` is strictly less than `Fintype.card V`. -/
theorem IsDigraphic.inDegree_lt_card {V : Type*} [Fintype V] {c d : V → ℕ}
    (h : IsDigraphic c d) (v : V) : d v < Fintype.card V :=
  h.reverse.outDegree_lt_card v

/-- Necessary subset inequality for digraphic degree pairs: for every `S: Finset V`, the total
outdegree on `S` is at most `(∑ v ∈ S, min (d v) (S.card - 1)) + ∑ v ∈ Sᶜ, min (d v) S.card`. -/
theorem IsDigraphic.subset_ineq {V : Type*} [Fintype V] [DecidableEq V] {c d : V → ℕ}
    (h : IsDigraphic c d) (S : Finset V) :
    ∑ v ∈ S, c v ≤ (∑ v ∈ S, min (d v) (S.card - 1)) + ∑ v ∈ Sᶜ, min (d v) S.card := by
  classical
  rcases h with ⟨G, hloop, hout, hin⟩
  have hcount :
      ∑ u ∈ S, c u = ∑ w : V, #(S.filter fun u ↦ G.Adj u w) := by
    calc
      ∑ u ∈ S, c u = ∑ u ∈ S, G.outDegree u := Finset.sum_congr rfl fun u _ ↦ (hout u).symm
      _ = ∑ u ∈ S, #{w : V | G.Adj u w} :=
        Finset.sum_congr rfl fun u _ ↦ G.outDegree_eq_card_filter u
      _ = ∑ u ∈ S, ∑ w : V, (if G.Adj u w then 1 else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [Finset.card_filter]
      _ = ∑ w : V, ∑ u ∈ S, (if G.Adj u w then 1 else 0) := Finset.sum_comm
      _ = ∑ w : V, #(S.filter fun u ↦ G.Adj u w) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [Finset.card_filter]
  rw [hcount, ← Finset.sum_add_sum_compl S]
  refine Nat.add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun w hw ↦ le_min ?_ ?_
    · rw [← hin w, inDegree_eq_card_filter]
      exact Finset.card_le_card fun u hu ↦ by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
    · have hsub : (S.filter fun u ↦ G.Adj u w) ⊆ S.erase w := fun u hu ↦ by
        simp only [mem_filter] at hu
        exact mem_erase.mpr ⟨fun heq ↦ hloop w (heq ▸ hu.2), hu.1⟩
      exact (Finset.card_le_card hsub).trans_eq (card_erase_of_mem hw)
  · refine Finset.sum_le_sum fun w _ ↦ le_min ?_ ?_
    · rw [← hin w, inDegree_eq_card_filter]
      exact Finset.card_le_card fun u hu ↦ by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.2
    · exact Finset.card_le_card (Finset.filter_subset _ _)

end IsDigraphic

/-! ### 2. Fulkerson–Chen–Anstee Theorem -/

section FulkersonChenAnstee

private def fcaArrow (V : Type*) : (V ⊕ V) → (V ⊕ V) → Type
  | .inl _, .inr _ => PUnit
  | _, _ => PEmpty

private instance instFintypeFcaArrow (V : Type*) :
    ∀ x y : V ⊕ V, Fintype (fcaArrow V x y)
  | .inl _, .inr _ => inferInstanceAs (Fintype PUnit)
  | .inl _, .inl _ | .inr _, .inl _ | .inr _, .inr _ => inferInstanceAs (Fintype PEmpty)

private def fcaHi {V : Type*} [DecidableEq V] : TauCeti.Assignment (fcaArrow V) ℤ :=
  fun ⦃x y⦄ e ↦ match x, y, e with
    | .inl u, .inr v, _ => if u = v then 0 else 1

private lemma fcaZero_le_fcaHi {V : Type*} [DecidableEq V] :
    (0 : TauCeti.Assignment (fcaArrow V) ℤ) ≤ fcaHi := by
  intro x y e
  cases x with
  | inl u =>
    cases y with
    | inl _ => exact PEmpty.elim e
    | inr v => change (0 : ℤ) ≤ if u = v then 0 else 1; split_ifs <;> decide
  | inr _ => exact PEmpty.elim e

private def fcaExcess {V : Type*} (c d : V → ℕ) : V ⊕ V → ℤ
  | .inl u => -(c u : ℤ)
  | .inr v => (d v : ℤ)

private lemma fcaExcess_sum_eq_zero_iff {V : Type*} [Fintype V] (c d : V → ℕ) :
    ∑ x : V ⊕ V, fcaExcess c d x = 0 ↔ ∑ v, c v = ∑ v, d v := by
  simp only [Fintype.sum_sum_type, fcaExcess, Finset.sum_neg_distrib, neg_add_eq_zero]
  norm_cast

private lemma fcaExcessAt_inl {V : Type*} [Fintype V]
    (f : TauCeti.Assignment (fcaArrow V) ℤ) (u : V) :
    TauCeti.excessAt f (.inl u) = -∑ v : V, f (x := .inl u) (y := .inr v) PUnit.unit := by
  rw [TauCeti.excessAt_def]
  simp only [Fintype.sum_sum_type]
  have h1 : ∑ w : V, ∑ e : fcaArrow V (.inl w) (.inl u), f e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  have h2 : ∑ w : V, ∑ e : fcaArrow V (.inr w) (.inl u), f e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  have h3 : ∑ w : V, ∑ e : fcaArrow V (.inl u) (.inl w), f e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  have h4 : ∑ v : V, ∑ e : fcaArrow V (.inl u) (.inr v), f e =
      ∑ v : V, f (x := .inl u) (y := .inr v) PUnit.unit :=
    Finset.sum_congr rfl fun v _ ↦ Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim
  rw [h1, h2, h3, h4, add_zero, zero_add, zero_sub]

private lemma fcaExcessAt_inr {V : Type*} [Fintype V]
    (f : TauCeti.Assignment (fcaArrow V) ℤ) (v : V) :
    TauCeti.excessAt f (.inr v) = ∑ u : V, f (x := .inl u) (y := .inr v) PUnit.unit := by
  rw [TauCeti.excessAt_def]
  simp only [Fintype.sum_sum_type]
  have h1 : ∑ u : V, ∑ e : fcaArrow V (.inl u) (.inr v), f e =
      ∑ u : V, f (x := .inl u) (y := .inr v) PUnit.unit :=
    Finset.sum_congr rfl fun u _ ↦ Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim
  have h2 : ∑ u : V, ∑ e : fcaArrow V (.inr u) (.inr v), f e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  have h3 : ∑ w : V, ∑ e : fcaArrow V (.inr v) (.inl w), f e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  have h4 : ∑ w : V, ∑ e : fcaArrow V (.inr v) (.inr w), f e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  rw [h1, h2, h3, h4, add_zero, add_zero, sub_zero]

private lemma isDigraphic_iff_exists_fcaFlow {V : Type*} [Fintype V] [DecidableEq V]
    (c d : V → ℕ) :
    IsDigraphic c d ↔ Nonempty (TauCeti.ExcessFlow (0 : TauCeti.Assignment (fcaArrow V) ℤ)
      fcaHi (fcaExcess c d)) := by
  classical
  constructor
  · rintro ⟨G, hloop, hout, hin⟩
    let f : TauCeti.Assignment (fcaArrow V) ℤ := fun ⦃x y⦄ e ↦
      match x, y, e with
      | .inl u, .inr v, _ => if G.Adj u v then 1 else 0
    refine ⟨⟨f, ⟨?_, ?_⟩, ?_⟩⟩
    · intro x y e
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact PEmpty.elim e
        | inr v => change (0 : ℤ) ≤ if G.Adj u v then 1 else 0; split_ifs <;> decide
      | inr _ => exact PEmpty.elim e
    · intro x y e
      cases x with
      | inl u =>
        cases y with
        | inl _ => exact PEmpty.elim e
        | inr v =>
          change (if G.Adj u v then (1 : ℤ) else 0) ≤ if u = v then 0 else 1
          split_ifs with h1 h2
          · exact False.elim (hloop v (h2 ▸ h1))
          · exact le_rfl
          · exact le_rfl
          · exact by decide
      | inr _ => exact PEmpty.elim e
    · funext x
      cases x with
      | inl u =>
        rw [fcaExcessAt_inl, fcaExcess]
        have hsum : ∑ v : V, f (x := .inl u) (y := .inr v) PUnit.unit = (c u : ℤ) := by
          have h0 : ∑ v : V, (if G.Adj u v then (1 : ℤ) else 0) = (G.outDegree u : ℤ) := by
            rw [G.outDegree_eq_card_filter, Finset.card_filter]; push_cast; rfl
          simpa [f, hout u] using h0
        rw [hsum]
      | inr v =>
        rw [fcaExcessAt_inr, fcaExcess]
        have hsum : ∑ u : V, f (x := .inl u) (y := .inr v) PUnit.unit = (d v : ℤ) := by
          have h0 : ∑ u : V, (if G.Adj u v then (1 : ℤ) else 0) = (G.inDegree v : ℤ) := by
            rw [G.inDegree_eq_card_filter, Finset.card_filter]; push_cast; rfl
          simpa [f, hin v] using h0
        rw [hsum]
  · rintro ⟨f⟩
    let G : Digraph V := ⟨fun u v ↦ f.val (x := .inl u) (y := .inr v) PUnit.unit = 1⟩
    have hf01 : ∀ u v : V, f.val (x := .inl u) (y := .inr v) PUnit.unit =
        if G.Adj u v then (1 : ℤ) else 0 := by
      intro u v
      have hlo : 0 ≤ f.val (x := .inl u) (y := .inr v) PUnit.unit := f.mem_Icc.1 _ _ _
      have hhi : f.val (x := .inl u) (y := .inr v) PUnit.unit ≤
          fcaHi (x := .inl u) (y := .inr v) PUnit.unit := f.mem_Icc.2 _ _ _
      change f.val (x := .inl u) (y := .inr v) PUnit.unit ≤ if u = v then (0 : ℤ) else 1 at hhi
      split_ifs with hadj
      · exact hadj
      · change f.val (x := .inl u) (y := .inr v) PUnit.unit ≠ 1 at hadj
        by_cases huv : u = v <;> simp only [huv, ↓reduceIte] at hhi <;> omega
    refine ⟨G, fun v hv ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · have hhi : f.val (x := .inl v) (y := .inr v) PUnit.unit ≤
          fcaHi (x := .inl v) (y := .inr v) PUnit.unit := f.mem_Icc.2 _ _ _
      change f.val (x := .inl v) (y := .inr v) PUnit.unit = 1 at hv
      change f.val (x := .inl v) (y := .inr v) PUnit.unit ≤ if v = v then (0 : ℤ) else 1 at hhi
      simp only [↓reduceIte] at hhi
      omega
    · have hex := f.excessAt_eq (.inl u)
      rw [fcaExcessAt_inl, fcaExcess] at hex
      have hsum : (G.outDegree u : ℤ) = (c u : ℤ) := by
        calc
          (G.outDegree u : ℤ) = ∑ v : V, (if G.Adj u v then (1 : ℤ) else 0) := by
            rw [G.outDegree_eq_card_filter, Finset.card_filter]; push_cast; rfl
          _ = ∑ v : V, f.val (x := .inl u) (y := .inr v) PUnit.unit :=
            Finset.sum_congr rfl fun v _ ↦ (hf01 u v).symm
          _ = (c u : ℤ) := by omega
      exact Int.ofNat.inj hsum
    · have hex := f.excessAt_eq (.inr v)
      rw [fcaExcessAt_inr, fcaExcess] at hex
      have hsum : (G.inDegree v : ℤ) = (d v : ℤ) := by
        calc
          (G.inDegree v : ℤ) = ∑ u : V, (if G.Adj u v then (1 : ℤ) else 0) := by
            rw [G.inDegree_eq_card_filter, Finset.card_filter]; push_cast; rfl
          _ = ∑ u : V, f.val (x := .inl u) (y := .inr v) PUnit.unit :=
            Finset.sum_congr rfl fun u _ ↦ (hf01 u v).symm
          _ = (d v : ℤ) := hex
      exact Int.ofNat.inj hsum

private lemma arrowSum_fcaHi_eq {V : Type*} [Fintype V] [DecidableEq V] (T : Finset (V ⊕ V)) :
    TauCeti.arrowSum (fcaHi (V := V)) Tᶜ T =
      ∑ u ∈ (univ.filter fun u : V ↦ Sum.inl u ∈ T)ᶜ,
        ∑ v ∈ univ.filter fun v : V ↦ Sum.inr v ∈ T, if u = v then (0 : ℤ) else 1 := by
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp only [Fintype.sum_sum_type]
  have hzero1 : ∀ x : V ⊕ V,
      ∑ y : V, ∑ e : fcaArrow V x (.inl y), (if x ∈ Tᶜ ∧ Sum.inl y ∈ T then fcaHi e else 0) =
        0 := fun x ↦ Finset.sum_eq_zero fun _ _ ↦ by
    cases x <;> exact Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  have hzero2 : ∀ x : V,
      ∑ y : V, ∑ e : fcaArrow V (.inr x) (.inr y),
        (if Sum.inr x ∈ Tᶜ ∧ Sum.inr y ∈ T then fcaHi e else 0) = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ Fintype.sum_eq_zero _ fun e ↦ PEmpty.elim e
  simp only [hzero1, hzero2, zero_add, add_zero, Finset.sum_const_zero]
  have hp : ∀ u v : V,
      (∑ e : fcaArrow V (.inl u) (.inr v),
        if Sum.inl u ∈ Tᶜ ∧ Sum.inr v ∈ T then fcaHi e else 0) =
        if Sum.inl u ∉ T ∧ Sum.inr v ∈ T then (if u = v then (0 : ℤ) else 1) else 0 := by
    intro u v
    refine (Fintype.sum_eq_single (PUnit.unit : fcaArrow V (.inl u) (.inr v))
      fun e h ↦ (h (by cases e; rfl)).elim).trans ?_
    simp only [mem_compl]; rfl
  simp_rw [hp]
  have hrow : ∀ u : V,
      (∑ v : V, if Sum.inl u ∉ T ∧ Sum.inr v ∈ T then (if u = v then (0 : ℤ) else 1) else 0) =
        if Sum.inl u ∉ T then
          ∑ v ∈ univ.filter fun v : V ↦ Sum.inr v ∈ T, (if u = v then (0 : ℤ) else 1)
        else 0 := by
    intro u
    by_cases hu : Sum.inl u ∉ T
    · simp only [hu, not_false_eq_true, true_and, ↓reduceIte, ← Finset.sum_filter]
    · simp [hu]
  simp_rw [hrow, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_compl]

private lemma sum_fcaExcess_eq {V : Type*} [Fintype V] [DecidableEq V]
    (c d : V → ℕ) (T : Finset (V ⊕ V)) :
    ∑ x ∈ T, fcaExcess c d x =
      (∑ v ∈ univ.filter fun v : V ↦ Sum.inr v ∈ T, (d v : ℤ)) -
        ∑ u ∈ univ.filter fun u : V ↦ Sum.inl u ∈ T, (c u : ℤ) := by
  have hneg : ∀ u : V, (if Sum.inl u ∈ T then -(c u : ℤ) else 0) =
      -(if Sum.inl u ∈ T then (c u : ℤ) else 0) := fun u ↦ by split_ifs <;> simp
  calc
    ∑ x ∈ T, fcaExcess c d x = ∑ x : V ⊕ V, (if x ∈ T then fcaExcess c d x else 0) := by
      rw [← Finset.sum_filter]; simp
    _ = (∑ u : V, if Sum.inl u ∈ T then -(c u : ℤ) else 0) +
          ∑ v : V, if Sum.inr v ∈ T then (d v : ℤ) else 0 := by
      simp only [Fintype.sum_sum_type, fcaExcess]
    _ = -(∑ u ∈ univ.filter fun u : V ↦ Sum.inl u ∈ T, (c u : ℤ)) +
          ∑ v ∈ univ.filter fun v : V ↦ Sum.inr v ∈ T, (d v : ℤ) := by
      simp_rw [hneg, Finset.sum_neg_distrib, ← Finset.sum_filter]
    _ = (∑ v ∈ univ.filter fun v : V ↦ Sum.inr v ∈ T, (d v : ℤ)) -
          ∑ u ∈ univ.filter fun u : V ↦ Sum.inl u ∈ T, (c u : ℤ) :=
      neg_add_eq_sub _ _

private lemma sum_ite_ne_eq_card_sub {V : Type*} [DecidableEq V]
    (S : Finset V) (v : V) :
    (∑ u ∈ S, if u = v then (0 : ℕ) else 1) = if v ∈ S then S.card - 1 else S.card := by
  split_ifs with hv
  · have hfilt : S.filter (fun u ↦ u ≠ v) = S.erase v := by
      ext u; simp [mem_erase, and_comm]
    calc
      (∑ u ∈ S, if u = v then (0 : ℕ) else 1) = ∑ u ∈ S, if u ≠ v then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs <;> simp_all
      _ = #(S.filter fun u ↦ u ≠ v) := by rw [Finset.card_filter]
      _ = #(S.erase v) := by rw [hfilt]
      _ = S.card - 1 := Finset.card_erase_of_mem hv
  · calc
      (∑ u ∈ S, if u = v then (0 : ℕ) else 1) = ∑ _u ∈ S, 1 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        split_ifs with huv
        · exact False.elim (hv (huv ▸ hu))
        · rfl
      _ = S.card := by simp

/-- **Fulkerson–Chen–Anstee Theorem**: on any finite vertex type `V`, `(c, d)` is realized as the
outdegree and indegree sequences of a loopless digraph on `V` if and only if `∑ v, c v = ∑ v, d v`
and every `S: Finset V` satisfies
`∑ v ∈ S, c v ≤ (∑ v ∈ S, min (d v) (S.card - 1)) + ∑ v ∈ Sᶜ, min (d v) S.card`. -/
theorem isDigraphic_iff_forall_subset {V : Type*} [Fintype V] [DecidableEq V]
    (c d : V → ℕ) :
    IsDigraphic c d ↔
      (∑ v, c v = ∑ v, d v) ∧
      ∀ S : Finset V,
        ∑ v ∈ S, c v ≤
          (∑ v ∈ S, min (d v) (S.card - 1)) + ∑ v ∈ Sᶜ, min (d v) S.card := by
  rw [isDigraphic_iff_exists_fcaFlow]
  have hne :
      Nonempty (TauCeti.ExcessFlow (0 : TauCeti.Assignment (fcaArrow V) ℤ)
        fcaHi (fcaExcess c d)) ↔
      ∃ f : TauCeti.ExcessFlow (0 : TauCeti.Assignment (fcaArrow V) ℤ)
        fcaHi (fcaExcess c d), ∀ ⦃x y⦄ (e : fcaArrow V x y), f.val e ∈ (⊤ : AddSubgroup ℤ) :=
    ⟨fun ⟨f⟩ ↦ ⟨f, fun _ _ _ ↦ AddSubgroup.mem_top _⟩, fun ⟨f, _⟩ ↦ ⟨f⟩⟩
  rw [hne, TauCeti.ExcessFlow.exists_mem_iff fcaZero_le_fcaHi ⊤
    (fun _ _ _ ↦ AddSubgroup.mem_top _) (fun _ _ _ ↦ AddSubgroup.mem_top _)
    (fun _ ↦ AddSubgroup.mem_top _)]
  rw [fcaExcess_sum_eq_zero_iff]
  refine and_congr_right fun hsum ↦ ?_
  have hrhs_eq : ∀ S : Finset V,
      (∑ v ∈ S, min (d v) (S.card - 1)) + ∑ v ∈ Sᶜ, min (d v) S.card =
        ∑ v : V, min (d v) (if v ∈ S then S.card - 1 else S.card) := by
    intro S
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    · exact Finset.sum_congr rfl fun v hv ↦ by simp [mem_compl.mp hv]
  constructor
  · intro hcut S
    let B : Finset V := univ.filter fun v ↦ (if v ∈ S then S.card - 1 else S.card) ≤ d v
    let T : Finset (V ⊕ V) :=
      (Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪ (B.map ⟨Sum.inr, Sum.inr_injective⟩)
    have hA : (univ.filter fun u : V ↦ Sum.inl u ∈ T) = Sᶜ := by
      ext u; simp [T]
    have hB : (univ.filter fun v : V ↦ Sum.inr v ∈ T) = B := by
      ext v; simp [T]
    have hcT := hcut T
    rw [TauCeti.arrowSum_zero, add_zero, sum_fcaExcess_eq, arrowSum_fcaHi_eq, hA, hB,
      compl_compl] at hcT
    have hsum_cast : (∑ v ∈ B, (d v : ℤ)) - ∑ u ∈ Sᶜ, (c u : ℤ) =
        (∑ u ∈ S, (c u : ℤ)) - ∑ v ∈ Bᶜ, (d v : ℤ) := by
      have hc_eq : (∑ u ∈ S, (c u : ℤ)) + ∑ u ∈ Sᶜ, (c u : ℤ) = ∑ u : V, (c u : ℤ) :=
        Finset.sum_add_sum_compl S _
      have hd_eq : (∑ v ∈ B, (d v : ℤ)) + ∑ v ∈ Bᶜ, (d v : ℤ) = ∑ v : V, (d v : ℤ) :=
        Finset.sum_add_sum_compl B _
      have htot : ∑ u : V, (c u : ℤ) = ∑ v : V, (d v : ℤ) := by exact_mod_cast hsum
      omega
    have hnat : ∑ u ∈ S, c u ≤
        (∑ v ∈ Bᶜ, d v) + ∑ v ∈ B, (if v ∈ S then S.card - 1 else S.card) := by
      have harr : ∑ u ∈ S, ∑ v ∈ B, (if u = v then (0 : ℤ) else 1) =
          ∑ v ∈ B, ((if v ∈ S then S.card - 1 else S.card : ℕ) : ℤ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hs := sum_ite_ne_eq_card_sub S v
        have hs' : (∑ u ∈ S, if u = v then (0 : ℤ) else 1) =
            ((∑ u ∈ S, if u = v then (0 : ℕ) else 1 : ℕ) : ℤ) := by
          push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs <;> rfl
        rw [hs', hs]
      rw [hsum_cast, harr] at hcT
      exact_mod_cast (sub_le_iff_le_add'.mp hcT)
    refine hnat.trans_eq ?_
    rw [hrhs_eq, ← Finset.sum_add_sum_compl Bᶜ, compl_compl]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' : d v < if v ∈ S then S.card - 1 else S.card := by
        simp only [mem_compl, mem_filter, mem_univ, true_and, not_le, B] at hv; exact hv
      exact (min_eq_left hv'.le).symm
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' : (if v ∈ S then S.card - 1 else S.card) ≤ d v := by
        simp only [mem_filter, mem_univ, true_and, B] at hv; exact hv
      exact (min_eq_right hv').symm
  · intro hsub T
    rw [TauCeti.arrowSum_zero, add_zero, sum_fcaExcess_eq, arrowSum_fcaHi_eq]
    set A : Finset V := univ.filter fun u : V ↦ Sum.inl u ∈ T
    set B : Finset V := univ.filter fun v : V ↦ Sum.inr v ∈ T
    set S : Finset V := Aᶜ
    have hsubS := hsub S
    rw [hrhs_eq] at hsubS
    have hle : ∑ v : V, min (d v) (if v ∈ S then S.card - 1 else S.card) ≤
        (∑ v ∈ Bᶜ, d v) + ∑ v ∈ B, (if v ∈ S then S.card - 1 else S.card) := by
      rw [← Finset.sum_add_sum_compl Bᶜ, compl_compl]
      exact Nat.add_le_add (Finset.sum_le_sum fun v _ ↦ min_le_left _ _)
        (Finset.sum_le_sum fun v _ ↦ min_le_right _ _)
    have hnat : ∑ u ∈ S, c u ≤
        (∑ v ∈ Bᶜ, d v) + ∑ v ∈ B, (if v ∈ S then S.card - 1 else S.card) :=
      hsubS.trans hle
    have hint : (∑ v ∈ B, (d v : ℤ)) - ∑ u ∈ A, (c u : ℤ) ≤
        ∑ v ∈ B, ((if v ∈ S then S.card - 1 else S.card : ℕ) : ℤ) := by
      have hc_eq : (∑ u ∈ A, (c u : ℤ)) + ∑ u ∈ S, (c u : ℤ) = ∑ u : V, (c u : ℤ) := by
        simpa [S] using Finset.sum_add_sum_compl A (fun u ↦ (c u : ℤ))
      have hd_eq : (∑ v ∈ B, (d v : ℤ)) + ∑ v ∈ Bᶜ, (d v : ℤ) = ∑ v : V, (d v : ℤ) :=
        Finset.sum_add_sum_compl B _
      have htot : ∑ u : V, (c u : ℤ) = ∑ v : V, (d v : ℤ) := by exact_mod_cast hsum
      have hnat' : (∑ u ∈ S, (c u : ℤ)) ≤
          (∑ v ∈ Bᶜ, (d v : ℤ)) + ∑ v ∈ B, ((if v ∈ S then S.card - 1 else S.card : ℕ) : ℤ) := by
        exact_mod_cast hnat
      omega
    refine hint.trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs := sum_ite_ne_eq_card_sub S v
    have hs' : (∑ u ∈ S, if u = v then (0 : ℤ) else 1) =
        ((∑ u ∈ S, if u = v then (0 : ℕ) else 1 : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs <;> rfl
    rw [hs', hs]

end FulkersonChenAnstee

/-! ### 3. Berger's Theorem (2014) -/

section Berger

/-- The right-hand threshold sum in Berger's criterion for indegree sequence `d : Fin n → ℕ` at
prefix index `k : ℕ`: `∑_{i < k} min(d i, k - 1) + ∑_{k ≤ i} min(d i, k)`. -/
def bergerLHS {n : ℕ} (d : Fin n → ℕ) (k : ℕ) : ℕ :=
  (∑ i : Fin n with i.val < k, min (d i) (k - 1)) +
    ∑ i : Fin n with k ≤ i.val, min (d i) k

/-- Definitional unfolding of `Digraph.bergerLHS`. -/
lemma bergerLHS_def {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    bergerLHS d k =
      (∑ i : Fin n with i.val < k, min (d i) (k - 1)) +
        ∑ i : Fin n with k ≤ i.val, min (d i) k :=
  rfl

/-- At threshold `k = 0`, `bergerLHS d 0` vanishes. -/
@[simp]
theorem bergerLHS_zero {n : ℕ} (d : Fin n → ℕ) : bergerLHS d 0 = 0 := by
  simp [bergerLHS_def]

private lemma fcaRHS_add_card_eq_sum_min {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) (S : Finset V) :
    (∑ v ∈ S, min (d v) (S.card - 1)) + (∑ v ∈ Sᶜ, min (d v) S.card) +
        #(S.filter fun v ↦ S.card ≤ d v) =
      ∑ v : V, min (d v) S.card := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero.mp hS]
    simp
  · have hfilt : #(S.filter fun v ↦ S.card ≤ d v) =
        ∑ v ∈ S, if S.card ≤ d v then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hfilt, add_assoc, add_comm (∑ v ∈ Sᶜ, min (d v) S.card), ← add_assoc,
      ← Finset.sum_add_distrib]
    have hS_eq : ∑ v ∈ S, (min (d v) (S.card - 1) + if S.card ≤ d v then 1 else 0) =
        ∑ v ∈ S, min (d v) S.card := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> omega
    rw [hS_eq, Finset.sum_add_sum_compl S]

private lemma bergerLHS_add_card_eq_sum_min {n : ℕ} (d : Fin n → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    bergerLHS d k + (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ k ≤ d i).card =
      ∑ i : Fin n, min (d i) k := by
  rw [bergerLHS_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ k ≤ d i).card =
      ∑ i : Fin n with i.val < k, if k ≤ d i then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp_all
  rw [hfilt, add_assoc, add_comm (∑ i : Fin n with k ≤ i.val, min (d i) k), ← add_assoc,
    ← Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n with i.val < k, (min (d i) (k - 1) + if k ≤ d i then 1 else 0) =
      ∑ i : Fin n with i.val < k, min (d i) k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  rw [h1]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < k)
      (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : (Finset.univ.filter fun i : Fin n ↦ i.val < k) ∪
      (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val) = Finset.univ := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  rw [← Finset.sum_union hdisj, hunion]

/-- Subtraction formula for `bergerLHS`: for `1 ≤ k`,
`bergerLHS d k = (∑ i, min (d i) k) - #{i : Fin n | i.1 < k ∧ k ≤ d i}`. -/
theorem bergerLHS_eq_sum_min_sub_card {n : ℕ} (d : Fin n → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    bergerLHS d k =
      (∑ i : Fin n, min (d i) k) -
        (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ k ≤ d i).card :=
  Nat.eq_sub_of_add_eq (bergerLHS_add_card_eq_sum_min d hk)

/-- `k : ℕ` is a *Berger index* of `c : Fin n → ℕ` if `1 ≤ k ≤ n` and either `k = n` or
`c k < c (k - 1)` (the right endpoint of a constant plateau of `c`, or `n`). -/
def IsBergerIndex {n : ℕ} (c : Fin n → ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ (k = n ∨ ∃ h : k < n, c ⟨k, h⟩ < c ⟨k - 1, by omega⟩)

/-- Definitional unfolding of `Digraph.IsBergerIndex`. -/
lemma isBergerIndex_def {n : ℕ} (c : Fin n → ℕ) (k : ℕ) :
    IsBergerIndex c k ↔
      1 ≤ k ∧ k ≤ n ∧ (k = n ∨ ∃ h : k < n, c ⟨k, h⟩ < c ⟨k - 1, by omega⟩) :=
  Iff.rfl

/-- Characterization of `Digraph.IsBergerIndex`. -/
@[simp, grind =]
theorem isBergerIndex_iff {n : ℕ} (c : Fin n → ℕ) (k : ℕ) :
    IsBergerIndex c k ↔
      1 ≤ k ∧ k ≤ n ∧ (k = n ∨ ∃ h : k < n, c ⟨k, h⟩ < c ⟨k - 1, by omega⟩) :=
  Iff.rfl

private def prefixFinset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < k

private lemma prefixFinset_card {n k : ℕ} (hk : k ≤ n) : (prefixFinset n k).card = k := by
  have hbij : prefixFinset n k =
      (Finset.univ : Finset (Fin k)).map
        ⟨fun i : Fin k ↦ ⟨i.val, i.isLt.trans_le hk⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [prefixFinset, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma prefixFinset_compl {n k : ℕ} :
    (prefixFinset n k)ᶜ = Finset.univ.filter fun i : Fin n ↦ k ≤ i.val := by
  ext i; simp [prefixFinset]

private lemma downward_closed_eq_prefixFinset {n : ℕ} {P : Finset (Fin n)}
    (hdown : ∀ i j : Fin n, i ≤ j → j ∈ P → i ∈ P) :
    P = prefixFinset n P.card := by
  have hsub : P ⊆ prefixFinset n P.card := by
    intro j hj
    simp only [prefixFinset, mem_filter, mem_univ, true_and]
    by_contra hge
    rw [not_lt] at hge
    have hpref : prefixFinset n (j.val + 1) ⊆ P := fun i hi ↦ by
      simp only [prefixFinset, mem_filter, mem_univ, true_and] at hi
      exact hdown i j (Fin.le_iff_val_le_val.mpr (by omega)) hj
    have hcard := Finset.card_le_card hpref
    rw [prefixFinset_card (by omega)] at hcard
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [prefixFinset_card (Finset.card_le_univ P |>.trans_eq (Fintype.card_fin n))]

private def fcaRHS {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Finset V) : ℕ :=
  (∑ v ∈ S, min (d v) (S.card - 1)) + ∑ v ∈ Sᶜ, min (d v) S.card

private lemma fcaRHS_prefixFinset {n : ℕ} (d : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) :
    fcaRHS d (prefixFinset n k) = bergerLHS d k := by
  rw [fcaRHS, bergerLHS_def, prefixFinset_card hk, prefixFinset_compl]
  rfl

private def bergerGap {V : Type*} [Fintype V] [DecidableEq V]
    (c d : V → ℕ) (S : Finset V) : ℤ :=
  (fcaRHS d S : ℤ) - ∑ v ∈ S, (c v : ℤ)

private lemma bergerGap_empty {V : Type*} [Fintype V] [DecidableEq V] (c d : V → ℕ) :
    bergerGap c d ∅ = 0 := by
  simp [bergerGap, fcaRHS]

private lemma bergerGap_swap_le {V : Type*} [Fintype V] [DecidableEq V]
    (c d : V → ℕ) {S : Finset V} {i j : V} (hi : i ∉ S) (hj : j ∈ S)
    (hcij : c j + 1 ≤ c i) :
    bergerGap c d (insert i (S.erase j)) ≤ bergerGap c d S := by
  set S' := insert i (S.erase j)
  have hi' : i ∉ S.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
  have hcard : S'.card = S.card := by
    rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hj]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  have hsum_c : ∑ v ∈ S, c v + 1 ≤ ∑ v ∈ S', c v := by
    have h1 : ∑ v ∈ S', c v = c i + ∑ v ∈ S.erase j, c v :=
      Finset.sum_insert hi'
    have h2 : c j + ∑ v ∈ S.erase j, c v = ∑ v ∈ S, c v :=
      Finset.add_sum_erase S c hj
    omega
  have hsub_filt : (S.filter fun v ↦ S.card ≤ d v) ⊆
      insert j (S'.filter fun v ↦ S'.card ≤ d v) := by
    intro v hv
    rw [mem_filter] at hv
    by_cases hvj : v = j
    · subst hvj; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨mem_insert_of_mem (mem_erase.mpr ⟨hvj, hv.1⟩), hcard.symm ▸ hv.2⟩)
  have hfilt_le : #(S.filter fun v ↦ S.card ≤ d v) ≤
      #(S'.filter fun v ↦ S'.card ≤ d v) + 1 :=
    (Finset.card_le_card hsub_filt).trans (Finset.card_insert_le _ _)
  have hR1 := fcaRHS_add_card_eq_sum_min d S
  have hR2 := fcaRHS_add_card_eq_sum_min d S'
  rw [← fcaRHS] at hR1 hR2
  have hfilt_eq : #(S'.filter fun v ↦ S'.card ≤ d v) = #(S'.filter fun v ↦ S.card ≤ d v) := by
    simp [hcard]
  rw [hfilt_eq] at hfilt_le
  rw [hcard] at hR2
  have hR_le : fcaRHS d S' ≤ fcaRHS d S + 1 := by omega
  rw [bergerGap, bergerGap]
  have hsum_c_int : (∑ v ∈ S, (c v : ℤ)) + 1 ≤ ∑ v ∈ S', (c v : ℤ) := by exact_mod_cast hsum_c
  have hR_int : (fcaRHS d S' : ℤ) ≤ (fcaRHS d S : ℤ) + 1 := by exact_mod_cast hR_le
  omega

private lemma fcaRHS_insert_eq {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) {T : Finset V} {u w : V} (hu : u ∈ T) (hw : w ∉ T) :
    fcaRHS d (insert w T) =
      fcaRHS d T + #(T.filter fun i ↦ T.card ≤ d i) +
        #((insert w T)ᶜ.filter fun i ↦ T.card + 1 ≤ d i) := by
  have hcard : (insert w T).card = T.card + 1 := Finset.card_insert_of_notMem hw
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hTc : Tᶜ = insert w (insert w T)ᶜ := by
    ext i
    simp only [mem_compl, mem_insert]
    by_cases hiw : i = w <;> by_cases hiT : i ∈ T <;> simp [hiw, hiT, hw]
  have hw_not : w ∉ (insert w T)ᶜ := by simp
  have hf1 : fcaRHS d (insert w T) = min (d w) T.card + (∑ i ∈ T, min (d i) T.card) +
      ∑ i ∈ (insert w T)ᶜ, min (d i) (T.card + 1) := by
    rw [fcaRHS, hcard, Nat.add_sub_cancel, Finset.sum_insert hw, add_assoc]
  have hf2 : fcaRHS d T = min (d w) T.card + (∑ i ∈ T, min (d i) (T.card - 1)) +
      ∑ i ∈ (insert w T)ᶜ, min (d i) T.card := by
    rw [fcaRHS, hTc, Finset.sum_insert hw_not]; ring
  have hA : ∑ i ∈ T, min (d i) T.card =
      (∑ i ∈ T, min (d i) (T.card - 1)) + #(T.filter fun i ↦ T.card ≤ d i) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  have hB : ∑ i ∈ (insert w T)ᶜ, min (d i) (T.card + 1) =
      (∑ i ∈ (insert w T)ᶜ, min (d i) T.card) +
        #((insert w T)ᶜ.filter fun i ↦ T.card + 1 ≤ d i) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  omega

private lemma fcaRHS_erase_eq {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℕ) {T : Finset V} {u : V} (hu : u ∈ T) :
    fcaRHS d T =
      fcaRHS d (T.erase u) + #((T.erase u).filter fun i ↦ T.card - 1 ≤ d i) +
        #(Tᶜ.filter fun i ↦ T.card ≤ d i) := by
  by_cases h1 : T.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hua : u = a := mem_singleton.mp (ha ▸ hu)
    subst hua
    have hTe : T.erase u = ∅ := by rw [ha]; simp
    have hfTe : fcaRHS d (T.erase u) = 0 := by rw [hTe]; simp [fcaRHS]
    rw [hfTe, hTe, h1, fcaRHS, h1]
    simp only [Nat.sub_self, _root_.min_zero, Finset.sum_const_zero, Finset.filter_empty,
      Finset.card_empty, zero_add]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  · have hcard : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem hu
    have hge2 : 2 ≤ T.card := by
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, hu⟩
      omega
    obtain ⟨v, hv⟩ : ∃ v, v ∈ T.erase u := Finset.card_pos.mp (by omega)
    have hrec := fcaRHS_insert_eq d hv (Finset.notMem_erase u T)
    rw [Finset.insert_erase hu, hcard] at hrec
    have hsub1 : T.card - 1 + 1 = T.card := by omega
    rw [hsub1] at hrec
    exact hrec

private lemma bergerGap_convex_le {V : Type*} [Fintype V] [DecidableEq V]
    (c d : V → ℕ) {T : Finset V} {u w : V} (hu : u ∈ T) (hw : w ∉ T) (hc : c u = c w) :
    bergerGap c d (insert w T) + bergerGap c d (T.erase u) ≤ 2 * bergerGap c d T + 1 ∧
      (d u < T.card ∨ T.card ≤ d w →
        bergerGap c d (insert w T) + bergerGap c d (T.erase u) ≤ 2 * bergerGap c d T) := by
  have hsum_c : (∑ i ∈ insert w T, (c i : ℤ)) + (∑ i ∈ T.erase u, (c i : ℤ)) =
      2 * ∑ i ∈ T, (c i : ℤ) := by
    rw [Finset.sum_insert hw, ← Finset.add_sum_erase T (fun i ↦ (c i : ℤ)) hu, hc]
    ring
  have h1 := fcaRHS_insert_eq d hu hw
  have h2 := fcaRHS_erase_eq d hu
  set A₁ := #(T.filter fun i ↦ T.card ≤ d i)
  set B₁ := #((insert w T)ᶜ.filter fun i ↦ T.card + 1 ≤ d i)
  set A₂ := #((T.erase u).filter fun i ↦ T.card - 1 ≤ d i)
  set B₂ := #(Tᶜ.filter fun i ↦ T.card ≤ d i)
  have hAT : T.filter (fun i ↦ T.card ≤ d i) ⊆
      insert u ((T.erase u).filter fun i ↦ T.card - 1 ≤ d i) := by
    intro i hi
    rw [mem_filter] at hi
    by_cases hiu : i = u
    · subst hiu; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hiu, hi.1⟩, by omega⟩)
  have hA_always : A₁ ≤ A₂ + 1 := (Finset.card_le_card hAT).trans (Finset.card_insert_le _ _)
  have hA_strict : d u < T.card → A₁ ≤ A₂ := by
    intro hdu
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [mem_filter] at hi ⊢
    have hiu : i ≠ u := fun heq ↦ by subst heq; omega
    exact ⟨mem_erase.mpr ⟨hiu, hi.1⟩, by omega⟩
  have hBT : ((insert w T)ᶜ.filter fun i ↦ T.card + 1 ≤ d i) ⊆
      Tᶜ.filter (fun i ↦ T.card ≤ d i) := by
    intro i hi
    rw [mem_filter, mem_compl, mem_insert, not_or] at hi
    exact mem_filter.mpr ⟨mem_compl.mpr hi.1.2, by omega⟩
  have hB_always : B₁ ≤ B₂ := Finset.card_le_card hBT
  have hB_strict : T.card ≤ d w → B₁ + 1 ≤ B₂ := by
    intro hdw
    have hw_not : w ∉ (insert w T)ᶜ.filter fun i ↦ T.card + 1 ≤ d i := by simp
    have hsub : insert w ((insert w T)ᶜ.filter fun i ↦ T.card + 1 ≤ d i) ⊆
        Tᶜ.filter fun i ↦ T.card ≤ d i := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi'
      · exact mem_filter.mpr ⟨mem_compl.mpr hw, hdw⟩
      · exact hBT hi'
    rw [← Finset.card_insert_of_notMem hw_not]
    exact Finset.card_le_card hsub
  have hrhs_always : fcaRHS d (insert w T) + fcaRHS d (T.erase u) ≤ 2 * fcaRHS d T + 1 := by
    omega
  have hrhs_strict : d u < T.card ∨ T.card ≤ d w →
      fcaRHS d (insert w T) + fcaRHS d (T.erase u) ≤ 2 * fcaRHS d T := by
    rintro (hdu | hdw)
    · have := hA_strict hdu; omega
    · have := hB_strict hdw; omega
  rw [bergerGap, bergerGap, bergerGap]
  constructor
  · have hrhs_int : (fcaRHS d (insert w T) : ℤ) + (fcaRHS d (T.erase u) : ℤ) ≤
        2 * (fcaRHS d T : ℤ) + 1 := by exact_mod_cast hrhs_always
    omega
  · intro hcond
    have hrhs_int : (fcaRHS d (insert w T) : ℤ) + (fcaRHS d (T.erase u) : ℤ) ≤
        2 * (fcaRHS d T : ℤ) := by exact_mod_cast hrhs_strict hcond
    omega

private lemma exists_subset_interval_neg_bergerGap {V : Type*} [Fintype V] [DecidableEq V]
    (c d : V → ℕ) {A B : Finset V} (hAB : A ⊆ B)
    (hca : ∀ i : V, i ∉ A → ∀ j : V, j ∈ A → c i + 1 ≤ c j)
    (hcb : ∀ i : V, i ∉ B → ∀ j : V, j ∈ B → c i + 1 ≤ c j)
    {S₀ : Finset V} (hS₀ : bergerGap c d S₀ < 0)
    (haS : A.card < S₀.card) (hSb : S₀.card ≤ B.card) :
    ∃ S' : Finset V, A ⊆ S' ∧ S' ⊆ B ∧ S'.card = S₀.card ∧ bergerGap c d S' < 0 := by
  suffices hstep : ∀ m : ℕ, ∀ S : Finset V,
      S.card = S₀.card → (A \ S).card + (S \ B).card ≤ m → bergerGap c d S < 0 →
      ∃ S' : Finset V, A ⊆ S' ∧ S' ⊆ B ∧ S'.card = S₀.card ∧ bergerGap c d S' < 0 by
    exact hstep ((A \ S₀).card + (S₀ \ B).card) S₀ rfl le_rfl hS₀
  intro m
  induction m with
  | zero =>
    intro S hSc hm hgap
    have hm1 : (A \ S).card = 0 := by omega
    have hm2 : (S \ B).card = 0 := by omega
    exact ⟨S, Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm1),
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm2), hSc, hgap⟩
  | succ m ih =>
    intro S hSc hm hgap
    by_cases hAS : A ⊆ S
    · by_cases hSB : S ⊆ B
      · exact ⟨S, hAS, hSB, hSc, hgap⟩
      · obtain ⟨j, hjS, hjB⟩ := Finset.not_subset.mp hSB
        have hB_not_sub : ¬ B ⊆ S := by
          intro hBS
          have hle := Finset.card_le_card hBS
          have hEq := Finset.eq_of_subset_of_card_le hBS (by omega)
          rw [← hEq] at hjS
          exact hjB hjS
        obtain ⟨i, hiB, hiS⟩ := Finset.not_subset.mp hB_not_sub
        set S' := insert i (S.erase j)
        have hjA : j ∉ A := fun hj ↦ hjB (hAB hj)
        have hi' : i ∉ S.erase j := fun h ↦ hiS (Finset.mem_of_mem_erase h)
        have hS'c : S'.card = S₀.card := by
          rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hjS, hSc]
          omega
        have hAS' : A \ S' = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          intro x hxA
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun heq ↦ hjA (heq ▸ hxA), hAS hxA⟩)
        have hS'B_card : (S' \ B).card = (S \ B).card - 1 := by
          have hEq : S' \ B = (S \ B).erase j := by
            ext x
            simp only [S', mem_sdiff, mem_insert, mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxj, hxS⟩, hxB⟩
              · exact (hxB hiB).elim
              · exact ⟨hxj, hxS, hxB⟩
            · rintro ⟨hxj, hxS, hxB⟩
              exact ⟨Or.inr ⟨hxj, hxS⟩, hxB⟩
          rw [hEq, Finset.card_erase_of_mem (mem_sdiff.mpr ⟨hjS, hjB⟩)]
        have hjB_pos : 0 < (S \ B).card :=
          Finset.card_pos.mpr ⟨j, mem_sdiff.mpr ⟨hjS, hjB⟩⟩
        have hm' : (A \ S').card + (S' \ B).card ≤ m := by
          rw [hAS', Finset.card_empty, hS'B_card]; omega
        have hgap' : bergerGap c d S' < 0 :=
          (bergerGap_swap_le c d hiS hjS (hcb j hjB i hiB)).trans_lt hgap
        exact ih S' hS'c hm' hgap'
    · obtain ⟨i, hiA, hiS⟩ := Finset.not_subset.mp hAS
      have hS_not_sub : ¬ S ⊆ A := by
        intro hSA
        have hle := Finset.card_le_card hSA
        omega
      obtain ⟨j, hjS, hjA⟩ := Finset.not_subset.mp hS_not_sub
      set S' := insert i (S.erase j)
      have hi' : i ∉ S.erase j := fun h ↦ hiS (Finset.mem_of_mem_erase h)
      have hS'c : S'.card = S₀.card := by
        rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hjS, hSc]
        omega
      have hAS'_card : (A \ S').card = (A \ S).card - 1 := by
        have hEq : A \ S' = (A \ S).erase i := by
          ext x
          simp only [S', mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨hxA, hnot⟩
            refine ⟨fun hxi ↦ hnot (Or.inl hxi), hxA, fun hxS ↦ hnot (Or.inr ⟨?_, hxS⟩)⟩
            rintro rfl; exact hjA hxA
          · rintro ⟨hxi, hxA, hxS⟩
            refine ⟨hxA, ?_⟩
            rintro (rfl | ⟨_, hxS'⟩)
            · exact hxi rfl
            · exact hxS hxS'
        rw [hEq, Finset.card_erase_of_mem (mem_sdiff.mpr ⟨hiA, hiS⟩)]
      have hS'B_sub : S' \ B ⊆ S \ B := by
        intro x hx
        simp only [S', mem_sdiff, mem_insert, mem_erase] at hx ⊢
        rcases hx with ⟨rfl | ⟨_, hxS⟩, hxB⟩
        · exact (hxB (hAB hiA)).elim
        · exact ⟨hxS, hxB⟩
      have hpos : 0 < (A \ S).card := Finset.card_pos.mpr ⟨i, mem_sdiff.mpr ⟨hiA, hiS⟩⟩
      have hm' : (A \ S').card + (S' \ B).card ≤ m := by
        have h1 := Finset.card_le_card hS'B_sub
        omega
      have hgap' : bergerGap c d S' < 0 :=
        (bergerGap_swap_le c d hiS hjS (hca j hjA i hiA)).trans_lt hgap
      exact ih S' hS'c hm' hgap'

private lemma berger_interval_contradiction {n : ℕ} {c : Fin n → ℕ} (d : Fin n → ℕ)
    {a b : ℕ} (ha : a ≤ b) (hbn : b ≤ n)
    (hca : ∀ i : Fin n, i ∉ prefixFinset n a → ∀ j : Fin n, j ∈ prefixFinset n a →
      c i + 1 ≤ c j)
    (hcb : ∀ i : Fin n, i ∉ prefixFinset n b → ∀ j : Fin n, j ∈ prefixFinset n b →
      c i + 1 ≤ c j)
    (hplat : ∀ i ∈ prefixFinset n b \ prefixFinset n a,
      ∀ j ∈ prefixFinset n b \ prefixFinset n a, c i = c j)
    (hga : 0 ≤ bergerGap c d (prefixFinset n a))
    (hgb : 0 ≤ bergerGap c d (prefixFinset n b))
    {S₀ : Finset (Fin n)} (hS₀ : bergerGap c d S₀ < 0)
    (haS : a < S₀.card) (hSb : S₀.card ≤ b) :
    False := by
  set A := prefixFinset n a
  set B := prefixFinset n b
  have hAc : A.card = a := prefixFinset_card (ha.trans hbn)
  have hBc : B.card = b := prefixFinset_card hbn
  have hAB : A ⊆ B := fun i hi ↦ by
    simp only [A, B, prefixFinset, mem_filter, mem_univ, true_and] at hi ⊢; omega
  obtain ⟨S', hAS', hS'B, -, hS'gap⟩ := exists_subset_interval_neg_bergerGap c d hAB hca hcb hS₀
    (hAc.symm ▸ haS) (hBc.symm ▸ hSb)
  set ℱ : Finset (Finset (Fin n)) := Finset.univ.filter fun T ↦ A ⊆ T ∧ T ⊆ B
  have hAℱ : A ∈ ℱ := mem_filter.mpr ⟨mem_univ _, Subset.rfl, hAB⟩
  obtain ⟨T_m, hT_mℱ, hmin⟩ := Finset.exists_min_image ℱ (bergerGap c d) ⟨A, hAℱ⟩
  set m₀ := bergerGap c d T_m
  have hm₀_lt : m₀ < 0 :=
    (hmin S' (mem_filter.mpr ⟨mem_univ _, hAS', hS'B⟩)).trans_lt hS'gap
  set ℱ_min : Finset (Finset (Fin n)) := ℱ.filter fun T ↦ bergerGap c d T = m₀
  obtain ⟨T₀, hT₀min, hT₀card⟩ := Finset.exists_min_image ℱ_min Finset.card
    ⟨T_m, mem_filter.mpr ⟨hT_mℱ, rfl⟩⟩
  rw [mem_filter] at hT₀min
  rcases hT₀min with ⟨hT₀ℱ, hT₀gap⟩
  simp only [ℱ, mem_filter, mem_univ, true_and] at hT₀ℱ
  rcases hT₀ℱ with ⟨hAT₀, hT₀B⟩
  have hT₀_ne_A : T₀ ≠ A := fun heq ↦ by rw [heq] at hT₀gap; omega
  have hT₀_ne_B : T₀ ≠ B := fun heq ↦ by rw [heq] at hT₀gap; omega
  have hex_u : ∃ u, u ∈ T₀ \ A := by
    by_contra hno
    rw [not_exists] at hno
    have hsub : T₀ ⊆ A := fun x hx ↦ by
      by_contra hxA; exact hno x (mem_sdiff.mpr ⟨hx, hxA⟩)
    exact hT₀_ne_A (Subset.antisymm hsub hAT₀)
  obtain ⟨u, hu⟩ := hex_u
  rw [mem_sdiff] at hu
  rcases hu with ⟨huT₀, huA⟩
  have hT₀eℱ : T₀.erase u ∈ ℱ := mem_filter.mpr ⟨mem_univ _,
    fun x hx ↦ mem_erase.mpr ⟨fun heq ↦ huA (heq ▸ hx), hAT₀ hx⟩,
    (Finset.erase_subset u T₀).trans hT₀B⟩
  have hT₀e_ge : m₀ + 1 ≤ bergerGap c d (T₀.erase u) := by
    have hge := hmin (T₀.erase u) hT₀eℱ
    by_contra hlt
    have heq : bergerGap c d (T₀.erase u) = m₀ := by omega
    have hcl := hT₀card (T₀.erase u) (mem_filter.mpr ⟨hT₀eℱ, heq⟩)
    rw [Finset.card_erase_of_mem huT₀] at hcl
    have hpos : 0 < T₀.card := Finset.card_pos.mpr ⟨u, huT₀⟩
    omega
  have hstep0 : ∀ w ∈ B \ T₀,
      bergerGap c d (insert w T₀) = m₀ ∧ d w < T₀.card := by
    intro w hw
    rw [mem_sdiff] at hw
    rcases hw with ⟨hwB, hwT₀⟩
    have hwA : w ∉ A := fun hwA ↦ hwT₀ (hAT₀ hwA)
    have hcuw : c u = c w :=
      hplat u (mem_sdiff.mpr ⟨hT₀B huT₀, huA⟩) w (mem_sdiff.mpr ⟨hwB, hwA⟩)
    have hinsℱ : insert w T₀ ∈ ℱ := mem_filter.mpr ⟨mem_univ _,
      hAT₀.trans (Finset.subset_insert w T₀), Finset.insert_subset_iff.mpr ⟨hwB, hT₀B⟩⟩
    have hins_ge : m₀ ≤ bergerGap c d (insert w T₀) := hmin _ hinsℱ
    have hconv := bergerGap_convex_le c d huT₀ hwT₀ hcuw
    have hins_eq : bergerGap c d (insert w T₀) = m₀ := by omega
    have hdw : d w < T₀.card := by
      by_contra hdw_ge
      rw [not_lt] at hdw_ge
      have := hconv.2 (Or.inr hdw_ge)
      omega
    exact ⟨hins_eq, hdw⟩
  have hchain : ∀ r : ℕ, 1 ≤ r → r ≤ (B \ T₀).card →
      ∃ T : Finset (Fin n), T₀ ⊆ T ∧ T ⊆ B ∧ T.card = T₀.card + r ∧
        bergerGap c d T = m₀ ∧ ∃ u' ∈ T \ T₀, bergerGap c d (T.erase u') = m₀ := by
    intro r
    induction r with
    | zero => intro h0; omega
    | succ r ih =>
      intro _ hrle
      by_cases hr0 : r = 0
      · subst hr0
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B \ T₀).card)
        have hstep := hstep0 w hw
        rw [mem_sdiff] at hw
        refine ⟨insert w T₀, Finset.subset_insert w T₀,
          Finset.insert_subset_iff.mpr ⟨hw.1, hT₀B⟩, Finset.card_insert_of_notMem hw.2,
          hstep.1, w, mem_sdiff.mpr ⟨mem_insert_self w T₀, hw.2⟩, ?_⟩
        rw [Finset.erase_insert hw.2, hT₀gap]
      · have hr1 : 1 ≤ r := by omega
        obtain ⟨T, hT₀T, hTB, hTc, hTgap, u', hu', hTe⟩ := ih hr1 (by omega)
        have hdiff_pos : 0 < (B \ T).card := by
          have h1 : (B \ T).card + T.card = B.card := Finset.card_sdiff_add_card_eq_card hTB
          have h2 : (B \ T₀).card + T₀.card = B.card := Finset.card_sdiff_add_card_eq_card hT₀B
          omega
        obtain ⟨w', hw'⟩ := Finset.card_pos.mp hdiff_pos
        rw [mem_sdiff] at hw'
        rcases hw' with ⟨hw'B, hw'T⟩
        rw [mem_sdiff] at hu'
        rcases hu' with ⟨hu'T, hu'T₀⟩
        have hu'B : u' ∈ B \ T₀ := mem_sdiff.mpr ⟨hTB hu'T, hu'T₀⟩
        have hdu' : d u' < T₀.card := (hstep0 u' hu'B).2
        have hdu'_T : d u' < T.card := by omega
        have hu'A : u' ∉ A := fun hx ↦ hu'T₀ (hAT₀ hx)
        have hw'A : w' ∉ A := fun hx ↦ hw'T (hT₀T (hAT₀ hx))
        have hcuw' : c u' = c w' :=
          hplat u' (mem_sdiff.mpr ⟨hTB hu'T, hu'A⟩) w' (mem_sdiff.mpr ⟨hw'B, hw'A⟩)
        have hinsℱ : insert w' T ∈ ℱ := mem_filter.mpr ⟨mem_univ _,
          hAT₀.trans (hT₀T.trans (Finset.subset_insert w' T)),
          Finset.insert_subset_iff.mpr ⟨hw'B, hTB⟩⟩
        have hins_ge : m₀ ≤ bergerGap c d (insert w' T) := hmin _ hinsℱ
        have hconv := (bergerGap_convex_le c d hu'T hw'T hcuw').2 (Or.inl hdu'_T)
        have hins_eq : bergerGap c d (insert w' T) = m₀ := by omega
        refine ⟨insert w' T, hT₀T.trans (Finset.subset_insert w' T),
          Finset.insert_subset_iff.mpr ⟨hw'B, hTB⟩,
          (Finset.card_insert_of_notMem hw'T).trans (by omega), hins_eq,
          w', mem_sdiff.mpr ⟨mem_insert_self w' T, fun h ↦ hw'T (hT₀T h)⟩, ?_⟩
        rw [Finset.erase_insert hw'T, hTgap]
  have hr_pos : 1 ≤ (B \ T₀).card := by
    have h2 : (B \ T₀).card + T₀.card = B.card := Finset.card_sdiff_add_card_eq_card hT₀B
    by_contra h0
    have hcz : (B \ T₀).card = 0 := by omega
    exact hT₀_ne_B (Finset.eq_of_subset_of_card_le hT₀B (by omega))
  obtain ⟨T, -, hTB, hTc, hTgap, -⟩ := hchain (B \ T₀).card hr_pos le_rfl
  have hcard_eq : T.card = B.card := by
    rw [hTc, add_comm, Finset.card_sdiff_add_card_eq_card hT₀B]
  have hT_eq_B : T = B := Finset.eq_of_subset_of_card_le hTB hcard_eq.ge
  rw [hT_eq_B] at hTgap
  omega

/-- **Berger's Theorem (2014)**: when the outdegree sequence `c: Fin n → ℕ` is
antitone (nonincreasing), `(c, d)` is digraphic if and only if `∑ i, c i = ∑ i, d i` and
`∑ i: Fin n with i.1 < k, c i ≤ bergerLHS d k` holds at every Berger drop index
`k` satisfying `IsBergerIndex c k`. -/
theorem isDigraphic_iff_berger {n : ℕ} {c : Fin n → ℕ} (hc : Antitone c) (d : Fin n → ℕ) :
    IsDigraphic c d ↔
      (∑ i, c i = ∑ i, d i) ∧
      ∀ k, IsBergerIndex c k → ∑ i : Fin n with i.val < k, c i ≤ bergerLHS d k := by
  rw [isDigraphic_iff_forall_subset]
  refine and_congr_right fun _ ↦ ⟨fun hsub k hk ↦ ?_, fun hberg S ↦ ?_⟩
  · have hkn : k ≤ n := hk.2.1
    have hsubk := hsub (prefixFinset n k)
    rw [← fcaRHS, fcaRHS_prefixFinset d hkn] at hsubk
    exact hsubk
  · by_contra hfail
    rw [not_le] at hfail
    have hSgap : bergerGap c d S < 0 := by
      rw [bergerGap, fcaRHS]
      exact_mod_cast Int.sub_neg_of_lt (Int.ofNat_lt.mpr hfail)
    have hSne : S.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, bergerGap_empty] at hSgap
      exact lt_irrefl 0 hSgap
    set k := S.card
    have hk1 : 1 ≤ k := Finset.card_pos.mpr hSne
    have hkn : k ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    set v := c ⟨k - 1, by omega⟩
    set Pa := Finset.univ.filter fun i : Fin n ↦ v < c i
    set Pb := Finset.univ.filter fun i : Fin n ↦ v ≤ c i
    set a := Pa.card
    set b := Pb.card
    have hPa_eq : Pa = prefixFinset n a := downward_closed_eq_prefixFinset fun i j hij hj ↦ by
      simp only [Pa, mem_filter, mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hj (hc hij)
    have hPb_eq : Pb = prefixFinset n b := downward_closed_eq_prefixFinset fun i j hij hj ↦ by
      simp only [Pb, mem_filter, mem_univ, true_and] at hj ⊢
      exact le_trans hj (hc hij)
    have hak : a < k := by
      have hk_not : (⟨k - 1, by omega⟩ : Fin n) ∉ Pa := by
        simp [Pa, v]
      simp only [hPa_eq, prefixFinset, mem_filter, mem_univ, true_and, not_lt] at hk_not
      omega
    have hkb : k ≤ b := by
      have hk_mem : (⟨k - 1, by omega⟩ : Fin n) ∈ Pb := by
        simp [Pb, v]
      simp only [hPb_eq, prefixFinset, mem_filter, mem_univ, true_and] at hk_mem
      omega
    have hbn : b ≤ n := (Finset.card_le_univ Pb).trans_eq (Fintype.card_fin n)
    have hmem_a : ∀ i : Fin n, i ∈ prefixFinset n a ↔ v < c i := fun i ↦ by
      simp only [← hPa_eq, Pa, mem_filter, mem_univ, true_and]
    have hmem_b : ∀ i : Fin n, i ∈ prefixFinset n b ↔ v ≤ c i := fun i ↦ by
      simp only [← hPb_eq, Pb, mem_filter, mem_univ, true_and]
    have hga : 0 ≤ bergerGap c d (prefixFinset n a) := by
      by_cases ha0 : a = 0
      · have hem : prefixFinset n a = ∅ := by ext i; simp [prefixFinset, ha0]
        rw [hem, bergerGap_empty]
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        have han : a < n := lt_of_lt_of_le hak hkn
        have ha_idx : IsBergerIndex c a := by
          refine ⟨ha1, han.le, Or.inr ⟨han, ?_⟩⟩
          have h1 : v < c ⟨a - 1, by omega⟩ := (hmem_a ⟨a - 1, by omega⟩).mp (by
            simp only [prefixFinset, mem_filter, mem_univ, true_and]; omega)
          have h2 : ¬ v < c ⟨a, han⟩ := fun hlt ↦ by
            have := (hmem_a ⟨a, han⟩).mpr hlt
            simp only [prefixFinset, mem_filter, mem_univ, true_and] at this
            omega
          omega
        have hle := hberg a ha_idx
        rw [bergerGap, fcaRHS_prefixFinset d han.le]
        exact sub_nonneg.mpr (by exact_mod_cast hle)
    have hgb : 0 ≤ bergerGap c d (prefixFinset n b) := by
      have hb1 : 1 ≤ b := le_trans hk1 hkb
      have hb_idx : IsBergerIndex c b := by
        refine ⟨hb1, hbn, ?_⟩
        by_cases hbeq : b = n
        · exact Or.inl hbeq
        · have hbn_lt : b < n := lt_of_le_of_ne hbn hbeq
          refine Or.inr ⟨hbn_lt, ?_⟩
          have h1 : v ≤ c ⟨b - 1, by omega⟩ := (hmem_b ⟨b - 1, by omega⟩).mp (by
            simp only [prefixFinset, mem_filter, mem_univ, true_and]; omega)
          have h2 : ¬ v ≤ c ⟨b, hbn_lt⟩ := fun hle ↦ by
            have := (hmem_b ⟨b, hbn_lt⟩).mpr hle
            simp only [prefixFinset, mem_filter, mem_univ, true_and] at this
            omega
          omega
      have hle := hberg b hb_idx
      rw [bergerGap, fcaRHS_prefixFinset d hbn]
      exact sub_nonneg.mpr (by exact_mod_cast hle)
    have hca : ∀ i : Fin n, i ∉ prefixFinset n a → ∀ j : Fin n, j ∈ prefixFinset n a →
        c i + 1 ≤ c j := fun i hi j hj ↦ by
      have hi' : c i ≤ v := by rw [hmem_a, not_lt] at hi; exact hi
      have hj' : v < c j := (hmem_a j).mp hj
      omega
    have hcb : ∀ i : Fin n, i ∉ prefixFinset n b → ∀ j : Fin n, j ∈ prefixFinset n b →
        c i + 1 ≤ c j := fun i hi j hj ↦ by
      have hi' : c i < v := by rw [hmem_b, not_le] at hi; exact hi
      have hj' : v ≤ c j := (hmem_b j).mp hj
      omega
    have hplat : ∀ i ∈ prefixFinset n b \ prefixFinset n a,
        ∀ j ∈ prefixFinset n b \ prefixFinset n a, c i = c j := fun i hi j hj ↦ by
      rw [mem_sdiff, hmem_b, hmem_a, not_lt] at hi hj
      omega
    exact berger_interval_contradiction d (le_trans hak.le hkb) hbn hca hcb hplat hga hgb hSgap
      hak hkb

/-- **Berger's Theorem (all-prefixes form)**: when `c: Fin n → ℕ` is antitone, `(c, d)` is
digraphic if and only if `∑ i, c i = ∑ i, d i` and `∑ i: Fin n with i.1 < k, c i ≤ bergerLHS d k`
for all `1 ≤ k ≤ n`. -/
theorem isDigraphic_iff_berger_all {n : ℕ} {c : Fin n → ℕ} (hc : Antitone c) (d : Fin n → ℕ) :
    IsDigraphic c d ↔
      (∑ i, c i = ∑ i, d i) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∑ i : Fin n with i.val < k, c i ≤ bergerLHS d k := by
  constructor
  · intro h
    refine ⟨h.sum_eq, fun k _ hkn ↦ ?_⟩
    have hsub := h.subset_ineq (prefixFinset n k)
    rw [← fcaRHS, fcaRHS_prefixFinset d hkn] at hsub
    exact hsub
  · rintro ⟨hsum, hall⟩
    exact (isDigraphic_iff_berger hc d).mpr ⟨hsum, fun k hk ↦ hall k hk.1 hk.2.1⟩

/-- Sorting the indegree sequence `d` into nonincreasing order does not increase `bergerLHS d k`:
for any permutation `σ` making `d ∘ σ` antitone, `bergerLHS (d ∘ σ) k ≤ bergerLHS d k`. -/
theorem bergerLHS_antitone_le {n : ℕ} (d : Fin n → ℕ) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (hσ : Antitone (d ∘ σ)) :
    bergerLHS (d ∘ σ) k ≤ bergerLHS d k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  by_cases hkn : n ≤ k
  · have hlt : ∀ i : Fin n, i.val < k := fun i ↦ lt_of_lt_of_le i.isLt hkn
    have hnot : ∀ i : Fin n, ¬ k ≤ i.val := fun i hki ↦ Nat.not_lt_of_le hki (hlt i)
    rw [bergerLHS_def, bergerLHS_def]
    have h1 : (∑ i : Fin n with i.val < k, min (d (σ i)) (k - 1)) =
        ∑ i : Fin n, min (d (σ i)) (k - 1) :=
      Finset.sum_congr (by ext i; simp [hlt i]) fun _ _ ↦ rfl
    have h2 : (∑ i : Fin n with k ≤ i.val, min (d (σ i)) k) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ False.elim (hnot i (mem_filter.mp hi).2)
    have h3 : (∑ i : Fin n with i.val < k, min (d i) (k - 1)) =
        ∑ i : Fin n, min (d i) (k - 1) :=
      Finset.sum_congr (by ext i; simp [hlt i]) fun _ _ ↦ rfl
    have h4 : (∑ i : Fin n with k ≤ i.val, min (d i) k) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ False.elim (hnot i (mem_filter.mp hi).2)
    change (∑ i : Fin n with i.val < k, min (d (σ i)) (k - 1)) +
        ∑ i : Fin n with k ≤ i.val, min (d (σ i)) k ≤
      (∑ i : Fin n with i.val < k, min (d i) (k - 1)) +
        ∑ i : Fin n with k ≤ i.val, min (d i) k
    rw [h1, h2, h3, h4, add_zero, add_zero, Equiv.sum_comp σ (fun i ↦ min (d i) (k - 1))]
  · rw [not_le] at hkn
    have hsum1 := bergerLHS_add_card_eq_sum_min (d ∘ σ) hkpos
    have hsum2 := bergerLHS_add_card_eq_sum_min d hkpos
    dsimp only [Function.comp_apply] at hsum1
    have hmin_eq : ∑ i : Fin n, min (d (σ i)) k = ∑ i : Fin n, min (d i) k :=
      Equiv.sum_comp σ (fun i ↦ min (d i) k)
    set B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ d i
    set B' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k ≤ d (σ i)
    have hB'B : B'.card = B.card := by
      refine Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ by simp only [mem_filter, mem_univ, true_and, B', B] at hi ⊢; exact hi)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, by
          simp only [mem_filter, mem_univ, true_and, B', B] at hj ⊢; simpa using hj,
          by simp⟩)
    have hB'_eq : B' = prefixFinset n B.card := hB'B ▸
      downward_closed_eq_prefixFinset fun i j hij hj ↦ by
        simp only [B', mem_filter, mem_univ, true_and] at hj ⊢
        exact le_trans hj (hσ hij)
    have hinter_eq : (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ k ≤ d (σ i)).card =
        min k B.card := by
      have hf : (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ k ≤ d (σ i)) =
          prefixFinset n k ∩ B' := by
        ext i; simp [prefixFinset, B']
      have hf2 : prefixFinset n k ∩ B' = prefixFinset n (min k B.card) := by
        rw [hB'_eq]
        ext i
        simp only [mem_inter, prefixFinset, mem_filter, mem_univ, true_and, lt_min_iff]
      rw [hf, hf2, prefixFinset_card (min_le_of_left_le hkn.le)]
    have hinter_le : (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ k ≤ d i).card ≤
        min k B.card := by
      have hf : (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ k ≤ d i) =
          prefixFinset n k ∩ B := by
        ext i; simp [prefixFinset, B]
      rw [hf]
      exact le_min ((Finset.card_le_card Finset.inter_subset_left).trans_eq
        (prefixFinset_card hkn.le)) (Finset.card_le_card Finset.inter_subset_right)
    omega

end Berger

/-! ### 4. Concrete Witnesses on `Fin 3` -/

section Witnesses

private def cycleFinThree : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

private instance instDecidableRelCycleFinThreeAdj : DecidableRel cycleFinThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- Realizable degree-pair witness on `Fin 3`: `(![1, 1, 1], ![1, 1, 1])` is realized by the
directed `3`-cycle `0 → 1 → 2 → 0`. -/
theorem isDigraphic_fin3_witness :
    IsDigraphic (![1, 1, 1] : Fin 3 → ℕ) ![1, 1, 1] := by
  refine ⟨cycleFinThree, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · fin_cases v <;> decide
  · rw [cycleFinThree.outDegree_eq_card_filter]; fin_cases v <;> decide
  · rw [cycleFinThree.inDegree_eq_card_filter]; fin_cases v <;> decide

/-- Sharp non-realizable witness on `Fin 3`: `(![2, 2, 1], ![2, 2, 1])` satisfies equal sums (`5`),
strict `< 3` bounds, and Berger inequalities at `k = 1` and `k = 3`, yet fails Berger's criterion
at drop index `k = 2`. -/
theorem not_isDigraphic_fin3_witness :
    ¬ IsDigraphic (![2, 2, 1] : Fin 3 → ℕ) ![2, 2, 1] := by
  intro h
  have hc : Antitone (![2, 2, 1] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hberg := ((isDigraphic_iff_berger hc ![2, 2, 1]).mp h).2 2
    ⟨by decide, by decide, Or.inr ⟨by decide, by decide⟩⟩
  revert hberg
  decide

end Witnesses

end Digraph
