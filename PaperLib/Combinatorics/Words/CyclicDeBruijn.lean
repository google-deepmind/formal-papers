module

public import PaperLib.Combinatorics.Words.DeBruijnCycle
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Data.List.Cycle

/-!
# Cyclic Subwords, Directed Circuits on Cycles, and De Bruijn Circuit–Word Bijection

This module connects Mathlib's cyclic word carrier `Cycle α` with directed circuits and simple
cycles in `Digraph V` and with the `k`-dimensional de Bruijn digraph `deBruijnDigraph α k`:

1. **Consecutive pairs on `Cycle` and closed-walk projection**: `Cycle.pairs` associates to any
   cyclic sequence `c : Cycle α` its cyclic sequence of consecutive pairs `(u, v)`, characterizing
   `c.Chain R` via pair membership (`Cycle.chain_iff_forall_pairs`), while
   `Digraph.closedWalkToCycle` projects any closed `TauCeti.ArrowWalk` to `Cycle V` with consecutive
   pairs matching `p.arrows`.
2. **Directed circuits, simple cycles, and line-graph lifting**: `Digraph.IsCircuit`,
   `Digraph.IsSimpleCycle`, `Digraph.HasEulerianCircuit`, arc counts and neighbor bijections on
   `deBruijnDigraph α k`, and line-graph circuit-to-cycle lifting (`Digraph.IsCircuit.deBruijnLift`)
   via `Digraph.deBruijnPairToVertex`.
3. **Cyclic sliding subwords and the circuit–word equivalence**: `List.cyclicVertexList`,
   `Cycle.cyclicWordToVertices`, `Cycle.cyclicSubwords`, and the canonical bijection
   `Digraph.cyclicDeBruijnCircuitEquivWord` between length-`n` directed circuits in
   `deBruijnDigraph α (l - 1)` (`l ≥ 2`, `n > 0`) and length-`n` cyclic words in `Cycle α` whose
   length-`l` cyclic subwords each occur with multiplicity at most `1`.

## Main declarations

- `Cycle.pairs`, `Cycle.pairs_nil`, `Cycle.pairs_coe`, `Cycle.length_pairs`,
  `Cycle.map_fst_pairs`, `Cycle.map_snd_pairs`, `Cycle.chain_iff_forall_pairs`:
  consecutive cyclic pairs on `Cycle α` and chain characterization.
- `Digraph.closedWalkToCycle`, `Digraph.pairs_closedWalkToCycle`,
  `Digraph.nodup_arrows_iff_nodup_pairs_closedWalkToCycle`, `Digraph.chain_closedWalkToCycle`:
  projection of closed directed walks to `Cycle V`.
- `Digraph.IsCircuit`, `Digraph.IsSimpleCycle`, `Digraph.IsSimpleCycle.isCircuit`,
  `Digraph.HasEulerianCircuit`, `Digraph.arcCount_deBruijnDigraph`,
  `Digraph.hasEulerianCircuit_deBruijnDigraph`:
  directed circuits, simple cycles, and Eulerian circuit existence on `deBruijnDigraph α k`.
- `Digraph.deBruijnOutNeighborEquiv`, `Digraph.deBruijnInNeighborEquiv`,
  `Digraph.deBruijnPairToVertex`, `Digraph.getElem_last_deBruijnPairToVertex`,
  `Digraph.IsCircuit.deBruijnLift`:
  out- and in-neighbor alphabet equivalences and circuit-to-simple-cycle lifting from
  `deBruijnDigraph α k` to `deBruijnDigraph α (k + 1)`.
- `List.cyclicFactor_rotate`, `List.cyclicVertexList`, `Cycle.cyclicWordToVertices`,
  `Cycle.cyclicSubwords`, `Cycle.card_cyclicSubwords`, `Cycle.cyclicSubwords_one_map`,
  `Cycle.map_head_cyclicWordToVertices`:
  cyclic sliding vertex lists and subword multisets over `Cycle α`.
- `Digraph.cyclicDeBruijnCircuitEquivWord`, `Digraph.cyclicDeBruijnCircuitEquivWord_toMultiset`,
  `Digraph.exists_fin_two_cyclicDeBruijn_witnesses`:
  canonical bijection between directed circuits of length `n` in `deBruijnDigraph α (l - 1)` and
  multiplicity-`≤ 1` cyclic words of length `n`, together with binary witnesses.

## References

* Matthew Baker, Bhumika Mittal, Haran Mouli, Eric Tang, *On the existence of balanced
  generalized de Bruijn sequences*, arXiv:2201.11863 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Cycle

section ConsecutivePairs

variable {α : Type*}

private lemma zip_rotate_one_rotate (l : List α) (r : ℕ) :
    (l.rotate r).zip ((l.rotate r).rotate 1) = (l.zip (l.rotate 1)).rotate r := by
  rcases l with _ | ⟨a, xs⟩
  · simp
  · apply List.ext_getElem (by simp)
    intro i h₁ h₂
    rw [List.getElem_zip, List.getElem_rotate, List.getElem_rotate, List.getElem_rotate,
      List.getElem_rotate, List.getElem_zip, List.getElem_rotate]
    simp only [List.length_rotate, List.length_zip, Nat.min_self]
    apply Prod.ext <;> dsimp only
    congr 1
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

/-- Cyclic sequence of consecutive ordered pairs `(xᵢ, x_{(i+1) mod n})` around `c : Cycle α`. -/
def pairs (c : Cycle α) : Cycle (α × α) :=
  Quot.liftOn c (fun l ↦ (l.zip (l.rotate 1) : Cycle (α × α))) fun l₁ l₂ ⟨r, hr⟩ ↦ by
    subst hr
    rw [zip_rotate_one_rotate]
    exact Cycle.coe_eq_coe.mpr ⟨r, rfl⟩

/-- The empty cycle has empty consecutive-pair cycle. -/
@[simp]
theorem pairs_nil : (@Cycle.nil α).pairs = Cycle.nil := rfl

/-- Consecutive pairs of a coerced list `l` equal `↑(l.zip (l.rotate 1))`. -/
@[simp]
theorem pairs_coe (l : List α) : (l : Cycle α).pairs = ↑(l.zip (l.rotate 1)) := rfl

/-- `c.pairs` has the same length as `c`. -/
@[simp]
theorem length_pairs (c : Cycle α) : c.pairs.length = c.length :=
  Quotient.inductionOn c fun l ↦ by simp [Cycle.mk''_eq_coe]

@[elab_as_elim]
private theorem inductionOn_coe {motive : Cycle α → Prop} (c : Cycle α)
    (h : ∀ l : List α, motive (l : Cycle α)) : motive c :=
  Quotient.inductionOn c h

/-- Projecting first coordinates of `c.pairs` recovers `c`. -/
@[simp]
theorem map_fst_pairs (c : Cycle α) : c.pairs.map Prod.fst = c :=
  inductionOn_coe c fun l ↦ by
    rw [pairs_coe, Cycle.map_coe, List.map_fst_zip (by simp)]

/-- Projecting second coordinates of `c.pairs` recovers `c`. -/
@[simp]
theorem map_snd_pairs (c : Cycle α) : c.pairs.map Prod.snd = c :=
  inductionOn_coe c fun l ↦ by
    rw [pairs_coe, Cycle.map_coe, List.map_snd_zip (by simp)]
    exact (Cycle.coe_eq_coe.mpr ⟨1, rfl⟩).symm

/-- A cycle `c` forms an `R`-chain if and only if every pair `p ∈ c.pairs` satisfies `R p.1 p.2`. -/
theorem chain_iff_forall_pairs {R : α → α → Prop} {c : Cycle α} :
    c.Chain R ↔ ∀ p ∈ c.pairs, R p.1 p.2 := by
  induction c using inductionOn_coe with
  | _ l =>
    rw [pairs_coe]
    rcases l with _ | ⟨a, xs⟩
    · simp
    · rw [Cycle.chain_coe_cons]
      have hrot : (a :: xs).rotate 1 = xs ++ [a] := by simp [List.rotate_cons_succ]
      rw [hrot]
      have hxa_len : (xs ++ [a]).length = xs.length + 1 := by simp
      have hua_len : ((a :: xs) ++ [a]).length = xs.length + 2 := by simp
      have hzip_len : ((a :: xs).zip (xs ++ [a])).length = xs.length + 1 := by simp
      rw [show a :: (xs ++ [a]) = (a :: xs) ++ [a] from rfl, List.isChain_iff_getElem]
      constructor
      · intro hchain p hp
        rw [Cycle.mem_coe_iff] at hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hiu : i < (a :: xs).length := by simp; omega
        rw [List.getElem_zip]
        have hstep := hchain i (by omega)
        have hleft : ((a :: xs) ++ [a])[i]'(by omega) = (a :: xs)[i]'hiu :=
          List.getElem_append_left hiu
        have hright : ((a :: xs) ++ [a])[i + 1]'(by omega) =
            (xs ++ [a])[i]'(by omega) := by
          change (a :: (xs ++ [a]))[i + 1]'(by simp; omega) = (xs ++ [a])[i]'(by omega)
          simp
        rwa [hleft, hright] at hstep
      · intro hp i hi
        have hiu : i < (a :: xs).length := by simp; omega
        have hmem : ((a :: xs)[i]'hiu, (xs ++ [a])[i]'(by omega)) ∈ (a :: xs).zip (xs ++ [a]) := by
          have hget : ((a :: xs).zip (xs ++ [a]))[i]'(by omega) =
              ((a :: xs)[i]'hiu, (xs ++ [a])[i]'(by omega)) := List.getElem_zip
          rw [← hget]
          exact List.getElem_mem _
        have hR := hp _ (Cycle.mem_coe_iff.mpr hmem)
        have hleft : ((a :: xs) ++ [a])[i]'(by omega) = (a :: xs)[i]'hiu :=
          List.getElem_append_left hiu
        have hright : ((a :: xs) ++ [a])[i + 1]'(by omega) =
            (xs ++ [a])[i]'(by omega) := by
          change (a :: (xs ++ [a]))[i + 1]'(by simp; omega) = (xs ++ [a])[i]'(by omega)
          simp
        rwa [hleft, hright]

end ConsecutivePairs

end Cycle

namespace Digraph

section CircuitsAndCycles

variable {V : Type*}

private lemma map_fst_arrows_eq_dropLast {D : Digraph V} {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk D.AdjHom s t),
      p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast
  | _, @Quiver.Path.nil _ .(_) _ => by simp
  | _, @Quiver.Path.cons _ .(_) _ y z q e => by
    let q' : TauCeti.ArrowWalk D.AdjHom s y := q
    let e' : D.AdjHom y z := e
    change (q'.cons e').arrows.map (fun a ↦ a.1) = (q'.cons e').vertices.dropLast
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      map_fst_arrows_eq_dropLast q',
      @Quiver.Path.dropLast_append_end_eq V ⟨D.AdjHom⟩ s y q',
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]

private lemma rotate_one_map_fst_arrows {D : Digraph V} {v : V}
    (p : TauCeti.ArrowWalk D.AdjHom v v) :
    (p.arrows.map fun a ↦ a.1).rotate 1 = p.arrows.map fun a ↦ a.2.1 := by
  rw [map_fst_arrows_eq_dropLast p, TauCeti.ArrowWalk.map_target_arrows p]
  rcases h : p.vertices with _ | ⟨x, rest⟩
  · exact absurd h (@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v v p)
  · rcases List.eq_nil_or_concat' rest with rfl | ⟨mid, y, rfl⟩
    · simp
    · have hhead : x = v := by
        have hh : p.vertices.head? = some v :=
          @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v v p
        rw [h, List.head?_cons, Option.some.injEq] at hh
        exact hh
      have hlast : y = v := by
        have hl := p.vertices_getLast?
        rw [h, ← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)] at hl
        simpa using hl
      subst hhead; subst hlast
      rw [← List.cons_append, List.dropLast_append_of_ne_nil (by simp)]
      simp [List.rotate_cons_succ]

private lemma zip_map_self {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun a ↦ (f a, g a) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Cyclic vertex sequence associated to a closed directed walk `p` in `D`, listing the source
vertices of `p.arrows` in cyclic order. -/
def closedWalkToCycle {D : Digraph V} {v : V} (p : TauCeti.ArrowWalk D.AdjHom v v) : Cycle V :=
  ↑(p.arrows.map fun a ↦ a.1)

/-- Definitional unfolding of `Digraph.closedWalkToCycle`. -/
lemma closedWalkToCycle_def {D : Digraph V} {v : V} (p : TauCeti.ArrowWalk D.AdjHom v v) :
    closedWalkToCycle p = ↑(p.arrows.map fun a ↦ a.1) := rfl

/-- The empty closed walk projects to `Cycle.nil`. -/
@[simp]
theorem closedWalkToCycle_nil {D : Digraph V} (v : V) :
    closedWalkToCycle (TauCeti.ArrowWalk.nil v : TauCeti.ArrowWalk D.AdjHom v v) = Cycle.nil := by
  simp [closedWalkToCycle_def]

/-- Consecutive pairs of `closedWalkToCycle p` coincide with the endpoint pairs of `p.arrows`. -/
theorem pairs_closedWalkToCycle {D : Digraph V} {v : V} (p : TauCeti.ArrowWalk D.AdjHom v v) :
    (closedWalkToCycle p).pairs = ↑(p.arrows.map fun a ↦ (a.1, a.2.1)) := by
  rw [closedWalkToCycle_def, Cycle.pairs_coe, rotate_one_map_fst_arrows p, zip_map_self]

/-- `p.arrows` is duplicate-free if and only if `(closedWalkToCycle p).pairs` is duplicate-free. -/
theorem nodup_arrows_iff_nodup_pairs_closedWalkToCycle {D : Digraph V} {v : V}
    (p : TauCeti.ArrowWalk D.AdjHom v v) :
    p.arrows.Nodup ↔ (closedWalkToCycle p).pairs.Nodup := by
  have hinj : Function.Injective (fun a : Σ x y, D.AdjHom x y ↦ (a.1, a.2.1)) := by
    rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [Subsingleton.elim e₁ e₂]
  rw [pairs_closedWalkToCycle, Cycle.nodup_coe_iff, List.nodup_map_iff hinj]

/-- The vertex cycle `closedWalkToCycle p` of any closed walk in `D` forms a `D.Adj`-chain. -/
theorem chain_closedWalkToCycle {D : Digraph V} {v : V} (p : TauCeti.ArrowWalk D.AdjHom v v) :
    (closedWalkToCycle p).Chain D.Adj := by
  rw [Cycle.chain_iff_forall_pairs, pairs_closedWalkToCycle]
  intro q hq
  rw [Cycle.mem_coe_iff, List.mem_map] at hq
  obtain ⟨⟨x, y, e⟩, _, rfl⟩ := hq
  exact e.down

/-- A nonempty cyclic vertex sequence `C : Cycle V` is a **directed circuit** in `D` if consecutive
vertices form a `D.Adj`-chain and all traversed directed arcs `C.pairs` are distinct. -/
structure IsCircuit (D : Digraph V) (C : Cycle V) : Prop where
  /-- A directed circuit is nonempty. -/
  ne_nil : C ≠ Cycle.nil
  /-- Consecutive vertices along `C` are adjacent in `D`. -/
  chain : C.Chain D.Adj
  /-- No directed arc `(u, v)` is traversed more than once around `C`. -/
  nodup_pairs : C.pairs.Nodup

/-- Characterization of `Digraph.IsCircuit`. -/
@[grind =]
theorem isCircuit_iff {D : Digraph V} {C : Cycle V} :
    D.IsCircuit C ↔ C ≠ Cycle.nil ∧ C.Chain D.Adj ∧ C.pairs.Nodup :=
  ⟨fun h ↦ ⟨h.ne_nil, h.chain, h.nodup_pairs⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A nonempty cyclic vertex sequence `C : Cycle V` is a **directed simple cycle** in `D` if
consecutive vertices form a `D.Adj`-chain and no vertex is repeated around `C`. -/
structure IsSimpleCycle (D : Digraph V) (C : Cycle V) : Prop where
  /-- A directed simple cycle is nonempty. -/
  ne_nil : C ≠ Cycle.nil
  /-- Consecutive vertices along `C` are adjacent in `D`. -/
  chain : C.Chain D.Adj
  /-- No vertex is visited more than once around `C`. -/
  nodup : C.Nodup

/-- Characterization of `Digraph.IsSimpleCycle`. -/
@[grind =]
theorem isSimpleCycle_iff {D : Digraph V} {C : Cycle V} :
    D.IsSimpleCycle C ↔ C ≠ Cycle.nil ∧ C.Chain D.Adj ∧ C.Nodup :=
  ⟨fun h ↦ ⟨h.ne_nil, h.chain, h.nodup⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every directed simple cycle in `D` is a directed circuit. -/
theorem IsSimpleCycle.isCircuit {D : Digraph V} {C : Cycle V} (hC : D.IsSimpleCycle C) :
    D.IsCircuit C := by
  refine ⟨hC.ne_nil, hC.chain, ?_⟩
  have hnd := hC.nodup
  induction C using Cycle.inductionOn_coe with
  | _ l =>
    rw [Cycle.pairs_coe, Cycle.nodup_coe_iff]
    rw [Cycle.nodup_coe_iff] at hnd
    rw [← List.map_fst_zip (by simp : l.length ≤ (l.rotate 1).length)] at hnd
    exact List.Nodup.of_map Prod.fst hnd

/-- A digraph `D` admits an Eulerian circuit if there exists a vertex `v` and a closed Eulerian
trail based at `v`. -/
def HasEulerianCircuit (D : Digraph V) : Prop :=
  ∃ v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p

/-- Definitional unfolding of `Digraph.HasEulerianCircuit`. -/
lemma hasEulerianCircuit_def (D : Digraph V) :
    D.HasEulerianCircuit = ∃ v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p :=
  rfl

/-- Characterization of `Digraph.HasEulerianCircuit`. -/
@[grind =]
theorem hasEulerianCircuit_iff {D : Digraph V} :
    D.HasEulerianCircuit ↔ ∃ v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p :=
  Iff.rfl

end CircuitsAndCycles

section DeBruijnNeighborsAndLift

variable {α : Type*}

/-- For any finite alphabet `α` and `k ≥ 1`, `deBruijnDigraph α k` has `Fintype.card α ^ (k + 1)`
directed arcs. -/
theorem arcCount_deBruijnDigraph [Fintype α] {k : ℕ} (hk : 1 ≤ k) :
    (deBruijnDigraph α k).arcCount = Fintype.card α ^ (k + 1) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp [Digraph.outDegree_deBruijnDigraph α hk, pow_succ]

/-- For every nonempty finite alphabet `α` and `k ≥ 1`, `deBruijnDigraph α k` admits a closed
Eulerian circuit. -/
theorem hasEulerianCircuit_deBruijnDigraph (α : Type*) [Finite α] [Nonempty α] {k : ℕ}
    (hk : 1 ≤ k) : (deBruijnDigraph α k).HasEulerianCircuit := by
  let v : DeBruijnVertex α k :=
    DeBruijnVertex.mk (List.replicate k (Classical.arbitrary α)) List.length_replicate
  exact ⟨v, Digraph.exists_closed_isEulerianTrail_deBruijnDigraph α hk v⟩

/-- Bijection between out-neighbors of `v` in `deBruijnDigraph α k` (`1 ≤ k`) and letters of `α`,
given by reading the terminal letter `w.val[k - 1]`. -/
def deBruijnOutNeighborEquiv {k : ℕ} (hk : 1 ≤ k) (v : DeBruijnVertex α k) :
    {w : DeBruijnVertex α k // DeBruijnAdj v w} ≃ α where
  toFun w := w.val.val[k - 1]'(by rw [w.val.length_val]; omega)
  invFun b :=
    ⟨DeBruijnVertex.mk (v.val.drop 1 ++ [b])
      (by simp only [List.length_append, List.length_drop, List.length_singleton, v.length_val]
          omega),
      by rw [deBruijnAdj_iff_drop_eq_take hk, DeBruijnVertex.val_mk]
         exact (List.take_left' (by simp [v.length_val])).symm⟩
  left_inv w := by
    apply Subtype.ext; apply DeBruijnVertex.ext
    have hadj := (deBruijnAdj_iff_drop_eq_take hk).mp w.property
    have hdrop_len : (w.val.val.drop (k - 1)).length = 1 := by
      simp only [List.length_drop, w.val.length_val]; omega
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hdrop_len
    have hb' : w.val.val[k - 1]'(by rw [w.val.length_val]; omega) = b := by
      have hget : (w.val.val.drop (k - 1))[0]'(by rw [hb]; simp) = b := by simp [hb]
      simpa only [List.getElem_drop, Nat.add_zero] using hget
    simp only [DeBruijnVertex.val_mk, hadj, hb', ← hb, List.take_append_drop]
  right_inv b := by
    simp [v.length_val]

/-- Evaluation of `Digraph.deBruijnOutNeighborEquiv` on an out-neighbor `w`. -/
@[simp, grind =]
theorem deBruijnOutNeighborEquiv_apply {k : ℕ} (hk : 1 ≤ k) (v : DeBruijnVertex α k)
    (w : {w : DeBruijnVertex α k // DeBruijnAdj v w}) :
    deBruijnOutNeighborEquiv hk v w = w.val.val[k - 1]'(by rw [w.val.length_val]; omega) := rfl

/-- Bijection between in-neighbors of `v` in `deBruijnDigraph α k` (`1 ≤ k`) and letters of `α`,
given by reading the initial letter `u.val[0]`. -/
def deBruijnInNeighborEquiv {k : ℕ} (hk : 1 ≤ k) (v : DeBruijnVertex α k) :
    {u : DeBruijnVertex α k // DeBruijnAdj u v} ≃ α where
  toFun u := u.val.val[0]'(by rw [u.val.length_val]; omega)
  invFun a :=
    ⟨DeBruijnVertex.mk (a :: v.val.take (k - 1))
      (by rw [List.length_cons, List.length_take_of_le (by rw [v.length_val]; omega)]; omega),
      by rw [deBruijnAdj_iff_drop_eq_take hk, DeBruijnVertex.val_mk, List.drop_succ_cons,
           List.drop_zero]⟩
  left_inv u := by
    apply Subtype.ext; apply DeBruijnVertex.ext
    have hadj := (deBruijnAdj_iff_drop_eq_take hk).mp u.property
    rcases hu_eq : u.val.val with _ | ⟨a, rest⟩
    · have hlen := u.val.length_val; rw [hu_eq, List.length_nil] at hlen; omega
    · simp only [DeBruijnVertex.val_mk]
      rw [hu_eq, List.drop_succ_cons, List.drop_zero] at hadj
      rw [← hadj]
      simp [hu_eq]
  right_inv a := rfl

/-- Evaluation of `Digraph.deBruijnInNeighborEquiv` on an in-neighbor `u`. -/
@[simp, grind =]
theorem deBruijnInNeighborEquiv_apply {k : ℕ} (hk : 1 ≤ k) (v : DeBruijnVertex α k)
    (u : {u : DeBruijnVertex α k // DeBruijnAdj u v}) :
    deBruijnInNeighborEquiv hk v u = u.val.val[0]'(by rw [u.val.length_val]; omega) := rfl

/-- Length-`(k + 1)` vertex `p.1.val.take 1 ++ p.2.val` formed by prepending the initial letter of
`p.1` to `p.2` (`1 ≤ k`), agreeing with `deBruijnDigraphSuccIsoLineDigraph` on adjacent pairs. -/
def deBruijnPairToVertex {k : ℕ} (hk : 1 ≤ k) (p : DeBruijnVertex α k × DeBruijnVertex α k) :
    DeBruijnVertex α (k + 1) :=
  DeBruijnVertex.mk (p.1.val.take 1 ++ p.2.val) (by
    rw [List.length_append, List.length_take_of_le (by rw [p.1.length_val]; exact hk),
      p.2.length_val, Nat.add_comm])

/-- Definitional unfolding of `Digraph.deBruijnPairToVertex`. -/
lemma deBruijnPairToVertex_def {k : ℕ} (hk : 1 ≤ k)
    (p : DeBruijnVertex α k × DeBruijnVertex α k) :
    deBruijnPairToVertex hk p =
      DeBruijnVertex.mk (p.1.val.take 1 ++ p.2.val) (by
        rw [List.length_append, List.length_take_of_le (by rw [p.1.length_val]; exact hk),
          p.2.length_val, Nat.add_comm]) := rfl

/-- The terminal letter (index `k`) of `deBruijnPairToVertex hk p` equals the terminal letter
(index `k - 1`) of `p.2`. -/
theorem getElem_last_deBruijnPairToVertex {k : ℕ} (hk : 1 ≤ k)
    (p : DeBruijnVertex α k × DeBruijnVertex α k) :
    (deBruijnPairToVertex hk p).val[k]'(by
      rw [(deBruijnPairToVertex hk p).length_val]; omega) =
      p.2.val[k - 1]'(by rw [p.2.length_val]; omega) := by
  have htake : (p.1.val.take 1).length = 1 :=
    List.length_take_of_le (by rw [p.1.length_val]; exact hk)
  simp only [deBruijnPairToVertex_def, DeBruijnVertex.val_mk]
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

private lemma take_deBruijnPairToVertex_of_adj {k : ℕ} (hk : 1 ≤ k)
    {u v : DeBruijnVertex α k} (huv : DeBruijnAdj u v) :
    (deBruijnPairToVertex hk (u, v)).val.take k = u.val := by
  have h1 : (u.val.take 1).length = 1 := List.length_take_of_le (by rw [u.length_val]; exact hk)
  have hadj := (deBruijnAdj_iff_drop_eq_take hk).mp huv
  simp only [deBruijnPairToVertex_def, DeBruijnVertex.val_mk]
  rw [List.take_append, h1, ← hadj, List.take_of_length_le (by simp), List.take_append_drop]

private lemma drop_one_deBruijnPairToVertex {k : ℕ} (hk : 1 ≤ k)
    (u v : DeBruijnVertex α k) :
    (deBruijnPairToVertex hk (u, v)).val.drop 1 = v.val := by
  have h1 : (u.val.take 1).length = 1 := List.length_take_of_le (by rw [u.length_val]; exact hk)
  simp only [deBruijnPairToVertex_def, DeBruijnVertex.val_mk]
  rw [List.drop_append, h1, List.drop_of_length_le (by omega), Nat.sub_self, List.drop_zero,
    List.nil_append]

private lemma deBruijnPairToVertex_eq_of_adj {k : ℕ} (hk : 1 ≤ k)
    {p q : DeBruijnVertex α k × DeBruijnVertex α k}
    (hp : DeBruijnAdj p.1 p.2) (hq : DeBruijnAdj q.1 q.2)
    (heq : deBruijnPairToVertex hk p = deBruijnPairToVertex hk q) : p = q := by
  have hval := congrArg DeBruijnVertex.val heq
  have h1 : p.1 = q.1 := DeBruijnVertex.ext (by
    rw [← take_deBruijnPairToVertex_of_adj hk hp, ← take_deBruijnPairToVertex_of_adj hk hq, hval])
  have h2 : p.2 = q.2 := DeBruijnVertex.ext (by
    rw [← drop_one_deBruijnPairToVertex hk p.1 p.2,
      ← drop_one_deBruijnPairToVertex hk q.1 q.2, hval])
  exact Prod.ext h1 h2

/-- Line-graph lifting: every directed circuit `C` in `deBruijnDigraph α k` (`1 ≤ k`) lifts via
`C.pairs.map (deBruijnPairToVertex hk)` to a directed simple cycle in `deBruijnDigraph α (k + 1)`
of equal length whose prefix and suffix projections recover `C`. -/
theorem IsCircuit.deBruijnLift {k : ℕ} {C : Cycle (DeBruijnVertex α k)}
    (hC : (deBruijnDigraph α k).IsCircuit C) (hk : 1 ≤ k) :
    (deBruijnDigraph α (k + 1)).IsSimpleCycle (C.pairs.map (deBruijnPairToVertex hk)) ∧
      (C.pairs.map (deBruijnPairToVertex hk)).length = C.length ∧
      (C.pairs.map (deBruijnPairToVertex hk)).map
          (fun w ↦ DeBruijnVertex.mk (w.val.take k)
            (List.length_take_of_le (by rw [w.length_val]; omega))) = C ∧
      (C.pairs.map (deBruijnPairToVertex hk)).map
          (fun w ↦ DeBruijnVertex.mk (w.val.drop 1) (by simp [w.length_val])) = C := by
  have hmem_adj : ∀ p ∈ C.pairs, DeBruijnAdj p.1 p.2 := fun p hp ↦
    (deBruijnDigraph_adj p.1 p.2).mp (Cycle.chain_iff_forall_pairs.mp hC.chain p hp)
  have hne : C.pairs.map (deBruijnPairToVertex hk) ≠ Cycle.nil := by
    rw [ne_eq, Cycle.map_eq_nil]
    intro hnil
    have hlen : C.length = 0 := by rw [← Cycle.length_pairs, hnil, Cycle.length_nil]
    exact hC.ne_nil (Quotient.inductionOn C
      (fun w hw ↦ by simpa [Cycle.mk''_eq_coe, Cycle.coe_eq_nil] using hw) hlen)
  have hchain : (C.pairs.map (deBruijnPairToVertex hk)).Chain
      (deBruijnDigraph α (k + 1)).Adj := by
    rw [Cycle.chain_map, Cycle.chain_iff_forall_pairs]
    have hpair_snd_fst : ∀ q ∈ C.pairs.pairs, q.1.2 = q.2.1 ∧ q.1 ∈ C.pairs ∧ q.2 ∈ C.pairs := by
      have hC' := hC.ne_nil
      induction C using Cycle.inductionOn_coe with
      | _ l =>
        rw [Cycle.pairs_coe, Cycle.pairs_coe]
        intro q hq
        rw [Cycle.mem_coe_iff] at hq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hl_pos : 0 < l.length := by
          rcases l with _ | ⟨_, _⟩
          · exact False.elim (hC' rfl)
          · simp
        have hil : i < l.length := by simpa using hi
        rw [List.getElem_zip]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.getElem_zip, List.getElem_rotate, List.getElem_rotate, List.getElem_zip]
          simp
        · rw [Cycle.mem_coe_iff]; exact List.getElem_mem _
        · rw [Cycle.mem_coe_iff]
          have hmem_rot := List.getElem_mem (l := (l.zip (l.rotate 1)).rotate 1)
            (n := i) (by simpa using hi)
          rwa [List.mem_rotate] at hmem_rot
    intro q hq
    obtain ⟨hmid, hq1, hq2⟩ := hpair_snd_fst q hq
    rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ k + 1),
      Nat.add_sub_cancel, drop_one_deBruijnPairToVertex hk,
      take_deBruijnPairToVertex_of_adj hk (hmem_adj q.2 hq2), hmid]
  have hnd : (C.pairs.map (deBruijnPairToVertex hk)).Nodup := by
    have hnd_pairs := hC.nodup_pairs
    revert hmem_adj hnd_pairs
    generalize C.pairs = P
    induction P using Cycle.inductionOn_coe with
    | _ ps =>
      rw [Cycle.map_coe, Cycle.nodup_coe_iff, Cycle.nodup_coe_iff]
      intro hmem hps_nd
      induction ps with
      | nil => simp
      | cons p ps ih =>
        rw [List.map_cons, List.nodup_cons]
        rw [List.nodup_cons] at hps_nd
        refine ⟨?_, ih (fun q hq ↦ hmem q
          (Cycle.mem_coe_iff.mpr (List.mem_cons_of_mem _ (Cycle.mem_coe_iff.mp hq)))) hps_nd.2⟩
        rw [List.mem_map]
        rintro ⟨q, hq, heq⟩
        exact hps_nd.1 (deBruijnPairToVertex_eq_of_adj hk
          (hmem p (Cycle.mem_coe_iff.mpr List.mem_cons_self))
          (hmem q (Cycle.mem_coe_iff.mpr (List.mem_cons_of_mem _ hq))) heq.symm ▸ hq)
  have hlen : (C.pairs.map (deBruijnPairToVertex hk)).length = C.length := by
    calc
      (C.pairs.map (deBruijnPairToVertex hk)).length = C.pairs.length :=
        Quotient.inductionOn C.pairs fun _ ↦ by simp
      _ = C.length := Cycle.length_pairs C
  have hproj₁ : (C.pairs.map (deBruijnPairToVertex hk)).map
      (fun w ↦ DeBruijnVertex.mk (w.val.take k)
        (List.length_take_of_le (by rw [w.length_val]; omega))) = C := by
    calc
      (C.pairs.map (deBruijnPairToVertex hk)).map _ = C.pairs.map Prod.fst := by
        revert hmem_adj
        generalize C.pairs = P
        induction P using Cycle.inductionOn_coe with
        | _ ps =>
          intro hmem
          rw [Cycle.map_coe, Cycle.map_coe, Cycle.map_coe, List.map_map]
          congr 1
          refine List.map_congr_left fun p hp ↦ DeBruijnVertex.ext ?_
          simp only [Function.comp_apply, DeBruijnVertex.val_mk]
          exact take_deBruijnPairToVertex_of_adj hk (hmem p (Cycle.mem_coe_iff.mpr hp))
      _ = C := Cycle.map_fst_pairs C
  have hproj₂ : (C.pairs.map (deBruijnPairToVertex hk)).map
      (fun w ↦ DeBruijnVertex.mk (w.val.drop 1) (by simp [w.length_val])) = C := by
    calc
      (C.pairs.map (deBruijnPairToVertex hk)).map _ = C.pairs.map Prod.snd :=
        Cycle.inductionOn_coe C.pairs fun ps ↦ by
          rw [Cycle.map_coe, Cycle.map_coe, Cycle.map_coe, List.map_map]
          congr 1
          refine List.map_congr_left fun p _ ↦ DeBruijnVertex.ext ?_
          exact drop_one_deBruijnPairToVertex hk p.1 p.2
      _ = C := Cycle.map_snd_pairs C
  exact ⟨⟨hne, hchain, hnd⟩, hlen, hproj₁, hproj₂⟩

end DeBruijnNeighborsAndLift

end Digraph

namespace List

section CyclicVertexList

variable {α : Type*}

/-- Rotating a word `w` by `r` shifts its cyclic sliding factors by `r`:
`(w.rotate r).cyclicFactor i l = w.cyclicFactor (i + r) l`. -/
theorem cyclicFactor_rotate (w : List α) (r i l : ℕ) :
    (w.rotate r).cyclicFactor i l = w.cyclicFactor (i + r) l := by
  rcases w with _ | ⟨a, xs⟩
  · simp [List.cyclicFactor_def]
  · let u := a :: xs
    have hu : 0 < u.length := by simp [u]
    have hrot : 0 < (u.rotate r).length := by simpa using hu
    apply List.ext_getElem
      (by rw [List.length_cyclicFactor _ hrot, List.length_cyclicFactor _ hu])
    intro j hj₁ _
    have hjl : j < l := by rwa [List.length_cyclicFactor _ hrot] at hj₁
    rw [List.getElem_cyclicFactor _ hrot i l j hjl,
      List.getElem_cyclicFactor _ hu (i + r) l j hjl, List.getElem_rotate]
    congr 1
    simp only [List.length_rotate]
    rw [Nat.mod_add_mod, Nat.add_right_comm i r j]

/-- Ordered list of `w.length` length-`l` cyclic sliding-window vertices in `DeBruijnVertex α l`
extracted around `w : List α` (empty when `w = []`). -/
def cyclicVertexList (w : List α) (l : ℕ) : List (DeBruijnVertex α l) :=
  if hw : 0 < w.length then
    (List.range w.length).map fun i ↦
      DeBruijnVertex.mk (w.cyclicFactor i l) (List.length_cyclicFactor w hw i l)
  else []

/-- Definitional unfolding of `List.cyclicVertexList`. -/
lemma cyclicVertexList_def (w : List α) (l : ℕ) :
    w.cyclicVertexList l =
      if hw : 0 < w.length then
        (List.range w.length).map fun i ↦
          DeBruijnVertex.mk (w.cyclicFactor i l) (List.length_cyclicFactor w hw i l)
      else [] := rfl

/-- The empty word has empty cyclic vertex list. -/
@[simp]
theorem cyclicVertexList_nil (l : ℕ) : ([] : List α).cyclicVertexList l = [] := rfl

/-- `w.cyclicVertexList l` has length `w.length`. -/
@[simp]
theorem length_cyclicVertexList (w : List α) (l : ℕ) :
    (w.cyclicVertexList l).length = w.length := by
  rw [cyclicVertexList_def]
  split_ifs with hw
  · simp
  · simp only [List.length_nil]
    omega

/-- The `i`-th vertex of `w.cyclicVertexList l` (`0 < w.length`) has underlying word
`w.cyclicFactor i l`. -/
theorem getElem_cyclicVertexList {w : List α} (hw : 0 < w.length) (l i : ℕ)
    (hi : i < (w.cyclicVertexList l).length) :
    (w.cyclicVertexList l)[i]'hi =
      DeBruijnVertex.mk (w.cyclicFactor i l) (List.length_cyclicFactor w hw i l) := by
  simp only [cyclicVertexList_def, hw, ↓reduceDIte, List.getElem_map, List.getElem_range]

/-- Rotating `w` by `r` rotates `w.cyclicVertexList l` by `r`. -/
theorem cyclicVertexList_rotate (w : List α) (l r : ℕ) :
    (w.rotate r).cyclicVertexList l = (w.cyclicVertexList l).rotate r := by
  rcases w with _ | ⟨a, xs⟩
  · simp
  · let u := a :: xs
    have hu : 0 < u.length := by simp [u]
    have hrot : 0 < (u.rotate r).length := by simpa using hu
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    rw [List.getElem_cyclicVertexList hrot l i h₁, List.getElem_rotate,
      List.getElem_cyclicVertexList hu l ((i + r) % (u.cyclicVertexList l).length)
        (Nat.mod_lt _ (by simp [hu]))]
    apply DeBruijnVertex.ext
    simp only [DeBruijnVertex.val_mk, List.cyclicFactor_rotate, List.length_cyclicVertexList]
    apply List.ext_getElem (by simp [hu])
    intro j hj₁ _
    have hjl : j < l := by rwa [List.length_cyclicFactor _ hu] at hj₁
    rw [List.getElem_cyclicFactor _ hu (i + r) l j hjl,
      List.getElem_cyclicFactor _ hu ((i + r) % u.length) l j hjl]
    congr 1
    rw [Nat.mod_add_mod]

end CyclicVertexList

end List

namespace Cycle

section CyclicSubwords

variable {α : Type*}

private lemma getElem_idx_eq {β : Type*} (L : List β) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) :
    L[i]'hi = L[j]'hj := by
  subst h; rfl

/-- Cyclic sequence of length-`l` sliding-window vertices around `s : Cycle α`. -/
def cyclicWordToVertices (l : ℕ) (s : Cycle α) : Cycle (DeBruijnVertex α l) :=
  Quot.liftOn s (fun w ↦ (w.cyclicVertexList l : Cycle (DeBruijnVertex α l)))
    fun w₁ w₂ ⟨r, hr⟩ ↦ by
      subst hr
      rw [List.cyclicVertexList_rotate]
      exact Cycle.coe_eq_coe.mpr ⟨r, rfl⟩

/-- `Cycle.nil` maps to `Cycle.nil` under `Cycle.cyclicWordToVertices`. -/
@[simp]
theorem cyclicWordToVertices_nil (l : ℕ) :
    (@Cycle.nil α).cyclicWordToVertices l = Cycle.nil := rfl

/-- Evaluation of `Cycle.cyclicWordToVertices` on a coerced word `w`. -/
@[simp]
theorem cyclicWordToVertices_coe (l : ℕ) (w : List α) :
    (w : Cycle α).cyclicWordToVertices l = ↑(w.cyclicVertexList l) := rfl

/-- `s.cyclicWordToVertices l` has the same length as `s`. -/
@[simp]
theorem length_cyclicWordToVertices (l : ℕ) (s : Cycle α) :
    (s.cyclicWordToVertices l).length = s.length :=
  Quotient.inductionOn s fun w ↦ by simp [Cycle.mk''_eq_coe]

/-- Reading the initial letter `v.val[0]` of each vertex around `s.cyclicWordToVertices l`
(`1 ≤ l`) recovers `s`. -/
theorem map_head_cyclicWordToVertices {l : ℕ} (hl : 1 ≤ l) (s : Cycle α) :
    (s.cyclicWordToVertices l).map (fun v ↦ v.val[0]'(by rw [v.length_val]; exact hl)) = s := by
  induction s using inductionOn_coe with
  | _ w =>
    rw [cyclicWordToVertices_coe, Cycle.map_coe]
    congr 1
    rcases w with _ | ⟨a, xs⟩
    · rfl
    · let u := a :: xs
      have hu : 0 < u.length := by simp [u]
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      have hiu : i < (u.cyclicVertexList l).length := by rwa [List.length_map] at h₁
      rw [List.getElem_map, List.getElem_cyclicVertexList hu l i hiu]
      simp only [DeBruijnVertex.val_mk]
      rw [List.getElem_cyclicFactor u hu i l 0 hl]
      exact getElem_idx_eq u _ h₂ (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt h₂)

/-- Multiset of all `s.length` length-`l` cyclic sliding subwords of `s : Cycle α`. -/
def cyclicSubwords (l : ℕ) (s : Cycle α) : Multiset (DeBruijnVertex α l) :=
  (s.cyclicWordToVertices l).toMultiset

/-- Definitional unfolding of `Cycle.cyclicSubwords`. -/
lemma cyclicSubwords_def (l : ℕ) (s : Cycle α) :
    s.cyclicSubwords l = (s.cyclicWordToVertices l).toMultiset := rfl

/-- The empty cyclic word has `0` cyclic subwords of length `l`. -/
@[simp]
theorem cyclicSubwords_nil (l : ℕ) : (@Cycle.nil α).cyclicSubwords l = 0 := rfl

/-- Evaluation of `Cycle.cyclicSubwords` on a coerced word `w`. -/
@[simp]
theorem cyclicSubwords_coe (l : ℕ) (w : List α) :
    (w : Cycle α).cyclicSubwords l = ↑(w.cyclicVertexList l) := rfl

/-- The multiset `s.cyclicSubwords l` has cardinality `s.length`. -/
@[simp]
theorem card_cyclicSubwords (l : ℕ) (s : Cycle α) :
    (s.cyclicSubwords l).card = s.length := by
  rw [cyclicSubwords_def, Cycle.card_toMultiset, length_cyclicWordToVertices]

/-- Length-`1` cyclic subwords of `s` are the singleton vertices formed from `s.toMultiset`. -/
theorem cyclicSubwords_one_map (s : Cycle α) :
    s.cyclicSubwords 1 = s.toMultiset.map (fun a ↦ DeBruijnVertex.mk [a] rfl) := by
  induction s using inductionOn_coe with
  | _ w =>
    rw [cyclicSubwords_coe, Cycle.coe_toMultiset, Multiset.map_coe]
    congr 1
    rcases w with _ | ⟨a, xs⟩
    · rfl
    · let u := a :: xs
      have hu : 0 < u.length := by simp [u]
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      have hiu : i < u.length := by rwa [List.length_cyclicVertexList] at h₁
      rw [List.getElem_cyclicVertexList hu 1 i h₁, List.getElem_map]
      apply DeBruijnVertex.ext
      simp only [DeBruijnVertex.val_mk]
      apply List.ext_getElem (by simp [hu])
      intro j hj₁ hj₂
      have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa only [List.length_singleton] using hj₂)
      subst hj0
      rw [List.getElem_cyclicFactor u hu i 1 0 (by decide), List.getElem_cons_zero]
      exact getElem_idx_eq u _ hiu (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hiu)

end CyclicSubwords

end Cycle

namespace Digraph

section CircuitWordEquiv

variable {α : Type*}

private lemma chain_cyclic_step {k : ℕ} {W : List (DeBruijnVertex α k)}
    (hW : 0 < W.length) (hchain : (W : Cycle (DeBruijnVertex α k)).Chain (deBruijnDigraph α k).Adj)
    (i : ℕ) (hi : i < W.length) :
    DeBruijnAdj (W[i]'hi) (W[(i + 1) % W.length]'(Nat.mod_lt _ hW)) := by
  have hmem : (W[i]'hi, W[(i + 1) % W.length]'(Nat.mod_lt _ hW)) ∈ (W : Cycle _).pairs := by
    rw [Cycle.pairs_coe, Cycle.mem_coe_iff]
    have hget : (W.zip (W.rotate 1))[i]'(by simp [hi]) =
        (W[i]'hi, W[(i + 1) % W.length]'(Nat.mod_lt _ hW)) := by
      rw [List.getElem_zip, List.getElem_rotate]
    rw [← hget]
    exact List.getElem_mem _
  exact (deBruijnDigraph_adj _ _).mp (Cycle.chain_iff_forall_pairs.mp hchain _ hmem)

private lemma chain_cyclic_getElem_shift {k : ℕ} (hk : 1 ≤ k) {W : List (DeBruijnVertex α k)}
    (hW : 0 < W.length)
    (hchain : (W : Cycle (DeBruijnVertex α k)).Chain (deBruijnDigraph α k).Adj) :
    ∀ (j : ℕ) (hj : j < k) (i : ℕ) (hi : i < W.length),
      (W[i]'hi).val[j]'(by rw [(W[i]'hi).length_val]; exact hj) =
        (W[(i + j) % W.length]'(Nat.mod_lt _ hW)).val[0]'(by
          rw [(W[(i + j) % W.length]'(Nat.mod_lt _ hW)).length_val]; exact hk)
  | 0, _, i, hi => by
    have hmod : (i + 0) % W.length = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
    have hW_eq : W[i]'hi = W[(i + 0) % W.length]'(Nat.mod_lt _ hW) := by
      congr 1; exact hmod.symm
    simp only [hW_eq]
  | j + 1, hj, i, hi => by
    have hadj := (deBruijnAdj_iff_drop_eq_take hk).mp (chain_cyclic_step hW hchain i hi)
    have hstep : (W[i]'hi).val[j + 1]'(by rw [(W[i]'hi).length_val]; exact hj) =
        (W[(i + 1) % W.length]'(Nat.mod_lt _ hW)).val[j]'(by
          rw [(W[(i + 1) % W.length]'(Nat.mod_lt _ hW)).length_val]; omega) := by
      have h1 : ((W[i]'hi).val.drop 1)[j]'(by simp [(W[i]'hi).length_val]; omega) =
          ((W[(i + 1) % W.length]'(Nat.mod_lt _ hW)).val.take (k - 1))[j]'(by
            simp [(W[(i + 1) % W.length]'(Nat.mod_lt _ hW)).length_val]; omega) := by
        simp only [hadj]
      rw [List.getElem_drop, List.getElem_take] at h1
      have hidx : (W[i]'hi).val[j + 1]'(by rw [(W[i]'hi).length_val]; exact hj) =
          (W[i]'hi).val[1 + j]'(by rw [(W[i]'hi).length_val]; omega) := by
        congr 1; omega
      exact hidx.trans h1
    rw [hstep, chain_cyclic_getElem_shift hk hW hchain j (by omega) ((i + 1) % W.length)
      (Nat.mod_lt _ hW)]
    have hmod : ((i + 1) % W.length + j) % W.length = (i + (j + 1)) % W.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j]
    have hW_eq : W[((i + 1) % W.length + j) % W.length]'(Nat.mod_lt _ hW) =
        W[(i + (j + 1)) % W.length]'(Nat.mod_lt _ hW) := by
      congr 1
    simp only [hW_eq]

private lemma pairToVertex_cyclicVertexList_eq {l : ℕ} (hl : 2 ≤ l) {u : List α}
    (hu : 0 < u.length) (i : ℕ) (hi : i < u.length) :
    (deBruijnPairToVertex (by omega : 1 ≤ l - 1)
      ((u.cyclicVertexList (l - 1))[i]'(by simpa using hi),
       (u.cyclicVertexList (l - 1))[(i + 1) % u.length]'(by
         rw [List.length_cyclicVertexList]; exact Nat.mod_lt _ hu))).val =
      u.cyclicFactor i l := by
  have hk : 1 ≤ l - 1 := by omega
  rw [List.getElem_cyclicVertexList hu (l - 1) i (by simpa using hi),
    List.getElem_cyclicVertexList hu (l - 1) ((i + 1) % u.length)
      (by rw [List.length_cyclicVertexList]; exact Nat.mod_lt _ hu),
    deBruijnPairToVertex_def]
  simp only [DeBruijnVertex.val_mk]
  have htake1 : (u.cyclicFactor i (l - 1)).take 1 = [u[i]'hi] := by
    apply List.ext_getElem
    · rw [List.length_take_of_le (by rw [List.length_cyclicFactor u hu]; omega)]
      rfl
    · intro j hj₁ hj₂
      have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa only [List.length_singleton] using hj₂)
      subst hj0
      rw [List.getElem_take, List.getElem_cyclicFactor u hu i (l - 1) 0 hk, List.getElem_cons_zero]
      have hmod : (i + 0) % u.length = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
      congr 1
  rw [htake1, List.singleton_append]
  apply List.ext_getElem (by rw [List.length_cons, List.length_cyclicFactor u hu,
    List.length_cyclicFactor u hu]; omega)
  intro j hj₁ hj₂
  have hjl : j < l := by rwa [List.length_cyclicFactor u hu] at hj₂
  rw [List.getElem_cyclicFactor u hu i l j hjl]
  rcases j with _ | j'
  · simp only [List.getElem_cons_zero]
    have hmod : (i + 0) % u.length = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
    congr 1; exact hmod.symm
  · simp only [List.getElem_cons_succ]
    rw [List.getElem_cyclicFactor u hu ((i + 1) % u.length) (l - 1) j' (by omega)]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j']

/-- Canonical bijection between length-`n` directed circuits in `deBruijnDigraph α (l - 1)` and
length-`n` cyclic words in `Cycle α` whose length-`l` cyclic subwords each have multiplicity at
most `1` (`2 ≤ l`, `0 < n`). -/
def cyclicDeBruijnCircuitEquivWord (α : Type*) [DecidableEq α] {l n : ℕ} (hl : 2 ≤ l)
    (hn : 0 < n) :
    { C : Cycle (DeBruijnVertex α (l - 1)) //
        (deBruijnDigraph α (l - 1)).IsCircuit C ∧ C.length = n } ≃
    { s : Cycle α //
        s.length = n ∧ ∀ w : DeBruijnVertex α l, (s.cyclicSubwords l).count w ≤ 1 } where
  toFun C :=
    ⟨C.val.map (fun v ↦ v.val[0]'(by rw [v.length_val]; omega)), by
      have hchain := C.property.1.chain
      have hnd_pairs := C.property.1.nodup_pairs
      have hlen := C.property.2
      have hs_len : (C.val.map (fun v : DeBruijnVertex α (l - 1) ↦
          v.val[0]'(by rw [v.length_val]; omega))).length = n := by
        have hm : (C.val.map (fun v : DeBruijnVertex α (l - 1) ↦
            v.val[0]'(by rw [v.length_val]; omega))).length = C.val.length :=
          Quotient.inductionOn C.val fun _ ↦ by simp
        exact hm.trans hlen
      refine ⟨hs_len, ?_⟩
      obtain ⟨W, hW_rep⟩ := Quotient.exists_rep C.val
      have hW_coe : (W : Cycle _) = C.val := hW_rep
      rw [← hW_coe] at hchain hnd_pairs hlen ⊢
      have hW_len : W.length = n := by simpa using hlen
      have hW_pos : 0 < W.length := hW_len ▸ hn
      let u : List α := W.map fun v ↦ v.val[0]'(by rw [v.length_val]; omega)
      have hu_pos : 0 < u.length := by simpa [u] using hW_pos
      have hs_coe : (W : Cycle _).map (fun v : DeBruijnVertex α (l - 1) ↦
          v.val[0]'(by rw [v.length_val]; omega)) = (u : Cycle α) := rfl
      have hW_eq_u : u.cyclicVertexList (l - 1) = W := by
        apply List.ext_getElem (by simp [u])
        intro i h₁ h₂
        rw [List.getElem_cyclicVertexList hu_pos (l - 1) i h₁]
        apply DeBruijnVertex.ext
        simp only [DeBruijnVertex.val_mk]
        apply List.ext_getElem (by rw [List.length_cyclicFactor u hu_pos, (W[i]'h₂).length_val])
        intro j hj₁ _
        have hjl : j < l - 1 := by rwa [List.length_cyclicFactor u hu_pos] at hj₁
        rw [List.getElem_cyclicFactor u hu_pos i (l - 1) j hjl,
          chain_cyclic_getElem_shift (by omega : 1 ≤ l - 1) hW_pos hchain j hjl i h₂]
        simp [u]
      rw [hs_coe, Cycle.cyclicSubwords_coe]
      refine Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr ?_)
      have hnd_zip : (W.zip (W.rotate 1)).Nodup := by
        rwa [Cycle.pairs_coe, Cycle.nodup_coe_iff] at hnd_pairs
      have hmap_eq : ((W.zip (W.rotate 1)).map (deBruijnPairToVertex (by omega : 1 ≤ l - 1))).map
          DeBruijnVertex.val = (u.cyclicVertexList l).map DeBruijnVertex.val := by
        apply List.ext_getElem (by simp [u])
        intro i h₁ _
        have hiW : i < W.length := by simpa using h₁
        have hiu : i < u.length := by simpa [u] using hiW
        rw [List.getElem_map, List.getElem_map, List.getElem_zip, List.getElem_rotate,
          List.getElem_map,
          List.getElem_cyclicVertexList hu_pos l i (by simpa using hiu), DeBruijnVertex.val_mk,
          ← pairToVertex_cyclicVertexList_eq hl hu_pos i hiu]
        simp [hW_eq_u, u]
      have hp_adj : ∀ p ∈ W.zip (W.rotate 1), DeBruijnAdj p.1 p.2 := fun p hp ↦
        (deBruijnDigraph_adj p.1 p.2).mp
          (Cycle.chain_iff_forall_pairs.mp hchain p
            (by rw [Cycle.pairs_coe, Cycle.mem_coe_iff]; exact hp))
      have hnd_lifted :
          ((W.zip (W.rotate 1)).map (deBruijnPairToVertex (by omega : 1 ≤ l - 1))).Nodup := by
        clear hmap_eq
        revert hnd_zip hp_adj
        generalize W.zip (W.rotate 1) = ps
        intro hnd_zip hp_adj
        induction ps with
        | nil => simp
        | cons p ps ih =>
          rw [List.map_cons, List.nodup_cons]
          rw [List.nodup_cons] at hnd_zip
          refine ⟨?_, ih hnd_zip.2 (fun q hq ↦ hp_adj q (List.mem_cons_of_mem _ hq))⟩
          rw [List.mem_map]
          rintro ⟨q, hq, heq⟩
          exact hnd_zip.1 (deBruijnPairToVertex_eq_of_adj (by omega : 1 ≤ l - 1)
            (hp_adj p List.mem_cons_self) (hp_adj q (List.mem_cons_of_mem _ hq)) heq.symm ▸ hq)
      have hnd_val : ((u.cyclicVertexList l).map DeBruijnVertex.val).Nodup :=
        hmap_eq ▸ hnd_lifted.map (fun _ _ h ↦ DeBruijnVertex.ext h)
      exact List.Nodup.of_map DeBruijnVertex.val hnd_val⟩
  invFun s :=
    ⟨s.val.cyclicWordToVertices (l - 1), by
      have hs_len := s.property.1
      have hs_cnt := s.property.2
      have hC_len : (s.val.cyclicWordToVertices (l - 1)).length = n :=
        (Cycle.length_cyclicWordToVertices (l - 1) s.val).trans hs_len
      have hne : s.val.cyclicWordToVertices (l - 1) ≠ Cycle.nil := by
        intro hnil; rw [hnil, Cycle.length_nil] at hC_len; omega
      obtain ⟨u, hu_rep⟩ := Quotient.exists_rep s.val
      have hu_coe : (u : Cycle α) = s.val := hu_rep
      rw [← hu_coe] at hs_len hs_cnt hC_len hne ⊢
      have hu_len : u.length = n := by simpa using hs_len
      have hu_pos : 0 < u.length := hu_len ▸ hn
      let W := u.cyclicVertexList (l - 1)
      have hC_coe : (u : Cycle α).cyclicWordToVertices (l - 1) = (W : Cycle _) := rfl
      have hchain : ((u : Cycle α).cyclicWordToVertices (l - 1)).Chain
          (deBruijnDigraph α (l - 1)).Adj := by
        rw [hC_coe, Cycle.chain_iff_forall_pairs, Cycle.pairs_coe]
        intro p hp
        rw [Cycle.mem_coe_iff] at hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hiu : i < u.length := by simpa [W] using hi
        rw [List.getElem_zip, List.getElem_rotate, deBruijnDigraph_adj,
          deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ l - 1)]
        simp only [W, List.length_cyclicVertexList]
        rw [List.getElem_cyclicVertexList hu_pos (l - 1) i (by simpa using hiu),
          List.getElem_cyclicVertexList hu_pos (l - 1) ((i + 1) % u.length)
            (by rw [List.length_cyclicVertexList]; exact Nat.mod_lt _ hu_pos)]
        simp only [DeBruijnVertex.val_mk]
        apply List.ext_getElem (by simp [hu_pos])
        intro j hj₁ _
        have hjl : j < l - 1 - 1 := by simpa [hu_pos] using hj₁
        rw [List.getElem_drop, List.getElem_take,
          List.getElem_cyclicFactor u hu_pos i (l - 1) (1 + j) (by omega),
          List.getElem_cyclicFactor u hu_pos ((i + 1) % u.length) (l - 1) j (by omega)]
        congr 1
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hnd_pairs : ((u : Cycle α).cyclicWordToVertices (l - 1)).pairs.Nodup := by
        rw [hC_coe, Cycle.pairs_coe, Cycle.nodup_coe_iff]
        have hnd_u : (u.cyclicVertexList l).Nodup := by
          rw [← Multiset.coe_nodup, ← Cycle.cyclicSubwords_coe]
          exact Multiset.nodup_iff_count_le_one.mpr hs_cnt
        have hmap_eq : ((W.zip (W.rotate 1)).map
            (deBruijnPairToVertex (by omega : 1 ≤ l - 1))).map DeBruijnVertex.val =
            (u.cyclicVertexList l).map DeBruijnVertex.val := by
          apply List.ext_getElem (by simp [W])
          intro i h₁ _
          have hiu : i < u.length := by simpa [W] using h₁
          rw [List.getElem_map, List.getElem_map, List.getElem_zip, List.getElem_rotate,
            List.getElem_map,
            List.getElem_cyclicVertexList hu_pos l i (by simpa using hiu), DeBruijnVertex.val_mk]
          simpa only [W, List.length_cyclicVertexList] using
            pairToVertex_cyclicVertexList_eq hl hu_pos i hiu
        exact List.Nodup.of_map
          (DeBruijnVertex.val ∘ deBruijnPairToVertex (by omega : 1 ≤ l - 1))
          (by rw [← List.map_map, hmap_eq]
              exact hnd_u.map (fun _ _ h ↦ DeBruijnVertex.ext h))
      exact ⟨⟨hne, hchain, hnd_pairs⟩, hC_len⟩⟩
  left_inv C := by
    apply Subtype.ext
    dsimp only
    rcases C with ⟨C, ⟨_, hchain, _⟩, hlen⟩
    obtain ⟨W, hW_rep⟩ := Quotient.exists_rep C
    have hW_coe : (W : Cycle _) = C := hW_rep
    subst hW_coe
    have hW_pos : 0 < W.length := by
      have : W.length = n := by simpa using hlen
      omega
    rw [Cycle.map_coe, Cycle.cyclicWordToVertices_coe]
    congr 1
    let u := W.map fun v : DeBruijnVertex α (l - 1) ↦ v.val[0]'(by rw [v.length_val]; omega)
    have hu_pos : 0 < u.length := by simpa [u] using hW_pos
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    rw [List.getElem_cyclicVertexList hu_pos (l - 1) i h₁]
    apply DeBruijnVertex.ext
    simp only [DeBruijnVertex.val_mk]
    apply List.ext_getElem (by rw [List.length_cyclicFactor u hu_pos, (W[i]'h₂).length_val])
    intro j hj₁ _
    have hjl : j < l - 1 := by rwa [List.length_cyclicFactor u hu_pos] at hj₁
    rw [List.getElem_cyclicFactor u hu_pos i (l - 1) j hjl,
      chain_cyclic_getElem_shift (by omega : 1 ≤ l - 1) hW_pos hchain j hjl i h₂]
    simp [u]
  right_inv s := by
    apply Subtype.ext
    dsimp only
    exact Cycle.map_head_cyclicWordToVertices (by omega : 1 ≤ l - 1) s.val

/-- Forward evaluation of `Digraph.cyclicDeBruijnCircuitEquivWord`. -/
@[simp, grind =]
theorem cyclicDeBruijnCircuitEquivWord_apply_coe (α : Type*) [DecidableEq α] {l n : ℕ}
    (hl : 2 ≤ l) (hn : 0 < n)
    (C : { C : Cycle (DeBruijnVertex α (l - 1)) //
      (deBruijnDigraph α (l - 1)).IsCircuit C ∧ C.length = n }) :
    (cyclicDeBruijnCircuitEquivWord α hl hn C).val =
      C.val.map (fun v ↦ v.val[0]'(by rw [v.length_val]; omega)) := rfl

/-- Inverse evaluation of `Digraph.cyclicDeBruijnCircuitEquivWord`. -/
@[simp, grind =]
theorem cyclicDeBruijnCircuitEquivWord_symm_apply_coe (α : Type*) [DecidableEq α] {l n : ℕ}
    (hl : 2 ≤ l) (hn : 0 < n)
    (s : { s : Cycle α //
      s.length = n ∧ ∀ w : DeBruijnVertex α l, (s.cyclicSubwords l).count w ≤ 1 }) :
    ((cyclicDeBruijnCircuitEquivWord α hl hn).symm s).val =
        s.val.cyclicWordToVertices (l - 1) := rfl

/-- Along any length-`n` directed circuit `C` in `deBruijnDigraph α (l - 1)` (`2 ≤ l`, `0 < n`),
the multiset of terminal letters `v.val[l - 2]` coincides with the letter multiset of the
associated cyclic word `(cyclicDeBruijnCircuitEquivWord α hl hn C).1`. -/
theorem cyclicDeBruijnCircuitEquivWord_toMultiset (α : Type*) [DecidableEq α] {l n : ℕ}
    (hl : 2 ≤ l) (hn : 0 < n)
    (C : { C : Cycle (DeBruijnVertex α (l - 1)) //
      (deBruijnDigraph α (l - 1)).IsCircuit C ∧ C.length = n }) :
    (C.val.map (fun v ↦ v.val[l - 2]'(by rw [v.length_val]; omega))).toMultiset =
      (cyclicDeBruijnCircuitEquivWord α hl hn C).val.toMultiset := by
  suffices hcyc :
      C.val.map (fun v ↦ v.val[l - 2]'(by rw [v.length_val]; omega)) =
        C.val.map (fun v ↦ v.val[0]'(by rw [v.length_val]; omega)) by
    rw [cyclicDeBruijnCircuitEquivWord_apply_coe, hcyc]
  rcases C with ⟨C, ⟨_, hchain, _⟩, hlen⟩
  obtain ⟨W, hW_rep⟩ := Quotient.exists_rep C
  have hW_coe : (W : Cycle _) = C := hW_rep
  subst hW_coe
  have hW_pos : 0 < W.length := by
    have : W.length = n := by simpa using hlen
    omega
  rw [Cycle.map_coe, Cycle.map_coe]
  have hrot :
      (W.map fun v : DeBruijnVertex α (l - 1) ↦ v.val[l - 2]'(by rw [v.length_val]; omega)) =
        (W.map fun v : DeBruijnVertex α (l - 1) ↦
          v.val[0]'(by rw [v.length_val]; omega)).rotate (l - 2) := by
    apply List.ext_getElem (by simp)
    intro i h₁ _
    have hiW : i < W.length := by simpa using h₁
    rw [List.getElem_map, List.getElem_rotate, List.getElem_map]
    simp only [List.length_map]
    exact chain_cyclic_getElem_shift (by omega : 1 ≤ l - 1) hW_pos hchain (l - 2) (by omega) i hiW
  rw [hrot]
  exact (Cycle.coe_eq_coe.mpr ⟨l - 2, rfl⟩).symm

/-- Binary positive and negative witnesses for `Digraph.IsCircuit`, `Digraph.IsSimpleCycle`,
`Cycle.cyclicSubwords`, and `Digraph.cyclicDeBruijnCircuitEquivWord` on `Fin 2`. -/
theorem exists_fin_two_cyclicDeBruijn_witnesses :
    let v₀ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [0] rfl
    let v₁ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [1] rfl
    let C₁ : Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀, v₁]
    let C₂ : Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀, v₀, v₁, v₁]
    let C₃ : Cycle (DeBruijnVertex (Fin 2) 1) := ↑[v₀, v₀]
    (deBruijnDigraph (Fin 2) 1).IsSimpleCycle C₁ ∧
      (deBruijnDigraph (Fin 2) 1).IsCircuit C₂ ∧
      ¬ (deBruijnDigraph (Fin 2) 1).IsSimpleCycle C₂ ∧
      ¬ (deBruijnDigraph (Fin 2) 1).IsCircuit C₃ ∧
      (↑[(0 : Fin 2), 1] : Cycle (Fin 2)).cyclicSubwords 2 =
        ↑([DeBruijnVertex.mk ([0, 1] : List (Fin 2)) rfl,
          DeBruijnVertex.mk ([1, 0] : List (Fin 2)) rfl] : List (DeBruijnVertex (Fin 2) 2)) := by
  let v₀ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [0] rfl
  let v₁ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk [1] rfl
  have hadj : ∀ u v : DeBruijnVertex (Fin 2) 1, (deBruijnDigraph (Fin 2) 1).Adj u v := by
    intro u v
    rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (le_refl 1),
      List.drop_eq_nil_iff.mpr (by simp [u.length_val]), List.take_zero]
  refine ⟨⟨by simp, ?_, by rw [Cycle.nodup_coe_iff]; decide⟩, ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Cycle.chain_coe_cons]
    exact .cons_cons (hadj v₀ v₁) (.cons_cons (hadj v₁ v₀) (.singleton _))
  · rw [Cycle.chain_coe_cons]
    exact .cons_cons (hadj v₀ v₀) (.cons_cons (hadj v₀ v₁)
      (.cons_cons (hadj v₁ v₁) (.cons_cons (hadj v₁ v₀) (.singleton _))))
  · rw [Cycle.pairs_coe, Cycle.nodup_coe_iff]
    decide
  · intro h
    have hnd : ([v₀, v₀, v₁, v₁] : List _).Nodup := h.nodup
    simp at hnd
  · intro h
    have hnd := h.nodup_pairs
    rw [Cycle.pairs_coe, Cycle.nodup_coe_iff] at hnd
    simp [List.rotate] at hnd
  · rfl

end CircuitWordEquiv

end Digraph
