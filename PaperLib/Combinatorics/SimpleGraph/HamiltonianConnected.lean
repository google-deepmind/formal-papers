module

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Hamiltonian-Connected Graphs and Cycle Spectra

This module develops extensions of Hamiltonian-connectedness
(`SimpleGraph.IsHamiltonianConnected`, defined in
`PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs`) and the cycle spectrum
(`SimpleGraph.cycleSpectrum`) for simple graphs `SimpleGraph V` under standard Lean axioms:

1. **Monotonicity, Hamiltonicity, and degree bounds**: spanning-subgraph monotonicity of
   `IsHamiltonianConnected`, Hamiltonicity of finite Hamiltonian-connected graphs of order `1` or
   at least `3`, the minimum degree bound `3 ≤ G.degree x` and edge lower bound
   `3 * Fintype.card V ≤ 2 * G.edgeFinset.card` for Hamiltonian-connected graphs on at least `4`
   vertices, Hamiltonian-connectedness of complete graphs, and non-Hamiltonian-connectedness of
   `cycleGraph n` for `4 ≤ n`.
2. **Ore's theorem for Hamiltonian-connectedness**: if every pair of distinct non-adjacent vertices
   `x, y` in a finite graph `G` satisfies `Fintype.card V + 1 ≤ G.degree x + G.degree y`, then `G`
   is Hamiltonian-connected.
3. **Cycle spectrum evaluations**: definition, spanning-subgraph monotonicity, isomorphism
   invariance, bounds `3 ≤ ℓ ≤ Nat.card V`, characterization of Hamiltonicity at
   `Fintype.card V`, `(cycleGraph n).cycleSpectrum = {n}` for `3 ≤ n`, and
   `(⊤ : SimpleGraph V).cycleSpectrum = Set.Icc 3 (Fintype.card V)`.

## Main declarations

* `SimpleGraph.IsHamiltonianConnected.mono`,
  `SimpleGraph.IsHamiltonianConnected.isHamiltonian`,
  `SimpleGraph.IsHamiltonianConnected.three_le_degree`,
  `SimpleGraph.IsHamiltonianConnected.three_mul_card_le_two_mul_card_edgeFinset`,
  `SimpleGraph.isHamiltonianConnected_top`,
  `SimpleGraph.not_isHamiltonianConnected_cycleGraph_of_four_le`,
  `SimpleGraph.isHamiltonianConnected_of_ore`.
* `SimpleGraph.cycleSpectrum`, `SimpleGraph.cycleSpectrum_def`,
  `SimpleGraph.mem_cycleSpectrum_iff`, `SimpleGraph.cycleSpectrum_mono`,
  `SimpleGraph.Iso.cycleSpectrum_eq`, `SimpleGraph.three_le_of_mem_cycleSpectrum`,
  `SimpleGraph.le_natCard_of_mem_cycleSpectrum`, `SimpleGraph.le_card_of_mem_cycleSpectrum`,
  `SimpleGraph.card_mem_cycleSpectrum_iff_isHamiltonian`, `SimpleGraph.cycleSpectrum_cycleGraph`,
  `SimpleGraph.cycleSpectrum_top`.

## References

* Jan Goedgebeur, Jorik Jooken, Michiel Provoost, Carol T. Zamfirescu, *On a conjecture of
  Faudree and Schelp*, arXiv:2506.09667 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

section Defs

variable {V : Type*}

/-- The *cycle spectrum* of a simple graph `G` is the set of lengths `ℓ : ℕ` of simple cycles in
`G`. -/
def cycleSpectrum (G : SimpleGraph V) : Set ℕ :=
  {ℓ : ℕ | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = ℓ}

/-- Definitional expansion of `SimpleGraph.cycleSpectrum`. -/
theorem cycleSpectrum_def (G : SimpleGraph V) :
    G.cycleSpectrum = {ℓ : ℕ | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = ℓ} := by rfl

@[simp, grind =]
theorem mem_cycleSpectrum_iff {G : SimpleGraph V} {ℓ : ℕ} :
    ℓ ∈ G.cycleSpectrum ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = ℓ := by rfl

end Defs

section Basic

variable {V : Type*}

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsHamiltonianConnected`. -/
theorem IsHamiltonianConnected.mono {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : G.IsHamiltonianConnected) : H.IsHamiltonianConnected := by
  classical
  rw [isHamiltonianConnected_iff_walkIsHamiltonian] at hG ⊢
  intro u v huv
  obtain ⟨p, hp⟩ := hG u v huv
  exact ⟨p.mapLe hle, (Walk.isHamiltonian_mapLe hle).mpr hp⟩

/-- On any simple path `p : G.Walk u v` of length at least `2`, the undirected edge `s(v, u)`
joining its endpoints does not appear in `p.edges`. -/
private lemma end_start_notMem_edges_of_two_le_length {G : SimpleGraph V} :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → 2 ≤ p.length → s(v, u) ∉ p.edges
  | _, _, Walk.nil, _, hlen => by simp at hlen
  | _, _, Walk.cons _ Walk.nil, _, hlen => by simp at hlen
  | u, v, Walk.cons h1 (Walk.cons h2 r), hp, _ => by
    intro hmem
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | heq | hrest
    · rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hvw1, _⟩
      · exact hnd.1 (.inr (hvu ▸ Walk.end_mem_support r))
      · exact hnd.2.1 (hvw1 ▸ Walk.end_mem_support r)
    · rcases Sym2.eq_iff.mp heq with ⟨_, huw2⟩ | ⟨_, huw1⟩
      · exact hnd.1 (.inr (huw2 ▸ Walk.start_mem_support r))
      · exact hnd.1 (.inl huw1)
    · rw [Sym2.eq_swap] at hrest
      exact hnd.1 (.inr (Walk.fst_mem_support_of_mem_edges r hrest))

/-- Every finite Hamiltonian-connected graph of order `1` or at least `3` is Hamiltonian. -/
theorem IsHamiltonianConnected.isHamiltonian [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 1 ∨ 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  rcases hcard with h1 | h3
  · exact IsHamiltonian.of_card_eq_one h1
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    obtain ⟨p₀, _⟩ := isHamiltonianConnected_iff_walkIsHamiltonian.mp hG a b hab
    have hadj : G.Adj a p₀.snd := p₀.adj_snd (Walk.not_nil_of_ne hab)
    obtain ⟨p, hp⟩ := isHamiltonianConnected_iff_walkIsHamiltonian.mp hG a p₀.snd hadj.ne
    have hlen : p.length = Fintype.card V - 1 := hp.length_eq
    have hnotmem : s(p₀.snd, a) ∉ p.edges :=
      end_start_notMem_edges_of_two_le_length hp.isPath (by omega)
    have hcyc : (Walk.cons hadj.symm p).IsCycle :=
      (Walk.cons_isCycle_iff p hadj.symm).mpr ⟨hp.isPath, hnotmem⟩
    have hhc : (Walk.cons hadj.symm p).IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, by simp [hlen]; omega⟩
    exact hhc.isHamiltonian

/-- Helper constructing a simple path `G.Walk (f 0) (f (Fin.last m))` from an injective sequence
`f : Fin (m + 1) ↪ V` of consecutively adjacent vertices. -/
private def walkOfFinEmbedding {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) ↪ V)
      (_hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)),
      G.Walk (f 0) (f (Fin.last m))
  | 0, _, _ => Walk.nil
  | _ + 1, f, hadj =>
    Walk.cons (hadj 0)
      (walkOfFinEmbedding
        ⟨fun i ↦ f i.succ, fun _ _ h ↦ Fin.succ_injective _ (f.injective h)⟩
        (fun i ↦ by
          change G.Adj (f i.succ.castSucc) (f i.succ.succ)
          simpa only [Fin.succ_castSucc] using hadj i.succ))

private lemma support_walkOfFinEmbedding {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) ↪ V)
      (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFinEmbedding f hadj).support = List.ofFn f
  | 0, f, _ => by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  | m + 1, f, hadj => by
    rw [walkOfFinEmbedding]
    change f 0 :: (walkOfFinEmbedding _ _).support = List.ofFn f
    rw [support_walkOfFinEmbedding, List.ofFn_succ (f := f)]
    rfl

private lemma isPath_walkOfFinEmbedding {G : SimpleGraph V} {m : ℕ}
    (f : Fin (m + 1) ↪ V) (hadj : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) :
    (walkOfFinEmbedding f hadj).IsPath := by
  rw [Walk.isPath_def, support_walkOfFinEmbedding]
  exact List.nodup_ofFn.mpr f.injective

private lemma isHamiltonian_walkOfFinEquiv [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    (e : Fin (m + 1) ≃ V) (hadj : ∀ i : Fin m, G.Adj (e i.castSucc) (e i.succ)) :
    (walkOfFinEmbedding e.toEmbedding hadj).IsHamiltonian := by
  refine (isPath_walkOfFinEmbedding e.toEmbedding hadj).isHamiltonian_of_mem fun w ↦ ?_
  rw [support_walkOfFinEmbedding, List.mem_ofFn]
  exact ⟨e.symm w, e.apply_symm_apply w⟩

private lemma getVertEquiv_apply [DecidableEq V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsHamiltonian) (j : Fin p.support.length) :
    hp.getVertEquiv j = p.getVert j.val := rfl

/-- In a finite Hamiltonian-connected simple graph on at least `4` vertices, every vertex has
degree at least `3`. -/
theorem IsHamiltonianConnected.three_le_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsHamiltonianConnected) (hcard : 4 ≤ Fintype.card V) (x : V) :
    3 ≤ G.degree x := by
  classical
  have hcard_s : 3 ≤ (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
  obtain ⟨a, b, ha, hb, hab⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < (Finset.univ.erase x).card)
  have hax : a ≠ x := (Finset.mem_erase.mp ha).1
  have hbx : b ≠ x := (Finset.mem_erase.mp hb).1
  obtain ⟨p, hp⟩ := isHamiltonianConnected_iff_walkIsHamiltonian.mp hG a b hab
  let e₁ : Fin p.support.length ≃ V := hp.getVertEquiv
  let idx : Fin p.support.length := e₁.symm x
  have hidx_val : e₁ idx = x := e₁.apply_symm_apply x
  have h0_ne : idx.val ≠ 0 := by
    intro h0
    have : e₁ idx = a := by rw [getVertEquiv_apply, h0, Walk.getVert_zero]
    exact hax (this.symm.trans hidx_val)
  have hlast_ne : idx.val + 1 < p.support.length := by
    by_contra hge
    have hval : idx.val = p.length := by have := idx.isLt; have := p.length_support; omega
    have : e₁ idx = b := by rw [getVertEquiv_apply, hval, Walk.getVert_length]
    exact hbx (this.symm.trans hidx_val)
  let iPrev : Fin p.support.length := ⟨idx.val - 1, by omega⟩
  let iNext : Fin p.support.length := ⟨idx.val + 1, hlast_ne⟩
  have hadj_prev : G.Adj x (e₁ iPrev) := by
    have hlt : idx.val - 1 < p.length := by have := p.length_support; omega
    have h := p.adj_getVert_succ hlt
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [getVertEquiv_apply]
    exact (by rwa [← getVertEquiv_apply hp idx, hidx_val] at h :
      G.Adj (p.getVert (idx.val - 1)) x).symm
  have hadj_next : G.Adj x (e₁ iNext) := by
    have hlt : idx.val < p.length := by have := p.length_support; omega
    have h := p.adj_getVert_succ hlt
    rw [getVertEquiv_apply]
    rwa [← getVertEquiv_apply hp idx, hidx_val] at h
  have hprev_ne_next : e₁ iPrev ≠ e₁ iNext :=
    e₁.injective.ne (Fin.ne_of_lt (show iPrev.val < iNext.val by
      change idx.val - 1 < idx.val + 1; omega))
  by_contra hlt3
  have hpair_sub : ({e₁ iPrev, e₁ iNext} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hcard_pair : ({e₁ iPrev, e₁ iNext} : Finset V).card = 2 :=
    Finset.card_pair hprev_ne_next
  have hdeg2 : G.degree x = 2 := by
    have := Finset.card_le_card hpair_sub
    rw [hcard_pair, card_neighborFinset_eq_degree] at this
    omega
  have hN_eq : G.neighborFinset x = {e₁ iPrev, e₁ iNext} :=
    (Finset.eq_of_subset_of_card_le hpair_sub
      (by rw [card_neighborFinset_eq_degree, hdeg2, hcard_pair])).symm
  obtain ⟨q, hq⟩ :=
    isHamiltonianConnected_iff_walkIsHamiltonian.mp hG (e₁ iPrev) (e₁ iNext) hprev_ne_next
  let e₂ : Fin q.support.length ≃ V := hq.getVertEquiv
  let k : Fin q.support.length := e₂.symm x
  have hk_val : e₂ k = x := e₂.apply_symm_apply x
  have hk0 : k.val ≠ 0 := by
    intro h0
    have hx_eq : x = e₁ iPrev := by rw [← hk_val, getVertEquiv_apply, h0, Walk.getVert_zero]
    exact hadj_prev.ne hx_eq
  have hklast : k.val + 1 < q.support.length := by
    by_contra hge
    have hval : k.val = q.length := by have := k.isLt; have := q.length_support; omega
    have hx_eq : x = e₁ iNext := by rw [← hk_val, getVertEquiv_apply, hval, Walk.getVert_length]
    exact hadj_next.ne hx_eq
  let kPrev : Fin q.support.length := ⟨k.val - 1, by omega⟩
  let kNext : Fin q.support.length := ⟨k.val + 1, hklast⟩
  have hq_prev : G.Adj x (e₂ kPrev) := by
    have hlt : k.val - 1 < q.length := by have := q.length_support; omega
    have h := q.adj_getVert_succ hlt
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [getVertEquiv_apply]
    exact (by rwa [← getVertEquiv_apply hq k, hk_val] at h :
      G.Adj (q.getVert (k.val - 1)) x).symm
  have hq_next : G.Adj x (e₂ kNext) := by
    have hlt : k.val < q.length := by have := q.length_support; omega
    have h := q.adj_getVert_succ hlt
    rw [getVertEquiv_apply]
    rwa [← getVertEquiv_apply hq k, hk_val] at h
  have hkPrev_mem : e₂ kPrev ∈ ({e₁ iPrev, e₁ iNext} : Finset V) := by
    rw [← hN_eq, mem_neighborFinset]; exact hq_prev
  have hkNext_mem : e₂ kNext ∈ ({e₁ iPrev, e₁ iNext} : Finset V) := by
    rw [← hN_eq, mem_neighborFinset]; exact hq_next
  have he₂_zero : e₂ ⟨0, by omega⟩ = e₁ iPrev := by
    rw [getVertEquiv_apply]; exact Walk.getVert_zero q
  have he₂_last : e₂ ⟨q.length, by have := q.length_support; omega⟩ = e₁ iNext := by
    rw [getVertEquiv_apply]; exact Walk.getVert_length q
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkPrev_mem hkNext_mem
  have hkPrev_eq : k.val - 1 = 0 := by
    rcases hkPrev_mem with h | h
    · exact congrArg Fin.val (e₂.injective (h.trans he₂_zero.symm))
    · have := congrArg Fin.val (e₂.injective (h.trans he₂_last.symm))
      simp only [kPrev] at this; have := q.length_support; omega
  have hkNext_eq : k.val + 1 = q.length := by
    rcases hkNext_mem with h | h
    · have := congrArg Fin.val (e₂.injective (h.trans he₂_zero.symm))
      simp only [kNext] at this; omega
    · exact congrArg Fin.val (e₂.injective (h.trans he₂_last.symm))
  have hq_len : q.support.length = Fintype.card V := hq.length_support
  have := q.length_support
  omega

/-- Every finite Hamiltonian-connected graph on at least `4` vertices satisfies
`3 * Fintype.card V ≤ 2 * G.edgeFinset.card`. -/
theorem IsHamiltonianConnected.three_mul_card_le_two_mul_card_edgeFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsHamiltonianConnected)
    (hcard : 4 ≤ Fintype.card V) :
    3 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
  have hsum : ∑ v : V, 3 ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ hG.three_le_degree hcard v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- Every complete graph on a finite vertex type is Hamiltonian-connected. -/
theorem isHamiltonianConnected_top [Finite V] : (⊤ : SimpleGraph V).IsHamiltonianConnected := by
  classical
  cases nonempty_fintype V
  rw [isHamiltonianConnected_iff_walkIsHamiltonian]
  intro u v huv
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
  let e₀ : Fin (m + 2) ≃ V := (finCongr hm.symm).trans (Fintype.equivFin V).symm
  let τ₁ : Equiv.Perm V := Equiv.swap (e₀ 0) u
  let e₁ : Fin (m + 2) ≃ V := e₀.trans τ₁
  have he₁0 : e₁ 0 = u := by simp [e₁, τ₁]
  let τ₂ : Equiv.Perm V := Equiv.swap (e₁ (Fin.last (m + 1))) v
  let e₂ : Fin (m + 2) ≃ V := e₁.trans τ₂
  have he₂_last : e₂ (Fin.last (m + 1)) = v := by simp [e₂, τ₂]
  have he₂0 : e₂ 0 = u := by
    change τ₂ (e₁ 0) = u
    rw [he₁0]
    have hne : e₁ (Fin.last (m + 1)) ≠ u := by
      rw [← he₁0]
      exact e₁.injective.ne (by simp [Fin.ext_iff, Fin.last])
    exact Equiv.swap_apply_of_ne_of_ne hne.symm huv
  have hadj : ∀ i : Fin (m + 1), (⊤ : SimpleGraph V).Adj (e₂ i.castSucc) (e₂ i.succ) := fun i ↦ by
    rw [top_adj]
    exact e₂.injective.ne (by simp [Fin.ext_iff])
  exact ⟨(walkOfFinEmbedding e₂.toEmbedding hadj).copy he₂0 he₂_last,
    (isHamiltonian_walkOfFinEquiv e₂ hadj).copy he₂0 he₂_last⟩

/-- For `4 ≤ n`, the cycle graph `cycleGraph n` is not Hamiltonian-connected. -/
theorem not_isHamiltonianConnected_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ (cycleGraph n).IsHamiltonianConnected := by
  have : NeZero n := ⟨by omega⟩
  intro hhc
  let v₀ : Fin n := ⟨0, by omega⟩
  have hdeg := hhc.three_le_degree (by rw [Fintype.card_fin]; exact hn) v₀
  have hsub : (cycleGraph n).neighborFinset v₀ ⊆
      ({⟨1, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
    intro x hx
    rw [mem_neighborFinset] at hx
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hx with rfl | h0
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left; ext; simp [v₀, Nat.mod_eq_of_lt (by omega : 1 < n)]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; ext
      have hval := congrArg Fin.val h0
      have h1 : (1 : Fin n).val = 1 := by
        change 1 % n = 1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [v₀, Fin.add_def, h1] at hval
      have hxlt : x.val < n := x.isLt
      have hx1 : x.val + 1 = n := by
        by_contra hne
        have hmod := Nat.mod_eq_of_lt (by omega : x.val + 1 < n)
        omega
      change x.val = n - 1
      omega
  have hle := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree] at hle
  have hcard_le : ({⟨1, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  omega

end Basic

section Ore

variable {V : Type*}

/-- Reversal permutation on `Fin n` flipping the closed interval `[a, b]` (`a ≤ b < n`) and fixing
all indices outside `[a, b]`. -/
private def reverseIntervalPerm (n a b : ℕ) (hb : b < n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : a ≤ i.val ∧ i.val ≤ b then ⟨a + b - i.val, by omega⟩ else i
  invFun i :=
    if h : a ≤ i.val ∧ i.val ≤ b then ⟨a + b - i.val, by omega⟩ else i
  left_inv i := by
    ext
    dsimp only []
    split_ifs with h1 h2 <;> simp only at * <;> omega
  right_inv i := by
    ext
    dsimp only []
    split_ifs with h1 h2 <;> simp only at * <;> omega

private lemma reverseIntervalPerm_val_of_mem {n a b : ℕ} (hb : b < n) {i : Fin n}
    (ha : a ≤ i.val) (hib : i.val ≤ b) :
    (reverseIntervalPerm n a b hb i).val = a + b - i.val := by
  change (if h : a ≤ i.val ∧ i.val ≤ b then (⟨a + b - i.val, by omega⟩ : Fin n) else i).val = _
  split_ifs with hcond
  · rfl
  · exact (hcond ⟨ha, hib⟩).elim

private lemma reverseIntervalPerm_of_not_mem {n a b : ℕ} (hb : b < n) {i : Fin n}
    (h : i.val < a ∨ b < i.val) :
    reverseIntervalPerm n a b hb i = i := by
  change (if h : a ≤ i.val ∧ i.val ≤ b then (⟨a + b - i.val, by omega⟩ : Fin n) else i) = i
  split_ifs with hcond
  · omega
  · rfl

private lemma edges_in_left_of_notMem_edge {G : SimpleGraph V} {x y u v : V}
    (p : (G ⊔ edge x y).Walk u v) (hne : s(x, y) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | mk a b =>
    rw [mem_edgeSet, sup_adj, edge_adj] at hsup
    rcases hsup with hab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hab
    · exact (hne hep).elim
    · rw [Sym2.eq_swap] at hep; exact (hne hep).elim

private lemma exists_getVert_of_mem_edges {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v) {e : Sym2 V}, e ∈ p.edges →
      ∃ i < p.length, s(p.getVert i, p.getVert (i + 1)) = e
  | _, _, Walk.nil, _, h => by simp at h
  | _, _, Walk.cons hab rest, e, h => by
    simp only [Walk.edges_cons, List.mem_cons] at h
    rcases h with rfl | hrest
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, heq⟩ := exists_getVert_of_mem_edges rest hrest
      exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

/-- Given a vertex ordering `w : Fin (m + 2) ≃ V` whose consecutive edges all lie in `G` except
at one index `r` (`w r = x'`, `w (r + 1) = y'`), if `x'` and `y'` satisfy
`m + 3 ≤ G.degree x' + G.degree y'` and `¬ G.Adj x' y'`, then `G` admits a Hamiltonian walk from
`w 0` to `w (Fin.last (m + 1))`. -/
private lemma exists_isHamiltonian_of_single_gap [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ}
    (w : Fin (m + 2) ≃ V) (r : Fin (m + 1))
    (hnadj : ¬ G.Adj (w r.castSucc) (w r.succ))
    (hstep : ∀ i : Fin (m + 1), i ≠ r → G.Adj (w i.castSucc) (w i.succ))
    (hdeg : m + 3 ≤ G.degree (w r.castSucc) + G.degree (w r.succ)) :
    ∃ p : G.Walk (w 0) (w (Fin.last (m + 1))), p.IsHamiltonian := by
  by_cases hchord :
      ∃ k : Fin (m + 1), k ≠ r ∧ G.Adj (w r.castSucc) (w k.castSucc) ∧
        G.Adj (w r.succ) (w k.succ)
  · obtain ⟨k, hkr, hxk, hyk⟩ := hchord
    rcases Nat.lt_trichotomy k.val r.val with hlt | heq | hgt
    · -- Case `k < r`: reverse `[k + 1, r]`.
      have hr_lt : r.val < m + 2 := by omega
      let σ := reverseIntervalPerm (m + 2) (k.val + 1) r.val hr_lt
      let w' : Fin (m + 2) ≃ V := σ.trans w
      have hw'0 : w' 0 = w 0 :=
        congrArg w (reverseIntervalPerm_of_not_mem hr_lt (.inl (Nat.zero_lt_succ k.val)))
      have hw'_last : w' (Fin.last (m + 1)) = w (Fin.last (m + 1)) :=
        congrArg w (reverseIntervalPerm_of_not_mem hr_lt (.inr (by simp [Fin.last]; omega)))
      have hadj' : ∀ i : Fin (m + 1), G.Adj (w' i.castSucc) (w' i.succ) := fun i ↦ by
        change G.Adj (w (σ i.castSucc)) (w (σ i.succ))
        by_cases hi1 : i.val < k.val
        · rw [reverseIntervalPerm_of_not_mem hr_lt (.inl (by simp; omega)),
            reverseIntervalPerm_of_not_mem hr_lt (.inl (by simp; omega))]
          exact hstep i (by simp [Fin.ext_iff]; omega)
        · by_cases hi2 : i.val = k.val
          · have hs1 : σ i.castSucc = k.castSucc :=
              (reverseIntervalPerm_of_not_mem hr_lt (.inl (by simp; omega))).trans
                (Fin.ext (by simp [hi2]))
            have hs2 : σ i.succ = r.castSucc := Fin.ext <| by
              rw [reverseIntervalPerm_val_of_mem hr_lt (by simp; omega) (by simp; omega)]
              simp [hi2]
            rw [hs1, hs2]; exact hxk.symm
          · by_cases hi3 : i.val < r.val
            · let j : Fin (m + 1) := ⟨k.val + r.val - i.val, by have := r.isLt; omega⟩
              have hs1 : σ i.castSucc = j.succ := Fin.ext <| by
                rw [reverseIntervalPerm_val_of_mem hr_lt (by simp; omega) (by simp; omega)]
                simp [j]; omega
              have hs2 : σ i.succ = j.castSucc := Fin.ext <| by
                rw [reverseIntervalPerm_val_of_mem hr_lt (by simp; omega) (by simp; omega)]
                simp [j]; omega
              rw [hs1, hs2]
              exact (hstep j (by simp [j, Fin.ext_iff]; omega)).symm
            · by_cases hi4 : i.val = r.val
              · have hs1 : σ i.castSucc = k.succ := Fin.ext <| by
                  rw [reverseIntervalPerm_val_of_mem hr_lt (by simp; omega) (by simp; omega)]
                  simp [hi4]
                have hs2 : σ i.succ = r.succ :=
                  (reverseIntervalPerm_of_not_mem hr_lt (.inr (by simp; omega))).trans
                    (Fin.ext (by simp [hi4]))
                rw [hs1, hs2]; exact hyk.symm
              · rw [reverseIntervalPerm_of_not_mem hr_lt (.inr (by simp; omega)),
                  reverseIntervalPerm_of_not_mem hr_lt (.inr (by simp; omega))]
                exact hstep i (by simp [Fin.ext_iff]; omega)
      exact ⟨(walkOfFinEmbedding w'.toEmbedding hadj').copy hw'0 hw'_last,
        (isHamiltonian_walkOfFinEquiv w' hadj').copy hw'0 hw'_last⟩
    · exact (hkr (Fin.ext heq)).elim
    · -- Case `r < k`: `r.val + 1 < k.val`, reverse `[r + 1, k]`.
      have hgt2 : r.val + 1 < k.val := by
        by_contra hle
        have hkeq : k.castSucc = r.succ := by ext; simp; omega
        rw [hkeq] at hxk
        exact hnadj hxk
      have hk_lt : k.val < m + 2 := by have := k.isLt; omega
      let σ := reverseIntervalPerm (m + 2) (r.val + 1) k.val hk_lt
      let w' : Fin (m + 2) ≃ V := σ.trans w
      have hw'0 : w' 0 = w 0 :=
        congrArg w (reverseIntervalPerm_of_not_mem hk_lt (.inl (Nat.zero_lt_succ r.val)))
      have hw'_last : w' (Fin.last (m + 1)) = w (Fin.last (m + 1)) :=
        congrArg w (reverseIntervalPerm_of_not_mem hk_lt (.inr (by simp [Fin.last]; omega)))
      have hadj' : ∀ i : Fin (m + 1), G.Adj (w' i.castSucc) (w' i.succ) := fun i ↦ by
        change G.Adj (w (σ i.castSucc)) (w (σ i.succ))
        by_cases hi1 : i.val < r.val
        · rw [reverseIntervalPerm_of_not_mem hk_lt (.inl (by simp; omega)),
            reverseIntervalPerm_of_not_mem hk_lt (.inl (by simp; omega))]
          exact hstep i (by simp [Fin.ext_iff]; omega)
        · by_cases hi2 : i.val = r.val
          · have hs1 : σ i.castSucc = r.castSucc :=
              (reverseIntervalPerm_of_not_mem hk_lt (.inl (by simp; omega))).trans
                (Fin.ext (by simp [hi2]))
            have hs2 : σ i.succ = k.castSucc := Fin.ext <| by
              rw [reverseIntervalPerm_val_of_mem hk_lt (by simp; omega) (by simp; omega)]
              simp [hi2]
            rw [hs1, hs2]; exact hxk
          · by_cases hi3 : i.val < k.val
            · let j : Fin (m + 1) := ⟨r.val + k.val - i.val, by have := k.isLt; omega⟩
              have hs1 : σ i.castSucc = j.succ := Fin.ext <| by
                rw [reverseIntervalPerm_val_of_mem hk_lt (by simp; omega) (by simp; omega)]
                simp [j]; omega
              have hs2 : σ i.succ = j.castSucc := Fin.ext <| by
                rw [reverseIntervalPerm_val_of_mem hk_lt (by simp; omega) (by simp; omega)]
                simp [j]; omega
              rw [hs1, hs2]
              exact (hstep j (by simp [j, Fin.ext_iff]; omega)).symm
            · by_cases hi4 : i.val = k.val
              · have hs1 : σ i.castSucc = r.succ := Fin.ext <| by
                  rw [reverseIntervalPerm_val_of_mem hk_lt (by simp; omega) (by simp; omega)]
                  simp [hi4]
                have hs2 : σ i.succ = k.succ :=
                  (reverseIntervalPerm_of_not_mem hk_lt (.inr (by simp; omega))).trans
                    (Fin.ext (by simp [hi4]))
                rw [hs1, hs2]; exact hyk
              · rw [reverseIntervalPerm_of_not_mem hk_lt (.inr (by simp; omega)),
                  reverseIntervalPerm_of_not_mem hk_lt (.inr (by simp; omega))]
                exact hstep i (by simp [Fin.ext_iff]; omega)
      exact ⟨(walkOfFinEmbedding w'.toEmbedding hadj').copy hw'0 hw'_last,
        (isHamiltonian_walkOfFinEquiv w' hadj').copy hw'0 hw'_last⟩
  · -- Pigeonhole contradiction: `deg x' + deg y' ≤ m + 2 < m + 3`.
    exfalso
    push Not at hchord
    let Sx : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun k : Fin (m + 1) ↦ G.Adj (w r.castSucc) (w k.castSucc)
    let Sy : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun k : Fin (m + 1) ↦ G.Adj (w r.succ) (w k.succ)
    have hdisj : Disjoint Sx Sy := by
      rw [Finset.disjoint_left]
      intro k hkx hky
      simp only [Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and] at hkx hky
      have hkr : k ≠ r := by rintro rfl; exact hkx.ne rfl
      exact hchord k hkr hkx hky
    have hdeg_x : G.degree (w r.castSucc) ≤ Sx.card + 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset (w r.castSucc) ⊆
          insert (w (Fin.last (m + 1))) (Sx.image fun k ↦ w k.castSucc) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        have hz_eq : w (w.symm z) = z := w.apply_symm_apply z
        by_cases hlast : w.symm z = Fin.last (m + 1)
        · rw [← hz_eq, hlast]; exact Finset.mem_insert_self _ _
        · obtain ⟨k, hk_eq⟩ := Fin.exists_castSucc_eq.mpr hlast
          simp only [Finset.mem_insert, Finset.mem_image]
          right
          exact ⟨k, by simp [Sx, hk_eq, hz_eq, hz], by rw [hk_eq, hz_eq]⟩
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le (w (Fin.last (m + 1))) (Sx.image fun k ↦ w k.castSucc)
      have hinj : Function.Injective (fun k : Fin (m + 1) ↦ w k.castSucc) :=
        w.injective.comp (Fin.castSucc_injective _)
      rw [Finset.card_image_of_injective _ hinj] at hle2
      omega
    have hr_not_mem : r ∉ Sx ∪ Sy := by
      simp only [Finset.mem_union, Sx, Sy, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (h | h) <;> exact h.ne rfl
    have hcard_union_strict : Sx.card + Sy.card ≤ m := by
      have hsub_erase : Sx ∪ Sy ⊆ Finset.univ.erase r := fun k hk ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hr_not_mem (h ▸ hk), Finset.mem_univ k⟩
      have hle := Finset.card_le_card hsub_erase
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hdeg_y : G.degree (w r.succ) ≤ Sy.card + 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset (w r.succ) ⊆ insert (w 0) (Sy.image fun k ↦ w k.succ) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        have hz_eq : w (w.symm z) = z := w.apply_symm_apply z
        by_cases h0 : w.symm z = 0
        · rw [← hz_eq, h0]; exact Finset.mem_insert_self _ _
        · obtain ⟨k, hk_eq⟩ := Fin.exists_succ_eq.mpr h0
          simp only [Finset.mem_insert, Finset.mem_image]
          right
          exact ⟨k, by simp [Sy, hk_eq, hz_eq, hz], by rw [hk_eq, hz_eq]⟩
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le (w 0) (Sy.image fun k ↦ w k.succ)
      have hinj : Function.Injective (fun k : Fin (m + 1) ↦ w k.succ) :=
        w.injective.comp (Fin.succ_injective _)
      rw [Finset.card_image_of_injective _ hinj] at hle2
      omega
    omega

/-- Single-pair Bondy–Chvátal stability for Hamiltonian walks: if `x ≠ y` satisfy
`Fintype.card V + 1 ≤ G.degree x + G.degree y` and `G ⊔ edge x y` admits a Hamiltonian walk from
`u` to `v`, then `G` already admits a Hamiltonian walk from `u` to `v`. -/
private lemma exists_isHamiltonian_of_sup_edge [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x y u v : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (hdeg : Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (hsup : ∃ q : (G ⊔ edge x y).Walk u v, q.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨q, hq⟩ := hsup
  by_cases hmem : s(x, y) ∈ q.edges
  · have hcard_ge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
    have hq_supp : q.support.length = m + 2 := hq.length_support.trans hm
    let w : Fin (m + 2) ≃ V := (finCongr hq_supp.symm).trans hq.getVertEquiv
    have hw_get : ∀ i : Fin (m + 2), w i = q.getVert i.val := fun i ↦
      getVertEquiv_apply hq (finCongr hq_supp.symm i)
    have hw0 : w 0 = u := by rw [hw_get]; exact Walk.getVert_zero q
    have hw_last : w (Fin.last (m + 1)) = v := by
      rw [hw_get]
      have hlen : q.length = m + 1 := by have := q.length_support; omega
      simp [Fin.last, ← hlen, Walk.getVert_length]
    obtain ⟨i₀, hi₀, heq₀⟩ := exists_getVert_of_mem_edges q hmem
    have hlen : q.length = m + 1 := by have := q.length_support; omega
    let r : Fin (m + 1) := ⟨i₀, by omega⟩
    have hwr : s(w r.castSucc, w r.succ) = s(x, y) := by
      simpa only [hw_get, Fin.val_castSucc, Fin.val_succ] using heq₀
    have hstep : ∀ i : Fin (m + 1), i ≠ r → G.Adj (w i.castSucc) (w i.succ) := fun i hir ↦ by
      have hadj_sup : (G ⊔ edge x y).Adj (w i.castSucc) (w i.succ) := by
        rw [hw_get, hw_get]
        simp only [Fin.val_castSucc, Fin.val_succ]
        exact q.adj_getVert_succ (by have := i.isLt; omega)
      rw [sup_adj, edge_adj] at hadj_sup
      rcases hadj_sup with hadjG | ⟨hpair, _⟩
      · exact hadjG
      · exfalso
        have hsym : s(w i.castSucc, w i.succ) = s(w r.castSucc, w r.succ) := by
          rw [hwr]
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hir (Fin.castSucc_injective _ (w.injective h1))
        · have := congrArg Fin.val (w.injective h1)
          have := congrArg Fin.val (w.injective h2)
          simp only [Fin.val_castSucc, Fin.val_succ] at *
          omega
    have hnadj_r : ¬ G.Adj (w r.castSucc) (w r.succ) := by
      rcases Sym2.eq_iff.mp hwr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hnadj
      · rw [h1, h2]; exact fun h ↦ hnadj h.symm
    have hdeg_r : m + 3 ≤ G.degree (w r.castSucc) + G.degree (w r.succ) := by
      rcases Sym2.eq_iff.mp hwr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; omega)
    obtain ⟨p₀, hp₀⟩ := exists_isHamiltonian_of_single_gap w r hnadj_r hstep hdeg_r
    exact ⟨p₀.copy hw0 hw_last, hp₀.copy hw0 hw_last⟩
  · exact ⟨q.transfer G (edges_in_left_of_notMem_edge q hmem),
      (Walk.isHamiltonian_transfer _).mpr hq⟩

/-- **Ore's theorem for Hamiltonian-connectedness**: if every pair of distinct non-adjacent
vertices `x, y` in a finite simple graph `G` satisfies
`Fintype.card V + 1 ≤ G.degree x + G.degree y`, then `G` is Hamiltonian-connected. -/
theorem isHamiltonianConnected_of_ore [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hore : ∀ ⦃x y : V⦄, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y) :
    G.IsHamiltonianConnected := by
  classical
  rw [isHamiltonianConnected_iff_walkIsHamiltonian]
  intro u v huv
  let missing (H : SimpleGraph V) : Finset (Sym2 V) :=
    Finset.univ.filter fun e ↦ e ∈ (⊤ : SimpleGraph V).edgeSet ∧ e ∉ H.edgeSet
  suffices ∀ (k : ℕ) (H : SimpleGraph V),
      G ≤ H → (missing H).card = k → ∃ p : H.Walk u v, p.IsHamiltonian by
    exact this _ G le_rfl rfl
  intro k
  induction k with
  | zero =>
    intro H _ hcard0
    have htop : H = ⊤ := by
      ext a b
      simp only [top_adj]
      refine ⟨fun h ↦ h.ne, fun hab ↦ ?_⟩
      by_contra hnH
      have hmem : s(a, b) ∈ missing H := by
        simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSet, top_adj]
        exact ⟨hab, hnH⟩
      have hpos : 0 < (missing H).card := Finset.card_pos.mpr ⟨s(a, b), hmem⟩
      omega
    subst htop
    exact isHamiltonianConnected_iff_walkIsHamiltonian.mp isHamiltonianConnected_top u v huv
  | succ k ih =>
    intro H hGH hcard_succ
    have hpos : 0 < (missing H).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    induction e using Sym2.ind with
    | mk x y =>
      have he' := he
      simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, mem_edgeSet,
        top_adj] at he'
      obtain ⟨hxy, hnadjH⟩ := he'
      let H' : SimpleGraph V := H ⊔ edge x y
      have hGH' : G ≤ H' := hGH.trans le_sup_left
      have hsdiff_lt : (missing H').card = k := by
        have hsub : missing H' = (missing H).erase s(x, y) := by
          ext z
          induction z using Sym2.ind with
          | mk a b =>
            simp only [missing, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              mem_edgeSet, top_adj, H', sup_adj, edge_adj, ne_eq, Sym2.eq_iff]
            tauto
        rw [hsub, Finset.card_erase_of_mem he]
        omega
      have hsup : ∃ q : H'.Walk u v, q.IsHamiltonian := ih H' hGH' hsdiff_lt
      have hnadjG : ¬ G.Adj x y := fun h ↦ hnadjH (hGH h)
      have hdegH : Fintype.card V + 1 ≤ H.degree x + H.degree y := by
        have hx : G.degree x ≤ H.degree x := by
          convert SimpleGraph.degree_le_of_le (v := x) hGH
        have hy : G.degree y ≤ H.degree y := by
          convert SimpleGraph.degree_le_of_le (v := y) hGH
        have := hore hxy hnadjG
        omega
      exact exists_isHamiltonian_of_sup_edge hxy hnadjH hdegH hsup

end Ore

section CycleSpectrum

variable {V W : Type*}

/-- Spanning-subgraph monotonicity of `SimpleGraph.cycleSpectrum`. -/
theorem cycleSpectrum_mono {G H : SimpleGraph V} (hle : G ≤ H) :
    G.cycleSpectrum ⊆ H.cycleSpectrum := by
  rintro ℓ ⟨u, p, hp, rfl⟩
  exact ⟨u, p.mapLe hle, hp.map (f := Hom.ofLE hle) injective_id, p.length_map _⟩

/-- Graph isomorphisms preserve `SimpleGraph.cycleSpectrum`. -/
theorem Iso.cycleSpectrum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cycleSpectrum = H.cycleSpectrum := by
  ext ℓ
  simp only [mem_cycleSpectrum_iff]
  refine ⟨fun ⟨u, p, hp, hlen⟩ ↦
      ⟨e u, p.map e.toHom, hp.map e.injective, (p.length_map e.toHom).trans hlen⟩,
    fun ⟨u, p, hp, hlen⟩ ↦ ⟨e.symm u, p.map e.symm.toHom, hp.map e.symm.injective,
      (p.length_map e.symm.toHom).trans hlen⟩⟩

/-- Every length in `G.cycleSpectrum` is at least `3`. -/
theorem three_le_of_mem_cycleSpectrum {G : SimpleGraph V} {ℓ : ℕ} (hℓ : ℓ ∈ G.cycleSpectrum) :
    3 ≤ ℓ := by
  obtain ⟨_, p, hp, rfl⟩ := hℓ
  exact hp.three_le_length

/-- On a finite vertex type, every length in `G.cycleSpectrum` is at most `Fintype.card V`. -/
theorem le_card_of_mem_cycleSpectrum [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : ℓ ∈ G.cycleSpectrum) : ℓ ≤ Fintype.card V := by
  classical
  obtain ⟨_, p, hp, rfl⟩ := hℓ
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have hle := hnd.length_le_card
  simpa using hle

/-- On a `[Finite V]` vertex type, every length in `G.cycleSpectrum` is at most `Nat.card V`. -/
theorem le_natCard_of_mem_cycleSpectrum [Finite V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : ℓ ∈ G.cycleSpectrum) : ℓ ≤ Nat.card V := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact le_card_of_mem_cycleSpectrum hℓ

/-- For `3 ≤ Fintype.card V`, `Fintype.card V ∈ G.cycleSpectrum` iff `G` is Hamiltonian. -/
theorem card_mem_cycleSpectrum_iff_isHamiltonian [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) :
    Fintype.card V ∈ G.cycleSpectrum ↔ G.IsHamiltonian := by
  refine ⟨fun ⟨u, p, hp, hlen⟩ ↦ ?_, fun hG ↦ ?_⟩
  · have hhc : p.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hp, hlen⟩
    exact hhc.isHamiltonian
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u⟩ := hG.nonempty
    obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle u
    exact ⟨u, p, hp.isCycle, hp.length_eq⟩

/-- For `3 ≤ n`, the cycle spectrum of `cycleGraph n` is `{n}`. -/
theorem cycleSpectrum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).cycleSpectrum = {n} := by
  have : NeZero n := ⟨by omega⟩
  ext ℓ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hℓ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, p, hp, rfl⟩ := hℓ
    have hle : p.length ≤ n := by simpa using le_card_of_mem_cycleSpectrum ⟨u, p, hp, rfl⟩
    by_contra hne
    have hlt : p.length < n := by omega
    have htail_len : p.support.tail.length = p.length := by
      have hsupp := p.length_support
      cases h : p.support with
      | nil => simp [h] at hsupp
      | cons _ tl =>
        simp only [h, List.length_cons, List.tail_cons] at hsupp ⊢
        omega
    have hcard_lt : p.support.tail.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
      have h1 := List.toFinset_card_le p.support.tail
      rw [htail_len] at h1
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hw_not_supp : w ∉ p.support := by
      rw [List.mem_toFinset] at hw_not
      cases p with
      | nil => exact (Walk.not_isCycle_nil hp).elim
      | cons h q =>
        intro hmem
        simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hw_not hmem
        rcases hmem with rfl | hq
        · exact hw_not (Walk.end_mem_support q)
        · exact hw_not hq
    have hconn : (cycleGraph n).Connected := (isHamiltonian_cycleGraph hn).connected
    obtain ⟨r⟩ := hconn u w
    have hex_step : ∃ x y : Fin n, x ∈ p.support ∧ y ∉ p.support ∧ (cycleGraph n).Adj x y := by
      suffices ∀ {u₀ v₀ : Fin n}, (cycleGraph n).Walk u₀ v₀ → u₀ ∈ p.support → v₀ ∉ p.support →
          ∃ x y : Fin n, x ∈ p.support ∧ y ∉ p.support ∧ (cycleGraph n).Adj x y from
        this r (Walk.start_mem_support p) hw_not_supp
      intro u₀ v₀ r₀ hu_in hv_out
      induction r₀ with
      | nil => exact (hv_out hu_in).elim
      | @cons a b _ hab rest ih =>
        by_cases hb : b ∈ p.support
        · exact ih hb hv_out
        · exact ⟨a, b, hu_in, hb, hab⟩
    obtain ⟨x, y, hx_in, hy_out, hxy⟩ := hex_step
    have hp' : (p.rotate x hx_in).IsCycle := hp.rotate hx_in
    generalize hrot : p.rotate x hx_in = p' at hp'
    cases p' with
    | nil => exact (Walk.not_isCycle_nil hp').elim
    | @cons _ b₁ _ h1 q =>
      obtain ⟨_, hnot_edge⟩ := (Walk.cons_isCycle_iff q h1).mp hp'
      have h1_in : b₁ ∈ p.support := by
        refine (p.mem_support_rotate_iff x hx_in).mp ?_
        rw [hrot]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
      generalize hqrev : q.reverse = qrev
      cases qrev with
      | nil =>
        have heq := congrArg Walk.length hqrev
        simp only [Walk.length_reverse, Walk.length_nil] at heq
        have h3 := hp'.three_le_length
        simp [heq] at h3
      | @cons _ b₂ _ h2 rest =>
        have h2_in : b₂ ∈ p.support := by
          refine (p.mem_support_rotate_iff x hx_in).mp ?_
          rw [hrot]
          apply List.mem_cons_of_mem
          rw [← List.mem_reverse, ← Walk.support_reverse, hqrev]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support rest)
        have hb1_ne_b2 : b₁ ≠ b₂ := by
          rintro rfl
          apply hnot_edge
          have hmem_rev : s(x, b₁) ∈ (Walk.cons h2 rest).edges := List.mem_cons_self
          rw [← hqrev, Walk.edges_reverse, List.mem_reverse] at hmem_rev
          exact hmem_rev
        rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj h1 h2 hxy with h | h | h
        · exact hb1_ne_b2 h
        · exact hy_out (h ▸ h2_in)
        · exact hy_out (h.symm ▸ h1_in)
  · subst h
    have hcard_n : 3 ≤ Fintype.card (Fin ℓ) := by rw [Fintype.card_fin]; exact hn
    simpa only [Fintype.card_fin] using
      (card_mem_cycleSpectrum_iff_isHamiltonian (G := cycleGraph ℓ) hcard_n).mpr
        (isHamiltonian_cycleGraph hn)

/-- The cycle spectrum of a finite complete graph `⊤ : SimpleGraph V` is
`Set.Icc 3 (Fintype.card V)`. -/
theorem cycleSpectrum_top [Fintype V] :
    (⊤ : SimpleGraph V).cycleSpectrum = Set.Icc 3 (Fintype.card V) := by
  classical
  ext ℓ
  simp only [Set.mem_Icc]
  refine ⟨fun hℓ ↦ ⟨three_le_of_mem_cycleSpectrum hℓ, le_card_of_mem_cycleSpectrum hℓ⟩,
    fun ⟨h3, hle⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin (m + 3) ↪ V :=
    (Fin.castLEEmb hle).trans eV.toEmbedding
  have hadj : ∀ i : Fin (m + 2), (⊤ : SimpleGraph V).Adj (f i.castSucc) (f i.succ) := fun i ↦ by
    rw [top_adj]
    exact f.injective.ne (by simp [Fin.ext_iff])
  let p := walkOfFinEmbedding f hadj
  have hp_path : p.IsPath := isPath_walkOfFinEmbedding f hadj
  have hlen : p.length = m + 2 := by
    have hp_supp := congrArg List.length (support_walkOfFinEmbedding f hadj)
    rw [Walk.length_support, List.length_ofFn] at hp_supp
    change (walkOfFinEmbedding f hadj).length = m + 2
    omega
  have hclose : (⊤ : SimpleGraph V).Adj (f (Fin.last (m + 2))) (f 0) := by
    rw [top_adj]
    exact f.injective.ne (by simp [Fin.ext_iff, Fin.last])
  have hnotmem : s(f (Fin.last (m + 2)), f 0) ∉ p.edges :=
    end_start_notMem_edges_of_two_le_length hp_path (by omega)
  let c : (⊤ : SimpleGraph V).Walk (f (Fin.last (m + 2))) (f (Fin.last (m + 2))) :=
    Walk.cons hclose p
  have hc : c.IsCycle := (Walk.cons_isCycle_iff p hclose).mpr ⟨hp_path, hnotmem⟩
  have hclen : c.length = m + 3 := by
    change p.length + 1 = m + 3
    omega
  exact ⟨f (Fin.last (m + 2)), c, hc, hclen⟩

end CycleSpectrum

end SimpleGraph
