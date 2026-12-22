module

public import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.ZigZagOrbit

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Decomposition of 4-Regular Odd Circulants

Every connected 4-regular circulant graph of odd order decomposes into two Hamiltonian cycles via an
explicit `C_4`-staircase swap on a twisted torus `T(g, L, c)`. Consequently, the consecutive-step
odd circulant `Cay(ZMod m, {1, ..., R})` admits a Hamiltonian cycle decomposition for `2 * R < m`.

## Main definitions

* `PaperLib.SimpleGraph.twistedTorus`: the twisted torus graph `T(g, L, c)` on `Fin g × ZMod L`.

## Main results

* `PaperLib.SimpleGraph.twistedTorus_staircase_decomp`: Hamiltonian cycle decomposition of
  `twistedTorus g L (c : ZMod L)` via the `C_4`-staircase box construction.
* `PaperLib.SimpleGraph.circulant_pair_hasHDecomposition`: Hamiltonian cycle decomposition of
  `circulantGraph m {a, b}` for odd `m`, `1 ≤ a < b`, `2 * b < m`, and `gcd(a, b, m) = 1`.
* `PaperLib.SimpleGraph.circulant_prefix_hasHDecomposition`: Hamiltonian cycle decomposition of
  `circulantGraph m (Set.Icc 1 R)` for odd `m ≥ 3` and `2 * R < m`.

## References

* J.-C. Bermond, O. Favaron, and M. Maheo, *Hamiltonian decomposition of Cayley graphs of degree
  4*, J. Combin. Theory Ser. B **46** (1989), no. 2, 142–153.
* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- The twisted torus graph `T(g, L, c)` on `Fin g × ZMod L`: horizontal `L`-cycles
`(i, j) - (i, j + 1)`, vertical strands `(i, j) - (i + 1, j)` (`i < g - 1`), and twisted wrap edges
`(g - 1, j) - (0, j + c)`. -/
def twistedTorus (g L : ℕ) (c : ZMod L) : SimpleGraph (Fin g × ZMod L) where
  Adj u v := u ≠ v ∧ ((u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨
    (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨ (v.1.val + 1 = u.1.val ∧ u.2 = v.2) ∨
    (u.1.val + 1 = g ∧ v.1.val = 0 ∧ v.2 = u.2 + c) ∨
    (v.1.val + 1 = g ∧ u.1.val = 0 ∧ u.2 = v.2 + c))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2.symm⟩))
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `twistedTorus g L c`. -/
theorem twistedTorus_adj {g L : ℕ} {c : ZMod L} {u v : Fin g × ZMod L} :
    (twistedTorus g L c).Adj u v ↔ u ≠ v ∧ ((u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨
      (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨ (v.1.val + 1 = u.1.val ∧ u.2 = v.2) ∨
      (u.1.val + 1 = g ∧ v.1.val = 0 ∧ v.2 = u.2 + c) ∨
      (v.1.val + 1 = g ∧ u.1.val = 0 ∧ u.2 = v.2 + c)) := Iff.rfl

/-! ### Cycle-List and Two-Cycle Decomposition Infrastructure -/

private lemma nodup_of_length_eq_card_of_mem {V : Type*} [Fintype V] {l : List V}
    (hlen : l.length = Fintype.card V) (hmem : ∀ v : V, v ∈ l) : l.Nodup := by
  classical
  have h1 : Fintype.card V ≤ l.toFinset.card := by
    simpa [Finset.card_univ] using Finset.card_le_card
      (fun v (_ : v ∈ (Finset.univ : Finset V)) ↦ List.mem_toFinset.2 (hmem v))
  have h2 := List.toFinset_card_le l
  rw [← (List.dedup_sublist l).eq_of_length (by rw [← List.card_toFinset]; omega)]
  exact List.nodup_dedup l

private lemma embedding_of_cycleList {V : Type*} {G : SimpleGraph V} {M : ℕ} (hM : 3 ≤ M)
    (l : List V) (hlen : l.length = M) (hnodup : l.Nodup) (hchain : l.IsChain G.Adj)
    (hwrap : G.Adj (l[M - 1]'(by omega)) (l[0]'(by omega))) :
    ∃ φ : ZMod M ↪ V, ∀ r : ZMod M, G.Adj (φ r) (φ (r + 1)) := by
  have : NeZero M := ⟨by omega⟩; have : Fact (1 < M) := ⟨by omega⟩
  refine ⟨⟨fun r ↦ l[r.val]'(by have := r.val_lt; omega), fun r s hrs ↦
    ZMod.val_injective M ((List.Nodup.getElem_inj_iff hnodup).1 hrs)⟩, fun r ↦ ?_⟩
  have hr : r.val < M := r.val_lt
  change G.Adj (l[r.val]'(by omega)) (l[(r + 1).val]'(by have := (r + 1).val_lt; omega))
  by_cases hlt : r.val + 1 < M
  · simpa only [show (r + 1).val = r.val + 1 by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt]] using
      List.isChain_iff_getElem.1 hchain r.val (by omega)
  · simpa only [show r.val = M - 1 by omega, show (r + 1).val = 0 by
      rw [ZMod.val_add, ZMod.val_one, show r.val + 1 = M by omega, Nat.mod_self]] using hwrap

private lemma hasHDecomposition_of_two_disjoint_cycles {V : Type*} [Fintype V]
    {G C₁ C₂ : SimpleGraph V} {M : ℕ} (hcard : Fintype.card V = M) (hM : 3 ≤ M)
    (hdeg4 : ∀ u : V, ∃ w₁ w₂ w₃ w₄ : V, ∀ v, G.Adj u v → v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄)
    (hC₁ : C₁ ≤ G) (hC₂ : C₂ ≤ G) (hdisj : Disjoint C₁ C₂)
    (φ₁ : ZMod M ↪ V) (hφ₁ : ∀ r : ZMod M, C₁.Adj (φ₁ r) (φ₁ (r + 1)))
    (φ₂ : ZMod M ↪ V) (hφ₂ : ∀ r : ZMod M, C₂.Adj (φ₂ r) (φ₂ (r + 1))) :
    G.HasHDecomposition (cycleGraph M) := by
  classical
  have : NeZero M := ⟨by omega⟩
  have hbij₁ := (Fintype.bijective_iff_injective_and_card φ₁).2
    ⟨φ₁.injective, by rw [ZMod.card, hcard]⟩
  have hbij₂ := (Fintype.bijective_iff_injective_and_card φ₂).2
    ⟨φ₂.injective, by rw [ZMod.card, hcard]⟩
  have h2ne0 : (2 : ZMod M) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 M).1 (by simpa using h0)); omega
  have hdisj_e : ∀ r s, s(φ₁ r, φ₁ (r + 1)) ≠ s(φ₂ s, φ₂ (s + 1)) := fun r s heq ↦ by
    rcases Sym2.eq_iff.1 heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact (disjoint_iff_inf_le.1 hdisj) ⟨e1 ▸ e2 ▸ hφ₁ r, hφ₂ s⟩
    · exact (disjoint_iff_inf_le.1 hdisj) ⟨e1 ▸ e2 ▸ (hφ₁ r).symm, hφ₂ s⟩
  refine hasHDecomposition_cycleGraph_of_embeddings (ι := Bool) hM (fun b ↦ if b then φ₁ else φ₂)
    (fun b r ↦ by cases b <;> [exact hC₂ (hφ₂ r); exact hC₁ (hφ₁ r)])
    (fun b₁ b₂ hne r s heq ↦ by
      cases b₁ <;> cases b₂ <;> first | exact hne rfl |
        exact hdisj_e s r (by simpa using heq.symm) | exact hdisj_e r s (by simpa using heq))
    (fun u v huv ↦ ?_)
  obtain ⟨r₁, hr₁⟩ := hbij₁.2 u; obtain ⟨r₂, hr₂⟩ := hbij₂.2 u
  let x₁ := φ₁ (r₁ - 1); let y₁ := φ₁ (r₁ + 1); let x₂ := φ₂ (r₂ - 1); let y₂ := φ₂ (r₂ + 1)
  have hx₁ : C₁.Adj u x₁ := by rw [← hr₁]; simpa [x₁, sub_add_cancel] using (hφ₁ (r₁ - 1)).symm
  have hy₁ : C₁.Adj u y₁ := hr₁ ▸ hφ₁ r₁
  have hx₂ : C₂.Adj u x₂ := by rw [← hr₂]; simpa [x₂, sub_add_cancel] using (hφ₂ (r₂ - 1)).symm
  have hy₂ : C₂.Adj u y₂ := hr₂ ▸ hφ₂ r₂
  have hxy₁ : x₁ ≠ y₁ := fun h ↦ h2ne0 (by have := φ₁.injective h; linear_combination -this)
  have hxy₂ : x₂ ≠ y₂ := fun h ↦ h2ne0 (by have := φ₂.injective h; linear_combination -this)
  have h12 : ∀ a b, C₁.Adj u a → C₂.Adj u b → a ≠ b := fun a b ha hb hab ↦
    (disjoint_iff_inf_le.1 hdisj) ⟨ha, hab ▸ hb⟩
  obtain ⟨w₁, w₂, w₃, w₄, hw⟩ := hdeg4 u
  let S : Finset V := {x₁, y₁, x₂, y₂}; let W : Finset V := {w₁, w₂, w₃, w₄}
  have hSW : S ⊆ W := fun z hz ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    have hGz : G.Adj u z := by rcases hz with rfl | rfl | rfl | rfl <;>
      first | exact hC₁ hx₁ | exact hC₁ hy₁ | exact hC₂ hx₂ | exact hC₂ hy₂
    simpa [W] using hw z hGz
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hxy₂]
    · simp [h12 y₁ x₂ hy₁ hx₂, h12 y₁ y₂ hy₁ hy₂]
    · simp [hxy₁, h12 x₁ x₂ hx₁ hx₂, h12 x₁ y₂ hx₁ hy₂]
  have hWcard : W.card ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1) 1
  have hvS : v ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hSW (by omega)]; simpa [W] using hw v huv
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hvS
  rcases hvS with rfl | rfl | rfl | rfl
  · exact ⟨true, r₁ - 1, by simp [x₁, ← hr₁, Sym2.eq_swap]⟩
  · exact ⟨true, r₁, by simp [y₁, ← hr₁]⟩
  · exact ⟨false, r₂ - 1, by simp [x₂, ← hr₂, Sym2.eq_swap]⟩
  · exact ⟨false, r₂, by simp [y₂, ← hr₂]⟩

private structure IsBridge {V : Type*} (G : SimpleGraph V) (x y : V) (l : List V) : Prop where
  isChain : l.IsChain G.Adj
  empty_adj : l = [] → G.Adj x y
  nonempty_adj : ∀ h : l ≠ [], G.Adj x (l.head h) ∧ G.Adj (l.getLast h) y

private lemma IsBridge.reverse {V : Type*} {G : SimpleGraph V} {x y : V} {l : List V}
    (hb : IsBridge G x y l) : IsBridge G y x l.reverse where
  isChain := List.isChain_reverse.2 (hb.isChain.imp fun _ _ h ↦ h.symm)
  empty_adj := fun h ↦ (hb.empty_adj (List.reverse_eq_nil_iff.1 h)).symm
  nonempty_adj := fun h ↦ let ⟨h1, h2⟩ := hb.nonempty_adj (fun h0 ↦ h (by simp [h0]))
    ⟨by simpa [List.head_reverse] using h2.symm, by simpa [List.getLast_reverse] using h1.symm⟩

private lemma head_eq_of_eq {α : Type*} {a b : List α} (h : a = b) (ha : a ≠ []) (hb : b ≠ []) :
    a.head ha = b.head hb := by subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {a b : List α} (h : a = b) (ha : a ≠ []) (hb : b ≠ []) :
    a.getLast ha = b.getLast hb := by subst h; rfl

private lemma isChain_append_of_adj {V : Type*} {R : V → V → Prop} {a b : List V}
    (ha : a ≠ []) (hb : b ≠ []) (hca : a.IsChain R) (hcb : b.IsChain R)
    (hadj : R (a.getLast ha) (b.head hb)) : (a ++ b).IsChain R :=
  hca.append hcb (fun _ hx _ hy ↦ by
    rw [List.getLast?_eq_some_getLast ha, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hb, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]; exact hadj)

private lemma embedding_of_blocks {V : Type*} [Fintype V] {G : SimpleGraph V} {k M : ℕ}
    (hk : 1 ≤ k) (hM : 3 ≤ M) (hcard : Fintype.card V = M)
    (strand conn : Fin k → List V) (start mid : Fin k → V)
    (hne : ∀ u : Fin k, strand u ≠ []) (hchain : ∀ u : Fin k, (strand u).IsChain G.Adj)
    (hstart : ∀ u : Fin k, (strand u).head (hne u) = start u)
    (hmid : ∀ u : Fin k, (strand u).getLast (hne u) = mid u)
    (hbr : ∀ u : Fin k, IsBridge G (mid u) (start ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (conn u))
    (hlen : ∑ u : Fin k, ((strand u).length + (conn u).length) = M)
    (hmem : ∀ v : V, ∃ u : Fin k, v ∈ strand u ∨ v ∈ conn u) :
    ∃ φ : ZMod M ↪ V, ∀ r : ZMod M, G.Adj (φ r) (φ (r + 1)) := by
  let B : Fin k → List V := fun u ↦ strand u ++ conn u
  have hB : ∀ u : Fin k, ∃ hB : B u ≠ [], (B u).IsChain G.Adj ∧ (B u).head hB = start u ∧
      G.Adj ((B u).getLast hB) (start ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := fun u ↦ by
    have hneB : B u ≠ [] := by simp [B, hne u]
    refine ⟨hneB, ?_, by rw [List.head_append_of_ne_nil (hne u), hstart u], ?_⟩
    · by_cases hc : conn u = []
      · simpa [B, hc] using hchain u
      · exact isChain_append_of_adj (hne u) hc (hchain u) (hbr u).isChain
          (hmid u ▸ ((hbr u).nonempty_adj hc).1)
    · by_cases hc : conn u = []
      · simp only [B, hc, List.append_nil, hmid u]; exact (hbr u).empty_adj hc
      · rw [List.getLast_append_of_ne_nil hneB hc]; exact ((hbr u).nonempty_adj hc).2
  let bk : ℕ → List V := fun i ↦ B ⟨i % k, Nat.mod_lt _ (by omega)⟩
  have hP : ∀ m, 1 ≤ m → m ≤ k → let P := (List.range m).flatMap bk
      ∃ hP : P ≠ [], P.IsChain G.Adj ∧ P.head hP = start ⟨0, by omega⟩ ∧
        G.Adj (P.getLast hP) (start ⟨m % k, Nat.mod_lt _ (by omega)⟩) := fun m ↦ by
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hm; rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · obtain ⟨h0ne, h0ch, h0hd, h0lt⟩ := hB ⟨0, by omega⟩
        have heq : (List.range 1).flatMap bk = B ⟨0, by omega⟩ := by
          simp [List.range_one, bk, Nat.zero_mod]
        exact ⟨heq ▸ h0ne, heq ▸ h0ch, (head_eq_of_eq heq _ h0ne).trans h0hd,
          (getLast_eq_of_eq heq _ h0ne).symm ▸ h0lt⟩
      · obtain ⟨hPne, hPch, hPhd, hPlt⟩ := ih hmpos (by omega)
        let um : Fin k := ⟨m, by omega⟩; obtain ⟨hBne, hBch, hBhd, hBlt⟩ := hB um
        have hmod : (⟨m % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = um :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have heq : (List.range (m + 1)).flatMap bk = (List.range m).flatMap bk ++ B um := by
          simp [List.range_succ, List.flatMap_append, bk, hmod]
        have hne' : (List.range m).flatMap bk ++ B um ≠ [] := by simp [hBne]
        exact ⟨heq ▸ hne', heq ▸ isChain_append_of_adj hPne hBne hPch hBch
          (by rw [hBhd, ← hmod]; exact hPlt),
          (head_eq_of_eq heq _ hne').trans (by rw [List.head_append_of_ne_nil hPne, hPhd]),
          (getLast_eq_of_eq heq _ hne').symm ▸
            (by rw [List.getLast_append_of_ne_nil hne' hBne]; exact hBlt)⟩
  obtain ⟨hLne, hLch, hLhd, hLlt⟩ := hP k hk le_rfl; let L := (List.range k).flatMap bk
  have hLfin : L = (List.finRange k).flatMap B := by
    dsimp only [L]; rw [List.flatMap, List.flatMap]; congr 1
    refine List.ext_getElem (by simp) fun i _ h2 ↦ ?_
    have hi : i < k := by simpa using h2
    simp [bk, show (⟨i % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i, hi⟩ from
      Fin.ext (Nat.mod_eq_of_lt hi)]
  have hLlen : L.length = M := by
    simpa only [hLfin, B, List.length_flatMap, List.length_append, ← Fin.sum_univ_def] using hlen
  refine embedding_of_cycleList hM L hLlen
    (nodup_of_length_eq_card_of_mem (hLlen.trans hcard.symm) fun v ↦ by
      simpa only [hLfin, B, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append]
        using hmem v) hLch ?_
  rw [(List.head_eq_getElem_zero hLne).symm,
    show L[M - 1]'(by omega) = L.getLast hLne by rw [List.getLast_eq_getElem]; congr 1; omega, hLhd]
  simpa only [show (⟨k % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ from
    Fin.ext (Nat.mod_self k)] using hLlt

/-! ### Staircase Swap Subgraphs `C₁` and `C₂` -/

private def swapCol (h i : ℕ) : ℕ :=
  if i ≤ h - 2 then i else if Even (i - (h - 1)) then h - 3 else h - 2

private lemma swapCol_lt {h : ℕ} (hh : 3 ≤ h) (i : ℕ) : swapCol h i < h - 1 := by
  unfold swapCol; split_ifs <;> omega

private lemma swapCol_ne_succ {h : ℕ} (hh : 3 ≤ h) (i : ℕ) : swapCol h i ≠ swapCol h (i + 1) := by
  unfold swapCol; split_ifs <;> try omega
  all_goals simp only [Nat.even_iff] at *; omega

private lemma swapCol_last {g h : ℕ} (hh : 3 ≤ h) (hodd_g : Odd g) (hodd_h : Odd h) (hg : h ≤ g) :
    swapCol h (g - 2) = h - 2 := by
  unfold swapCol; split_ifs with h1 h2 <;> try omega
  rcases hodd_g with ⟨a, rfl⟩; rcases hodd_h with ⟨b, rfl⟩; rw [Nat.even_iff] at h2; omega

private def isHorizSwap (g L h : ℕ) (u v : Fin g × ZMod L) : Prop :=
  u.1 = v.1 ∧ ((u.1.val + 1 < g ∧ s(u.2, v.2) = s((swapCol h u.1.val : ZMod L),
      (swapCol h u.1.val : ZMod L) + 1)) ∨ (0 < u.1.val ∧ s(u.2, v.2) =
      s((swapCol h (u.1.val - 1) : ZMod L), (swapCol h (u.1.val - 1) : ZMod L) + 1)))

private def isVertSwap (g L h : ℕ) (u v : Fin g × ZMod L) : Prop :=
  u.2 = v.2 ∧ ((u.1.val + 1 = v.1.val ∧ (u.2 = (swapCol h u.1.val : ZMod L) ∨
      u.2 = (swapCol h u.1.val : ZMod L) + 1)) ∨ (v.1.val + 1 = u.1.val ∧
      (u.2 = (swapCol h v.1.val : ZMod L) ∨ u.2 = (swapCol h v.1.val : ZMod L) + 1)))

private lemma isHorizSwap_symm {g L h : ℕ} {u v : Fin g × ZMod L}
    (hs : isHorizSwap g L h u v) : isHorizSwap g L h v u := ⟨hs.1.symm, hs.2.imp
  (fun ⟨h1, e⟩ ↦ ⟨hs.1 ▸ h1, by rw [Sym2.eq_swap, ← hs.1]; exact e⟩)
  (fun ⟨h1, e⟩ ↦ ⟨hs.1 ▸ h1, by rw [Sym2.eq_swap, ← hs.1]; exact e⟩)⟩

private lemma isVertSwap_symm {g L h : ℕ} {u v : Fin g × ZMod L}
    (hs : isVertSwap g L h u v) : isVertSwap g L h v u := ⟨hs.1.symm, hs.2.elim
  (fun ⟨h1, hc⟩ ↦ Or.inr ⟨h1, hs.1 ▸ hc⟩) (fun ⟨h1, hc⟩ ↦ Or.inl ⟨h1, hs.1 ▸ hc⟩)⟩

private def staircaseC1 (g L h : ℕ) : SimpleGraph (Fin g × ZMod L) where
  Adj u v := u ≠ v ∧ (((u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∧ ¬ isHorizSwap g L h u v) ∨
    isVertSwap g L h u v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim
    (fun ⟨⟨h1, h2⟩, hns⟩ ↦ Or.inl ⟨⟨h1.symm, h2.symm⟩, fun hs ↦ hns (isHorizSwap_symm hs)⟩)
    (fun hv ↦ Or.inr (isVertSwap_symm hv))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def staircaseC2 (g L h : ℕ) (c : ZMod L) : SimpleGraph (Fin g × ZMod L) where
  Adj u v := u ≠ v ∧ (isHorizSwap g L h u v ∨
    ((u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) ∧ ¬ isVertSwap g L h u v) ∨
    ((u.1.val + 1 = g ∧ v.1.val = 0 ∧ v.2 = u.2 + c) ∨
     (v.1.val + 1 = g ∧ u.1.val = 0 ∧ u.2 = v.2 + c)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with hs | ⟨⟨h2, hv⟩, hns⟩ | hw
    · exact Or.inl (isHorizSwap_symm hs)
    · exact Or.inr (Or.inl ⟨⟨h2.symm, hv.symm⟩, fun hvs ↦ hns (isVertSwap_symm hvs)⟩)
    · exact Or.inr (Or.inr hw.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma staircaseC1_le {g L h : ℕ} {c : ZMod L} :
    staircaseC1 g L h ≤ twistedTorus g L c := fun _ _ ⟨hne, h⟩ ↦ ⟨hne, h.elim
  (fun ⟨hH, _⟩ ↦ Or.inl hH)
  (fun ⟨h2, hv⟩ ↦ hv.elim (fun ⟨h1, _⟩ ↦ Or.inr (Or.inl ⟨h1, h2⟩))
    (fun ⟨h1, _⟩ ↦ Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))⟩

private lemma staircaseC2_le {g L h : ℕ} {c : ZMod L} :
    staircaseC2 g L h c ≤ twistedTorus g L c := fun _ _ ⟨hne, h⟩ ↦ ⟨hne, by
  rcases h with ⟨h1, ⟨_, heq⟩ | ⟨_, heq⟩⟩ | ⟨⟨h2, h1 | h1⟩, _⟩ | (hw | hw)
  · exact Or.inl ⟨h1, (Sym2.eq_iff.1 heq).imp (fun ⟨e1, e2⟩ ↦ by rw [e1, e2])
      (fun ⟨e1, e2⟩ ↦ by rw [e1, e2])⟩
  · exact Or.inl ⟨h1, (Sym2.eq_iff.1 heq).imp (fun ⟨e1, e2⟩ ↦ by rw [e1, e2])
      (fun ⟨e1, e2⟩ ↦ by rw [e1, e2])⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hw)))⟩

private lemma staircaseC1_disjoint_C2 {g L h : ℕ} {c : ZMod L} (hg : 3 ≤ g) :
    Disjoint (staircaseC1 g L h) (staircaseC2 g L h c) := by
  rw [disjoint_iff_inf_le]; intro u v ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  rcases h1 with ⟨⟨h1u, _⟩, hns1⟩ | hVS
  · have : u.1.val = v.1.val := congrArg Fin.val h1u
    rcases h2 with hHS | ⟨⟨_, hv | hv⟩, _⟩ | (⟨hw1, hw2, _⟩ | ⟨hw1, hw2, _⟩) <;>
      first | exact hns1 hHS | omega
  · rcases hVS.2 with ⟨hv1, _⟩ | ⟨hv1, _⟩ <;>
      rcases h2 with ⟨h1u, _⟩ | ⟨_, hns2⟩ | (⟨hw1, hw2, _⟩ | ⟨hw1, hw2, _⟩) <;>
      first | (have := congrArg Fin.val h1u; omega) | exact hns2 hVS | omega

private lemma twistedTorus_deg4 {g L : ℕ} {c : ZMod L} (hg : 3 ≤ g) (u : Fin g × ZMod L) :
    ∃ w₁ w₂ w₃ w₄ : Fin g × ZMod L, ∀ v, (twistedTorus g L c).Adj u v →
      v = w₁ ∨ v = w₂ ∨ v = w₃ ∨ v = w₄ := by
  let w₃ : Fin g × ZMod L :=
    if h : u.1.val + 1 < g then (⟨u.1.val + 1, h⟩, u.2) else (⟨0, by omega⟩, u.2 + c)
  let w₄ : Fin g × ZMod L :=
    if h : 0 < u.1.val then (⟨u.1.val - 1, by omega⟩, u.2) else (⟨g - 1, by omega⟩, u.2 - c)
  refine ⟨(u.1, u.2 + 1), (u.1, u.2 - 1), w₃, w₄, fun v hv ↦ ?_⟩
  have := v.1.isLt
  rcases hv.2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (Prod.ext h1.symm h2)
  · exact Or.inr (Or.inl (Prod.ext h1.symm (by linear_combination -h2)))
  · exact Or.inr (Or.inr (Or.inl (by
      simp [w₃, show u.1.val + 1 < g by omega, Prod.ext_iff, Fin.ext_iff, h1.symm, h2.symm])))
  · exact Or.inr (Or.inr (Or.inr (by
      simp [w₄, show 0 < u.1.val by omega, Prod.ext_iff, Fin.ext_iff, h2.symm]; omega)))
  · exact Or.inr (Or.inr (Or.inl (by
      simp [w₃, show ¬ (u.1.val + 1 < g) by omega, Prod.ext_iff, Fin.ext_iff, h2, h3])))
  · exact Or.inr (Or.inr (Or.inr (by
      simp only [w₄, show ¬ (0 < u.1.val) by omega, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (by linear_combination -h3))))

/-! ### Hamiltonicity of `C₁` via Inductive Row-Splicing -/

private lemma zmod_natCast_ne_zero {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L) : (k : ZMod L) ≠ 0 :=
  fun h0 ↦ by have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k L).1 h0); omega

private lemma zmod_one_ne_zero {L : ℕ} (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (L := L) (k := 1) le_rfl (by omega)

private lemma sym2_add_one_eq_iff {L : ℕ} (hL : 3 ≤ L) (x y : ZMod L) :
    s(x, x + 1) = s(y, y + 1) ↔ x = y := ⟨fun heq ↦ by
  rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exact absurd (by push_cast; linear_combination h2 - h1)
      (zmod_natCast_ne_zero (L := L) (k := 2) (by omega) (by omega)), fun h ↦ h ▸ rfl⟩

private lemma horiz_adj_C1 {g L h : ℕ} (hL : 3 ≤ L) (i : Fin g) (x : ZMod L)
    (h1 : i.val + 1 < g → x ≠ (swapCol h i.val : ZMod L))
    (h2 : 0 < i.val → x ≠ (swapCol h (i.val - 1) : ZMod L)) :
    (staircaseC1 g L h).Adj (i, x) (i, x + 1) := by
  refine ⟨fun heq ↦ zmod_one_ne_zero hL (by
    have := congrArg Prod.snd heq; linear_combination -this), Or.inl ⟨⟨rfl, Or.inl rfl⟩, ?_⟩⟩
  rintro ⟨_, ⟨hlt, heq⟩ | ⟨hpos, heq⟩⟩
  · exact h1 hlt ((sym2_add_one_eq_iff hL x _).1 heq)
  · exact h2 hpos ((sym2_add_one_eq_iff hL x _).1 heq)

private lemma vert_adj_C1 {g L h : ℕ} (r : ℕ) (hr : r + 1 < g) (b : Bool) :
    (staircaseC1 g L h).Adj (⟨r, by omega⟩, (swapCol h r : ZMod L) + if b then 1 else 0)
      (⟨r + 1, hr⟩, (swapCol h r : ZMod L) + if b then 1 else 0) :=
  ⟨fun heq ↦ by have := congrArg (fun p ↦ p.1.val) heq; dsimp at this; omega,
    Or.inr ⟨rfl, Or.inl ⟨rfl, by cases b <;> simp⟩⟩⟩

private def rowArc {g L : ℕ} (row : Fin g) (base : ZMod L) (len : ℕ) : List (Fin g × ZMod L) :=
  (List.range len).map (fun t : ℕ ↦ (row, base + ((t + 1 : ℕ) : ZMod L)))

private lemma rowArc_head {g L len : ℕ} (row : Fin g) (base : ZMod L)
    (h : rowArc row base len ≠ []) : (rowArc row base len).head h = (row, base + 1) := by
  simp [rowArc, List.head_eq_getElem_zero]

private lemma rowArc_getLast {g L len : ℕ} (row : Fin g) (base : ZMod L) (hlen : 1 ≤ len)
    (h : rowArc row base len ≠ []) :
    (rowArc row base len).getLast h = (row, base + (len : ZMod L)) := by
  rw [List.getLast_eq_getElem]
  simp only [rowArc, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  exact Prod.ext rfl (by rw [show len - 1 + 1 = len by omega])

private lemma isChain_rowArc_C1 {g L h : ℕ} (hL : 3 ≤ L) (row : Fin g) (base : ZMod L) (len : ℕ)
    (h1 : ∀ t, t + 1 < len → row.val + 1 < g →
      base + ((t + 1 : ℕ) : ZMod L) ≠ (swapCol h row.val : ZMod L))
    (h2 : ∀ t, t + 1 < len → 0 < row.val →
      base + ((t + 1 : ℕ) : ZMod L) ≠ (swapCol h (row.val - 1) : ZMod L)) :
    (rowArc row base len).IsChain (staircaseC1 g L h).Adj := by
  rw [List.isChain_iff_getElem]; intro t ht
  have ht' : t + 1 < len := by simpa [rowArc] using ht
  simp only [rowArc, List.getElem_map, List.getElem_range]
  rw [show base + ((t + 1 + 1 : ℕ) : ZMod L) = (base + ((t + 1 : ℕ) : ZMod L)) + 1 by
    push_cast; ring]
  exact horiz_adj_C1 hL row _ (h1 t ht') (h2 t ht')

private lemma rowArc_add {g L : ℕ} (row : Fin g) (base : ZMod L) (a b : ℕ) :
    rowArc row base (a + b) = rowArc row base a ++ rowArc row (base + (a : ZMod L)) b := by
  simp only [rowArc, List.range_add, List.map_append, List.map_map]; congr 1
  exact List.map_congr_left fun t _ ↦ Prod.ext rfl
    (by simp only [Function.comp_apply]; push_cast; ring)

private lemma mem_rowArc_full {g L : ℕ} (hL : 1 ≤ L) (row : Fin g) (base j : ZMod L) :
    (row, j) ∈ rowArc row base L := by
  have : NeZero L := ⟨by omega⟩; simp only [rowArc, List.mem_map, List.mem_range]
  let s := (j - base).val; have hs_lt : s < L := (j - base).val_lt
  have hs_eq : base + (s : ZMod L) = j := by simp only [s, ZMod.natCast_zmod_val]; ring
  by_cases hs0 : s = 0
  · exact ⟨L - 1, by omega, Prod.ext rfl
      (by rw [show L - 1 + 1 = L by omega, ZMod.natCast_self, add_zero, ← hs_eq, hs0]; simp)⟩
  · exact ⟨s - 1, by omega, Prod.ext rfl (by rw [show s - 1 + 1 = s by omega, hs_eq])⟩

private lemma staircaseC1_row_path {g L h : ℕ} (hL : 3 ≤ L) (hh : 3 ≤ h) (hhL : h ≤ L)
    (r : ℕ) (hr : r + 1 < g) :
    ∃ P : List (Fin g × ZMod L), ∃ hne : P ≠ [],
      P.length = (r + 1) * L ∧ P.IsChain (staircaseC1 g L h).Adj ∧
      (∀ v : Fin g × ZMod L, v.1.val ≤ r → v ∈ P) ∧
      P.head hne = (⟨r, by omega⟩, (swapCol h r : ZMod L) + 1) ∧
      P.getLast hne = (⟨r, by omega⟩, (swapCol h r : ZMod L)) := by
  have : NeZero L := ⟨by omega⟩
  induction r with
  | zero =>
    let j0 : ZMod L := (swapCol h 0 : ZMod L); let P := rowArc (⟨0, by omega⟩ : Fin g) j0 L
    have hPne : P ≠ [] := by simp [P, rowArc]; omega
    refine ⟨P, hPne, by simp [P, rowArc], isChain_rowArc_C1 hL ⟨0, by omega⟩ j0 L
      (fun t ht _ heq ↦ zmod_natCast_ne_zero (L := L) (k := t + 1) (by omega) ht
        (by linear_combination heq))
      (fun _ _ h0 ↦ by dsimp at h0; omega),
      fun ⟨i, j⟩ hi ↦ by
        rw [show i = ⟨0, by omega⟩ from Fin.ext (by dsimp at hi ⊢; omega)]
        exact mem_rowArc_full (by omega) _ j0 j,
      rowArc_head _ j0 hPne,
      by rw [rowArc_getLast _ j0 (by omega) hPne, ZMod.natCast_self, add_zero]⟩
  | succ r ih =>
    obtain ⟨Pr, hPr_ne, hPr_len, hPr_ch, hPr_mem, hPr_head, hPr_last⟩ := ih (by omega)
    let jr : ZMod L := (swapCol h r : ZMod L); let j1 : ZMod L := (swapCol h (r + 1) : ZMod L)
    have hjne : jr ≠ j1 := fun heq ↦ by
      have hv := congrArg ZMod.val heq
      have h1 := swapCol_lt hh r; have h2 := swapCol_lt hh (r + 1)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact swapCol_ne_succ hh r hv
    let δ : ℕ := (jr - j1).val; have hδ_lt : δ < L := (jr - j1).val_lt
    have hδ_pos : 1 ≤ δ := by
      by_contra h0; exact hjne (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by omega)))
    have hδ_eq : j1 + (δ : ZMod L) = jr := by simp only [δ, ZMod.natCast_zmod_val]; ring
    let row : Fin g := ⟨r + 1, by omega⟩
    let U := rowArc row j1 δ; let D := rowArc row jr (L - δ)
    have hUne : U ≠ [] := by simp [U, rowArc]; omega
    have hDne : D ≠ [] := by simp [D, rowArc]; omega
    have hUD : U ++ D = rowArc row j1 L := by
      rw [show rowArc row j1 L = rowArc row j1 (δ + (L - δ)) by congr 1; omega, rowArc_add, hδ_eq]
    let P := U ++ Pr.reverse ++ D; have hPne : P ≠ [] := by simp [P, hUne]
    have h1ne : U ++ Pr.reverse ≠ [] := by simp [hUne]
    have hU_ch : U.IsChain (staircaseC1 g L h).Adj :=
      isChain_rowArc_C1 hL row j1 δ
        (fun t ht _ heq ↦ zmod_natCast_ne_zero (L := L) (k := t + 1) (by omega) (by omega)
          (by linear_combination heq))
        (fun t ht _ heq ↦ by
          have hv := congrArg ZMod.val (add_left_cancel (by simpa [row, jr, ← hδ_eq] using heq :
            j1 + ((t + 1 : ℕ) : ZMod L) = j1 + (δ : ZMod L)))
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega)
    have hD_ch : D.IsChain (staircaseC1 g L h).Adj :=
      isChain_rowArc_C1 hL row jr (L - δ)
        (fun t ht _ heq ↦ zmod_natCast_ne_zero (L := L) (k := δ + t + 1) (by omega) (by omega) (by
          have heq' : j1 + (δ : ZMod L) + ((t + 1 : ℕ) : ZMod L) = j1 := by
            simpa [row, j1, ← hδ_eq] using heq
          push_cast at heq' ⊢; linear_combination heq'))
        (fun t ht _ heq ↦ zmod_natCast_ne_zero (L := L) (k := t + 1) (by omega) (by omega) (by
          have : jr + ((t + 1 : ℕ) : ZMod L) = jr := by simpa [row, jr] using heq
          linear_combination this))
    have hP_ch : P.IsChain (staircaseC1 g L h).Adj := by
      have h1 := isChain_append_of_adj hUne (by simp [hPr_ne]) hU_ch
        (List.isChain_reverse.2 (hPr_ch.imp fun _ _ h ↦ h.symm)) (by
          rw [rowArc_getLast row j1 hδ_pos hUne, hδ_eq, List.head_reverse, hPr_last]
          simpa [row, jr] using (vert_adj_C1 (g := g) (L := L) (h := h) r (by omega) false).symm)
      refine isChain_append_of_adj h1ne hDne h1 hD_ch ?_
      rw [List.getLast_append_of_ne_nil h1ne (by simp [hPr_ne]), List.getLast_reverse, hPr_head,
        rowArc_head row jr hDne]
      simpa [row, jr] using vert_adj_C1 (g := g) (L := L) (h := h) r (by omega) true
    refine ⟨P, hPne, ?_, hP_ch, fun ⟨i, j⟩ hi ↦ ?_,
      by rw [List.head_append_of_ne_nil h1ne, List.head_append_of_ne_nil hUne, rowArc_head], ?_⟩
    · simp only [P, List.length_append, List.length_reverse, hPr_len, U, D, rowArc,
        List.length_map, List.length_range]; have : δ + (L - δ) = L := by omega
      linarith
    · simp only [P, List.mem_append, List.mem_reverse]
      by_cases hir : i.val ≤ r
      · exact Or.inl (Or.inr (hPr_mem (i, j) hir))
      · have hmem : (i, j) ∈ U ++ D := by
          rw [hUD, show i = row from Fin.ext (by dsimp [row] at hi ⊢; omega)]
          exact mem_rowArc_full (by omega) row j1 j
        rcases List.mem_append.1 hmem with hU | hD
        · exact Or.inl (Or.inl hU)
        · exact Or.inr hD
    · rw [List.getLast_append_of_ne_nil hPne hDne,
        ← List.getLast_append_of_ne_nil (by simp [hUne] : U ++ D ≠ []) hDne,
        getLast_eq_of_eq hUD _ (by simp [rowArc]; omega),
        rowArc_getLast row j1 (by omega), ZMod.natCast_self, add_zero]

private lemma staircaseC1_hamiltonian {g L h : ℕ} (hg : 3 ≤ g) (hL : 3 ≤ L) (hh : 3 ≤ h)
    (hhL : h ≤ L) : ∃ φ : ZMod (g * L) ↪ Fin g × ZMod L,
      ∀ r : ZMod (g * L), (staircaseC1 g L h).Adj (φ r) (φ (r + 1)) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨P, hPne, hPlen, hPch, hPmem, hPhead, hPlast⟩ :=
    staircaseC1_row_path (g := g) hL hh hhL (g - 2) (by omega)
  let jlast : ZMod L := (swapCol h (g - 2) : ZMod L); let rowLast : Fin g := ⟨g - 1, by omega⟩
  let Q₀ := rowArc rowLast jlast L; let Q := Q₀.reverse
  have hQ₀ne : Q₀ ≠ [] := by simp [Q₀, rowArc]; omega
  have hQne : Q ≠ [] := by simp [Q, hQ₀ne]
  have hQ₀ch : Q₀.IsChain (staircaseC1 g L h).Adj :=
    isChain_rowArc_C1 hL rowLast jlast L (fun _ _ hlt ↦ by dsimp [rowLast] at hlt; omega)
      (fun t ht _ heq ↦ zmod_natCast_ne_zero (L := L) (k := t + 1) (by omega) ht (by
        have : jlast + ((t + 1 : ℕ) : ZMod L) = jlast := by
          simpa [rowLast, jlast, show g - 1 - 1 = g - 2 by omega] using heq
        linear_combination this))
  let C := P ++ Q; have hCne : C ≠ [] := by simp [C, hPne]
  have hClen : C.length = g * L := by
    simp only [C, List.length_append, hPlen, Q, List.length_reverse, Q₀, rowArc,
      List.length_map, List.length_range]; have : (g - 2 + 1) + 1 = g := by omega
    nlinarith
  have hrow_eq : rowLast = ⟨(g - 2) + 1, by omega⟩ := Fin.ext (by dsimp [rowLast]; omega)
  refine embedding_of_cycleList (by nlinarith) C hClen
    (nodup_of_length_eq_card_of_mem (by rw [hClen, Fintype.card_prod, Fintype.card_fin, ZMod.card])
      fun ⟨i, j⟩ ↦ by
        simp only [C, List.mem_append, Q, List.mem_reverse]
        by_cases hi : i.val ≤ g - 2
        · exact Or.inl (hPmem (i, j) hi)
        · right; rw [show i = rowLast from Fin.ext (by dsimp [rowLast]; have := i.isLt; omega)]
          exact mem_rowArc_full (by omega) rowLast jlast j)
    (isChain_append_of_adj hPne hQne hPch (List.isChain_reverse.2 (hQ₀ch.imp fun _ _ h ↦ h.symm))
      (by rw [hPlast, List.head_reverse, rowArc_getLast rowLast jlast (by omega) hQ₀ne,
            ZMod.natCast_self, add_zero, hrow_eq]
          simpa using vert_adj_C1 (g := g) (L := L) (h := h) (g - 2) (by omega) false)) ?_
  have hgL_pos : 0 < g * L := by nlinarith
  rw [(List.head_eq_getElem_zero hCne).symm,
    show C[g * L - 1]'(by omega) = C.getLast hCne by rw [List.getLast_eq_getElem]; congr 1; omega,
    List.head_append_of_ne_nil hPne, hPhead, List.getLast_append_of_ne_nil hCne hQne,
    List.getLast_reverse, rowArc_head rowLast jlast hQ₀ne, hrow_eq]
  simpa using (vert_adj_C1 (g := g) (L := L) (h := h) (g - 2) (by omega) true).symm

/-! ### Hamiltonicity of `C₂` via the Box Strands and External Bridges -/

private def mkRow {g : ℕ} (hg : 3 ≤ g) (i : ℕ) : Fin g := ⟨min i (g - 1), by omega⟩

private lemma mkRow_eq {g i : ℕ} (hg : 3 ≤ g) (hi : i < g) : mkRow hg i = ⟨i, hi⟩ :=
  Fin.ext (by simp [mkRow]; omega)

private lemma horiz_adj_C2_top {g L h : ℕ} {c : ZMod L} (hL : 3 ≤ L) (r : ℕ) (hr : r + 1 < g) :
    (staircaseC2 g L h c).Adj (⟨r, by omega⟩, (swapCol h r : ZMod L))
      (⟨r, by omega⟩, (swapCol h r : ZMod L) + 1) :=
  ⟨fun heq ↦ zmod_one_ne_zero hL (by have := congrArg Prod.snd heq; linear_combination -this),
    Or.inl ⟨rfl, Or.inl ⟨hr, rfl⟩⟩⟩

private lemma horiz_adj_C2_bot {g L h : ℕ} {c : ZMod L} (hL : 3 ≤ L) (r : ℕ) (hr : r + 1 < g) :
    (staircaseC2 g L h c).Adj (⟨r + 1, hr⟩, (swapCol h r : ZMod L))
      (⟨r + 1, hr⟩, (swapCol h r : ZMod L) + 1) :=
  ⟨fun heq ↦ zmod_one_ne_zero hL (by have := congrArg Prod.snd heq; linear_combination -this),
    Or.inl ⟨rfl, Or.inr ⟨by dsimp; omega, by simp only [Nat.add_sub_cancel]⟩⟩⟩

private lemma vert_adj_C2_nat {g L h : ℕ} {c : ZMod L} (hh : 3 ≤ h) (hhL : h ≤ L)
    (r : ℕ) (hr : r + 1 < g) (col : ℕ) (hcol : col < L)
    (h1 : col ≠ swapCol h r) (h2 : col ≠ swapCol h r + 1) :
    (staircaseC2 g L h c).Adj (⟨r, by omega⟩, (col : ZMod L)) (⟨r + 1, hr⟩, (col : ZMod L)) := by
  have : NeZero L := ⟨by omega⟩; have hsc := swapCol_lt hh r
  refine ⟨fun heq ↦ by have := congrArg (fun p ↦ p.1.val) heq; dsimp at this; omega,
    Or.inr (Or.inl ⟨⟨rfl, Or.inl rfl⟩, ?_⟩)⟩
  rintro ⟨_, ⟨_, hc | hc⟩ | ⟨hbad, _⟩⟩
  · dsimp only at hc; have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt hcol, ZMod.val_natCast_of_lt (by omega)] at hv; exact h1 hv
  · have hv := congrArg ZMod.val
      (by push_cast; exact hc : (col : ZMod L) = ((swapCol h r + 1 : ℕ) : ZMod L))
    rw [ZMod.val_natCast_of_lt hcol, ZMod.val_natCast_of_lt (by omega)] at hv; exact h2 hv
  · dsimp at hbad; omega

private lemma wrap_adj_C2 {g L h : ℕ} {c : ZMod L} (hg : 3 ≤ g) (j : ZMod L) :
    (staircaseC2 g L h c).Adj (⟨g - 1, by omega⟩, j) (⟨0, by omega⟩, j + c) :=
  ⟨fun heq ↦ by have := congrArg (fun p ↦ p.1.val) heq; dsimp at this; omega,
    Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl, rfl⟩))⟩

private def strandTop (g L : ℕ) (hg : 3 ≤ g) : List (Fin g × ZMod L) :=
  [(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1)]

private def strandBot (g L h : ℕ) (hg : 3 ≤ g) : List (Fin g × ZMod L) :=
  [(⟨g - 1, by omega⟩, ((h - 2 : ℕ) : ZMod L)), (⟨g - 1, by omega⟩, ((h - 1 : ℕ) : ZMod L))]

private def strandDiag (g L r : ℕ) (hg : 3 ≤ g) : List (Fin g × ZMod L) :=
  ((List.range (r + 2)).map (fun i : ℕ ↦ (mkRow hg i, ((r + 2 : ℕ) : ZMod L)))) ++
  [(mkRow hg (r + 1), ((r + 1 : ℕ) : ZMod L))] ++
  ((List.range (g - (r + 1))).map (fun t : ℕ ↦ (mkRow hg (r + 1 + t), (r : ZMod L))))

private def snakeBlock (g L h : ℕ) (hg : 3 ≤ g) (t : ℕ) : List (Fin g × ZMod L) :=
  [(mkRow hg (h - 1 + 2 * t), ((h - 3 : ℕ) : ZMod L)),
   (mkRow hg (h - 1 + 2 * t), ((h - 2 : ℕ) : ZMod L)),
   (mkRow hg (h - 1 + 2 * t), ((h - 1 : ℕ) : ZMod L)),
   (mkRow hg (h + 2 * t), ((h - 1 : ℕ) : ZMod L)),
   (mkRow hg (h + 2 * t), ((h - 2 : ℕ) : ZMod L)), (mkRow hg (h + 2 * t), ((h - 3 : ℕ) : ZMod L))]

private def strandSnake (g L h : ℕ) (hg : 3 ≤ g) : List (Fin g × ZMod L) :=
  ((List.range (h - 1)).map (fun i : ℕ ↦ (mkRow hg i, ((h - 1 : ℕ) : ZMod L)))) ++
  [(mkRow hg (h - 2), ((h - 2 : ℕ) : ZMod L)), (mkRow hg (h - 2), ((h - 3 : ℕ) : ZMod L))] ++
  ((List.range ((g - h) / 2)).flatMap (snakeBlock g L h hg)) ++
  [(⟨g - 1, by omega⟩, ((h - 3 : ℕ) : ZMod L))]

private lemma strandTop_isChain {g L h : ℕ} {c : ZMod L} (hg : 3 ≤ g) (hL : 3 ≤ L) :
    (strandTop g L hg).IsChain (staircaseC2 g L h c).Adj := by
  have hsc : swapCol h 0 = 0 := by unfold swapCol; simp
  simpa [strandTop, hsc] using horiz_adj_C2_top (g := g) (L := L) (h := h) (c := c) hL 0 (by omega)

private lemma strandBot_isChain {g L h : ℕ} {c : ZMod L} (hg : 3 ≤ g) (hL : 3 ≤ L) (hh : 3 ≤ h)
    (hhg : h ≤ g) (hodd_g : Odd g) (hodd_h : Odd h) :
    (strandBot g L h hg).IsChain (staircaseC2 g L h c).Adj := by
  have hadj := horiz_adj_C2_bot (g := g) (L := L) (h := h) (c := c) hL (g - 2) (by omega)
  rw [swapCol_last hh hodd_g hodd_h hhg, show (⟨g - 2 + 1, by omega⟩ : Fin g) = ⟨g - 1, by omega⟩
    from Fin.ext (by dsimp; omega), show ((h - 2 : ℕ) : ZMod L) + 1 = ((h - 1 : ℕ) : ZMod L) by
    rw [show h - 1 = (h - 2) + 1 by omega]; push_cast; rfl] at hadj
  simpa [strandBot] using hadj

private lemma isChain_vert_C2 {g L h : ℕ} {c : ZMod L} (hg : 3 ≤ g) (hh : 3 ≤ h) (hhL : h ≤ L)
    (row₀ len col : ℕ) (hlen : row₀ + len ≤ g) (hcol : col < L)
    (hns : ∀ t, t + 1 < len → col ≠ swapCol h (row₀ + t) ∧ col ≠ swapCol h (row₀ + t) + 1) :
    ((List.range len).map (fun t : ℕ ↦ (mkRow hg (row₀ + t), (col : ZMod L)))).IsChain
      (staircaseC2 g L h c).Adj := by
  rw [List.isChain_iff_getElem]; intro t ht; have ht' : t + 1 < len := by simpa using ht
  simp only [List.getElem_map, List.getElem_range]
  rw [mkRow_eq hg (by omega), mkRow_eq hg (by omega), show (⟨row₀ + (t + 1), by omega⟩ : Fin g) =
    ⟨row₀ + t + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  exact vert_adj_C2_nat hh hhL (row₀ + t) (by omega) col hcol (hns t ht').1 (hns t ht').2

private lemma strandDiag_props {g L h r : ℕ} {c : ZMod L} (hg : 3 ≤ g) (hL : 3 ≤ L) (hh : 3 ≤ h)
    (hhg : h ≤ g) (hhL : h ≤ L) (hr : r + 4 ≤ h) :
    ∃ hne : strandDiag g L r hg ≠ [], (strandDiag g L r hg).length = g + 2 ∧
      (strandDiag g L r hg).IsChain (staircaseC2 g L h c).Adj ∧
      (strandDiag g L r hg).head hne = (⟨0, by omega⟩, ((r + 2 : ℕ) : ZMod L)) ∧
      (strandDiag g L r hg).getLast hne = (⟨g - 1, by omega⟩, (r : ZMod L)) := by
  let p1 := (List.range (r + 2)).map (fun i : ℕ ↦ (mkRow hg i, ((r + 2 : ℕ) : ZMod L)))
  let p2 : List (Fin g × ZMod L) := [(mkRow hg (r + 1), ((r + 1 : ℕ) : ZMod L))]
  let p3 := (List.range (g - (r + 1))).map (fun t : ℕ ↦ (mkRow hg (r + 1 + t), (r : ZMod L)))
  have h1ne : p1 ≠ [] := by simp [p1]
  have h3ne : p3 ≠ [] := by simp [p3]; omega
  have h12ne : p1 ++ p2 ≠ [] := by simp [h1ne]
  have hne : strandDiag g L r hg ≠ [] := by simp [strandDiag]
  have h1ch : p1.IsChain (staircaseC2 g L h c).Adj := by
    simpa [p1] using isChain_vert_C2 (c := c) hg hh hhL 0 (r + 2) (r + 2) (by omega) (by omega)
      (fun t ht ↦ by simp only [zero_add]
                     have : swapCol h t = t := by unfold swapCol; simp [show t ≤ h - 2 by omega]
                     omega)
  have h3ch : p3.IsChain (staircaseC2 g L h c).Adj :=
    isChain_vert_C2 (c := c) hg hh hhL (r + 1) (g - (r + 1)) r (by omega) (by omega)
      (fun t _ ↦ by have : r + 1 ≤ swapCol h (r + 1 + t) := by unfold swapCol; split_ifs <;> omega
                    omega)
  have h12 : (p1 ++ p2).IsChain (staircaseC2 g L h c).Adj := by
    refine isChain_append_of_adj h1ne (List.cons_ne_nil _ _) h1ch (List.isChain_singleton _) ?_
    rw [List.getLast_eq_getElem]
    simp only [p1, p2, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      List.head_cons, show r + 2 - 1 = r + 1 by omega, mkRow_eq hg (by omega : r + 1 < g)]
    have hsc : swapCol h (r + 1) = r + 1 := by unfold swapCol; simp [show r + 1 ≤ h - 2 by omega]
    have hadj := (horiz_adj_C2_top (g := g) (L := L) (h := h) (c := c) hL (r + 1) (by omega)).symm
    rw [hsc, show ((r + 1 : ℕ) : ZMod L) + 1 = ((r + 2 : ℕ) : ZMod L) by push_cast; ring] at hadj
    exact hadj
  have h123 : (p1 ++ p2 ++ p3).IsChain (staircaseC2 g L h c).Adj := by
    refine isChain_append_of_adj h12ne h3ne h12 h3ch ?_
    rw [List.getLast_append_of_ne_nil h12ne (List.cons_ne_nil _ _)]
    simp only [p2, p3, List.getLast_singleton, List.head_eq_getElem_zero, List.getElem_map,
      List.getElem_range, add_zero, mkRow_eq hg (by omega : r + 1 < g)]
    have hsc : swapCol h r = r := by unfold swapCol; simp [show r ≤ h - 2 by omega]
    simpa [hsc, Nat.cast_add] using
      (horiz_adj_C2_bot (g := g) (L := L) (h := h) (c := c) hL r (by omega)).symm
  have heq : strandDiag g L r hg = p1 ++ p2 ++ p3 := rfl
  refine ⟨hne, by simp only [strandDiag, List.length_append, List.length_map, List.length_range,
      List.length_singleton]; omega, h123,
    by rw [head_eq_of_eq heq hne (heq ▸ hne), List.head_append_of_ne_nil h12ne,
         List.head_append_of_ne_nil h1ne, List.head_eq_getElem_zero]
       simp only [p1, List.getElem_map, List.getElem_range, mkRow_eq hg (by omega : 0 < g)],
    by rw [getLast_eq_of_eq heq hne (heq ▸ hne), List.getLast_append_of_ne_nil (heq ▸ hne) h3ne,
         List.getLast_eq_getElem]
       simp only [p3, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
       exact Prod.ext (Fin.ext (by simp [mkRow]; omega)) rfl⟩

private lemma swapCol_snake_even {h t : ℕ} (hh : 3 ≤ h) : swapCol h (h - 1 + 2 * t) = h - 3 := by
  unfold swapCol; split_ifs with h1 h2 <;> try omega
  exfalso; exact h2 (by rw [show h - 1 + 2 * t - (h - 1) = 2 * t by omega]; exact even_two_mul t)

private lemma swapCol_snake_odd {h t : ℕ} (hh : 3 ≤ h) : swapCol h (h + 2 * t) = h - 2 := by
  unfold swapCol; split_ifs with h1 h2 <;> try omega
  rw [show h + 2 * t - (h - 1) = 2 * t + 1 by omega, Nat.even_iff] at h2; omega

private lemma swapCol_snake_prev {h t : ℕ} (hh : 3 ≤ h) : swapCol h (h - 2 + 2 * t) = h - 2 := by
  cases t with
  | zero => unfold swapCol; simp
  | succ t => rw [show h - 2 + 2 * (t + 1) = h + 2 * t by omega]; exact swapCol_snake_odd hh

private lemma strandSnake_props {g L h : ℕ} {c : ZMod L} (hg : 3 ≤ g) (hL : 3 ≤ L) (hh : 3 ≤ h)
    (hhg : h ≤ g) (hhL : h ≤ L) (hodd_g : Odd g) (hodd_h : Odd h) :
    ∃ hne : strandSnake g L h hg ≠ [], (strandSnake g L h hg).length = 3 * g - 2 * h + 2 ∧
      (strandSnake g L h hg).IsChain (staircaseC2 g L h c).Adj ∧
      (strandSnake g L h hg).head hne = (⟨0, by omega⟩, ((h - 1 : ℕ) : ZMod L)) ∧
      (strandSnake g L h hg).getLast hne = (⟨g - 1, by omega⟩, ((h - 3 : ℕ) : ZMod L)) := by
  have hgh_even : g - h = 2 * ((g - h) / 2) := by
    rcases hodd_g with ⟨a, rfl⟩; rcases hodd_h with ⟨b, rfl⟩; omega
  have hc32 : ((h - 3 : ℕ) : ZMod L) + 1 = ((h - 2 : ℕ) : ZMod L) := by
    rw [show h - 2 = (h - 3) + 1 by omega]; push_cast; rfl
  have hc21 : ((h - 2 : ℕ) : ZMod L) + 1 = ((h - 1 : ℕ) : ZMod L) := by
    rw [show h - 1 = (h - 2) + 1 by omega]; push_cast; rfl
  let p1 := (List.range (h - 1)).map (fun i : ℕ ↦ (mkRow hg i, ((h - 1 : ℕ) : ZMod L)))
  let M : ℕ → List (Fin g × ZMod L) := fun k ↦
    [(mkRow hg (h - 2), ((h - 2 : ℕ) : ZMod L)), (mkRow hg (h - 2), ((h - 3 : ℕ) : ZMod L))] ++
    (List.range k).flatMap (snakeBlock g L h hg)
  let p4 : List (Fin g × ZMod L) := [(⟨g - 1, by omega⟩, ((h - 3 : ℕ) : ZMod L))]
  have hsn_eq : strandSnake g L h hg = p1 ++ M ((g - h) / 2) ++ p4 := by
    simp only [strandSnake, p1, M, p4, List.append_assoc]
  have h1ne : p1 ≠ [] := by simp [p1]; omega
  have h1mne : p1 ++ M ((g - h) / 2) ≠ [] := by simp [h1ne]
  have hne : strandSnake g L h hg ≠ [] := by rw [hsn_eq]; simp [h1ne]
  have h1ch : p1.IsChain (staircaseC2 g L h c).Adj := by
    simpa [p1] using isChain_vert_C2 (c := c) hg hh hhL 0 (h - 1) (h - 1) (by omega) (by omega)
      (fun i hi ↦ by simp only [zero_add]
                     have : swapCol h i = i := by unfold swapCol; simp [show i ≤ h - 2 by omega]
                     omega)
  have hmid_ind : ∀ k ≤ (g - h) / 2, ∃ hM : M k ≠ [], (M k).IsChain (staircaseC2 g L h c).Adj ∧
      (M k).getLast hM = (mkRow hg (h - 2 + 2 * k), ((h - 3 : ℕ) : ZMod L)) := fun k ↦ by
    induction k with
    | zero =>
      intro _; refine ⟨List.cons_ne_nil _ _, ?_, by simp [M]⟩
      simp only [M, List.range_zero, List.flatMap_nil, List.append_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, mkRow_eq hg (by omega : h - 2 < g),
        show (⟨h - 2, by omega⟩ : Fin g) = ⟨h - 3 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      have hsc : swapCol h (h - 3) = h - 3 := by unfold swapCol; simp [show h - 3 ≤ h - 2 by omega]
      simpa [hsc, hc32] using
        (horiz_adj_C2_bot (g := g) (L := L) (h := h) (c := c) hL (h - 3) (by omega)).symm
    | succ k ih =>
      intro hk; obtain ⟨hMne, hMch, hMlast⟩ := ih (by omega); let B := snakeBlock g L h hg k
      have hBne : B ≠ [] := by simp [B, snakeBlock]
      have hM'ne : M k ++ B ≠ [] := by simp [hMne]
      have ha_lt : h - 1 + 2 * k + 1 < g := by omega
      have hM'eq : M (k + 1) = M k ++ B := by simp [M, B, List.range_succ, List.flatMap_append]
      have hBch : B.IsChain (staircaseC2 g L h c).Adj := by
        simp only [B, snakeBlock, mkRow_eq hg (by omega : h - 1 + 2 * k < g),
          mkRow_eq hg (by omega : h + 2 * k < g), List.isChain_cons_cons, List.isChain_singleton,
          and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [swapCol_snake_even hh, hc32] using
            horiz_adj_C2_top (g := g) (L := L) (h := h) (c := c) hL (h - 1 + 2 * k) ha_lt
        · simpa [swapCol_snake_prev hh, hc21, show (⟨h - 2 + 2 * k + 1, by omega⟩ : Fin g) =
              ⟨h - 1 + 2 * k, by omega⟩ from Fin.ext (by dsimp; omega)] using
            horiz_adj_C2_bot (g := g) (L := L) (h := h) (c := c) hL (h - 2 + 2 * k) (by omega)
        · rw [show (⟨h + 2 * k, by omega⟩ : Fin g) = ⟨h - 1 + 2 * k + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          have hsc := swapCol_snake_even (t := k) hh
          exact vert_adj_C2_nat hh hhL (h - 1 + 2 * k) ha_lt (h - 1)
            (by omega) (by omega) (by omega)
        · simpa [swapCol_snake_odd hh, hc21] using
            (horiz_adj_C2_top (g := g) (L := L) (h := h) (c := c) hL (h + 2 * k) (by omega)).symm
        · simpa [swapCol_snake_even hh, hc32, show (⟨h - 1 + 2 * k + 1, ha_lt⟩ : Fin g) =
              ⟨h + 2 * k, by omega⟩ from Fin.ext (by dsimp; omega)] using
            (horiz_adj_C2_bot (g := g) (L := L) (h := h) (c := c) hL (h - 1 + 2 * k) ha_lt).symm
      have hMB : (M k ++ B).IsChain (staircaseC2 g L h c).Adj := by
        refine isChain_append_of_adj hMne hBne hMch hBch ?_
        rw [hMlast]; simp only [B, snakeBlock, List.head_cons,
          mkRow_eq hg (by omega : h - 2 + 2 * k < g), mkRow_eq hg (by omega : h - 1 + 2 * k < g),
          show (⟨h - 1 + 2 * k, by omega⟩ : Fin g) = ⟨h - 2 + 2 * k + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        have hsc := swapCol_snake_prev (t := k) hh
        exact vert_adj_C2_nat hh hhL (h - 2 + 2 * k) (by omega) (h - 3)
          (by omega) (by omega) (by omega)
      exact ⟨hM'eq ▸ hM'ne, hM'eq ▸ hMB, (getLast_eq_of_eq hM'eq _ hM'ne).trans (by
        rw [List.getLast_append_of_ne_nil hM'ne hBne]
        simp only [B, snakeBlock, List.getLast_cons_cons, List.getLast_singleton]
        exact Prod.ext (Fin.ext (by simp [mkRow]; omega)) rfl)⟩
  obtain ⟨hMne, hMch, hMlast⟩ := hmid_ind ((g - h) / 2) le_rfl
  have h1m : (p1 ++ M ((g - h) / 2)).IsChain (staircaseC2 g L h c).Adj := by
    refine isChain_append_of_adj h1ne hMne h1ch hMch ?_
    rw [List.getLast_eq_getElem]
    simp only [p1, M, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
      List.cons_append, List.head_cons, show h - 1 - 1 = h - 2 by omega,
      mkRow_eq hg (by omega : h - 2 < g)]
    have hsc : swapCol h (h - 2) = h - 2 := by unfold swapCol; simp
    simpa [hsc, hc21] using
      (horiz_adj_C2_top (g := g) (L := L) (h := h) (c := c) hL (h - 2) (by omega)).symm
  have hfull : (p1 ++ M ((g - h) / 2) ++ p4).IsChain (staircaseC2 g L h c).Adj := by
    refine isChain_append_of_adj h1mne (List.cons_ne_nil _ _) h1m (List.isChain_singleton _) ?_
    rw [List.getLast_append_of_ne_nil h1mne hMne, hMlast]; simp only [p4, List.head_cons]
    rw [show mkRow hg (h - 2 + 2 * ((g - h) / 2)) = ⟨g - 2, by omega⟩ from
        Fin.ext (by simp [mkRow]; omega),
      show (⟨g - 1, by omega⟩ : Fin g) = ⟨g - 2 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    have hsc := swapCol_last hh hodd_g hodd_h hhg
    exact vert_adj_C2_nat hh hhL (g - 2) (by omega) (h - 3) (by omega) (by omega) (by omega)
  refine ⟨hne, ?_, hsn_eq ▸ hfull,
    by rw [head_eq_of_eq hsn_eq hne (hsn_eq ▸ hne), List.head_append_of_ne_nil h1mne,
         List.head_append_of_ne_nil h1ne, List.head_eq_getElem_zero]
       simp only [p1, List.getElem_map, List.getElem_range, mkRow_eq hg (by omega : 0 < g)],
    by rw [getLast_eq_of_eq hsn_eq hne (hsn_eq ▸ hne),
         List.getLast_append_of_ne_nil (hsn_eq ▸ hne) (List.cons_ne_nil _ _)]
       simp only [List.getLast_singleton]⟩
  have hflat : ((List.range ((g - h) / 2)).flatMap (snakeBlock g L h hg)).length =
      ((g - h) / 2) * 6 := by
    rw [List.length_flatMap,
      show (List.range ((g - h) / 2)).map (fun t ↦ (snakeBlock g L h hg t).length) =
        (List.range ((g - h) / 2)).map (fun _ ↦ 6) from List.map_congr_left (fun _ _ ↦ rfl),
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  simp only [strandSnake, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, hflat]; omega

private lemma mem_box_strands {g L h : ℕ} (hg : 3 ≤ g) (hL : 3 ≤ L) (hh : 3 ≤ h) (hhg : h ≤ g)
    (hodd_g : Odd g) (hodd_h : Odd h) (v : Fin g × ZMod L) (hv : v.2.val < h) :
    v ∈ strandTop g L hg ∨ v ∈ strandBot g L h hg ∨ v ∈ strandSnake g L h hg ∨
      ∃ r : ℕ, r + 4 ≤ h ∧ v ∈ strandDiag g L r hg := by
  have : NeZero L := ⟨by omega⟩; rcases v with ⟨i, j⟩; dsimp at hv
  obtain ⟨jv, hjv, rfl⟩ : ∃ jv < h, j = (jv : ZMod L) := ⟨j.val, hv, (ZMod.natCast_zmod_val j).symm⟩
  have hgh_even : g - h = 2 * ((g - h) / 2) := by
    rcases hodd_g with ⟨a, rfl⟩; rcases hodd_h with ⟨b, rfl⟩; omega
  have hi := i.isLt
  have hmk : ∀ n : ℕ, i.val = n → mkRow hg n = i := fun n hn ↦ Fin.ext (by simp [mkRow]; omega)
  by_cases htop : i.val = 0 ∧ jv ≤ 1
  · left; rcases (by omega : jv = 0 ∨ jv = 1) with rfl | rfl <;>
      simp [strandTop, Fin.ext_iff, htop.1]
  · by_cases hbot : i.val = g - 1 ∧ h - 2 ≤ jv
    · right; left; rcases (by omega : jv = h - 2 ∨ jv = h - 1) with rfl | rfl <;>
        simp [strandBot, Fin.ext_iff, hbot.1]
    · by_cases hsn : (jv = h - 1 ∧ i.val ≤ h - 2) ∨ (jv = h - 3 ∧ i.val = g - 1) ∨
          (h - 3 ≤ jv ∧ jv ≤ h - 2 ∧ i.val = h - 2) ∨
          (h - 3 ≤ jv ∧ h - 1 ≤ i.val ∧ i.val < g - 1)
      · right; right; left
        rcases hsn with ⟨rfl, hi1⟩ | ⟨rfl, hig⟩ | ⟨hj3, hj2, hi_eq⟩ | ⟨hj3, hi2, hig⟩
        · simp only [strandSnake, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inl (Or.inl ⟨i.val, by omega, Prod.ext (hmk _ rfl) rfl⟩))
        · simp only [strandSnake, List.mem_append, List.mem_singleton]
          exact Or.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
        · rcases (by omega : jv = h - 2 ∨ jv = h - 3) with rfl | rfl <;>
            simp [strandSnake, hmk _ hi_eq]
        · simp only [strandSnake, List.mem_append, List.mem_flatMap, List.mem_range]
          left; right; refine ⟨(i.val - (h - 1)) / 2, by omega, ?_⟩
          by_cases hev : (i.val - (h - 1)) % 2 = 0
          · have hmi := hmk (h - 1 + 2 * ((i.val - (h - 1)) / 2)) (by omega)
            rcases (by omega : jv = h - 3 ∨ jv = h - 2 ∨ jv = h - 1) with rfl | rfl | rfl <;>
              simp [snakeBlock, hmi]
          · have hmi := hmk (h + 2 * ((i.val - (h - 1)) / 2)) (by omega)
            rcases (by omega : jv = h - 3 ∨ jv = h - 2 ∨ jv = h - 1) with rfl | rfl | rfl <;>
              simp [snakeBlock, hmi]
      · right; right; right
        by_cases hgt : jv + 1 ≤ i.val
        · exact ⟨jv, by omega, by
            simp only [strandDiag, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr ⟨i.val - (jv + 1), by omega, Prod.ext (hmk _ (by omega)) rfl⟩⟩
        · by_cases heq : i.val = jv
          · exact ⟨jv - 1, by omega, by
              simp only [strandDiag, List.mem_append, List.mem_singleton]
              exact Or.inl (Or.inr (Prod.ext (hmk _ (by omega)).symm
                (by rw [show jv - 1 + 1 = jv by omega])))⟩
          · exact ⟨jv - 2, by omega, by
              simp only [strandDiag, List.mem_append, List.mem_map, List.mem_range]
              exact Or.inl (Or.inl ⟨i.val, by omega, Prod.ext (hmk _ rfl)
                (by rw [show jv - 2 + 2 = jv by omega])⟩)⟩

/-! ### External Vertical Column Bridges -/

private def colPath (g L : ℕ) (hg : 3 ≤ g) (j : ZMod L) : List (Fin g × ZMod L) :=
  (List.range g).map (fun i : ℕ ↦ (mkRow hg i, j))

private def extPath (g L : ℕ) (hg : 3 ≤ g) (c j₀ : ZMod L) (m : ℕ) : List (Fin g × ZMod L) :=
  (List.range m).flatMap (fun t : ℕ ↦ colPath g L hg (j₀ + ((t + 1 : ℕ) : ZMod L) * c))

private lemma extPath_length {g L : ℕ} (hg : 3 ≤ g) (c j₀ : ZMod L) (m : ℕ) :
    (extPath g L hg c j₀ m).length = m * g := by
  rw [extPath, List.length_flatMap,
    show (List.range m).map (fun t ↦ (colPath g L hg (j₀ + ((t + 1 : ℕ) : ZMod L) * c)).length) =
      (List.range m).map (fun _ ↦ g) from List.map_congr_left (fun _ _ ↦ by simp [colPath]),
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]

private lemma isBridge_extPath {g L h : ℕ} {c : ZMod L} (hg : 3 ≤ g) (hL : 3 ≤ L) (hh : 3 ≤ h)
    (hhL : h ≤ L) (j₀ : ZMod L) (m : ℕ)
    (hext : ∀ t < m, h ≤ (j₀ + ((t + 1 : ℕ) : ZMod L) * c).val) :
    IsBridge (staircaseC2 g L h c) (⟨g - 1, by omega⟩, j₀)
      (⟨0, by omega⟩, j₀ + ((m + 1 : ℕ) : ZMod L) * c) (extPath g L hg c j₀ m) := by
  have : NeZero L := ⟨by omega⟩
  induction m with
  | zero => exact ⟨by simp [extPath], fun _ ↦ by simpa using wrap_adj_C2 (h := h) (c := c) hg j₀,
      fun h ↦ absurd (by simp [extPath]) h⟩
  | succ m ih =>
    have hbr := ih (fun t ht ↦ hext t (by omega))
    let col := colPath g L hg (j₀ + ((m + 1 : ℕ) : ZMod L) * c)
    have hcol_ne : col ≠ [] := by simp [col, colPath]; omega
    have hcol_ch : col.IsChain (staircaseC2 g L h c).Adj := by
      have hj := hext m (Nat.lt_succ_self m)
      simpa [col, colPath, ZMod.natCast_zmod_val] using isChain_vert_C2 (c := c) hg hh hhL 0 g
        (j₀ + ((m + 1 : ℕ) : ZMod L) * c).val (by omega) (j₀ + ((m + 1 : ℕ) : ZMod L) * c).val_lt
        (fun i _ ↦ by simp only [zero_add]; have := swapCol_lt hh i; omega)
    have hcol_hd : col.head hcol_ne = (⟨0, by omega⟩, j₀ + ((m + 1 : ℕ) : ZMod L) * c) := by
      simp [col, colPath, List.head_eq_getElem_zero, mkRow_eq hg (by omega : 0 < g)]
    have hcol_lt : col.getLast hcol_ne = (⟨g - 1, by omega⟩, j₀ + ((m + 1 : ℕ) : ZMod L) * c) := by
      rw [List.getLast_eq_getElem]; simp only [col, colPath, List.length_map, List.length_range,
        List.getElem_map, List.getElem_range, mkRow_eq hg (by omega : g - 1 < g)]
    have hnext : (staircaseC2 g L h c).Adj (col.getLast hcol_ne)
        (⟨0, by omega⟩, j₀ + ((m + 1 + 1 : ℕ) : ZMod L) * c) := by
      rw [hcol_lt, show j₀ + ((m + 1 + 1 : ℕ) : ZMod L) * c =
        (j₀ + ((m + 1 : ℕ) : ZMod L) * c) + c by push_cast; ring]; exact wrap_adj_C2 hg _
    rw [show extPath g L hg c j₀ (m + 1) = extPath g L hg c j₀ m ++ col by
      simp [extPath, col, List.range_succ, List.flatMap_append]]
    by_cases hm0 : extPath g L hg c j₀ m = []
    · rw [hm0, List.nil_append]
      exact ⟨hcol_ch, fun h ↦ absurd h hcol_ne, fun _ ↦ ⟨hcol_hd.symm ▸ hbr.empty_adj hm0, hnext⟩⟩
    · have hne' : extPath g L hg c j₀ m ++ col ≠ [] := by simp [hm0]
      exact ⟨isChain_append_of_adj hm0 hcol_ne hbr.isChain hcol_ch
          (hcol_hd.symm ▸ (hbr.nonempty_adj hm0).2), fun h ↦ absurd h hne', fun _ ↦
        ⟨by rw [List.head_append_of_ne_nil hm0]; exact (hbr.nonempty_adj hm0).1,
         by rw [List.getLast_append_of_ne_nil hne' hcol_ne]; exact hnext⟩⟩

private lemma mem_colPath {g L : ℕ} (hg : 3 ≤ g) (i : Fin g) (j : ZMod L) :
    (i, j) ∈ colPath g L hg j := by
  simp only [colPath, List.mem_map, List.mem_range]
  exact ⟨i.val, i.isLt, Prod.ext (mkRow_eq hg i.isLt) rfl⟩

/-! ### Case A (`d ≥ 3`) and Case B (`d = 1`) for `C₂` -/

private lemma staircaseC2_caseA {g L c : ℕ} (hg : 3 ≤ g) (hL : 3 ≤ L)
    (hodd_g : Odd g) (hodd_L : Odd L) (hd3 : 3 ≤ Nat.gcd c L) (hdg : Nat.gcd c L ≤ g) :
    ∃ φ : ZMod (g * L) ↪ Fin g × ZMod L,
      ∀ r : ZMod (g * L), (staircaseC2 g L (Nat.gcd c L) (c : ZMod L)).Adj (φ r) (φ (r + 1)) := by
  have : NeZero L := ⟨by omega⟩
  set d := Nat.gcd c L; have hd_L : d ∣ L := Nat.gcd_dvd_right c L
  have hd_c : d ∣ c := Nat.gcd_dvd_left c L; have hdL : d ≤ L := Nat.le_of_dvd (by omega) hd_L
  have hodd_d : Odd d := hodd_L.of_dvd_nat hd_L
  set n := (d - 1) / 2; have hd_eq : d = 2 * n + 1 := by rcases hodd_d with ⟨t, ht⟩; omega
  set q := L / d; have hdq : d * q = L := Nat.mul_div_cancel' hd_L
  have hq_pos : 1 ≤ q := Nat.div_pos hdL (by omega)
  have hcop : Nat.Coprime (c / d) q := by
    have h := Nat.gcd_div hd_c hd_L; rw [Nat.div_self (by omega : 0 < d)] at h; exact h
  have hqc : ((q : ℕ) : ZMod L) * (c : ZMod L) = 0 := by
    rcases hd_c with ⟨c', hc'⟩
    have h0 : ((q * c : ℕ) : ZMod L) = 0 := by
      rw [hc', show q * (d * c') = L * c' by nlinarith, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    simpa using h0
  let P : ℕ → List (Fin g × ZMod L) := fun r ↦ extPath g L hg (c : ZMod L) (r : ZMod L) (q - 1)
  have hPbr : ∀ r < d, IsBridge (staircaseC2 g L d (c : ZMod L))
      (⟨g - 1, by omega⟩, (r : ZMod L)) (⟨0, by omega⟩, (r : ZMod L)) (P r) := fun r hr ↦ by
    have h := isBridge_extPath (h := d) (c := (c : ZMod L)) hg hL hd3 hdL (r : ZMod L) (q - 1)
      (fun t ht ↦ by
        by_contra hlt; rcases hd_c with ⟨c', hc'⟩
        have hval : ((r : ZMod L) + ((t + 1 : ℕ) : ZMod L) * (c : ZMod L)).val = r := by
          rw [← Nat.mod_eq_of_lt (lt_of_not_ge hlt), show (r : ZMod L) +
              ((t + 1 : ℕ) : ZMod L) * (c : ZMod L) = ((r + (t + 1) * c : ℕ) : ZMod L) by
              push_cast; rfl, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd_L, hc',
            show r + (t + 1) * (d * c') = r + d * ((t + 1) * c') by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have h0 : ((t + 1 : ℕ) : ZMod L) * (c : ZMod L) = 0 := by
          have h1 := congrArg (fun x : ℕ ↦ (x : ZMod L)) hval
          rw [ZMod.natCast_zmod_val] at h1; linear_combination h1
        have hdvd : L ∣ (t + 1) * c := (ZMod.natCast_eq_zero_iff _ L).1 (by simpa using h0)
        have hdvd' : q ∣ (t + 1) * c' := (Nat.mul_dvd_mul_iff_left (by omega : 0 < d)).1
          (by rwa [hdq, show d * ((t + 1) * c') = (t + 1) * c by rw [hc']; ring])
        have hc'q : Nat.Coprime c' q := by
          rwa [show c / d = c' by rw [hc', Nat.mul_div_cancel_left _ (by omega)]] at hcop
        have := Nat.le_of_dvd (by omega) (hc'q.symm.dvd_of_dvd_mul_right hdvd'); omega)
    rwa [show (r : ZMod L) + ((q - 1 + 1 : ℕ) : ZMod L) * (c : ZMod L) = (r : ZMod L) by
      rw [show q - 1 + 1 = q by omega, hqc, add_zero]] at h
  let strand : Fin d → List (Fin g × ZMod L) := fun u ↦
    if u.val = 0 then strandTop g L hg
    else if u.val < n then (strandDiag g L (2 * u.val - 1) hg).reverse
    else if u.val = n then strandBot g L d hg else if u.val = n + 1 then strandSnake g L d hg
    else strandDiag g L (2 * (2 * n - u.val)) hg
  let conn : Fin d → List (Fin g × ZMod L) := fun u ↦
    if u.val < n then (P (2 * u.val + 1)).reverse
    else if u.val = n then P (d - 1) else P (2 * (2 * n - u.val))
  let startV : Fin d → Fin g × ZMod L := fun u ↦
    if u.val = 0 then (⟨0, by omega⟩, 0)
    else if u.val ≤ n then (⟨g - 1, by omega⟩, ((2 * u.val - 1 : ℕ) : ZMod L))
    else (⟨0, by omega⟩, ((2 * (2 * n - u.val) + 2 : ℕ) : ZMod L))
  let midV : Fin d → Fin g × ZMod L := fun u ↦
    if u.val < n then (⟨0, by omega⟩, ((2 * u.val + 1 : ℕ) : ZMod L))
    else if u.val = n then (⟨g - 1, by omega⟩, ((d - 1 : ℕ) : ZMod L))
    else (⟨g - 1, by omega⟩, ((2 * (2 * n - u.val) : ℕ) : ZMod L))
  have hstrand_ok : ∀ u : Fin d, ∃ hne : strand u ≠ [],
      (strand u).IsChain (staircaseC2 g L d (c : ZMod L)).Adj ∧
      (strand u).head hne = startV u ∧ (strand u).getLast hne = midV u ∧
      (strand u).length + (if u.val = 0 then g else 0) + (if u.val = n then g else 0) =
        (g + 2) + (if u.val = n + 1 then 2 * g - 2 * d else 0) := fun u ↦ by
    have hu := u.isLt; dsimp only [strand, startV, midV]
    by_cases h0 : u.val = 0
    · simp only [h0, ↓reduceIte, show (0 : ℕ) < n by omega, show (0 : ℕ) ≠ n by omega,
        show (0 : ℕ) ≠ n + 1 by omega]
      exact ⟨by simp [strandTop], strandTop_isChain hg hL, rfl, by simp [strandTop],
        by simp [strandTop]; omega⟩
    · by_cases hlt : u.val < n
      · obtain ⟨hne, hlen, hch, hhd, hlt'⟩ :=
          strandDiag_props (c := (c : ZMod L)) (r := 2 * u.val - 1) hg hL hd3 hdg hdL (by omega)
        simp only [h0, hlt, le_of_lt hlt, ↓reduceIte, show u.val ≠ n by omega,
          show u.val ≠ n + 1 by omega]
        exact ⟨List.reverse_ne_nil_iff.2 hne, List.isChain_reverse.2 (hch.imp fun _ _ h ↦ h.symm),
          by rw [List.head_reverse, hlt'],
          by rw [List.getLast_reverse, hhd, show 2 * u.val - 1 + 2 = 2 * u.val + 1 by omega],
          by rw [List.length_reverse, hlen]⟩
      · by_cases hn : u.val = n
        · simp only [h0, hlt, ↓reduceIte]
          simp only [hn, le_rfl, ↓reduceIte, show n ≠ n + 1 by omega]
          exact ⟨by simp [strandBot], strandBot_isChain hg hL hd3 hdg hodd_g hodd_d,
            by simp [strandBot, show d - 2 = 2 * n - 1 by omega], rfl, by simp [strandBot]; omega⟩
        · by_cases hn1 : u.val = n + 1
          · obtain ⟨hne, hlen, hch, hhd, hlt'⟩ :=
              strandSnake_props (c := (c : ZMod L)) hg hL hd3 hdg hdL hodd_g hodd_d
            simp only [h0, hlt, hn, show ¬ (u.val ≤ n) by omega, ↓reduceIte]
            simp only [hn1, ↓reduceIte]
            exact ⟨hne, hch, by rw [hhd, show 2 * (2 * n - (n + 1)) + 2 = d - 1 by omega],
              by rw [hlt', show 2 * (2 * n - (n + 1)) = d - 3 by omega], by rw [hlen]; omega⟩
          · obtain ⟨hne, hlen, hch, hhd, hlt'⟩ := strandDiag_props (c := (c : ZMod L))
              (r := 2 * (2 * n - u.val)) hg hL hd3 hdg hdL (by omega)
            simp only [h0, hlt, hn, hn1, show ¬ (u.val ≤ n) by omega, ↓reduceIte]
            exact ⟨hne, hch, hhd, hlt', by rw [hlen]⟩
  have hbr : ∀ u : Fin d, IsBridge (staircaseC2 g L d (c : ZMod L)) (midV u)
      (startV ⟨(u.val + 1) % d, Nat.mod_lt _ (by omega)⟩) (conn u) := fun u ↦ by
    have hu := u.isLt; dsimp only [midV, startV, conn]
    by_cases hlt' : u.val < n
    · simp only [hlt', ↓reduceIte, Nat.mod_eq_of_lt (by omega : u.val + 1 < d),
        show u.val + 1 ≠ 0 by omega, show u.val + 1 ≤ n by omega,
        show 2 * (u.val + 1) - 1 = 2 * u.val + 1 by omega]
      exact (hPbr (2 * u.val + 1) (by omega)).reverse
    · by_cases hn : u.val = n
      · simp only [hlt', ↓reduceIte]; simp only [hn, ↓reduceIte,
          Nat.mod_eq_of_lt (by omega : n + 1 < d), show n + 1 ≠ 0 by omega,
          show ¬ (n + 1 ≤ n) by omega, show 2 * (2 * n - (n + 1)) + 2 = d - 1 by omega]
        exact hPbr (d - 1) (by omega)
      · simp only [hlt', hn, ↓reduceIte]
        by_cases hlast : u.val = 2 * n
        · simp only [hlast, show 2 * n + 1 = d by omega, Nat.mod_self, ↓reduceIte,
            show 2 * (2 * n - 2 * n) = 0 by omega]; simpa using hPbr 0 (by omega)
        · simp only [Nat.mod_eq_of_lt (by omega : u.val + 1 < d), show u.val + 1 ≠ 0 by omega,
            show ¬ (u.val + 1 ≤ n) by omega, ↓reduceIte,
            show 2 * (2 * n - (u.val + 1)) + 2 = 2 * (2 * n - u.val) by omega]
          exact hPbr (2 * (2 * n - u.val)) (by omega)
  refine embedding_of_blocks (by omega) (by nlinarith)
    (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]) strand conn startV midV
    (fun u ↦ (hstrand_ok u).1) (fun u ↦ (hstrand_ok u).2.1)
    (fun u ↦ (hstrand_ok u).2.2.1) (fun u ↦ (hstrand_ok u).2.2.2.1) hbr ?_ ?_
  · rw [Finset.sum_add_distrib]
    have hconn_len : ∑ u : Fin d, (conn u).length = d * ((q - 1) * g) := by
      simp [show ∀ u : Fin d, (conn u).length = (q - 1) * g from fun u ↦ by
        simp only [conn]; split_ifs <;> simp [P, extPath_length]]
    have h1 : ∀ u : Fin d, (strand u).length + (if u = ⟨0, by omega⟩ then g else 0) +
        (if u = ⟨n, by omega⟩ then g else 0) =
        (g + 2) + (if u = ⟨n + 1, by omega⟩ then 2 * g - 2 * d else 0) := fun u ↦ by
      have h := (hstrand_ok u).2.2.2.2; simp only [Fin.ext_iff] at h ⊢; exact h
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ ↦ h1 u)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hstr_len : ∑ u : Fin d, (strand u).length = d * g := by omega
    have hdq' : d * (q - 1) + d = L := by
      rw [← hdq, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
    rw [hstr_len, hconn_len]; nlinarith
  · intro v
    by_cases hv : v.2.val < d
    · rcases mem_box_strands hg hL hd3 hdg hodd_g hodd_d v hv with hT | hB | hS | ⟨r, hr, hD⟩
      · exact ⟨⟨0, by omega⟩, Or.inl (by simpa [strand] using hT)⟩
      · exact ⟨⟨n, by omega⟩, Or.inl (by
          simp only [strand, show n ≠ 0 by omega, lt_irrefl, ↓reduceIte]; exact hB)⟩
      · exact ⟨⟨n + 1, by omega⟩, Or.inl (by
          simp only [strand, show n + 1 ≠ 0 by omega, show ¬ (n + 1 < n) by omega,
            show n + 1 ≠ n by omega, ↓reduceIte]; exact hS)⟩
      · by_cases hodd_r : Odd r
        · rcases hodd_r with ⟨t, rfl⟩
          exact ⟨⟨t + 1, by omega⟩, Or.inl (by
            simp only [strand, show t + 1 ≠ 0 by omega, show t + 1 < n by omega, ↓reduceIte,
              show 2 * (t + 1) - 1 = 2 * t + 1 by omega, List.mem_reverse]; exact hD)⟩
        · obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.1 hodd_r
          exact ⟨⟨2 * n - t, by omega⟩, Or.inl (by
            simp only [strand, show 2 * n - t ≠ 0 by omega, show ¬ (2 * n - t < n) by omega,
              show 2 * n - t ≠ n by omega, show 2 * n - t ≠ n + 1 by omega, ↓reduceIte,
              show 2 * (2 * n - (2 * n - t)) = t + t by omega]; exact hD)⟩
    · set r := v.2.val % d; have hr : r < d := Nat.mod_lt _ (by omega)
      set m := v.2.val / d; have hm : d * m + r = v.2.val := Nat.div_add_mod v.2.val d
      obtain ⟨u_inv, hu_inv⟩ := (ZMod.isUnit_iff_coprime (c / d) q).2 hcop
      have : NeZero q := ⟨by omega⟩
      let s : ℕ := ((m : ZMod q) * (↑u_inv⁻¹ : ZMod q)).val
      have hs_lt : s < q := ((m : ZMod q) * (↑u_inv⁻¹ : ZMod q)).val_lt
      have hs_eq : (r : ZMod L) + (s : ZMod L) * (c : ZMod L) = v.2 := by
        have hq_mod : (s * (c / d)) % q = m % q := (ZMod.natCast_eq_natCast_iff' _ _ q).1 (by
          simp only [s, Nat.cast_mul, ZMod.natCast_zmod_val, ← hu_inv, mul_assoc, Units.inv_mul,
            mul_one])
        have hL_mod : (s * c) % L = (d * m) % L := by
          have hsc_eq : s * c = d * (s * (c / d)) := by
            calc s * c = s * (d * (c / d)) := by rw [Nat.mul_div_cancel' hd_c]
              _ = d * (s * (c / d)) := by ring
          rw [← hdq, hsc_eq, Nat.mul_mod_mul_left, hq_mod, ← Nat.mul_mod_mul_left]
        have hsc : (s : ZMod L) * (c : ZMod L) = ((d * m : ℕ) : ZMod L) := by
          simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' _ _ L).2 hL_mod
        rw [hsc, ← Nat.cast_add, add_comm, hm, ZMod.natCast_zmod_val]
      have hs_pos : 1 ≤ s := by
        by_contra h0; rw [show s = 0 by omega, Nat.cast_zero, zero_mul, add_zero] at hs_eq
        have hvv := congrArg ZMod.val hs_eq; rw [ZMod.val_natCast_of_lt (by omega)] at hvv; omega
      have hvP : v ∈ P r := by
        simp only [P, extPath, List.mem_flatMap, List.mem_range]
        exact ⟨s - 1, by omega, by
          rw [show s - 1 + 1 = s by omega, hs_eq]; exact mem_colPath hg _ _⟩
      by_cases hrodd : Odd r
      · rcases hrodd with ⟨t, ht⟩
        exact ⟨⟨t, by omega⟩, Or.inr (by
          simp only [conn, show t < n by omega, ↓reduceIte, ← ht, List.mem_reverse]; exact hvP)⟩
      · by_cases hrd1 : r = d - 1
        · exact ⟨⟨n, by omega⟩, Or.inr (by
            simp only [conn, lt_irrefl, ↓reduceIte, ← hrd1]; exact hvP)⟩
        · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.1 hrodd
          exact ⟨⟨2 * n - t, by omega⟩, Or.inr (by
            simp only [conn, show ¬ (2 * n - t < n) by omega, show 2 * n - t ≠ n by omega,
              ↓reduceIte, show 2 * (2 * n - (2 * n - t)) = r by omega]; exact hvP)⟩

private lemma staircaseC2_caseB {g L c k : ℕ} (hg : 3 ≤ g) (hL : 3 ≤ L)
    (hodd_g : Odd g) (hk1 : 1 ≤ k) (hk2 : 2 * k < L) (hkc : (k : ZMod L) * (c : ZMod L) = 1) :
    ∃ φ : ZMod (g * L) ↪ Fin g × ZMod L,
      ∀ r : ZMod (g * L), (staircaseC2 g L 3 (c : ZMod L)).Adj (φ r) (φ (r + 1)) := by
  have : NeZero L := ⟨by omega⟩; have : Fact (1 < L) := ⟨by omega⟩
  have hodd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hmul_c_inj : ∀ t : ℕ, t < L → t ≠ 0 → t ≠ k → t ≠ 2 * k →
      3 ≤ ((t : ZMod L) * (c : ZMod L)).val := fun t ht h0 h1 h2 ↦ by
    by_contra hlt; set s := ((t : ZMod L) * (c : ZMod L)).val
    have hts : (t : ZMod L) = ((s * k : ℕ) : ZMod L) := by
      push_cast; simp only [s, ZMod.natCast_zmod_val]; linear_combination -(t : ZMod L) * hkc
    have hv := congrArg ZMod.val hts
    rw [ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt (by nlinarith)] at hv
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with hs | hs | hs <;> (rw [hs] at hv; omega)
  let A := extPath g L hg (c : ZMod L) 0 (k - 1)
  let B := extPath g L hg (c : ZMod L) 1 (k - 1)
  let C := extPath g L hg (c : ZMod L) 2 (L - 2 * k - 1)
  have h2eq : (2 : ZMod L) = ((2 * k : ℕ) : ZMod L) * (c : ZMod L) := by
    push_cast; linear_combination -2 * hkc
  have hbridge : ∀ (j₀ j₁ : ZMod L) (s m : ℕ), j₀ = (s : ZMod L) * (c : ZMod L) →
      j₁ = ((s + m + 1 : ℕ) : ZMod L) * (c : ZMod L) → s + m < L →
      (∀ t < m, s + t + 1 ≠ 0 ∧ s + t + 1 ≠ k ∧ s + t + 1 ≠ 2 * k) →
      IsBridge (staircaseC2 g L 3 (c : ZMod L)) (⟨g - 1, by omega⟩, j₀) (⟨0, by omega⟩, j₁)
        (extPath g L hg (c : ZMod L) j₀ m) := fun j₀ j₁ s m hj₀ hj₁ hsm hne ↦ by
    have h := isBridge_extPath (h := 3) (c := (c : ZMod L)) hg hL le_rfl hL j₀ m (fun t ht ↦ by
      rw [hj₀, show (s : ZMod L) * (c : ZMod L) + ((t + 1 : ℕ) : ZMod L) * (c : ZMod L) =
          ((s + t + 1 : ℕ) : ZMod L) * (c : ZMod L) by push_cast; ring]
      exact hmul_c_inj (s + t + 1) (by omega) (hne t ht).1 (hne t ht).2.1 (hne t ht).2.2)
    rwa [show j₀ + ((m + 1 : ℕ) : ZMod L) * (c : ZMod L) = j₁ by
      rw [hj₀, hj₁]; push_cast; ring] at h
  have hAbr := hbridge 0 1 0 (k - 1) (by simp) (by rw [show 0 + (k - 1) + 1 = k by omega, hkc])
    (by omega) (fun t ht ↦ by omega)
  have hBbr := hbridge 1 2 k (k - 1) hkc.symm
    (by rw [show k + (k - 1) + 1 = 2 * k by omega, h2eq]) (by omega) (fun t ht ↦ by omega)
  have hCbr := hbridge 2 0 (2 * k) (L - 2 * k - 1) h2eq
    (by rw [show 2 * k + (L - 2 * k - 1) + 1 = L by omega, ZMod.natCast_self, zero_mul])
    (by omega) (fun t _ ↦ by omega)
  obtain ⟨hsn_ne, hsn_len, hsn_ch, _, hsn_lt⟩ :=
    strandSnake_props (h := 3) (c := (c : ZMod L)) hg hL le_rfl hg hL hodd_g hodd3
  let strand : Fin 3 → List (Fin g × ZMod L) := fun u ↦ match u.val with
    | 0 => (strandTop g L hg).reverse
    | 1 => (strandBot g L 3 hg).reverse | _ => strandSnake g L 3 hg
  let conn : Fin 3 → List (Fin g × ZMod L) := fun u ↦ match u.val with
    | 0 => C.reverse | 1 => B | _ => A
  let startV : Fin 3 → Fin g × ZMod L := fun u ↦ match u.val with
    | 0 => (⟨0, by omega⟩, 1) | 1 => (⟨g - 1, by omega⟩, 2) | _ => (⟨0, by omega⟩, 2)
  let midV : Fin 3 → Fin g × ZMod L := fun u ↦ match u.val with
    | 0 => (⟨0, by omega⟩, 0) | 1 => (⟨g - 1, by omega⟩, 1) | _ => (⟨g - 1, by omega⟩, 0)
  refine embedding_of_blocks (by omega) (by nlinarith)
    (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]) strand conn startV midV
    (fun u ↦ by fin_cases u <;> simp [strand, strandTop, strandBot, hsn_ne])
    (fun u ↦ by
      fin_cases u
      · exact List.isChain_reverse.2 ((strandTop_isChain hg hL).imp fun _ _ h ↦ h.symm)
      · exact List.isChain_reverse.2
          ((strandBot_isChain hg hL le_rfl hg hodd_g hodd3).imp fun _ _ h ↦ h.symm)
      · exact hsn_ch)
    (fun u ↦ by fin_cases u <;> rfl)
    (fun u ↦ by
      fin_cases u
      · rfl
      · simp [strand, strandBot, midV]
      · simpa [strand, midV] using hsn_lt)
    (fun u ↦ by fin_cases u <;> first | exact hCbr.reverse | exact hBbr | exact hAbr) ?_ ?_
  · rw [Fin.sum_univ_three]
    simp only [strand, conn, Fin.val_zero, Fin.val_one, Fin.val_two, List.length_reverse,
      strandTop, strandBot, List.length_cons, List.length_nil, hsn_len, A, B, C, extPath_length]
    have hsn3 : 3 * g - 2 * 3 + 2 + 4 = 3 * g := by omega
    have hL3' : (L - 2 * k - 1) + (k - 1) + (k - 1) + 3 = L := by omega
    nlinarith
  · intro v
    by_cases hv : v.2.val < 3
    · rcases mem_box_strands hg hL le_rfl hg hodd_g hodd3 v hv with hT | hB | hS | ⟨r, hr, _⟩
      · exact ⟨⟨0, by omega⟩, Or.inl (by simpa [strand] using hT)⟩
      · exact ⟨⟨1, by omega⟩, Or.inl (by simpa [strand] using hB)⟩
      · exact ⟨⟨2, by omega⟩, Or.inl (by simpa [strand] using hS)⟩
      · omega
    · let t : ℕ := (v.2 * (k : ZMod L)).val; have ht_lt : t < L := (v.2 * (k : ZMod L)).val_lt
      have htc : (t : ZMod L) * (c : ZMod L) = v.2 := by
        simp only [t, ZMod.natCast_zmod_val, mul_assoc, hkc, mul_one]
      have ht0 : t ≠ 0 := fun h0 ↦ by
        rw [h0, Nat.cast_zero, zero_mul] at htc; rw [← htc] at hv; simp at hv
      have htk : t ≠ k := fun h1 ↦ by rw [h1, hkc] at htc; rw [← htc, ZMod.val_one] at hv; omega
      have ht2k : t ≠ 2 * k := fun h2 ↦ by
        have hv2 : v.2 = ((2 : ℕ) : ZMod L) := by
          rw [← htc, h2]; push_cast; linear_combination 2 * hkc
        rw [hv2, ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hmem_ext : ∀ (j₀ : ZMod L) (s m : ℕ), j₀ = (s : ZMod L) * (c : ZMod L) → s < t →
          t - s - 1 < m → v ∈ extPath g L hg (c : ZMod L) j₀ m := fun j₀ s m hj₀ hst hlt ↦ by
        simp only [extPath, List.mem_flatMap, List.mem_range]
        exact ⟨t - s - 1, hlt, by
          rw [show j₀ + ((t - s - 1 + 1 : ℕ) : ZMod L) * (c : ZMod L) = v.2 by
            rw [hj₀, ← add_mul, ← Nat.cast_add, show s + (t - s - 1 + 1) = t by omega, htc]]
          exact mem_colPath hg _ _⟩
      by_cases h1 : t < k
      · exact ⟨⟨2, by omega⟩, Or.inr (by
          simpa [conn, A] using hmem_ext 0 0 (k - 1) (by simp) (by omega) (by omega))⟩
      · by_cases h2 : t < 2 * k
        · exact ⟨⟨1, by omega⟩, Or.inr (by
            simpa [conn, B] using hmem_ext 1 k (k - 1) hkc.symm (by omega) (by omega))⟩
        · exact ⟨⟨0, by omega⟩, Or.inr (by
            simpa [conn, C] using hmem_ext 2 (2 * k) (L - 2 * k - 1) h2eq (by omega) (by omega))⟩

/-- The `C_4`-staircase swap decomposes the twisted torus `twistedTorus g L (c : ZMod L)` into two
edge-disjoint Hamiltonian cycles `cycleGraph (g * L)`. -/
theorem twistedTorus_staircase_decomp {g L c : ℕ}
    (hodd_g : Odd g) (hg : 3 ≤ g) (hodd_L : Odd L) (hL : 3 ≤ L)
    (hh : max 3 (Nat.gcd c L) ≤ g)
    (hk : Nat.gcd c L = 1 → ∃ k : ℕ, 1 ≤ k ∧ 2 * k < L ∧ (k : ZMod L) * (c : ZMod L) = 1) :
    (twistedTorus g L (c : ZMod L)).HasHDecomposition (cycleGraph (g * L)) := by
  have : NeZero L := ⟨by omega⟩
  set d := Nat.gcd c L; set h := max 3 d; have hd_dvd : d ∣ L := Nat.gcd_dvd_right c L
  obtain ⟨φ₁, hφ₁⟩ := staircaseC1_hamiltonian hg hL (le_max_left 3 d)
    (max_le hL (Nat.le_of_dvd (by omega) hd_dvd))
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ : ZMod (g * L) ↪ Fin g × ZMod L,
      ∀ r : ZMod (g * L), (staircaseC2 g L h (c : ZMod L)).Adj (φ r) (φ (r + 1)) := by
    by_cases hd1 : d = 1
    · rw [show h = 3 by simp [h, hd1]]
      obtain ⟨k, hk1, hk2, hkc⟩ := hk hd1; exact staircaseC2_caseB hg hL hodd_g hk1 hk2 hkc
    · have hd3 : 3 ≤ d := by rcases hodd_L.of_dvd_nat hd_dvd with ⟨t, ht⟩; omega
      rw [show h = d from max_eq_right hd3]
      exact staircaseC2_caseA hg hL hodd_g hodd_L hd3 (le_trans (le_max_right 3 d) hh)
  exact hasHDecomposition_of_two_disjoint_cycles
    (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]) (by nlinarith)
    (twistedTorus_deg4 hg) staircaseC1_le staircaseC2_le (staircaseC1_disjoint_C2 hg)
    φ₁ hφ₁ φ₂ hφ₂

/-! ### Hamiltonian Decomposition of 4-Regular and Consecutive Odd Circulants -/

private lemma circulant_pair_asymmetric {m a b : ℕ}
    (hm_odd : Odd m) (ha : 1 ≤ a) (ha_lt : 2 * a < m) (hb : 1 ≤ b)
    (hcop : Nat.gcd (Nat.gcd a b) m = 1) (hgt : Nat.gcd b m < Nat.gcd a m) :
    (circulantGraph m {a, b}).HasHDecomposition (cycleGraph m) := by
  set g := Nat.gcd a m; set d_b := Nat.gcd b m
  have hg_a : g ∣ a := Nat.gcd_dvd_left a m; have hg_m : g ∣ m := Nat.gcd_dvd_right a m
  have hodd_g : Odd g := hm_odd.of_dvd_nat hg_m
  have hg3 : 3 ≤ g := by
    have : 1 ≤ d_b := Nat.gcd_pos_of_pos_right b (by omega); rcases hodd_g with ⟨t, ht⟩; omega
  set L := m / g; have hgm : g * L = m := Nat.mul_div_cancel' hg_m
  have hodd_L : Odd L := hm_odd.of_dvd_nat ⟨g, by rw [mul_comm]; exact hgm.symm⟩
  have hL3 : 3 ≤ L := by
    by_contra hlt; have hL1 : L = 1 := by rcases hodd_L with ⟨t, ht⟩; omega
    have := Nat.le_of_dvd (by omega) ((by nlinarith : m = g) ▸ hg_a); omega
  have : NeZero L := ⟨by omega⟩; have : NeZero m := ⟨by omega⟩; have : Fact (1 < L) := ⟨by omega⟩
  set a' := a / g; have ha'g : g * a' = a := Nat.mul_div_cancel' hg_a
  have ha'_cop : Nat.Coprime a' L := by
    have h := Nat.gcd_div hg_a hg_m; rw [Nat.div_self (by omega : 0 < g)] at h; exact h
  have hbg_cop : Nat.Coprime b g := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd
    (Nat.dvd_gcd ((Nat.gcd_dvd_right b g).trans hg_a) (Nat.gcd_dvd_left b g))
    ((Nat.gcd_dvd_right b g).trans hg_m))
  obtain ⟨u_a', hu_a'⟩ := (ZMod.isUnit_iff_coprime a' L).2 ha'_cop
  let c₁ : ℕ := ((b : ZMod L) * (↑u_a'⁻¹ : ZMod L)).val
  have hc₁_lt : c₁ < L := ((b : ZMod L) * (↑u_a'⁻¹ : ZMod L)).val_lt
  have hmod : (c₁ * a') % L = b % L := (ZMod.natCast_eq_natCast_iff' _ _ L).1 (by
    simp only [c₁, Nat.cast_mul, ZMod.natCast_zmod_val, ← hu_a', mul_assoc, Units.inv_mul, mul_one])
  have hc₁_gcd : Nat.gcd c₁ L = d_b := by
    calc Nat.gcd c₁ L = Nat.gcd (c₁ * a') L := (ha'_cop.gcd_mul_right_cancel c₁).symm
      _ = Nat.gcd ((c₁ * a') % L) L := by rw [Nat.gcd_comm, Nat.gcd_rec]
      _ = Nat.gcd (b % L) L := by rw [hmod]
      _ = Nat.gcd b L := by rw [← Nat.gcd_rec, Nat.gcd_comm]
      _ = Nat.gcd b (g * L) := (hbg_cop.symm.gcd_mul_left_cancel_right L).symm
      _ = d_b := by rw [hgm]
  have hgb_eq : (g : ZMod m) * (b : ZMod m) = (c₁ : ZMod m) * (a : ZMod m) := by
    have hm_mod : (g * b) % m = (c₁ * a) % m := by
      rw [← hgm, show c₁ * a = g * (c₁ * a') by rw [← ha'g]; ring,
        Nat.mul_mod_mul_left, ← hmod, ← Nat.mul_mod_mul_left]
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' _ _ m).2 hm_mod
  have hLa : (L : ZMod m) * (a : ZMod m) = 0 := by
    have hmul : L * (g * a') = m * a' := by nlinarith
    have h0 : ((L * a : ℕ) : ZMod m) = 0 := by
      rw [← ha'g, hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    simpa using h0
  have hchoose : ∃ (c : ℕ) (b_z : ZMod m), (b_z = (b : ZMod m) ∨ b_z = -(b : ZMod m)) ∧
      (g : ZMod m) * b_z = (c : ZMod m) * (a : ZMod m) ∧ max 3 (Nat.gcd c L) ≤ g ∧
      (Nat.gcd c L = 1 → ∃ k : ℕ, 1 ≤ k ∧ 2 * k < L ∧ (k : ZMod L) * (c : ZMod L) = 1) := by
    by_cases hd1 : d_b = 1
    · have hc₁_cop : Nat.Coprime c₁ L := by rw [Nat.Coprime, hc₁_gcd, hd1]
      obtain ⟨uc, huc⟩ := (ZMod.isUnit_iff_coprime c₁ L).2 hc₁_cop
      let k₁ : ℕ := (↑uc⁻¹ : ZMod L).val; have hk₁_lt : k₁ < L := (↑uc⁻¹ : ZMod L).val_lt
      have hk₁_mul : (k₁ : ZMod L) * (c₁ : ZMod L) = 1 := by
        simp only [k₁, ZMod.natCast_zmod_val, ← huc, Units.inv_mul]
      have hk₁_pos : 1 ≤ k₁ := by
        by_contra h0; rw [show k₁ = 0 by omega, Nat.cast_zero, zero_mul] at hk₁_mul
        exact zmod_one_ne_zero hL3 hk₁_mul.symm
      by_cases h2k : 2 * k₁ < L
      · exact ⟨c₁, (b : ZMod m), Or.inl rfl, hgb_eq, by rw [hc₁_gcd]; omega,
          fun _ ↦ ⟨k₁, hk₁_pos, h2k, hk₁_mul⟩⟩
      · have : 1 ≤ c₁ := by
          by_contra h0; rw [show c₁ = 0 by omega, Nat.cast_zero, mul_zero] at hk₁_mul
          exact zmod_one_ne_zero hL3 hk₁_mul.symm
        have h2k_gt : L < 2 * k₁ := by rcases hodd_L with ⟨t, ht⟩; omega
        have hgcd_neg : Nat.gcd (L - c₁) L = 1 := Nat.eq_one_of_dvd_one (by
          rw [← hc₁_cop.gcd_eq_one]
          refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
          have h1 := Nat.gcd_dvd_left (L - c₁) L; have h2 := Nat.gcd_dvd_right (L - c₁) L
          exact (Nat.dvd_add_right h1).1 (by rwa [Nat.sub_add_cancel (le_of_lt hc₁_lt)]))
        exact ⟨L - c₁, -(b : ZMod m), Or.inr rfl,
          by rw [Nat.cast_sub (le_of_lt hc₁_lt), sub_mul, hLa, zero_sub, ← hgb_eq]; ring,
          by rw [hgcd_neg]; omega, fun _ ↦ ⟨L - k₁, by omega, by omega, by
            rw [Nat.cast_sub (le_of_lt hk₁_lt), Nat.cast_sub (le_of_lt hc₁_lt), ZMod.natCast_self,
              zero_sub, zero_sub, neg_mul_neg]; exact hk₁_mul⟩⟩
    · exact ⟨c₁, (b : ZMod m), Or.inl rfl, hgb_eq, by rw [hc₁_gcd]; omega,
        fun h ↦ absurd (hc₁_gcd ▸ h) hd1⟩
  obtain ⟨c, b_z, hbz_pm, hgbz, hh_le, hk_cond⟩ := hchoose
  have hmul_a_nat : ∀ n : ℕ, (((n : ZMod L).val : ZMod m) * (a : ZMod m)) =
      (n : ZMod m) * (a : ZMod m) := fun n ↦ by
    have heq : (n : ZMod m) = ((L * (n / L) : ℕ) : ZMod m) + (((n : ZMod L).val : ℕ) : ZMod m) := by
      rw [ZMod.val_natCast, ← Nat.cast_add, Nat.div_add_mod]
    have hmul := congrArg (· * (a : ZMod m)) heq
    rw [add_mul, Nat.cast_mul, mul_right_comm, hLa, zero_mul, zero_add] at hmul; exact hmul.symm
  have hmul_a_add : ∀ x y : ZMod L, (((x + y).val : ZMod m) * (a : ZMod m)) =
      (x.val : ZMod m) * (a : ZMod m) + (y.val : ZMod m) * (a : ZMod m) := fun x y ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add]
    rw [hmul_a_nat, Nat.cast_add, add_mul]
  let Φ : Fin g × ZMod L → ZMod m := fun p ↦ (p.1.val : ZMod m) * b_z + (p.2.val : ZMod m) * a
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq; dsimp [Φ] at heq
    have hred := congrArg (ZMod.castHom hg_m (ZMod g)) heq
    have ha0 : ZMod.castHom hg_m (ZMod g) (a : ZMod m) = 0 := by
      rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff a g).2 hg_a
    simp only [map_add, map_mul, map_natCast, ha0, mul_zero, add_zero] at hred
    have hbu : IsUnit (ZMod.castHom hg_m (ZMod g) b_z) := by
      rcases hbz_pm with rfl | rfl
      · rw [map_natCast]; exact (ZMod.isUnit_iff_coprime b g).2 hbg_cop
      · rw [map_neg, map_natCast]; exact ((ZMod.isUnit_iff_coprime b g).2 hbg_cop).neg
    have : NeZero g := ⟨by omega⟩
    have hi_eq : i₁ = i₂ := Fin.ext (by
      have hv := congrArg ZMod.val (hbu.mul_right_cancel hred)
      rwa [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at hv)
    subst hi_eq
    have hja : (j₁.val * a) % m = (j₂.val * a) % m := (ZMod.natCast_eq_natCast_iff' _ _ m).1
      (by simpa [Nat.cast_mul] using add_left_cancel heq)
    have hjL : (j₁.val * a') % L = (j₂.val * a') % L := Nat.mul_left_cancel (by omega : 0 < g) (by
      rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left, hgm,
        show g * (j₁.val * a') = j₁.val * a by rw [← ha'g]; ring,
        show g * (j₂.val * a') = j₂.val * a by rw [← ha'g]; ring]; exact hja)
    have hjeq : j₁ * (↑u_a' : ZMod L) = j₂ * (↑u_a' : ZMod L) := by
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu_a'] using
        (ZMod.natCast_eq_natCast_iff' _ _ L).2 hjL
    exact Prod.ext rfl (u_a'.isUnit.mul_right_cancel hjeq)
  have hΦ_bij := (Fintype.bijective_iff_injective_and_card Φ).2
    ⟨hΦ_inj, by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card, hgm]⟩
  have hΦ_h : ∀ p : Fin g × ZMod L, Φ (p.1, p.2 + 1) = Φ p + (a : ZMod m) := fun p ↦ by
    simp only [Φ, hmul_a_add, ZMod.val_one, Nat.cast_one, one_mul]; ring
  have hΦ_v : ∀ (i : ℕ) (hi : i + 1 < g) (j : ZMod L),
      Φ (⟨i + 1, hi⟩, j) = Φ (⟨i, by omega⟩, j) + b_z := fun i hi j ↦ by
    simp only [Φ, Nat.cast_add, Nat.cast_one]; ring
  have hΦ_w : ∀ j : ZMod L,
      Φ (⟨0, by omega⟩, j + (c : ZMod L)) = Φ (⟨g - 1, by omega⟩, j) + b_z := fun j ↦ by
    simp only [Φ, Nat.cast_zero, zero_mul, zero_add, hmul_a_add, hmul_a_nat, ← hgbz]
    have hg1 : ((g - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = (g : ZMod m) := by
      rw [← Nat.cast_add, show g - 1 + 1 = g by omega]
    push_cast at hg1; linear_combination -b_z * hg1
  have hstep_b : ∀ x y : ZMod m, (y - x = b_z ∨ x - y = b_z) ↔
      (y - x = (b : ZMod m) ∨ x - y = (b : ZMod m)) := fun x y ↦ by
    rcases hbz_pm with rfl | rfl
    · rfl
    · simp only [show ∀ u v : ZMod m, u - v = -(b : ZMod m) ↔ v - u = (b : ZMod m) from
        fun u v ↦ ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩, or_comm]
  have hrev : ∀ x y : Fin g × ZMod L, x ≠ y → (Φ y - Φ x = (a : ZMod m) ∨ Φ y - Φ x = b_z) →
      (twistedTorus g L (c : ZMod L)).Adj x y := fun x y hne h ↦ ⟨hne, by
    rcases h with h1 | h1
    · have hy : y = (x.1, x.2 + 1) := hΦ_inj (by rw [hΦ_h]; linear_combination h1)
      exact Or.inl ⟨by rw [hy], Or.inl (by rw [hy])⟩
    · by_cases hlt : x.1.val + 1 < g
      · have hy : y = (⟨x.1.val + 1, hlt⟩, x.2) :=
          hΦ_inj (by rw [hΦ_v x.1.val hlt x.2]; linear_combination h1)
        exact Or.inr (Or.inl ⟨by rw [hy], by rw [hy]⟩)
      · have hx1 : x = (⟨g - 1, by omega⟩, x.2) :=
          Prod.ext (Fin.ext (by dsimp; have := x.1.isLt; omega)) rfl
        have hy : y = (⟨0, by omega⟩, x.2 + (c : ZMod L)) :=
          hΦ_inj (by rw [hΦ_w x.2, ← hx1]; linear_combination h1)
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by have := x.1.isLt; omega, by rw [hy], by rw [hy]⟩)))⟩
  have hdir : ∀ x y : Fin g × ZMod L,
      (x.1 = y.1 ∧ y.2 = x.2 + 1) ∨ (x.1.val + 1 = y.1.val ∧ x.2 = y.2) ∨
        (x.1.val + 1 = g ∧ y.1.val = 0 ∧ y.2 = x.2 + (c : ZMod L)) →
      ∃ d ∈ ({a, b} : Set ℕ), Φ y - Φ x = (d : ZMod m) ∨ Φ x - Φ y = (d : ZMod m) := fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨a, Set.mem_insert a {b}, Or.inl
        (by rw [show y = (x.1, x.2 + 1) from Prod.ext h1.symm h2, hΦ_h]; ring)⟩
    · have hlt : x.1.val + 1 < g := by have := y.1.isLt; omega
      exact ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b), (hstep_b _ _).1 (Or.inl (by
        rw [show y = (⟨x.1.val + 1, hlt⟩, x.2) from Prod.ext (Fin.ext h1.symm) h2.symm,
          hΦ_v x.1.val hlt x.2]; ring))⟩
    · exact ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b), (hstep_b _ _).1 (Or.inl (by
        have hx : x = (⟨g - 1, by omega⟩, x.2) := Prod.ext (Fin.ext (by dsimp; omega)) rfl
        rw [show y = (⟨0, by omega⟩, x.2 + (c : ZMod L)) from Prod.ext (Fin.ext h2) h3,
          hΦ_w x.2, ← hx]; ring))⟩
  let eG : twistedTorus g L (c : ZMod L) ≃g circulantGraph m {a, b} :=
    { toEquiv := Equiv.ofBijective Φ hΦ_bij
      map_rel_iff' := fun {u v} ↦ by
        change (circulantGraph m {a, b}).Adj (Φ u) (Φ v) ↔ (twistedTorus g L (c : ZMod L)).Adj u v
        rw [circulantGraph_adj]
        refine ⟨fun ⟨hne, d, hd, hdiff⟩ ↦ ?_, fun ⟨huv, hrel⟩ ↦ ⟨fun h ↦ huv (hΦ_inj h), ?_⟩⟩
        · have huv : u ≠ v := fun h ↦ hne (congrArg Φ h)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
          rcases hd with rfl | rfl
          · exact hdiff.elim (fun h ↦ hrev u v huv (Or.inl h))
              (fun h ↦ (hrev v u huv.symm (Or.inl h)).symm)
          · exact ((hstep_b _ _).2 hdiff).elim (fun h ↦ hrev u v huv (Or.inr h))
              (fun h ↦ (hrev v u huv.symm (Or.inr h)).symm)
        · rcases hrel with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact hdir u v (Or.inl ⟨h1, h2⟩)
          · rcases hdir v u (Or.inl ⟨h1.symm, h2⟩) with ⟨d, hd, h⟩; exact ⟨d, hd, h.symm⟩
          · exact hdir u v (Or.inr (Or.inl ⟨h1, h2⟩))
          · rcases hdir v u (Or.inr (Or.inl ⟨h1, h2.symm⟩)) with ⟨d, hd, h⟩; exact ⟨d, hd, h.symm⟩
          · exact hdir u v (Or.inr (Or.inr ⟨h1, h2, h3⟩))
          · rcases hdir v u (Or.inr (Or.inr ⟨h1, h2, h3⟩)) with ⟨d, hd, h⟩; exact ⟨d, hd, h.symm⟩ }
  have htor := twistedTorus_staircase_decomp hodd_g hg3 hodd_L hL3 hh_le hk_cond
  rw [hgm] at htor; exact htor.congr eG Iso.refl

/-- Every connected 4-regular odd circulant `Cay(ZMod m, {a, b})` with `1 ≤ a < b`, `2 * b < m`,
and `gcd(a, b, m) = 1` decomposes into two Hamiltonian cycles `cycleGraph m`. -/
theorem circulant_pair_hasHDecomposition {m a b : ℕ}
    (hm_odd : Odd m) (ha : 1 ≤ a) (hab : a < b) (hb : 2 * b < m)
    (hcop : Nat.gcd (Nat.gcd a b) m = 1) :
    (circulantGraph m {a, b}).HasHDecomposition (cycleGraph m) := by
  by_cases h1 : Nat.gcd a m = 1 ∧ Nat.gcd b m = 1
  · rw [show ({a, b} : Set ℕ) = {a} ∪ {b} from rfl, circulantGraph_union]
    exact hasHDecomposition_sup_of_disjoint
      (circulantGraph_disjoint (fun d hd ↦ by rw [Set.mem_singleton_iff.1 hd]; omega)
        (fun d hd ↦ by rw [Set.mem_singleton_iff.1 hd]; omega)
        (Set.disjoint_singleton.2 (by omega)))
      (circulantGraph_singleton_hasHDecomposition (by omega) h1.1)
      (circulantGraph_singleton_hasHDecomposition (by omega) h1.2)
  · have hgcd_ab : Nat.gcd (Nat.gcd a m) (Nat.gcd b m) = 1 := by
      rw [Nat.gcd_assoc a m, Nat.gcd_left_comm m b m, Nat.gcd_self, ← Nat.gcd_assoc]; exact hcop
    have hne : Nat.gcd a m ≠ Nat.gcd b m := fun heq ↦ by
      rw [heq, Nat.gcd_self] at hgcd_ab; exact h1 ⟨heq.trans hgcd_ab, hgcd_ab⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.pair_comm a b]
      exact circulant_pair_asymmetric hm_odd (by omega) hb ha (by rwa [Nat.gcd_comm b a]) hlt
    · exact circulant_pair_asymmetric hm_odd ha (by omega) (by omega) hcop hgt

/-- For every odd `m ≥ 3` and every `0 ≤ R` with `2 * R < m`, the consecutive-step circulant
`Cay(ZMod m, Set.Icc 1 R)` admits a Hamiltonian decomposition into `cycleGraph m`. -/
theorem circulant_prefix_hasHDecomposition {m R : ℕ}
    (hm_odd : Odd m) (hm : 3 ≤ m) (hR : 2 * R < m) :
    (circulantGraph m (Set.Icc 1 R)).HasHDecomposition (cycleGraph m) := by
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    rcases R with _ | _ | r
    · rw [Set.Icc_eq_empty (by omega), circulantGraph_empty]; exact hasHDecomposition_bot
    · rw [Set.Icc_self]
      exact circulantGraph_singleton_hasHDecomposition hm (Nat.coprime_one_left m)
    · rw [show Set.Icc 1 (r + 2) = Set.Icc 1 r ∪ {r + 1, r + 2} by
        ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega, circulantGraph_union]
      have hdisj := circulantGraph_disjoint (N := m) (S := Set.Icc 1 r) (T := {r + 1, r + 2})
        (fun d hd ↦ by simp only [Set.mem_Icc] at hd; omega)
        (fun d hd ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd; omega)
        (Set.disjoint_left.2 fun d hd1 hd2 ↦ by
          simp only [Set.mem_Icc] at hd1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd2; omega)
      have hcop : Nat.gcd (Nat.gcd (r + 1) (r + 2)) m = 1 := by
        rw [Nat.coprime_self_add_right.2 (Nat.coprime_one_right (r + 1)), Nat.gcd_one_left]
      exact hasHDecomposition_sup_of_disjoint hdisj (ih r (by omega) (by omega))
        (circulant_pair_hasHDecomposition hm_odd (by omega) (by omega) hR hcop)

end PaperLib.SimpleGraph
