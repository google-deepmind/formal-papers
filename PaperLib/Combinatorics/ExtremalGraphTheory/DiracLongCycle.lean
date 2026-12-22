module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Dirac's Long Cycle Theorem and Erdős–Gallai Hamiltonian Paths

This module establishes classical extremal cycle and path theorems for finite simple graphs
under standard Lean axioms:

1. **Kopylov–Woodall–Dirac path-to-cycle theorem**
   (`SimpleGraph.exists_isCycle_length_ge_min_of_isPath_of_isVertexConnected_two`):
   in a 2-connected finite graph, every simple path `p` of length at least `2` yields a cycle
   of length at least `min (p.length + 1) (d_p(u) + d_p(v))`, where `d_p(u)` and `d_p(v)`
   count neighbors of the endpoints of `p` lying on `p`.
2. **Dirac's long cycle theorem with one exceptional vertex**
   (`SimpleGraph.exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one`) and
   **Dirac's long cycle theorem (1952)**
   (`SimpleGraph.exists_isCycle_length_ge_min_of_isVertexConnected_two`), together with
   `SimpleGraph.IsLongCycleFree` contrapositives.
3. **Erdős–Gallai Hamiltonian path from a non-isolated vertex (1959)**
   (`SimpleGraph.exists_isHamiltonian_walk_from_of_degree_ge`).
4. Concrete sharpness and non-vacuity witnesses on finite graphs.

## References

* Xiamiao Zhao, Mei Lu, *Generalized Turán problems for a matching and long cycles*,
  arXiv:2412.18853 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Walk, subpath, and cycle-gluing helpers -/

private theorem mem_support_reverse_iff {a b : V} {P : G.Walk a b} {z : V} :
    z ∈ P.reverse.support ↔ z ∈ P.support := by rw [Walk.support_reverse, List.mem_reverse]

private theorem mem_support_append_iff {a b c : V} {P : G.Walk a b} {Q : G.Walk b c} {z : V} :
    z ∈ (P.append Q).support ↔ z ∈ P.support ∨ z ∈ Q.support := by
  rw [Walk.support_append, List.mem_append]
  refine ⟨fun h ↦ h.imp id List.mem_of_mem_tail, fun h ↦ h.elim Or.inl fun hzQ ↦ ?_⟩
  have hQ : Q.support = b :: Q.support.tail := by cases Q <;> simp
  rw [hQ, List.mem_cons] at hzQ; exact hzQ.elim (fun h ↦ Or.inl (h ▸ Walk.end_mem_support P)) Or.inr

private theorem isPath_append_of_inter {a b c : V} {P : G.Walk a b} {Q : G.Walk b c}
    (hP : P.IsPath) (hQ : Q.IsPath) (hinter : ∀ z, z ∈ P.support → z ∈ Q.support → z = b) :
    (P.append Q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hP.support_nodup, hQ.support_nodup.tail, fun z hzP w hwQ hzw ↦ ?_⟩
  subst hzw; exact hQ.start_notMem_tail_support (hinter z hzP (List.mem_of_mem_tail hwQ) ▸ hwQ)

private theorem isPath_concat_of_notMem {a b c : V} {P : G.Walk a b}
    (hP : P.IsPath) (hbc : G.Adj b c) (hc : c ∉ P.support) : (P.concat hbc).IsPath := by
  rw [Walk.concat_eq_append]
  refine isPath_append_of_inter hP (Walk.IsPath.cons Walk.IsPath.nil (by simp [hbc.ne]))
    fun z hzP hzQ ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hzQ
      exact hzQ.elim id fun h ↦ absurd (h ▸ hzP) hc

private theorem length_eq_one_of_mem_edges_endpoints {x y : V} {P : G.Walk x y}
    (hP : P.IsPath) (he : s(x, y) ∈ P.edges) : P.length = 1 := by
  cases P with
  | nil => simp at he
  | @cons _ w _ h P' =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with hxy | he'
    · rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · cases P' with
        | nil => simp
        | cons _ P'' =>
          have hnd := hP.of_cons.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact absurd (Walk.end_mem_support P'') hnd.1
      · exact absurd rfl h.ne
    · have hnd := hP.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact absurd (Walk.fst_mem_support_of_mem_edges P' he') hnd.1

private theorem isCycle_append_reverse_of_disjoint_internal {x y : V} {P Q : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) (hxy : x ≠ y)
    (hdisj : ∀ z, z ∈ P.support → z ∈ Q.support → z = x ∨ z = y)
    (hlen : 3 ≤ P.length + Q.length) : (P.append Q.reverse).IsCycle := by
  have hQrev : Q.reverse.IsPath := hQ.reverse
  have htrail : (P.append Q.reverse).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨hP.isTrail.edges_nodup, hQrev.isTrail.edges_nodup, fun e heP e' heQ heq ↦ ?_⟩
    subst heq; rw [Walk.edges_reverse, List.mem_reverse] at heQ
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (Walk.adj_of_mem_edges P heP).ne
      have hse : s(a, b) = s(x, y) := by
        rcases hdisj a (Walk.fst_mem_support_of_mem_edges P heP)
            (Walk.fst_mem_support_of_mem_edges Q heQ) with rfl | rfl <;>
        rcases hdisj b (Walk.snd_mem_support_of_mem_edges P heP)
            (Walk.snd_mem_support_of_mem_edges Q heQ) with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      rw [hse] at heP heQ
      have := length_eq_one_of_mem_edges_endpoints hP heP
      have := length_eq_one_of_mem_edges_endpoints hQ heQ; omega
  have hne : P.append Q.reverse ≠ Walk.nil := fun hnil ↦ by
    have h0 : (P.append Q.reverse).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_append, Walk.length_reverse] at h0; omega
  have hsupp : (P.append Q.reverse).support.tail.Nodup := by
    have hP_eq : P.support = x :: P.support.tail := by cases P <;> simp
    have htail : (P.append Q.reverse).support.tail = P.support.tail ++ Q.reverse.support.tail := by
      conv_lhs => rw [Walk.support_append, hP_eq, List.cons_append, List.tail_cons]
    rw [htail, List.nodup_append]
    refine ⟨hP.support_nodup.tail, hQrev.support_nodup.tail, fun z hzP w hwQ hzw ↦ ?_⟩
    subst hzw
    rcases hdisj z (List.mem_of_mem_tail hzP)
        (mem_support_reverse_iff.mp (List.mem_of_mem_tail hwQ)) with rfl | rfl
    · exact hP.start_notMem_tail_support hzP
    · exact hQrev.start_notMem_tail_support hwQ
  exact ⟨⟨htrail, hne⟩, hsupp⟩

private def pathSegAux {u v : V} (p : G.Walk u v) (i : ℕ) :
    ∀ (d : ℕ), i + d ≤ p.length → G.Walk (p.getVert i) (p.getVert (i + d))
  | 0, _ => .nil
  | d + 1, h => (pathSegAux p i d (by omega)).concat (p.adj_getVert_succ (by omega))

private theorem pathSegAux_length {u v : V} (p : G.Walk u v) (i d : ℕ) (h : i + d ≤ p.length) :
    (pathSegAux p i d h).length = d := by
  induction d with | zero => rfl | succ d ih => simp [pathSegAux, Walk.length_concat, ih (by omega)]

private theorem mem_support_pathSegAux_iff {u v : V} (p : G.Walk u v) (i d : ℕ)
    (h : i + d ≤ p.length) (z : V) :
    z ∈ (pathSegAux p i d h).support ↔ ∃ k, i ≤ k ∧ k ≤ i + d ∧ z = p.getVert k := by
  induction d with
  | zero =>
    simp only [pathSegAux, Walk.support_nil, List.mem_singleton, Nat.add_zero]
    exact ⟨fun hz ↦ ⟨i, le_rfl, le_rfl, hz⟩, fun ⟨k, h1, h2, hk⟩ ↦ by rw [hk]; congr 1; omega⟩
  | succ d ih =>
    simp only [pathSegAux, Walk.support_concat, List.mem_append, List.mem_singleton, ih (by omega)]
    refine ⟨?_, ?_⟩
    · rintro (⟨k, h1, h2, rfl⟩ | rfl)
      exacts [⟨k, h1, by omega, rfl⟩, ⟨i + (d + 1), by omega, le_rfl, rfl⟩]
    · rintro ⟨k, h1, h2, rfl⟩
      by_cases hk : k ≤ i + d; · exact Or.inl ⟨k, h1, hk, rfl⟩
      · exact Or.inr (by congr 1; omega)

private theorem getVert_inj_of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) : p.getVert i = p.getVert j ↔ i = j := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

private theorem mem_support_iff_exists_getVert {u v : V} (p : G.Walk u v) (z : V) :
    z ∈ p.support ↔ ∃ i ≤ p.length, z = p.getVert i := by
  rw [List.mem_iff_getElem]
  refine ⟨fun ⟨i, hi, h⟩ ↦ ?_, fun ⟨i, hi, h⟩ ↦ ?_⟩
  · have hi' : i ≤ p.length := by rw [Walk.length_support] at hi; omega
    exact ⟨i, hi', h ▸ (Walk.getVert_eq_support_getElem p hi').symm⟩
  · exact ⟨i, by rw [Walk.length_support]; omega, h ▸ (Walk.getVert_eq_support_getElem p hi).symm⟩

private theorem pathSegAux_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (i d : ℕ) (h : i + d ≤ p.length) : (pathSegAux p i d h).IsPath := by
  induction d with
  | zero => exact Walk.IsPath.nil
  | succ d ih =>
    refine isPath_concat_of_notMem (ih (by omega)) _ ?_
    rw [mem_support_pathSegAux_iff]; rintro ⟨k, h1, h2, heq⟩
    have := (getVert_inj_of_isPath hp (by omega) (by omega)).mp heq; omega

private def pathSeg {u v : V} (p : G.Walk u v) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ p.length) : G.Walk (p.getVert i) (p.getVert j) :=
  (pathSegAux p i (j - i) (by omega)).copy rfl (by congr 1; omega)

private theorem pathSeg_length {u v : V} (p : G.Walk u v) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ p.length) : (pathSeg p i j hij hj).length = j - i := by
  simp [pathSeg, pathSegAux_length]

private theorem mem_support_pathSeg_iff {u v : V} (p : G.Walk u v) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ p.length) (z : V) :
    z ∈ (pathSeg p i j hij hj).support ↔ ∃ k, i ≤ k ∧ k ≤ j ∧ z = p.getVert k := by
  simp only [pathSeg, Walk.support_copy, mem_support_pathSegAux_iff]
  constructor <;> (rintro ⟨k, h1, h2, rfl⟩; exact ⟨k, h1, by omega, rfl⟩)

private theorem pathSeg_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) : (pathSeg p i j hij hj).IsPath := by
  simpa [pathSeg] using pathSegAux_isPath hp i (j - i) (by omega)

private theorem isPath_revSeg_cons_seg {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {u0 i' a : ℕ} (hu : u0 < i') (hi : i' ≤ a) (ha : a ≤ p.length)
    (hadj : G.Adj (p.getVert 0) (p.getVert i')) :
    ((pathSeg p 0 u0 (Nat.zero_le _) (by omega)).reverse.append
      (Walk.cons hadj (pathSeg p i' a hi ha))).IsPath :=
  isPath_append_of_inter (pathSeg_isPath hp 0 u0 (Nat.zero_le _) (by omega)).reverse
    (Walk.IsPath.cons (pathSeg_isPath hp i' a hi ha)
      (by rw [mem_support_pathSeg_iff]; rintro ⟨k, hk1, hk2, heq⟩
          have := (getVert_inj_of_isPath hp (Nat.zero_le _) (by omega)).mp heq; omega))
    fun z hz1 hz2 ↦ by
      rw [mem_support_reverse_iff, mem_support_pathSeg_iff] at hz1
      simp only [Walk.support_cons, List.mem_cons, mem_support_pathSeg_iff] at hz2
      obtain ⟨k1, _, hk1, rfl⟩ := hz1
      rcases hz2 with heq | ⟨k2, hk2_1, hk2_2, heq⟩
      · exact heq
      · have := (getVert_inj_of_isPath hp (by omega) (by omega)).mp heq; omega

/-! ### Vine structure and minimal vine construction -/

private structure VineLink {u v : V} (p : G.Walk u v) where
  startIdx : ℕ
  endIdx : ℕ
  lt : startIdx < endIdx
  le_length : endIdx ≤ p.length
  walk : G.Walk (p.getVert startIdx) (p.getVert endIdx)
  isPath : walk.IsPath
  internallyDisjoint :
    ∀ z ∈ walk.support, z ∈ p.support → z = p.getVert startIdx ∨ z = p.getVert endIdx

private def IsVine {u v : V} (p : G.Walk u v) (a b : ℕ) (L : List (VineLink p)) : Prop :=
  L ≠ [] ∧ (∀ h : 0 < L.length, L[0].startIdx < a) ∧
  (∀ h : 0 < L.length, b < L[L.length - 1].endIdx) ∧
  (∀ (i : ℕ) (h : i + 1 < L.length), L[i + 1].startIdx < L[i].endIdx)

private theorem exists_jump_link (h2 : G.IsVertexConnected 2) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {m : ℕ} (hm0 : 0 < m) (hml : m < p.length) :
    ∃ link : VineLink p, link.startIdx < m ∧ m < link.endIdx := by
  classical
  have hreach := (isVertexReachable_iff_exists_walk (G := G) (k := 2)
    (u := p.getVert 0) (v := p.getVert p.length)).mp (h2.isVertexReachable _ _)
  obtain ⟨W₀, hW₀⟩ := hreach (s := {p.getVert m}) (by rw [Set.encard_singleton]; decide)
    (fun h ↦ by have := (getVert_inj_of_isPath hp (Nat.zero_le _) (le_of_lt hml)).mp h; omega)
    (fun h ↦ by have := (getVert_inj_of_isPath hp le_rfl (le_of_lt hml)).mp h; omega)
  let W : G.Walk (p.getVert 0) (p.getVert p.length) := W₀.toPath
  have hW_path : W.IsPath := W₀.toPath.isPath
  have hW_avoid : p.getVert m ∉ W.support := fun hmW ↦
    hW₀ _ (Walk.support_toPath_subset_support W₀ hmW) (Set.mem_singleton _)
  obtain ⟨yR, W1, W2, hW_eq, hyR_mem, hyR_first, _⟩ := Walk.exists_eq_append_of_exists_mem_support
    ((Finset.Icc (m + 1) p.length).image p.getVert) W
    ⟨p.getVert p.length, Walk.end_mem_support W,
      Finset.mem_image.mpr ⟨p.length, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩⟩
  have hW1_path : W1.IsPath := by rw [hW_eq] at hW_path; exact hW_path.of_append_left
  have hW1_avoid : p.getVert m ∉ W1.support := fun hm1 ↦
    hW_avoid (hW_eq ▸ mem_support_append_iff.mpr (Or.inl hm1))
  obtain ⟨vIdx, hvIdx_icc, hyR_eq⟩ := Finset.mem_image.mp hyR_mem
  have hv_gt : m < vIdx := by rw [Finset.mem_Icc] at hvIdx_icc; omega
  have hv_le : vIdx ≤ p.length := (Finset.mem_Icc.mp hvIdx_icc).2
  obtain ⟨yL, Qrev, W1rest, hW1rev_eq, hyL_mem, hyL_first, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support ((Finset.Icc 0 (m - 1)).image p.getVert) W1.reverse
      ⟨p.getVert 0, mem_support_reverse_iff.mpr (Walk.start_mem_support W1),
        Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
  have hQrev_path : Qrev.IsPath := by
    have hrev := hW1_path.reverse; rw [hW1rev_eq] at hrev; exact hrev.of_append_left
  obtain ⟨uIdx, huIdx_icc, hyL_eq⟩ := Finset.mem_image.mp hyL_mem
  have hu_lt : uIdx < m := by rw [Finset.mem_Icc] at huIdx_icc; omega
  let Q : G.Walk (p.getVert uIdx) (p.getVert vIdx) := Qrev.reverse.copy hyL_eq.symm hyR_eq.symm
  have hQ_supp : ∀ z ∈ Q.support, z ∈ Qrev.support := fun z hz ↦ by
    simpa [Q, Walk.support_copy, mem_support_reverse_iff] using hz
  have hQ_in_W1 : ∀ z ∈ Q.support, z ∈ W1.support := fun z hz ↦
    mem_support_reverse_iff.mp (hW1rev_eq ▸ mem_support_append_iff.mpr (Or.inl (hQ_supp z hz)))
  refine ⟨⟨uIdx, vIdx, by omega, hv_le, Q, by simpa [Q] using hQrev_path.reverse, ?_⟩, hu_lt, hv_gt⟩
  intro z hzQ hzp
  obtain ⟨k, hk_le, rfl⟩ := (mem_support_iff_exists_getVert p z).mp hzp
  have hkm : k ≠ m := fun h ↦ hW1_avoid (h ▸ hQ_in_W1 _ hzQ)
  by_cases hlt : k < m
  · left; by_contra hne
    exact hyL_first _ (hQ_supp _ hzQ) (by rwa [← hyL_eq])
      (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩)
  · right; by_contra hne
    exact hyR_first _ (hQ_in_W1 _ hzQ) (by rwa [← hyR_eq])
      (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, rfl⟩)

private theorem exists_vine (h2 : G.IsVertexConnected 2) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {a b : ℕ} (ha0 : 0 < a) (hab : a ≤ b) (hbl : b < p.length) :
    ∃ L : List (VineLink p), IsVine p a b L := by
  suffices h : ∀ t : ℕ, a ≤ t → t ≤ b → ∃ L : List (VineLink p), IsVine p a t L from h b hab le_rfl
  intro t hat htb
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hta : a ≤ t
    · obtain ⟨L, hne, h0, hlast, hadj⟩ := ih hta (by omega)
      have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hne
      by_cases hgt : t + 1 < L[L.length - 1].endIdx
      · exact ⟨L, hne, h0, fun _ ↦ hgt, hadj⟩
      · have heq : L[L.length - 1].endIdx = t + 1 := by have := hlast hlen_pos; omega
        obtain ⟨link, hlink_s, hlink_e⟩ := exists_jump_link h2 hp (m := t + 1) (by omega) (by omega)
        refine ⟨L ++ [link], by simp,
          fun _ ↦ by rw [List.getElem_append_left hlen_pos]; exact h0 hlen_pos,
          fun _ ↦ by simp [List.getElem_append_right le_rfl, hlink_e], fun i hi ↦ ?_⟩
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < L.length
        · rw [List.getElem_append_left hil, List.getElem_append_left (by omega)]; exact hadj i hil
        · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_singleton, show i = L.length - 1 by omega, heq]; exact hlink_s
    · rw [show t + 1 = a by omega]
      obtain ⟨link, hlink_s, hlink_e⟩ := exists_jump_link h2 hp (m := a) ha0 (by omega)
      exact ⟨[link], by simp, fun _ ↦ hlink_s, fun _ ↦ hlink_e, fun i hi ↦ by simp at hi⟩

private theorem isVine_erase {u v : V} {p : G.Walk u v} {a b : ℕ}
    {L : List (VineLink p)} (hV : IsVine p a b L) {k : ℕ} (hk : k < L.length) (h2 : 2 ≤ L.length)
    (hfirst : k = 0 → (L[1]'(by omega)).startIdx < a)
    (hlast' : k = L.length - 1 → b < (L[L.length - 2]'(by omega)).endIdx)
    (hmid : ∀ (_ : 0 < k) (hk1 : k + 1 < L.length),
      (L[k + 1]'hk1).startIdx < (L[k - 1]'(by omega)).endIdx) :
    IsVine p a b (L.take k ++ L.drop (k + 1)) := by
  rcases hV with ⟨_, h0, hlast, hadj⟩
  let M := L.take k ++ L.drop (k + 1)
  have htake : (L.take k).length = k := List.length_take_of_le (le_of_lt hk)
  have hMlen : M.length = L.length - 1 := by
    simp only [M, List.length_append, htake, List.length_drop]; omega
  have hlt : ∀ (i : ℕ) (hi : i < k), M[i]'(by omega) = L[i]'(by omega) := fun i hi ↦ by
    simp only [M]; rw [List.getElem_append_left (by omega), List.getElem_take]
  have hge : ∀ (i : ℕ) (hik : k ≤ i) (hi : i < M.length), M[i]'hi = L[i + 1]'(by omega) :=
    fun i hik hi ↦ by
      simp only [M]; rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
  refine ⟨by rw [← List.length_pos_iff, hMlen]; omega, fun h ↦ ?_, fun h ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hk0 : k = 0
    · rw [hge 0 (by omega) h]; exact hfirst hk0
    · rw [hlt 0 (by omega)]; exact h0 (by omega)
  · by_cases hkl : k = L.length - 1
    · rw [hlt (M.length - 1) (by omega)]; simp only [show M.length - 1 = L.length - 2 by omega]
      exact hlast' hkl
    · rw [hge (M.length - 1) (by omega) (by omega)]
      simp only [show M.length - 1 + 1 = L.length - 1 by omega]; exact hlast (by omega)
  · have hiL : i + 1 < L.length - 1 := by rw [← hMlen]; exact hi
    by_cases hi1 : i + 1 < k
    · rw [hlt (i + 1) hi1, hlt i (by omega)]; exact hadj i (by omega)
    · by_cases hik : i < k
      · rw [hge (i + 1) (by omega) hi, hlt i hik]
        have hm := hmid (by omega) (by omega)
        simp only [show k - 1 = i by omega, show k + 1 = i + 1 + 1 by omega] at hm; exact hm
      · rw [hge (i + 1) (by omega) hi, hge i (by omega) (by omega)]; exact hadj (i + 1) (by omega)

private theorem isVine_splice {u v : V} {p : G.Walk u v} {a b : ℕ}
    {L : List (VineLink p)} (hV : IsVine p a b L) {j m : ℕ}
    (hjm : j < m) (hm : m < L.length) (link' : VineLink p)
    (hs : link'.startIdx = L[j].startIdx) (he : link'.endIdx = L[m].endIdx) :
    IsVine p a b (L.take j ++ [link'] ++ L.drop (m + 1)) := by
  rcases hV with ⟨_, h0, hlast, hadj⟩
  let M := L.take j ++ [link'] ++ L.drop (m + 1)
  have htake : (L.take j).length = j := List.length_take_of_le (by omega)
  have hMlen : M.length = L.length - (m - j) := by
    simp only [M, List.length_append, htake, List.length_singleton, List.length_drop]; omega
  have hlt : ∀ (i : ℕ) (hi : i < j), M[i]'(by omega) = L[i]'(by omega) := fun i hi ↦ by
    simp only [M, List.append_assoc]; rw [List.getElem_append_left (by omega), List.getElem_take]
  have heq : M[j]'(by omega) = link' := by
    simp only [M, List.append_assoc]; rw [List.getElem_append_right (by omega)]; simp [htake]
  have hgt : ∀ (i : ℕ) (hj1 : j < i) (hi : i < M.length), M[i]'hi = L[i + (m - j)]'(by omega) :=
    fun i hj1 hi ↦ by
      have hpre : (L.take j ++ [link']).length = j + 1 := by simp [htake]
      simp only [M]; rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
  refine ⟨by rw [← List.length_pos_iff, hMlen]; omega, fun h ↦ ?_, fun h ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hj0 : 0 < j
    · rw [hlt 0 hj0]; exact h0 (by omega)
    · have h0j : M[0]'h = link' := by simp only [show (0 : ℕ) = j by omega]; exact heq
      rw [h0j, hs]; simp only [show j = 0 by omega]; exact h0 (by omega)
  · by_cases hml : m + 1 < L.length
    · rw [hgt (M.length - 1) (by omega) (by omega)]
      simp only [show M.length - 1 + (m - j) = L.length - 1 by omega]; exact hlast (by omega)
    · have hlj : M[M.length - 1]'(by omega) = link' := by
        simp only [show M.length - 1 = j by omega]; exact heq
      rw [hlj, he]; simp only [show m = L.length - 1 by omega]; exact hlast (by omega)
  · have hiL : i + 1 < L.length - (m - j) := by rw [← hMlen]; exact hi
    by_cases hi1 : i + 1 < j
    · rw [hlt (i + 1) hi1, hlt i (by omega)]; exact hadj i (by omega)
    · by_cases hi1eq : i + 1 = j
      · have : M[i + 1]'hi = link' := by simp only [hi1eq]; exact heq
        rw [this, hlt i (by omega), hs]; simp only [← hi1eq]; exact hadj i (by omega)
      · by_cases hieq : i = j
        · have : M[i]'(by omega) = link' := by simp only [hieq]; exact heq
          rw [this, hgt (i + 1) (by omega) hi, he]
          simp only [show i + 1 + (m - j) = m + 1 by omega]; exact hadj m (by omega)
        · rw [hgt (i + 1) (by omega) hi, hgt i (by omega) (by omega)]
          simp only [show i + 1 + (m - j) = (i + (m - j)) + 1 by omega]
          exact hadj (i + (m - j)) (by omega)

private theorem minimal_vine_props {u v : V} {p : G.Walk u v}
    {a b : ℕ} (hab : a ≤ b) {L : List (VineLink p)} (hV : IsVine p a b L)
    (hmin : ∀ M : List (VineLink p), IsVine p a b M → L.length ≤ M.length) :
    (∀ h : 2 ≤ L.length, a ≤ L[1].startIdx) ∧
    (∀ h : 2 ≤ L.length, L[L.length - 2].endIdx ≤ b) ∧
    (∀ (k : ℕ) (hk : k + 2 < L.length), L[k].endIdx ≤ L[k + 2].startIdx) ∧
    (∀ h : 0 < L.length, a < L[0].endIdx) ∧
    (∀ (k : ℕ) (hk : k + 1 < L.length), L[k].endIdx < L[k + 1].endIdx) ∧
    (∀ (j m : ℕ) (hjm : j < m) (hm : m < L.length) (z : V),
      z ∉ p.support → z ∈ L[j].walk.support → z ∉ L[m].walk.support) := by
  classical
  have hlen_er : ∀ k < L.length, (L.take k ++ L.drop (k + 1)).length = L.length - 1 := fun k hk ↦ by
    rw [List.length_append, List.length_take_of_le (le_of_lt hk), List.length_drop]; omega
  have h1 : ∀ h : 2 ≤ L.length, a ≤ L[1].startIdx := fun h2 ↦ by
    by_contra hlt
    have hle := hmin _ (isVine_erase hV (k := 0) (by omega) h2 (fun _ ↦ by omega)
      (fun _ ↦ by omega) (fun _ ↦ by omega))
    rw [hlen_er 0 (by omega)] at hle; omega
  have h2 : ∀ h : 2 ≤ L.length, L[L.length - 2].endIdx ≤ b := fun h2 ↦ by
    by_contra hgt
    have hle := hmin _ (isVine_erase hV (k := L.length - 1) (by omega) h2
      (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ _ ↦ by omega))
    rw [hlen_er (L.length - 1) (by omega)] at hle; omega
  have h3 : ∀ (k : ℕ) (hk : k + 2 < L.length), L[k].endIdx ≤ L[k + 2].startIdx := fun k hk ↦ by
    by_contra hlt
    have hle := hmin _ (isVine_erase hV (k := k + 1) (by omega) (by omega)
      (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ _ ↦ by
        simp only [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by omega]; omega))
    rw [hlen_er (k + 1) (by omega)] at hle; omega
  have h4 : ∀ h : 0 < L.length, a < L[0].endIdx := fun hpos ↦ by
    by_cases hge : 2 ≤ L.length
    · have ha1 := h1 hge; have hadj0 := hV.2.2.2 0 (by omega); simp only [Nat.zero_add] at hadj0
      omega
    · have := hV.2.2.1 hpos; simp only [show L.length - 1 = 0 by omega] at this; omega
  have h7 : ∀ (k : ℕ) (hk : k + 1 < L.length), L[k].endIdx < L[k + 1].endIdx := fun k hk ↦ by
    by_cases hlast : k + 2 < L.length
    · have hle := h3 k hlast; have hadj := hV.2.2.2 (k + 1) hlast
      simp only [show k + 1 + 1 = k + 2 by omega] at hadj; omega
    · have ha' := h2 (by omega); have hb' := hV.2.2.1 (by omega)
      simp only [show k = L.length - 2 by omega, show L.length - 2 + 1 = L.length - 1 by omega]
      omega
  have h8 : ∀ (j m : ℕ) (hjm : j < m) (hm : m < L.length) (z : V),
      z ∉ p.support → z ∈ L[j].walk.support → z ∉ L[m].walk.support := by
    intro j m hjm hm z hzp hzj hzm
    have hlt_end : L[j].endIdx < L[m].endIdx := by
      clear hzj hzm hzp; induction m with
      | zero => omega
      | succ m ih =>
        by_cases heq : j = m
        · subst heq; exact h7 j hm
        · exact lt_trans (ih (by omega) (by omega)) (h7 m hm)
    let W1 := L[j].walk.takeUntil z hzj; let W2 := L[m].walk.dropUntil z hzm
    let Q : G.Walk (p.getVert L[j].startIdx) (p.getVert L[m].endIdx) := (W1.append W2).toPath
    have hQ_int : ∀ w ∈ Q.support, w ∈ p.support →
        w = p.getVert L[j].startIdx ∨ w = p.getVert L[m].endIdx := fun w hwQ hwp ↦ by
      rcases mem_support_append_iff.mp (Walk.support_toPath_subset_support _ hwQ) with hw1 | hw2
      · rcases L[j].internallyDisjoint w (Walk.support_takeUntil_subset_support _ _ hw1) hwp with
          rfl | rfl
        · exact Or.inl rfl
        · exfalso
          have hnd := L[j].isPath.support_nodup
          rw [← Walk.take_spec L[j].walk hzj, Walk.support_append, List.nodup_append] at hnd
          have hdrop : (L[j].walk.dropUntil z hzj).support =
              z :: (L[j].walk.dropUntil z hzj).support.tail := by
            cases L[j].walk.dropUntil z hzj <;> simp
          have hend := Walk.end_mem_support (L[j].walk.dropUntil z hzj)
          rw [hdrop, List.mem_cons] at hend
          exact hnd.2.2 _ hw1 _
            (hend.resolve_left fun h ↦ hzp (h ▸ Walk.getVert_mem_support _ _)) rfl
      · rcases L[m].internallyDisjoint w (Walk.support_dropUntil_subset_support _ _ hw2) hwp with
          rfl | rfl
        · exfalso
          have hnd := L[m].isPath.support_nodup
          rw [← Walk.take_spec L[m].walk hzm, Walk.support_append, List.nodup_append] at hnd
          have hdrop : W2.support = z :: W2.support.tail := by cases W2 <;> simp
          rw [hdrop, List.mem_cons] at hw2
          exact hnd.2.2 _ (Walk.start_mem_support _) _
            (hw2.resolve_left fun h ↦ hzp (h ▸ Walk.getVert_mem_support _ _)) rfl
        · exact Or.inr rfl
    have hle := hmin _ (isVine_splice hV hjm hm
      ⟨L[j].startIdx, L[m].endIdx, lt_trans L[j].lt hlt_end, L[m].le_length, Q,
        (W1.append W2).toPath.isPath, hQ_int⟩ rfl rfl)
    rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
      List.length_singleton, List.length_drop] at hle; omega
  exact ⟨h1, h2, h3, h4, h7, h8⟩

private def vineEndLo {u v : V} {p : G.Walk u v} (a : ℕ) (L : List (VineLink p)) (m : ℕ) : ℕ :=
  if h : 2 ≤ m ∧ m - 2 < L.length then L[m - 2].endIdx else a

private def vineEndHi {u v : V} {p : G.Walk u v} (L : List (VineLink p)) (m : ℕ) : ℕ :=
  if h : 1 ≤ m ∧ m - 1 < L.length then L[m - 1].endIdx else 0

private theorem exists_disjoint_vine_paths {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {a b : ℕ} {L : List (VineLink p)} (hLpos : 0 < L.length) (hV : IsVine p a b L)
    (h1 : ∀ h : 2 ≤ L.length, a ≤ L[1].startIdx)
    (h3 : ∀ (k : ℕ) (hk : k + 2 < L.length), L[k].endIdx ≤ L[k + 2].startIdx)
    (h4 : ∀ h : 0 < L.length, a < L[0].endIdx)
    (h7 : ∀ (k : ℕ) (hk : k + 1 < L.length), L[k].endIdx < L[k + 1].endIdx)
    (h8 : ∀ (j m : ℕ) (hjm : j < m) (hm : m < L.length) (z : V),
      z ∉ p.support → z ∈ L[j].walk.support → z ∉ L[m].walk.support) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (hmL : m ≤ L.length),
      ∃ (sLo sHi : V) (PLo : G.Walk sLo (p.getVert (vineEndLo a L m)))
        (PHi : G.Walk sHi (p.getVert (vineEndHi L m))),
        ((sLo = p.getVert a ∧ sHi = p.getVert (L[0]'hLpos).startIdx) ∨
         (sLo = p.getVert (L[0]'hLpos).startIdx ∧ sHi = p.getVert a)) ∧
        PLo.IsPath ∧ PHi.IsPath ∧ PLo.support.Disjoint PHi.support ∧
        (∀ z, z ∈ PLo.support ∨ z ∈ PHi.support →
          (∃ (j : ℕ) (hj : j < m),
            z ∉ p.support ∧ z ∈ (L[j]'(lt_of_lt_of_le hj hmL)).walk.support) ∨
          (∃ k ≤ p.length, z = p.getVert k ∧
            (k = (L[0]'hLpos).startIdx ∨ (a ≤ k ∧ k ≤ vineEndLo a L m) ∨
              k = vineEndHi L m))) := by
  intro m hm1 hmL
  have hmono : ∀ t (ht : t < L.length), L[0].endIdx ≤ L[t].endIdx := fun t ht ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t iht => exact le_of_lt (lt_of_le_of_lt (iht (by omega)) (h7 t ht))
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hLo1 : vineEndLo a L 1 = a := by rw [vineEndLo]; split_ifs <;> omega
      have hHi1 : vineEndHi L 1 = L[0].endIdx := by
        rw [vineEndHi]; split_ifs with h <;> [rfl; omega]
      have ha_le : a ≤ p.length := le_trans (le_of_lt (h4 hLpos)) L[0].le_length
      refine ⟨p.getVert a, p.getVert L[0].startIdx, Walk.nil.copy rfl (by rw [hLo1]),
        L[0].walk.copy rfl (by rw [hHi1]), Or.inl ⟨rfl, rfl⟩, by simp,
        by simpa using L[0].isPath, fun z hz1 hz2 ↦ ?_, fun z hz ↦ ?_⟩
      · simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz1
        simp only [Walk.support_copy] at hz2; subst hz1
        rcases L[0].internallyDisjoint _ hz2 (Walk.getVert_mem_support p a) with heq | heq
        · have := (getVert_inj_of_isPath hp ha_le
            (le_trans (le_of_lt L[0].lt) L[0].le_length)).mp heq
          have := hV.2.1 hLpos; omega
        · have := (getVert_inj_of_isPath hp ha_le L[0].le_length).mp heq; have := h4 hLpos; omega
      · rcases hz with hz1 | hz2
        · simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz1
          exact Or.inr ⟨a, ha_le, hz1, Or.inr (Or.inl ⟨le_rfl, by rw [hLo1]⟩)⟩
        · simp only [Walk.support_copy] at hz2
          by_cases hzp : z ∈ p.support
          · rcases L[0].internallyDisjoint z hz2 hzp with rfl | rfl
            · exact Or.inr ⟨L[0].startIdx,
                le_trans (le_of_lt L[0].lt) L[0].le_length, rfl, Or.inl rfl⟩
            · exact Or.inr ⟨L[0].endIdx, L[0].le_length, rfl, Or.inr (Or.inr hHi1.symm)⟩
          · exact Or.inl ⟨0, Nat.zero_lt_one, hzp, hz2⟩
    · obtain ⟨sLo, sHi, PLo, PHi, hstarts, hPLo, hPHi, hdisj, hsupp⟩ := ih (by omega) (by omega)
      have hHi_m : vineEndHi L m = L[m - 1].endIdx := by rw [vineEndHi]; split_ifs <;> omega
      have hLo_next : vineEndLo a L (m + 1) = vineEndHi L m := by
        rw [vineEndLo, hHi_m]; split_ifs <;> (try omega)
        simp only [show m + 1 - 2 = m - 1 by omega]
      have hHi_next : vineEndHi L (m + 1) = L[m].endIdx := by
        rw [vineEndHi]; split_ifs <;> (try omega); simp only [Nat.add_sub_cancel]
      have ha_le_Lo : a ≤ vineEndLo a L m := by
        rw [vineEndLo]; split_ifs
        · exact le_of_lt (lt_of_lt_of_le (h4 hLpos) (hmono (m - 2) (by omega)))
        · exact le_rfl
      have hLo_le_um : vineEndLo a L m ≤ L[m].startIdx := by
        rw [vineEndLo]; split_ifs
        · have := h3 (m - 2) (by omega); simp only [show m - 2 + 2 = m by omega] at this; exact this
        · have hm1' : m = 1 := by omega
          subst hm1'; exact h1 (by omega)
      have hum_lt_Hi : L[m].startIdx < vineEndHi L m := by
        rw [hHi_m]; have := hV.2.2.2 (m - 1) (by omega)
        simp only [show m - 1 + 1 = m by omega] at this; exact this
      have hHi_lt_vm : vineEndHi L m < L[m].endIdx := by
        rw [hHi_m]; have := h7 (m - 1) (by omega)
        simp only [show m - 1 + 1 = m by omega] at this; exact this
      have hu0_lt_a : L[0].startIdx < a := hV.2.1 hLpos
      have hum_le : L[m].startIdx ≤ p.length := le_trans (le_of_lt L[m].lt) L[m].le_length
      let SQ := (pathSeg p (vineEndLo a L m) L[m].startIdx hLo_le_um hum_le).append L[m].walk
      have hSQ_path : SQ.IsPath :=
        isPath_append_of_inter (pathSeg_isPath hp _ _ hLo_le_um hum_le) L[m].isPath
          fun z hzS hzQ ↦ by
            obtain ⟨k, _, hk2, rfl⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp hzS
            rcases L[m].internallyDisjoint _ hzQ (Walk.getVert_mem_support p k) with heq | heq
            · exact heq
            · have := (getVert_inj_of_isPath hp (by omega) L[m].le_length).mp heq; omega
      have hmid_inter : ∀ z, (z ∈ PLo.support ∨ z ∈ PHi.support) → z ∈ SQ.support →
          z = p.getVert (vineEndLo a L m) := fun z hzM hzSQ ↦ by
        have hcheck : ∀ k ≤ p.length, p.getVert k ∈ PLo.support ∨ p.getVert k ∈ PHi.support →
            vineEndLo a L m ≤ k → k ≤ L[m].startIdx → k = vineEndLo a L m := by
          intro k hk hM h1' h2'
          rcases hsupp _ hM with ⟨_, _, hnp, _⟩ | ⟨k', hk', heq, hc⟩
          · exact absurd (Walk.getVert_mem_support p k) hnp
          · have := (getVert_inj_of_isPath hp hk hk').mp heq
            rcases hc with h0 | ⟨_, hle⟩ | hhi <;> omega
        rcases mem_support_append_iff.mp hzSQ with hzS | hzQm
        · obtain ⟨k, hk1, hk2, rfl⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp hzS
          exact congrArg p.getVert (hcheck k (by omega) hzM hk1 hk2)
        · by_cases hzp : z ∈ p.support
          · rcases L[m].internallyDisjoint z hzQm hzp with rfl | rfl
            · exact congrArg p.getVert (hcheck _ hum_le hzM hLo_le_um le_rfl)
            · rcases hsupp _ hzM with ⟨_, _, hnp, _⟩ | ⟨k', hk', heq, hc⟩
              · exact absurd hzp hnp
              · have := (getVert_inj_of_isPath hp L[m].le_length hk').mp heq
                rcases hc with h0 | ⟨_, hle⟩ | hhi <;> omega
          · rcases hsupp _ hzM with ⟨j, hj, _, hzj⟩ | ⟨k', _, rfl, _⟩
            · exact absurd hzQm (h8 j m hj (by omega) z hzp hzj)
            · exact absurd (Walk.getVert_mem_support p k') hzp
      let PHi' : G.Walk sLo (p.getVert (vineEndHi L (m + 1))) :=
        (PLo.append SQ).copy rfl (by rw [hHi_next])
      let PLo' : G.Walk sHi (p.getVert (vineEndLo a L (m + 1))) := PHi.copy rfl (by rw [hLo_next])
      have hdisj' : PLo'.support.Disjoint PHi'.support := fun z hz1 hz2 ↦ by
        simp only [PLo', PHi', Walk.support_copy] at hz1 hz2
        rcases mem_support_append_iff.mp hz2 with hzPLo | hzSQ
        · exact hdisj hzPLo hz1
        · exact hdisj (hmid_inter z (Or.inr hz1) hzSQ ▸ Walk.end_mem_support PLo) hz1
      refine ⟨sHi, sLo, PLo', PHi',
        hstarts.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩),
        by simpa [PLo'] using hPHi,
        by simpa [PHi'] using isPath_append_of_inter hPLo hSQ_path fun z h1' h2' ↦
          hmid_inter z (Or.inl h1') h2', hdisj', fun z hz ↦ ?_⟩
      have lift_old : ∀ z, z ∈ PLo.support ∨ z ∈ PHi.support →
          (∃ (j : ℕ) (hj : j < m + 1), z ∉ p.support ∧ z ∈ L[j].walk.support) ∨
          (∃ k ≤ p.length, z = p.getVert k ∧
            (k = L[0].startIdx ∨ (a ≤ k ∧ k ≤ vineEndLo a L (m + 1)) ∨
              k = vineEndHi L (m + 1))) := fun z hz0 ↦ by
        rcases hsupp z hz0 with ⟨j, hj, hzp, hzj⟩ | ⟨k, hk, rfl, hc⟩
        · exact Or.inl ⟨j, by omega, hzp, hzj⟩
        · refine Or.inr ⟨k, hk, rfl, hc.imp id (fun h ↦ h.elim
            (fun ⟨h1', h2'⟩ ↦ Or.inl ⟨h1', by rw [hLo_next]; omega⟩)
            (fun hhi ↦ Or.inl ⟨by omega, by rw [hLo_next]; exact le_of_eq hhi⟩))⟩
      rcases hz with hz1 | hz2
      · simp only [PLo', Walk.support_copy] at hz1; exact lift_old z (Or.inr hz1)
      · simp only [PHi', Walk.support_copy] at hz2
        rcases mem_support_append_iff.mp hz2 with hzPLo | hzSQ
        · exact lift_old z (Or.inl hzPLo)
        · rcases mem_support_append_iff.mp hzSQ with hzS | hzQm
          · obtain ⟨k, hk1, hk2, rfl⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp hzS
            exact Or.inr ⟨k, by omega, rfl, Or.inr (Or.inl ⟨by omega, by rw [hLo_next]; omega⟩)⟩
          · by_cases hzp : z ∈ p.support
            · rcases L[m].internallyDisjoint z hzQm hzp with rfl | rfl
              · exact Or.inr ⟨L[m].startIdx, hum_le, rfl,
                  Or.inr (Or.inl ⟨by omega, by rw [hLo_next]; omega⟩)⟩
              · exact Or.inr ⟨L[m].endIdx, L[m].le_length, rfl, Or.inr (Or.inr hHi_next.symm)⟩
            · exact Or.inl ⟨m, Nat.lt_succ_self m, hzp, hzQm⟩

/-! ### Kopylov–Woodall–Dirac path-to-cycle theorem -/

private theorem card_neighborFinset_inter_eq_card_filter [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (i₀ : ℕ) (w₀ : V) (hw₀ : p.getVert i₀ = w₀) (S : Finset ℕ)
    (hS : ∀ k ≤ p.length, k ≠ i₀ → k ∈ S) (hS_le : ∀ k ∈ S, k ≤ p.length) :
    (G.neighborFinset w₀ ∩ p.support.toFinset).card =
      (S.filter fun k ↦ G.Adj (p.getVert i₀) (p.getVert k)).card := by
  symm; refine Finset.card_bij (fun k _ ↦ p.getVert k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun w hw ↦ ?_)
  · rw [Finset.mem_filter] at hk
    rw [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset, ← hw₀]
    exact ⟨hk.2, Walk.getVert_mem_support p k⟩
  · rw [Finset.mem_filter] at hk₁ hk₂
    exact (getVert_inj_of_isPath hp (hS_le k₁ hk₁.1) (hS_le k₂ hk₂.1)).mp heq
  · rw [Finset.mem_inter, mem_neighborFinset, List.mem_toFinset, ← hw₀] at hw
    obtain ⟨k, hk_le, rfl⟩ := (mem_support_iff_exists_getVert p w).mp hw.2
    exact ⟨k, Finset.mem_filter.mpr ⟨hS k hk_le fun h ↦ G.loopless.irrefl _ (h ▸ hw.1), hw.1⟩, rfl⟩

/-- **Kopylov–Woodall–Dirac path-to-cycle theorem**: in a 2-connected finite simple graph `G`,
every simple path `p` of length at least `2` with endpoints `u` and `v` yields a simple cycle
of length at least `min (p.length + 1) (d_p(u) + d_p(v))`, where `d_p(u)` and `d_p(v)` count
neighbors of `u` and `v` lying on `p`. -/
theorem exists_isCycle_length_ge_min_of_isPath_of_isVertexConnected_two
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hlen : 2 ≤ p.length) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧
      min (p.length + 1)
        ((G.neighborFinset u ∩ p.support.toFinset).card +
         (G.neighborFinset v ∩ p.support.toFinset).card) ≤ c.length := by
  let l := p.length
  have hu0 : p.getVert 0 = u := Walk.getVert_zero p
  have hvl : p.getVert l = v := Walk.getVert_length p
  -- Case 0: endpoints are adjacent
  by_cases huv : G.Adj u v
  · let Q : G.Walk u v := Walk.cons huv .nil
    have hQ : Q.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
    have hc : (p.append Q.reverse).IsCycle :=
      isCycle_append_reverse_of_disjoint_internal hp hQ huv.ne
        (fun z _ hzQ ↦ by simpa [Q] using hzQ) (by simp [Q]; omega)
    refine ⟨u, p.append Q.reverse, hc, ?_⟩
    rw [Walk.length_append, Walk.length_reverse]; simp only [Q, Walk.length_cons, Walk.length_nil]
    exact min_le_left _ _
  -- Index sets of neighbors of u and v along p
  let A : Finset ℕ := (Finset.Icc 1 l).filter fun k ↦ G.Adj (p.getVert 0) (p.getVert k)
  let B : Finset ℕ := (Finset.Icc 0 (l - 1)).filter fun k ↦ G.Adj (p.getVert l) (p.getVert k)
  rw [card_neighborFinset_inter_eq_card_filter hp 0 u hu0 (Finset.Icc 1 l)
      (fun k hk hne ↦ Finset.mem_Icc.mpr ⟨by omega, hk⟩) (fun k hk ↦ (Finset.mem_Icc.mp hk).2),
    card_neighborFinset_inter_eq_card_filter hp l v hvl (Finset.Icc 0 (l - 1))
      (fun k hk hne ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      (fun k hk ↦ le_trans (Finset.mem_Icc.mp hk).2 (Nat.sub_le _ _))]
  change ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ min (p.length + 1) (A.card + B.card) ≤ c.length
  have hA_ne : A.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, p.adj_getVert_succ (by omega)⟩⟩
  have hB_ne : B.Nonempty := ⟨l - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, by
      have h := p.adj_getVert_succ (i := l - 1) (by omega)
      simp only [show l - 1 + 1 = l by omega] at h; exact h.symm⟩⟩
  have hA_bounds : ∀ k ∈ A, 1 ≤ k ∧ k ≤ l - 1 := fun k hk ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hne : k ≠ l := by rintro rfl; have := hk.2; rw [hu0, hvl] at this; exact huv this
    omega
  have hB_bounds : ∀ k ∈ B, 1 ≤ k ∧ k ≤ l - 1 := fun k hk ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hne : k ≠ 0 := by rintro rfl; have := hk.2; rw [hu0, hvl] at this; exact huv this.symm
    omega
  have mk_cross_cycle : ∀ (j i : ℕ), j ∈ B → i ∈ A → j < i →
      ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = (j + 1) + (l - i + 1) := by
    intro j i hjB hiA hji
    have hj_b := hB_bounds j hjB; have hi_b := hA_bounds i hiA
    let P : G.Walk (p.getVert 0) (p.getVert l) :=
      (pathSeg p 0 j (Nat.zero_le _) (by omega)).concat (Finset.mem_filter.mp hjB).2.symm
    let Q : G.Walk (p.getVert 0) (p.getVert l) :=
      Walk.cons (Finset.mem_filter.mp hiA).2 (pathSeg p i l (by omega) le_rfl)
    have hP : P.IsPath := isPath_concat_of_notMem (pathSeg_isPath hp 0 j (Nat.zero_le _) (by omega))
      _ (by rw [mem_support_pathSeg_iff]; rintro ⟨k, _, hk2, heq⟩
            have := (getVert_inj_of_isPath hp le_rfl (by omega)).mp heq; omega)
    have hQ : Q.IsPath := Walk.IsPath.cons (pathSeg_isPath hp i l (by omega) le_rfl)
      (by rw [mem_support_pathSeg_iff]; rintro ⟨k, hk1, hk2, heq⟩
          have := (getVert_inj_of_isPath hp (Nat.zero_le _) hk2).mp heq; omega)
    have h0l : p.getVert 0 ≠ p.getVert l := fun heq ↦ by
      have := (getVert_inj_of_isPath hp (Nat.zero_le _) le_rfl).mp heq; omega
    have hdisj : ∀ z, z ∈ P.support → z ∈ Q.support → z = p.getVert 0 ∨ z = p.getVert l := by
      intro z hzP hzQ
      simp only [P, Walk.support_concat, List.mem_append, List.mem_singleton,
        mem_support_pathSeg_iff] at hzP
      simp only [Q, Walk.support_cons, List.mem_cons, mem_support_pathSeg_iff] at hzQ
      rcases hzP with ⟨k1, _, hk1, rfl⟩ | rfl
      · rcases hzQ with heq | ⟨k2, hk2_1, hk2_2, heq⟩
        · exact Or.inl heq
        · have := (getVert_inj_of_isPath hp (by omega) hk2_2).mp heq; omega
      · exact Or.inr rfl
    have hPlen : P.length = j + 1 := by simp [P, Walk.length_concat, pathSeg_length]
    have hQlen : Q.length = l - i + 1 := by simp [Q, Walk.length_cons, pathSeg_length]
    exact ⟨p.getVert 0, P.append Q.reverse,
      isCycle_append_reverse_of_disjoint_internal hP hQ h0l hdisj (by omega),
      by rw [Walk.length_append, Walk.length_reverse, hPlen, hQlen]⟩
  -- Case 1: there exists j ∈ B with j + 1 ∈ A
  by_cases hcross : ∃ j ∈ B, j + 1 ∈ A
  · obtain ⟨j, hjB, hj1A⟩ := hcross; have := hB_bounds j hjB
    obtain ⟨w, c, hc, hclen⟩ := mk_cross_cycle j (j + 1) hjB hj1A (Nat.lt_succ_self j)
    exact ⟨w, c, hc, le_trans (min_le_left _ _) (by omega)⟩
  push Not at hcross
  let a := A.max' hA_ne; let b := B.min' hB_ne
  have haA : a ∈ A := Finset.max'_mem A hA_ne; have hbB : b ∈ B := Finset.min'_mem B hB_ne
  have ha_b := hA_bounds a haA; have hb_b := hB_bounds b hbB
  -- Case 3: b < a
  by_cases hba : b < a
  · let S : Finset (ℕ × ℕ) := (B ×ˢ A).filter fun q ↦ q.1 < q.2
    have hS_ne : S.Nonempty := ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hbB haA, hba⟩⟩
    obtain ⟨⟨j, i⟩, hjiS, hmin_gap⟩ := Finset.exists_min_image S (fun q ↦ q.2 - q.1) hS_ne
    have hji_mem := Finset.mem_filter.mp hjiS
    have hjB : j ∈ B := (Finset.mem_product.mp hji_mem.1).1
    have hiA : i ∈ A := (Finset.mem_product.mp hji_mem.1).2
    have hji : j < i := hji_mem.2
    have hgapA : ∀ k ∈ A, k ≤ j ∨ i ≤ k := fun k hkA ↦ by
      by_contra hmid; push Not at hmid
      have := hmin_gap (j, k) (Finset.mem_filter.mpr ⟨Finset.mk_mem_product hjB hkA, hmid.1⟩)
      dsimp only at this; omega
    have hgapB : ∀ k ∈ B, k ≤ j ∨ i ≤ k := fun k hkB ↦ by
      by_contra hmid; push Not at hmid
      have := hmin_gap (k, i) (Finset.mem_filter.mpr ⟨Finset.mk_mem_product hkB hiA, hmid.2⟩)
      dsimp only at this; omega
    let AL := A.filter (· ≤ j); let BL := B.filter (· ≤ j)
    let AR := A.filter (i ≤ ·); let BR := B.filter (i ≤ ·)
    have hleft_count : AL.card + BL.card ≤ j + 1 := by
      have hdisjL : Disjoint AL ((BL.erase j).image (· + 1)) :=
        Finset.disjoint_left.mpr fun x hxA hxB ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
          exact hcross y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
            (Finset.mem_filter.mp hxA).1
      have hle := Finset.card_le_card
        (show AL ∪ (BL.erase j).image (· + 1) ⊆ Finset.Icc 1 j from fun x hx ↦
          (Finset.mem_union.mp hx).elim
            (fun hxA ↦ by rw [Finset.mem_filter] at hxA
                          exact Finset.mem_Icc.mpr ⟨(hA_bounds x hxA.1).1, hxA.2⟩)
            (fun hxB ↦ by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
              have := Finset.ne_of_mem_erase hy
              have := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [Finset.card_union_of_disjoint hdisjL, Finset.card_image_of_injective _ Nat.succ_injective,
        Nat.card_Icc] at hle
      have hjBL : j ∈ BL := Finset.mem_filter.mpr ⟨hjB, le_rfl⟩
      have := Finset.card_erase_add_one hjBL; omega
    have hright_count : AR.card + BR.card ≤ l - i + 1 := by
      have hdisjR : Disjoint (AR.erase i) (BR.image (· + 1)) :=
        Finset.disjoint_left.mpr fun x hxA hxB ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
          exact hcross y (Finset.mem_filter.mp hy).1
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxA)).1
      have hle := Finset.card_le_card
        (show (AR.erase i) ∪ BR.image (· + 1) ⊆ Finset.Icc (i + 1) l from fun x hx ↦
          (Finset.mem_union.mp hx).elim
            (fun hxA ↦ by
              have := Finset.ne_of_mem_erase hxA
              have := hA_bounds x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxA)).1
              have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxA)).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun hxB ↦ by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
              have := hB_bounds y (Finset.mem_filter.mp hy).1; have := (Finset.mem_filter.mp hy).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      rw [Finset.card_union_of_disjoint hdisjR, Finset.card_image_of_injective _ Nat.succ_injective,
        Nat.card_Icc] at hle
      have hiAR : i ∈ AR := Finset.mem_filter.mpr ⟨hiA, le_rfl⟩
      have := Finset.card_erase_add_one hiAR; omega
    have split_card : ∀ (X : Finset ℕ), (∀ k ∈ X, k ≤ j ∨ i ≤ k) →
        X.card = (X.filter (· ≤ j)).card + (X.filter (i ≤ ·)).card := fun X hX ↦ by
      have hu : X = X.filter (· ≤ j) ∪ X.filter (i ≤ ·) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hk ↦ (hX k hk).imp (⟨hk, ·⟩) (⟨hk, ·⟩), fun h ↦ h.elim And.left And.left⟩
      conv_lhs => rw [hu]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2; omega)]
    have hAs : A.card = AL.card + AR.card := split_card A hgapA
    have hBs : B.card = BL.card + BR.card := split_card B hgapB
    obtain ⟨w, c, hc, hclen⟩ := mk_cross_cycle j i hjB hiA hji
    exact ⟨w, c, hc, le_trans (min_le_right _ _) (by omega)⟩
  -- Case 2: a ≤ b (minimal vine argument)
  have hab : a ≤ b := by omega
  have hex_vine : ∃ r : ℕ, ∃ L : List (VineLink p), IsVine p a b L ∧ L.length = r :=
    let ⟨L, hV⟩ := exists_vine h2 hp ha_b.1 hab (by omega); ⟨L.length, L, hV, rfl⟩
  classical
  obtain ⟨L, hV, hLlen⟩ := Nat.find_spec hex_vine
  have hmin : ∀ M : List (VineLink p), IsVine p a b M → L.length ≤ M.length := fun M hM ↦
    hLlen ▸ Nat.find_min' hex_vine ⟨M, hM, rfl⟩
  have hLpos : 0 < L.length := List.length_pos_iff.mpr hV.1
  obtain ⟨h1, h2v, h3, h4, h7, h8⟩ := minimal_vine_props hab hV hmin
  -- Left end-path Lpath from u0 to a
  let u0 := L[0].startIdx; have hu0_lt_a : u0 < a := hV.2.1 hLpos
  let A' := A.filter (u0 < ·)
  have hA'_ne : A'.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haA, hu0_lt_a⟩⟩
  let i' := A'.min' hA'_ne; have hi'_mem := Finset.mem_filter.mp (Finset.min'_mem A' hA'_ne)
  have hi'_le_a : i' ≤ a := Finset.le_max' A i' hi'_mem.1
  let Lpath : G.Walk (p.getVert u0) (p.getVert a) :=
    (pathSeg p 0 u0 (Nat.zero_le _) (by omega)).reverse.append
      (Walk.cons (Finset.mem_filter.mp hi'_mem.1).2 (pathSeg p i' a hi'_le_a (by omega)))
  have hLpath_isPath : Lpath.IsPath :=
    isPath_revSeg_cons_seg hp hi'_mem.2 hi'_le_a (by omega) (Finset.mem_filter.mp hi'_mem.1).2
  have hLpath_supp : ∀ z ∈ Lpath.support, ∃ k ≤ a, z = p.getVert k := fun z hz ↦ by
    rcases mem_support_append_iff.mp hz with hz1 | hz2
    · obtain ⟨k, _, hk2, rfl⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp
        (mem_support_reverse_iff.mp hz1); exact ⟨k, by omega, rfl⟩
    · simp only [Walk.support_cons, List.mem_cons, mem_support_pathSeg_iff] at hz2
      rcases hz2 with rfl | ⟨k, _, hk2, rfl⟩; exacts [⟨0, Nat.zero_le _, rfl⟩, ⟨k, hk2, rfl⟩]
  have hLpath_len : Lpath.length = u0 + 1 + (a - i') := by
    simp only [Lpath, Walk.length_append, Walk.length_reverse, Walk.length_cons, pathSeg_length]
    omega
  have hA_le_Lpath : A.card ≤ Lpath.length := by
    have hle := Finset.card_le_card (show A ⊆ Finset.Icc 1 u0 ∪ Finset.Icc i' a from fun k hkA ↦ by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hk : k ≤ u0
      · exact Or.inl ⟨(hA_bounds k hkA).1, hk⟩
      · exact Or.inr ⟨Finset.min'_le A' k (Finset.mem_filter.mpr ⟨hkA, by omega⟩),
          Finset.le_max' A k hkA⟩)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega), Nat.card_Icc, Nat.card_Icc] at hle; omega
  -- Right end-path Rpath from b to vr
  let vr := L[L.length - 1].endIdx
  have hb_lt_vr : b < vr := hV.2.2.1 hLpos; have hvr_le : vr ≤ l := L[L.length - 1].le_length
  let B' := B.filter (· < vr)
  have hB'_ne : B'.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbB, hb_lt_vr⟩⟩
  let j' := B'.max' hB'_ne; have hj'_mem := Finset.mem_filter.mp (Finset.max'_mem B' hB'_ne)
  have hb_le_j' : b ≤ j' := Finset.min'_le B j' hj'_mem.1
  let Rpath : G.Walk (p.getVert b) (p.getVert vr) :=
    (pathSeg p b j' hb_le_j' (by omega)).append
      (Walk.cons (Finset.mem_filter.mp hj'_mem.1).2.symm (pathSeg p vr l hvr_le le_rfl).reverse)
  have hRpath_isPath : Rpath.IsPath :=
    isPath_append_of_inter (pathSeg_isPath hp b j' hb_le_j' (by omega))
      (Walk.IsPath.cons (pathSeg_isPath hp vr l hvr_le le_rfl).reverse
        (by rw [mem_support_reverse_iff, mem_support_pathSeg_iff]; rintro ⟨k, hk1, hk2, heq⟩
            have := (getVert_inj_of_isPath hp (by omega) hk2).mp heq; omega))
      fun z hz1 hz2 ↦ by
        obtain ⟨k1, _, hk1, rfl⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp hz1
        simp only [Walk.support_cons, List.mem_cons, mem_support_reverse_iff,
          mem_support_pathSeg_iff] at hz2
        rcases hz2 with heq | ⟨k2, _, hk2_2, heq⟩
        · exact heq
        · have := (getVert_inj_of_isPath hp (by omega) hk2_2).mp heq; omega
  have hRpath_supp : ∀ z ∈ Rpath.support, ∃ k, b ≤ k ∧ k ≤ l ∧ z = p.getVert k := fun z hz ↦ by
    rcases mem_support_append_iff.mp hz with hz1 | hz2
    · obtain ⟨k, hk1, _, rfl⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp hz1
      exact ⟨k, hk1, by omega, rfl⟩
    · simp only [Walk.support_cons, List.mem_cons, mem_support_reverse_iff,
        mem_support_pathSeg_iff] at hz2
      rcases hz2 with rfl | ⟨k, _, hk2, rfl⟩
      exacts [⟨j', hb_le_j', by omega, rfl⟩, ⟨k, by omega, hk2, rfl⟩]
  have hRpath_len : Rpath.length = (j' - b) + 1 + (l - vr) := by
    simp only [Rpath, Walk.length_append, Walk.length_cons, Walk.length_reverse, pathSeg_length]
    omega
  have hB_le_Rpath : B.card ≤ Rpath.length := by
    have hle := Finset.card_le_card (show B ⊆ Finset.Icc b j' ∪ Finset.Icc vr (l - 1) from
      fun k hkB ↦ by
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        by_cases hk : k < vr
        · exact Or.inl ⟨Finset.min'_le B k hkB,
            Finset.le_max' B' k (Finset.mem_filter.mpr ⟨hkB, hk⟩)⟩
        · exact Or.inr ⟨by omega, (hB_bounds k hkB).2⟩)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega), Nat.card_Icc, Nat.card_Icc] at hle; omega
  have hu0_ne_vr : p.getVert u0 ≠ p.getVert vr := fun heq ↦ by
    have := (getVert_inj_of_isPath hp (by omega) hvr_le).mp heq; omega
  -- Unify L.length = 1 and L.length ≥ 2 via exists_disjoint_vine_paths
  obtain ⟨sLo, sHi, PLo, PHi0, hstarts, hPLo, hPHi0, hdisj0, hsupp0⟩ :=
    exists_disjoint_vine_paths hp hLpos hV h1 h3 h4 h7 h8 L.length (by omega) le_rfl
  let vLo := vineEndLo a L L.length
  have hHi_eq : vineEndHi L L.length = vr := by rw [vineEndHi]; split_ifs <;> omega
  let PHi : G.Walk sHi (p.getVert vr) := PHi0.copy rfl (by rw [hHi_eq])
  have hPHi : PHi.IsPath := by simpa [PHi] using hPHi0
  have hdisj_mid : PLo.support.Disjoint PHi.support := by simpa [PHi] using hdisj0
  have hsupp_mid : ∀ z, z ∈ PLo.support ∨ z ∈ PHi.support →
      (∃ (j : ℕ) (hj : j < L.length), z ∉ p.support ∧ z ∈ L[j].walk.support) ∨
      (∃ k ≤ l, z = p.getVert k ∧ (k = u0 ∨ (a ≤ k ∧ k ≤ vLo) ∨ k = vr)) := fun z hz ↦ by
    simpa only [PHi, Walk.support_copy, hHi_eq] using hsupp0 z (by simpa [PHi] using hz)
  have hvLo_le_b : vLo ≤ b := by
    dsimp only [vLo, vineEndLo]; split_ifs with h; exacts [h2v h.1, hab]
  have ha_le_vLo : a ≤ vLo := by
    dsimp only [vLo, vineEndLo]; split_ifs with h
    · have hmono : ∀ t (ht : t < L.length), L[0].endIdx ≤ L[t].endIdx := fun t ht ↦ by
        induction t with
        | zero => exact le_rfl
        | succ t iht => exact le_of_lt (lt_of_le_of_lt (iht (by omega)) (h7 t ht))
      exact le_of_lt (lt_of_lt_of_le (h4 hLpos) (hmono (L.length - 2) (by omega)))
    · exact le_rfl
  let Rbridge : G.Walk (p.getVert vLo) (p.getVert vr) :=
    (pathSeg p vLo b hvLo_le_b (by omega)).append Rpath
  have hRbridge_isPath : Rbridge.IsPath :=
    isPath_append_of_inter (pathSeg_isPath hp vLo b hvLo_le_b (by omega)) hRpath_isPath
      fun z hz1 hz2 ↦ by
        obtain ⟨k1, _, hk1, rfl⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp hz1
        obtain ⟨k2, _, hk2, heq⟩ := hRpath_supp _ hz2
        have := (getVert_inj_of_isPath hp (by omega) hk2).mp heq; congr 1; omega
  have hRbridge_supp : ∀ z ∈ Rbridge.support, ∃ k, vLo ≤ k ∧ k ≤ l ∧ z = p.getVert k :=
    fun z hz ↦ (mem_support_append_iff.mp hz).elim
      (fun hz1 ↦ let ⟨k, h1, _, h⟩ := (mem_support_pathSeg_iff p _ _ _ _ z).mp hz1
        ⟨k, h1, by omega, h⟩)
      (fun hz2 ↦ let ⟨k, _, h2, h⟩ := hRpath_supp z hz2; ⟨k, by omega, h2, h⟩)
  have hRbridge_len : Rbridge.length = (b - vLo) + Rpath.length := by
    simp only [Rbridge, Walk.length_append, pathSeg_length]
  have hL_inter_R : ∀ z, z ∈ Lpath.support → z ∈ Rbridge.support → z = p.getVert a :=
    fun z hzL hzR ↦ by
      obtain ⟨k1, _, rfl⟩ := hLpath_supp z hzL; obtain ⟨k2, _, hk2, heq⟩ := hRbridge_supp _ hzR
      have := (getVert_inj_of_isPath hp (by omega) hk2).mp heq; congr 1; omega
  have hL_inter_mid : ∀ z, z ∈ Lpath.support → z ∈ PLo.support ∨ z ∈ PHi.support →
      z = p.getVert u0 ∨ z = p.getVert a := fun z hzL hzM ↦ by
    obtain ⟨k1, _, rfl⟩ := hLpath_supp z hzL
    rcases hsupp_mid _ hzM with ⟨_, _, hnp, _⟩ | ⟨k2, hk2, heq, hc⟩
    · exact absurd (Walk.getVert_mem_support p k1) hnp
    · have := (getVert_inj_of_isPath hp (by omega) hk2).mp heq
      rcases hc with _ | ⟨_, _⟩ | _ <;> [exact .inl (by congr 1; omega);
        exact .inr (by congr 1; omega); omega]
  have hR_inter_mid : ∀ z, z ∈ Rbridge.support → z ∈ PLo.support ∨ z ∈ PHi.support →
      z = p.getVert vLo ∨ z = p.getVert vr := fun z hzR hzM ↦ by
    obtain ⟨k1, _, hk1_2, rfl⟩ := hRbridge_supp z hzR
    rcases hsupp_mid _ hzM with ⟨_, _, hnp, _⟩ | ⟨k2, hk2, heq, hc⟩
    · exact absurd (Walk.getVert_mem_support p k1) hnp
    · have := (getVert_inj_of_isPath hp hk1_2 hk2).mp heq
      rcases hc with _ | ⟨_, _⟩ | _ <;> [omega; exact .inl (by congr 1; omega);
        exact .inr (by congr 1; omega)]
  have hPLo_R : (PLo.append Rbridge).IsPath :=
    isPath_append_of_inter hPLo hRbridge_isPath fun z hzPLo hzR ↦
      (hR_inter_mid z hzR (Or.inl hzPLo)).resolve_right fun h ↦
        hdisj_mid (h ▸ hzPLo) (Walk.end_mem_support PHi)
  rcases hstarts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let P1 : G.Walk (p.getVert u0) (p.getVert vr) := Lpath.append (PLo.append Rbridge)
    have hP1_path : P1.IsPath := isPath_append_of_inter hLpath_isPath hPLo_R fun z hzL hzMR ↦
      (mem_support_append_iff.mp hzMR).elim
        (fun hzPLo ↦ (hL_inter_mid z hzL (Or.inl hzPLo)).resolve_left fun h ↦
          hdisj_mid (h ▸ hzPLo) (Walk.start_mem_support PHi))
        (hL_inter_R z hzL)
    have hdisj_cyc : ∀ z, z ∈ P1.support → z ∈ PHi.support →
        z = p.getVert u0 ∨ z = p.getVert vr := fun z hzP1 hzPHi ↦ by
      rcases mem_support_append_iff.mp hzP1 with hzL | hzMR
      · exact Or.inl ((hL_inter_mid z hzL (Or.inr hzPHi)).resolve_right fun h ↦
          hdisj_mid (Walk.start_mem_support PLo) (h ▸ hzPHi))
      · rcases mem_support_append_iff.mp hzMR with hzPLo | hzR
        · exact absurd hzPHi (hdisj_mid hzPLo)
        · exact Or.inr ((hR_inter_mid z hzR (Or.inr hzPHi)).resolve_left fun h ↦
            hdisj_mid (Walk.end_mem_support PLo) (h ▸ hzPHi))
    have hPHi_pos : 1 ≤ PHi.length := by
      by_contra h0; exact hu0_ne_vr (Walk.eq_of_length_eq_zero (p := PHi) (by omega))
    have hP1_len : P1.length = Lpath.length + PLo.length + Rbridge.length := by
      simp only [P1, Walk.length_append]; omega
    refine ⟨p.getVert u0, P1.append PHi.reverse,
      isCycle_append_reverse_of_disjoint_internal hP1_path hPHi hu0_ne_vr hdisj_cyc (by omega), ?_⟩
    rw [Walk.length_append, Walk.length_reverse]; exact le_trans (min_le_right _ _) (by omega)
  · let P1 : G.Walk (p.getVert u0) (p.getVert vr) := PLo.append Rbridge
    let P2 : G.Walk (p.getVert u0) (p.getVert vr) := Lpath.append PHi
    have hP2_path : P2.IsPath := isPath_append_of_inter hLpath_isPath hPHi fun z hzL hzPHi ↦
      (hL_inter_mid z hzL (Or.inr hzPHi)).resolve_left fun h ↦
        hdisj_mid (Walk.start_mem_support PLo) (h ▸ hzPHi)
    have hdisj_cyc : ∀ z, z ∈ P1.support → z ∈ P2.support →
        z = p.getVert u0 ∨ z = p.getVert vr := fun z hzP1 hzP2 ↦ by
      rcases mem_support_append_iff.mp hzP1 with hzPLo | hzR
      · rcases mem_support_append_iff.mp hzP2 with hzL | hzPHi
        · exact Or.inl ((hL_inter_mid z hzL (Or.inl hzPLo)).resolve_right fun h ↦
            hdisj_mid (h ▸ hzPLo) (Walk.start_mem_support PHi))
        · exact absurd hzPHi (hdisj_mid hzPLo)
      · rcases mem_support_append_iff.mp hzP2 with hzL | hzPHi
        · exfalso
          obtain ⟨k1, _, rfl⟩ := hLpath_supp z hzL; obtain ⟨k2, _, hk2, heq⟩ := hRbridge_supp _ hzR
          have := (getVert_inj_of_isPath hp (by omega) hk2).mp heq
          have hav : p.getVert a = p.getVert vLo := by congr 1; omega
          exact hdisj_mid (hav.symm ▸ Walk.end_mem_support PLo) (Walk.start_mem_support PHi)
        · exact Or.inr ((hR_inter_mid z hzR (Or.inr hzPHi)).resolve_left fun h ↦
            hdisj_mid (Walk.end_mem_support PLo) (h ▸ hzPHi))
    have hPHi_pos : 1 ≤ PHi.length := by
      by_contra h0
      exact (fun heq ↦ by have := (getVert_inj_of_isPath hp (by omega) hvr_le).mp heq; omega)
        (Walk.eq_of_length_eq_zero (p := PHi) (by omega))
    have hP1_len : P1.length = PLo.length + Rbridge.length := Walk.length_append _ _
    have hP2_len : P2.length = Lpath.length + PHi.length := Walk.length_append _ _
    refine ⟨p.getVert u0, P1.append P2.reverse,
      isCycle_append_reverse_of_disjoint_internal hPLo_R hP2_path hu0_ne_vr hdisj_cyc (by omega),
      ?_⟩
    rw [Walk.length_append, Walk.length_reverse]; exact le_trans (min_le_right _ _) (by omega)

/-! ### Dirac's long cycle theorem with at most one exceptional vertex -/

private theorem two_le_degree_of_isVertexConnected_two [Fintype V] [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (v : V) : 2 ≤ G.degree v := by
  classical
  have hcard : 3 ≤ Fintype.card V := by
    have := h2.add_one_le_natCard; rwa [Nat.card_eq_fintype_card] at this
  by_contra hlt
  by_cases h0 : G.degree v = 0
  · obtain ⟨w, hwv⟩ : ∃ w : V, w ≠ v := by
      by_contra h; push Not at h
      have := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ by rw [h a, h b]⟩; omega
    obtain ⟨p⟩ := h2.connected (by decide) v w
    cases p with
    | nil => exact hwv rfl
    | cons hadj _ =>
      have : 0 < G.degree v := Finset.card_pos.mpr ⟨_, (mem_neighborFinset G v _).mpr hadj⟩; omega
  · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp
      (show (G.neighborFinset v).card = 1 by rw [card_neighborFinset_eq_degree]; omega)
    have hss : ({v, z} : Finset V) ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ by
        have := congrArg Finset.card heq; rw [Finset.card_univ] at this
        have := Finset.card_le_two (a := v) (b := z); omega⟩
    obtain ⟨w, _, hw⟩ := Finset.exists_of_ssubset hss
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hzv : v ≠ z := fun heq ↦ G.loopless.irrefl v ((mem_neighborFinset G v z).mp
      (by rw [hz_eq]; exact Finset.mem_singleton_self z) |> fun h ↦ heq ▸ h)
    obtain ⟨W, hW⟩ := ((isVertexReachable_iff_exists_walk (G := G) (k := 2) (u := v) (v := w)).mp
      (h2.isVertexReachable v w)) (s := {z}) (by rw [Set.encard_singleton]; decide)
      (by simpa using hzv) (by simpa using hw.2)
    cases W with
    | nil => exact hw.1 rfl
    | @cons _ y _ hadj _ =>
      exact hW y (by simp) (by
        simp [Finset.mem_singleton.mp (hz_eq ▸ (mem_neighborFinset G v y).mpr hadj)])

private theorem exists_longest_isPath [Finite V] (hV : Nonempty V) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧
      ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length := by
  classical
  have := Fintype.ofFinite V
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = k
  have hS_ne : S.Nonempty := let ⟨v0⟩ := hV
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      v0, v0, .nil, Walk.IsPath.nil, rfl⟩⟩
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  refine ⟨a, b, p, hp, fun x y q hq ↦ ?_⟩
  have hq_le : q.length < Fintype.card V + 1 := by
    have := List.Nodup.length_le_card hq.support_nodup; rw [Walk.length_support] at this; omega
  rw [hplen]; exact Finset.le_max' S q.length
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_le, x, y, q, hq, rfl⟩)

private theorem neighbor_mem_support_of_longest_isPath {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    {w : V} (haw : G.Adj a w) : w ∈ p.support := by
  by_contra hnot
  have hle := hmax (Walk.cons haw.symm p) (Walk.IsPath.cons hp hnot)
  simp only [Walk.length_cons] at hle; omega

private theorem degree_le_length_of_longest_isPath [Fintype V] [DecidableRel G.Adj]
    {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    G.degree a ≤ p.length := by
  classical
  have hle := Finset.card_le_card (show G.neighborFinset a ⊆ p.support.toFinset.erase a from
    fun w hw ↦ Finset.mem_erase.mpr ⟨((mem_neighborFinset G a w).mp hw).ne.symm,
      List.mem_toFinset.mpr (neighbor_mem_support_of_longest_isPath hp hmax
        ((mem_neighborFinset G a w).mp hw))⟩)
  rw [card_neighborFinset_eq_degree] at hle
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  have := Finset.card_erase_add_one (List.mem_toFinset.mpr (Walk.start_mem_support p)); omega

private theorem rotate_longest_path_start [Fintype V] [DecidableRel G.Adj]
    {u b : V} {p : G.Walk u b} (hp : p.IsPath)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hdeg : 2 ≤ G.degree u) :
    ∃ (a' : V) (q : G.Walk a' b), q.IsPath ∧ q.length = p.length ∧ a' ≠ u := by
  classical
  have hlen : 2 ≤ p.length := le_trans hdeg (degree_le_length_of_longest_isPath hp hmax)
  have hu0 : p.getVert 0 = u := Walk.getVert_zero p
  obtain ⟨w, hw_nb, hw_ne1⟩ := Finset.exists_mem_ne
    (show 1 < (G.neighborFinset u).card by rw [card_neighborFinset_eq_degree]; omega) (p.getVert 1)
  have hw_adj : G.Adj u w := (mem_neighborFinset G u w).mp hw_nb
  obtain ⟨j, hj_le, rfl⟩ :=
    (mem_support_iff_exists_getVert p w).mp (neighbor_mem_support_of_longest_isPath hp hmax hw_adj)
  have hj0 : j ≠ 0 := by rintro rfl; rw [hu0] at hw_adj; exact G.loopless.irrefl u hw_adj
  have hj1 : j ≠ 1 := fun h ↦ hw_ne1 (by rw [h])
  have h0j : G.Adj (p.getVert 0) (p.getVert j) := by rwa [hu0]
  let q0 : G.Walk (p.getVert (j - 1)) (p.getVert p.length) :=
    (pathSeg p 0 (j - 1) (Nat.zero_le _) (by omega)).reverse.append
      (Walk.cons h0j (pathSeg p j p.length hj_le le_rfl))
  refine ⟨p.getVert (j - 1), q0.copy rfl (Walk.getVert_length p),
    by simpa [q0] using isPath_revSeg_cons_seg hp (by omega) hj_le le_rfl h0j, ?_, fun heq ↦ ?_⟩
  · simp only [Walk.length_copy, q0, Walk.length_append, Walk.length_reverse, Walk.length_cons,
      pathSeg_length]; omega
  · have := (getVert_inj_of_isPath hp (by omega) (Nat.zero_le _)).mp (heq.trans hu0.symm); omega

private theorem exists_edge_leaving_finset [Fintype V] (hconn : G.Connected)
    {S : Finset V} (hSne : S.Nonempty) (hScard : S.card < Fintype.card V) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ S := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show Finset.univ ⊆ S from fun z _ ↦ h z)
    rw [Finset.card_univ] at this; omega
  obtain ⟨x0, hx0⟩ := hSne; obtain ⟨W⟩ := hconn x0 z
  obtain ⟨y, B, _, _, hy_out, hy_first, _⟩ := Walk.exists_eq_append_of_exists_mem_support
    (Finset.univ \ S) W ⟨z, Walk.end_mem_support W, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
  have hy_notS : y ∉ S := (Finset.mem_sdiff.mp hy_out).2
  cases hB : B.reverse with
  | nil =>
    have hlen : B.length = 0 := by have := congrArg Walk.length hB; simpa using this
    exact absurd (Walk.eq_of_length_eq_zero hlen ▸ hx0) hy_notS
  | @cons _ x _ hyx _ =>
    exact ⟨x, by_contra fun hxn ↦ hy_first x (mem_support_reverse_iff.mp (by rw [hB]; simp))
      hyx.ne.symm (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxn⟩), y, hy_notS, hyx.symm⟩

/-- **Dirac's long cycle theorem with at most one exceptional vertex**: if `G` is a 2-connected
finite simple graph and every vertex other than a designated vertex `u` has degree at least
`d ≥ 2`, then `G` contains a simple cycle of length at least `min (Fintype.card V) (2 * d)`. -/
theorem exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one
    [Fintype V] [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (u : V) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, v ≠ u → d ≤ G.degree v) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ min (Fintype.card V) (2 * d) ≤ c.length := by
  classical
  obtain ⟨a0, b0, p0, hp0, hmax0⟩ := exists_longest_isPath (G := G) h2.nonempty
  have hdeg_all := two_le_degree_of_isVertexConnected_two h2
  have hlen0 : 2 ≤ p0.length :=
    le_trans (hdeg_all a0) (degree_le_length_of_longest_isPath hp0 hmax0)
  have hab0 : a0 ≠ b0 := fun heq ↦ by
    subst heq; cases p0 with
    | nil => simp at hlen0
    | cons _ p' =>
      have hnd := hp0.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.end_mem_support p')
  have hex_q : ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ q.length = p0.length ∧ a ≠ u ∧ b ≠ u := by
    by_cases ha : a0 = u
    · subst ha; obtain ⟨a', q, hq, hqlen, ha'⟩ := rotate_longest_path_start hp0 hmax0 (hdeg_all a0)
      exact ⟨a', b0, q, hq, hqlen, ha', hab0.symm⟩
    · by_cases hb : b0 = u
      · subst hb
        obtain ⟨b', q, hq, hqlen, hb'⟩ := rotate_longest_path_start hp0.reverse
          (fun _ _ r hr ↦ by rw [Walk.length_reverse]; exact hmax0 r hr) (hdeg_all b0)
        rw [Walk.length_reverse] at hqlen
        exact ⟨a0, b', q.reverse, hq.reverse, by simpa using hqlen, ha, hb'⟩
      · exact ⟨a0, b0, p0, hp0, rfl, ha, hb⟩
  obtain ⟨a, b, q, hq, hqlen, hau, hbu⟩ := hex_q
  have hmax : ∀ ⦃x y : V⦄ (r : G.Walk x y), r.IsPath → r.length ≤ q.length := fun _ _ r hr ↦
    hqlen ▸ hmax0 r hr
  obtain ⟨w, c, hc, hclen⟩ :=
    exists_isCycle_length_ge_min_of_isPath_of_isVertexConnected_two h2 q hq
      (le_trans hd (le_trans (hdeg a hau) (degree_le_length_of_longest_isPath hq hmax)))
  have hna : (G.neighborFinset a ∩ q.support.toFinset).card = G.degree a := by
    rw [← card_neighborFinset_eq_degree]; congr 1; rw [Finset.inter_eq_left]
    exact fun x hx ↦ List.mem_toFinset.mpr
      (neighbor_mem_support_of_longest_isPath hq hmax ((mem_neighborFinset G a x).mp hx))
  have hnb : (G.neighborFinset b ∩ q.support.toFinset).card = G.degree b := by
    rw [← card_neighborFinset_eq_degree]; congr 1; rw [Finset.inter_eq_left]
    exact fun x hx ↦ List.mem_toFinset.mpr (mem_support_reverse_iff.mp
      (neighbor_mem_support_of_longest_isPath hq.reverse
        (fun _ _ r hr ↦ by rw [Walk.length_reverse]; exact hmax r hr)
        ((mem_neighborFinset G b x).mp hx)))
  have hclen' : min (q.length + 1) (2 * d) ≤ c.length :=
    le_trans (min_le_min_left _ (by rw [hna, hnb]; have := hdeg a hau; have := hdeg b hbu; omega))
      hclen
  by_cases hbig : min (Fintype.card V) (2 * d) ≤ q.length + 1
  · exact ⟨w, c, hc, le_trans (le_min hbig (min_le_right _ _)) hclen'⟩
  · exfalso
    have hlt_min : q.length + 1 < min (Fintype.card V) (2 * d) := not_le.mp hbig
    have hq_lt_card : q.length + 1 < Fintype.card V := lt_of_lt_of_le hlt_min (min_le_left _ _)
    have hq_lt_2d : q.length + 1 < 2 * d := lt_of_lt_of_le hlt_min (min_le_right _ _)
    have hc_ge : q.length + 1 ≤ c.length := by rwa [min_eq_left (le_of_lt hq_lt_2d)] at hclen'
    have hc_le : c.length ≤ q.length + 1 := by
      obtain ⟨_, r, hr, hrlen, _⟩ :=
        Walk.IsCycle.exists_isPath_from_mem_support hc (Walk.start_mem_support c)
      have := hmax r hr; have := hc.three_le_length; omega
    have hsupp_card : c.support.toFinset.card = c.length := by
      have htail : c.support.toFinset = c.support.tail.toFinset := by
        ext z; simp only [List.mem_toFinset]
        refine ⟨fun hz ↦ ?_, List.mem_of_mem_tail⟩
        cases c with
        | nil => exact absurd rfl hc.ne_nil
        | cons _ c' =>
          simp only [Walk.support_cons, List.mem_cons, List.tail_cons] at hz ⊢
          exact hz.elim (fun hzw ↦ hzw ▸ Walk.end_mem_support c') id
      rw [htail, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
        Walk.length_support]; omega
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_edge_leaving_finset (h2.connected (by decide))
      ⟨w, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩ (by omega)
    obtain ⟨_, r, hr, hrlen, hrsupp⟩ :=
      Walk.IsCycle.exists_isPath_from_mem_support hc (List.mem_toFinset.mp hxS)
    have hle := hmax (Walk.cons hxy.symm r)
      (Walk.IsPath.cons hr fun h ↦ hyS (List.mem_toFinset.mpr ((hrsupp y).mp h)))
    simp only [Walk.length_cons] at hle; omega

/-- **Dirac's long cycle theorem (1952)**: every 2-connected finite simple graph `G` with minimum
degree at least `d ≥ 2` contains a simple cycle of length at least `min (Fintype.card V) (2 * d)`.
-/
theorem exists_isCycle_length_ge_min_of_isVertexConnected_two
    [Fintype V] [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ min (Fintype.card V) (2 * d) ≤ c.length := by
  obtain ⟨u⟩ := h2.nonempty
  exact exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one h2 u hd fun v _ ↦ hdeg v

/-- Contrapositive of Dirac's long cycle theorem with one exceptional vertex for `IsLongCycleFree`
graphs: a 2-connected `m`-long-cycle-free graph with `m ≤ min (Fintype.card V) (2 * d)` and
`2 ≤ d` has a vertex other than `u` of degree strictly less than `d`. -/
theorem IsLongCycleFree.exists_ne_degree_lt_of_isVertexConnected_two
    [Fintype V] [DecidableRel G.Adj]
    {m d : ℕ} (hfree : G.IsLongCycleFree m) (h2 : G.IsVertexConnected 2) (u : V)
    (hd : 2 ≤ d) (hm : m ≤ min (Fintype.card V) (2 * d)) :
    ∃ v : V, v ≠ u ∧ G.degree v < d := by
  by_contra h; push Not at h
  obtain ⟨_, c, hc, hlen⟩ :=
    exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one h2 u hd h
  have := (isLongCycleFree_def G m).mp hfree c hc; omega

/-- Contrapositive of Dirac's long cycle theorem for `IsLongCycleFree` graphs: a 2-connected
`m`-long-cycle-free graph with `m ≤ min (Fintype.card V) (2 * d)` and `2 ≤ d` has a vertex of
degree strictly less than `d`. -/
theorem IsLongCycleFree.exists_degree_lt_of_isVertexConnected_two
    [Fintype V] [DecidableRel G.Adj]
    {m d : ℕ} (hfree : G.IsLongCycleFree m) (h2 : G.IsVertexConnected 2)
    (hd : 2 ≤ d) (hm : m ≤ min (Fintype.card V) (2 * d)) :
    ∃ v : V, G.degree v < d := by
  obtain ⟨u⟩ := h2.nonempty
  obtain ⟨v, _, hv⟩ := hfree.exists_ne_degree_lt_of_isVertexConnected_two h2 u hd hm
  exact ⟨v, hv⟩

/-- In a 2-connected `m`-long-cycle-free finite simple graph with minimum degree at least `d ≥ 2`,
one has `min (Fintype.card V) (2 * d) < m`. -/
theorem IsLongCycleFree.min_card_two_mul_lt_of_isVertexConnected_two
    [Fintype V] [DecidableRel G.Adj]
    {m d : ℕ} (hfree : G.IsLongCycleFree m) (h2 : G.IsVertexConnected 2)
    (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ G.degree v) :
    min (Fintype.card V) (2 * d) < m := by
  obtain ⟨_, c, hc, hlen⟩ := exists_isCycle_length_ge_min_of_isVertexConnected_two h2 hd hdeg
  exact lt_of_le_of_lt hlen ((isLongCycleFree_def G m).mp hfree c hc)

/-! ### Erdős–Gallai Hamiltonian path from a non-isolated vertex (1959) -/

/-- **Erdős–Gallai Hamiltonian path theorem (1959)**: if `u` is a non-isolated vertex of a finite
simple graph `G` on at most `2 * k - 1` vertices (`2 ≤ k`) and every vertex other than `u` has
degree at least `k`, then `G` has a Hamiltonian path starting at `u`. -/
theorem exists_isHamiltonian_walk_from_of_degree_ge
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u : V) (hu : 0 < G.degree u) {k : ℕ} (hk : 2 ≤ k)
    (hcard : Fintype.card V ≤ 2 * k - 1)
    (hdeg : ∀ v : V, v ≠ u → k ≤ G.degree v) :
    ∃ (v : V) (p : G.Walk u v), p.IsHamiltonian := by
  classical
  let S : Set V := ({u}ᶜ : Set V)
  let G' : SimpleGraph S := G.induce S
  have hcardS : Fintype.card S = Fintype.card V - 1 := by
    have heq : Fintype.card S = Fintype.card {x : V // ¬ x = u} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
    rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hdeg_G' : ∀ x : S, k - 1 ≤ G'.degree x := fun x ↦ by
    have hkx : k ≤ G.degree x.val := hdeg x.val x.property
    have hbij : ((G.neighborFinset x.val).erase u).card = G'.degree x := by
      rw [← card_neighborFinset_eq_degree]; symm
      refine Finset.card_bij (fun y _ ↦ y.val)
        (fun y hy ↦ Finset.mem_erase.mpr ⟨y.property, (mem_neighborFinset G x.val y.val).mpr
          ((mem_neighborFinset G' x y).mp hy)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ by
          rw [Finset.mem_erase, mem_neighborFinset] at hz
          exact ⟨⟨z, hz.1⟩, (mem_neighborFinset G' x ⟨z, hz.1⟩).mpr hz.2, rfl⟩
    have hge : G.degree x.val - 1 ≤ ((G.neighborFinset x.val).erase u).card := by
      rw [← card_neighborFinset_eq_degree]; exact Finset.pred_card_le_card_erase
    omega
  obtain ⟨w, hw_nb⟩ := Finset.card_pos.mp (by rwa [card_neighborFinset_eq_degree (G := G)])
  have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_nb
  let w' : S := ⟨w, huw.ne.symm⟩
  have hcardS_ge2 : 2 ≤ Fintype.card S := by
    have := hdeg w huw.ne.symm; have := G.degree_lt_card_verts w; omega
  by_cases hcardS3 : 3 ≤ Fintype.card S
  · have hham : G'.IsHamiltonian := isHamiltonian_of_dirac hcardS3 fun x ↦ by
      have := hdeg_G' x; omega
    obtain ⟨_, c, hc⟩ := hham (by omega)
    obtain ⟨z', q, hq_path, _, hq_supp⟩ :=
      Walk.IsCycle.exists_isPath_from_mem_support hc.isCycle (hc.mem_support w')
    let qG := q.map (Embedding.induce S).toHom
    have hu_not_qG : u ∉ qG.support := fun hu_mem ↦ by
      rw [Walk.support_map, List.mem_map] at hu_mem; obtain ⟨y, _, hy⟩ :=
          hu_mem; exact y.property hy
    let p : G.Walk u z'.val := Walk.cons huw qG
    have hp_path : p.IsPath :=
      Walk.IsPath.cons (hq_path.map (Embedding.induce (G := G) S).injective) hu_not_qG
    refine ⟨z'.val, p, fun x ↦ ?_⟩
    have hx_mem : x ∈ p.support := by
      by_cases hxu : x = u
      · exact hxu ▸ Walk.start_mem_support p
      · exact List.mem_cons_of_mem u (by
          change x ∈ (q.map (Embedding.induce (G := G) S).toHom).support
          rw [Walk.support_map, List.mem_map]
          exact ⟨⟨x, hxu⟩, (hq_supp ⟨x, hxu⟩).mpr (hc.mem_support _), rfl⟩)
    rw [List.Nodup.count hp_path.support_nodup]; simp [hx_mem]
  · have hcardS2 : Fintype.card S = 2 := by omega
    obtain ⟨z', hz'_nb⟩ := Finset.card_pos.mp
      (show 0 < (G'.neighborFinset w').card by
        rw [card_neighborFinset_eq_degree]; have := hdeg_G' w'; omega)
    have hwz' : G'.Adj w' z' := (mem_neighborFinset G' w' z').mp hz'_nb
    have hwz : G.Adj w z'.val := hwz'
    let p : G.Walk u z'.val := Walk.cons huw (Walk.cons hwz .nil)
    have hp_nodup : p.support.Nodup := by
      simp only [p, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
      exact ⟨⟨huw.ne, fun h ↦ z'.property (h ▸ Set.mem_singleton u)⟩,
        fun h ↦ hwz'.ne (Subtype.ext h), not_false⟩
    refine ⟨z'.val, p, fun x ↦ ?_⟩
    have hx_mem : x ∈ p.support := by
      by_cases hxu : x = u
      · simp [p, hxu]
      · have hmem : (⟨x, hxu⟩ : S) ∈ ({w', z'} : Finset S) :=
          (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hwz'.ne, hcardS2])) ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
        rcases hmem with rfl | rfl <;> simp [p]
    rw [List.Nodup.count hp_nodup]; simp [hx_mem]

/-! ### Sharpness and non-vacuity witnesses -/

private theorem isVertexConnected_two_of_hub_walk [Fintype V] (hcard : 3 ≤ Fintype.card V)
    (hhub : ∀ x : V, ∃ h : V, ∀ w : V, w ≠ x → ∃ p : G.Walk w h, ∀ z ∈ p.support, z ≠ x) :
    G.IsVertexConnected 2 := by
  classical
  rw [isVertexConnected_def]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard, fun u v ↦ ?_⟩
  rw [isVertexReachable_iff_exists_walk]; intro s hs hu hv
  have hex : ∃ x : V, x ∉ ({u, v} : Finset V) ∧ s ⊆ {x} := by
    by_cases hemp : s = ∅
    · obtain ⟨x, _, hx⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ ({u, v} : Finset V), fun heq ↦ by
          have := congrArg Finset.card heq; rw [Finset.card_univ] at this
          have := Finset.card_le_two (a := u) (b := v); omega⟩)
      exact ⟨x, hx, by simp [hemp]⟩
    · obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hemp
      refine ⟨x, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hu (h ▸ hx), fun h ↦ hv (h ▸ hx)⟩, fun y hy ↦ by_contra fun hne ↦
        not_lt_of_ge ((Set.encard_pair (Ne.symm hne)).symm.trans_le
          (Set.encard_le_encard (Set.pair_subset hx hy))) hs⟩
  obtain ⟨x, hxuv, hs_sub⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxuv
  obtain ⟨h, hw⟩ := hhub x
  obtain ⟨p1, hp1⟩ := hw u (Ne.symm hxuv.1); obtain ⟨p2, hp2⟩ := hw v (Ne.symm hxuv.2)
  exact ⟨p1.append p2.reverse, fun z hz hzs ↦ (mem_support_append_iff.mp hz).elim
    (fun h1 ↦ hp1 z h1 (hs_sub hzs)) (fun h2 ↦ hp2 z (mem_support_reverse_iff.mp h2) (hs_sub hzs))⟩

private def k24Witness : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private local instance instDecidableRelK24Witness : DecidableRel k24Witness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

private theorem isVertexConnected_two_k24Witness : k24Witness.IsVertexConnected 2 := by
  refine isVertexConnected_two_of_hub_walk (by decide) fun x ↦ ?_
  let a : Fin 6 := if x = 0 then 1 else 0; let r : Fin 6 := if x = 2 then 3 else 2
  have ha_ne : a ≠ x := by fin_cases x <;> decide
  have hr_ne : r ≠ x := by fin_cases x <;> decide
  have ha_lt : a.val < 2 := by fin_cases x <;> decide
  have hr_ge : 2 ≤ r.val := by fin_cases x <;> decide
  refine ⟨a, fun w hwx ↦ ?_⟩
  by_cases hw : w.val < 2
  · have hwr : k24Witness.Adj w r := Or.inl ⟨hw, hr_ge⟩
    have hra : k24Witness.Adj r a := Or.inr ⟨hr_ge, ha_lt⟩
    exact ⟨Walk.cons hwr (Walk.cons hra .nil), by simp [hwx, hr_ne, ha_ne]⟩
  · have hwa : k24Witness.Adj w a := Or.inr ⟨by omega, ha_lt⟩
    exact ⟨Walk.cons hwa .nil, by simp [hwx, ha_ne]⟩

/-- Sharpness witness for Dirac's long cycle theorem at `d = 2`: the complete bipartite graph
`K_{2, 4}` on `Fin 6` is 2-connected, has minimum degree at least `2`, contains a cycle of length
`4 = min 6 (2 * 2)`, and is `5`-long-cycle-free. -/
theorem exists_isVertexConnected_two_degree_ge_two_isLongCycleFree_five_fin_six :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G.IsVertexConnected 2 ∧ (∀ v : Fin 6, 2 ≤ G.degree v) ∧
      (∃ (w : Fin 6) (c : G.Walk w w), c.IsCycle ∧ c.length = 4) ∧
      G.IsLongCycleFree 5 := by
  refine ⟨k24Witness, instDecidableRelK24Witness, isVertexConnected_two_k24Witness,
    fun v ↦ by fin_cases v <;> decide, ?_, ?_⟩
  · let c : k24Witness.Walk 0 0 := Walk.cons (by decide : k24Witness.Adj 0 2)
      (Walk.cons (by decide : k24Witness.Adj 2 1)
        (Walk.cons (by decide : k24Witness.Adj 1 3)
          (Walk.cons (by decide : k24Witness.Adj 3 0) .nil)))
    exact ⟨0, c, ⟨⟨by rw [Walk.isTrail_def]; decide, by decide⟩, by decide⟩, rfl⟩
  · rw [isLongCycleFree_def]; intro w c hc; by_contra hge
    have h5 : 5 ≤ c.length := by omega
    have halt : ∀ i < c.length, (c.getVert i).val < 2 ↔ 2 ≤ (c.getVert (i + 1)).val := fun i hi ↦ by
      rcases c.adj_getVert_succ hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hne5 : c.length ≠ 5 := fun hlen5 ↦ by
      have h0 := halt 0 (by omega); have h1 := halt 1 (by omega); have h2 := halt 2 (by omega)
      have h3 := halt 3 (by omega); have h4 := halt 4 (by omega)
      simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4
      have h50 : c.getVert 5 = c.getVert 0 := by
        rw [← hlen5, Walk.getVert_length, Walk.getVert_zero]
      rw [h50] at h4; omega
    have h6 : 6 ≤ c.length := by omega
    have hdist : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
        c.getVert i ≠ c.getVert j := fun i j hi1 hi2 hj1 hj2 hne heq ↦ by
      have hget : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ c.length), c.getVert k = c.support.tail[k - 1]'(by
          rw [List.length_tail, Walk.length_support]; omega) := fun k hk1 hk2 ↦ by
        rw [Walk.getVert_eq_support_getElem c hk2, List.getElem_tail]; congr 1; omega
      rw [hget i hi1 hi2, hget j hj1 hj2] at heq
      have := (List.Nodup.getElem_inj_iff hc.support_nodup).mp heq; omega
    have pigeon : ∀ i j k, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → 1 ≤ k → k ≤ c.length →
        i ≠ j → i ≠ k → j ≠ k →
        (c.getVert i).val < 2 → (c.getVert j).val < 2 → (c.getVert k).val < 2 → False :=
      fun i j k hi1 hi2 hj1 hj2 hk1 hk2 hij hik hjk ha hb hd ↦ by
        have := Fin.val_ne_of_ne (hdist i j hi1 hi2 hj1 hj2 hij)
        have := Fin.val_ne_of_ne (hdist i k hi1 hi2 hk1 hk2 hik)
        have := Fin.val_ne_of_ne (hdist j k hj1 hj2 hk1 hk2 hjk); omega
    have h1 := halt 1 (by omega); have h2 := halt 2 (by omega); have h3 := halt 3 (by omega)
    have h4 := halt 4 (by omega); have h5' := halt 5 (by omega)
    simp only [Nat.reduceAdd] at h1 h2 h3 h4 h5'
    by_cases h1v : (c.getVert 1).val < 2
    · exact pigeon 1 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) h1v (by omega) (by omega)
    · exact pigeon 2 4 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private def exceptOneWitness : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨ (u ≠ 0 ∧ v ≠ 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private local instance instDecidableRelExceptOneWitness : DecidableRel exceptOneWitness.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2)) ∨ (u ≠ 0 ∧ v ≠ 0))))

private theorem isVertexConnected_two_exceptOneWitness : exceptOneWitness.IsVertexConnected 2 := by
  refine isVertexConnected_two_of_hub_walk (by decide) fun x ↦ ?_
  let hub : Fin 6 := if x = 1 then 2 else 1
  have hhub_ne : hub ≠ x := by fin_cases x <;> decide
  have hhub_ne0 : hub ≠ 0 := by fin_cases x <;> decide
  have h0hub : exceptOneWitness.Adj 0 hub := by fin_cases x <;> decide
  refine ⟨hub, fun w hwx ↦ ?_⟩
  by_cases hw : w = hub
  · subst hw; exact ⟨.nil, by simp [hwx]⟩
  · have hadj : exceptOneWitness.Adj w hub := by
      by_cases hw0 : w = 0; · subst hw0; exact h0hub
      · exact ⟨hw, Or.inr (Or.inr ⟨hw0, hhub_ne0⟩)⟩
    exact ⟨Walk.cons hadj .nil, by simp [hwx, hhub_ne]⟩

/-- Non-vacuity witness for Dirac's long cycle theorem with one exceptional vertex: there exists
a 2-connected graph on `Fin 6` where vertex `0` has degree `2`, every other vertex has degree at
least `3`, and a cycle of length `6 = min 6 (2 * 3)` exists. -/
theorem exists_isVertexConnected_two_except_one_degree_ge_three_fin_six :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      G.IsVertexConnected 2 ∧ G.degree 0 = 2 ∧
      (∀ v : Fin 6, v ≠ 0 → 3 ≤ G.degree v) ∧
      ∃ (w : Fin 6) (c : G.Walk w w), c.IsCycle ∧ 6 ≤ c.length := by
  have h2 := isVertexConnected_two_exceptOneWitness
  have hdeg : ∀ v : Fin 6, v ≠ 0 → 3 ≤ exceptOneWitness.degree v := fun v hv ↦ by
    fin_cases v <;> first | exact absurd rfl hv | decide
  obtain ⟨w, c, hc, hlen⟩ :=
    exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one h2 0 (by decide) hdeg
  exact ⟨exceptOneWitness, instDecidableRelExceptOneWitness, h2, by decide, hdeg, w, c, hc,
    by simpa using hlen⟩

private def egPathWitness : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u ≠ 0 ∧ v ≠ 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private local instance instDecidableRelEgPathWitness : DecidableRel egPathWitness.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u ≠ 0 ∧ v ≠ 0))))

/-- Non-vacuity witness for the Erdős–Gallai Hamiltonian path theorem: there exists a graph on
`Fin 5` where vertex `0` has degree `1`, every other vertex has degree at least `3`, and a
Hamiltonian path starting at `0` exists. -/
theorem exists_isHamiltonian_walk_from_degree_one_fin_five :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      G.degree 0 = 1 ∧ (∀ v : Fin 5, v ≠ 0 → 3 ≤ G.degree v) ∧
      ∃ (v : Fin 5) (p : G.Walk 0 v), p.IsHamiltonian := by
  have hdeg : ∀ v : Fin 5, v ≠ 0 → 3 ≤ egPathWitness.degree v := fun v hv ↦ by
    fin_cases v <;> first | exact absurd rfl hv | decide
  obtain ⟨v, p, hp⟩ := exists_isHamiltonian_walk_from_of_degree_ge (G := egPathWitness) 0
    (by decide) (k := 3) (by decide) (by decide) hdeg
  exact ⟨egPathWitness, instDecidableRelEgPathWitness, by decide, hdeg, v, p, hp⟩

end SimpleGraph
