module

public import PaperLib.Combinatorics.HereditaryGraph.BipartiteBiModule

/-!
# Long Even Cycles in Skew-Star-Free Bipartite Graphs

In a finite bipartite graph `(G, A, B)` containing no induced copy of the skew star $S_{1,2,3}$,
any induced even cycle $C_{2k}$ of length at least $8$ ($k \ge 4$) forces two distinct vertices on
the same side of the bipartition to have neighborhood symmetric difference at most $2$.

The proof proceeds in two steps, using only standard Lean axioms:

1. **Cycle attachment classification**: every vertex on one side of the bipartition is either
   anticomplete to the opposite-side vertices of $C_{2k}$, complete to them, or has the exact
   same neighborhood on $C_{2k}$ as a single cycle vertex (adjacent to two consecutive opposite-side
   vertices of $C_{2k}$).
2. **Twin collapse and symmetric difference bound**: replacing a cycle vertex by any external
   vertex with the same cycle neighborhood preserves the induced $C_{2k}$; because the possible
   neighborhood sizes on $C_{2k}$ are $\{0, 2, k\}$ with $k \ge 4$, no two differ by $1$, so any
   such external vertex is a false twin of its cycle counterpart in the entire graph $G$. If no
   such twin exists at two designated positions around $v_0$ and $v_2$, then $v_0$ and $v_2$ are
   distinguished by at most two vertices of $B$.

## Main declarations

- `SimpleGraph.hasSameSideSymmDiffLE_two_of_skewStarFree_of_evenCycle_ge_eight`
-/

public section

namespace SimpleGraph

variable {V : Type*}

section LongEvenCycle

private def evenIdx {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨2 * i.val, by omega⟩

private def oddIdx {k : ℕ} (i : Fin k) : Fin (2 * k) :=
  ⟨2 * i.val + 1, by omega⟩

private lemma evenIdx_val {k : ℕ} (i : Fin k) : (evenIdx i).val = 2 * i.val := rfl

private lemma oddIdx_val {k : ℕ} (i : Fin k) : (oddIdx i).val = 2 * i.val + 1 := rfl

private lemma oddIdx_injective {k : ℕ} : Function.Injective (oddIdx (k := k)) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [oddIdx_val] at hv
  exact Fin.ext (by omega)

private lemma evenIdx_injective {k : ℕ} : Function.Injective (evenIdx (k := k)) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [evenIdx_val] at hv
  exact Fin.ext (by omega)

private lemma fin_add_one_val {m : ℕ} (hm : 2 ≤ m) (a : Fin m) :
    (a + ⟨1, by omega⟩).val = if a.val + 1 = m then 0 else a.val + 1 := by
  change (a.val + 1) % m = _
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_adj_iff_val {k : ℕ} (hk : 4 ≤ k) (a b : Fin (2 * k)) :
    (cycleGraph (2 * k)).Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = 2 * k - 1 ∧ b.val = 0) ∨ (b.val = 2 * k - 1 ∧ a.val = 0) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have h1 : (1 : Fin (2 * k)) = ⟨1, by omega⟩ := by
    apply Fin.ext
    change 1 % (2 * k) = 1
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · have hv := congrArg Fin.val h
      rw [h1, fin_add_one_val (by omega)] at hv
      split_ifs at hv with htop <;> omega
    · have hv := congrArg Fin.val h
      rw [h1, fin_add_one_val (by omega)] at hv
      split_ifs at hv with htop <;> omega
  · intro h
    have hsucc : ∀ u v : Fin (2 * k), (u.val + 1 = v.val ∨ (u.val = 2 * k - 1 ∧ v.val = 0)) →
        v = u + 1 := fun u v huv ↦ by
      apply Fin.ext
      rw [h1, fin_add_one_val (by omega)]
      split_ifs with htop <;> omega
    rcases h with h | h | h | h
    · rw [hsucc a b (Or.inl h)]
      exact TauCeti.cycleGraph_adj_add_one (by omega) a
    · rw [hsucc b a (Or.inl h)]
      exact (TauCeti.cycleGraph_adj_add_one (by omega) b).symm
    · rw [hsucc a b (Or.inr h)]
      exact TauCeti.cycleGraph_adj_add_one (by omega) a
    · rw [hsucc b a (Or.inr h)]
      exact (TauCeti.cycleGraph_adj_add_one (by omega) b).symm

private def cycleRotate {k : ℕ} (hk : 4 ≤ k) (s : Fin (2 * k)) :
    cycleGraph (2 * k) ↪g cycleGraph (2 * k) where
  toFun i := i + s
  inj' := by
    have : NeZero (2 * k) := ⟨by omega⟩
    exact add_left_injective s
  map_rel_iff' := by
    intro a b
    have : NeZero (2 * k) := ⟨by omega⟩
    have hiff : ∀ u v : Fin (2 * k), (cycleGraph (2 * k)).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
      intro u v
      refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ ?_⟩
      rcases h with rfl | rfl
      · exact TauCeti.cycleGraph_adj_add_one (by omega) u
      · exact (TauCeti.cycleGraph_adj_add_one (by omega) v).symm
    dsimp
    rw [hiff, hiff, add_right_comm a s 1, add_right_comm b s 1, add_left_inj, add_left_inj]

private lemma evenIdx_add_evenIdx {k : ℕ} (i s : Fin k) :
    evenIdx i + evenIdx s = evenIdx (i + s) := by
  apply Fin.ext
  change (2 * i.val + 2 * s.val) % (2 * k) = 2 * ((i.val + s.val) % k)
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]

private lemma evenIdx_add_one {k : ℕ} (hk : 4 ≤ k) (i : Fin k) :
    evenIdx i + ⟨1, by omega⟩ = oddIdx i := by
  apply Fin.ext
  change (2 * i.val + 1) % (2 * k) = 2 * i.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma emb_mem_of_parity {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A) :
    ∀ n : ℕ, (hn : n < 2 * k) →
      (n % 2 = 0 → emb ⟨n, hn⟩ ∈ A) ∧ (n % 2 = 1 → emb ⟨n, hn⟩ ∈ B) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ ↦ h0, fun h ↦ by omega⟩
  | succ m ih =>
    intro hm
    have hm' : m < 2 * k := by omega
    obtain ⟨ihA, ihB⟩ := ih hm'
    have hadj : G.Adj (emb ⟨m, hm'⟩) (emb ⟨m + 1, hm⟩) := by
      rw [emb.map_rel_iff, cycleGraph_adj_iff_val hk]
      exact Or.inl rfl
    constructor
    · intro hev
      exact hbip.mem_left_of_adj (ihB (by omega)) hadj
    · intro hodd
      exact hbip.mem_right_of_adj (ihA (by omega)) hadj

private lemma emb_even_mem {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A) (i : Fin k) :
    emb (evenIdx i) ∈ A :=
  (emb_mem_of_parity hbip hk emb h0 (2 * i.val) (by omega)).1 (by omega)

private lemma emb_odd_mem {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A) (i : Fin k) :
    emb (oddIdx i) ∈ B :=
  (emb_mem_of_parity hbip hk emb h0 (2 * i.val + 1) (by omega)).2 (by omega)

private lemma emb_val_mem_left {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    (n : ℕ) (hn : n < 2 * k) (hev : n % 2 = 0) : emb ⟨n, hn⟩ ∈ A :=
  (emb_mem_of_parity hbip hk emb h0 n hn).1 hev

private lemma emb_val_mem_right {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    (n : ℕ) (hn : n < 2 * k) (hodd : n % 2 = 1) : emb ⟨n, hn⟩ ∈ B :=
  (emb_mem_of_parity hbip hk emb h0 n hn).2 hodd

private lemma emb_adj_val {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) {a b : ℕ} (ha : a < 2 * k) (hb : b < 2 * k)
    (h : a + 1 = b ∨ b + 1 = a ∨ (a = 2 * k - 1 ∧ b = 0) ∨ (b = 2 * k - 1 ∧ a = 0)) :
    G.Adj (emb ⟨a, ha⟩) (emb ⟨b, hb⟩) := by
  rw [emb.map_rel_iff, cycleGraph_adj_iff_val hk]
  exact h

private lemma emb_not_adj_val {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) {a b : ℕ} (ha : a < 2 * k) (hb : b < 2 * k)
    (h : ¬ (a + 1 = b ∨ b + 1 = a ∨ (a = 2 * k - 1 ∧ b = 0) ∨ (b = 2 * k - 1 ∧ a = 0))) :
    ¬ G.Adj (emb ⟨a, ha⟩) (emb ⟨b, hb⟩) := by
  rw [emb.map_rel_iff, cycleGraph_adj_iff_val hk]
  exact h

/-- Skew-star witness for Subcase 1a: `x ∈ B` is adjacent to `v 0` and non-adjacent to both
`v 2` and `v (2k - 2)`. -/
private lemma hasSkewStar_of_isolated_even {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    {x : V} (hx : x ∈ B)
    (h_adj0 : G.Adj (emb ⟨0, by omega⟩) x)
    (h_nadj2 : ¬ G.Adj (emb ⟨2, by omega⟩) x)
    (h_nadjPrev : ¬ G.Adj (emb ⟨2 * k - 2, by omega⟩) x) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite_witness hbip
    (emb_val_mem_left hbip hk emb h0 0 (by omega) (by omega))
    (emb_val_mem_left hbip hk emb h0 (2 * k - 2) (by omega) (by omega))
    (emb_val_mem_left hbip hk emb h0 2 (by omega) (by omega))
    hx
    (emb_val_mem_right hbip hk emb h0 (2 * k - 1) (by omega) (by omega))
    (emb_val_mem_right hbip hk emb h0 1 (by omega) (by omega))
    (emb_val_mem_right hbip hk emb h0 3 (by omega) (by omega))
    h_adj0
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    h_nadjPrev
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    h_nadj2
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))

/-- Skew-star witness for a far attachment: `x ∈ B` is adjacent to `v 0` and `v (2j)` with
`3 ≤ j ≤ k - 2`, and non-adjacent to `v 2`. -/
private lemma hasSkewStar_of_far_even {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    {x : V} (hx : x ∈ B) {j : ℕ} (hj1 : 3 ≤ j) (hj2 : j ≤ k - 2)
    (h_adj0 : G.Adj (emb ⟨0, by omega⟩) x)
    (h_nadj2 : ¬ G.Adj (emb ⟨2, by omega⟩) x)
    (h_adjJ : G.Adj (emb ⟨2 * j, by omega⟩) x) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite_witness hbip
    (emb_val_mem_left hbip hk emb h0 0 (by omega) (by omega))
    (emb_val_mem_left hbip hk emb h0 (2 * j) (by omega) (by omega))
    (emb_val_mem_left hbip hk emb h0 2 (by omega) (by omega))
    (emb_val_mem_right hbip hk emb h0 (2 * k - 1) (by omega) (by omega))
    hx
    (emb_val_mem_right hbip hk emb h0 1 (by omega) (by omega))
    (emb_val_mem_right hbip hk emb h0 3 (by omega) (by omega))
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    h_adj0
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    h_adjJ
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    (emb_not_adj_val hk emb (by omega) (by omega) (by omega))
    h_nadj2

/-- Skew-star witness on $C_8$ when `x ∈ B` is adjacent to `v 0, v 4` and non-adjacent to `v 2`. -/
private lemma hasSkewStar_of_c8_three_even {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk4 : k = 4)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    {x : V} (hx : x ∈ B)
    (h_adj0 : G.Adj (emb ⟨0, by omega⟩) x)
    (h_nadj2 : ¬ G.Adj (emb ⟨2, by omega⟩) x)
    (h_adj4 : G.Adj (emb ⟨4, by omega⟩) x) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite_witness hbip
    (emb_val_mem_left hbip (by omega) emb h0 4 (by omega) (by omega))
    (emb_val_mem_left hbip (by omega) emb h0 2 (by omega) (by omega))
    (emb_val_mem_left hbip (by omega) emb h0 0 (by omega) (by omega))
    (emb_val_mem_right hbip (by omega) emb h0 5 (by omega) (by omega))
    (emb_val_mem_right hbip (by omega) emb h0 3 (by omega) (by omega))
    hx
    (emb_val_mem_right hbip (by omega) emb h0 7 (by omega) (by omega))
    (emb_adj_val (by omega) emb (by omega) (by omega) (by omega))
    (emb_adj_val (by omega) emb (by omega) (by omega) (by omega))
    h_adj4
    (emb_adj_val (by omega) emb (by omega) (by omega) (by omega))
    h_adj0
    (emb_adj_val (by omega) emb (by omega) (by omega) (by omega))
    (emb_not_adj_val (by omega) emb (by omega) (by omega) (by omega))
    (emb_not_adj_val (by omega) emb (by omega) (by omega) (by omega))
    h_nadj2
    (emb_not_adj_val (by omega) emb (by omega) (by omega) (by omega))
    (emb_not_adj_val (by omega) emb (by omega) (by omega) (by omega))
    (emb_not_adj_val (by omega) emb (by omega) (by omega) (by omega))

private lemma exists_transition_fin {k : ℕ} (hk : 2 ≤ k) (P : Fin k → Prop)
    (h1 : ¬ ∀ i, ¬ P i) (h2 : ¬ ∀ i, P i) :
    ∃ i : Fin k, P i ∧ ¬ P (i + ⟨1, by omega⟩) := by
  by_contra hno
  push Not at hno h1 h2
  obtain ⟨i₀, hi₀⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hstep : ∀ n : ℕ, P ⟨(i₀.val + n) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro n
    induction n with
    | zero =>
      have heq : (⟨(i₀.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i₀.isLt])
      rwa [heq]
    | succ n ih =>
      have hsucc : (⟨(i₀.val + (n + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(i₀.val + n) % k, Nat.mod_lt _ (by omega)⟩ + ⟨1, by omega⟩ := by
        apply Fin.ext
        change (i₀.val + (n + 1)) % k = ((i₀.val + n) % k + 1) % k
        rw [Nat.mod_add_mod, add_assoc]
      rw [hsucc]
      exact hno _ ih
  let d : ℕ := (j.val + k - i₀.val) % k
  have heq : (⟨(i₀.val + d) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
    apply Fin.ext
    change (i₀.val + (j.val + k - i₀.val) % k) % k = j.val
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k), ← Nat.add_mod]
    have hsum : i₀.val + (j.val + k - i₀.val) = j.val + k := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  exact hj (heq ▸ hstep d)

/-- Normalized Step 1: assuming `v 0 ~ x` and `v 2 ≁ x`, the even-index neighborhood of `x` on
`C_{2k}` is necessarily `{k - 1, 0}`. -/
private lemma evenCycle_attachment_normalized {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hno : ¬ G.HasSkewStar)
    {k : ℕ} (hk : 4 ≤ k) (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    {x : V} (hx : x ∈ B)
    (h_adj0 : G.Adj (emb ⟨0, by omega⟩) x)
    (h_nadj2 : ¬ G.Adj (emb ⟨2, by omega⟩) x) :
    ∀ j : Fin k, G.Adj (emb (evenIdx j)) x ↔ j = ⟨k - 1, by omega⟩ ∨ j = ⟨0, by omega⟩ := by
  by_cases hprev : G.Adj (emb ⟨2 * k - 2, by omega⟩) x
  · by_contra hne
    push Not at hne
    obtain ⟨j, hj⟩ := hne
    have hj_adj : G.Adj (emb (evenIdx j)) x ∧ j ≠ ⟨k - 1, by omega⟩ ∧ j ≠ ⟨0, by omega⟩ := by
      rcases hj with ⟨hadj, hne'⟩ | ⟨hnadj, heq⟩
      · exact ⟨hadj, hne'.1, hne'.2⟩
      · exfalso
        rcases heq with rfl | rfl
        · have heq' : evenIdx (⟨k - 1, by omega⟩ : Fin k) = ⟨2 * k - 2, by omega⟩ :=
            Fin.ext (by simp only [evenIdx_val]; omega)
          exact hnadj (heq' ▸ hprev)
        · exact hnadj h_adj0
    have hj1 : j.val ≠ 1 := by
      intro h1
      have heq' : evenIdx j = ⟨2, by omega⟩ := Fin.ext (by simp only [evenIdx_val]; omega)
      exact h_nadj2 (heq' ▸ hj_adj.1)
    have hj_ge2 : 2 ≤ j.val := by
      have h0' : j.val ≠ 0 := fun h ↦ hj_adj.2.2 (Fin.ext h)
      omega
    have hj_le : j.val ≤ k - 2 := by
      have hk' : j.val ≠ k - 1 := fun h ↦ hj_adj.2.1 (Fin.ext h)
      omega
    by_cases h2 : G.Adj (emb ⟨4, by omega⟩) x
    · by_cases hk4 : k = 4
      · exact hno (hasSkewStar_of_c8_three_even hbip hk4 emb h0 hx h_adj0 h_nadj2 h2)
      · by_cases h3 : G.Adj (emb ⟨6, by omega⟩) x
        · exact hno (hasSkewStar_of_far_even hbip hk emb h0 hx (j := 3) (by omega) (by omega)
            h_adj0 h_nadj2 h3)
        · let emb' := emb.comp (cycleRotate hk ⟨4, by omega⟩)
          have h0' : emb' ⟨0, by omega⟩ ∈ A := by
            have heq' : (cycleRotate hk ⟨4, by omega⟩) ⟨0, by omega⟩ = ⟨4, by omega⟩ := by
              apply Fin.ext; change (0 + 4) % (2 * k) = 4; exact Nat.mod_eq_of_lt (by omega)
            change emb ((cycleRotate hk ⟨4, by omega⟩) ⟨0, by omega⟩) ∈ A
            rw [heq']
            exact emb_val_mem_left hbip hk emb h0 4 (by omega) (by omega)
          have ha0' : G.Adj (emb' ⟨0, by omega⟩) x := by
            have heq' : (cycleRotate hk ⟨4, by omega⟩) ⟨0, by omega⟩ = ⟨4, by omega⟩ := by
              apply Fin.ext; change (0 + 4) % (2 * k) = 4; exact Nat.mod_eq_of_lt (by omega)
            change G.Adj (emb ((cycleRotate hk ⟨4, by omega⟩) ⟨0, by omega⟩)) x
            rwa [heq']
          have ha2' : ¬ G.Adj (emb' ⟨2, by omega⟩) x := by
            have heq' : (cycleRotate hk ⟨4, by omega⟩) ⟨2, by omega⟩ = ⟨6, by omega⟩ := by
              apply Fin.ext; change (2 + 4) % (2 * k) = 6; exact Nat.mod_eq_of_lt (by omega)
            change ¬ G.Adj (emb ((cycleRotate hk ⟨4, by omega⟩) ⟨2, by omega⟩)) x
            rwa [heq']
          have haP' : ¬ G.Adj (emb' ⟨2 * k - 2, by omega⟩) x := by
            have heq' : (cycleRotate hk ⟨4, by omega⟩) ⟨2 * k - 2, by omega⟩ = ⟨2, by omega⟩ := by
              apply Fin.ext
              change (2 * k - 2 + 4) % (2 * k) = 2
              have : 2 * k - 2 + 4 = 2 + 2 * k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            change ¬ G.Adj (emb ((cycleRotate hk ⟨4, by omega⟩) ⟨2 * k - 2, by omega⟩)) x
            rwa [heq']
          exact hno (hasSkewStar_of_isolated_even hbip hk emb' h0' hx ha0' ha2' haP')
    · have hj_ge3 : 3 ≤ j.val := by
        by_contra hlt
        have heq' : evenIdx j = ⟨4, by omega⟩ := Fin.ext (by simp only [evenIdx_val]; omega)
        exact h2 (heq' ▸ hj_adj.1)
      exact hno (hasSkewStar_of_far_even hbip hk emb h0 hx hj_ge3 hj_le h_adj0 h_nadj2 hj_adj.1)
  · exact False.elim (hno (hasSkewStar_of_isolated_even hbip hk emb h0 hx h_adj0 h_nadj2 hprev))

/-- Step 1 (Cycle attachment classification): for any `x ∈ B`, the set of even-indexed cycle
vertices adjacent to `x` is empty, all of `Fin k`, or a consecutive pair `{i, i + 1}`. -/
private lemma evenCycle_attachment {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hno : ¬ G.HasSkewStar)
    {k : ℕ} (hk : 4 ≤ k) (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    {x : V} (hx : x ∈ B) :
    (∀ i : Fin k, ¬ G.Adj (emb (evenIdx i)) x) ∨
      (∀ i : Fin k, G.Adj (emb (evenIdx i)) x) ∨
      (∃ i : Fin k, ∀ j : Fin k,
        G.Adj (emb (evenIdx j)) x ↔ j = i ∨ j = i + ⟨1, by omega⟩) := by
  by_cases hnone : ∀ i : Fin k, ¬ G.Adj (emb (evenIdx i)) x
  · exact Or.inl hnone
  by_cases hall : ∀ i : Fin k, G.Adj (emb (evenIdx i)) x
  · exact Or.inr (Or.inl hall)
  right; right
  obtain ⟨i₀, hi₀, hi₀'⟩ := exists_transition_fin (by omega)
    (fun i : Fin k ↦ G.Adj (emb (evenIdx i)) x) hnone hall
  let emb' := emb.comp (cycleRotate hk (evenIdx i₀))
  have hrot : ∀ m : Fin k, emb' (evenIdx m) = emb (evenIdx (m + i₀)) := fun m ↦ by
    change emb (evenIdx m + evenIdx i₀) = emb (evenIdx (m + i₀))
    rw [evenIdx_add_evenIdx]
  have h0' : emb' ⟨0, by omega⟩ ∈ A := by
    have heq : (⟨0, by omega⟩ : Fin (2 * k)) = evenIdx ⟨0, by omega⟩ := Fin.ext rfl
    rw [heq, hrot]
    exact emb_even_mem hbip hk emb h0 _
  have hadj0' : G.Adj (emb' ⟨0, by omega⟩) x := by
    have heq : (⟨0, by omega⟩ : Fin (2 * k)) = evenIdx ⟨0, by omega⟩ := Fin.ext rfl
    rw [heq, hrot]
    have hzero : (⟨0, by omega⟩ : Fin k) + i₀ = i₀ := by
      apply Fin.ext; change (0 + i₀.val) % k = i₀.val; simp [Nat.mod_eq_of_lt i₀.isLt]
    rwa [hzero]
  have hnadj2' : ¬ G.Adj (emb' ⟨2, by omega⟩) x := by
    have heq : (⟨2, by omega⟩ : Fin (2 * k)) = evenIdx ⟨1, by omega⟩ := Fin.ext rfl
    rw [heq, hrot]
    have hone : (⟨1, by omega⟩ : Fin k) + i₀ = i₀ + ⟨1, by omega⟩ := add_comm _ _
    rwa [hone]
  have hnorm := evenCycle_attachment_normalized hbip hno hk emb' h0' hx hadj0' hnadj2'
  have : NeZero k := ⟨by omega⟩
  refine ⟨⟨k - 1, by omega⟩ + i₀, fun j ↦ ?_⟩
  have hsub : j = (j - i₀) + i₀ := (sub_add_cancel j i₀).symm
  have hj_adj : G.Adj (emb (evenIdx j)) x ↔ G.Adj (emb' (evenIdx (j - i₀))) x := by
    rw [hrot, sub_add_cancel]
  rw [hj_adj, hnorm (j - i₀)]
  have hprev_succ : (⟨k - 1, by omega⟩ : Fin k) + i₀ + ⟨1, by omega⟩ = i₀ := by
    apply Fin.ext
    change ((k - 1 + i₀.val) % k + 1) % k = i₀.val
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k), ← Nat.add_mod]
    have : k - 1 + i₀.val + 1 = i₀.val + k := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
  rw [hprev_succ]
  constructor
  · rintro (h | h)
    · left; rw [hsub, h]
    · right
      have : j - i₀ = 0 := h
      exact sub_eq_zero.mp this
  · rintro (rfl | rfl)
    · left; rw [add_sub_cancel_right]
    · right; rw [sub_self]; rfl

private lemma replaceCycleEmb_injective {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (i : Fin (2 * k)) (z : V)
    (hz : ∀ j : Fin (2 * k), G.Adj z (emb j) ↔ (cycleGraph (2 * k)).Adj i j) :
    Function.Injective (Function.update emb i z) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hnotmem : ∀ j : Fin (2 * k), j ≠ i → emb j ≠ z := by
    intro j hj hEq
    have h1 : (cycleGraph (2 * k)).Adj j (i + 1) := by
      rw [← emb.map_rel_iff, hEq, hz]
      exact TauCeti.cycleGraph_adj_add_one (by omega) i
    have h2 : (cycleGraph (2 * k)).Adj j (i - 1) := by
      rw [← emb.map_rel_iff, hEq, hz]
      have hsub : (i - 1) + 1 = i := sub_add_cancel i 1
      exact (hsub ▸ TauCeti.cycleGraph_adj_add_one (by omega) (i - 1)).symm
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h1 with h1a | h1b
    · exact hj (add_right_cancel h1a.symm)
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h2 with h2a | h2b
      · have hdiff : (⟨4, by omega⟩ : Fin (2 * k)) = 0 := by
          have h3 : (i - 1) + 1 = i := sub_add_cancel i 1
          have h4 : (i + 1) + 1 = j := h1b.symm
          have h5 : j + 1 = i - 1 := h2a.symm
          have hsum : i + (⟨4, by omega⟩ : Fin (2 * k)) = i := by
            have h4def : (⟨4, by omega⟩ : Fin (2 * k)) = 1 + 1 + 1 + 1 := by
              apply Fin.ext
              have h1v : (1 : Fin (2 * k)).val = 1 := by
                change 1 % (2 * k) = 1
                exact Nat.mod_eq_of_lt (by omega)
              simp only [Fin.val_add, h1v]
              rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < 2 * k),
                Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < 2 * k),
                Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 + 1 < 2 * k)]
            rw [h4def, ← add_assoc, ← add_assoc, ← add_assoc, h4, h5, h3]
          exact add_left_cancel (hsum.trans (add_zero i).symm)
        have hv := congrArg Fin.val hdiff
        simp only [Fin.val_zero] at hv
        omega
      · exact hj (by rw [h2b, sub_add_cancel])
  intro a b hEq
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hEq
    exact False.elim (hnotmem b hb hEq.symm)
  · rw [hb, Function.update_self, Function.update_of_ne ha] at hEq
    exact False.elim (hnotmem a ha hEq)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hEq
    exact emb.injective hEq

/-- Replacement of a single vertex in an induced `C_{2k}` by a vertex with the exact same
neighborhood on the cycle yields a new induced `C_{2k}`. -/
private def replaceCycleEmb {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (i : Fin (2 * k)) (z : V)
    (hz : ∀ j : Fin (2 * k), G.Adj z (emb j) ↔ (cycleGraph (2 * k)).Adj i j) :
    cycleGraph (2 * k) ↪g G where
  toFun := Function.update emb i z
  inj' := replaceCycleEmb_injective hk emb i z hz
  map_rel_iff' := by
    intro a b
    dsimp
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb
      simp
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb]
      exact hz b
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha]
      rw [G.adj_comm, (cycleGraph (2 * k)).adj_comm]
      exact hz a
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]
      exact emb.map_rel_iff

private lemma cycleGraph_adj_oddIdx_evenIdx {k : ℕ} (hk : 4 ≤ k) (r m : Fin k) :
    (cycleGraph (2 * k)).Adj (oddIdx r) (evenIdx m) ↔ m = r ∨ m = r + ⟨1, by omega⟩ := by
  rw [cycleGraph_adj_iff_val hk]
  simp only [oddIdx_val, evenIdx_val, Fin.ext_iff, fin_add_one_val (m := k) (by omega)]
  split_ifs with htop <;> omega

private lemma oddTwin_cycle_adj {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {k : ℕ} (hk : 4 ≤ k)
    (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    (r : Fin k) {y : V} (hy : y ∈ B)
    (hy_even : ∀ m : Fin k, G.Adj (emb (evenIdx m)) y ↔ m = r ∨ m = r + ⟨1, by omega⟩) :
    ∀ j : Fin (2 * k), G.Adj y (emb j) ↔ (cycleGraph (2 * k)).Adj (oddIdx r) j := by
  intro j
  by_cases hj : j.val % 2 = 0
  · let m : Fin k := ⟨j.val / 2, by omega⟩
    have hjm : j = evenIdx m := Fin.ext (by simp only [evenIdx_val, m]; omega)
    rw [hjm, G.adj_comm, hy_even m, cycleGraph_adj_oddIdx_evenIdx hk r m]
  · have hodd : j.val % 2 = 1 := by omega
    have hjB : emb j ∈ B := emb_val_mem_right hbip hk emb h0 j.val j.isLt hodd
    have hnotG : ¬ G.Adj y (emb j) := hbip.not_adj_of_mem_right hy hjB
    have hnotC : ¬ (cycleGraph (2 * k)).Adj (oddIdx r) j := by
      rw [cycleGraph_adj_iff_val hk]
      simp only [oddIdx_val]
      omega
    exact iff_of_false hnotG hnotC

/-- Purely combinatorial twin-collapse lemma: on `Fin k` (`k ≥ 4`), the allowed attachment
cardinalities `{0, 2, k}` contain no consecutive integers, so two valid predicates agreeing
outside a single index `r` must also agree at `r`. -/
private lemma valid_pred_eq_at {k : ℕ} (hk : 4 ≤ k) (r : Fin k) (p q : Fin k → Prop)
    (hp : (∀ i, ¬ p i) ∨ (∀ i, p i) ∨ (∃ i, ∀ j, p j ↔ j = i ∨ j = i + ⟨1, by omega⟩))
    (hq : (∀ i, ¬ q i) ∨ (∀ i, q i) ∨ (∃ i, ∀ j, q j ↔ j = i ∨ j = i + ⟨1, by omega⟩))
    (hagree : ∀ m : Fin k, m ≠ r → (p m ↔ q m)) :
    p r ↔ q r := by
  classical
  have hcard : ∀ (f : Fin k → Prop),
      ((∀ i, ¬ f i) ∨ (∀ i, f i) ∨ (∃ i, ∀ j, f j ↔ j = i ∨ j = i + ⟨1, by omega⟩)) →
      (Finset.univ.filter f).card = 0 ∨ (Finset.univ.filter f).card = 2 ∨
        (Finset.univ.filter f).card = k := by
    intro f hf
    rcases hf with hnone | hall | ⟨i, hi⟩
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun m _ ↦ hnone m
    · right; right
      rw [Finset.filter_true_of_mem (fun m _ ↦ hall m), Finset.card_fin]
    · right; left
      have hne : i ≠ i + ⟨1, by omega⟩ := by
        intro hEq
        have hv := congrArg Fin.val hEq
        rw [fin_add_one_val (m := k) (by omega)] at hv
        split_ifs at hv <;> omega
      have hfilt : Finset.univ.filter f = {i, i + ⟨1, by omega⟩} := by
        ext m
        simp [hi]
      rw [hfilt, Finset.card_pair hne]
  have hcp := hcard p hp
  have hcq := hcard q hq
  have hdiff : ∀ (f g : Fin k → Prop),
      (∀ m, m ≠ r → (f m ↔ g m)) → f r → ¬ g r →
      (Finset.univ.filter f).card = (Finset.univ.filter g).card + 1 := by
    intro f g hag hfr hngr
    have hnotmem : r ∉ Finset.univ.filter g := by simp [hngr]
    have hins : Finset.univ.filter f = insert r (Finset.univ.filter g) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hmr : m = r
      · subst hmr; simp [hfr]
      · simp [hmr, hag m hmr]
    rw [hins, Finset.card_insert_of_notMem hnotmem]
  constructor
  · intro hpr
    by_contra hnqr
    have := hdiff p q hagree hpr hnqr
    omega
  · intro hqr
    by_contra hnpr
    have := hdiff q p (fun m hm ↦ (hagree m hm).symm) hqr hnpr
    omega

/-- Any external vertex `y ∈ B` having the same neighborhood on `C_{2k}` as `emb (oddIdx r)`
is a false twin of `emb (oddIdx r)` in the entire graph `G`. -/
private lemma oddTwin_is_global_falseTwin {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hno : ¬ G.HasSkewStar)
    {k : ℕ} (hk : 4 ≤ k) (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A)
    (r : Fin k) {y : V} (hy : y ∈ B)
    (hy_even : ∀ m : Fin k, G.Adj (emb (evenIdx m)) y ↔ m = r ∨ m = r + ⟨1, by omega⟩) :
    ∀ x ∈ A, G.Adj y x ↔ G.Adj (emb (oddIdx r)) x := by
  intro x hx
  have hy_cyc := oddTwin_cycle_adj hbip hk emb h0 r hy hy_even
  let emb' := replaceCycleEmb hk emb (oddIdx r) y hy_cyc
  let emb₁ := emb.comp (cycleRotate hk ⟨1, by omega⟩)
  let emb₁' := emb'.comp (cycleRotate hk ⟨1, by omega⟩)
  have hrot1 : ∀ (e : cycleGraph (2 * k) ↪g G) (m : Fin k),
      (e.comp (cycleRotate hk ⟨1, by omega⟩)) (evenIdx m) = e (oddIdx m) := fun e m ↦ by
    change e (evenIdx m + ⟨1, by omega⟩) = e (oddIdx m)
    rw [evenIdx_add_one hk]
  have h1B : emb₁ ⟨0, by omega⟩ ∈ B := by
    have heq : (⟨0, by omega⟩ : Fin (2 * k)) = evenIdx ⟨0, by omega⟩ := Fin.ext rfl
    rw [heq, hrot1]
    exact emb_odd_mem hbip hk emb h0 _
  have h1B' : emb₁' ⟨0, by omega⟩ ∈ B := by
    have heq : (⟨0, by omega⟩ : Fin (2 * k)) = evenIdx ⟨0, by omega⟩ := Fin.ext rfl
    rw [heq, hrot1]
    change Function.update emb (oddIdx r) y (oddIdx ⟨0, by omega⟩) ∈ B
    by_cases h : oddIdx ⟨0, by omega⟩ = oddIdx r
    · rw [h, Function.update_self]; exact hy
    · rw [Function.update_of_ne h]; exact emb_odd_mem hbip hk emb h0 _
  have hatt := evenCycle_attachment hbip.symm hno hk emb₁ h1B hx
  have hatt' := evenCycle_attachment hbip.symm hno hk emb₁' h1B' hx
  dsimp only [emb₁, emb₁'] at hatt hatt'
  simp only [hrot1] at hatt hatt'
  have hagree : ∀ m : Fin k, m ≠ r →
      (G.Adj (emb' (oddIdx m)) x ↔ G.Adj (emb (oddIdx m)) x) := by
    intro m hm
    have hne : oddIdx m ≠ oddIdx r := fun h ↦ hm (oddIdx_injective h)
    change G.Adj (Function.update emb (oddIdx r) y (oddIdx m)) x ↔ _
    rw [Function.update_of_ne hne]
  have hres := valid_pred_eq_at hk r
    (fun m ↦ G.Adj (emb' (oddIdx m)) x) (fun m ↦ G.Adj (emb (oddIdx m)) x) hatt' hatt hagree
  change G.Adj (Function.update emb (oddIdx r) y (oddIdx r)) x ↔ _ at hres
  rwa [Function.update_self] at hres

private lemma hasSameSideSymmDiffLE_two_of_emb_left {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hno : ¬ G.HasSkewStar)
    {k : ℕ} (hk : 4 ≤ k) (emb : cycleGraph (2 * k) ↪g G) (h0 : emb ⟨0, by omega⟩ ∈ A) :
    G.HasSameSideSymmDiffLE A B 2 := by
  let r₁ : Fin k := ⟨k - 1, by omega⟩
  let r₂ : Fin k := ⟨1, by omega⟩
  by_cases htw1 : ∃ y ∈ B, y ≠ emb (oddIdx r₁) ∧
      ∀ m : Fin k, G.Adj (emb (evenIdx m)) y ↔ m = r₁ ∨ m = r₁ + ⟨1, by omega⟩
  · obtain ⟨y, hyB, hne, hye⟩ := htw1
    exact HasSameSideSymmDiffLE.of_falseTwins_right hbip hne hyB
      (emb_odd_mem hbip hk emb h0 r₁) (oddTwin_is_global_falseTwin hbip hno hk emb h0 r₁ hyB hye)
  by_cases htw2 : ∃ y ∈ B, y ≠ emb (oddIdx r₂) ∧
      ∀ m : Fin k, G.Adj (emb (evenIdx m)) y ↔ m = r₂ ∨ m = r₂ + ⟨1, by omega⟩
  · obtain ⟨y, hyB, hne, hye⟩ := htw2
    exact HasSameSideSymmDiffLE.of_falseTwins_right hbip hne hyB
      (emb_odd_mem hbip hk emb h0 r₂) (oddTwin_is_global_falseTwin hbip hno hk emb h0 r₂ hyB hye)
  let x₁ : V := emb (evenIdx ⟨0, by omega⟩)
  let x₂ : V := emb (evenIdx ⟨1, by omega⟩)
  have hx₁A : x₁ ∈ A := emb_even_mem hbip hk emb h0 ⟨0, by omega⟩
  have hx₂A : x₂ ∈ A := emb_even_mem hbip hk emb h0 ⟨1, by omega⟩
  have hne_x : x₁ ≠ x₂ := fun hEq ↦ by
    have := evenIdx_injective (emb.injective hEq)
    have hv := congrArg Fin.val this
    dsimp at hv
    omega
  let T : Set V := {emb (oddIdx r₁), emb (oddIdx r₂)}
  have hT_fin : T.Finite := Set.toFinite T
  have hT_card : T.ncard ≤ 2 := by
    calc T.ncard ≤ ({emb (oddIdx r₂)} : Set V).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]
  have hsub : ∀ z ∈ B, (G.Adj x₁ z ↔ ¬ G.Adj x₂ z) → z ∈ T := by
    intro z hzB hdiff
    rcases evenCycle_attachment hbip hno hk emb h0 hzB with hnone | hall | ⟨i, hi⟩
    · exact False.elim (hnone ⟨1, by omega⟩ (of_not_not (mt hdiff.mpr (hnone ⟨0, by omega⟩))))
    · exact False.elim ((hdiff.mp (hall ⟨0, by omega⟩)) (hall ⟨1, by omega⟩))
    · by_cases hi0 : i = ⟨0, by omega⟩
      · have h1 : G.Adj x₁ z := (hi ⟨0, by omega⟩).mpr (Or.inl hi0.symm)
        have h2 : G.Adj x₂ z := (hi ⟨1, by omega⟩).mpr (Or.inr (by
          rw [hi0]; apply Fin.ext; rw [fin_add_one_val (m := k) (by omega)]
          dsimp; split_ifs <;> omega))
        exact False.elim ((hdiff.mp h1) h2)
      · by_cases hir1 : i = r₁
        · subst hir1
          exact Or.inl (by_contra fun hne ↦ htw1 ⟨z, hzB, hne, hi⟩)
        · by_cases hir2 : i = r₂
          · subst hir2
            exact Or.inr (by_contra fun hne ↦ htw2 ⟨z, hzB, hne, hi⟩)
          · have hn1 : ¬ G.Adj x₁ z := by
              rw [hi ⟨0, by omega⟩]
              rintro (h | h)
              · exact hi0 h.symm
              · have hv := congrArg Fin.val h
                rw [fin_add_one_val (m := k) (by omega)] at hv
                dsimp at hv
                split_ifs at hv with htop
                exact hir1 (Fin.ext (by dsimp [r₁]; omega))
            have hn2 : ¬ G.Adj x₂ z := by
              rw [hi ⟨1, by omega⟩]
              rintro (h | h)
              · exact hir2 h.symm
              · have hv := congrArg Fin.val h
                rw [fin_add_one_val (m := k) (by omega)] at hv
                dsimp at hv
                split_ifs at hv with htop
                exact hi0 (Fin.ext (by dsimp; omega))
            exact False.elim (hn2 (of_not_not (mt hdiff.mpr hn1)))
  rw [hasSameSideSymmDiffLE_def]
  exact ⟨x₁, x₂, hne_x, Or.inl ⟨hx₁A, hx₂A⟩,
    (symmDiffPair_le_of_subset_left hbip hT_fin hx₁A hx₂A hsub).trans hT_card⟩

/-- If a bipartite graph `(G, A, B)` with `A ∪ B = Set.univ` contains no induced skew star
$S_{1,2,3}$ and contains an induced even cycle $C_{2k}$ with $k \ge 4$, then `G` has two distinct
vertices on the same side of `(A, B)` whose neighborhood symmetric difference has size at most
`2`. -/
theorem hasSameSideSymmDiffLE_two_of_skewStarFree_of_evenCycle_ge_eight
    {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar) {k : ℕ} (hk : 4 ≤ k)
    (hC : ¬ G.IsInducedSubgraphFree (cycleGraph (2 * k))) :
    G.HasSameSideSymmDiffLE A B 2 := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hC
  obtain ⟨emb⟩ := hC
  have hmem : emb ⟨0, by omega⟩ ∈ A ∨ emb ⟨0, by omega⟩ ∈ B := by
    have : emb ⟨0, by omega⟩ ∈ A ∪ B := by rw [huniv]; trivial
    exact this
  rcases hmem with h0A | h0B
  · exact hasSameSideSymmDiffLE_two_of_emb_left hbip hno hk emb h0A
  · exact (hasSameSideSymmDiffLE_two_of_emb_left hbip.symm hno hk emb h0B).symm

end LongEvenCycle

end SimpleGraph
