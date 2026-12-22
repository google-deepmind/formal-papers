module

public import PaperLib.Combinatorics.HereditaryGraph.BipartiteBiModule

/-!
# Skew-Star-Free Bipartite Graphs with Long Induced Paths

Structural neighborhood-symmetric-difference bounds for finite bipartite graphs avoiding the skew
star $S_{1,2,3}$ and long even induced cycles $C_{2k}$ ($k \ge 4$) that contain an induced path on
at least $7$ vertices:

1. **Longest induced path of length `m ≥ 8`**: For a maximum-length induced path $P_m$ ($m \ge 8$)
   in a finite $(S_{1,2,3}, \{C_{2k} : k \ge 4\})$-free bipartite graph $(G, A, B)$, every vertex
   is either anticomplete to $P_m$, complete to the opposite-side vertices of $P_m$, or a path-twin
   of a vertex of $P_m$. Replacing vertices of $P_m$ by path-twins shows that either $V_1$ or $V_5$
   contains false twins, or $\mathrm{symmDiffPair}(v_2, v_4) \le 2$.
2. **Induced path $P_7$**: When neither $G$ nor its bipartite complement contains $P_8$, and $G$
   avoids $S_{1,2,3}$ and $C_{2k}$ ($k \ge 4$), the same attachment dichotomy holds for $P_7$
   (using $P_8$-freeness of `G.bipartiteComplOn A B` to rule out $3$-vertex attachments missing an
   interior even vertex), again yielding two same-side vertices with symmetric difference at most
   $2$.

## Main declarations

- `SimpleGraph.hasSameSideSymmDiffLE_two_of_skewStarFree_of_path_ge_eight`
- `SimpleGraph.hasSameSideSymmDiffLE_two_of_skewStarFree_of_pathSeven`
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Bipartite Skew-Star, Path-Embedding, and Cycle Helpers -/

section Helpers

private lemma fin_ne {m a b : ℕ} (ha : a < m) (hb : b < m) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun heq ↦ h (congrArg Fin.val heq)

/-- Side-agnostic bipartite constructor of `G.HasSkewStar`: only the six tree edges and six
cross-part non-edges are required; vertex sides are inferred from `hbip`. -/
private lemma hasSkewStar_of_bipartite {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {r a₁ b₁ b₂ c₁ c₂ c₃ : V}
    (hra₁ : G.Adj r a₁) (hrb₁ : G.Adj r b₁) (hrc₁ : G.Adj r c₁)
    (hb₂b₁ : G.Adj b₂ b₁) (hc₂c₁ : G.Adj c₂ c₁) (hc₂c₃ : G.Adj c₂ c₃)
    (hrc₃ : ¬ G.Adj r c₃) (hb₂a₁ : ¬ G.Adj b₂ a₁) (hb₂c₁ : ¬ G.Adj b₂ c₁)
    (hb₂c₃ : ¬ G.Adj b₂ c₃) (hc₂a₁ : ¬ G.Adj c₂ a₁) (hc₂b₁ : ¬ G.Adj c₂ b₁) :
    G.HasSkewStar := by
  have hgo : ∀ {X Y : Set V}, G.IsBipartiteWith X Y → r ∈ X → G.HasSkewStar :=
    fun {X Y} hXY hr ↦
      have ha₁ : a₁ ∈ Y := hXY.mem_right_of_adj hr hra₁
      have hb₁ : b₁ ∈ Y := hXY.mem_right_of_adj hr hrb₁
      have hc₁ : c₁ ∈ Y := hXY.mem_right_of_adj hr hrc₁
      have hb₂ : b₂ ∈ X := hXY.mem_left_of_adj hb₁ hb₂b₁.symm
      have hc₂ : c₂ ∈ X := hXY.mem_left_of_adj hc₁ hc₂c₁.symm
      have hc₃ : c₃ ∈ Y := hXY.mem_right_of_adj hc₂ hc₂c₃
      hasSkewStar_of_bipartite_witness hXY hr hb₂ hc₂ ha₁ hb₁ hc₁ hc₃
        hra₁ hrb₁ hrc₁ hb₂b₁ hc₂c₁ hc₂c₃ hrc₃ hb₂a₁ hb₂c₁ hb₂c₃ hc₂a₁ hc₂b₁
  rcases hbip.mem_of_adj hra₁ with ⟨hrA, _⟩ | ⟨hrB, _⟩
  · exact hgo hbip hrA
  · exact hgo hbip.symm hrB

/-- Reverse an induced embedding of `pathGraph m`. -/
private def revEmb {G : SimpleGraph V} {m : ℕ} (emb : pathGraph m ↪g G) :
    pathGraph m ↪g G :=
  (TauCeti.pathGraphRevIso m).toEmbedding.trans emb

private lemma revEmb_apply {G : SimpleGraph V} {m : ℕ} (emb : pathGraph m ↪g G)
    (i : Fin m) : revEmb emb i = emb i.rev := by
  change emb (TauCeti.pathGraphRevIso m i) = emb i.rev
  rw [TauCeti.pathGraphRevIso_apply]

private lemma revEmb_val {G : SimpleGraph V} {m : ℕ} (emb : pathGraph m ↪g G)
    {i : ℕ} (hi : i < m) : revEmb emb ⟨i, hi⟩ = emb ⟨m - 1 - i, by omega⟩ := by
  rw [revEmb_apply]; congr 1; exact Fin.ext (by rw [Fin.val_rev]; dsimp; omega)

private lemma emb_adj_iff {G : SimpleGraph V} {m : ℕ} (emb : pathGraph m ↪g G)
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    G.Adj (emb ⟨i, hi⟩) (emb ⟨j, hj⟩) ↔ i + 1 = j ∨ j + 1 = i := by
  rw [emb.map_rel_iff, pathGraph_adj]

private lemma emb_adj {G : SimpleGraph V} {m : ℕ} (emb : pathGraph m ↪g G)
    {i j : ℕ} (hi : i < m) (hj : j < m) (h : i + 1 = j ∨ j + 1 = i) :
    G.Adj (emb ⟨i, hi⟩) (emb ⟨j, hj⟩) :=
  (emb_adj_iff emb hi hj).mpr h

private lemma emb_not_adj {G : SimpleGraph V} {m : ℕ} (emb : pathGraph m ↪g G)
    {i j : ℕ} (hi : i < m) (hj : j < m) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) :
    ¬ G.Adj (emb ⟨i, hi⟩) (emb ⟨j, hj⟩) := by
  rw [emb_adj_iff emb hi hj]; tauto

/-- Side alternation along an induced path starting in `A`. -/
private lemma emb_mem_side {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G)
    (hm : 0 < m) (h0 : emb ⟨0, hm⟩ ∈ A) :
    ∀ (i : ℕ) (hi : i < m),
      (i % 2 = 0 → emb ⟨i, hi⟩ ∈ A) ∧ (i % 2 = 1 → emb ⟨i, hi⟩ ∈ B) := by
  intro i
  induction i with
  | zero => intro hi; exact ⟨fun _ ↦ h0, fun h ↦ by omega⟩
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have hadj := emb_adj emb (by omega : n < m) hn (Or.inl rfl)
    exact ⟨fun _ ↦ hbip.mem_left_of_adj (hprev.2 (by omega)) hadj,
           fun _ ↦ hbip.mem_right_of_adj (hprev.1 (by omega)) hadj⟩

/-- Every two neighbors of a vertex `x` on an induced path `emb` in a bipartite graph have the same
index parity. -/
private lemma adj_parity_eq {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    {m : ℕ} (emb : pathGraph m ↪g G) {x : V} {i j : ℕ} (hi : i < m) (hj : j < m)
    (hxi : G.Adj x (emb ⟨i, hi⟩)) (hxj : G.Adj x (emb ⟨j, hj⟩)) :
    i % 2 = j % 2 := by
  have hgo : ∀ {X Y : Set V}, G.IsBipartiteWith X Y → emb ⟨0, by omega⟩ ∈ X →
      i % 2 = j % 2 := fun {X Y} hXY h0 ↦ by
    have hs := emb_mem_side hXY emb (by omega) h0
    rcases hXY.mem_of_adj hxi with ⟨hxX, hiY⟩ | ⟨hxY, hiX⟩
    · have hjY := hXY.mem_right_of_adj hxX hxj
      have hi1 : i % 2 = 1 := by
        by_contra h; exact Set.disjoint_left.mp hXY.disjoint ((hs i hi).1 (by omega)) hiY
      have hj1 : j % 2 = 1 := by
        by_contra h; exact Set.disjoint_left.mp hXY.disjoint ((hs j hj).1 (by omega)) hjY
      omega
    · have hjX := hXY.mem_left_of_adj hxY hxj
      have hi0 : i % 2 = 0 := by
        by_contra h; exact Set.disjoint_left.mp hXY.disjoint hiX ((hs i hi).2 (by omega))
      have hj0 : j % 2 = 0 := by
        by_contra h; exact Set.disjoint_left.mp hXY.disjoint hjX ((hs j hj).2 (by omega))
      omega
  have h0mem : emb ⟨0, by omega⟩ ∈ A ∪ B := by rw [huniv]; trivial
  rcases h0mem with h0A | h0B
  · exact hgo hbip h0A
  · exact hgo hbip.symm h0B

/-- `y` is a path-twin of `emb k` on `emb`. -/
private def IsPathTwin {G : SimpleGraph V} {m : ℕ} (emb : pathGraph m ↪g G)
    (k : Fin m) (y : V) : Prop :=
  ∀ i : Fin m, G.Adj y (emb i) ↔ (pathGraph m).Adj k i

private lemma twin_adj_val {G : SimpleGraph V} {m : ℕ} {emb : pathGraph m ↪g G}
    {k : Fin m} {y : V} (hy : IsPathTwin emb k y) {j : ℕ} (hj : j < m) :
    G.Adj y (emb ⟨j, hj⟩) ↔ k.val + 1 = j ∨ j + 1 = k.val := by
  rw [hy ⟨j, hj⟩, pathGraph_adj]

private lemma isPathTwin_rev {G : SimpleGraph V} {m : ℕ} {emb : pathGraph m ↪g G}
    {k : Fin m} {y : V} (h : IsPathTwin emb k y) :
    IsPathTwin (revEmb emb) k.rev y := by
  intro i
  rw [revEmb_apply, h i.rev]
  have hrev := (TauCeti.pathGraphRevIso m).map_rel_iff (a := k) (b := i.rev)
  rw [TauCeti.pathGraphRevIso_apply, TauCeti.pathGraphRevIso_apply, Fin.rev_rev] at hrev
  exact hrev.symm

/-- In `pathGraph m` with `m ≥ 4`, distinct vertices have distinct neighborhoods. -/
private lemma pathGraph_ne_of_adj_iff {m : ℕ} (hm : 4 ≤ m) {j k : Fin m}
    (h : ∀ i : Fin m, (pathGraph m).Adj j i ↔ (pathGraph m).Adj k i) : j = k := by
  by_contra hne
  have hlt : ∀ a b : Fin m, a.val < b.val →
      (∀ i : Fin m, (pathGraph m).Adj a i ↔ (pathGraph m).Adj b i) → False := fun a b hab h' ↦ by
    by_cases h1 : a.val + 1 = b.val
    · exact (pathGraph m).loopless.irrefl b ((h' b).mp (by rw [pathGraph_adj]; exact Or.inl h1))
    · by_cases h2 : a.val + 2 = b.val
      · by_cases ha0 : a.val = 0
        · have hb3 : (pathGraph m).Adj b ⟨3, by omega⟩ := by
            rw [pathGraph_adj]; left; dsimp; omega
          have ha3 := (h' ⟨3, by omega⟩).mpr hb3
          rw [pathGraph_adj] at ha3; dsimp at ha3; omega
        · have ha_prev : (pathGraph m).Adj a ⟨a.val - 1, by omega⟩ := by
            rw [pathGraph_adj]; right; dsimp; omega
          have hb_prev := (h' ⟨a.val - 1, by omega⟩).mp ha_prev
          rw [pathGraph_adj] at hb_prev; dsimp at hb_prev; omega
      · have ha_next : (pathGraph m).Adj a ⟨a.val + 1, by omega⟩ := by
          rw [pathGraph_adj]; exact Or.inl rfl
        have hb_next := (h' ⟨a.val + 1, by omega⟩).mp ha_next
        rw [pathGraph_adj] at hb_next; dsimp at hb_next; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
  · exact hlt j k hlt' h
  · exact hlt k j hgt' (fun i ↦ (h i).symm)

/-- Replacing `emb k` by a path-twin `y` yields another induced `pathGraph m` embedding (for
`m ≥ 4`). -/
private noncomputable def replaceEmb {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m)
    (emb : pathGraph m ↪g G) (k : Fin m) {y : V} (hy : IsPathTwin emb k y) :
    pathGraph m ↪g G := by
  classical
  let f : Fin m → V := Function.update emb k y
  have hneq : ∀ j : Fin m, j ≠ k → y ≠ emb j := fun j hjk hEq ↦ by
    apply hjk
    refine pathGraph_ne_of_adj_iff hm fun i ↦ ?_
    rw [← emb.map_rel_iff, ← hEq, hy i]
  refine ⟨⟨f, fun i j hEq ↦ ?_⟩, ?_⟩
  · by_cases hi : i = k <;> by_cases hj : j = k
    · exact hi.trans hj.symm
    · simp only [f, hi, Function.update_self, Function.update_of_ne hj] at hEq
      exact False.elim (hneq j hj hEq)
    · simp only [f, hj, Function.update_self, Function.update_of_ne hi] at hEq
      exact False.elim (hneq i hi hEq.symm)
    · simp only [f, Function.update_of_ne hi, Function.update_of_ne hj] at hEq
      exact emb.injective hEq
  · intro i j
    change G.Adj (Function.update emb k y i) (Function.update emb k y j) ↔ (pathGraph m).Adj i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; simp
    · subst hi; rw [Function.update_self, Function.update_of_ne hj]; exact hy j
    · subst hj; rw [Function.update_self, Function.update_of_ne hi, G.adj_comm,
        (pathGraph m).adj_comm]; exact hy i
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact emb.map_rel_iff

private lemma replaceEmb_self {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m)
    (emb : pathGraph m ↪g G) (k : Fin m) {y : V} (hy : IsPathTwin emb k y) :
    replaceEmb hm emb k hy k = y := by
  classical
  change Function.update emb k y k = y
  exact Function.update_self k y emb

private lemma replaceEmb_of_ne {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m)
    (emb : pathGraph m ↪g G) (k : Fin m) {y : V} (hy : IsPathTwin emb k y)
    {i : Fin m} (hi : i ≠ k) :
    replaceEmb hm emb k hy i = emb i := by
  classical
  change Function.update emb k y i = emb i
  exact Function.update_of_ne hi y emb

private lemma replaceEmb_val_eq {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m)
    (emb : pathGraph m ↪g G) (k : Fin m) {y : V} (hy : IsPathTwin emb k y)
    {i : ℕ} (hi : i < m) (heq : i = k.val) :
    replaceEmb hm emb k hy ⟨i, hi⟩ = y := by
  have hk : (⟨i, hi⟩ : Fin m) = k := Fin.ext heq
  rw [hk, replaceEmb_self]

private lemma replaceEmb_val_ne {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m)
    (emb : pathGraph m ↪g G) (k : Fin m) {y : V} (hy : IsPathTwin emb k y)
    {i : ℕ} (hi : i < m) (hne : i ≠ k.val) :
    replaceEmb hm emb k hy ⟨i, hi⟩ = emb ⟨i, hi⟩ :=
  replaceEmb_of_ne hm emb k hy (fun h ↦ hne (congrArg Fin.val h))

/-- Prepending a vertex `x` adjacent solely to `emb 0` yields an induced `pathGraph (m + 1)`. -/
private lemma not_free_path_succ_of_adj_zero {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (emb : pathGraph m ↪g G) {x : V}
    (h0 : G.Adj x (emb ⟨0, by omega⟩))
    (hrest : ∀ i : Fin m, i.val ≠ 0 → ¬ G.Adj x (emb i)) :
    ¬ G.IsInducedSubgraphFree (pathGraph (m + 1)) := by
  let f : Fin (m + 1) → V := fun i ↦
    if h : i.val = 0 then x else emb ⟨i.val - 1, by omega⟩
  have hxne : ∀ i : Fin m, x ≠ emb i := fun i hEq ↦ by
    have hival : i.val = 1 := by
      have := (emb_adj_iff emb i.isLt (by omega)).mp (hEq ▸ h0); omega
    have h2 : G.Adj x (emb ⟨2, by omega⟩) := by
      rw [hEq]; exact emb_adj emb i.isLt (by omega) (Or.inl (by omega))
    exact hrest ⟨2, by omega⟩ (by dsimp; omega) h2
  have hinj : Function.Injective f := fun i j hEq ↦ by
    dsimp [f] at hEq
    split_ifs at hEq with hi hj hj
    · exact Fin.ext (by omega)
    · exact False.elim (hxne _ hEq)
    · exact False.elim (hxne _ hEq.symm)
    · have := congrArg Fin.val (emb.injective hEq); dsimp at this
      exact Fin.ext (by omega)
  have hrel : ∀ {i j : Fin (m + 1)}, G.Adj (f i) (f j) ↔ (pathGraph (m + 1)).Adj i j := by
    intro i j
    dsimp [f]
    split_ifs with hi hj hj
    · rw [pathGraph_adj]; simp [hi, hj]
    · rw [pathGraph_adj]
      refine ⟨fun hadj ↦ by_contra fun hne ↦ hrest ⟨j.val - 1, by omega⟩ (by dsimp; omega) hadj,
              fun h ↦ ?_⟩
      have hj1 : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj1]; exact h0
    · rw [pathGraph_adj, G.adj_comm]
      refine ⟨fun hadj ↦ by_contra fun hne ↦ hrest ⟨i.val - 1, by omega⟩ (by dsimp; omega) hadj,
              fun h ↦ ?_⟩
      have hi1 : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi1]; exact h0
    · rw [emb_adj_iff emb (by omega) (by omega), pathGraph_adj]; omega
  intro hfree
  exact ((isInducedSubgraphFree_iff G (pathGraph (m + 1))).mp hfree).elim ⟨⟨f, hinj⟩, hrel⟩

/-- Characterization of adjacency in `cycleGraph n` for `n ≥ 3` in terms of `Fin.val`. -/
private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n - 1) ∨ (j.val = 0 ∧
          i.val = n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hadd : ∀ a b : Fin n, b = a + 1 ↔
      a.val + 1 = b.val ∨ (a.val = n - 1 ∧ b.val = 0) := fun a b ↦ by
    rw [Fin.ext_iff, Fin.val_add]
    have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : (1 : ℕ) < n)
    rw [h1]
    by_cases ha : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt ha]; omega
    · have haeq : a.val + 1 = n := by omega
      rw [haeq, Nat.mod_self]; omega
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · rw [hadd] at h; rcases h with h | ⟨h1, h2⟩ <;> tauto
    · rw [hadd] at h; rcases h with h | ⟨h1, h2⟩ <;> tauto
  · intro h
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(hadd i j).mpr (Or.inl h)]; exact TauCeti.cycleGraph_adj_add_one hn i
    · rw [(hadd j i).mpr (Or.inl h)]; exact (TauCeti.cycleGraph_adj_add_one hn j).symm
    · rw [(hadd j i).mpr (Or.inr ⟨h2, h1⟩)]; exact (TauCeti.cycleGraph_adj_add_one hn j).symm
    · rw [(hadd i j).mpr (Or.inr ⟨h2, h1⟩)]; exact TauCeti.cycleGraph_adj_add_one hn i

/-- Consecutive neighbors `a < b` of `x` on `emb` with `b - a ≥ 6` even yield an induced even
cycle `cycleGraph (2 * k)` with `k ≥ 4`. -/
private lemma not_free_even_cycle_of_gap_ge_six {G : SimpleGraph V} {m : ℕ}
    (emb : pathGraph m ↪g G) {x : V} {a b : ℕ}
    (hb : b < m) (hgap : a + 6 ≤ b) (hpar : a % 2 = b % 2)
    (ha : G.Adj x (emb ⟨a, by omega⟩)) (hb_adj : G.Adj x (emb ⟨b, hb⟩))
    (hmid : ∀ c : ℕ, a < c → c < b → ∀ hc : c < m, ¬ G.Adj x (emb ⟨c, hc⟩)) :
    ∃ k : ℕ, 4 ≤ k ∧ ¬ G.IsInducedSubgraphFree (cycleGraph (2 * k)) := by
  let k : ℕ := (b - a) / 2 + 1
  have hk4 : 4 ≤ k := by omega
  have h2k : 2 * k = b - a + 2 := by omega
  refine ⟨k, hk4, fun hfree ↦ ?_⟩
  let f : Fin (2 * k) → V := fun i ↦
    if h : i.val = 0 then x else emb ⟨a + (i.val - 1), by omega⟩
  have hxne : ∀ (t : ℕ) (ht : t ≤ b - a), x ≠ emb ⟨a + t, by omega⟩ := fun t ht hEq ↦ by
    have h1 := (emb_adj_iff emb (by omega) (by omega)).mp (hEq ▸ ha)
    have h2 := (emb_adj_iff emb (by omega) hb).mp (hEq ▸ hb_adj)
    omega
  have hinj : Function.Injective f := fun i j hEq ↦ by
    dsimp [f] at hEq
    split_ifs at hEq with hi hj hj
    · exact Fin.ext (by omega)
    · exact False.elim (hxne (j.val - 1) (by omega) hEq)
    · exact False.elim (hxne (i.val - 1) (by omega) hEq.symm)
    · have := congrArg Fin.val (emb.injective hEq); dsimp at this
      exact Fin.ext (by omega)
  have hrel : ∀ {i j : Fin (2 * k)}, G.Adj (f i) (f j) ↔ (cycleGraph (2 * k)).Adj i j := by
    intro i j
    rw [cycleGraph_adj_iff_val (by omega)]
    dsimp [f]
    split_ifs with hi hj hj
    · simp only [hi, hj, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, true_and]
      exact ⟨fun h ↦ False.elim (G.loopless.irrefl x h), fun h ↦ by omega⟩
    · refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
      · by_cases hj1 : j.val = 1
        · exact Or.inl (by omega)
        · by_cases hje : j.val = 2 * k - 1
          · exact Or.inr (Or.inr (Or.inl ⟨hi, hje⟩))
          · exact False.elim (hmid (a + (j.val - 1)) (by omega) (by omega) (by omega) hadj)
      · rcases h with h | h | ⟨_, h⟩ | ⟨h, _⟩
        · have heq : (⟨a + (j.val - 1), by omega⟩ : Fin m) = ⟨a, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact ha
        · omega
        · have heq : (⟨a + (j.val - 1), by omega⟩ : Fin m) = ⟨b, hb⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hb_adj
        · omega
    · rw [G.adj_comm]
      refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
      · by_cases hi1 : i.val = 1
        · exact Or.inr (Or.inl (by omega))
        · by_cases hie : i.val = 2 * k - 1
          · exact Or.inr (Or.inr (Or.inr ⟨hj, hie⟩))
          · exact False.elim (hmid (a + (i.val - 1)) (by omega) (by omega) (by omega) hadj)
      · rcases h with h | h | ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · have heq : (⟨a + (i.val - 1), by omega⟩ : Fin m) = ⟨a, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact ha
        · omega
        · have heq : (⟨a + (i.val - 1), by omega⟩ : Fin m) = ⟨b, hb⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hb_adj
    · rw [emb_adj_iff emb (by omega) (by omega)]; omega
  exact ((isInducedSubgraphFree_iff G (cycleGraph (2 * k))).mp hfree).elim ⟨⟨f, hinj⟩, hrel⟩

/-! ### 2. Unified Skew-Star Obstructions Along an Induced Path -/

/-- Isolated neighbor at index `a` (`2 ≤ a`, `a + 3 < m`, `a - 2` and `a + 2` non-neighbors)
yields `G.HasSkewStar`. -/
private lemma skewStar_isolated {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G) {x : V} {a : ℕ}
    (ha2 : 2 ≤ a) (ha3 : a + 3 < m)
    (ha : G.Adj x (emb ⟨a, by omega⟩))
    (hnl : ¬ G.Adj x (emb ⟨a - 2, by omega⟩))
    (hnr : ¬ G.Adj x (emb ⟨a + 2, by omega⟩)) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite hbip
    (r := emb ⟨a, by omega⟩) (a₁ := x)
    (b₁ := emb ⟨a - 1, by omega⟩) (b₂ := emb ⟨a - 2, by omega⟩)
    (c₁ := emb ⟨a + 1, by omega⟩) (c₂ := emb ⟨a + 2, by omega⟩) (c₃ := emb ⟨a + 3, by omega⟩)
    ha.symm
    (emb_adj emb (by omega) (by omega) (Or.inr (by omega)))
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    (emb_adj emb (by omega) (by omega) (Or.inl (by omega)))
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (mt G.adj_symm hnl)
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (mt G.adj_symm hnr)
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))

/-- Gap-4 with an adjacent neighbor two steps left (`3 ≤ a`, `a + 4 < m`, `a - 2, a, a + 4` adj,
`a + 2` non-adj) yields `G.HasSkewStar`. -/
private lemma skewStar_gap4_left {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G) {x : V} {a : ℕ}
    (ha3 : 3 ≤ a) (ha4 : a + 4 < m)
    (hl : G.Adj x (emb ⟨a - 2, by omega⟩))
    (ha : G.Adj x (emb ⟨a, by omega⟩))
    (hr : G.Adj x (emb ⟨a + 4, ha4⟩))
    (hn : ¬ G.Adj x (emb ⟨a + 2, by omega⟩)) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite hbip
    (r := x) (a₁ := emb ⟨a + 4, ha4⟩)
    (b₁ := emb ⟨a - 2, by omega⟩) (b₂ := emb ⟨a - 3, by omega⟩)
    (c₁ := emb ⟨a, by omega⟩) (c₂ := emb ⟨a + 1, by omega⟩) (c₃ := emb ⟨a + 2, by omega⟩)
    hr hl ha
    (emb_adj emb (by omega) (by omega) (Or.inl (by omega)))
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    hn
    (emb_not_adj emb (by omega) ha4 (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) ha4 (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))

/-- Neighbors at `1` and `5` with `3` a non-neighbor (`6 < m`) yields `G.HasSkewStar`. -/
private lemma skewStar_one_five {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G) {x : V}
    (hm : 6 < m)
    (h1 : G.Adj x (emb ⟨1, by omega⟩))
    (h5 : G.Adj x (emb ⟨5, by omega⟩))
    (hn3 : ¬ G.Adj x (emb ⟨3, by omega⟩)) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite hbip
    (r := emb ⟨1, by omega⟩) (a₁ := emb ⟨0, by omega⟩)
    (b₁ := emb ⟨2, by omega⟩) (b₂ := emb ⟨3, by omega⟩)
    (c₁ := x) (c₂ := emb ⟨5, by omega⟩) (c₃ := emb ⟨6, hm⟩)
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    h1.symm
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    h5.symm
    (emb_adj emb (by omega) hm (Or.inl rfl))
    (emb_not_adj emb (by omega) hm (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (mt G.adj_symm hn3)
    (emb_not_adj emb (by omega) hm (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))

/-- Neighbors at `0` and `6` with `4` a non-neighbor (`7 < m`) yields `G.HasSkewStar`. -/
private lemma skewStar_zero_six {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G) {x : V}
    (hm : 7 < m)
    (h0 : G.Adj x (emb ⟨0, by omega⟩))
    (h6 : G.Adj x (emb ⟨6, by omega⟩))
    (hn4 : ¬ G.Adj x (emb ⟨4, by omega⟩)) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite hbip
    (r := emb ⟨6, by omega⟩) (a₁ := emb ⟨7, hm⟩)
    (b₁ := x) (b₂ := emb ⟨0, by omega⟩)
    (c₁ := emb ⟨5, by omega⟩) (c₂ := emb ⟨4, by omega⟩) (c₃ := emb ⟨3, by omega⟩)
    (emb_adj emb (by omega) hm (Or.inl rfl))
    h6.symm
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    h0.symm
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) hm (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) hm (by omega) (by omega))
    (mt G.adj_symm hn4)

/-- Neighbors at `a` and `b` with `b ≥ a + 4`, `b + 3 < m`, and `b + 2` a non-neighbor yields
`G.HasSkewStar`. -/
private lemma skewStar_long_tail {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G) {x : V} {a b : ℕ}
    (hab : a + 4 ≤ b) (hb3 : b + 3 < m)
    (ha : G.Adj x (emb ⟨a, by omega⟩))
    (hb : G.Adj x (emb ⟨b, by omega⟩))
    (hn : ¬ G.Adj x (emb ⟨b + 2, by omega⟩)) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite hbip
    (r := emb ⟨b, by omega⟩) (a₁ := emb ⟨b - 1, by omega⟩)
    (b₁ := x) (b₂ := emb ⟨a, by omega⟩)
    (c₁ := emb ⟨b + 1, by omega⟩) (c₂ := emb ⟨b + 2, by omega⟩) (c₃ := emb ⟨b + 3, hb3⟩)
    (emb_adj emb (by omega) (by omega) (Or.inr (by omega)))
    hb.symm
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    ha.symm
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    (emb_adj emb (by omega) hb3 (Or.inl rfl))
    (emb_not_adj emb (by omega) hb3 (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) hb3 (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (mt G.adj_symm hn)

/-- Neighbors at `2` and `6` with `0` a non-neighbor (`6 < m`) yields `G.HasSkewStar`. -/
private lemma skewStar_two_six_not_zero {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G) {x : V}
    (hm : 6 < m)
    (hn0 : ¬ G.Adj x (emb ⟨0, by omega⟩))
    (h2 : G.Adj x (emb ⟨2, by omega⟩))
    (h6 : G.Adj x (emb ⟨6, hm⟩)) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite hbip
    (r := emb ⟨2, by omega⟩) (a₁ := emb ⟨3, by omega⟩)
    (b₁ := emb ⟨1, by omega⟩) (b₂ := emb ⟨0, by omega⟩)
    (c₁ := x) (c₂ := emb ⟨6, hm⟩) (c₃ := emb ⟨5, by omega⟩)
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    h2.symm
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    h6.symm
    (emb_adj emb hm (by omega) (Or.inr rfl))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (mt G.adj_symm hn0)
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    (emb_not_adj emb hm (by omega) (by omega) (by omega))
    (emb_not_adj emb hm (by omega) (by omega) (by omega))

/-- Distinguishing two twins `y₁, y₂` of `emb 1` by a vertex `x` non-adjacent to `emb 3, emb 5`
yields `G.HasSkewStar` (for `6 ≤ m`). -/
private lemma skewStar_twin_one_dist {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {m : ℕ} (emb : pathGraph m ↪g G) (hm : 6 ≤ m)
    {x y₁ y₂ : V}
    (hy₁2 : G.Adj y₁ (emb ⟨2, by omega⟩)) (hy₁4 : ¬ G.Adj y₁ (emb ⟨4, by omega⟩))
    (hy₂2 : G.Adj y₂ (emb ⟨2, by omega⟩)) (hy₂4 : ¬ G.Adj y₂ (emb ⟨4, by omega⟩))
    (hxy₁ : G.Adj x y₁) (hxy₂ : ¬ G.Adj x y₂)
    (hx3 : ¬ G.Adj x (emb ⟨3, by omega⟩)) (hx5 : ¬ G.Adj x (emb ⟨5, by omega⟩)) :
    G.HasSkewStar :=
  hasSkewStar_of_bipartite hbip
    (r := emb ⟨2, by omega⟩) (a₁ := y₂)
    (b₁ := y₁) (b₂ := x)
    (c₁ := emb ⟨3, by omega⟩) (c₂ := emb ⟨4, by omega⟩) (c₃ := emb ⟨5, by omega⟩)
    hy₂2.symm hy₁2.symm
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    hxy₁
    (emb_adj emb (by omega) (by omega) (Or.inr rfl))
    (emb_adj emb (by omega) (by omega) (Or.inl rfl))
    (emb_not_adj emb (by omega) (by omega) (by omega) (by omega))
    hxy₂ hx3 hx5
    (mt G.adj_symm hy₂4)
    (mt G.adj_symm hy₁4)

end Helpers

/-! ### 3. Attachment Lemma and Main Theorem for Longest Paths (`m ≥ 8`) -/

section LongPath

/-- **Attachment Lemma for a longest induced path $P_m$ ($m \ge 8$)**: every vertex `x` is
anticomplete to `emb`, complete to one parity class of `emb`, or a path-twin of a vertex of
`emb`. -/
private lemma attachment_longest_path {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    {m : ℕ} (hm : 8 ≤ m) (emb : pathGraph m ↪g G)
    (hmax : G.IsInducedSubgraphFree (pathGraph (m + 1))) (x : V) :
    (∀ i : Fin m, ¬ G.Adj x (emb i)) ∨
    (∃ p : ℕ, p < 2 ∧ ∀ i : Fin m, G.Adj x (emb i) ↔ i.val % 2 = p) ∨
    (∃ k : Fin m, IsPathTwin emb k x) := by
  classical
  let S : Finset ℕ := (Finset.range m).filter (fun i ↦ ∃ hi : i < m, G.Adj x (emb ⟨i, hi⟩))
  have hmemS : ∀ {i : ℕ} (hi : i < m), i ∈ S ↔ G.Adj x (emb ⟨i, hi⟩) := fun {i} hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hi, hi, h⟩⟩
  by_cases hSe : S = ∅
  · left
    intro i hi
    have : i.val ∈ S := (hmemS i.isLt).mpr hi
    rw [hSe] at this; exact Finset.notMem_empty _ this
  · right
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSe
    let a := S.min' hSne
    let b := S.max' hSne
    have haS : a ∈ S := Finset.min'_mem S hSne
    have hbS : b ∈ S := Finset.max'_mem S hSne
    have ha_lt : a < m := Finset.mem_range.mp (Finset.mem_filter.mp haS).1
    have hb_lt : b < m := Finset.mem_range.mp (Finset.mem_filter.mp hbS).1
    have ha_adj : G.Adj x (emb ⟨a, ha_lt⟩) := (hmemS ha_lt).mp haS
    have hb_adj : G.Adj x (emb ⟨b, hb_lt⟩) := (hmemS hb_lt).mp hbS
    have hpar_all : ∀ c ∈ S, c % 2 = a % 2 := fun c hc ↦
      adj_parity_eq hbip huniv emb (Finset.mem_range.mp (Finset.mem_filter.mp hc).1) ha_lt
        ((hmemS _).mp hc) ha_adj
    have hmin : ∀ c ∈ S, a ≤ c := fun c hc ↦ Finset.min'_le S c hc
    have hmaxS : ∀ c ∈ S, c ≤ b := fun c hc ↦ Finset.le_max' S c hc
    have hab : a ≤ b := hmin b hbS
    have hrev_adj : ∀ {i : ℕ} (hi : i < m),
        G.Adj x (revEmb emb ⟨i, hi⟩) ↔ G.Adj x (emb ⟨m - 1 - i, by omega⟩) := fun {i} hi ↦ by
      rw [revEmb_val emb hi]
    -- Step 1: `S` is contiguous with step 2 between `a` and `b`.
    have hcontig : ∀ c : ℕ, a ≤ c → c ≤ b → c % 2 = a % 2 → c ∈ S := by
      by_contra hnc
      push Not at hnc
      let M : Finset ℕ :=
        (Finset.range m).filter (fun c ↦ a ≤ c ∧ c ≤ b ∧ c % 2 = a % 2 ∧ c ∉ S)
      have hMne : M.Nonempty := by
        rcases hnc with ⟨c, hac, hcb, hcp, hcS⟩
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hac, hcb, hcp, hcS⟩⟩
      let c := M.min' hMne
      obtain ⟨hc1, hac, hcb, hcp, hcS⟩ := Finset.mem_filter.mp (Finset.min'_mem M hMne)
      have hc_lt : c < m := Finset.mem_range.mp hc1
      have ha_lt_c : a < c := lt_of_le_of_ne hac (fun h ↦ hcS (by change c ∈ S; rwa [← h]))
      have hc_lt_b : c < b := lt_of_le_of_ne hcb (fun h ↦ hcS (by change c ∈ S; rwa [h]))
      let u := c - 2
      have huS : u ∈ S := by
        by_contra hu'
        have huM : u ∈ M := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, by omega, by omega, hu'⟩
        have := Finset.min'_le M u huM; omega
      have hu_lt : u < m := by omega
      have hu_adj : G.Adj x (emb ⟨u, hu_lt⟩) := (hmemS hu_lt).mp huS
      have hnc_adj : ¬ G.Adj x (emb ⟨u + 2, by omega⟩) := by
        have heq : (⟨u + 2, by omega⟩ : Fin m) = ⟨c, hc_lt⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact fun h ↦ hcS ((hmemS hc_lt).mpr h)
      let R : Finset ℕ := S.filter (fun w ↦ u < w)
      have hRne : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbS, by omega⟩⟩
      let w := R.min' hRne
      have hwR := Finset.mem_filter.mp (Finset.min'_mem R hRne)
      have hwS : w ∈ S := hwR.1
      have huw : u < w := hwR.2
      have hw_lt : w < m := Finset.mem_range.mp (Finset.mem_filter.mp hwS).1
      have hw_adj : G.Adj x (emb ⟨w, hw_lt⟩) := (hmemS hw_lt).mp hwS
      have huw_par : u % 2 = w % 2 := by
        have := hpar_all u huS; have := hpar_all w hwS; omega
      have hmid : ∀ t : ℕ, u < t → t < w → ∀ ht : t < m, ¬ G.Adj x (emb ⟨t, ht⟩) :=
        fun t hut htw ht hadj ↦ by
          have htR : t ∈ R := Finset.mem_filter.mpr ⟨(hmemS ht).mpr hadj, hut⟩
          have := Finset.min'_le R t htR; omega
      have hw4 : u + 4 ≤ w := by
        by_contra hlt
        exact hnc_adj (by convert hw_adj using 2; exact Fin.ext (by dsimp; omega))
      by_cases hgap6 : u + 6 ≤ w
      · obtain ⟨k, hk4, hnotfree⟩ :=
          not_free_even_cycle_of_gap_ge_six emb hw_lt hgap6 huw_par hu_adj hw_adj hmid
        exact hnotfree (hnoC k hk4)
      · have hweq : w = u + 4 := by omega
        have hu4_adj : G.Adj x (emb ⟨u + 4, by omega⟩) := by
          convert hw_adj using 2; exact Fin.ext (by dsimp; omega)
        by_cases hB1 : 2 ≤ u ∧ ¬ G.Adj x (emb ⟨u - 2, by omega⟩)
        · exact hno (skewStar_isolated hbip emb hB1.1 (by omega) hu_adj hB1.2 hnc_adj)
        · by_cases hB2 : ∃ h : u + 6 < m, ¬ G.Adj x (emb ⟨u + 6, h⟩)
          · obtain ⟨hu6m, hnu6⟩ := hB2
            have h1 := (hrev_adj (i := m - 1 - (u + 4)) (by omega)).mpr
              (by convert hu4_adj using 2; exact Fin.ext (by dsimp; omega))
            have h2 : ¬ G.Adj x (revEmb emb ⟨m - 1 - (u + 4) - 2, by omega⟩) := by
              rw [hrev_adj]; convert hnu6 using 3; exact Fin.ext (by dsimp; omega)
            have h3 : ¬ G.Adj x (revEmb emb ⟨m - 1 - (u + 4) + 2, by omega⟩) := by
              rw [hrev_adj]; convert hnc_adj using 3; exact Fin.ext (by dsimp; omega)
            exact hno (skewStar_isolated hbip (revEmb emb) (by omega) (by omega) h1 h2 h3)
          · by_cases hB3 : 3 ≤ u
            · have hul : G.Adj x (emb ⟨u - 2, by omega⟩) := by
                by_contra h; exact hB1 ⟨by omega, h⟩
              exact hno (skewStar_gap4_left hbip emb hB3 (by omega) hul hu_adj hu4_adj hnc_adj)
            · by_cases hB4 : u + 7 < m
              · have hur : G.Adj x (emb ⟨u + 6, by omega⟩) := by
                  by_contra h; exact hB2 ⟨by omega, h⟩
                have hl' := (hrev_adj (i := m - 1 - (u + 4) - 2) (by omega)).mpr
                  (by convert hur using 2; exact Fin.ext (by dsimp; omega))
                have ha' := (hrev_adj (i := m - 1 - (u + 4)) (by omega)).mpr
                  (by convert hu4_adj using 2; exact Fin.ext (by dsimp; omega))
                have hr' := (hrev_adj (i := m - 1 - (u + 4) + 4) (by omega)).mpr
                  (by convert hu_adj using 2; exact Fin.ext (by dsimp; omega))
                have hn' : ¬ G.Adj x (revEmb emb ⟨m - 1 - (u + 4) + 2, by omega⟩) := by
                  rw [hrev_adj]; convert hnc_adj using 3; exact Fin.ext (by dsimp; omega)
                exact hno (skewStar_gap4_left hbip (revEmb emb) (by omega) (by omega)
                  hl' ha' hr' hn')
              · have hu12 : u = 1 ∨ u = 2 := by omega
                rcases hu12 with hu1 | hu2
                · exact hno (skewStar_one_five hbip emb (by omega)
                    (by convert hu_adj using 2; exact Fin.ext (by dsimp; omega))
                    (by convert hu4_adj using 2; exact Fin.ext (by dsimp; omega))
                    (by convert hnc_adj using 3; exact Fin.ext (by dsimp; omega)))
                · have h0 : G.Adj x (emb ⟨0, by omega⟩) := by
                    by_contra h
                    exact hB1 ⟨by omega, by convert h using 3; exact Fin.ext (by dsimp; omega)⟩
                  exact hno (skewStar_zero_six hbip emb (by omega) h0
                    (by convert hu4_adj using 2; exact Fin.ext (by dsimp; omega))
                    (by convert hnc_adj using 3; exact Fin.ext (by dsimp; omega)))
    -- Step 2: Classify contiguous `S = {a, a+2, ..., b}`.
    by_cases heq : a = b
    · have honly : ∀ i : Fin m, G.Adj x (emb i) ↔ i.val = a := fun i ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hiS : i.val ∈ S := (hmemS i.isLt).mpr h
          have h1 := hmin i.val hiS; have h2 := hmaxS i.val hiS; omega
        · have heqi : i = ⟨a, ha_lt⟩ := Fin.ext h
          rw [heqi]; exact ha_adj
      by_cases ha0 : a = 0
      · exfalso
        exact not_free_path_succ_of_adj_zero (by omega) emb
          (by convert ha_adj using 2; exact Fin.ext (by dsimp; omega))
          (fun i hi hadj ↦ hi ((honly i).mp hadj ▸ ha0)) hmax
      · by_cases ham1 : a = m - 1
        · exfalso
          exact not_free_path_succ_of_adj_zero (by omega) (revEmb emb)
            ((hrev_adj (by omega)).mpr
              (by convert ha_adj using 2; exact Fin.ext (by dsimp; omega)))
            (fun i hi hadj ↦ by
              have h1 := (honly i.rev).mp (by rwa [revEmb_apply] at hadj)
              have := i.val_rev; omega) hmax
        · by_cases ha1 : a = 1
          · right; refine ⟨⟨0, by omega⟩, fun i ↦ ?_⟩
            rw [honly i, pathGraph_adj]; dsimp; omega
          · by_cases ham2 : a = m - 2
            · right; refine ⟨⟨m - 1, by omega⟩, fun i ↦ ?_⟩
              rw [honly i, pathGraph_adj]; dsimp; omega
            · exfalso
              by_cases ha3 : a + 3 < m
              · exact hno (skewStar_isolated hbip emb (by omega) ha3 ha_adj
                  (fun h ↦ by have := (honly ⟨a - 2, by omega⟩).mp h; dsimp at this; omega)
                  (fun h ↦ by have := (honly ⟨a + 2, by omega⟩).mp h; dsimp at this; omega))
              · have h1 := (hrev_adj (i := m - 1 - a) (by omega)).mpr
                  (by convert ha_adj using 2; exact Fin.ext (by dsimp; omega))
                have h2 : ¬ G.Adj x (revEmb emb ⟨m - 1 - a - 2, by omega⟩) := by
                  rw [hrev_adj]; intro h
                  have := (honly ⟨m - 1 - (m - 1 - a - 2), by omega⟩).mp h
                  dsimp at this; omega
                have h3 : ¬ G.Adj x (revEmb emb ⟨m - 1 - a + 2, by omega⟩) := by
                  rw [hrev_adj]; intro h
                  have := (honly ⟨m - 1 - (m - 1 - a + 2), by omega⟩).mp h
                  dsimp at this; omega
                exact hno (skewStar_isolated hbip (revEmb emb) (by omega) (by omega) h1 h2 h3)
    · have hpar_ab : a % 2 = b % 2 := (hpar_all b hbS).symm
      by_cases hab2 : b = a + 2
      · right; refine ⟨⟨a + 1, by omega⟩, fun i ↦ ?_⟩
        rw [pathGraph_adj]; dsimp
        refine ⟨fun h ↦ ?_, fun h ↦ (hmemS i.isLt).mp (hcontig i.val (by omega) (by omega)
            (by omega))⟩
        have hiS : i.val ∈ S := (hmemS i.isLt).mpr h
        have h1 := hmin i.val hiS; have h2 := hmaxS i.val hiS; have h3 := hpar_all i.val hiS; omega
      · have hab4 : a + 4 ≤ b := by omega
        by_cases hb3 : b + 3 < m
        · exfalso
          have hnb2 : ¬ G.Adj x (emb ⟨b + 2, by omega⟩) := fun h ↦ by
            have := hmaxS (b + 2) ((hmemS (by omega)).mpr h); omega
          exact hno (skewStar_long_tail hbip emb hab4 hb3 ha_adj hb_adj hnb2)
        · by_cases ha3 : 3 ≤ a
          · exfalso
            have ha' := (hrev_adj (i := m - 1 - b) (by omega)).mpr
              (by convert hb_adj using 2; exact Fin.ext (by dsimp; omega))
            have hb' := (hrev_adj (i := m - 1 - a) (by omega)).mpr
              (by convert ha_adj using 2; exact Fin.ext (by dsimp; omega))
            have hn' : ¬ G.Adj x (revEmb emb ⟨m - 1 - a + 2, by omega⟩) := by
              rw [hrev_adj]; intro h
              have := hmin (m - 1 - (m - 1 - a + 2)) ((hmemS (by omega)).mpr h); omega
            exact hno (skewStar_long_tail hbip (revEmb emb) (by omega) (by omega) ha' hb' hn')
          · by_cases ha2 : a = 2
            · exfalso
              have hn0 : ¬ G.Adj x (emb ⟨0, by omega⟩) := fun h ↦ by
                have := hmin 0 ((hmemS (by omega)).mpr h); omega
              have h2 := (hmemS (by omega)).mp (hcontig 2 (by omega) (by omega) (by omega))
              have h6 := (hmemS (by omega)).mp (hcontig 6 (by omega) (by omega) (by omega))
              exact hno (skewStar_two_six_not_zero hbip emb (by omega) hn0 h2 h6)
            · by_cases hbm3 : b = m - 3
              · exfalso
                have hn0' : ¬ G.Adj x (revEmb emb ⟨0, by omega⟩) := by
                  rw [hrev_adj]; intro h
                  have := hmaxS (m - 1) ((hmemS (by omega)).mpr h); omega
                have h2' := (hrev_adj (i := 2) (by omega)).mpr
                  ((hmemS (by omega)).mp (hcontig (m - 3) (by omega) (by omega) (by omega)))
                have h6' := (hrev_adj (i := 6) (by omega)).mpr
                  ((hmemS (by omega)).mp (hcontig (m - 7) (by omega) (by omega) (by omega)))
                exact hno (skewStar_two_six_not_zero hbip (revEmb emb) (by omega) hn0' h2' h6')
              · left
                refine ⟨a % 2, Nat.mod_lt a (by decide), fun i ↦ ?_⟩
                exact ⟨fun h ↦ hpar_all i.val ((hmemS i.isLt).mpr h),
                       fun hp ↦ (hmemS i.isLt).mp (hcontig i.val (by omega) (by omega) hp)⟩

/-- No vertex has three distinct neighbors on `emb` while missing another same-parity index. -/
private lemma attachment_longest_no_three_incomplete {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    {m : ℕ} (hm : 8 ≤ m) (emb : pathGraph m ↪g G)
    (hmax : G.IsInducedSubgraphFree (pathGraph (m + 1))) {x : V}
    {i₁ i₂ i₃ j : Fin m}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hpar : j.val % 2 = i₁.val % 2)
    (ha1 : G.Adj x (emb i₁)) (ha2 : G.Adj x (emb i₂)) (ha3 : G.Adj x (emb i₃))
    (hnj : ¬ G.Adj x (emb j)) : False := by
  rcases attachment_longest_path hbip huniv hno hnoC hm emb hmax x with
    h0 | ⟨p, _, hall⟩ | ⟨k, hk⟩
  · exact h0 i₁ ha1
  · exact hnj ((hall j).mpr (hpar.trans ((hall i₁).mp ha1)))
  · have e1 := pathGraph_adj.mp ((hk i₁).mp ha1)
    have e2 := pathGraph_adj.mp ((hk i₂).mp ha2)
    have e3 := pathGraph_adj.mp ((hk i₃).mp ha3)
    have n12 : i₁.val ≠ i₂.val := Fin.val_ne_of_ne h12
    have n13 : i₁.val ≠ i₃.val := Fin.val_ne_of_ne h13
    have n23 : i₂.val ≠ i₃.val := Fin.val_ne_of_ne h23
    omega

/-- No vertex has a lone interior neighbor `c` (`2 ≤ c ≤ m - 3`) on a longest `P_m` (`m ≥ 8`). -/
private lemma attachment_longest_no_lone_interior {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    {m : ℕ} (hm : 8 ≤ m) (emb : pathGraph m ↪g G)
    (hmax : G.IsInducedSubgraphFree (pathGraph (m + 1))) (x : V) {c : ℕ}
    (hc1 : 2 ≤ c) (hc2 : c + 3 ≤ m)
    (honly : ∀ i : Fin m, G.Adj x (emb i) ↔ i.val = c) : False := by
  rcases attachment_longest_path hbip huniv hno hnoC hm emb hmax x with
    h0 | ⟨p, _, hall⟩ | ⟨k, hk⟩
  · exact h0 ⟨c, by omega⟩ ((honly ⟨c, by omega⟩).mpr rfl)
  · have hc_p : c % 2 = p := (hall ⟨c, by omega⟩).mp ((honly ⟨c, by omega⟩).mpr rfl)
    have hother := (hall ⟨c - 2, by omega⟩).mpr (by dsimp; omega)
    have := (honly ⟨c - 2, by omega⟩).mp hother; dsimp at this; omega
  · have hadj := pathGraph_adj.mp ((hk ⟨c, by omega⟩).mp ((honly ⟨c, by omega⟩).mpr rfl))
    dsimp at hadj
    rcases hadj with hkc | hck
    · have hother := (hk ⟨k.val - 1, by omega⟩).mpr (by rw [pathGraph_adj]; right; dsimp; omega)
      have := (honly ⟨k.val - 1, by omega⟩).mp hother; dsimp at this; omega
    · have hother := (hk ⟨k.val + 1, by omega⟩).mpr (by rw [pathGraph_adj]; exact Or.inl rfl)
      have := (honly ⟨k.val + 1, by omega⟩).mp hother; dsimp at this; omega

/-- A vertex complete to odd vertices of `emb` (`m ≥ 8`) is adjacent to any path-twin `y` of an
odd index `t ∈ {1, 5}`. -/
private lemma complete_odd_adj_twin {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    {m : ℕ} (hm : 8 ≤ m) (emb : pathGraph m ↪g G)
    (hmax : G.IsInducedSubgraphFree (pathGraph (m + 1))) {x y : V}
    (hall : ∀ i : Fin m, G.Adj x (emb i) ↔ i.val % 2 = 1)
    {t i₁ i₂ i₃ : ℕ} (ht : t < m) (h1 : i₁ < m) (h2 : i₂ < m) (h3 : i₃ < m)
    (htp : t % 2 = 1) (h1p : i₁ % 2 = 1) (h2p : i₂ % 2 = 1) (h3p : i₃ % 2 = 1)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (h1t : i₁ ≠ t) (h2t : i₂ ≠ t) (h3t : i₃ ≠ t)
    (hy : IsPathTwin emb ⟨t, ht⟩ y) : G.Adj x y := by
  by_contra hxy
  let emb' := replaceEmb (by omega) emb ⟨t, ht⟩ hy
  exact attachment_longest_no_three_incomplete hbip huniv hno hnoC hm emb' hmax
    (i₁ := ⟨i₁, h1⟩) (i₂ := ⟨i₂, h2⟩) (i₃ := ⟨i₃, h3⟩) (j := ⟨t, ht⟩)
    (fin_ne h1 h2 h12) (fin_ne h1 h3 h13) (fin_ne h2 h3 h23) (by dsimp; omega)
    (by rw [replaceEmb_val_ne (by omega) emb _ hy h1 h1t]; exact (hall ⟨i₁, h1⟩).mpr h1p)
    (by rw [replaceEmb_val_ne (by omega) emb _ hy h2 h2t]; exact (hall ⟨i₂, h2⟩).mpr h2p)
    (by rw [replaceEmb_val_ne (by omega) emb _ hy h3 h3t]; exact (hall ⟨i₃, h3⟩).mpr h3p)
    (by rw [replaceEmb_self]; exact hxy)

/-- A path-twin `y` of an interior odd index `t` cannot be adjacent to a path-twin `x` of a
non-adjacent even index `k` (when another even index `j` is also non-adjacent to `t`). -/
private lemma twin_not_adj_nonadj_twin {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    {m : ℕ} (hm : 8 ≤ m) (emb : pathGraph m ↪g G)
    (hmax : G.IsInducedSubgraphFree (pathGraph (m + 1))) {x y : V}
    {t j : ℕ} (ht1 : 1 ≤ t) (ht2 : t + 1 < m) (htp : t % 2 = 1)
    (hj : j < m) (hjp : j % 2 = 0) (hj1 : j ≠ t - 1) (hj2 : j ≠ t + 1)
    {k : Fin m} (hk1 : k.val ≠ t - 1) (hk2 : k.val ≠ t + 1) (hkj : k.val ≠ j)
    (hy : IsPathTwin emb ⟨t, by omega⟩ y) (hx : IsPathTwin emb k x) : ¬ G.Adj x y := by
  intro hxy
  let emb'' := replaceEmb (by omega) emb k hx
  exact attachment_longest_no_three_incomplete hbip huniv hno hnoC hm emb'' hmax
    (i₁ := ⟨t - 1, by omega⟩) (i₂ := ⟨t + 1, ht2⟩) (i₃ := k) (j := ⟨j, hj⟩)
    (fin_ne (by omega) ht2 (by omega)) (fun h ↦ hk1 (congrArg Fin.val h).symm)
    (fun h ↦ hk2 (congrArg Fin.val h).symm) (by dsimp; omega)
    (by rw [replaceEmb_val_ne (by omega) emb k hx (by omega) (Ne.symm hk1)]
        exact (twin_adj_val hy (by omega)).mpr (by dsimp; omega))
    (by rw [replaceEmb_val_ne (by omega) emb k hx ht2 (Ne.symm hk2)]
        exact (twin_adj_val hy ht2).mpr (by dsimp; omega))
    (by rw [replaceEmb_self]; exact hxy.symm)
    (by rw [replaceEmb_val_ne (by omega) emb k hx hj (Ne.symm hkj)]
        exact mt (twin_adj_val hy hj).mp (by dsimp; omega))

/-- Helper for Theorem 1 assuming `emb 0 ∈ A` and `m ≥ 8` is maximal. -/
private lemma hasSameSideSymmDiffLE_two_of_longest_path_aux {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    {m : ℕ} (hm : 8 ≤ m) (emb : pathGraph m ↪g G)
    (hmax : G.IsInducedSubgraphFree (pathGraph (m + 1)))
    (h0A : emb ⟨0, by omega⟩ ∈ A) :
    G.HasSameSideSymmDiffLE A B 2 := by
  have hside := emb_mem_side hbip emb (by omega) h0A
  -- Step 1: Any distinct path-twin `y` of `emb 5` is a global false twin of `emb 5`.
  by_cases hV5 : ∃ y ∈ B, y ≠ emb ⟨5, by omega⟩ ∧ IsPathTwin emb ⟨5, by omega⟩ y
  · rcases hV5 with ⟨y, hyB, hyne, hy⟩
    refine HasSameSideSymmDiffLE.of_falseTwins_right hbip hyne hyB
      ((hside 5 (by omega)).2 rfl) fun x hxA ↦ ?_
    rw [G.adj_comm, G.adj_comm (v := x)]
    rcases attachment_longest_path hbip huniv hno hnoC hm emb hmax x with
      hx0 | ⟨p, _, hall⟩ | ⟨k, hk⟩
    · refine ⟨fun hxy ↦ False.elim ?_, fun h ↦ False.elim (hx0 ⟨5, by omega⟩ h)⟩
      let emb' := replaceEmb (by omega) emb ⟨5, by omega⟩ hy
      refine attachment_longest_no_lone_interior hbip huniv hno hnoC hm emb' hmax x
        (c := 5) (by omega) (by omega) fun i ↦ ?_
      by_cases hi : i = ⟨5, by omega⟩
      · subst hi; rw [replaceEmb_self]; exact ⟨fun _ ↦ rfl, fun _ ↦ hxy⟩
      · rw [replaceEmb_of_ne (by omega) emb ⟨5, by omega⟩ hy hi]
        exact ⟨fun h ↦ False.elim (hx0 i h), fun h ↦ False.elim (hi (Fin.ext h))⟩
    · have hp1 : p = 1 := by
        by_contra hp
        exact hbip.not_adj_of_mem_left hxA h0A ((hall ⟨0, by omega⟩).mpr (by dsimp; omega))
      subst hp1
      exact ⟨fun _ ↦ (hall ⟨5, by omega⟩).mpr (by dsimp),
             fun _ ↦ complete_odd_adj_twin hbip huniv hno hnoC hm emb hmax hall
               (t := 5) (i₁ := 1) (i₂ := 3) (i₃ := 7) (by omega) (by omega) (by omega) (by omega)
               rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hy⟩
    · by_cases hk4 : k.val = 4
      · refine ⟨fun _ ↦ (twin_adj_val hk (by omega)).mpr (by omega), fun _ ↦ ?_⟩
        by_contra hxy
        let emb' := replaceEmb (by omega) emb ⟨5, by omega⟩ hy
        refine attachment_longest_no_lone_interior hbip huniv hno hnoC hm emb' hmax x
          (c := 3) (by omega) (by omega) fun i ↦ ?_
        by_cases hi : i = ⟨5, by omega⟩
        · subst hi; rw [replaceEmb_self]; exact ⟨fun h ↦ False.elim (hxy h),
          fun h ↦ by dsimp at h; omega⟩
        · rw [replaceEmb_of_ne (by omega) emb _ hy hi, hk i, pathGraph_adj]
          have : i.val ≠ 5 := Fin.val_ne_of_ne hi; omega
      · by_cases hk6 : k.val = 6
        · refine ⟨fun _ ↦ (twin_adj_val hk (by omega)).mpr (by omega), fun _ ↦ ?_⟩
          by_contra hxy
          let emb'' := replaceEmb (by omega) emb k hk
          refine attachment_longest_no_lone_interior hbip huniv hno hnoC hm emb'' hmax y
            (c := 4) (by omega) (by omega) fun i ↦ ?_
          by_cases hi : i = k
          · subst hi; rw [replaceEmb_self, G.adj_comm]
            exact ⟨fun h ↦ False.elim (hxy h), fun h ↦ by omega⟩
          · rw [replaceEmb_of_ne (by omega) emb _ hk hi, hy i, pathGraph_adj]
            have : i.val ≠ 6 := fun h ↦ hi (Fin.ext (by omega)); dsimp; omega
        · refine ⟨fun hxy ↦ False.elim ?_,
                  fun h ↦ False.elim (mt (twin_adj_val hk (by omega)).mp (by omega) h)⟩
          by_cases hk0 : k.val = 0
          · exact twin_not_adj_nonadj_twin hbip huniv hno hnoC hm emb hmax
              (t := 5) (j := 2) (by omega) (by omega) rfl (by omega) rfl (by omega) (by omega)
              (by omega) (by omega) (by omega) hy hk hxy
          · exact twin_not_adj_nonadj_twin hbip huniv hno hnoC hm emb hmax
              (t := 5) (j := 0) (by omega) (by omega) rfl (by omega) rfl (by omega) (by omega)
              (by omega) (by omega) (by omega) hy hk hxy
  · -- Step 2: Any distinct path-twin `y` of `emb 1` is a global false twin of `emb 1`.
    by_cases hV1 : ∃ y ∈ B, y ≠ emb ⟨1, by omega⟩ ∧ IsPathTwin emb ⟨1, by omega⟩ y
    · rcases hV1 with ⟨y, hyB, hyne, hy⟩
      refine HasSameSideSymmDiffLE.of_falseTwins_right hbip hyne hyB
        ((hside 1 (by omega)).2 rfl) fun x hxA ↦ ?_
      rw [G.adj_comm, G.adj_comm (v := x)]
      have hy2 : G.Adj y (emb ⟨2, by omega⟩) := (twin_adj_val hy (by omega)).mpr (by dsimp; omega)
      have hy4 : ¬ G.Adj y (emb ⟨4, by omega⟩) :=
        mt (twin_adj_val hy (by omega)).mp (by dsimp; omega)
      have hv12 := emb_adj emb (by omega : 1 < m) (by omega : 2 < m) (Or.inl rfl)
      have hv14 := emb_not_adj emb (by omega : 1 < m) (by omega : 4 < m) (by omega) (by omega)
      rcases attachment_longest_path hbip huniv hno hnoC hm emb hmax x with
        hx0 | ⟨p, _, hall⟩ | ⟨k, hk⟩
      · refine ⟨fun hxy ↦ False.elim ?_, fun h ↦ False.elim (hx0 ⟨1, by omega⟩ h)⟩
        exact hno (skewStar_twin_one_dist hbip emb (by omega) hy2 hy4 hv12 hv14
          hxy (hx0 ⟨1, by omega⟩) (hx0 ⟨3, by omega⟩) (hx0 ⟨5, by omega⟩))
      · have hp1 : p = 1 := by
          by_contra hp
          exact hbip.not_adj_of_mem_left hxA h0A ((hall ⟨0, by omega⟩).mpr (by dsimp; omega))
        subst hp1
        exact ⟨fun _ ↦ (hall ⟨1, by omega⟩).mpr (by dsimp),
               fun _ ↦ complete_odd_adj_twin hbip huniv hno hnoC hm emb hmax hall
                 (t := 1) (i₁ := 3) (i₂ := 5) (i₃ := 7) (by omega) (by omega) (by omega) (by omega)
                 rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                 hy⟩
      · by_cases hk0 : k.val = 0
        · have hx1 : G.Adj x (emb ⟨1, by omega⟩) := (twin_adj_val hk (by omega)).mpr (by omega)
          refine ⟨fun _ ↦ hx1, fun _ ↦ ?_⟩
          by_contra hxy
          exact hno (skewStar_twin_one_dist hbip emb (by omega) hv12 hv14 hy2 hy4 hx1 hxy
            (mt (twin_adj_val hk (by omega)).mp (by omega))
            (mt (twin_adj_val hk (by omega)).mp (by omega)))
        · by_cases hk2 : k.val = 2
          · refine ⟨fun _ ↦ (twin_adj_val hk (by omega)).mpr (by omega), fun _ ↦ ?_⟩
            by_contra hxy
            let emb' := replaceEmb (by omega) emb ⟨1, by omega⟩ hy
            refine attachment_longest_no_lone_interior hbip huniv hno hnoC hm emb' hmax x
              (c := 3) (by omega) (by omega) fun i ↦ ?_
            by_cases hi : i = ⟨1, by omega⟩
            · subst hi; rw [replaceEmb_self]
              exact ⟨fun h ↦ False.elim (hxy h), fun h ↦ by dsimp at h; omega⟩
            · rw [replaceEmb_of_ne (by omega) emb _ hy hi, hk i, pathGraph_adj]
              have : i.val ≠ 1 := Fin.val_ne_of_ne hi; omega
          · refine ⟨fun hxy ↦ False.elim ?_,
                    fun h ↦ False.elim (mt (twin_adj_val hk (by omega)).mp (by omega) h)⟩
            by_cases hk4 : k.val = 4
            · exact twin_not_adj_nonadj_twin hbip huniv hno hnoC hm emb hmax
                (t := 1) (j := 6) (by omega) (by omega) rfl (by omega) rfl (by omega) (by omega)
                (by omega) (by omega) (by omega) hy hk hxy
            · exact twin_not_adj_nonadj_twin hbip huniv hno hnoC hm emb hmax
                (t := 1) (j := 4) (by omega) (by omega) rfl (by omega) rfl (by omega) (by omega)
                (by omega) (by omega) (by omega) hy hk hxy
    · -- Step 3: Neither `V_1` nor `V_5` has an extra twin, so `symmDiffPair (v 2) (v 4) ≤ 2`.
      push Not at hV1 hV5
      rw [hasSameSideSymmDiffLE_def]
      refine ⟨emb ⟨2, by omega⟩, emb ⟨4, by omega⟩,
        fun h ↦ by have := congrArg Fin.val (emb.injective h); dsimp at this; omega,
        Or.inl ⟨(hside 2 (by omega)).1 rfl, (hside 4 (by omega)).1 rfl⟩, ?_⟩
      let T : Set V := {emb ⟨1, by omega⟩, emb ⟨5, by omega⟩}
      have hTfin : T.Finite := (Set.finite_singleton _).insert _
      have hTcard : T.ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
      refine (symmDiffPair_le_of_subset_left hbip hTfin
        ((hside 2 (by omega)).1 rfl) ((hside 4 (by omega)).1 rfl) fun z hzB hdiff ↦ ?_).trans hTcard
      rw [G.adj_comm, G.adj_comm (u := emb ⟨4, by omega⟩)] at hdiff
      rcases attachment_longest_path hbip huniv hno hnoC hm emb hmax z with
        hz0 | ⟨p, _, hall⟩ | ⟨k, hk⟩
      · exact False.elim (hz0 ⟨4, by omega⟩ (of_not_not (mt hdiff.mpr (hz0 ⟨2, by omega⟩))))
      · have h2 := hall ⟨2, by omega⟩; have h4 := hall ⟨4, by omega⟩
        dsimp at h2 h4; rw [h2, h4] at hdiff; tauto
      · rw [twin_adj_val hk (by omega), twin_adj_val hk (by omega)] at hdiff
        have hk15 : k.val = 1 ∨ k.val = 5 := by omega
        rcases hk15 with hk1 | hk5
        · have hk' : k = ⟨1, by omega⟩ := Fin.ext hk1
          exact Or.inl (by_contra fun hne ↦ hV1 z hzB hne (hk' ▸ hk))
        · have hk' : k = ⟨5, by omega⟩ := Fin.ext hk5
          exact Or.inr (by_contra fun hne ↦ hV5 z hzB hne (hk' ▸ hk))

/-- Every finite $(S_{1,2,3}, \{C_{2k} : k \ge 4\})$-free bipartite graph containing an induced
path on $m \ge 8$ vertices has two distinct same-side vertices with neighborhood symmetric
difference at most `2`. -/
theorem hasSameSideSymmDiffLE_two_of_skewStarFree_of_path_ge_eight
    {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    {m : ℕ} (hm : 8 ≤ m) (hP : ¬ G.IsInducedSubgraphFree (pathGraph m)) :
    G.HasSameSideSymmDiffLE A B 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hle_card : ∀ n : ℕ, ¬ G.IsInducedSubgraphFree (pathGraph n) → n ≤ Nat.card V := fun n hn ↦ by
    rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hn
    obtain ⟨emb⟩ := hn
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective emb emb.injective
  let m' := Nat.findGreatest (fun n ↦ ¬ G.IsInducedSubgraphFree (pathGraph n)) (Nat.card V)
  have hm_le : m ≤ m' := Nat.le_findGreatest (hle_card m hP) hP
  have hm'8 : 8 ≤ m' := hm.trans hm_le
  have hm'P : ¬ G.IsInducedSubgraphFree (pathGraph m') :=
    Nat.findGreatest_spec (P := fun n ↦ ¬ G.IsInducedSubgraphFree (pathGraph n)) (hle_card m hP) hP
  have hmax : G.IsInducedSubgraphFree (pathGraph (m' + 1)) := by
    by_contra h
    have h2 : m' + 1 ≤ m' := Nat.le_findGreatest (hle_card (m' + 1) h) h
    omega
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hm'P
  obtain ⟨emb⟩ := hm'P
  have h0mem : emb ⟨0, by omega⟩ ∈ A ∪ B := by rw [huniv]; trivial
  rcases h0mem with h0A | h0B
  · exact hasSameSideSymmDiffLE_two_of_longest_path_aux hbip huniv hno hnoC hm'8 emb hmax h0A
  · exact (hasSameSideSymmDiffLE_two_of_longest_path_aux hbip.symm
      (by rwa [Set.union_comm]) hno hnoC hm'8 emb hmax h0B).symm

end LongPath

/-! ### 4. Attachment Lemma and Main Theorem for Induced $P_7$ -/

section PathSeven

/-- If `x ∈ B` sees `emb 0, emb 2, emb 6` and misses `emb 4` on an induced $P_7$ (`emb 0 ∈ A`),
then `G.bipartiteComplOn A B` contains an induced $P_8$:
`emb 2 - emb 5 - emb 0 - emb 3 - emb 6 - emb 1 - emb 4 - x`. -/
private lemma not_free_pathEight_bipartiteComplOn_of_026 {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (emb : pathGraph 7 ↪g G)
    (h0A : emb 0 ∈ A) {x : V} (hxB : x ∈ B)
    (h0 : G.Adj x (emb 0)) (h2 : G.Adj x (emb 2))
    (hn4 : ¬ G.Adj x (emb 4)) (h6 : G.Adj x (emb 6)) :
    ¬ (G.bipartiteComplOn A B).IsInducedSubgraphFree (pathGraph 8) := by
  let H := G.bipartiteComplOn A B
  have hbipH : H.IsBipartiteWith A B := isBipartiteWith_bipartiteComplOn G hbip.disjoint
  have hside := emb_mem_side hbip emb (by decide) h0A
  have hA0 : emb 0 ∈ A := (hside 0 (by decide)).1 rfl
  have hB1 : emb 1 ∈ B := (hside 1 (by decide)).2 rfl
  have hA2 : emb 2 ∈ A := (hside 2 (by decide)).1 rfl
  have hB3 : emb 3 ∈ B := (hside 3 (by decide)).2 rfl
  have hA4 : emb 4 ∈ A := (hside 4 (by decide)).1 rfl
  have hB5 : emb 5 ∈ B := (hside 5 (by decide)).2 rfl
  have hA6 : emb 6 ∈ A := (hside 6 (by decide)).1 rfl
  let f : Fin 8 → V := ![emb 2, emb 5, emb 0, emb 3, emb 6, emb 1, emb 4, x]
  have hAB : ∀ u ∈ A, ∀ v ∈ B, u ≠ v :=
      fun _ hu _ hv h ↦ Set.disjoint_left.mp hbip.disjoint hu (h ▸ hv)
  have hne : ∀ i j : Fin 7, i ≠ j → emb i ≠ emb j := fun _ _ h hEq ↦ h (emb.injective hEq)
  have hx1 : x ≠ emb 1 := fun h ↦
    emb_not_adj emb (by decide : 1 < 7) (by decide : 6 < 7) (by decide) (by decide) (h ▸ h6)
  have hx3 : x ≠ emb 3 := fun h ↦
    emb_not_adj emb (by decide : 3 < 7) (by decide : 0 < 7) (by decide) (by decide) (h ▸ h0)
  have hx5 : x ≠ emb 5 := fun h ↦
    emb_not_adj emb (by decide : 5 < 7) (by decide : 0 < 7) (by decide) (by decide) (h ▸ h0)
  have hfinj : Function.Injective f := fun i j hEq ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hEq
    all_goals first
      | rfl
      | exact False.elim (hne _ _ (by decide) hEq)
      | exact False.elim (hx1 hEq) | exact False.elim (hx1 hEq.symm)
      | exact False.elim (hx3 hEq) | exact False.elim (hx3 hEq.symm)
      | exact False.elim (hx5 hEq) | exact False.elim (hx5 hEq.symm)
      | exact False.elim (hAB _ hA0 _ hxB hEq) | exact False.elim (hAB _ hA0 _ hxB hEq.symm)
      | exact False.elim (hAB _ hA2 _ hxB hEq) | exact False.elim (hAB _ hA2 _ hxB hEq.symm)
      | exact False.elim (hAB _ hA4 _ hxB hEq) | exact False.elim (hAB _ hA4 _ hxB hEq.symm)
      | exact False.elim (hAB _ hA6 _ hxB hEq) | exact False.elim (hAB _ hA6 _ hxB hEq.symm)
  have hH_iff : ∀ {u v : V}, u ∈ A → v ∈ B → (H.Adj u v ↔ ¬ G.Adj u v) := fun hu hv ↦
    bipartiteComplOn_adj_of_mem hbip.disjoint hu hv
  have hE25 : H.Adj (emb 2) (emb 5) := (hH_iff hA2 hB5).mpr
    (emb_not_adj emb (by decide : 2 < 7) (by decide : 5 < 7) (by decide) (by decide))
  have hE05 : H.Adj (emb 0) (emb 5) := (hH_iff hA0 hB5).mpr
    (emb_not_adj emb (by decide : 0 < 7) (by decide : 5 < 7) (by decide) (by decide))
  have hE03 : H.Adj (emb 0) (emb 3) := (hH_iff hA0 hB3).mpr
    (emb_not_adj emb (by decide : 0 < 7) (by decide : 3 < 7) (by decide) (by decide))
  have hE63 : H.Adj (emb 6) (emb 3) := (hH_iff hA6 hB3).mpr
    (emb_not_adj emb (by decide : 6 < 7) (by decide : 3 < 7) (by decide) (by decide))
  have hE61 : H.Adj (emb 6) (emb 1) := (hH_iff hA6 hB1).mpr
    (emb_not_adj emb (by decide : 6 < 7) (by decide : 1 < 7) (by decide) (by decide))
  have hE41 : H.Adj (emb 4) (emb 1) := (hH_iff hA4 hB1).mpr
    (emb_not_adj emb (by decide : 4 < 7) (by decide : 1 < 7) (by decide) (by decide))
  have hE4x : H.Adj (emb 4) x := (hH_iff hA4 hxB).mpr (mt G.adj_symm hn4)
  have hN23 : ¬ H.Adj (emb 2) (emb 3) := mt (hH_iff hA2 hB3).mp (not_not.mpr
    (emb_adj emb (by decide : 2 < 7) (by decide : 3 < 7) (Or.inl rfl)))
  have hN21 : ¬ H.Adj (emb 2) (emb 1) := mt (hH_iff hA2 hB1).mp (not_not.mpr
    (emb_adj emb (by decide : 2 < 7) (by decide : 1 < 7) (Or.inr rfl)))
  have hN2x : ¬ H.Adj (emb 2) x := mt (hH_iff hA2 hxB).mp (not_not.mpr h2.symm)
  have hN01 : ¬ H.Adj (emb 0) (emb 1) := mt (hH_iff hA0 hB1).mp (not_not.mpr
    (emb_adj emb (by decide : 0 < 7) (by decide : 1 < 7) (Or.inl rfl)))
  have hN0x : ¬ H.Adj (emb 0) x := mt (hH_iff hA0 hxB).mp (not_not.mpr h0.symm)
  have hN65 : ¬ H.Adj (emb 6) (emb 5) := mt (hH_iff hA6 hB5).mp (not_not.mpr
    (emb_adj emb (by decide : 6 < 7) (by decide : 5 < 7) (Or.inr rfl)))
  have hN6x : ¬ H.Adj (emb 6) x := mt (hH_iff hA6 hxB).mp (not_not.mpr h6.symm)
  have hN45 : ¬ H.Adj (emb 4) (emb 5) := mt (hH_iff hA4 hB5).mp (not_not.mpr
    (emb_adj emb (by decide : 4 < 7) (by decide : 5 < 7) (Or.inl rfl)))
  have hN43 : ¬ H.Adj (emb 4) (emb 3) := mt (hH_iff hA4 hB3).mp (not_not.mpr
    (emb_adj emb (by decide : 4 < 7) (by decide : 3 < 7) (Or.inr rfl)))
  have hAA : ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v := fun _ hu _ hv ↦ hbipH.not_adj_of_mem_left hu hv
  have hBB : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v := fun _ hu _ hv ↦ hbipH.not_adj_of_mem_right hu hv
  have hrel : ∀ {i j : Fin 8}, H.Adj (f i) (f j) ↔ (pathGraph 8).Adj i j := fun {i j} ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, pathGraph_adj,
        hE25, hE25.symm, hE05, hE05.symm, hE03, hE03.symm, hE63, hE63.symm,
        hE61, hE61.symm, hE41, hE41.symm, hE4x, hE4x.symm,
        hN23, mt H.adj_symm hN23, hN21, mt H.adj_symm hN21, hN2x, mt H.adj_symm hN2x,
        hN01, mt H.adj_symm hN01, hN0x, mt H.adj_symm hN0x, hN65, mt H.adj_symm hN65,
        hN6x, mt H.adj_symm hN6x, hN45, mt H.adj_symm hN45, hN43, mt H.adj_symm hN43,
        hAA _ hA2 _ hA0, hAA _ hA0 _ hA2, hAA _ hA2 _ hA6, hAA _ hA6 _ hA2,
        hAA _ hA2 _ hA4, hAA _ hA4 _ hA2, hAA _ hA0 _ hA6, hAA _ hA6 _ hA0,
        hAA _ hA0 _ hA4, hAA _ hA4 _ hA0, hAA _ hA6 _ hA4, hAA _ hA4 _ hA6,
        hBB _ hB5 _ hB3, hBB _ hB3 _ hB5, hBB _ hB5 _ hB1, hBB _ hB1 _ hB5,
        hBB _ hB5 _ hxB, hBB _ hxB _ hB5, hBB _ hB3 _ hB1, hBB _ hB1 _ hB3,
        hBB _ hB3 _ hxB, hBB _ hxB _ hB3, hBB _ hB1 _ hxB, hBB _ hxB _ hB1]
  intro hfree
  exact ((isInducedSubgraphFree_iff H (pathGraph 8)).mp hfree).elim ⟨⟨f, hfinj⟩, hrel⟩

/-- **Attachment Lemma for $P_7$ on side `B`**: every `y ∈ B` is anticomplete to `emb`, complete
to `{emb 0, emb 2, emb 4, emb 6}`, or a path-twin of `emb 1`, `emb 3`, or `emb 5`. -/
private lemma attachment_pathSeven_right {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    (hnoP8 : G.IsInducedSubgraphFree (pathGraph 8))
    (hnoP8c : (G.bipartiteComplOn A B).IsInducedSubgraphFree (pathGraph 8))
    (emb : pathGraph 7 ↪g G) (h0A : emb 0 ∈ A) {y : V} (hyB : y ∈ B) :
    (∀ i : Fin 7, ¬ G.Adj y (emb i)) ∨
    (G.Adj y (emb 0) ∧ G.Adj y (emb 2) ∧ G.Adj y (emb 4) ∧ G.Adj y (emb 6)) ∨
    IsPathTwin emb 1 y ∨ IsPathTwin emb 3 y ∨ IsPathTwin emb 5 y := by
  have hside := emb_mem_side hbip emb (by decide) h0A
  have hnodd : ∀ i : Fin 7, i.val % 2 = 1 → ¬ G.Adj y (emb i) := fun i hi ↦
    hbip.not_adj_of_mem_right hyB ((hside i.val i.isLt).2 hi)
  have hrev_val : ∀ k : Fin 7, revEmb emb k = emb k.rev := fun k ↦ revEmb_apply emb k
  have h0A_rev : revEmb emb 0 ∈ A := by
    rw [hrev_val]; exact (hside 6 (by decide)).1 rfl
  by_cases h0 : G.Adj y (emb 0) <;> by_cases h2 : G.Adj y (emb 2) <;>
    by_cases h4 : G.Adj y (emb 4) <;> by_cases h6 : G.Adj y (emb 6)
  · exact Or.inr (Or.inl ⟨h0, h2, h4, h6⟩)
  · exfalso
    exact hno (skewStar_two_six_not_zero hbip (revEmb emb) (by decide)
      (by rw [hrev_val]; exact h6) (by rw [hrev_val]; exact h4) (by rw [hrev_val]; exact h0))
  · exfalso
    exact not_free_pathEight_bipartiteComplOn_of_026 hbip emb h0A hyB h0 h2 h4 h6 hnoP8c
  · refine Or.inr (Or.inr (Or.inl fun i ↦ ?_))
    fin_cases i <;> simp [pathGraph_adj, h0, h2, h4, h6,
      hnodd 1 rfl, hnodd 3 rfl, hnodd 5 rfl]
  · exfalso
    exact not_free_pathEight_bipartiteComplOn_of_026 hbip (revEmb emb) h0A_rev hyB
      (by rw [hrev_val]; exact h6) (by rw [hrev_val]; exact h4)
      (by rw [hrev_val]; exact h2) (by rw [hrev_val]; exact h0) hnoP8c
  · exfalso
    exact hno (skewStar_isolated hbip (revEmb emb) (a := 2) (by decide) (by decide)
      (by rw [hrev_val]; exact h4) (by rw [hrev_val]; exact h6) (by rw [hrev_val]; exact h2))
  · exfalso
    obtain ⟨k, hk4, hnotfree⟩ := not_free_even_cycle_of_gap_ge_six emb (a := 0) (b := 6)
      (by decide) (by decide) rfl h0 h6 fun c hc1 hc2 hc3 ↦ by
        have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact hnodd 1 rfl
        · exact h2
        · exact hnodd 3 rfl
        · exact h4
        · exact hnodd 5 rfl
    exact hnotfree (hnoC k hk4)
  · exfalso
    refine not_free_path_succ_of_adj_zero (by decide) emb h0 (fun i hi ↦ ?_) hnoP8
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hnodd 1 rfl
    · exact h2
    · exact hnodd 3 rfl
    · exact h4
    · exact hnodd 5 rfl
    · exact h6
  · exfalso
    exact hno (skewStar_two_six_not_zero hbip emb (by decide) h0 h2 h6)
  · refine Or.inr (Or.inr (Or.inr (Or.inl fun i ↦ ?_)))
    fin_cases i <;> simp [pathGraph_adj, h0, h2, h4, h6,
      hnodd 1 rfl, hnodd 3 rfl, hnodd 5 rfl]
  · exfalso
    exact hno (skewStar_isolated hbip emb (a := 2) (by decide) (by decide) h2 h0 h4)
  · exfalso
    exact hno (skewStar_isolated hbip emb (a := 2) (by decide) (by decide) h2 h0 h4)
  · refine Or.inr (Or.inr (Or.inr (Or.inr fun i ↦ ?_)))
    fin_cases i <;> simp [pathGraph_adj, h0, h2, h4, h6,
      hnodd 1 rfl, hnodd 3 rfl, hnodd 5 rfl]
  · exfalso
    exact hno (skewStar_isolated hbip (revEmb emb) (a := 2) (by decide) (by decide)
      (by rw [hrev_val]; exact h4) (by rw [hrev_val]; exact h6) (by rw [hrev_val]; exact h2))
  · exfalso
    refine not_free_path_succ_of_adj_zero (by decide) (revEmb emb)
      (by rw [hrev_val]; exact h6) (fun i hi ↦ ?_) hnoP8
    rw [hrev_val]
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hnodd 5 rfl
    · exact h4
    · exact hnodd 3 rfl
    · exact h2
    · exact hnodd 1 rfl
    · exact h0
  · refine Or.inl fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact hnodd 1 rfl
    · exact h2
    · exact hnodd 3 rfl
    · exact h4
    · exact hnodd 5 rfl
    · exact h6

/-- **Attachment Lemma for $P_7$ on side `A`**: every `x ∈ A` is anticomplete to `emb`, complete
to `{emb 1, emb 3, emb 5}`, or a path-twin of `emb 0`, `emb 2`, `emb 4`, or `emb 6`. -/
private lemma attachment_pathSeven_left {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hno : ¬ G.HasSkewStar)
    (emb : pathGraph 7 ↪g G) (h0A : emb 0 ∈ A) {x : V} (hxA : x ∈ A) :
    (∀ i : Fin 7, ¬ G.Adj x (emb i)) ∨
    (G.Adj x (emb 1) ∧ G.Adj x (emb 3) ∧ G.Adj x (emb 5)) ∨
    IsPathTwin emb 0 x ∨ IsPathTwin emb 2 x ∨ IsPathTwin emb 4 x ∨ IsPathTwin emb 6 x := by
  have hside := emb_mem_side hbip emb (by decide) h0A
  have hneven : ∀ i : Fin 7, i.val % 2 = 0 → ¬ G.Adj x (emb i) := fun i hi ↦
    hbip.not_adj_of_mem_left hxA ((hside i.val i.isLt).1 hi)
  by_cases h1 : G.Adj x (emb 1) <;> by_cases h3 : G.Adj x (emb 3) <;> by_cases h5 : G.Adj x (emb 5)
  · exact Or.inr (Or.inl ⟨h1, h3, h5⟩)
  · refine Or.inr (Or.inr (Or.inr (Or.inl fun i ↦ ?_)))
    fin_cases i <;> simp [pathGraph_adj, h1, h3, h5,
      hneven 0 rfl, hneven 2 rfl, hneven 4 rfl, hneven 6 rfl]
  · exfalso
    exact hno (skewStar_one_five hbip emb (by decide) h1 h5 h3)
  · refine Or.inr (Or.inr (Or.inl fun i ↦ ?_))
    fin_cases i <;> simp [pathGraph_adj, h1, h3, h5,
      hneven 0 rfl, hneven 2 rfl, hneven 4 rfl, hneven 6 rfl]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun i ↦ ?_))))
    fin_cases i <;> simp [pathGraph_adj, h1, h3, h5,
      hneven 0 rfl, hneven 2 rfl, hneven 4 rfl, hneven 6 rfl]
  · exfalso
    exact hno (skewStar_isolated hbip emb (a := 3) (by decide) (by decide) h3 h1 h5)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun i ↦ ?_))))
    fin_cases i <;> simp [pathGraph_adj, h1, h3, h5,
      hneven 0 rfl, hneven 2 rfl, hneven 4 rfl, hneven 6 rfl]
  · refine Or.inl fun i ↦ ?_
    fin_cases i
    · exact hneven 0 rfl
    · exact h1
    · exact hneven 2 rfl
    · exact h3
    · exact hneven 4 rfl
    · exact h5
    · exact hneven 6 rfl

/-- Any path-twin `y` of `emb 1` on an induced $P_7$ (`emb 0 ∈ A`) is a global false twin of
`emb 1` in `G`. -/
private lemma falseTwins_of_twin_one_pathSeven {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hno : ¬ G.HasSkewStar)
    (emb : pathGraph 7 ↪g G) (h0A : emb 0 ∈ A)
    {y : V} (hy : IsPathTwin emb 1 y) :
    ∀ x ∈ A, G.Adj y x ↔ G.Adj (emb 1) x := by
  intro x hxA
  rw [G.adj_comm, G.adj_comm (v := x)]
  have hy0 : G.Adj y (emb 0) := (hy 0).mpr (by rw [pathGraph_adj]; right; decide)
  have hy2 : G.Adj y (emb 2) := (hy 2).mpr (by rw [pathGraph_adj]; left; decide)
  have hy4 : ¬ G.Adj y (emb 4) := by rw [hy 4, pathGraph_adj]; decide
  have hy6 : ¬ G.Adj y (emb 6) := by rw [hy 6, pathGraph_adj]; decide
  have hv12 : G.Adj (emb 1) (emb 2) :=
    emb_adj emb (by decide : 1 < 7) (by decide : 2 < 7) (Or.inl rfl)
  have hv14 : ¬ G.Adj (emb 1) (emb 4) :=
    emb_not_adj emb (by decide : 1 < 7) (by decide : 4 < 7) (by decide) (by decide)
  rcases attachment_pathSeven_left hbip hno emb h0A hxA with
    hx0 | ⟨hx1, hx3, hx5⟩ | hxV0 | hxV2 | hxV4 | hxV6
  · refine ⟨fun hxy ↦ False.elim ?_, fun h ↦ False.elim (hx0 1 h)⟩
    exact hno (skewStar_twin_one_dist hbip emb (by decide) hy2 hy4 hv12 hv14
      hxy (hx0 1) (hx0 3) (hx0 5))
  · refine ⟨fun _ ↦ hx1, fun _ ↦ ?_⟩
    by_contra hxy
    exact hno (hasSkewStar_of_bipartite hbip
      (r := x) (a₁ := emb 3) (b₁ := emb 5) (b₂ := emb 6)
      (c₁ := emb 1) (c₂ := emb 0) (c₃ := y)
      hx3 hx5 hx1
      (emb_adj emb (by decide : 6 < 7) (by decide : 5 < 7) (Or.inr rfl))
      (emb_adj emb (by decide : 0 < 7) (by decide : 1 < 7) (Or.inl rfl))
      hy0.symm hxy
      (emb_not_adj emb (by decide : 6 < 7) (by decide : 3 < 7) (by decide) (by decide))
      (emb_not_adj emb (by decide : 6 < 7) (by decide : 1 < 7) (by decide) (by decide))
      (mt G.adj_symm hy6)
      (emb_not_adj emb (by decide : 0 < 7) (by decide : 3 < 7) (by decide) (by decide))
      (emb_not_adj emb (by decide : 0 < 7) (by decide : 5 < 7) (by decide) (by decide)))
  · have hx1 : G.Adj x (emb 1) := (hxV0 1).mpr (by rw [pathGraph_adj]; left; decide)
    refine ⟨fun _ ↦ hx1, fun _ ↦ ?_⟩
    by_contra hxy
    exact hno (skewStar_twin_one_dist hbip emb (by decide) hv12 hv14 hy2 hy4 hx1 hxy
      (mt (twin_adj_val hxV0 (by decide : 3 < 7)).mp (by decide))
      (mt (twin_adj_val hxV0 (by decide : 5 < 7)).mp (by decide)))
  · have hx1 : G.Adj x (emb 1) := (hxV2 1).mpr (by rw [pathGraph_adj]; right; decide)
    refine ⟨fun _ ↦ hx1, fun _ ↦ ?_⟩
    by_contra hxy
    let emb' := replaceEmb (by decide) emb 1 hy
    exact hno (skewStar_isolated hbip emb' (a := 3) (by decide) (by decide)
      (by rw [replaceEmb_val_ne (by decide) emb 1 hy (by decide) (by decide)]
          exact (twin_adj_val hxV2 (by decide)).mpr (by decide))
      (by rw [replaceEmb_val_eq (by decide) emb 1 hy (i := 3 - 2) (by decide) rfl]; exact hxy)
      (by rw [replaceEmb_val_ne (by decide) emb 1 hy (by decide) (by decide)]
          exact mt (twin_adj_val hxV2 (by decide)).mp (by decide)))
  · have hx1 : ¬ G.Adj x (emb 1) := by rw [hxV4 1, pathGraph_adj]; decide
    refine ⟨fun hxy ↦ False.elim ?_, fun h ↦ False.elim (hx1 h)⟩
    let emb'' := replaceEmb (by decide) emb 4 hxV4
    exact hno (skewStar_two_six_not_zero hbip (revEmb emb'') (by decide)
      (by rw [revEmb_val emb'' (by decide),
              replaceEmb_val_ne (by decide) emb 4 hxV4 (by decide) (by decide)]; exact hy6)
      (by rw [revEmb_val emb'' (by decide),
              replaceEmb_val_eq (by decide) emb 4 hxV4 (i := 7 - 1 - 2) (by decide) rfl]
          exact hxy.symm)
      (by rw [revEmb_val emb'' (by decide),
              replaceEmb_val_ne (by decide) emb 4 hxV4 (by decide) (by decide)]; exact hy0))
  · have hx1 : ¬ G.Adj x (emb 1) := by rw [hxV6 1, pathGraph_adj]; decide
    refine ⟨fun hxy ↦ False.elim ?_, fun h ↦ False.elim (hx1 h)⟩
    let emb' := replaceEmb (by decide) emb 1 hy
    exact hno (skewStar_one_five hbip emb' (x := x) (by decide)
      (by rw [replaceEmb_val_eq (by decide) emb 1 hy (i := 1) (by decide) rfl]; exact hxy)
      (by rw [replaceEmb_val_ne (by decide) emb 1 hy (by decide) (by decide)]
          exact (twin_adj_val hxV6 (by decide)).mpr (by decide))
      (by rw [replaceEmb_val_ne (by decide) emb 1 hy (by decide) (by decide)]
          exact mt (twin_adj_val hxV6 (by decide)).mp (by decide)))

/-- Helper for Theorem 2 assuming `emb 0 ∈ A`. -/
private lemma hasSameSideSymmDiffLE_two_of_pathSeven_aux {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    (hnoP8 : G.IsInducedSubgraphFree (pathGraph 8))
    (hnoP8c : (G.bipartiteComplOn A B).IsInducedSubgraphFree (pathGraph 8))
    (emb : pathGraph 7 ↪g G) (h0A : emb 0 ∈ A) :
    G.HasSameSideSymmDiffLE A B 2 := by
  have hside := emb_mem_side hbip emb (by decide) h0A
  by_cases hV1 : ∃ y ∈ B, y ≠ emb 1 ∧ IsPathTwin emb 1 y
  · rcases hV1 with ⟨y, hyB, hyne, hy⟩
    exact HasSameSideSymmDiffLE.of_falseTwins_right hbip hyne hyB
      ((hside 1 (by decide)).2 rfl)
      (falseTwins_of_twin_one_pathSeven hbip hno emb h0A hy)
  · by_cases hV5 : ∃ y ∈ B, y ≠ emb 5 ∧ IsPathTwin emb 5 y
    · rcases hV5 with ⟨y, hyB, hyne, hy⟩
      have h0A_rev : revEmb emb 0 ∈ A := by
        rw [revEmb_apply]; exact (hside 6 (by decide)).1 rfl
      have hy_rev : IsPathTwin (revEmb emb) 1 y := isPathTwin_rev hy
      have htw := falseTwins_of_twin_one_pathSeven hbip hno (revEmb emb) h0A_rev hy_rev
      rw [revEmb_apply] at htw
      exact HasSameSideSymmDiffLE.of_falseTwins_right hbip hyne hyB
        ((hside 5 (by decide)).2 rfl) htw
    · push Not at hV1 hV5
      rw [hasSameSideSymmDiffLE_def]
      refine ⟨emb 2, emb 4, fun h ↦ by have := emb.injective h; omega,
        Or.inl ⟨(hside 2 (by decide)).1 rfl, (hside 4 (by decide)).1 rfl⟩, ?_⟩
      let T : Set V := {emb 1, emb 5}
      have hTfin : T.Finite := (Set.finite_singleton _).insert _
      have hTcard : T.ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
      refine (symmDiffPair_le_of_subset_left hbip hTfin
        ((hside 2 (by decide)).1 rfl)
          ((hside 4 (by decide)).1 rfl) fun z hzB hdiff ↦ ?_).trans hTcard
      rw [G.adj_comm, G.adj_comm (u := emb ⟨4, by decide⟩)] at hdiff
      rcases attachment_pathSeven_right hbip hno hnoC hnoP8 hnoP8c emb h0A hzB with
        hz0 | ⟨_, hz2, hz4, _⟩ | hzV1 | hzV3 | hzV5
      · exact False.elim (hz0 4 (of_not_not (mt hdiff.mpr (hz0 2))))
      · exact False.elim (hdiff.mp hz2 hz4)
      · exact Or.inl (by_contra fun hne ↦ hV1 z hzB hne hzV1)
      · have hz2 : G.Adj z (emb 2) := (hzV3 2).mpr (by rw [pathGraph_adj]; right; decide)
        have hz4 : G.Adj z (emb 4) := (hzV3 4).mpr (by rw [pathGraph_adj]; left; decide)
        exact False.elim (hdiff.mp hz2 hz4)
      · exact Or.inr (by_contra fun hne ↦ hV5 z hzB hne hzV5)

/-- Every $(S_{1,2,3}, \{C_{2k} : k \ge 4\}, P_8)$-free bipartite graph whose bipartite
complement is also $P_8$-free and which contains an induced $P_7$ has two distinct same-side
vertices with neighborhood symmetric difference at most `2`. -/
theorem hasSameSideSymmDiffLE_two_of_skewStarFree_of_pathSeven
    {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (huniv : A ∪ B = Set.univ)
    (hno : ¬ G.HasSkewStar)
    (hnoC : ∀ k : ℕ, 4 ≤ k → G.IsInducedSubgraphFree (cycleGraph (2 * k)))
    (hnoP8 : G.IsInducedSubgraphFree (pathGraph 8))
    (hnoP8c : (G.bipartiteComplOn A B).IsInducedSubgraphFree (pathGraph 8))
    (hP7 : ¬ G.IsInducedSubgraphFree (pathGraph 7)) :
    G.HasSameSideSymmDiffLE A B 2 := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hP7
  obtain ⟨emb⟩ := hP7
  have h0mem : emb 0 ∈ A ∪ B := by rw [huniv]; trivial
  rcases h0mem with h0A | h0B
  · exact hasSameSideSymmDiffLE_two_of_pathSeven_aux hbip hno hnoC hnoP8 hnoP8c emb h0A
  · exact (hasSameSideSymmDiffLE_two_of_pathSeven_aux hbip.symm hno hnoC hnoP8
      (by rwa [bipartiteComplOn_comm]) emb h0B).symm

end PathSeven

end SimpleGraph
