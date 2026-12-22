module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteMarkedPartition

/-!
# Alternating Star-Covering Tail Decompositions

Foundational library for the alternating star-covering and co-covering tail decomposition
(`PaperLib.BipartiteGraph.TailCoverDecomposition`) of finite bipartite graphs avoiding oriented
star forests $n'\varUpsilon_k$ and bipartite-complemented star forests
$\overline{m''\Lambda_k}^{\mathrm{bip}}$.

Given a finite bipartite graph $G = (A, B, \mathcal{E})$ that is induced-$n'\varUpsilon_k$-free
and induced-$\overline{m''\Lambda_k}^{\mathrm{bip}}$-free (with $2 \le n$, $n', m'' \le n$,
$0 < k$, $(n - 1)k \le r$, and $kr + (n - 1)r \le d$), the alternating covering and co-covering
construction partitions $A$ and $B$ into $z \ge 1$ indexed bags satisfying the strict forward
degree and co-degree bounds (with parameter $d - 1$) together with the initial-step, general
superdiagonal, and diagonal covering and co-covering witnesses, inducing a
`PaperLib.BipartiteGraph.ForwardJoinTemplate` and $3nkd^2$-part partitions of the marked vertex
sets. All results use standard Lean axioms.

## Main definitions

- `PaperLib.BipartiteGraph.TailCoverDecomposition`: bundled residual-set partition with forward
  $(d - 1)$ degree/co-degree bounds and step witnesses, together with `toForwardJoinTemplate`,
  `ofEmptyBot`, `cons`, and `consEmptyTop`.

## Main results

- `PaperLib.BipartiteGraph.exists_active_tailCoverDecomposition`,
  `PaperLib.BipartiteGraph.exists_tailCoverDecomposition`,
  `PaperLib.BipartiteGraph.exists_full_tailCoverDecomposition`: existence of alternating tail cover
  decompositions on residual subsets and on the full vertex parts.
- `PaperLib.BipartiteGraph.exists_full_tailCoverDecomposition_and_marked_partitions`: combined
  existence of a full tail cover decomposition and $3nkd^2$-part $2\Lambda_{2d}$-free and
  $2\varUpsilon_{2d}$-free partitions of its marked top and bottom vertex sets.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section PrivateHelpers

variable {A B : Type*}

private lemma iUnion_ite_eq_biUnion {ι α : Type*} (p : ι → Prop) [DecidablePred p]
    (f : ι → Set α) : (⋃ h : ι, if p h then f h else ∅) = ⋃ (h : ι) (_ : p h), f h := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨h, hx⟩ ↦ by split_ifs at hx with hp; exacts [⟨h, hp, hx⟩, False.elim hx],
    fun ⟨h, hp, hx⟩ ↦ ⟨h, by simp [hp, hx]⟩⟩

private lemma exists_min_degree_bot (G : BipartiteGraph A B)
    (A_rem : Set A) {B_rem : Set B} (hB : B_rem.Nonempty) :
    ∃ b ∈ B_rem, ∀ y ∈ B_rem,
      (G.botNeighborSet b ∩ A_rem).ncard ≤ (G.botNeighborSet y ∩ A_rem).ncard := by
  classical
  have hex : ∃ m : ℕ, ∃ b ∈ B_rem, (G.botNeighborSet b ∩ A_rem).ncard = m :=
    let ⟨b₀, hb₀⟩ := hB; ⟨_, b₀, hb₀, rfl⟩
  obtain ⟨b, hbB, hbm⟩ := Nat.find_spec hex
  exact ⟨b, hbB, fun y hy ↦ hbm ▸ Nat.find_min' hex ⟨y, hy, rfl⟩⟩

private lemma pairwise_disjoint_finCases {α : Type*} {z : ℕ} {S S₀ : Set α} {f : Fin z → Set α}
    (hf_disj : Pairwise (fun i j ↦ Disjoint (f i) (f j)))
    (hf_union : (⋃ i : Fin z, f i) = S \ S₀) :
    Pairwise (fun i j : Fin (z + 1) ↦
      Disjoint (Fin.cases S₀ f i : Set α) (Fin.cases S₀ f j : Set α)) := by
  intro i₁ i₂ hne
  induction i₁ using Fin.cases with
  | zero =>
    induction i₂ using Fin.cases with
    | zero => exact False.elim (hne rfl)
    | succ j₂ =>
      exact Disjoint.symm (Set.disjoint_of_subset_left
        ((Set.subset_iUnion f j₂).trans hf_union.subset) disjoint_sdiff_self_left)
  | succ j₁ =>
    induction i₂ using Fin.cases with
    | zero =>
      exact Set.disjoint_of_subset_left
        ((Set.subset_iUnion f j₁).trans hf_union.subset) disjoint_sdiff_self_left
    | succ j₂ => exact hf_disj (fun h ↦ hne (congrArg Fin.succ h))

private lemma iUnion_finCases_shift {α : Type*} {z : ℕ} (S₀ : Set α) (f : Fin z → Set α)
    (p : ℕ → Prop) :
    (⋃ (h : Fin (z + 1)) (_ : 0 < h.val ∧ p (h.val - 1)), (Fin.cases S₀ f h : Set α)) =
      ⋃ (h' : Fin z) (_ : p h'.val), f h' := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h, ⟨hpos, hp⟩, hx⟩
    induction h using Fin.cases with
    | zero => rw [Fin.val_zero] at hpos; omega
    | succ h' => exact ⟨h', by simpa using hp, hx⟩
  · rintro ⟨h', hp, hx⟩
    exact ⟨h'.succ, ⟨Fin.succ_pos h', by simpa using hp⟩, hx⟩

private lemma iUnion_finCases_sdiff {α : Type*} {z : ℕ} {S S₀ : Set α} {f : Fin z → Set α}
    (hS₀ : S₀ ⊆ S) (hf_union : (⋃ i : Fin z, f i) = S \ S₀) :
    (⋃ i : Fin (z + 1), (Fin.cases S₀ f i : Set α)) = S := by
  have h_eq : (⋃ i : Fin (z + 1), (Fin.cases S₀ f i : Set α)) = S₀ ∪ ⋃ j : Fin z, f j := by
    ext x; simp [Fin.exists_fin_succ]
  rw [h_eq, hf_union, Set.union_sdiff_cancel hS₀]

private lemma ncard_sdiff_le_sub_one_of_subset {α : Type*} [Finite α]
    {S U T W : Set α} {M : ℕ}
    (hsub : S \ U ⊆ T \ W) (hWT : W ⊆ T) (hT : T.ncard = M) (hW : 1 ≤ W.ncard) :
    (S \ U).ncard ≤ M - 1 := by
  have h1 : (S \ U).ncard ≤ (T \ W).ncard := Set.ncard_le_ncard hsub
  have h2 : (T \ W).ncard + W.ncard = M := (Set.ncard_sdiff_add_ncard_of_subset hWT).trans hT
  omega

private lemma isBotDCoJoined_of_sdiff_le [Finite A] {G : BipartiteGraph A B}
    {n k r d : ℕ} (hn : 2 ≤ n) (hr : 0 < r) (hd : k * r + (n - 1) * r ≤ d)
    {A_rem Ai_plus Ai : Set A} {Bi : Set B}
    (hP2 : ∀ b ∈ Bi, (G.botNeighborSet b ∩ (A_rem \ Ai_plus)).ncard ≤ k * r)
    (hsdiff : (Ai_plus \ Ai).ncard ≤ (n - 1) * r - 1) :
    IsBotDCoJoined G (d - 1) Bi (A_rem \ Ai) := by
  rw [isBotDCoJoined_iff]
  intro b hb
  have h_sub :
      G.botNeighborSet b ∩ (A_rem \ Ai) ⊆
        (G.botNeighborSet b ∩ (A_rem \ Ai_plus)) ∪ (Ai_plus \ Ai) := by
    intro a ⟨hab, ha_rem, ha_not_Ai⟩
    by_cases ha_plus : a ∈ Ai_plus
    · exact Set.mem_union_right _ ⟨ha_plus, ha_not_Ai⟩
    · exact Set.mem_union_left _ ⟨hab, ha_rem, ha_plus⟩
  have h_le : (G.botNeighborSet b ∩ (A_rem \ Ai)).ncard ≤ k * r + ((n - 1) * r - 1) :=
    (Set.ncard_le_ncard h_sub).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hP2 b hb) hsdiff))
  have h_pos : 1 ≤ (n - 1) * r := Nat.mul_pos (by omega) hr
  exact h_le.trans (by omega)

private lemma isTopDJoined_of_sdiff_le [Finite B] {G : BipartiteGraph A B}
    {n k r d : ℕ} (hn : 2 ≤ n) (hr : 0 < r) (hd : k * r + (n - 1) * r ≤ d)
    {Ai : Set A} {B_after Bnext_plus Bnext : Set B}
    (hP4 : ∀ a ∈ Ai, ((B_after \ Bnext_plus) \ G.topNeighborSet a).ncard ≤ k * r)
    (hsdiff : (Bnext_plus \ Bnext).ncard ≤ (n - 1) * r - 1) :
    IsTopDJoined G (d - 1) Ai (B_after \ Bnext) := by
  rw [isTopDJoined_iff]
  intro a ha
  have h_sub :
      (B_after \ Bnext) \ G.topNeighborSet a ⊆
        ((B_after \ Bnext_plus) \ G.topNeighborSet a) ∪ (Bnext_plus \ Bnext) := by
    intro b ⟨⟨hb_after, hb_not_next⟩, hb_not_adj⟩
    by_cases hb_plus : b ∈ Bnext_plus
    · exact Set.mem_union_right _ ⟨hb_plus, hb_not_next⟩
    · exact Set.mem_union_left _ ⟨⟨hb_after, hb_plus⟩, hb_not_adj⟩
  have h_le : ((B_after \ Bnext) \ G.topNeighborSet a).ncard ≤ k * r + ((n - 1) * r - 1) :=
    (Set.ncard_le_ncard h_sub).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hP4 a ha) hsdiff))
  have h_pos : 1 ≤ (n - 1) * r := Nat.mul_pos (by omega) hr
  exact h_le.trans (by omega)

private lemma topSetNeighborSet_compl_swap_compl (G : BipartiteGraph A B) (T : Set B) :
    topSetNeighborSet G.compl.swap.compl T = botSetNeighborSet G T := by
  rw [swap_compl, compl_compl, topSetNeighborSet_swap]

end PrivateHelpers

section TailCoverDecompositions

variable {A B : Type*}

/-- Residual-set decomposition produced by the alternating star-covering and co-covering
procedure on vertex subsets $A_{\mathrm{rem}} \subseteq A$ and $B_{\mathrm{rem}} \subseteq B$:
pairwise-disjoint indexed bag partitions $A_{\mathrm{rem}} = \bigcup_{i=0}^{z-1} A_i$ and
$B_{\mathrm{rem}} = \bigcup_{i=0}^{z-1} B_i$, an initial-step index subset
$I \subseteq \{0, \dots, z - 1\}$, strict forward $(d - 1)$ co-degree and degree bounds, and
initial-step, general superdiagonal, and diagonal covering/co-covering witnesses. -/
@[ext]
structure TailCoverDecomposition (G : BipartiteGraph A B) (A_rem : Set A) (B_rem : Set B)
    (z n k r d : ℕ) where
  /-- The indexed partition $A_0, \dots, A_{z-1}$ of $A_{\mathrm{rem}}$. -/
  bagA : Fin z → Set A
  /-- The indexed partition $B_0, \dots, B_{z-1}$ of $B_{\mathrm{rem}}$. -/
  bagB : Fin z → Set B
  /-- The set $I \subseteq \{0, \dots, z - 1\}$ of initial-step bag indices. -/
  indexSet : Set (Fin z)
  /-- The top bags $A_i$ are pairwise disjoint. -/
  pairwise_disjoint_bagA : Pairwise (fun i j ↦ Disjoint (bagA i) (bagA j))
  /-- The top bags $A_i$ cover $A_{\mathrm{rem}}$. -/
  iUnion_bagA : (⋃ i : Fin z, bagA i) = A_rem
  /-- The bottom bags $B_i$ are pairwise disjoint. -/
  pairwise_disjoint_bagB : Pairwise (fun i j ↦ Disjoint (bagB i) (bagB j))
  /-- The bottom bags $B_i$ cover $B_{\mathrm{rem}}$. -/
  iUnion_bagB : (⋃ i : Fin z, bagB i) = B_rem
  /-- Strict forward co-degree bound: every vertex in $A_i$ has at most $d - 1$ non-neighbors in
  $\bigcup_{h \ge i + 2} B_h$. -/
  top_dJoined_sub_one : ∀ i : Fin z,
    IsTopDJoined G (d - 1) (bagA i) (⋃ h : Fin z, if i.val + 2 ≤ h.val then bagB h else ∅)
  /-- Strict forward degree bound: every vertex in $B_i$ has at most $d - 1$ neighbors in
  $\bigcup_{h > i} A_h$. -/
  bot_dCoJoined_sub_one : ∀ i : Fin z,
    IsBotDCoJoined G (d - 1) (bagB i) (⋃ h : Fin z, if i.val < h.val then bagA h else ∅)
  /-- Initial-step covering witness for $i \in I$ and $j = i + 1$. -/
  initial_step : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ indexSet →
    ∃ (b : B) (A_after : Set A),
      bagA i ⊆ G.botNeighborSet b ∩ A_after ∧
      IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) (bagB j) ∧
      ∀ y ∈ bagB j,
        (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard
  /-- General-case superdiagonal co-covering witness for $i \notin I$ and $j = i + 1$. -/
  general_superdiag_step : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ indexSet →
    ∃ (Acc : Set A) (Bi_plus Bi_prime : Set B),
      Bi_prime.ncard ≤ (n - 1) * r ∧
      IsTopRCovered G r Bi_prime (bagA i) ∧
      (Bi_plus ∩ bagB j).ncard ≤ (n - 1) * r ∧
      Acc.ncard ≤ n - 1 ∧
      (∀ a ∈ Acc, ((bagB j \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
      (∀ F ⊆ Bi_prime, F.ncard = r → ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard)
  /-- Diagonal-bag witness for each $i \in \{0, \dots, z - 1\}$. -/
  diag_step : ∀ i : Fin z,
    G.IsJoined (bagA i) (bagB i) ∨
    ∃ (Bcc : Set B) (A_prev_plus A_prev_prime : Set A),
      A_prev_prime.ncard ≤ (n - 1) * r ∧
      IsBotRCoCovered G r A_prev_prime (bagB i) ∧
      (A_prev_plus ∩ bagA i).ncard ≤ (n - 1) * r ∧
      Bcc.ncard ≤ n - 1 ∧
      (∀ b ∈ Bcc, ((bagA i \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
      (∀ F ⊆ A_prev_prime, F.ncard = r →
        ∃ v ∈ Bcc, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard)

namespace TailCoverDecomposition

/-- Convert a full-graph `TailCoverDecomposition` on `Set.univ` and `Set.univ` into its
underlying `ForwardJoinTemplate` with parameter $d$. -/
def toForwardJoinTemplate {G : BipartiteGraph A B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    ForwardJoinTemplate G z d where
  bagA := T.bagA
  bagB := T.bagB
  pairwise_disjoint_bagA := T.pairwise_disjoint_bagA
  iUnion_bagA := T.iUnion_bagA
  pairwise_disjoint_bagB := T.pairwise_disjoint_bagB
  iUnion_bagB := T.iUnion_bagB
  top_dJoined i := (T.top_dJoined_sub_one i).mono_nat (Nat.sub_le d 1)
  bot_dCoJoined i := (T.bot_dCoJoined_sub_one i).mono_nat (Nat.sub_le d 1)

@[simp] lemma toForwardJoinTemplate_bagA {G : BipartiteGraph A B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    T.toForwardJoinTemplate.bagA = T.bagA := by rfl

@[simp] lemma toForwardJoinTemplate_bagB {G : BipartiteGraph A B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G Set.univ Set.univ z n k r d) :
    T.toForwardJoinTemplate.bagB = T.bagB := by rfl

/-- Bounded-union form of `TailCoverDecomposition.top_dJoined_sub_one`. -/
lemma top_dJoined_sub_one_biUnion {G : BipartiteGraph A B} {A_rem : Set A} {B_rem : Set B}
    {z n k r d : ℕ} (T : TailCoverDecomposition G A_rem B_rem z n k r d) (i : Fin z) :
    IsTopDJoined G (d - 1) (T.bagA i) (⋃ (h : Fin z) (_ : i.val + 2 ≤ h.val), T.bagB h) := by
  simpa only [← iUnion_ite_eq_biUnion] using T.top_dJoined_sub_one i

/-- Bounded-union form of `TailCoverDecomposition.bot_dCoJoined_sub_one`. -/
lemma bot_dCoJoined_sub_one_biUnion {G : BipartiteGraph A B} {A_rem : Set A} {B_rem : Set B}
    {z n k r d : ℕ} (T : TailCoverDecomposition G A_rem B_rem z n k r d) (i : Fin z) :
    IsBotDCoJoined G (d - 1) (T.bagB i) (⋃ (h : Fin z) (_ : i.val < h.val), T.bagA h) := by
  simpa only [← iUnion_ite_eq_biUnion] using T.bot_dCoJoined_sub_one i

/-- Base-case termination when $B_{\mathrm{rem}} = \emptyset$: a single bag pair
$(A_{\mathrm{rem}}, \emptyset)$ with $z = 1$ and $I = \emptyset$. -/
def ofEmptyBot (G : BipartiteGraph A B) (A_rem : Set A) (n k r d : ℕ) :
    TailCoverDecomposition G A_rem ∅ 1 n k r d where
  bagA := fun _ ↦ A_rem
  bagB := fun _ ↦ ∅
  indexSet := ∅
  pairwise_disjoint_bagA i j hij := False.elim (hij (Subsingleton.elim i j))
  iUnion_bagA := by ext a; simp
  pairwise_disjoint_bagB i j hij := False.elim (hij (Subsingleton.elim i j))
  iUnion_bagB := by ext b; simp
  top_dJoined_sub_one _ := by rw [isTopDJoined_iff]; intro _ _; simp
  bot_dCoJoined_sub_one _ := by rw [isBotDCoJoined_iff]; intro _ hb; exact False.elim hb
  initial_step i j hij _ := by
    have := congrArg Fin.val (Subsingleton.elim i j); omega
  general_superdiag_step i j hij _ := by
    have := congrArg Fin.val (Subsingleton.elim i j); omega
  diag_step _ := Or.inl (G.isJoined_empty_right A_rem)

@[simp] lemma ofEmptyBot_bagA (G : BipartiteGraph A B) (A_rem : Set A) (n k r d : ℕ)
    (i : Fin 1) : (ofEmptyBot G A_rem n k r d).bagA i = A_rem := by rfl

@[simp] lemma ofEmptyBot_bagB (G : BipartiteGraph A B) (A_rem : Set A) (n k r d : ℕ)
    (i : Fin 1) : (ofEmptyBot G A_rem n k r d).bagB i = ∅ := by rfl

@[simp] lemma ofEmptyBot_indexSet (G : BipartiteGraph A B) (A_rem : Set A) (n k r d : ℕ) :
    (ofEmptyBot G A_rem n k r d).indexSet = ∅ := by rfl

/-- Prepend a single bag pair $(A_0, B_0)$ (with $A_0 \subseteq A_{\mathrm{rem}}$ and
$B_0 \subseteq B_{\mathrm{rem}}$) to a tail cover decomposition $T$ of
$(A_{\mathrm{rem}} \setminus A_0, B_{\mathrm{rem}} \setminus B_0)$. -/
def cons [Finite B] {G : BipartiteGraph A B}
    {A_rem A₀ : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ A₀) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hA₀ : A₀ ⊆ A_rem) (hB₀ : B₀ ⊆ B_rem) (b₀_mem : Bool)
    (h_bot_dCoJoined : IsBotDCoJoined G (d - 1) B₀ (A_rem \ A₀))
    (h_top_dJoined : IsTopDJoined G (d - 1) A₀ ((B_rem \ B₀) \ T.bagB ⟨0, hz⟩))
    (h_diag₀ :
      G.IsJoined A₀ B₀ ∨
      ∃ (Bcc : Set B) (A_prev_plus A_prev_prime : Set A),
        A_prev_prime.ncard ≤ (n - 1) * r ∧
        IsBotRCoCovered G r A_prev_prime B₀ ∧
        (A_prev_plus ∩ A₀).ncard ≤ (n - 1) * r ∧
        Bcc.ncard ≤ n - 1 ∧
        (∀ b ∈ Bcc, ((A₀ \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
        (∀ F ⊆ A_prev_prime, F.ncard = r →
          ∃ v ∈ Bcc, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard))
    (h_init₀ : b₀_mem = true →
      ∃ (b : B) (A_after : Set A),
        A₀ ⊆ G.botNeighborSet b ∩ A_after ∧
        IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) (T.bagB ⟨0, hz⟩) ∧
        ∀ y ∈ T.bagB ⟨0, hz⟩,
          (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard)
    (h_gen₀ : b₀_mem = false →
      ∃ (Acc : Set A) (Bi_plus Bi_prime : Set B),
        Bi_prime.ncard ≤ (n - 1) * r ∧
        IsTopRCovered G r Bi_prime A₀ ∧
        (Bi_plus ∩ T.bagB ⟨0, hz⟩).ncard ≤ (n - 1) * r ∧
        Acc.ncard ≤ n - 1 ∧
        (∀ a ∈ Acc, ((T.bagB ⟨0, hz⟩ \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
        (∀ F ⊆ Bi_prime, F.ncard = r → ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard)) :
    TailCoverDecomposition G A_rem B_rem (z + 1) n k r d where
  bagA := Fin.cases A₀ T.bagA
  bagB := Fin.cases B₀ T.bagB
  indexSet := {i : Fin (z + 1) | Fin.cases (b₀_mem = true) (fun j ↦ j ∈ T.indexSet) i}
  pairwise_disjoint_bagA :=
    pairwise_disjoint_finCases T.pairwise_disjoint_bagA T.iUnion_bagA
  iUnion_bagA := iUnion_finCases_sdiff hA₀ T.iUnion_bagA
  pairwise_disjoint_bagB :=
    pairwise_disjoint_finCases T.pairwise_disjoint_bagB T.iUnion_bagB
  iUnion_bagB := iUnion_finCases_sdiff hB₀ T.iUnion_bagB
  top_dJoined_sub_one i := by
    rw [isTopDJoined_iff]
    intro a ha
    rw [iUnion_ite_eq_biUnion]
    induction i using Fin.cases with
    | zero =>
      dsimp only [Fin.cases_zero] at ha
      refine (Set.ncard_le_ncard (Set.sdiff_subset_sdiff ?_ Set.Subset.rfl)).trans
        ((isTopDJoined_iff _ _ _ _).mp h_top_dJoined a ha)
      intro b hb; rcases Set.mem_iUnion₂.mp hb with ⟨h, hge, hbh⟩
      induction h using Fin.cases with
      | zero => rw [Fin.val_zero] at hge; omega
      | succ j =>
        dsimp only [Fin.cases_succ] at hbh
        have hj_ne : j ≠ ⟨0, hz⟩ := fun heq ↦ by
          have hj0 : j.val = 0 := congrArg Fin.val heq
          rw [Fin.val_zero, Fin.val_succ, hj0] at hge; omega
        exact ⟨((Set.subset_iUnion T.bagB j).trans T.iUnion_bagB.subset) hbh,
          Set.disjoint_left.mp (T.pairwise_disjoint_bagB hj_ne) hbh⟩
    | succ j =>
      dsimp only [Fin.cases_succ] at ha
      have h_eq :
          (⋃ (h : Fin (z + 1)) (_ : (Fin.succ j).val + 2 ≤ h.val), Fin.cases B₀ T.bagB h) =
            ⋃ (h' : Fin z) (_ : j.val + 2 ≤ h'.val), T.bagB h' := by
        rw [← iUnion_finCases_shift B₀ T.bagB (fun n ↦ j.val + 2 ≤ n)]
        ext b; simp only [Set.mem_iUnion, exists_prop, Fin.val_succ]
        exact exists_congr fun h ↦ and_congr_left fun _ ↦ by omega
      rw [h_eq]; exact (isTopDJoined_iff _ _ _ _).mp (T.top_dJoined_sub_one_biUnion j) a ha
  bot_dCoJoined_sub_one i := by
    rw [isBotDCoJoined_iff]
    intro b hb
    rw [iUnion_ite_eq_biUnion]
    induction i using Fin.cases with
    | zero =>
      dsimp only [Fin.cases_zero] at hb
      have h_eq :
          (⋃ (h : Fin (z + 1)) (_ : (0 : Fin (z + 1)).val < h.val), Fin.cases A₀ T.bagA h) =
            A_rem \ A₀ :=
        Eq.trans (by simpa using iUnion_finCases_shift A₀ T.bagA (fun _ ↦ True)) T.iUnion_bagA
      rw [h_eq]; exact (isBotDCoJoined_iff _ _ _ _).mp h_bot_dCoJoined b hb
    | succ j =>
      dsimp only [Fin.cases_succ] at hb
      have h_eq :
          (⋃ (h : Fin (z + 1)) (_ : (Fin.succ j).val < h.val), Fin.cases A₀ T.bagA h) =
            ⋃ (h' : Fin z) (_ : j.val < h'.val), T.bagA h' := by
        rw [← iUnion_finCases_shift A₀ T.bagA (fun n ↦ j.val < n)]
        ext a; simp only [Set.mem_iUnion, exists_prop, Fin.val_succ]
        exact exists_congr fun h ↦ and_congr_left fun _ ↦ by omega
      rw [h_eq]; exact (isBotDCoJoined_iff _ _ _ _).mp (T.bot_dCoJoined_sub_one_biUnion j) b hb
  initial_step i j hij hi := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rw [Fin.val_zero] at hij; omega
      | succ j' =>
        have hj' : j' = ⟨0, hz⟩ := Fin.ext (by simp at hij; omega)
        subst hj'; exact h_init₀ hi
    | succ i' =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j' => exact T.initial_step i' j' (by simp at hij; omega) hi
  general_superdiag_step i j hij hi := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rw [Fin.val_zero] at hij; omega
      | succ j' =>
        have hj' : j' = ⟨0, hz⟩ := Fin.ext (by simp at hij; omega)
        subst hj'; exact h_gen₀ (Bool.eq_false_iff.mpr hi)
    | succ i' =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j' => exact T.general_superdiag_step i' j' (by simp at hij; omega) hi
  diag_step i := Fin.cases h_diag₀ T.diag_step i

@[simp] lemma cons_bagA [Finite B] {G : BipartiteGraph A B}
    {A_rem A₀ : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ A₀) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hA₀ : A₀ ⊆ A_rem) (hB₀ : B₀ ⊆ B_rem) (b₀_mem : Bool)
    (h_bot : IsBotDCoJoined G (d - 1) B₀ (A_rem \ A₀))
    (h_top : IsTopDJoined G (d - 1) A₀ ((B_rem \ B₀) \ T.bagB ⟨0, hz⟩))
    (h_diag :
      G.IsJoined A₀ B₀ ∨
      ∃ (Bcc : Set B) (A_prev_plus A_prev_prime : Set A),
        A_prev_prime.ncard ≤ (n - 1) * r ∧
        IsBotRCoCovered G r A_prev_prime B₀ ∧
        (A_prev_plus ∩ A₀).ncard ≤ (n - 1) * r ∧
        Bcc.ncard ≤ n - 1 ∧
        (∀ b ∈ Bcc, ((A₀ \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
        (∀ F ⊆ A_prev_prime, F.ncard = r →
          ∃ v ∈ Bcc, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard))
    (h_init : b₀_mem = true →
      ∃ (b : B) (A_after : Set A),
        A₀ ⊆ G.botNeighborSet b ∩ A_after ∧
        IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) (T.bagB ⟨0, hz⟩) ∧
        ∀ y ∈ T.bagB ⟨0, hz⟩,
          (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard)
    (h_gen : b₀_mem = false →
      ∃ (Acc : Set A) (Bi_plus Bi_prime : Set B),
        Bi_prime.ncard ≤ (n - 1) * r ∧
        IsTopRCovered G r Bi_prime A₀ ∧
        (Bi_plus ∩ T.bagB ⟨0, hz⟩).ncard ≤ (n - 1) * r ∧
        Acc.ncard ≤ n - 1 ∧
        (∀ a ∈ Acc, ((T.bagB ⟨0, hz⟩ \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
        (∀ F ⊆ Bi_prime, F.ncard = r → ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard))
    (i : Fin (z + 1)) :
    (T.cons hz hA₀ hB₀ b₀_mem h_bot h_top h_diag h_init h_gen).bagA i = Fin.cases A₀ T.bagA i :=
  by rfl

@[simp] lemma cons_bagB [Finite B] {G : BipartiteGraph A B}
    {A_rem A₀ : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ A₀) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hA₀ : A₀ ⊆ A_rem) (hB₀ : B₀ ⊆ B_rem) (b₀_mem : Bool)
    (h_bot : IsBotDCoJoined G (d - 1) B₀ (A_rem \ A₀))
    (h_top : IsTopDJoined G (d - 1) A₀ ((B_rem \ B₀) \ T.bagB ⟨0, hz⟩))
    (h_diag :
      G.IsJoined A₀ B₀ ∨
      ∃ (Bcc : Set B) (A_prev_plus A_prev_prime : Set A),
        A_prev_prime.ncard ≤ (n - 1) * r ∧
        IsBotRCoCovered G r A_prev_prime B₀ ∧
        (A_prev_plus ∩ A₀).ncard ≤ (n - 1) * r ∧
        Bcc.ncard ≤ n - 1 ∧
        (∀ b ∈ Bcc, ((A₀ \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
        (∀ F ⊆ A_prev_prime, F.ncard = r →
          ∃ v ∈ Bcc, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard))
    (h_init : b₀_mem = true →
      ∃ (b : B) (A_after : Set A),
        A₀ ⊆ G.botNeighborSet b ∩ A_after ∧
        IsBotRCoCovered G r (G.botNeighborSet b ∩ A_after) (T.bagB ⟨0, hz⟩) ∧
        ∀ y ∈ T.bagB ⟨0, hz⟩,
          (G.botNeighborSet b ∩ A_after).ncard ≤ (G.botNeighborSet y ∩ A_after).ncard)
    (h_gen : b₀_mem = false →
      ∃ (Acc : Set A) (Bi_plus Bi_prime : Set B),
        Bi_prime.ncard ≤ (n - 1) * r ∧
        IsTopRCovered G r Bi_prime A₀ ∧
        (Bi_plus ∩ T.bagB ⟨0, hz⟩).ncard ≤ (n - 1) * r ∧
        Acc.ncard ≤ n - 1 ∧
        (∀ a ∈ Acc, ((T.bagB ⟨0, hz⟩ \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
        (∀ F ⊆ Bi_prime, F.ncard = r → ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard))
    (i : Fin (z + 1)) :
    (T.cons hz hA₀ hB₀ b₀_mem h_bot h_top h_diag h_init h_gen).bagB i = Fin.cases B₀ T.bagB i :=
  by rfl

/-- Prepend a bag pair $(\emptyset, B_0)$ with an empty top bag $A_0 = \emptyset$ to a tail cover
decomposition $T$ of $(A_{\mathrm{rem}}, B_{\mathrm{rem}} \setminus B_0)$, used when the active
co-covered or covered subset has cardinality strictly below $(n - 1)r$. -/
def consEmptyTop [Finite B] {G : BipartiteGraph A B}
    {A_rem : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ ∅) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hr : 0 < r) (hB₀ : B₀ ⊆ B_rem)
    (h_bot_dCoJoined : IsBotDCoJoined G (d - 1) B₀ (A_rem \ ∅)) :
    TailCoverDecomposition G A_rem B_rem (z + 1) n k r d :=
  T.cons hz (Set.empty_subset A_rem) hB₀ false h_bot_dCoJoined
    (isTopDJoined_empty_left G (d - 1) _) (Or.inl (G.isJoined_empty_left B₀))
    (fun h ↦ Bool.noConfusion h)
    (fun _ ↦ ⟨∅, ∅, ∅, by simp,
      by rw [isTopRCovered_def]; intro _ ha; exact False.elim ha,
      by simp, by simp, fun _ ha ↦ False.elim ha, fun F hF hF_card ↦ by
        rw [Set.subset_empty_iff.mp hF, Set.ncard_empty] at hF_card; omega⟩)

@[simp] lemma consEmptyTop_bagA_zero [Finite B] {G : BipartiteGraph A B}
    {A_rem : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ ∅) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hr : 0 < r) (hB₀ : B₀ ⊆ B_rem)
    (h : IsBotDCoJoined G (d - 1) B₀ (A_rem \ ∅)) :
    (T.consEmptyTop hz hr hB₀ h).bagA 0 = ∅ := by rfl

@[simp] lemma consEmptyTop_bagB_zero [Finite B] {G : BipartiteGraph A B}
    {A_rem : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ ∅) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hr : 0 < r) (hB₀ : B₀ ⊆ B_rem)
    (h : IsBotDCoJoined G (d - 1) B₀ (A_rem \ ∅)) :
    (T.consEmptyTop hz hr hB₀ h).bagB 0 = B₀ := by rfl

@[simp] lemma consEmptyTop_bagA_succ [Finite B] {G : BipartiteGraph A B}
    {A_rem : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ ∅) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hr : 0 < r) (hB₀ : B₀ ⊆ B_rem)
    (h : IsBotDCoJoined G (d - 1) B₀ (A_rem \ ∅)) (j : Fin z) :
    (T.consEmptyTop hz hr hB₀ h).bagA j.succ = T.bagA j := by rfl

@[simp] lemma consEmptyTop_bagB_succ [Finite B] {G : BipartiteGraph A B}
    {A_rem : Set A} {B_rem B₀ : Set B} {z n k r d : ℕ}
    (T : TailCoverDecomposition G (A_rem \ ∅) (B_rem \ B₀) z n k r d)
    (hz : 0 < z) (hr : 0 < r) (hB₀ : B₀ ⊆ B_rem)
    (h : IsBotDCoJoined G (d - 1) B₀ (A_rem \ ∅)) (j : Fin z) :
    (T.consEmptyTop hz hr hB₀ h).bagB j.succ = T.bagB j := by rfl

end TailCoverDecomposition

private lemma exists_cons_active [Finite A] [Finite B] {G : BipartiteGraph A B}
    {A_rem Ai_plus Ai_prime Ai : Set A} {B_rem Bi Bnext_plus : Set B}
    {z₁ n k r d : ℕ}
    (T₁ : TailCoverDecomposition G (A_rem \ Ai) (B_rem \ Bi) z₁ n k r d)
    (hz₁ : 0 < z₁) (hn : 2 ≤ n) (hr : 0 < r) (hd : k * r + (n - 1) * r ≤ d)
    (hBi_sub : Bi ⊆ B_rem) (hAi_sub : Ai_plus ⊆ A_rem)
    (hAi_sub_plus : Ai ⊆ Ai_plus) (hAp_sub : Ai_prime ⊆ Ai_plus)
    (hP2 : ∀ b ∈ Bi, (G.botNeighborSet b ∩ (A_rem \ Ai_plus)).ncard ≤ k * r)
    (hAi_sdiff : (Ai_plus \ Ai).ncard ≤ (n - 1) * r - 1)
    (hP4 : ∀ a ∈ Ai, (((B_rem \ Bi) \ Bnext_plus) \ G.topNeighborSet a).ncard ≤ k * r)
    (hBnext_sub_rem : Bnext_plus ⊆ B_rem \ Bi)
    (hBnext_rco : IsBotRCoCovered G r Ai_prime Bnext_plus)
    (hT₁_sub : T₁.bagB ⟨0, hz₁⟩ ⊆ Bnext_plus)
    (hT₁_sdiff : (Bnext_plus \ T₁.bagB ⟨0, hz₁⟩).ncard ≤ (n - 1) * r - 1)
    (h_diag :
      G.IsJoined Ai_plus Bi ∨
      ∃ (Bcc_prev : Set B) (A_prev_plus A_prev_prime : Set A),
        A_prev_prime.ncard ≤ (n - 1) * r ∧
        IsBotRCoCovered G r A_prev_prime Bi ∧
        (A_prev_plus ∩ A_rem).ncard ≤ (n - 1) * r ∧
        Bcc_prev.ncard ≤ n - 1 ∧
        (∀ b ∈ Bcc_prev, ((A_rem \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
        (∀ F ⊆ A_prev_prime, F.ncard = r →
          ∃ v ∈ Bcc_prev, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard))
    (h_super :
      (∃ b : B, Ai_plus = G.botNeighborSet b ∩ A_rem ∧
        ∀ y ∈ B_rem \ Bi, Ai_plus.ncard ≤ (G.botNeighborSet y ∩ A_rem).ncard) ∨
      ∃ (Acc_prev : Set A) (Bi_plus Bi_prime : Set B),
        Bi_prime.ncard ≤ (n - 1) * r ∧
        IsTopRCovered G r Bi_prime Ai_plus ∧
        (Bi_plus ∩ (B_rem \ Bi)).ncard ≤ (n - 1) * r ∧
        Acc_prev.ncard ≤ n - 1 ∧
        (∀ a ∈ Acc_prev, (((B_rem \ Bi) \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
        (∀ F ⊆ Bi_prime, F.ncard = r → ∃ v ∈ Acc_prev, k ≤ (F \ G.topNeighborSet v).ncard)) :
    ∃ (z : ℕ) (hz : 0 < z) (T : TailCoverDecomposition G A_rem B_rem z n k r d),
      T.bagB ⟨0, hz⟩ = Bi := by
  have hAi_rem : Ai ⊆ A_rem := hAi_sub_plus.trans hAi_sub
  have h_bot : IsBotDCoJoined G (d - 1) Bi (A_rem \ Ai) :=
    isBotDCoJoined_of_sdiff_le hn hr hd hP2 hAi_sdiff
  have h_top : IsTopDJoined G (d - 1) Ai ((B_rem \ Bi) \ T₁.bagB ⟨0, hz₁⟩) :=
    isTopDJoined_of_sdiff_le hn hr hd hP4 hT₁_sdiff
  rcases h_super with ⟨b, hb_eq, hb_min⟩ | ⟨Acc_prev, Bi_plus, Bi_prime, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨z₁ + 1, Nat.succ_pos z₁,
      T₁.cons hz₁ hAi_rem hBi_sub true h_bot h_top ?_ ?_ (fun h ↦ Bool.noConfusion h), rfl⟩
    · rcases h_diag with hjoin | ⟨Bcc_prev, A_prev_plus, A_prev_prime, d1, d2, d3, d4, d5, d6⟩
      · exact Or.inl (hjoin.mono hAi_sub_plus Set.Subset.rfl)
      · exact Or.inr ⟨Bcc_prev, A_prev_plus, A_prev_prime, d1, d2,
          (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hAi_rem)).trans d3, d4,
          fun b hb ↦ (Set.ncard_le_ncard (Set.sdiff_subset_sdiff
            (Set.sdiff_subset_sdiff hAi_rem Set.Subset.rfl) Set.Subset.rfl)).trans (d5 b hb), d6⟩
    · intro _
      exact ⟨b, A_rem, hb_eq ▸ hAi_sub_plus,
        hb_eq ▸ hBnext_rco.mono le_rfl hAp_sub hT₁_sub,
        fun y hy ↦ hb_eq ▸ hb_min y (hBnext_sub_rem (hT₁_sub hy))⟩
  · refine ⟨z₁ + 1, Nat.succ_pos z₁,
      T₁.cons hz₁ hAi_rem hBi_sub false h_bot h_top ?_ (fun h ↦ Bool.noConfusion h) ?_, rfl⟩
    · rcases h_diag with hjoin | ⟨Bcc_prev, A_prev_plus, A_prev_prime, d1, d2, d3, d4, d5, d6⟩
      · exact Or.inl (hjoin.mono hAi_sub_plus Set.Subset.rfl)
      · exact Or.inr ⟨Bcc_prev, A_prev_plus, A_prev_prime, d1, d2,
          (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hAi_rem)).trans d3, d4,
          fun b hb ↦ (Set.ncard_le_ncard (Set.sdiff_subset_sdiff
            (Set.sdiff_subset_sdiff hAi_rem Set.Subset.rfl) Set.Subset.rfl)).trans (d5 b hb), d6⟩
    · intro _
      have hT₁_rem : T₁.bagB ⟨0, hz₁⟩ ⊆ B_rem \ Bi := hT₁_sub.trans hBnext_sub_rem
      exact ⟨Acc_prev, Bi_plus, Bi_prime, h1, h2.mono le_rfl Set.Subset.rfl hAi_sub_plus,
        (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hT₁_rem)).trans h3, h4,
        fun a ha ↦ (Set.ncard_le_ncard (Set.sdiff_subset_sdiff
          (Set.sdiff_subset_sdiff hT₁_rem Set.Subset.rfl) Set.Subset.rfl)).trans (h5 a ha), h6⟩

/-- Active-phase induction of the alternating cover procedure: given
$B_i \subseteq B_{\mathrm{rem}}$ ($B_i \neq \emptyset$) and $A_i^+ \subseteq A_{\mathrm{rem}}$
with $|A_i^+| \ge (n - 1)r$ satisfying the $(kr)$-degree bound into
$A_{\mathrm{rem}} \setminus A_i^+$ and the diagonal and superdiagonal covering witnesses from the
preceding step, there exist $z \ge 1$ and a `TailCoverDecomposition` of
$(A_{\mathrm{rem}}, B_{\mathrm{rem}})$ whose first bottom bag is $B_i$. -/
theorem exists_active_tailCoverDecomposition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' m'' k r d : ℕ}
    (hn : 2 ≤ n) (hk : 0 < k) (hn' : n' ≤ n) (hm'' : m'' ≤ n)
    (hr : (n - 1) * k ≤ r) (hd : k * r + (n - 1) * r ≤ d)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    ∀ (m : ℕ) (A_rem Ai_plus : Set A) (B_rem Bi Bcc : Set B),
      B_rem.ncard = m →
      (∀ (A_rem' : Set A) (B_rem' : Set B), B_rem'.ncard < m →
        ∃ z : ℕ, 0 < z ∧ Nonempty (TailCoverDecomposition G A_rem' B_rem' z n k r d)) →
      Bi ⊆ B_rem →
      Bi.Nonempty →
      Ai_plus ⊆ A_rem →
      (n - 1) * r ≤ Ai_plus.ncard →
      (∀ b ∈ Bi, (G.botNeighborSet b ∩ (A_rem \ Ai_plus)).ncard ≤ k * r) →
      Bcc.ncard ≤ n - 1 →
      Ai_plus ⊆ botSetNeighborSet G Bcc →
      (∀ b ∈ Bcc, ((A_rem \ Ai_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) →
      (G.IsJoined Ai_plus Bi ∨
        ∃ (Bcc_prev : Set B) (A_prev_plus A_prev_prime : Set A),
          A_prev_prime.ncard ≤ (n - 1) * r ∧
          IsBotRCoCovered G r A_prev_prime Bi ∧
          (A_prev_plus ∩ A_rem).ncard ≤ (n - 1) * r ∧
          Bcc_prev.ncard ≤ n - 1 ∧
          (∀ b ∈ Bcc_prev,
            ((A_rem \ A_prev_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
          (∀ F ⊆ A_prev_prime, F.ncard = r →
            ∃ v ∈ Bcc_prev, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard)) →
      ((∃ b : B, Ai_plus = G.botNeighborSet b ∩ A_rem ∧
          ∀ y ∈ B_rem \ Bi, Ai_plus.ncard ≤ (G.botNeighborSet y ∩ A_rem).ncard) ∨
        ∃ (Acc_prev : Set A) (Bi_plus Bi_prime : Set B),
          Bi_prime.ncard ≤ (n - 1) * r ∧
          IsTopRCovered G r Bi_prime Ai_plus ∧
          (Bi_plus ∩ (B_rem \ Bi)).ncard ≤ (n - 1) * r ∧
          Acc_prev.ncard ≤ n - 1 ∧
          (∀ a ∈ Acc_prev, (((B_rem \ Bi) \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
          (∀ F ⊆ Bi_prime, F.ncard = r → ∃ v ∈ Acc_prev, k ≤ (F \ G.topNeighborSet v).ncard)) →
      ∃ (z : ℕ) (hz : 0 < z) (T : TailCoverDecomposition G A_rem B_rem z n k r d),
        T.bagB ⟨0, hz⟩ = Bi := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Nat.mul_pos (by omega) hk) hr
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A_rem Ai_plus B_rem Bi Bcc hm h_init hBi_sub hBi_ne hAi_sub hAi_card hP2
      hBcc_card hBcc_cov hBcc_deg h_diag h_super
    have hBi_pos : 1 ≤ Bi.ncard := hBi_ne.ncard_pos (Set.toFinite Bi)
    have hB_after_lt : (B_rem \ Bi).ncard < m := by
      have := Set.ncard_sdiff_add_ncard_of_subset hBi_sub; omega
    obtain ⟨Ai_prime, Bnext_plus, Acc_i, hAp_sub, hAp_card, hBnext_sub, hBnext_rco, ha_out,
        hAcc_sub_Ap, hAcc_in, hAcc_card, _, hAcc_Bnext, hAcc_pig⟩ :=
      exists_coCovering_subset_of_isInducedSubgraphFree_compl_nLambda (B_rem := B_rem \ Bi)
        hn hk hm'' hr hG_compl_lam hAi_card
    let Ai : Set A :=
      {a ∈ Ai_plus | (((B_rem \ Bi) \ Bnext_plus) \ G.topNeighborSet a).ncard ≤ k * r}
    have hAi_sdiff : (Ai_plus \ Ai).ncard ≤ (n - 1) * r - 1 := by
      refine ncard_sdiff_le_sub_one_of_subset ?_ hAcc_sub_Ap hAp_card (by omega)
      intro a ⟨ha_plus, ha_not_Ai⟩
      refine ⟨?_, fun ha_Acc ↦ let ⟨ha₁, ha₂⟩ := hAcc_in ha_Acc; ha_not_Ai ⟨ha₁, ha₂.le⟩⟩
      by_contra ha_not_Ap
      exact ha_not_Ai ⟨ha_plus, (ha_out a ⟨ha_plus, ha_not_Ap⟩).le⟩
    suffices ∃ (z₁ : ℕ) (hz₁ : 0 < z₁)
        (T₁ : TailCoverDecomposition G (A_rem \ Ai) (B_rem \ Bi) z₁ n k r d),
        T₁.bagB ⟨0, hz₁⟩ ⊆ Bnext_plus ∧
        (Bnext_plus \ T₁.bagB ⟨0, hz₁⟩).ncard ≤ (n - 1) * r - 1 by
      rcases this with ⟨z₁, hz₁, T₁, hT₁_sub, hT₁_sdiff⟩
      exact exists_cons_active T₁ hz₁ hn hr_pos hd hBi_sub hAi_sub (fun _ ha ↦ ha.1) hAp_sub hP2
        hAi_sdiff (fun _ ha ↦ ha.2) hBnext_sub hBnext_rco hT₁_sub hT₁_sdiff h_diag h_super
    by_cases hBnext_card : (n - 1) * r ≤ Bnext_plus.ncard
    · obtain ⟨Bnext_prime, Anext_plus, Bcc_next, hBp_sub, hBp_card, hAnext_sub, hAnext_cov,
          hb_out, hBcc_next_sub_Bp, hBcc_next_in, hBcc_next_card, hAnext_co, hBcc_next_Anext, _⟩ :=
        exists_covering_subset_of_isInducedSubgraphFree_nUpsilon (A_rem := A_rem \ Ai) hn hk hn'
          hr hG_ups hBnext_card
      let Bnext : Set B :=
        {b ∈ Bnext_plus |
          (((A_rem \ Ai) \ Anext_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r}
      have hBnext_sub_plus : Bnext ⊆ Bnext_plus := fun _ hb ↦ hb.1
      have hBnext_sdiff : (Bnext_plus \ Bnext).ncard ≤ (n - 1) * r - 1 := by
        refine ncard_sdiff_le_sub_one_of_subset ?_ hBcc_next_sub_Bp hBp_card (by omega)
        intro b ⟨hb_plus, hb_not_Bnext⟩
        refine ⟨?_, fun hb_Bcc ↦
          let ⟨hb₁, hb₂⟩ := hBcc_next_in hb_Bcc; hb_not_Bnext ⟨hb₁, hb₂.le⟩⟩
        by_contra hb_not_Bp
        exact hb_not_Bnext ⟨hb_plus, (hb_out b ⟨hb_plus, hb_not_Bp⟩).le⟩
      have hBnext_ne : Bnext.Nonempty := by
        obtain ⟨b₀, hb₀⟩ := Set.nonempty_of_ncard_ne_zero (s := Bcc_next) (by omega)
        exact ⟨b₀, (hBcc_next_in hb₀).1, (hBcc_next_in hb₀).2.le⟩
      have hP2_next : ∀ b ∈ Bnext,
          (G.botNeighborSet b ∩ ((A_rem \ Ai) \ Anext_plus)).ncard ≤ k * r := by
        intro b hb
        have h_eq :
            G.botNeighborSet b ∩ ((A_rem \ Ai) \ Anext_plus) =
              ((A_rem \ Ai) \ Anext_plus) \ G.compl.swap.topNeighborSet b := by
          ext a
          simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_botNeighborSet, mem_topNeighborSet,
            swap_adj, compl_adj, Classical.not_not, and_comm]
        rw [h_eq]; exact hb.2
      by_cases hAnext_card : (n - 1) * r ≤ Anext_plus.ncard
      · have h_rec :
            ∃ (z₁ : ℕ) (hz₁ : 0 < z₁)
              (T₁ : TailCoverDecomposition G (A_rem \ Ai) (B_rem \ Bi) z₁ n k r d),
              T₁.bagB ⟨0, hz₁⟩ = Bnext := by
          refine ih (B_rem \ Bi).ncard hB_after_lt (A_rem \ Ai) Anext_plus (B_rem \ Bi) Bnext
            Bcc_next rfl (fun A_rem' B_rem' hlt ↦ h_init A_rem' B_rem' (hlt.trans hB_after_lt))
            (hBnext_sub_plus.trans hBnext_sub) hBnext_ne hAnext_sub hAnext_card hP2_next
            hBcc_next_card.le hAnext_co (hBcc_next_Anext (A_rem \ Ai) Set.Subset.rfl) ?_ ?_
          · refine Or.inr ⟨Bcc, Ai_plus, Ai_prime, hAp_card.le,
              hBnext_rco.mono le_rfl Set.Subset.rfl hBnext_sub_plus, ?_, hBcc_card, ?_, ?_⟩
            · have h_eq : Ai_plus ∩ (A_rem \ Ai) = Ai_plus \ Ai := by
                ext a; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hAi_sub h1, h2⟩⟩
              rw [h_eq]; omega
            · intro b hb
              refine (Set.ncard_le_ncard ?_).trans (hBcc_deg b hb)
              exact Set.sdiff_subset_sdiff (Set.sdiff_subset_sdiff Set.sdiff_subset Set.Subset.rfl)
                Set.Subset.rfl
            · intro F hF hF_card
              have hBcc_cov' : Ai_plus ⊆ topSetNeighborSet G.compl.swap.compl Bcc := by
                rwa [topSetNeighborSet_compl_swap_compl]
              refine exists_vertex_ncard_sdiff_ge_of_coCovered (G := G.compl.swap)
                ((hF.trans hAp_sub).trans hBcc_cov') ?_
              have h_lt : (k - 1) * (n - 1) < (n - 1) * k := by
                rw [Nat.mul_comm (k - 1) (n - 1)]
                exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hk Nat.one_pos) (by omega)
              have h_le : (k - 1) * Bcc.ncard ≤ (k - 1) * (n - 1) :=
                Nat.mul_le_mul_left (k - 1) hBcc_card
              omega
          · refine Or.inr ⟨Acc_i, Bnext_plus, Bnext_prime, hBp_card.le, hAnext_cov, ?_,
              hAcc_card.le, hAcc_Bnext ((B_rem \ Bi) \ Bnext) Set.sdiff_subset,
              fun F hF hF_card ↦ hAcc_pig F (hF.trans hBp_sub) hF_card.ge⟩
            have h_eq : Bnext_plus ∩ ((B_rem \ Bi) \ Bnext) = Bnext_plus \ Bnext := by
              ext b; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hBnext_sub h1, h2⟩⟩
            rw [h_eq]; omega
        obtain ⟨z₁, hz₁, T₁, hT₁_eq⟩ := h_rec
        exact ⟨z₁, hz₁, T₁, hT₁_eq ▸ hBnext_sub_plus, hT₁_eq ▸ hBnext_sdiff⟩
      · push Not at hAnext_card
        have hB_after2_lt : ((B_rem \ Bi) \ Bnext).ncard < m :=
          (Set.ncard_le_ncard Set.sdiff_subset).trans_lt hB_after_lt
        obtain ⟨z₀, hz₀, ⟨T₀⟩⟩ := h_init ((A_rem \ Ai) \ ∅) ((B_rem \ Bi) \ Bnext) hB_after2_lt
        have h_bot_next : IsBotDCoJoined G (d - 1) Bnext ((A_rem \ Ai) \ ∅) :=
          isBotDCoJoined_of_sdiff_le hn hr_pos hd hP2_next (by rw [Set.sdiff_empty]; omega)
        exact ⟨z₀ + 1, Nat.succ_pos z₀,
          T₀.consEmptyTop hz₀ hr_pos (hBnext_sub_plus.trans hBnext_sub) h_bot_next,
          hBnext_sub_plus, hBnext_sdiff⟩
    · push Not at hBnext_card
      obtain ⟨z₀, hz₀, ⟨T₀⟩⟩ := h_init ((A_rem \ Ai) \ ∅) ((B_rem \ Bi) \ ∅)
        (by rw [Set.sdiff_empty]; exact hB_after_lt)
      refine ⟨z₀ + 1, Nat.succ_pos z₀,
        T₀.consEmptyTop hz₀ hr_pos (Set.empty_subset (B_rem \ Bi))
          (isBotDCoJoined_empty_left G (d - 1) _),
        Set.empty_subset Bnext_plus, ?_⟩
      change (Bnext_plus \ ∅).ncard ≤ (n - 1) * r - 1
      rw [Set.sdiff_empty]
      omega

/-- Initial-phase induction of the alternating cover procedure: for any residual subsets
$A_{\mathrm{rem}} \subseteq A$ and $B_{\mathrm{rem}} \subseteq B$ of a finite
$n'\varUpsilon_k$-free and $\overline{m''\Lambda_k}^{\mathrm{bip}}$-free bipartite graph
$G = (A, B, \mathcal{E})$ (with $2 \le n$, $0 < k$, $n' \le n$, $m'' \le n$, $(n - 1)k \le r$,
and $kr + (n - 1)r \le d$), there exist $z \ge 1$ and a `TailCoverDecomposition` partitioning
$(A_{\mathrm{rem}}, B_{\mathrm{rem}})$. -/
theorem exists_tailCoverDecomposition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' m'' k r d : ℕ}
    (hn : 2 ≤ n) (hk : 0 < k) (hn' : n' ≤ n) (hm'' : m'' ≤ n)
    (hr : (n - 1) * k ≤ r) (hd : k * r + (n - 1) * r ≤ d)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl)
    (A_rem : Set A) (B_rem : Set B) :
    ∃ z : ℕ, 0 < z ∧ Nonempty (TailCoverDecomposition G A_rem B_rem z n k r d) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Nat.mul_pos (by omega) hk) hr
  suffices ∀ (m : ℕ) (A_rem : Set A) (B_rem : Set B), B_rem.ncard = m →
      ∃ z : ℕ, 0 < z ∧ Nonempty (TailCoverDecomposition G A_rem B_rem z n k r d) from
    this B_rem.ncard A_rem B_rem rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A_rem B_rem hm
    by_cases hB_ne : B_rem.Nonempty
    · obtain ⟨b, hbB, hb_min⟩ := exists_min_degree_bot G A_rem hB_ne
      let B₁ : Set B := {b}
      let A₁_plus : Set A := G.botNeighborSet b ∩ A_rem
      have hB₁_sub : B₁ ⊆ B_rem := Set.singleton_subset_iff.mpr hbB
      have hP2_1 : ∀ y ∈ B₁, (G.botNeighborSet y ∩ (A_rem \ A₁_plus)).ncard ≤ k * r := by
        intro y hy; rw [Set.mem_singleton_iff.mp hy]
        have h_empty : G.botNeighborSet b ∩ (A_rem \ A₁_plus) = ∅ := by ext a; simp [A₁_plus]
        rw [h_empty, Set.ncard_empty]; exact Nat.zero_le _
      by_cases hA₁_card : (n - 1) * r ≤ A₁_plus.ncard
      · have hBcc_deg :
            ∀ y ∈ B₁, ((A_rem \ A₁_plus) \ G.compl.swap.topNeighborSet y).ncard ≤ k * r := by
          intro y hy; rw [Set.mem_singleton_iff.mp hy]
          have h_empty : (A_rem \ A₁_plus) \ G.compl.swap.topNeighborSet b = ∅ := by
            ext a; simp [A₁_plus]
          rw [h_empty, Set.ncard_empty]; exact Nat.zero_le _
        obtain ⟨z, hz, T, _⟩ :=
          exists_active_tailCoverDecomposition hn hk hn' hm'' hr hd hG_ups hG_compl_lam m
            A_rem A₁_plus B_rem B₁ B₁ hm
            (fun A_rem' B_rem' hlt ↦ ih B_rem'.ncard hlt A_rem' B_rem' rfl)
            hB₁_sub (Set.singleton_nonempty b) Set.inter_subset_right hA₁_card hP2_1
            (by rw [Set.ncard_singleton]; omega)
            (fun a ha ↦ (mem_botSetNeighborSet (G := G)).mpr ⟨b, Set.mem_singleton b, ha.1⟩)
            hBcc_deg
            (Or.inl ((G.isJoined_def _ _).mpr fun a ha y hy ↦
              Set.mem_singleton_iff.mp hy ▸ ha.1))
            (Or.inl ⟨b, rfl, fun y hy ↦ hb_min y hy.1⟩)
        exact ⟨z, hz, ⟨T⟩⟩
      · push Not at hA₁_card
        have hB_after_lt : (B_rem \ B₁).ncard < m := by
          have := Set.ncard_sdiff_add_ncard_of_subset hB₁_sub
          have : B₁.ncard = 1 := Set.ncard_singleton b; omega
        obtain ⟨z₀, hz₀, ⟨T₀⟩⟩ := ih (B_rem \ B₁).ncard hB_after_lt (A_rem \ ∅) (B_rem \ B₁) rfl
        have h_bot_1 : IsBotDCoJoined G (d - 1) B₁ (A_rem \ ∅) :=
          isBotDCoJoined_of_sdiff_le hn hr_pos hd hP2_1 (by rw [Set.sdiff_empty]; omega)
        exact ⟨z₀ + 1, Nat.succ_pos z₀, ⟨T₀.consEmptyTop hz₀ hr_pos hB₁_sub h_bot_1⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hB_ne; subst hB_ne
      exact ⟨1, Nat.one_pos, ⟨TailCoverDecomposition.ofEmptyBot G A_rem n k r d⟩⟩

/-- Full-universe existence theorem: any finite $n'\varUpsilon_k$-free and
$\overline{m''\Lambda_k}^{\mathrm{bip}}$-free bipartite graph $G = (A, B, \mathcal{E})$ (with
$2 \le n$, $0 < k$, $n' \le n$, $m'' \le n$, $(n - 1)k \le r$, and $kr + (n - 1)r \le d$) admits
a full `TailCoverDecomposition` on $(A, B)$ with $z \ge 1$ bags. -/
theorem exists_full_tailCoverDecomposition [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' m'' k r d : ℕ}
    (hn : 2 ≤ n) (hk : 0 < k) (hn' : n' ≤ n) (hm'' : m'' ≤ n)
    (hr : (n - 1) * k ≤ r) (hd : k * r + (n - 1) * r ≤ d)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    ∃ z : ℕ, 0 < z ∧ Nonempty (TailCoverDecomposition G Set.univ Set.univ z n k r d) :=
  exists_tailCoverDecomposition hn hk hn' hm'' hr hd hG_ups hG_compl_lam Set.univ Set.univ

/-- Combined alternating cover decomposition and marked-vertex partition theorem: any finite
$(n'\varUpsilon_k, n''\Lambda_k, \overline{m'\varUpsilon_k}^{\mathrm{bip}},
\overline{m''\Lambda_k}^{\mathrm{bip}})$-free bipartite graph $G = (A, B, \mathcal{E})$ (with
$2 \le n$, $\max(\max(n', n''), \max(m', m'')) \le n$, $0 < k$, $(n - 1)k \le r$, and
$kr + (n - 1)r \le d$) admits a full `TailCoverDecomposition` with $z \ge 1$ bags whose marked top
and bottom vertex sets partition into $3nkd^2$ bags inducing $2\Lambda_{2d}$-free and
$2\varUpsilon_{2d}$-free subgraphs respectively. -/
theorem exists_full_tailCoverDecomposition_and_marked_partitions [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' n'' m' m'' k r d : ℕ}
    (hn : 2 ≤ n) (hk : 0 < k) (hmax : max (max n' n'') (max m' m'') ≤ n)
    (hr : (n - 1) * k ≤ r) (hd : k * r + (n - 1) * r ≤ d)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k))
    (hG_compl_ups : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl) :
    ∃ z : ℕ, 0 < z ∧ ∃ T : TailCoverDecomposition G Set.univ Set.univ z n k r d,
      (∃ partM : Fin (3 * (n * k * d ^ 2)) → Set A,
        Pairwise (fun s t ↦ Disjoint (partM s) (partM t)) ∧
        (⋃ s : Fin (3 * (n * k * d ^ 2)), partM s) = T.toForwardJoinTemplate.markedTop ∧
        ∀ s : Fin (3 * (n * k * d ^ 2)),
          (G.induce (partM s) Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * d))) ∧
      (∃ partN : Fin (3 * (n * k * d ^ 2)) → Set B,
        Pairwise (fun s t ↦ Disjoint (partN s) (partN t)) ∧
        (⋃ s : Fin (3 * (n * k * d ^ 2)), partN s) = T.toForwardJoinTemplate.markedBot ∧
        ∀ s : Fin (3 * (n * k * d ^ 2)),
          (G.induce Set.univ (partN s)).IsInducedSubgraphFree (nUpsilon 2 (2 * d))) := by
  have hn' : n' ≤ n := (le_max_left n' n'').trans ((le_max_left _ _).trans hmax)
  have hn'' : n'' ≤ n := (le_max_right n' n'').trans ((le_max_left _ _).trans hmax)
  have hm' : m' ≤ n := (le_max_left m' m'').trans ((le_max_right _ _).trans hmax)
  have hm'' : m'' ≤ n := (le_max_right m' m'').trans ((le_max_right _ _).trans hmax)
  have hr_pos : 0 < r := lt_of_lt_of_le (Nat.mul_pos (by omega) hk) hr
  have h1 : 1 ≤ (n - 1) * r := Nat.mul_pos (by omega) hr_pos
  have hk_le : k ≤ (n - 1) * r :=
    ((Nat.le_mul_of_pos_left k (by omega : 0 < n - 1)).trans hr).trans
      (Nat.le_mul_of_pos_left r (by omega : 0 < n - 1))
  obtain ⟨z, hz, ⟨T⟩⟩ :=
    exists_full_tailCoverDecomposition hn hk hn' hm'' hr hd hG_ups hG_compl_lam
  exact ⟨z, hz, T,
    T.toForwardJoinTemplate.exists_markedTop_partition hk (by omega) (by omega) hn'' hG_lam
      T.top_dJoined_sub_one_biUnion,
    T.toForwardJoinTemplate.exists_markedBot_partition hk (by omega) (by omega) hm' hG_compl_ups
      T.bot_dCoJoined_sub_one_biUnion⟩

end TailCoverDecompositions

section Witnesses

/-- Non-vacuity witness for `exists_full_tailCoverDecomposition`: the bipartite matching
`matching 2` on `Fin 2 × Fin 2` admits a full `TailCoverDecomposition` with `n = n' = m'' = 3`,
`k = 1`, `r = 2`, and `d = 6`. -/
private theorem exists_full_tailCoverDecomposition_matching_two :
    ∃ z : ℕ, 0 < z ∧
      Nonempty (TailCoverDecomposition (matching 2) Set.univ Set.univ z 3 1 2 6) := by
  have h_ups : (matching 2).IsInducedSubgraphFree (nUpsilon 3 1) := by
    rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f.botEmbedding f.botEmbedding.injective
    simp at hcard
  have h_compl_lam : (matching 2).IsInducedSubgraphFree (nLambda 3 1).compl := by
    rintro ⟨f⟩
    have hcard := Fintype.card_le_of_injective f.topEmbedding f.topEmbedding.injective
    simp at hcard
  exact exists_full_tailCoverDecomposition (n := 3) (n' := 3) (m'' := 3) (k := 1) (r := 2) (d := 6)
    (by decide) (by decide) le_rfl le_rfl (by decide) (by decide) h_ups h_compl_lam

/-- Negative witness for `TailCoverDecomposition`: `matching 2` admits no length-$0$ full
`TailCoverDecomposition` for any parameters $n, k, r, d$. -/
private theorem isEmpty_tailCoverDecomposition_zero_matching_two (n k r d : ℕ) :
    IsEmpty (TailCoverDecomposition (matching 2) Set.univ Set.univ 0 n k r d) :=
  ⟨fun T ↦ by
    have h0 : (0 : Fin 2) ∈ ⋃ i : Fin 0, T.bagA i := T.iUnion_bagA.symm ▸ Set.mem_univ 0
    simp at h0⟩

end Witnesses

end PaperLib.BipartiteGraph
