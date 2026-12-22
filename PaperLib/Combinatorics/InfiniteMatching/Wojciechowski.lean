module

public import PaperLib.Combinatorics.InfiniteMatching.SingleStep

/-!
# Wojciechowski's Bipartite Matching Criterion and Uncountable-Degree Sharpness

Layer 3 formalization of Wojciechowski's transfinite matching criterion for bipartite graphs
$G = (S, T, \mathcal{E})$ whose bottom vertices $t \in T$ have countable degree
$|N_G(t)| \le \aleph_0$ (with zero cardinality or degree restrictions on the top part $S$),
together with functional, explicit-margin, and part-swapped dual formulations and the sharpness
counterexample on $K_{S, T}$ for uncountable $S$ and countably infinite $T$.

## Main declarations

- `BipartiteGraph.exists_isMatching_coversTop_univ_iff_isMuAdmissible`: Wojciechowski's criterion
  characterizing the existence of a top-covering matching by `G.IsMuAdmissible` when every bottom
  vertex has countable degree.
- `BipartiteGraph.exists_injective_adj_iff_isMuAdmissible`: functional neighbor-selection form of
  Wojciechowski's criterion.
- `BipartiteGraph.exists_isMatching_coversTop_univ_iff_forall_mu_nonneg`: direct quantified
  transfinite-string margin form of Wojciechowski's criterion.
- `BipartiteGraph.exists_isMatching_coversBot_univ_iff_swap_isMuAdmissible`: part-swapped dual
  criterion for bottom-covering matchings under countable top degree.
- `BipartiteGraph.completeGraph_isMuAdmissible_not_coversTop_of_not_countable`,
  `BipartiteGraph.completeGraph_set_nat_nat_sharpness`: sharpness of the countable bottom-degree
  hypothesis on $K_{S, T}$ (and concretely $K_{\mathcal{P}(\mathbb{N}), \mathbb{N}}$).

## References

* J. Pascal Gollin, Attila Joó, *Matching variables to equations in infinite linear equation
  systems*, arXiv:2211.12917 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace BipartiteGraph

/-! ### 1. Countable Queue Construction and Wojciechowski's Criterion -/

section Wojciechowski

private def IsBotClosedMatching {S : Type u} {T : Type v} (G : BipartiteGraph S T)
    (M : Set (S × T)) : Prop :=
  G.IsMatching M ∧
    ∀ ⦃s : S⦄ ⦃t : T⦄, (s, t) ∈ M → G.botNeighborSet t ⊆ {s' : S | ∃ t' : T, (s', t') ∈ M}

private lemma exists_maximal_isBotClosedMatching {S : Type u} {T : Type v}
    (G : BipartiteGraph S T) :
    ∃ M : Set (S × T), Maximal (IsBotClosedMatching G) M := by
  refine zorn_subset {M | IsBotClosedMatching G M} fun C hC hchain ↦ ⟨⋃₀ C, ?_, fun M hM ↦
    Set.subset_sUnion_of_mem hM⟩
  refine ⟨(isMatching_def G _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro e ⟨M, hMC, heM⟩
    exact (hC hMC).1.subset_edgeSet heM
  · rintro s t₁ t₂ ⟨M₁, hM₁, h₁⟩ ⟨M₂, hM₂, h₂⟩
    rcases hchain.total hM₁ hM₂ with hsub | hsub
    · exact (hC hM₂).1.eq_of_left (hsub h₁) h₂
    · exact (hC hM₁).1.eq_of_left h₁ (hsub h₂)
  · rintro s₁ s₂ t ⟨M₁, hM₁, h₁⟩ ⟨M₂, hM₂, h₂⟩
    rcases hchain.total hM₁ hM₂ with hsub | hsub
    · exact (hC hM₂).1.eq_of_right (hsub h₁) h₂
    · exact (hC hM₁).1.eq_of_right h₁ (hsub h₂)
  · rintro s t ⟨M, hMC, hst⟩ s' hs'
    obtain ⟨t', ht'⟩ := (hC hMC).2 hst hs'
    exact ⟨t', M, hMC, ht'⟩

private def finSnoc {X : Type*} {n : ℕ} (f : Fin n → X) (x : X) (i : Fin (n + 1)) : X :=
  if h : i.val < n then f ⟨i.val, h⟩ else x

private lemma finSnoc_lt {X : Type*} {n : ℕ} (f : Fin n → X) (x : X) {k : ℕ} (hk : k < n) :
    finSnoc f x ⟨k, Nat.lt_succ_of_lt hk⟩ = f ⟨k, hk⟩ := by
  unfold finSnoc; simp only [hk, ↓reduceDIte]

private lemma finSnoc_last {X : Type*} {n : ℕ} (f : Fin n → X) (x : X) :
    finSnoc f x ⟨n, Nat.lt_succ_self n⟩ = x := by
  unfold finSnoc; simp only [Nat.lt_irrefl n, ↓reduceDIte]

private lemma finSnoc_injective {X : Type*} {n : ℕ} {f : Fin n → X} (hf : Function.Injective f)
    {x : X} (hx : x ∉ Set.range f) : Function.Injective (finSnoc f x) := by
  intro i₁ i₂ hEq
  dsimp only [finSnoc] at hEq
  split_ifs at hEq with h₁ h₂ h₂
  · exact Fin.ext (Fin.mk.inj (hf hEq))
  · exact False.elim (hx ⟨⟨i₁.val, h₁⟩, hEq⟩)
  · exact False.elim (hx ⟨⟨i₂.val, h₂⟩, hEq.symm⟩)
  · exact Fin.ext (by omega)

private lemma compl_range_finSnoc {X : Type*} {n : ℕ} (f : Fin n → X) (x : X) :
    (Set.range (finSnoc f x))ᶜ = (Set.range f)ᶜ \ {x} := by
  ext y
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff, finSnoc]
  refine ⟨fun h ↦ ⟨fun ⟨i, hi⟩ ↦ h ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, by simp [i.isLt, hi]⟩,
    fun hyx ↦ h ⟨⟨n, Nat.lt_succ_self n⟩, by simp [hyx]⟩⟩, fun ⟨h₁, h₂⟩ ⟨i, hi⟩ ↦ ?_⟩
  split_ifs at hi with hlt
  · exact h₁ ⟨⟨i.val, hlt⟩, hi⟩
  · exact h₂ hi.symm

private structure QueueState {A : Type u} {B : Type v} (H : BipartiteGraph A B) where
  len : ℕ
  topSeq : Fin len → A
  botSeq : Fin len → B
  top_inj : Function.Injective topSeq
  bot_inj : Function.Injective botSeq
  adj : ∀ i : Fin len, H.Adj (topSeq i) (botSeq i)
  adm : (H.induce (Set.range topSeq)ᶜ (Set.range botSeq)ᶜ).IsMuAdmissible

private noncomputable def initQueueState {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (hH : H.IsMuAdmissible) (x₀ : A) : QueueState H where
  len := 1
  topSeq _ := x₀
  botSeq _ := Classical.choose (hH.exists_adj_induce_compl_singleton x₀)
  top_inj i₁ i₂ _ := Subsingleton.elim i₁ i₂
  bot_inj i₁ i₂ _ := Subsingleton.elim i₁ i₂
  adj _ := (mem_topNeighborSet H x₀ _).mp
    (Classical.choose_spec (hH.exists_adj_induce_compl_singleton x₀)).1
  adm := by
    have hrA : Set.range (fun _ : Fin 1 ↦ x₀) = {x₀} := by ext a; simp
    have hrB : Set.range (fun _ : Fin 1 ↦
        Classical.choose (hH.exists_adj_induce_compl_singleton x₀)) =
        {Classical.choose (hH.exists_adj_induce_compl_singleton x₀)} := by ext b; simp
    rw [hrA, hrB]
    exact (Classical.choose_spec (hH.exists_adj_induce_compl_singleton x₀)).2

private noncomputable def extendQueueState {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (st : QueueState H) {a_new : A} (ha_new : a_new ∉ Set.range st.topSeq) : QueueState H :=
  let hex := st.adm.exists_adj_induce_diff_singleton (s₀ := a_new) ha_new
  let b_new : B := Classical.choose hex
  have hb_notMem : b_new ∉ Set.range st.botSeq := (Classical.choose_spec hex).1
  have hb_adj : H.Adj a_new b_new := (Classical.choose_spec hex).2.1
  have hb_adm :
      (H.induce ((Set.range st.topSeq)ᶜ \ {a_new})
        ((Set.range st.botSeq)ᶜ \ {b_new})).IsMuAdmissible :=
    (Classical.choose_spec hex).2.2
  { len := st.len + 1
    topSeq := finSnoc st.topSeq a_new
    botSeq := finSnoc st.botSeq b_new
    top_inj := finSnoc_injective st.top_inj ha_new
    bot_inj := finSnoc_injective st.bot_inj hb_notMem
    adj := fun i ↦ by
      dsimp only [finSnoc]
      split_ifs with h
      · exact st.adj ⟨i.val, h⟩
      · exact hb_adj
    adm := by
      rw [compl_range_finSnoc, compl_range_finSnoc]
      exact hb_adm }

private def pendingPred {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (st : QueueState H) (p : ℕ) : Prop :=
  ∃ h : (Nat.unpair p).1 < st.len,
    enumBot (st.botSeq ⟨(Nat.unpair p).1, h⟩) (Nat.unpair p).2 ∉ Set.range st.topSeq

private noncomputable def minPending {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {st : QueueState H}
    (hP : ∃ p : ℕ, pendingPred enumBot st p) : ℕ := by
  classical exact Nat.find hP

private lemma minPending_spec {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {st : QueueState H}
    (hP : ∃ p : ℕ, pendingPred enumBot st p) :
    pendingPred enumBot st (minPending hP) := by
  classical unfold minPending; exact Nat.find_spec hP

private lemma minPending_lt {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {st : QueueState H}
    (hP : ∃ p : ℕ, pendingPred enumBot st p) :
    (Nat.unpair (minPending hP)).1 < st.len :=
  Classical.choose (minPending_spec hP)

private lemma minPending_notMem {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {st : QueueState H}
    (hP : ∃ p : ℕ, pendingPred enumBot st p) :
    enumBot (st.botSeq ⟨(Nat.unpair (minPending hP)).1, minPending_lt hP⟩)
      (Nat.unpair (minPending hP)).2 ∉ Set.range st.topSeq :=
  Classical.choose_spec (minPending_spec hP)

private lemma minPending_le {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {st : QueueState H}
    (hP : ∃ p : ℕ, pendingPred enumBot st p) {q : ℕ} (hq : pendingPred enumBot st q) :
    minPending hP ≤ q := by
  classical unfold minPending; exact Nat.find_min' hP hq

private noncomputable def nextQueueState {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (st : QueueState H) : QueueState H := by
  classical
  exact if hP : ∃ p : ℕ, pendingPred enumBot st p then
    extendQueueState st (minPending_notMem hP)
  else st

private lemma nextQueueState_of_exists {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {st : QueueState H}
    (hP : ∃ p : ℕ, pendingPred enumBot st p) :
    nextQueueState enumBot st = extendQueueState st (minPending_notMem hP) := by
  classical unfold nextQueueState; simp only [hP, ↓reduceDIte]

private lemma nextQueueState_of_not_exists {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {st : QueueState H}
    (hP : ¬ ∃ p : ℕ, pendingPred enumBot st p) :
    nextQueueState enumBot st = st := by
  classical unfold nextQueueState; simp only [hP, ↓reduceDIte]

private lemma len_le_nextQueueState {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (st : QueueState H) :
    st.len ≤ (nextQueueState enumBot st).len := by
  by_cases hP : ∃ p : ℕ, pendingPred enumBot st p
  · rw [nextQueueState_of_exists hP]; exact Nat.le_succ st.len
  · rw [nextQueueState_of_not_exists hP]

private lemma nextQueueState_topSeq_lt {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (st : QueueState H) {k : ℕ} (hk : k < st.len)
    (hk' : k < (nextQueueState enumBot st).len) :
    (nextQueueState enumBot st).topSeq ⟨k, hk'⟩ = st.topSeq ⟨k, hk⟩ := by
  by_cases hP : ∃ p : ℕ, pendingPred enumBot st p
  · revert hk'; rw [nextQueueState_of_exists hP]; intro _; exact finSnoc_lt st.topSeq _ hk
  · revert hk'; rw [nextQueueState_of_not_exists hP]; intro _; rfl

private lemma nextQueueState_botSeq_lt {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (st : QueueState H) {k : ℕ} (hk : k < st.len)
    (hk' : k < (nextQueueState enumBot st).len) :
    (nextQueueState enumBot st).botSeq ⟨k, hk'⟩ = st.botSeq ⟨k, hk⟩ := by
  by_cases hP : ∃ p : ℕ, pendingPred enumBot st p
  · revert hk'; rw [nextQueueState_of_exists hP]; intro _; exact finSnoc_lt st.botSeq _ hk
  · revert hk'; rw [nextQueueState_of_not_exists hP]; intro _; rfl

private lemma nextQueueState_mem_range_topSeq {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (st : QueueState H) (hP : ∃ p : ℕ, pendingPred enumBot st p) :
    enumBot (st.botSeq ⟨(Nat.unpair (minPending hP)).1, minPending_lt hP⟩)
      (Nat.unpair (minPending hP)).2 ∈ Set.range (nextQueueState enumBot st).topSeq := by
  rw [nextQueueState_of_exists hP]
  exact ⟨⟨st.len, Nat.lt_succ_self st.len⟩, finSnoc_last st.topSeq _⟩

private noncomputable def queueSeq {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (hH : H.IsMuAdmissible) (x₀ : A) : ℕ → QueueState H :=
  Nat.rec (initQueueState hH x₀) fun _ st ↦ nextQueueState enumBot st

private lemma queueSeq_len_mono {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {hH : H.IsMuAdmissible} {x₀ : A} {n m : ℕ} (hnm : n ≤ m) :
    (queueSeq enumBot hH x₀ n).len ≤ (queueSeq enumBot hH x₀ m).len := by
  induction hnm with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (len_le_nextQueueState enumBot (queueSeq enumBot hH x₀ m))

private lemma queueSeq_topSeq_eq {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {hH : H.IsMuAdmissible} {x₀ : A} {n m : ℕ} (hnm : n ≤ m)
    {k : ℕ} (hk : k < (queueSeq enumBot hH x₀ n).len)
    (hk' : k < (queueSeq enumBot hH x₀ m).len) :
    (queueSeq enumBot hH x₀ m).topSeq ⟨k, hk'⟩ = (queueSeq enumBot hH x₀ n).topSeq ⟨k, hk⟩ := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
    exact (nextQueueState_topSeq_lt enumBot (queueSeq enumBot hH x₀ m)
      (lt_of_lt_of_le hk (queueSeq_len_mono hnm)) hk').trans (ih _)

private lemma queueSeq_botSeq_eq {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    {enumBot : B → ℕ → A} {hH : H.IsMuAdmissible} {x₀ : A} {n m : ℕ} (hnm : n ≤ m)
    {k : ℕ} (hk : k < (queueSeq enumBot hH x₀ n).len)
    (hk' : k < (queueSeq enumBot hH x₀ m).len) :
    (queueSeq enumBot hH x₀ m).botSeq ⟨k, hk'⟩ = (queueSeq enumBot hH x₀ n).botSeq ⟨k, hk⟩ := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
    exact (nextQueueState_botSeq_lt enumBot (queueSeq enumBot hH x₀ m)
      (lt_of_lt_of_le hk (queueSeq_len_mono hnm)) hk').trans (ih _)

private def queuePairs {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (stSeq : ℕ → QueueState H) : Set (A × B) :=
  {e : A × B | ∃ (n : ℕ) (i : Fin (stSeq n).len), e = ((stSeq n).topSeq i, (stSeq n).botSeq i)}

private lemma isMatching_queuePairs {A : Type u} {B : Type v} {H : BipartiteGraph A B}
    (enumBot : B → ℕ → A) (hH : H.IsMuAdmissible) (x₀ : A) :
    H.IsMatching (queuePairs (queueSeq enumBot hH x₀)) := by
  let stSeq := queueSeq enumBot hH x₀
  refine (isMatching_def H _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨n, i, hEq⟩
    cases hEq; exact (mem_edgeSet_iff H _ _).mpr ((stSeq n).adj i)
  · rintro a b₁ b₂ ⟨n₁, i₁, h₁⟩ ⟨n₂, i₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    let m := max n₁ n₂
    have hm₁ : n₁ ≤ m := le_max_left n₁ n₂
    have hm₂ : n₂ ≤ m := le_max_right n₁ n₂
    let j₁ : Fin (stSeq m).len := ⟨i₁.val, lt_of_lt_of_le i₁.isLt (queueSeq_len_mono hm₁)⟩
    let j₂ : Fin (stSeq m).len := ⟨i₂.val, lt_of_lt_of_le i₂.isLt (queueSeq_len_mono hm₂)⟩
    have hj : j₁ = j₂ := (stSeq m).top_inj <|
      (queueSeq_topSeq_eq hm₁ i₁.isLt j₁.isLt).trans (h₁.1.symm.trans h₂.1) |>.trans
        (queueSeq_topSeq_eq hm₂ i₂.isLt j₂.isLt).symm
    exact h₁.2.trans ((queueSeq_botSeq_eq hm₁ i₁.isLt j₁.isLt).symm.trans
      ((congrArg (stSeq m).botSeq hj).trans
          ((queueSeq_botSeq_eq hm₂ i₂.isLt j₂.isLt).trans h₂.2.symm)))
  · rintro a₁ a₂ b ⟨n₁, i₁, h₁⟩ ⟨n₂, i₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    let m := max n₁ n₂
    have hm₁ : n₁ ≤ m := le_max_left n₁ n₂
    have hm₂ : n₂ ≤ m := le_max_right n₁ n₂
    let j₁ : Fin (stSeq m).len := ⟨i₁.val, lt_of_lt_of_le i₁.isLt (queueSeq_len_mono hm₁)⟩
    let j₂ : Fin (stSeq m).len := ⟨i₂.val, lt_of_lt_of_le i₂.isLt (queueSeq_len_mono hm₂)⟩
    have hj : j₁ = j₂ := (stSeq m).bot_inj <|
      (queueSeq_botSeq_eq hm₁ i₁.isLt j₁.isLt).trans (h₁.2.symm.trans h₂.2) |>.trans
        (queueSeq_botSeq_eq hm₂ i₂.isLt j₂.isLt).symm
    exact h₁.1.trans ((queueSeq_topSeq_eq hm₁ i₁.isLt j₁.isLt).symm.trans
      ((congrArg (stSeq m).topSeq hj).trans
          ((queueSeq_topSeq_eq hm₂ i₂.isLt j₂.isLt).trans h₂.1.symm)))

private lemma exists_nonempty_isBotClosedMatching_of_isMuAdmissible {A : Type u} {B : Type v}
    {H : BipartiteGraph A B} (hdeg : ∀ b : B, (H.botNeighborSet b).Countable)
    (hH : H.IsMuAdmissible) (x₀ : A) :
    ∃ M₁ : Set (A × B), IsBotClosedMatching H M₁ ∧ ∃ b₀ : B, (x₀, b₀) ∈ M₁ := by
  classical
  let enumBot : B → ℕ → A := fun b ↦
    if hne : (H.botNeighborSet b).Nonempty then
      Classical.choose ((hdeg b).exists_eq_range hne)
    else fun _ ↦ x₀
  have hex_enum : ∀ {b : B} {u : A}, u ∈ H.botNeighborSet b → ∃ j : ℕ, enumBot b j = u := by
    intro b u hu
    have hne : (H.botNeighborSet b).Nonempty := ⟨u, hu⟩
    have hrng : H.botNeighborSet b = Set.range (enumBot b) := by
      dsimp only [enumBot]; simp only [hne, ↓reduceDIte]
      exact Classical.choose_spec ((hdeg b).exists_eq_range hne)
    exact Set.mem_range.mp (hrng ▸ hu)
  let stSeq := queueSeq enumBot hH x₀
  refine ⟨queuePairs stSeq, ⟨isMatching_queuePairs enumBot hH x₀, ?_⟩,
    (stSeq 0).botSeq ⟨0, Nat.zero_lt_one⟩, 0, ⟨0, Nat.zero_lt_one⟩, rfl⟩
  rintro a b ⟨n₀, i₀, hEq⟩ u hu
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨j, hj⟩ := hex_enum hu
  by_contra hnotCov
  have hnotMem : ∀ n : ℕ, u ∉ Set.range (stSeq n).topSeq := fun n ⟨i, hi⟩ ↦
    hnotCov ⟨(stSeq n).botSeq i, n, i, by rw [hi]⟩
  let pStar : ℕ := Nat.pair i₀.val j
  have hpStar_mem : ∀ d : ℕ, pendingPred enumBot (stSeq (n₀ + d)) pStar := fun d ↦ by
    have hk : (Nat.unpair pStar).1 < (stSeq (n₀ + d)).len := by
      rw [Nat.unpair_pair]
      exact lt_of_lt_of_le i₀.isLt (queueSeq_len_mono (Nat.le_add_right n₀ d))
    refine ⟨hk, ?_⟩
    have hbot_d : (stSeq (n₀ + d)).botSeq ⟨(Nat.unpair pStar).1, hk⟩ = b := by
      have hk' : i₀.val < (stSeq (n₀ + d)).len :=
        lt_of_lt_of_le i₀.isLt (queueSeq_len_mono (Nat.le_add_right n₀ d))
      have hidx : (⟨(Nat.unpair pStar).1, hk⟩ : Fin (stSeq (n₀ + d)).len) = ⟨i₀.val, hk'⟩ :=
        Fin.ext (congrArg Prod.fst (Nat.unpair_pair i₀.val j))
      rw [hidx, queueSeq_botSeq_eq (Nat.le_add_right n₀ d) i₀.isLt hk', ← hEq.2]
    rw [hbot_d, congrArg Prod.snd (Nat.unpair_pair i₀.val j), hj]
    exact hnotMem (n₀ + d)
  have hP : ∀ d : ℕ, ∃ p : ℕ, pendingPred enumBot (stSeq (n₀ + d)) p :=
    fun d ↦ ⟨pStar, hpStar_mem d⟩
  let pSeq : ℕ → ℕ := fun d ↦ minPending (hP d)
  have hpSeq_le : ∀ d : ℕ, pSeq d ≤ pStar := fun d ↦ minPending_le (hP d) (hpStar_mem d)
  have hpSeq_lt_ne : ∀ {d₁ d₂ : ℕ}, d₁ < d₂ → pSeq d₁ ≠ pSeq d₂ := by
    intro d₁ d₂ hd hEq_p
    obtain ⟨i₁, hi₁⟩ := nextQueueState_mem_range_topSeq enumBot (stSeq (n₀ + d₁)) (hP d₁)
    have hstep_le : n₀ + d₁ + 1 ≤ n₀ + d₂ := by omega
    have hmem_d₂ : enumBot ((stSeq (n₀ + d₁)).botSeq ⟨(Nat.unpair (pSeq d₁)).1,
        minPending_lt (hP d₁)⟩) (Nat.unpair (pSeq d₁)).2 ∈ Set.range (stSeq (n₀ + d₂)).topSeq :=
      ⟨⟨i₁.val, lt_of_lt_of_le i₁.isLt (queueSeq_len_mono hstep_le)⟩,
        (queueSeq_topSeq_eq hstep_le i₁.isLt _).trans hi₁⟩
    have hp₂_pend : pendingPred enumBot (stSeq (n₀ + d₂)) (pSeq d₁) :=
      hEq_p ▸ minPending_spec (hP d₂)
    have hbot_agree :
        (stSeq (n₀ + d₂)).botSeq ⟨(Nat.unpair (pSeq d₁)).1, Classical.choose hp₂_pend⟩ =
          (stSeq (n₀ + d₁)).botSeq ⟨(Nat.unpair (pSeq d₁)).1, minPending_lt (hP d₁)⟩ :=
      queueSeq_botSeq_eq (by omega : n₀ + d₁ ≤ n₀ + d₂) (minPending_lt (hP d₁)) _
    exact Classical.choose_spec hp₂_pend (hbot_agree ▸ hmem_d₂)
  let g : Fin (pStar + 2) → Fin (pStar + 1) :=
    fun i ↦ ⟨pSeq i.val, Nat.lt_succ_of_le (hpSeq_le i.val)⟩
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ hEq_g
    have hEq_p : pSeq i₁.val = pSeq i₂.val := Fin.mk.inj hEq_g
    rcases lt_trichotomy i₁.val i₂.val with hlt | hEq_i | hgt
    · exact False.elim (hpSeq_lt_ne hlt hEq_p)
    · exact Fin.ext hEq_i
    · exact False.elim (hpSeq_lt_ne hgt hEq_p.symm)
  have hcard := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Wojciechowski's Criterion** (`IsMatching`/`CoversTop` form): in a bipartite graph
`G : BipartiteGraph S T` in which every bottom vertex `t : T` has countable degree, `G` admits a
matching covering `S` if and only if `G` is $\mu$-admissible. -/
theorem exists_isMatching_coversTop_univ_iff_isMuAdmissible {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} (hdeg : ∀ t : T, (G.botNeighborSet t).Countable) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ) ↔ G.IsMuAdmissible := by
  refine ⟨isMuAdmissible_of_exists_isMatching_coversTop_univ, fun hG ↦ ?_⟩
  obtain ⟨MStar, hMax⟩ := exists_maximal_isBotClosedMatching G
  refine ⟨MStar, hMax.prop.1, (coversTop_def MStar Set.univ).mpr fun x₀ _ ↦ ?_⟩
  by_contra hx₀
  let S' : Set S := {s : S | ¬ ∃ t : T, (s, t) ∈ MStar}
  let T' : Set T := {t : T | ¬ ∃ s : S, (s, t) ∈ MStar}
  have hclosed : ∀ s ∈ S', G.topNeighborSet s ⊆ T' := by
    rintro s hs t ht ⟨s₁, hs₁t⟩
    exact hs (hMax.prop.2 hs₁t ((mem_botNeighborSet G t s).mpr ((mem_topNeighborSet G s t).mp ht)))
  have hG' : (G.induce S' T').IsMuAdmissible := hG.induce_of_topNeighborSet_subset hclosed
  have hdeg' : ∀ b : T', ((G.induce S' T').botNeighborSet b).Countable := by
    intro b
    have hpre : (G.induce S' T').botNeighborSet b = Subtype.val ⁻¹' G.botNeighborSet b.val := by
      ext a; rw [mem_botNeighborSet, Set.mem_preimage, mem_botNeighborSet, induce_adj]
    rw [hpre]
    exact (hdeg b.val).preimage Subtype.val_injective
  obtain ⟨M₁', ⟨hM₁'_match, hM₁'_closed⟩, b₀, hb₀⟩ :=
    exists_nonempty_isBotClosedMatching_of_isMuAdmissible hdeg' hG' ⟨x₀, hx₀⟩
  let M₁ : Set (S × T) := Prod.map Subtype.val Subtype.val '' M₁'
  have hM₁_match : G.IsMatching M₁ := hM₁'_match.induce_image
  have hM₁_mem : ∀ ⦃s : S⦄ ⦃t : T⦄, (s, t) ∈ M₁ → s ∈ S' ∧ t ∈ T' := by
    rintro s t ⟨⟨a, b⟩, _, hEq⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at hEq
    exact ⟨hEq.1 ▸ a.property, hEq.2 ▸ b.property⟩
  have hUnion_closed : IsBotClosedMatching G (MStar ∪ M₁) := by
    refine ⟨(isMatching_def G _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Set.union_subset hMax.prop.1.subset_edgeSet hM₁_match.subset_edgeSet
    · rintro s t₁ t₂ (h₁ | h₁) (h₂ | h₂)
      · exact hMax.prop.1.eq_of_left h₁ h₂
      · exact False.elim ((hM₁_mem h₂).1 ⟨t₁, h₁⟩)
      · exact False.elim ((hM₁_mem h₁).1 ⟨t₂, h₂⟩)
      · exact hM₁_match.eq_of_left h₁ h₂
    · rintro s₁ s₂ t (h₁ | h₁) (h₂ | h₂)
      · exact hMax.prop.1.eq_of_right h₁ h₂
      · exact False.elim ((hM₁_mem h₂).2 ⟨s₁, h₁⟩)
      · exact False.elim ((hM₁_mem h₁).2 ⟨s₂, h₂⟩)
      · exact hM₁_match.eq_of_right h₁ h₂
    · rintro s t (hst | ⟨⟨a, b⟩, hab, hEq⟩) u hu
      · obtain ⟨t', ht'⟩ := hMax.prop.2 hst hu
        exact ⟨t', Or.inl ht'⟩
      · simp only [Prod.map_apply, Prod.mk.injEq] at hEq
        by_cases hu_cov : ∃ t' : T, (u, t') ∈ MStar
        · obtain ⟨t', ht'⟩ := hu_cov
          exact ⟨t', Or.inl ht'⟩
        · have hu_adj : (⟨u, hu_cov⟩ : S') ∈ (G.induce S' T').botNeighborSet b := by
            rw [mem_botNeighborSet, induce_adj, hEq.2]
            exact (mem_botNeighborSet G t u).mp hu
          obtain ⟨b', hb'⟩ := hM₁'_closed hab hu_adj
          exact ⟨b'.val, Or.inr ⟨(⟨u, hu_cov⟩, b'), hb', rfl⟩⟩
  have hsub : MStar ∪ M₁ ⊆ MStar := hMax.le_of_ge hUnion_closed Set.subset_union_left
  exact hx₀ ⟨b₀.val, hsub (Or.inr ⟨(⟨x₀, hx₀⟩, b₀), hb₀, rfl⟩)⟩

/-- **Wojciechowski's Criterion** (functional neighbor-selection form): when every bottom vertex
`t : T` of `G : BipartiteGraph S T` has countable degree, there exists an injective neighbor
selection `φ : S → T` if and only if `G` is $\mu$-admissible. -/
theorem exists_injective_adj_iff_isMuAdmissible {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} (hdeg : ∀ t : T, (G.botNeighborSet t).Countable) :
    (∃ φ : S → T, Function.Injective φ ∧ ∀ s : S, G.Adj s (φ s)) ↔ G.IsMuAdmissible :=
  (exists_isMatching_coversTop_univ_iff G).symm.trans
    (exists_isMatching_coversTop_univ_iff_isMuAdmissible hdeg)

/-- **Wojciechowski's Criterion** (explicit transfinite-string margin form): when every bottom
vertex `t : T` of `G : BipartiteGraph S T` has countable degree, `G` admits a matching covering `S`
if and only if `0 ≤ mu f` for every injective `G`-saturated transfinite string
`f : Set.Iio α → S ⊕ T`. -/
theorem exists_isMatching_coversTop_univ_iff_forall_mu_nonneg {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} (hdeg : ∀ t : T, (G.botNeighborSet t).Countable) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ) ↔
      ∀ (α : Ordinal.{max u v}) (f : Set.Iio α → S ⊕ T),
        Function.Injective f → G.IsSaturated f → 0 ≤ mu f :=
  (exists_isMatching_coversTop_univ_iff_isMuAdmissible hdeg).trans <|
    (isMuAdmissible_def G).trans ⟨fun h α ↦ @h α, fun h α ↦ h α⟩

/-- **Dual Wojciechowski Criterion** (`CoversBot` form): when every top vertex `s : S` of
`G : BipartiteGraph S T` has countable degree, `G` admits a matching covering `T` on the bottom if
and only if the part-swapped dual graph `G.swap` is $\mu$-admissible. -/
theorem exists_isMatching_coversBot_univ_iff_swap_isMuAdmissible {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} (hdeg : ∀ s : S, (G.topNeighborSet s).Countable) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversBot M Set.univ) ↔ G.swap.IsMuAdmissible := by
  have hdeg' : ∀ s : S, (G.swap.botNeighborSet s).Countable := by
    intro s; rw [botNeighborSet_swap]; exact hdeg s
  rw [← exists_isMatching_coversTop_univ_iff_isMuAdmissible hdeg']
  refine ⟨fun ⟨M, hM, hC⟩ ↦ ⟨Prod.swap '' M, (isMatching_swap_iff G M).mpr hM,
    (coversTop_swap_iff M Set.univ).mpr hC⟩, fun ⟨M', hM', hC'⟩ ↦ ?_⟩
  refine ⟨Prod.swap '' M', ?_, (coversBot_swap_iff M' Set.univ).mpr hC'⟩
  have hM'' := (isMatching_swap_iff G.swap M').mpr hM'
  rwa [swap_swap] at hM''

end Wojciechowski

/-! ### 2. Sharpness of the Countable Bottom-Degree Hypothesis -/

section Sharpness

private lemma mu_nonneg_of_topRange_eq_empty {S : Type u} {T : Type v}
    {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T} (hemp : topRange f = ∅) :
    0 ≤ mu f := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [mu_zero]
  | add_one β ih =>
    have hemp' : topRange (restrictLe f (lt_add_one β).le) = ∅ :=
      Set.eq_empty_of_subset (topRange_restrictLe_subset f (lt_add_one β).le) hemp
    rcases hlast : f ⟨β, lt_add_one β⟩ with s | t
    · have hs : s ∈ topRange f := mem_topRange_iff.mpr ⟨⟨β, lt_add_one β⟩, hlast⟩
      rw [hemp] at hs; exact False.elim hs
    · rw [mu_add_one_inr hlast]
      exact (WithBotTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans
        (add_le_add_left (ih hemp') ((1 : ℤ) : EInt))
  | limit α hα ih =>
    rw [mu_limit_eq_iSup_iInf hα f]
    exact le_iSup_of_le ⟨0, hα.bot_lt⟩ (le_iInf₂ fun β _ ↦
      ih β.val β.property.out (Set.eq_empty_of_subset
          (topRange_restrictLe_subset f β.property.out.le) hemp))

private lemma mu_restrictLe_nat_eq_of_topRange_eq_empty {S : Type u} {T : Type v}
    {g : Set.Iio Ordinal.omega0.{w} → S ⊕ T} (hemp : topRange g = ∅) (n : ℕ) :
    mu (restrictLe g (Ordinal.lt_omega0.mpr ⟨n, rfl⟩).le) = ((n : ℤ) : EInt) := by
  induction n with
  | zero =>
    have hEq : mu (restrictLe g (Ordinal.lt_omega0.mpr ⟨0, rfl⟩).le) =
        mu (restrictLe g (bot_le : (0 : Ordinal.{w}) ≤ Ordinal.omega0)) := by congr! 1
    rw [hEq, mu_zero]; rfl
  | succ k ih =>
    have hk1 : ((k + 1 : ℕ) : Ordinal.{w}) = (k : Ordinal.{w}) + 1 := Nat.cast_add_one k
    have hle1 : (k : Ordinal.{w}) + 1 ≤ Ordinal.omega0.{w} :=
      hk1 ▸ (Ordinal.lt_omega0.mpr ⟨k + 1, rfl⟩).le
    have hEq1 : mu (restrictLe g (Ordinal.lt_omega0.mpr ⟨k + 1, rfl⟩).le) =
        mu (restrictLe g hle1) := by congr! 1
    rw [hEq1]
    let lastIdx : Set.Iio ((k : Ordinal.{w}) + 1) :=
      ⟨(k : Ordinal.{w}), Set.mem_Iio.mpr (lt_add_one (k : Ordinal.{w}))⟩
    rcases hlast : restrictLe g hle1 lastIdx with s | t
    · rw [restrictLe_apply] at hlast
      exact False.elim (Set.notMem_empty s (hemp ▸ mem_topRange_iff.mpr ⟨_, hlast⟩))
    · rw [mu_add_one_inr hlast, restrictLe_restrictLe, ih]
      change (((k : ℤ) + 1 : ℤ) : EInt) = (((k + 1 : ℕ) : ℤ) : EInt); congr 1

private lemma completeGraph_isMuAdmissible_of_infinite (S : Type u) (T : Type v) [Infinite T] :
    (completeGraph S T).IsMuAdmissible := by
  refine (isMuAdmissible_def (completeGraph S T)).mpr fun α f _ hf_sat ↦ ?_
  rcases (topRange f).eq_empty_or_nonempty with hemp | ⟨s, hs⟩
  · exact mu_nonneg_of_topRange_eq_empty hemp
  · let P : Set Ordinal.{max u v} := {ξ | ∃ (hξ : ξ < α) (s : S), f ⟨ξ, hξ⟩ = Sum.inl s}
    have hP_ne : P.Nonempty := let ⟨⟨ξ, hξ⟩, hfξ⟩ := mem_topRange_iff.mp hs; ⟨ξ, hξ, s, hfξ⟩
    let ξ₀ : Ordinal.{max u v} := wellFounded_lt.min P hP_ne
    obtain ⟨hξ₀, s₀, hs₀⟩ := wellFounded_lt.min_mem P hP_ne
    have htop_ξ₀ : topRange (restrictLe f hξ₀.le) = ∅ := by
      ext x; simp only [mem_topRange_iff, restrictLe_apply, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨⟨ζ, hζ⟩, hfs⟩ ↦ wellFounded_lt.not_lt_min P ⟨hζ.out.trans hξ₀, x, hfs⟩ hζ.out
    have hbot_inf : (botRange (restrictLe f hξ₀.le)).Infinite :=
      Set.infinite_univ.mono fun t _ ↦ (isSaturated_def _ f).mp hf_sat ⟨ξ₀, hξ₀⟩ s₀ hs₀
        ((mem_topNeighborSet _ s₀ t).mpr (completeGraph_adj s₀ t))
    have hω_le_ξ₀ : Ordinal.omega0 ≤ ξ₀ := le_of_not_gt fun hlt ↦
      hbot_inf (finite_botRange_of_lt_omega0 hlt (restrictLe f hξ₀.le))
    have hω_le_α : Ordinal.omega0 ≤ α := hω_le_ξ₀.trans hξ₀.le
    let g : Set.Iio Ordinal.omega0.{max u v} → S ⊕ T := restrictLe f hω_le_α
    have hg_top : topRange g = ∅ := Set.eq_empty_of_subset
      (topRange_restrictLe_subset (restrictLe f hξ₀.le) hω_le_ξ₀) htop_ξ₀
    have hmu_g_ge : ∀ m : ℕ, ((m : ℤ) : EInt) ≤ mu g := fun m ↦ by
      rw [mu_limit_eq_iSup_iInf Ordinal.isSuccLimit_omega0 g]
      refine le_iSup_of_le ⟨(m : Ordinal.{max u v}), Ordinal.lt_omega0.mpr ⟨m, rfl⟩⟩
        (le_iInf₂ fun ⟨β, hβlt⟩ hβ ↦ ?_)
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hβlt.out
      have hmk : m ≤ k := Nat.cast_le.mp (Subtype.mk_le_mk.mp hβ.out)
      rw [mu_restrictLe_nat_eq_of_topRange_eq_empty hg_top k, WithBotTop.coe_le_coe]; omega
    have hmu_g_top : mu g = ⊤ := by
      by_contra hne_top
      induction hmu_val : mu g using WithBotTop.rec with
      | bot => exact (WithBot.bot_lt_coe (0 : WithTop ℤ)).not_ge (hmu_val ▸ hmu_g_ge 0)
      | coe z =>
        have hz := hmu_val ▸ hmu_g_ge (z.toNat + 1)
        rw [WithBotTop.coe_le_coe] at hz; omega
      | top => exact hne_top hmu_val
    rw [mu_eq_top_of_restrictLe_eq_top hω_le_α hmu_g_top]; exact le_top

/-- **Sharpness of the Countable Bottom-Degree Hypothesis**: for any uncountable top type `S` and
countably infinite bottom type `T`, the complete bipartite graph `completeGraph S T` has countable
top degrees and uncountable bottom degrees, is $\mu$-admissible, and admits no matching covering
`S`. -/
theorem completeGraph_isMuAdmissible_not_coversTop_of_not_countable
    (S : Type u) (T : Type v) (hS : ¬ Countable S) [Countable T] [Infinite T] :
    ((∀ s : S, ((completeGraph S T).topNeighborSet s).Countable) ∧
      ∀ t : T, ¬ ((completeGraph S T).botNeighborSet t).Countable) ∧
    (completeGraph S T).IsMuAdmissible ∧
    ¬ ∃ M : Set (S × T), (completeGraph S T).IsMatching M ∧ CoversTop M Set.univ := by
  refine ⟨⟨fun _ ↦ Set.to_countable _, fun t ht ↦ hS ?_⟩,
    completeGraph_isMuAdmissible_of_infinite S T, fun hM ↦ hS ?_⟩
  · have huniv : (completeGraph S T).botNeighborSet t = Set.univ := by
      ext s; simp only [mem_botNeighborSet, completeGraph_adj, Set.mem_univ]
    rwa [huniv, Set.countable_univ_iff] at ht
  · obtain ⟨φ, hφ_inj, _⟩ := (exists_isMatching_coversTop_univ_iff (completeGraph S T)).mp hM
    exact Function.Injective.countable hφ_inj

/-- Concrete zero-hypothesis sharpness witness on `completeGraph (Set ℕ) ℕ`
($K_{\mathcal{P}(\mathbb{N}), \mathbb{N}}$): every top vertex has countable degree, every bottom
vertex has uncountable degree, the graph is $\mu$-admissible, and no matching covers `Set ℕ`. -/
theorem completeGraph_set_nat_nat_sharpness :
    ((∀ s : Set ℕ, ((completeGraph (Set ℕ) ℕ).topNeighborSet s).Countable) ∧
      ∀ t : ℕ, ¬ ((completeGraph (Set ℕ) ℕ).botNeighborSet t).Countable) ∧
    (completeGraph (Set ℕ) ℕ).IsMuAdmissible ∧
    ¬ ∃ M : Set (Set ℕ × ℕ),
      (completeGraph (Set ℕ) ℕ).IsMatching M ∧ CoversTop M Set.univ := by
  refine completeGraph_isMuAdmissible_not_coversTop_of_not_countable (Set ℕ) ℕ fun hc ↦ ?_
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injective.mp (Set.countable_univ_iff.mpr hc)
  exact Function.cantor_injective (fun s ↦ f ⟨s, trivial⟩) fun _ _ h ↦ Subtype.mk.inj (hf h)

end Sharpness

end BipartiteGraph
