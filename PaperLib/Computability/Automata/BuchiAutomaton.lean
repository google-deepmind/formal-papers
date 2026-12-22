module

public import PaperLib.Computability.Automata.Buchi
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

/-!
# Nondeterministic Büchi Automata: Block Grouping, Co-Determinism, and Adjacency Matrices

This module extends the canonical nondeterministic Büchi automaton API (`NBA` from
`PaperLib.Computability.Automata.Buchi`) with finite-sequence run bridges, infinite runs,
union and synchronous product automata, `m`-step block grouping, determinism and co-determinism,
and state-transition adjacency matrices over arbitrary and finite state spaces and alphabets:

1. **Finite-run and infinite-run bridges**: explicit `Fin (w.length + 1) → σ` state-sequence
   characterizations of `NBA.HasFiniteRun` (`NBA.hasFiniteRun_iff_exists_finSeq`) and finite-word
   acceptance in `A.toNFA A.accept` (`NBA.acceptsFinite_iff_exists_finSeq`), infinite runs
   (`NBA.IsInfiniteRun`, `NBA.IsInfiniteRun.shift`, `NBA.IsInfiniteRun.hasFiniteRun_ofFn`,
   `NBA.IsInfiniteRun.hasFiniteRun_ofFn_zero`), run decomposition
   (`NBA.isRunFrom_iff_zero_and_isInfiniteRun`), full-accepting simplification
   (`NBA.isAcceptingRun_of_accept_eq_univ`, `NBA.mem_language_iff_of_accept_eq_univ`), and
   finite-state Büchi recognizability (`NBA.IsBuchiRecognizable`).
2. **Union and synchronous product automata**: disjoint-sum union (`NBA.union`,
   `NBA.language_union`, `NBA.IsBuchiRecognizable.union`), synchronous product (`NBA.prod`,
   `NBA.hasFiniteRun_prod_iff`, `NBA.isInfiniteRun_prod_iff`, `NBA.language_prod_subset`,
   `NBA.language_prod_of_accept_eq_univ`), and a two-state unary sharpness counterexample
   (`NBA.exists_language_prod_ne_inter`).
3. **Block grouping, determinism, and co-determinism**: `m`-step block automata
   (`NBA.blockAutomaton`, `NBA.language_blockAutomaton_of_accept_eq_univ`), deterministic
   transitions (`NBA.HasDeterministicTransitions`), co-determinism (`NBA.IsCoDeterministic`,
   `NBA.IsCoDeterministic.finSeq_subsingleton`,
   `NBA.IsCoDeterministic.hasFiniteRun_left_subsingleton`, `NBA.IsCoDeterministic.blockAutomaton`),
   and deterministic–co-deterministic product path uniqueness and cardinality bounds
   (`NBA.prod_finSeq_subsingleton_of_det_coDet`, `NBA.prod_finSeq_ncard_le_of_det_coDet`).
4. **Adjacency matrix, block matrix powers, and communicating-class tails**: the real
   state-transition adjacency matrix (`NBA.adjacencyMatrix`, `NBA.exists_nat_adjacencyMatrix_eq`,
   `NBA.adjacencyMatrix_blockAutomaton_eq_pow`) and communicating-class tail decomposition of
   infinite runs (`NBA.exists_communicatingClass_tail_of_isInfiniteRun`).

## Main declarations

* `NBA.hasFiniteRun_iff_exists_finSeq`, `NBA.acceptsFinite_iff_exists_finSeq`,
  `NBA.IsInfiniteRun`, `NBA.IsInfiniteRun.shift`, `NBA.IsInfiniteRun.hasFiniteRun_ofFn`,
  `NBA.IsInfiniteRun.hasFiniteRun_ofFn_zero`, `NBA.isRunFrom_iff_zero_and_isInfiniteRun`,
  `NBA.isAcceptingRun_of_accept_eq_univ`, `NBA.mem_language_iff_of_accept_eq_univ`,
  `NBA.IsBuchiRecognizable`.
* `NBA.union`, `NBA.union_step_inl`, `NBA.union_step_inr`, `NBA.union_start`, `NBA.union_accept`,
  `NBA.language_union`, `NBA.IsBuchiRecognizable.union`, `NBA.prod`, `NBA.hasFiniteRun_prod_iff`,
  `NBA.isInfiniteRun_prod_iff`, `NBA.language_prod_subset`,
  `NBA.language_prod_of_accept_eq_univ_left`, `NBA.language_prod_of_accept_eq_univ_right`,
  `NBA.language_prod_of_accept_eq_univ`, `NBA.exists_language_prod_ne_inter`.
* `NBA.blockAutomaton`, `NBA.language_blockAutomaton_of_accept_eq_univ`,
  `NBA.HasDeterministicTransitions`, `NBA.HasDeterministicTransitions.finSeq_subsingleton`,
  `NBA.IsCoDeterministic`, `NBA.IsCoDeterministic.finSeq_subsingleton`,
  `NBA.IsCoDeterministic.hasFiniteRun_left_subsingleton`, `NBA.IsCoDeterministic.blockAutomaton`,
  `NBA.prod_finSeq_subsingleton_of_det_coDet`, `NBA.prod_finSeq_ncard_le_of_det_coDet`.
* `NBA.adjacencyMatrix`, `NBA.exists_nat_adjacencyMatrix_eq`,
  `NBA.adjacencyMatrix_blockAutomaton_eq_pow`,
  `NBA.exists_communicatingClass_tail_of_isInfiniteRun`.
-/

public section

namespace NBA

open scoped Matrix

/-! ### 1. Finite-run and infinite-run bridges -/

section Runs

variable {α σ : Type*}

/-- Characterization of `NBA.HasFiniteRun` via explicit `Fin (w.length + 1) → σ` state
sequences. -/
theorem hasFiniteRun_iff_exists_finSeq (A : NBA α σ) (q : σ) (w : List α) (q' : σ) :
    A.HasFiniteRun q q' w ↔
      ∃ p : Fin (w.length + 1) → σ,
        p 0 = q ∧ p (Fin.last w.length) = q' ∧
          ∀ k : Fin w.length, p k.succ ∈ A.step (p k.castSucc) (w.get k) := by
  induction w generalizing q with
  | nil =>
    simp only [hasFiniteRun_nil, List.length_nil]
    exact ⟨fun h ↦ ⟨fun _ ↦ q, rfl, h.symm, fun k ↦ Fin.elim0 k⟩,
      fun ⟨_, hp0, hpl, _⟩ ↦ hpl.symm.trans hp0⟩
  | cons a w ih =>
    rw [hasFiniteRun_cons]
    constructor
    · rintro ⟨q₁, he, hrun⟩
      obtain ⟨p, hp0, hpl, hpe⟩ := (ih q₁).mp hrun
      refine ⟨Fin.cons q p, rfl, ?_, fun k ↦ ?_⟩
      · have hlast : Fin.last (a :: w).length = (Fin.last w.length).succ := rfl
        rw [hlast, Fin.cons_succ, hpl]
      · refine Fin.cases ?_ (fun i ↦ ?_) k
        · simpa [hp0] using he
        · rw [Fin.castSucc_succ]
          simpa using hpe i
    · rintro ⟨p', hp'0, hp'l, hp'e⟩
      refine ⟨p' (0 : Fin (w.length + 1)).succ, ?_, (ih _).mpr ⟨fun i ↦ p' i.succ, rfl, hp'l, ?_⟩⟩
      · have h0 := hp'e 0
        simpa [hp'0] using h0
      · intro i
        have hi := hp'e i.succ
        rw [Fin.castSucc_succ] at hi
        simpa using hi

/-- Characterization of finite-word acceptance in `A.toNFA A.accept` via `Fin (w.length + 1) → σ`
state sequences. -/
theorem acceptsFinite_iff_exists_finSeq (A : NBA α σ) (w : List α) :
    w ∈ (A.toNFA A.accept).accepts ↔
      ∃ p : Fin (w.length + 1) → σ,
        p 0 ∈ A.start ∧ p (Fin.last w.length) ∈ A.accept ∧
          ∀ k : Fin w.length, p k.succ ∈ A.step (p k.castSucc) (w.get k) := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨qₙ, hqₙ, heval⟩
    rw [NFA.mem_evalFrom_iff_exists] at heval
    obtain ⟨q₀, hq₀, hrun⟩ := heval
    have hfin : A.HasFiniteRun q₀ qₙ w := hrun
    obtain ⟨p, rfl, rfl, hpe⟩ := (A.hasFiniteRun_iff_exists_finSeq q₀ w qₙ).mp hfin
    exact ⟨p, hq₀, hqₙ, hpe⟩
  · rintro ⟨p, hp0, hpl, hpe⟩
    refine ⟨p (Fin.last w.length), hpl, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    refine ⟨p 0, hp0, ?_⟩
    exact (A.hasFiniteRun_iff_exists_finSeq (p 0) w (p (Fin.last w.length))).mpr ⟨p, rfl, rfl, hpe⟩

/-- An infinite sequence `r : ℕ → σ` is an infinite run in `A` labeled by `w : ℕ → α` if every
step `r (k + 1)` belongs to `A.step (r k) (w k)`. -/
@[expose]
def IsInfiniteRun (A : NBA α σ) (w : ℕ → α) (r : ℕ → σ) : Prop :=
  ∀ k : ℕ, r (k + 1) ∈ A.step (r k) (w k)

theorem isInfiniteRun_def (A : NBA α σ) (w : ℕ → α) (r : ℕ → σ) :
    A.IsInfiniteRun w r ↔ ∀ k : ℕ, r (k + 1) ∈ A.step (r k) (w k) := Iff.rfl

theorem isInfiniteRun_iff (A : NBA α σ) (w : ℕ → α) (r : ℕ → σ) :
    A.IsInfiniteRun w r ↔ ∀ k : ℕ, r (k + 1) ∈ A.step (r k) (w k) := Iff.rfl

/-- Shifting an infinite run by `n` steps yields an infinite run on the shifted word. -/
theorem IsInfiniteRun.shift {A : NBA α σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : A.IsInfiniteRun w r) (n : ℕ) :
    A.IsInfiniteRun (fun k ↦ w (n + k)) (fun k ↦ r (n + k)) := fun k ↦ by
  simpa [Nat.add_assoc] using hr (n + k)

/-- Every length-`n` window starting at index `m` along an infinite run forms a finite run from
`r m` to `r (m + n)`. -/
theorem IsInfiniteRun.hasFiniteRun_ofFn {A : NBA α σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : A.IsInfiniteRun w r) (m n : ℕ) :
    A.HasFiniteRun (r m) (r (m + n)) (List.ofFn (fun i : Fin n ↦ w (m + i))) := by
  have hsub := A.hasFiniteRun_subsegment_of_isRunFrom
    (q := r 0) (w := w) (r := r) ⟨rfl, hr⟩ (Nat.le_add_right m n)
  simpa [Nat.add_sub_cancel_left] using hsub

/-- Every length-`n` prefix of an infinite run forms a finite run from `r 0` to `r n`. -/
theorem IsInfiniteRun.hasFiniteRun_ofFn_zero {A : NBA α σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : A.IsInfiniteRun w r) (n : ℕ) :
    A.HasFiniteRun (r 0) (r n) (List.ofFn (fun i : Fin n ↦ w i)) :=
  A.hasFiniteRun_of_isRunFrom ⟨rfl, hr⟩ n

/-- `A.IsRunFrom q w r` holds iff `r 0 = q` and `r` is an infinite run of `A` on `w`. -/
theorem isRunFrom_iff_zero_and_isInfiniteRun (A : NBA α σ) (q : σ) (w : ℕ → α) (r : ℕ → σ) :
    A.IsRunFrom q w r ↔ r 0 = q ∧ A.IsInfiniteRun w r := Iff.rfl

/-- When every state of `A` is accepting (`A.accept = Set.univ`), every infinite sequence
`r : ℕ → σ` satisfies `A.IsAcceptingRun r`. -/
theorem isAcceptingRun_of_accept_eq_univ {A : NBA α σ} (hT : A.accept = Set.univ) (r : ℕ → σ) :
    A.IsAcceptingRun r := fun i ↦ ⟨i, le_rfl, hT ▸ Set.mem_univ (r i)⟩

/-- When `A.accept = Set.univ`, `w ∈ A.language` iff there exists an infinite run on `w`
starting in `A.start`. -/
theorem mem_language_iff_of_accept_eq_univ {A : NBA α σ} (hT : A.accept = Set.univ) (w : ℕ → α) :
    w ∈ A.language ↔ ∃ r : ℕ → σ, r 0 ∈ A.start ∧ A.IsInfiniteRun w r := by
  constructor
  · rintro ⟨q, hq, r, hr, _⟩
    exact ⟨r, hr.1.symm ▸ hq, hr.2⟩
  · rintro ⟨r, h0, hr⟩
    exact ⟨r 0, h0, r, ⟨rfl, hr⟩, isAcceptingRun_of_accept_eq_univ hT r⟩

/-- An `ω`-language `L ⊆ (ℕ → α)` is Büchi-recognizable if it equals `A.language` for some
nondeterministic Büchi automaton `A` on a finite state type `σ`. -/
@[expose]
def IsBuchiRecognizable (L : Set (ℕ → α)) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (A : NBA α σ), A.language = L

theorem isBuchiRecognizable_def (L : Set (ℕ → α)) :
    IsBuchiRecognizable L ↔
      ∃ (σ : Type) (_ : Fintype σ) (A : NBA α σ), A.language = L := Iff.rfl

theorem isBuchiRecognizable_iff (L : Set (ℕ → α)) :
    IsBuchiRecognizable L ↔
      ∃ (σ : Type) (_ : Fintype σ) (A : NBA α σ), A.language = L := Iff.rfl

end Runs

/-! ### 2. Disjoint-sum union and synchronous product automata -/

section UnionAndProd

variable {α σ₁ σ₂ : Type*}

/-- Disjoint-sum union of two nondeterministic Büchi automata on `σ₁ ⊕ σ₂`. -/
@[expose]
def union (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) : NBA α (σ₁ ⊕ σ₂) where
  step q a := match q with
    | Sum.inl q₁ => Sum.inl '' A₁.step q₁ a
    | Sum.inr q₂ => Sum.inr '' A₂.step q₂ a
  start := {q | Sum.elim (· ∈ A₁.start) (· ∈ A₂.start) q}
  accept := {q | Sum.elim (· ∈ A₁.accept) (· ∈ A₂.accept) q}

theorem union_def (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    A₁.union A₂ =
      { step := fun q a ↦ match q with
          | Sum.inl q₁ => Sum.inl '' A₁.step q₁ a
          | Sum.inr q₂ => Sum.inr '' A₂.step q₂ a
        start := {q | Sum.elim (· ∈ A₁.start) (· ∈ A₂.start) q}
        accept := {q | Sum.elim (· ∈ A₁.accept) (· ∈ A₂.accept) q} } := rfl

@[simp, grind =]
theorem union_step_inl (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) (q₁ : σ₁) (a : α) :
    (A₁.union A₂).step (Sum.inl q₁) a = Sum.inl '' A₁.step q₁ a := rfl

@[simp, grind =]
theorem union_step_inr (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) (q₂ : σ₂) (a : α) :
    (A₁.union A₂).step (Sum.inr q₂) a = Sum.inr '' A₂.step q₂ a := rfl

@[simp, grind =]
theorem union_start (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (A₁.union A₂).start = {q | Sum.elim (· ∈ A₁.start) (· ∈ A₂.start) q} := rfl

@[simp, grind =]
theorem union_accept (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (A₁.union A₂).accept = {q | Sum.elim (· ∈ A₁.accept) (· ∈ A₂.accept) q} := rfl

private lemma eq_inl_of_isInfiniteRun_union {A₁ : NBA α σ₁} {A₂ : NBA α σ₂}
    {w : ℕ → α} {r : ℕ → σ₁ ⊕ σ₂}
    (hr : (A₁.union A₂).IsInfiniteRun w r) {q₀ : σ₁} (h0 : r 0 = Sum.inl q₀) :
    ∀ n : ℕ, r n = Sum.inl (Sum.elim id (fun _ ↦ q₀) (r n))
  | 0 => by simp [h0]
  | n + 1 => by
    have hstep := hr n
    rw [eq_inl_of_isInfiniteRun_union hr h0 n, union_step_inl] at hstep
    obtain ⟨s', _, hs'⟩ := hstep
    rw [← hs']
    rfl

private lemma eq_inr_of_isInfiniteRun_union {A₁ : NBA α σ₁} {A₂ : NBA α σ₂}
    {w : ℕ → α} {r : ℕ → σ₁ ⊕ σ₂}
    (hr : (A₁.union A₂).IsInfiniteRun w r) {q₀ : σ₂} (h0 : r 0 = Sum.inr q₀) :
    ∀ n : ℕ, r n = Sum.inr (Sum.elim (fun _ ↦ q₀) id (r n))
  | 0 => by simp [h0]
  | n + 1 => by
    have hstep := hr n
    rw [eq_inr_of_isInfiniteRun_union hr h0 n, union_step_inr] at hstep
    obtain ⟨s', _, hs'⟩ := hstep
    rw [← hs']
    rfl

/-- The `ω`-language of the disjoint-sum automaton `A₁.union A₂` is the union of the `ω`-languages
of `A₁` and `A₂`. -/
@[simp]
theorem language_union (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (A₁.union A₂).language = A₁.language ∪ A₂.language := by
  ext w
  constructor
  · rintro ⟨q, hinit, r, ⟨hr0, hr⟩, hacc⟩
    rcases h0 : r 0 with q₀ | q₀
    · rw [← hr0, h0] at hinit
      have hinl := eq_inl_of_isInfiniteRun_union hr h0
      let r₁ : ℕ → σ₁ := fun n ↦ Sum.elim id (fun _ ↦ q₀) (r n)
      refine Or.inl ⟨q₀, hinit, r₁, ⟨by simp [r₁, h0], fun k ↦ ?_⟩, fun i ↦ ?_⟩
      · have hk := hr k
        rw [hinl k, hinl (k + 1), union_step_inl] at hk
        obtain ⟨s, hs, hseq⟩ := hk
        dsimp only [r₁]
        exact Sum.inl_injective hseq ▸ hs
      · obtain ⟨j, hj, hmem⟩ := hacc i
        change r j ∈ (A₁.union A₂).accept at hmem
        rw [hinl j] at hmem
        exact ⟨j, hj, hmem⟩
    · rw [← hr0, h0] at hinit
      have hinr := eq_inr_of_isInfiniteRun_union hr h0
      let r₂ : ℕ → σ₂ := fun n ↦ Sum.elim (fun _ ↦ q₀) id (r n)
      refine Or.inr ⟨q₀, hinit, r₂, ⟨by simp [r₂, h0], fun k ↦ ?_⟩, fun i ↦ ?_⟩
      · have hk := hr k
        rw [hinr k, hinr (k + 1), union_step_inr] at hk
        obtain ⟨s, hs, hseq⟩ := hk
        dsimp only [r₂]
        exact Sum.inr_injective hseq ▸ hs
      · obtain ⟨j, hj, hmem⟩ := hacc i
        change r j ∈ (A₁.union A₂).accept at hmem
        rw [hinr j] at hmem
        exact ⟨j, hj, hmem⟩
  · rintro (⟨q₁, hq₁, r₁, ⟨hr0, hr₁⟩, hacc₁⟩ | ⟨q₂, hq₂, r₂, ⟨hr0, hr₂⟩, hacc₂⟩)
    · refine ⟨Sum.inl q₁, hq₁, fun n ↦ Sum.inl (r₁ n), ⟨congrArg Sum.inl hr0, fun k ↦ ?_⟩, ?_⟩
      · rw [union_step_inl]
        exact ⟨r₁ (k + 1), hr₁ k, rfl⟩
      · intro i
        obtain ⟨j, hj, hjacc⟩ := hacc₁ i
        exact ⟨j, hj, hjacc⟩
    · refine ⟨Sum.inr q₂, hq₂, fun n ↦ Sum.inr (r₂ n), ⟨congrArg Sum.inr hr0, fun k ↦ ?_⟩, ?_⟩
      · rw [union_step_inr]
        exact ⟨r₂ (k + 1), hr₂ k, rfl⟩
      · intro i
        obtain ⟨j, hj, hjacc⟩ := hacc₂ i
        exact ⟨j, hj, hjacc⟩

/-- Büchi-recognizable `ω`-languages are closed under binary union. -/
theorem IsBuchiRecognizable.union {L₁ L₂ : Set (ℕ → α)}
    (h₁ : IsBuchiRecognizable L₁) (h₂ : IsBuchiRecognizable L₂) :
    IsBuchiRecognizable (L₁ ∪ L₂) := by
  obtain ⟨σ₁, hσ₁, A₁, rfl⟩ := h₁
  obtain ⟨σ₂, hσ₂, A₂, rfl⟩ := h₂
  exact ⟨σ₁ ⊕ σ₂, @instFintypeSum σ₁ σ₂ hσ₁ hσ₂, A₁.union A₂, A₁.language_union A₂⟩

/-- Synchronous product of two nondeterministic Büchi automata on `σ₁ × σ₂`, with initial set
`A₁.start ×ˢ A₂.start`, accepting set `A₁.accept ×ˢ A₂.accept`, and componentwise transitions. -/
@[expose]
def prod (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) : NBA α (σ₁ × σ₂) where
  step q a := A₁.step q.1 a ×ˢ A₂.step q.2 a
  start := A₁.start ×ˢ A₂.start
  accept := A₁.accept ×ˢ A₂.accept

theorem prod_def (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    A₁.prod A₂ =
      { step := fun q a ↦ A₁.step q.1 a ×ˢ A₂.step q.2 a
        start := A₁.start ×ˢ A₂.start
        accept := A₁.accept ×ˢ A₂.accept } := rfl

@[simp, grind =]
theorem prod_step (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) (q : σ₁ × σ₂) (a : α) :
    (A₁.prod A₂).step q a = A₁.step q.1 a ×ˢ A₂.step q.2 a := rfl

@[simp, grind =]
theorem prod_start (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (A₁.prod A₂).start = A₁.start ×ˢ A₂.start := rfl

@[simp, grind =]
theorem prod_accept (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (A₁.prod A₂).accept = A₁.accept ×ˢ A₂.accept := rfl

@[simp, grind =]
theorem hasFiniteRun_prod_iff (A₁ : NBA α σ₁) (A₂ : NBA α σ₂)
    (q q' : σ₁ × σ₂) (w : List α) :
    (A₁.prod A₂).HasFiniteRun q q' w ↔
      A₁.HasFiniteRun q.1 q'.1 w ∧ A₂.HasFiniteRun q.2 q'.2 w := by
  induction w generalizing q with
  | nil => simp [Prod.ext_iff]
  | cons a w ih =>
    simp only [hasFiniteRun_cons, prod_step, Set.mem_prod, ih, Prod.exists]
    exact ⟨fun ⟨s₁, s₂, ⟨hs₁, hs₂⟩, hp₁, hp₂⟩ ↦ ⟨⟨s₁, hs₁, hp₁⟩, ⟨s₂, hs₂, hp₂⟩⟩,
      fun ⟨⟨s₁, hs₁, hp₁⟩, ⟨s₂, hs₂, hp₂⟩⟩ ↦ ⟨s₁, s₂, ⟨hs₁, hs₂⟩, hp₁, hp₂⟩⟩

/-- An infinite run in `A₁.prod A₂` decomposes into componentwise infinite runs in `A₁` and
`A₂`. -/
@[grind =]
theorem isInfiniteRun_prod_iff (A₁ : NBA α σ₁) (A₂ : NBA α σ₂)
    (w : ℕ → α) (r : ℕ → σ₁ × σ₂) :
    (A₁.prod A₂).IsInfiniteRun w r ↔
      A₁.IsInfiniteRun w (fun n ↦ (r n).1) ∧ A₂.IsInfiniteRun w (fun n ↦ (r n).2) := by
  simp [isInfiniteRun_iff, forall_and]

/-- The `ω`-language of `A₁.prod A₂` is contained in `A₁.language ∩ A₂.language`. -/
theorem language_prod_subset (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (A₁.prod A₂).language ⊆ A₁.language ∩ A₂.language := by
  rintro w ⟨q, ⟨hq₁, hq₂⟩, r, ⟨hr0, hr⟩, hacc⟩
  change (A₁.prod A₂).IsInfiniteRun w r at hr
  rw [isInfiniteRun_prod_iff] at hr
  exact ⟨⟨q.1, hq₁, fun n ↦ (r n).1, ⟨congrArg Prod.fst hr0, hr.1⟩,
      fun i ↦ let ⟨j, hj, hmem⟩ := hacc i; ⟨j, hj, hmem.1⟩⟩,
    ⟨q.2, hq₂, fun n ↦ (r n).2, ⟨congrArg Prod.snd hr0, hr.2⟩,
      fun i ↦ let ⟨j, hj, hmem⟩ := hacc i; ⟨j, hj, hmem.2⟩⟩⟩

/-- When `A₁.accept = Set.univ`, the synchronous product `A₁.prod A₂` recognizes the exact
intersection `A₁.language ∩ A₂.language`. -/
theorem language_prod_of_accept_eq_univ_left {A₁ : NBA α σ₁} {A₂ : NBA α σ₂}
    (h : A₁.accept = Set.univ) :
    (A₁.prod A₂).language = A₁.language ∩ A₂.language := by
  refine Set.Subset.antisymm (A₁.language_prod_subset A₂) ?_
  rintro w ⟨⟨q₁, hq₁, r₁, ⟨hr₁0, hr₁⟩, _⟩, ⟨q₂, hq₂, r₂, ⟨hr₂0, hr₂⟩, hacc₂⟩⟩
  refine ⟨(q₁, q₂), ⟨hq₁, hq₂⟩, fun n ↦ (r₁ n, r₂ n),
    ⟨Prod.ext hr₁0 hr₂0, (isInfiniteRun_prod_iff A₁ A₂ w _).mpr ⟨hr₁, hr₂⟩⟩, fun i ↦ ?_⟩
  obtain ⟨j, hj, hjacc⟩ := hacc₂ i
  exact ⟨j, hj, h ▸ Set.mem_univ (r₁ j), hjacc⟩

/-- When `A₂.accept = Set.univ`, the synchronous product `A₁.prod A₂` recognizes the exact
intersection `A₁.language ∩ A₂.language`. -/
theorem language_prod_of_accept_eq_univ_right {A₁ : NBA α σ₁} {A₂ : NBA α σ₂}
    (h : A₂.accept = Set.univ) :
    (A₁.prod A₂).language = A₁.language ∩ A₂.language := by
  refine Set.Subset.antisymm (A₁.language_prod_subset A₂) ?_
  rintro w ⟨⟨q₁, hq₁, r₁, ⟨hr₁0, hr₁⟩, hacc₁⟩, ⟨q₂, hq₂, r₂, ⟨hr₂0, hr₂⟩, _⟩⟩
  refine ⟨(q₁, q₂), ⟨hq₁, hq₂⟩, fun n ↦ (r₁ n, r₂ n),
    ⟨Prod.ext hr₁0 hr₂0, (isInfiniteRun_prod_iff A₁ A₂ w _).mpr ⟨hr₁, hr₂⟩⟩, fun i ↦ ?_⟩
  obtain ⟨j, hj, hjacc⟩ := hacc₁ i
  exact ⟨j, hj, hjacc, h ▸ Set.mem_univ (r₂ j)⟩

/-- If either factor has `accept = Set.univ`, the synchronous product `A₁.prod A₂` recognizes
`A₁.language ∩ A₂.language`. -/
theorem language_prod_of_accept_eq_univ {A₁ : NBA α σ₁} {A₂ : NBA α σ₂}
    (h : A₁.accept = Set.univ ∨ A₂.accept = Set.univ) :
    (A₁.prod A₂).language = A₁.language ∩ A₂.language :=
  h.elim language_prod_of_accept_eq_univ_left language_prod_of_accept_eq_univ_right

private def toggleRun : ℕ → Bool
  | 0 => false
  | n + 1 => !(toggleRun n)

private lemma toggleRun_even_odd (k : ℕ) :
    toggleRun (2 * k) = false ∧ toggleRun (2 * k + 1) = true := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : toggleRun (2 * (k + 1)) = !(toggleRun (2 * k + 1)) := rfl
    have h2 : toggleRun (2 * (k + 1) + 1) = !(toggleRun (2 * (k + 1))) := rfl
    rw [ih.2] at h1; rw [h1] at h2; exact ⟨h1, h2⟩

/-- Sharpness of the `accept = Set.univ` hypothesis for `NBA.prod`: two deterministic two-state
unary Büchi automata `A₁, A₂ : NBA Unit Bool` toggling `false ↔ true` from `false` with
`A₁.accept = {false}` and `A₂.accept = {true}` both accept `Set.univ`, while their naive product
`A₁.prod A₂` has empty `ω`-language. -/
theorem exists_language_prod_ne_inter :
    ∃ A₁ A₂ : NBA Unit Bool,
      A₁.language = Set.univ ∧
      A₂.language = Set.univ ∧
      (A₁.prod A₂).language = ∅ ∧
      (A₁.prod A₂).language ≠ A₁.language ∩ A₂.language := by
  let A₁ : NBA Unit Bool :=
    { step := fun q _ ↦ {!q}, start := {false}, accept := {false} }
  let A₂ : NBA Unit Bool :=
    { step := fun q _ ↦ {!q}, start := {false}, accept := {true} }
  have hL₁ : A₁.language = Set.univ := by
    refine Set.eq_univ_of_forall fun _ ↦ ⟨false, rfl, toggleRun, ⟨rfl, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
    exact ⟨2 * i, by omega, (toggleRun_even_odd i).1⟩
  have hL₂ : A₂.language = Set.univ := by
    refine Set.eq_univ_of_forall fun _ ↦ ⟨false, rfl, toggleRun, ⟨rfl, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
    exact ⟨2 * i + 1, by omega, (toggleRun_even_odd i).2⟩
  have hprod : (A₁.prod A₂).language = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨q, ⟨hq₁, hq₂⟩, r, ⟨hr0, hr⟩, hacc⟩ ↦ ?_
    have hdiag : ∀ n : ℕ, (r n).1 = (r n).2 := fun n ↦ by
      induction n with
      | zero =>
        have h01 : (r 0).1 = false := by rw [hr0]; exact hq₁
        have h02 : (r 0).2 = false := by rw [hr0]; exact hq₂
        exact h01.trans h02.symm
      | succ n ih =>
        obtain ⟨he₁, he₂⟩ := hr n
        change (r (n + 1)).1 = !(r n).1 at he₁
        change (r (n + 1)).2 = !(r n).2 at he₂
        rw [he₁, he₂, ih]
    obtain ⟨j, _, hj₁, hj₂⟩ := hacc 0
    have heq := hdiag j
    change (r j).1 = false at hj₁
    change (r j).2 = true at hj₂
    rw [hj₁, hj₂] at heq
    exact Bool.false_ne_true heq
  refine ⟨A₁, A₂, hL₁, hL₂, hprod, ?_⟩
  rw [hprod, hL₁, hL₂, Set.univ_inter]
  intro hemp
  have hmem : (fun _ : ℕ ↦ ()) ∈ (Set.univ : Set (ℕ → Unit)) := Set.mem_univ _
  rw [← hemp] at hmem
  exact hmem

end UnionAndProd

/-! ### 3. `m`-step block grouping, determinism, and co-determinism -/

section BlockAndDeterminism

variable {α δ σ σ₁ σ₂ : Type*}

/-- The `m`-step block automaton over alphabet `δ` obtained from `A` via an encoding
`enc : (Fin m → α) → δ`, retaining `A.start` and `A.accept` and stepping from `q` to `q'` on `b`
whenever `b = enc w` for some block `w : Fin m → α` labeling a finite run from `q` to `q'` in
`A`. -/
@[expose]
def blockAutomaton (A : NBA α σ) (m : ℕ) (enc : (Fin m → α) → δ) : NBA δ σ where
  step q b := {q' | ∃ w : Fin m → α, enc w = b ∧ A.HasFiniteRun q q' (List.ofFn w)}
  start := A.start
  accept := A.accept

theorem blockAutomaton_def (A : NBA α σ) (m : ℕ) (enc : (Fin m → α) → δ) :
    A.blockAutomaton m enc =
      { step := fun q b ↦
          {q' | ∃ w : Fin m → α, enc w = b ∧ A.HasFiniteRun q q' (List.ofFn w)}
        start := A.start
        accept := A.accept } := rfl

@[simp, grind =]
theorem blockAutomaton_start (A : NBA α σ) (m : ℕ) (enc : (Fin m → α) → δ) :
    (A.blockAutomaton m enc).start = A.start := rfl

@[simp, grind =]
theorem blockAutomaton_accept (A : NBA α σ) (m : ℕ) (enc : (Fin m → α) → δ) :
    (A.blockAutomaton m enc).accept = A.accept := rfl

theorem mem_blockAutomaton_step_iff (A : NBA α σ) (m : ℕ) (enc : (Fin m → α) → δ)
    (q q' : σ) (b : δ) :
    q' ∈ (A.blockAutomaton m enc).step q b ↔
      ∃ w : Fin m → α, enc w = b ∧ A.HasFiniteRun q q' (List.ofFn w) := Iff.rfl

private lemma hasFiniteRun_ofFn_exists_finSeq {A : NBA α σ} {q q' : σ} :
    ∀ {m : ℕ} {w : Fin m → α}, A.HasFiniteRun q q' (List.ofFn w) →
      ∃ p : Fin (m + 1) → σ, p 0 = q ∧ p (Fin.last m) = q' ∧
        ∀ j : Fin m, p j.succ ∈ A.step (p j.castSucc) (w j)
  | 0, w, hp => by
    rw [List.ofFn_zero, hasFiniteRun_nil] at hp
    exact ⟨fun _ ↦ q, rfl, hp.symm, fun j ↦ Fin.elim0 j⟩
  | m + 1, w, hp => by
    rw [List.ofFn_succ, hasFiniteRun_cons] at hp
    obtain ⟨q₁, he, htail⟩ := hp
    obtain ⟨p, hp0, hpl, hpe⟩ := hasFiniteRun_ofFn_exists_finSeq htail
    refine ⟨Fin.cons q p, rfl, ?_, fun j ↦ ?_⟩
    · have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
      rw [hlast, Fin.cons_succ, hpl]
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa [hp0] using he
      · rw [Fin.castSucc_succ]
        simpa using hpe i

private lemma apply₂_fin_eq {α : Type*} {n : ℕ} (f : ℕ → Fin n → α) {k₁ k₂ : ℕ}
    {i₁ i₂ : Fin n} (hk : k₁ = k₂) (hi : i₁.val = i₂.val) :
    f k₁ i₁ = f k₂ i₂ := by
  subst hk
  exact congrArg (f k₁) (Fin.ext hi)

/-- When `0 < m` and `A.accept = Set.univ`, an infinite block sequence `b : ℕ → δ` belongs to
`(A.blockAutomaton m enc).language` iff it arises by applying `enc` to consecutive `m`-letter
blocks of some infinite word `d ∈ A.language`. -/
theorem language_blockAutomaton_of_accept_eq_univ {A : NBA α σ} {m : ℕ}
    {enc : (Fin m → α) → δ} (hm : 0 < m) (hT : A.accept = Set.univ) (b : ℕ → δ) :
    b ∈ (A.blockAutomaton m enc).language ↔
      ∃ d ∈ A.language, ∀ k : ℕ, b k = enc (fun j : Fin m ↦ d (m * k + j)) := by
  have hTB : (A.blockAutomaton m enc).accept = Set.univ := hT
  constructor
  · intro hb
    obtain ⟨R, hR0, hRrun⟩ := (mem_language_iff_of_accept_eq_univ hTB b).mp hb
    have hblk : ∀ k : ℕ, ∃ w : Fin m → α,
        enc w = b k ∧ A.HasFiniteRun (R k) (R (k + 1)) (List.ofFn w) :=
      fun k ↦ (A.mem_blockAutomaton_step_iff m enc (R k) (R (k + 1)) (b k)).mp (hRrun k)
    choose W hWenc hWrun using hblk
    choose P hP0 hPlast hPstep using fun k ↦ hasFiniteRun_ofFn_exists_finSeq (hWrun k)
    let d : ℕ → α := fun n ↦ W (n / m) ⟨n % m, Nat.mod_lt n hm⟩
    let r : ℕ → σ := fun n ↦ P (n / m) (⟨n % m, Nat.mod_lt n hm⟩ : Fin m).castSucc
    have hr0 : r 0 ∈ A.start := by
      have h0 : r 0 = R 0 :=
        (apply₂_fin_eq P (Nat.zero_div m) (Nat.zero_mod m)).trans (hP0 0)
      exact h0 ▸ hR0
    have hrstep : ∀ n : ℕ,
        r (n + 1) = P (n / m) (⟨n % m, Nat.mod_lt n hm⟩ : Fin m).succ := fun n ↦ by
      set k := n / m
      set rem := n % m
      have hrem_lt : rem + 1 ≤ m := Nat.mod_lt n hm
      have hn_eq : m * k + rem = n := Nat.div_add_mod n m
      rcases Nat.lt_or_eq_of_le hrem_lt with hlt | heq
      · have hn1 : m * k + (rem + 1) = n + 1 := by omega
        have hdiv : (n + 1) / m = k := by
          rw [← hn1, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt, add_zero]
        have hmod : (n + 1) % m = rem + 1 := by
          rw [← hn1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        exact apply₂_fin_eq P hdiv hmod
      · have hn1 : n + 1 = m * (k + 1) := by
          calc n + 1 = m * k + (rem + 1) := by omega
            _ = m * k + m := by rw [heq]
            _ = m * (k + 1) := by ring
        have hdiv : (n + 1) / m = k + 1 := by rw [hn1, mul_comm, Nat.mul_div_left _ hm]
        have hmod : (n + 1) % m = 0 := by rw [hn1, Nat.mul_mod_right]
        have hr_next : r (n + 1) = P (k + 1) 0 := apply₂_fin_eq P hdiv hmod
        have hj_last : (⟨rem, Nat.mod_lt n hm⟩ : Fin m).succ = Fin.last m := Fin.ext heq
        rw [hr_next, hP0 (k + 1), ← hPlast k, hj_last]
    have hd_mem : d ∈ A.language :=
      (mem_language_iff_of_accept_eq_univ hT d).mpr ⟨r, hr0, fun n ↦ by
        rw [hrstep n]; exact hPstep (n / m) ⟨n % m, Nat.mod_lt n hm⟩⟩
    refine ⟨d, hd_mem, fun k ↦ (hWenc k).symm.trans (congrArg enc (funext fun j ↦ ?_))⟩
    have hdiv : (m * k + j.val) / m = k := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (m * k + j.val) % m = j.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact (apply₂_fin_eq W hdiv hmod).symm
  · rintro ⟨d, hd, hb⟩
    obtain ⟨r, hr0, hrrun⟩ := (mem_language_iff_of_accept_eq_univ hT d).mp hd
    refine (mem_language_iff_of_accept_eq_univ hTB b).mpr
      ⟨fun k ↦ r (m * k), by simpa using hr0, fun k ↦ ?_⟩
    rw [mem_blockAutomaton_step_iff]
    refine ⟨fun j : Fin m ↦ d (m * k + j), (hb k).symm, ?_⟩
    dsimp only
    have hmul : m * (k + 1) = m * k + m := by ring
    rw [hmul]
    exact hrrun.hasFiniteRun_ofFn (m * k) m

/-- `A` has deterministic transitions if from any state `q` and symbol `a`, `A.step q a` is a
subsingleton. -/
@[expose]
def HasDeterministicTransitions (A : NBA α σ) : Prop :=
  ∀ q a, (A.step q a).Subsingleton

theorem hasDeterministicTransitions_def (A : NBA α σ) :
    A.HasDeterministicTransitions ↔ ∀ q a, (A.step q a).Subsingleton := Iff.rfl

/-- Under deterministic transitions, at most one state sequence starts at `q₀` and follows `w`. -/
theorem HasDeterministicTransitions.finSeq_subsingleton {A : NBA α σ}
    (hdet : A.HasDeterministicTransitions) (w : List α) (q₀ : σ) :
    {p : Fin (w.length + 1) → σ | p 0 = q₀ ∧
      ∀ k : Fin w.length, p k.succ ∈ A.step (p k.castSucc) (w.get k)}.Subsingleton := by
  induction w generalizing q₀ with
  | nil =>
    rintro p₁ ⟨hp₁, _⟩ p₂ ⟨hp₂, _⟩
    funext i
    rw [Fin.eq_zero i, hp₁, hp₂]
  | cons a w ih =>
    rintro p₁ ⟨hp₁0, hp₁e⟩ p₂ ⟨hp₂0, hp₂e⟩
    have he₁ := hp₁e 0
    have he₂ := hp₂e 0
    rw [Fin.castSucc_zero, hp₁0] at he₁
    rw [Fin.castSucc_zero, hp₂0] at he₂
    have h1 : p₁ (0 : Fin (w.length + 1)).succ = p₂ (0 : Fin (w.length + 1)).succ :=
      hdet q₀ a he₁ he₂
    have htail : (fun i : Fin (w.length + 1) ↦ p₁ i.succ) =
        (fun i : Fin (w.length + 1) ↦ p₂ i.succ) := by
      refine ih (p₁ (0 : Fin (w.length + 1)).succ) ⟨rfl, fun k ↦ ?_⟩ ⟨h1.symm, fun k ↦ ?_⟩
      · have hk := hp₁e k.succ; rw [Fin.castSucc_succ] at hk; simpa using hk
      · have hk := hp₂e k.succ; rw [Fin.castSucc_succ] at hk; simpa using hk
    funext i
    exact Fin.cases (hp₁0.trans hp₂0.symm) (fun j ↦ congrFun htail j) i

/-- `A` is co-deterministic if at most one source state has a transition on symbol `a` into any
target state `q'`. -/
@[expose]
def IsCoDeterministic (A : NBA α σ) : Prop :=
  ∀ q' a q₁ q₂, q' ∈ A.step q₁ a → q' ∈ A.step q₂ a → q₁ = q₂

theorem isCoDeterministic_def (A : NBA α σ) :
    A.IsCoDeterministic ↔
      ∀ q' a q₁ q₂, q' ∈ A.step q₁ a → q' ∈ A.step q₂ a → q₁ = q₂ := Iff.rfl

/-- Under co-determinism, at most one `Fin (w.length + 1) → σ` state sequence labeled by `w` ends
at any target state `q'`. -/
theorem IsCoDeterministic.finSeq_subsingleton {A : NBA α σ}
    (hco : A.IsCoDeterministic) (w : List α) (q' : σ) :
    {p : Fin (w.length + 1) → σ | p (Fin.last w.length) = q' ∧
      ∀ k : Fin w.length, p k.succ ∈ A.step (p k.castSucc) (w.get k)}.Subsingleton := by
  induction w with
  | nil =>
    rintro p₁ ⟨hp₁, _⟩ p₂ ⟨hp₂, _⟩
    funext i
    rw [Fin.eq_zero i]
    exact hp₁.trans hp₂.symm
  | cons a w ih =>
    rintro p₁ ⟨hp₁l, hp₁e⟩ p₂ ⟨hp₂l, hp₂e⟩
    have htail : (fun i : Fin (w.length + 1) ↦ p₁ i.succ) =
        (fun i : Fin (w.length + 1) ↦ p₂ i.succ) := by
      refine ih ⟨hp₁l, fun k ↦ ?_⟩ ⟨hp₂l, fun k ↦ ?_⟩
      · have hk := hp₁e k.succ; rw [Fin.castSucc_succ] at hk; simpa using hk
      · have hk := hp₂e k.succ; rw [Fin.castSucc_succ] at hk; simpa using hk
    have hsucc0 : p₁ (0 : Fin (w.length + 1)).succ = p₂ (0 : Fin (w.length + 1)).succ :=
      congrFun htail 0
    have he₁ := hp₁e 0
    have he₂ := hp₂e 0
    rw [Fin.castSucc_zero, hsucc0] at he₁
    rw [Fin.castSucc_zero] at he₂
    have h0 : p₁ 0 = p₂ 0 := hco _ ((a :: w).get 0) _ _ he₁ he₂
    funext i
    exact Fin.cases h0 (fun j ↦ congrFun htail j) i

/-- Under co-determinism, at most one starting state `q₀` has a finite run labeled by `w` ending at
`q'`. -/
theorem IsCoDeterministic.hasFiniteRun_left_subsingleton {A : NBA α σ}
    (hco : A.IsCoDeterministic) (w : List α) (q' : σ) :
    {q₀ : σ | A.HasFiniteRun q₀ q' w}.Subsingleton := by
  rintro q₁ hq₁ q₂ hq₂
  obtain ⟨p₁, rfl, hp₁l, hp₁e⟩ := (A.hasFiniteRun_iff_exists_finSeq q₁ w q').mp hq₁
  obtain ⟨p₂, rfl, hp₂l, hp₂e⟩ := (A.hasFiniteRun_iff_exists_finSeq q₂ w q').mp hq₂
  exact congrFun (hco.finSeq_subsingleton w q' ⟨hp₁l, hp₁e⟩ ⟨hp₂l, hp₂e⟩) 0

/-- Co-determinism is preserved by `m`-step block grouping under an injective block encoding. -/
theorem IsCoDeterministic.blockAutomaton {A : NBA α σ}
    (hco : A.IsCoDeterministic) {m : ℕ} {enc : (Fin m → α) → δ} (henc : Function.Injective enc) :
    (A.blockAutomaton m enc).IsCoDeterministic := by
  intro q' b q₁ q₂ h₁ h₂
  obtain ⟨w₁, hw₁, hp₁⟩ := (A.mem_blockAutomaton_step_iff m enc q₁ q' b).mp h₁
  obtain ⟨w₂, hw₂, hp₂⟩ := (A.mem_blockAutomaton_step_iff m enc q₂ q' b).mp h₂
  have hw : w₁ = w₂ := henc (hw₁.trans hw₂.symm)
  rw [← hw] at hp₂
  exact hco.hasFiniteRun_left_subsingleton (List.ofFn w₁) q' hp₁ hp₂

/-- In the product of a deterministic-transition automaton `A₁` with a co-deterministic automaton
`A₂`, fixing the starting pair `q₀ : σ₁ × σ₂`, the ending second coordinate `q₂' : σ₂`, and the
word `w : List α` uniquely determines the entire product state sequence. -/
theorem prod_finSeq_subsingleton_of_det_coDet {A₁ : NBA α σ₁} {A₂ : NBA α σ₂}
    (hdet : A₁.HasDeterministicTransitions) (hco : A₂.IsCoDeterministic)
    (q₀ : σ₁ × σ₂) (q₂' : σ₂) (w : List α) :
    {p : Fin (w.length + 1) → σ₁ × σ₂ |
      p 0 = q₀ ∧ (p (Fin.last w.length)).2 = q₂' ∧
        ∀ k : Fin w.length, p k.succ ∈ (A₁.prod A₂).step (p k.castSucc) (w.get k)}.Subsingleton :=
  fun p₁ ⟨hp₁0, hp₁l, hp₁e⟩ p₂ ⟨hp₂0, hp₂l, hp₂e⟩ ↦ by
    have hfst : (fun i ↦ (p₁ i).1) = (fun i ↦ (p₂ i).1) :=
      hdet.finSeq_subsingleton w q₀.1
        ⟨congrArg Prod.fst hp₁0, fun k ↦ (hp₁e k).1⟩
        ⟨congrArg Prod.fst hp₂0, fun k ↦ (hp₂e k).1⟩
    have hsnd : (fun i ↦ (p₁ i).2) = (fun i ↦ (p₂ i).2) :=
      hco.finSeq_subsingleton w q₂'
        ⟨hp₁l, fun k ↦ (hp₁e k).2⟩
        ⟨hp₂l, fun k ↦ (hp₂e k).2⟩
    funext i
    exact Prod.ext (congrFun hfst i) (congrFun hsnd i)

/-- When `A₁` has deterministic transitions, `A₂` is co-deterministic, and `σ₂` is finite, at most
`Fintype.card σ₂` product state sequences in `A₁.prod A₂` start at `q₀` and follow `w`. -/
theorem prod_finSeq_ncard_le_of_det_coDet [Fintype σ₂] {A₁ : NBA α σ₁} {A₂ : NBA α σ₂}
    (hdet : A₁.HasDeterministicTransitions) (hco : A₂.IsCoDeterministic)
    (q₀ : σ₁ × σ₂) (w : List α) :
    {p : Fin (w.length + 1) → σ₁ × σ₂ |
      p 0 = q₀ ∧
        ∀ k : Fin w.length, p k.succ ∈ (A₁.prod A₂).step (p k.castSucc) (w.get k)}.ncard ≤
      Fintype.card σ₂ := by
  set S := {p : Fin (w.length + 1) → σ₁ × σ₂ |
    p 0 = q₀ ∧ ∀ k : Fin w.length, p k.succ ∈ (A₁.prod A₂).step (p k.castSucc) (w.get k)}
  let endSnd : (Fin (w.length + 1) → σ₁ × σ₂) → σ₂ := fun p ↦ (p (Fin.last w.length)).2
  have hinj : Set.InjOn endSnd S := fun p₁ hp₁ p₂ hp₂ heq ↦
    prod_finSeq_subsingleton_of_det_coDet hdet hco q₀ (endSnd p₂) w
      ⟨hp₁.1, heq, hp₁.2⟩ ⟨hp₂.1, rfl, hp₂.2⟩
  calc S.ncard = (endSnd '' S).ncard := hinj.ncard_image.symm
    _ ≤ (Set.univ : Set σ₂).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card σ₂ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

end BlockAndDeterminism

/-! ### 4. Adjacency matrix, block matrix powers, and communicating-class tails -/

section AdjacencyMatrix

variable {α δ σ : Type*}

/-- Real state-transition adjacency matrix of `A`, whose `(q, q')` entry counts the symbols
`a : α` with `q' ∈ A.step q a` via `Set.ncard`. -/
@[expose]
noncomputable def adjacencyMatrix (A : NBA α σ) : Matrix σ σ ℝ :=
  Matrix.of fun q q' ↦ ({a : α | q' ∈ A.step q a}.ncard : ℝ)

theorem adjacencyMatrix_def (A : NBA α σ) :
    A.adjacencyMatrix = Matrix.of fun q q' ↦ ({a : α | q' ∈ A.step q a}.ncard : ℝ) := rfl

@[simp, grind =]
theorem adjacencyMatrix_apply (A : NBA α σ) (q q' : σ) :
    A.adjacencyMatrix q q' = ({a : α | q' ∈ A.step q a}.ncard : ℝ) := rfl

/-- Every entry of `A.adjacencyMatrix` is nonnegative. -/
theorem adjacencyMatrix_nonneg (A : NBA α σ) (q q' : σ) :
    0 ≤ A.adjacencyMatrix q q' :=
  Nat.cast_nonneg _

/-- Over a finite alphabet `α`, `A.adjacencyMatrix q q'` is strictly positive iff there exists an
edge `q' ∈ A.step q a`. -/
theorem adjacencyMatrix_pos_iff [Finite α] (A : NBA α σ) (q q' : σ) :
    0 < A.adjacencyMatrix q q' ↔ ∃ a : α, q' ∈ A.step q a := by
  rw [adjacencyMatrix_apply, Nat.cast_pos, Set.ncard_pos (Set.toFinite _)]
  rfl

/-- Every entry of `A.adjacencyMatrix` is either `0` or at least `1`. -/
theorem adjacencyMatrix_eq_zero_or_one_le (A : NBA α σ) (q q' : σ) :
    A.adjacencyMatrix q q' = 0 ∨ 1 ≤ A.adjacencyMatrix q q' := by
  rw [adjacencyMatrix_apply]
  rcases Nat.eq_zero_or_pos {a : α | q' ∈ A.step q a}.ncard with h0 | hpos
  · exact Or.inl (by simp [h0])
  · exact Or.inr (by exact_mod_cast hpos)

/-- Over a finite alphabet `α`, `A.adjacencyMatrix` is the entrywise `ℕ → ℝ` cast of a natural
number matrix whose `(q, q')` entry is the exact finite edge multiplicity from `q` to `q'`. -/
theorem exists_nat_adjacencyMatrix_eq [Finite α] (A : NBA α σ) :
    ∃ M : Matrix σ σ ℕ, A.adjacencyMatrix = M.map Nat.cast ∧
      ∀ q q', (0 < M q q' ↔ ∃ a : α, q' ∈ A.step q a) := by
  refine ⟨Matrix.of fun q q' ↦ {a : α | q' ∈ A.step q a}.ncard, ?_, fun q q' ↦ ?_⟩
  · ext q q'; rfl
  · exact Set.ncard_pos (Set.toFinite _)

private lemma ncard_hasFiniteRun_ofFn_eq_pow [Finite α] [Fintype σ] [DecidableEq σ]
    {A : NBA α σ} (hco : A.IsCoDeterministic) (m : ℕ) (q q' : σ) :
    ({w : Fin m → α | A.HasFiniteRun q q' (List.ofFn w)}.ncard : ℝ) =
      (A.adjacencyMatrix ^ m) q q' := by
  induction m generalizing q with
  | zero =>
    by_cases hqq : q = q'
    · subst hqq
      have huniv : {w : Fin 0 → α | A.HasFiniteRun q q (List.ofFn w)} = Set.univ := by
        ext w; simp
      rw [huniv, Set.ncard_univ, Nat.card_unique]
      simp
    · have hemp : {w : Fin 0 → α | A.HasFiniteRun q q' (List.ofFn w)} = ∅ := by
        ext w; simp [Ne.symm hqq]
      rw [hemp, Set.ncard_empty]
      simp [hqq]
  | succ m ih =>
    classical
    let consPair : α × (Fin m → α) → (Fin (m + 1) → α) := fun p ↦ Fin.cons p.1 p.2
    have hcons_inj : Function.Injective consPair := fun ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ h ↦
      Prod.ext (congrFun h 0) (funext fun i ↦ congrFun h i.succ)
    let T : σ → Set (α × (Fin m → α)) := fun q₁ ↦
      {a : α | q₁ ∈ A.step q a} ×ˢ {u : Fin m → α | A.HasFiniteRun q₁ q' (List.ofFn u)}
    have himg : {w : Fin (m + 1) → α | A.HasFiniteRun q q' (List.ofFn w)} =
        consPair '' (⋃ q₁ : σ, T q₁) := by
      ext w
      constructor
      · intro hw
        rw [Set.mem_ofPred_eq, List.ofFn_succ, hasFiniteRun_cons] at hw
        obtain ⟨q₁, he, hp⟩ := hw
        refine ⟨(w 0, fun i ↦ w i.succ), Set.mem_iUnion.mpr ⟨q₁, he, hp⟩, ?_⟩
        funext j; exact Fin.cases rfl (fun _ ↦ rfl) j
      · rintro ⟨⟨a, u⟩, hmem, rfl⟩
        obtain ⟨q₁, he, hp⟩ := Set.mem_iUnion.mp hmem
        change A.HasFiniteRun q q' (List.ofFn (Fin.cons a u))
        rw [List.ofFn_succ, hasFiniteRun_cons]
        exact ⟨q₁, he, hp⟩
    let U : Finset (α × (Fin m → α)) :=
      Finset.univ.biUnion fun q₁ : σ ↦ (Set.toFinite (T q₁)).toFinset
    have hU : (U : Set (α × (Fin m → α))) = ⋃ q₁ : σ, T q₁ := by ext p; simp [U]
    have hcardU : U.card = ∑ q₁ : σ, (T q₁).ncard := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      · intro q₁ _ q₂ _ hne
        change Disjoint (Set.toFinite (T q₁)).toFinset (Set.toFinite (T q₂)).toFinset
        rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset,
          Set.disjoint_left]
        rintro ⟨a, u⟩ ⟨_, hp₁⟩ ⟨_, hp₂⟩
        exact hne (hco.hasFiniteRun_left_subsingleton (List.ofFn u) q' hp₁ hp₂)
    have hncard_union : (⋃ q₁ : σ, T q₁).ncard = ∑ q₁ : σ, (T q₁).ncard := by
      rw [← hU, Set.ncard_coe_finset, hcardU]
    rw [himg, Set.ncard_image_of_injective _ hcons_inj, hncard_union, Nat.cast_sum,
      pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Set.ncard_prod, Nat.cast_mul, adjacencyMatrix_apply, ih q₁]

/-- For a co-deterministic Büchi automaton `A` on finite state and alphabet types and an injective
block encoding `enc : (Fin m → α) → δ`, the adjacency matrix of `A.blockAutomaton m enc` equals
the `m`-th matrix power `A.adjacencyMatrix ^ m`. -/
theorem adjacencyMatrix_blockAutomaton_eq_pow [Finite α] [Fintype σ] [DecidableEq σ]
    {A : NBA α σ} (hco : A.IsCoDeterministic) (m : ℕ)
    {enc : (Fin m → α) → δ} (henc : Function.Injective enc) :
    (A.blockAutomaton m enc).adjacencyMatrix = A.adjacencyMatrix ^ m := by
  ext q q'
  rw [adjacencyMatrix_apply]
  have himg : {b : δ | q' ∈ (A.blockAutomaton m enc).step q b} =
      enc '' {w : Fin m → α | A.HasFiniteRun q q' (List.ofFn w)} := by
    ext b
    simp only [Set.mem_ofPred_eq, mem_blockAutomaton_step_iff, Set.mem_image]
    exact ⟨fun ⟨w, hw, hp⟩ ↦ ⟨w, hp, hw⟩, fun ⟨w, hp, hw⟩ ↦ ⟨w, hw, hp⟩⟩
  rw [himg, Set.ncard_image_of_injective _ henc, ncard_hasFiniteRun_ofFn_eq_pow hco m q q']

private lemma hasAccess_adjacencyMatrix_of_lt [Finite α] [Fintype σ] [DecidableEq σ]
    {A : NBA α σ} {w : ℕ → α} {r : ℕ → σ} (hr : A.IsInfiniteRun w r)
    {k m : ℕ} (hkm : k < m) :
    Matrix.HasAccess A.adjacencyMatrix (r k) (r m) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = k + (d + 1) := ⟨m - k - 1, by omega⟩
  induction d with
  | zero =>
    exact Matrix.hasAccess_of_pos ((A.adjacencyMatrix_pos_iff (r k) (r (k + 1))).mpr ⟨w k, hr k⟩)
  | succ d ih =>
    have hstep : Matrix.HasAccess A.adjacencyMatrix (r (k + (d + 1))) (r (k + (d + 1) + 1)) :=
      Matrix.hasAccess_of_pos ((A.adjacencyMatrix_pos_iff _ _).mpr ⟨w (k + (d + 1)), hr _⟩)
    exact (ih (by omega)).trans (fun i j ↦ A.adjacencyMatrix_nonneg i j) hstep

/-- Every infinite run in a finite-state Büchi automaton over a finite alphabet eventually enters
and stays inside a single communicating class `C` of `A.adjacencyMatrix` (nonempty, pairwise
communicating, and closed under `Matrix.Communicates`), preceded by a finite run from `r 0` to
`r N`. -/
theorem exists_communicatingClass_tail_of_isInfiniteRun [Finite α] [Fintype σ] [DecidableEq σ]
    {A : NBA α σ} {w : ℕ → α} {r : ℕ → σ} (hr : A.IsInfiniteRun w r) :
    ∃ (N : ℕ) (C : Set σ),
      C.Nonempty ∧
      (∀ i ∈ C, ∀ j ∈ C, Matrix.Communicates A.adjacencyMatrix i j) ∧
      (∀ i ∈ C, ∀ k, k ∉ C → ¬ Matrix.Communicates A.adjacencyMatrix i k) ∧
      A.HasFiniteRun (r 0) (r N) (List.ofFn (fun i : Fin N ↦ w i)) ∧
      ∀ k ≥ N, r k ∈ C := by
  classical
  let finStates : Set σ := {q : σ | ¬ {n : ℕ | r n = q}.Infinite}
  let badIdx : Set ℕ := ⋃ q ∈ finStates, {n : ℕ | r n = q}
  have hbadFin : badIdx.Finite :=
    (Set.toFinite finStates).biUnion fun _ hq ↦ Set.not_infinite.mp hq
  let N : ℕ := hbadFin.toFinset.sup id + 1
  have hinf_ge : ∀ k ≥ N, {n : ℕ | r n = r k}.Infinite := fun k hk ↦ by
    by_contra hnot
    have hmem : k ∈ hbadFin.toFinset :=
      hbadFin.mem_toFinset.mpr (Set.mem_biUnion hnot rfl)
    have hle : k ≤ hbadFin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  obtain ⟨m₀, hm₀_eq, hm₀_gt⟩ := (hinf_ge N (le_refl N)).exists_gt N
  have hself : Matrix.HasAccess A.adjacencyMatrix (r N) (r N) := by
    have hacc := hasAccess_adjacencyMatrix_of_lt hr hm₀_gt
    rwa [hm₀_eq] at hacc
  have hnn : ∀ i j : σ, 0 ≤ A.adjacencyMatrix i j := fun i j ↦ A.adjacencyMatrix_nonneg i j
  let C : Set σ := {j : σ | Matrix.Communicates A.adjacencyMatrix (r N) j}
  refine ⟨N, C, ⟨r N, hself, hself⟩, ?_, ?_, hr.hasFiniteRun_ofFn_zero N, fun k hk ↦ ?_⟩
  · intro i hi j hj
    exact (Matrix.Communicates.symm hi).trans hnn hj
  · intro i hi k hk hcomm
    exact hk (hi.trans hnn hcomm)
  · change Matrix.Communicates A.adjacencyMatrix (r N) (r k)
    rw [Matrix.communicates_def]
    obtain ⟨m₁, hm₁_eq, hm₁_gt⟩ := (hinf_ge k hk).exists_gt N
    obtain ⟨m₂, hm₂_eq, hm₂_gt⟩ := (hinf_ge N (le_refl N)).exists_gt k
    have h1 := hasAccess_adjacencyMatrix_of_lt hr hm₁_gt
    have h2 := hasAccess_adjacencyMatrix_of_lt hr hm₂_gt
    rw [hm₁_eq] at h1
    rw [hm₂_eq] at h2
    exact ⟨h1, h2⟩

end AdjacencyMatrix

end NBA
