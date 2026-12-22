module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality

/-!
# Biased Maker–Breaker Positional Games

Biased `(p, q)` Maker–Breaker positional games played on a finite ground type `X` with winning
family $\mathcal{F} \subseteq \mathcal{P}(X)$. At each round, if unclaimed elements remain in
$U(M, B) = X \setminus (M \cup B)$, Maker claims $\min(p, |U(M, B)|)$ unclaimed elements on
Maker's turn (`true`) and Breaker claims $\min(q, |U(M, B)|)$ unclaimed elements on Breaker's
turn (`false`). When the board is exhausted ($U(M, B) = \emptyset$), Maker wins if and only if
Maker's claimed set `M` contains some winning set $S \in \mathcal{F}$, and Breaker wins
otherwise.

## Main declarations

- `Combinatorics.TurnMakerWinsFrom`, `Combinatorics.TurnBreakerWinsFrom`,
  `Combinatorics.TurnMakerWins`, `Combinatorics.TurnBreakerWins`,
  `Combinatorics.turnMakerWins_def`, `Combinatorics.turnBreakerWins_def`,
  `Combinatorics.turnMakerWinsFrom_terminal_iff`, `Combinatorics.turnMakerWinsFrom_true_iff`,
  `Combinatorics.turnMakerWinsFrom_false_iff`, `Combinatorics.turnBreakerWinsFrom_terminal_iff`,
  `Combinatorics.turnBreakerWinsFrom_true_iff`, `Combinatorics.turnBreakerWinsFrom_false_iff`,
  `Combinatorics.not_turnMakerWinsFrom_zero_left`,
  `Combinatorics.not_turnMakerWinsFrom_zero_right`,
  `Combinatorics.not_turnBreakerWinsFrom_zero_left`,
  `Combinatorics.not_turnBreakerWinsFrom_zero_right`,
  `Combinatorics.not_turnMakerWins_zero_left`, `Combinatorics.not_turnMakerWins_zero_right`,
  `Combinatorics.not_turnBreakerWins_zero_left`, `Combinatorics.not_turnBreakerWins_zero_right`
- `Combinatorics.turnBreakerWinsFrom_iff_not_makerWinsFrom`,
  `Combinatorics.turnMakerWinsFrom_iff_not_breakerWinsFrom`,
  `Combinatorics.turnBreakerWins_iff_not_makerWins`,
  `Combinatorics.turnMakerWins_iff_not_breakerWins`
- `Combinatorics.TurnMakerWinsFrom.of_mem`, `Combinatorics.TurnBreakerWinsFrom.of_hitting`,
  `Combinatorics.TurnMakerWinsFrom.mono`, `Combinatorics.TurnBreakerWinsFrom.mono`,
  `Combinatorics.TurnMakerWinsFrom.mono_family`, `Combinatorics.TurnBreakerWinsFrom.anti_family`,
  `Combinatorics.TurnMakerWins.mono_family`, `Combinatorics.TurnBreakerWins.anti_family`,
  `Combinatorics.TurnMakerWins.mono_bias`, `Combinatorics.TurnBreakerWins.mono_bias`,
  `Combinatorics.TurnMakerWins.asFirst_of_asSecond`,
  `Combinatorics.TurnBreakerWins.asFirst_of_asSecond`,
  `Combinatorics.TurnMakerWinsFrom.of_embedding`, `Combinatorics.TurnMakerWins.of_embedding`,
  `Combinatorics.TurnBreakerWins.anti_embedding`, `Combinatorics.turnMakerWinsFrom_map_iff`,
  `Combinatorics.turnBreakerWinsFrom_map_iff`, `Combinatorics.turnMakerWins_mapFamily_iff`,
  `Combinatorics.turnBreakerWins_mapFamily_iff`, `Combinatorics.turnMakerWinsFrom_of_invariant`,
  `Combinatorics.turnMakerWins_of_invariant`, `Combinatorics.turnBreakerWinsFrom_of_invariant`,
  `Combinatorics.turnBreakerWins_of_invariant`
- `Combinatorics.turnMakerWinsFrom_transversalDual_iff`,
  `Combinatorics.turnMakerWins_transversalDual_iff`
- `Combinatorics.turnBreakerWinsFrom_one_of_two_le_card`,
  `Combinatorics.turnBreakerWins_one_of_two_le_card`,
  `Combinatorics.turnBreakerWinsFrom_one_one_of_card_le_two`
- `Combinatorics.exists_turnMakerWins_fin_two`, `Combinatorics.exists_not_turnMakerWins_fin_two`,
  `Combinatorics.exists_turnBreakerWins_fin_two`,
  `Combinatorics.exists_not_turnBreakerWins_fin_two`

## References

* Csilla Bujtás, Pakanun Dokyeesun, Sandi Klav zar, *Thresholds for the monochromatic clique
  transversal game*, arXiv:2207.03203 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace Combinatorics

/-! ### Board Helper Lemmas -/

section BoardHelpers
variable {X : Type*}

private lemma nonempty_of_card_eq_min {k : ℕ} (hk : 0 < k) {U Q : Finset X}
    (hNe : U.Nonempty) (hCard : Q.card = min k U.card) : Q.Nonempty := by
  rw [← Finset.card_pos, hCard]; exact lt_min hk hNe.card_pos

private lemma exists_subset_card_eq_of_subset {A U : Finset X} {k : ℕ}
    (hAU : A ⊆ U) (hCard : A.card ≤ k) (hkU : k ≤ U.card) :
    ∃ Q : Finset X, A ⊆ Q ∧ Q ⊆ U ∧ Q.card = k := by
  classical
  have hAdd := Finset.card_sdiff_add_card_eq_card hAU
  obtain ⟨R, hRU, hRCard⟩ := Finset.exists_subset_card_eq (by omega : k - A.card ≤ (U \ A).card)
  have hDisj : Disjoint A R :=
    Finset.disjoint_left.mpr fun _ hxA hxR ↦ (Finset.mem_sdiff.mp (hRU hxR)).2 hxA
  refine ⟨A ∪ R, Finset.subset_union_left,
    Finset.union_subset hAU (hRU.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hDisj, hRCard]; omega

private lemma card_le_of_subset_insert [DecidableEq X] {A C : Finset X} {k : ℕ} (x : X)
    (hSub : A ⊆ insert x C) (hCard : k + 1 ≤ A.card) : k ≤ C.card := by
  have hLe := hCard.trans (Finset.card_le_card hSub)
  have hIns := Finset.card_insert_le x C; omega

section FiniteBoard
variable [Fintype X] [DecidableEq X]

private lemma card_sdiff_union_left_lt {M B Q : Finset X}
    (hSub : Q ⊆ Finset.univ \ (M ∪ B)) (hQNe : Q.Nonempty) :
    (Finset.univ \ ((M ∪ Q) ∪ B)).card < (Finset.univ \ (M ∪ B)).card := by
  have hEq : Finset.univ \ ((M ∪ Q) ∪ B) = (Finset.univ \ (M ∪ B)) \ Q := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  rw [hEq]; have hAdd := Finset.card_sdiff_add_card_eq_card hSub; have := hQNe.card_pos; omega

private lemma card_sdiff_union_right_lt {M B Q : Finset X}
    (hSub : Q ⊆ Finset.univ \ (M ∪ B)) (hQNe : Q.Nonempty) :
    (Finset.univ \ (M ∪ (B ∪ Q))).card < (Finset.univ \ (M ∪ B)).card := by
  have hEq : Finset.univ \ (M ∪ (B ∪ Q)) = (Finset.univ \ (M ∪ B)) \ Q := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  rw [hEq]; have hAdd := Finset.card_sdiff_add_card_eq_card hSub; have := hQNe.card_pos; omega

private lemma disjoint_union_left_of_subset_sdiff {M B Q : Finset X}
    (hDisj : Disjoint M B) (hSub : Q ⊆ Finset.univ \ (M ∪ B)) : Disjoint (M ∪ Q) B :=
  Finset.disjoint_union_left.mpr ⟨hDisj, Finset.disjoint_left.mpr fun _ hxQ hxB ↦
    (Finset.mem_sdiff.mp (hSub hxQ)).2 (Finset.mem_union_right M hxB)⟩

private lemma disjoint_union_right_of_subset_sdiff {M B Q : Finset X}
    (hDisj : Disjoint M B) (hSub : Q ⊆ Finset.univ \ (M ∪ B)) : Disjoint M (B ∪ Q) :=
  Finset.disjoint_union_right.mpr ⟨hDisj, Finset.disjoint_right.mpr fun _ hxQ hxM ↦
    (Finset.mem_sdiff.mp (hSub hxQ)).2 (Finset.mem_union_left B hxM)⟩

private lemma card_inter_sdiff_insert_left {e M B : Finset X} {k : ℕ} (m : X)
    (hCard : k + 1 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card) :
    k ≤ (e ∩ (Finset.univ \ ((M ∪ {m}) ∪ B))).card :=
  card_le_of_subset_insert m (fun _ hx ↦ by
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and] at hx ⊢; tauto) hCard

private lemma card_inter_sdiff_insert_right {e M B : Finset X} {k : ℕ} (v : X)
    (hCard : k + 1 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card) :
    k ≤ (e ∩ (Finset.univ \ (M ∪ (B ∪ {v})))).card :=
  card_le_of_subset_insert v (fun _ hx ↦ by
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and] at hx ⊢; tauto) hCard

private lemma inter_sdiff_union_right_eq {e M B Q : Finset X} (hDisj : Disjoint e Q) :
    e ∩ (Finset.univ \ (M ∪ (B ∪ Q))) = e ∩ (Finset.univ \ (M ∪ B)) := by
  ext x
  have hNotQ : x ∈ e → x ∉ Q := fun hxE hxQ ↦ Finset.disjoint_left.mp hDisj hxE hxQ
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto

private lemma mem_sdiff_of_mem_sdiff_union_right {M B Q : Finset X} {u : X}
    (hu : u ∈ Finset.univ \ (M ∪ (B ∪ Q))) : u ∈ Finset.univ \ (M ∪ B) := by
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hu ⊢; tauto

end FiniteBoard
end BoardHelpers

/-! ### Game Positions, Strategy Trees, and Boundary Cases -/

section GameSemantics
variable {X : Type*} [Fintype X]

/-- Maker has a winning strategy in the `(p, q)`-biased Maker–Breaker positional game on
$\mathcal{F}$ starting from turn `isMakerTurn` (`true` for Maker, `false` for Breaker), Maker's
claimed set `M`, and Breaker's claimed set `B`. -/
inductive TurnMakerWinsFrom [DecidableEq X] (p q : ℕ) (ℱ : Set (Finset X)) :
    Bool → Finset X → Finset X → Prop where
  | terminal {isMakerTurn : Bool} {M B : Finset X} (hEnd : Finset.univ \ (M ∪ B) = ∅)
      (hWin : ∃ S ∈ ℱ, S ⊆ M) : TurnMakerWinsFrom p q ℱ isMakerTurn M B
  | makerStep {M B Q : Finset X} (hp : 0 < p) (hq : 0 < q)
      (hNe : (Finset.univ \ (M ∪ B)).Nonempty) (hSub : Q ⊆ Finset.univ \ (M ∪ B))
      (hCard : Q.card = min p (Finset.univ \ (M ∪ B)).card)
      (hNext : TurnMakerWinsFrom p q ℱ false (M ∪ Q) B) : TurnMakerWinsFrom p q ℱ true M B
  | breakerStep {M B : Finset X} (hp : 0 < p) (hq : 0 < q)
      (hNe : (Finset.univ \ (M ∪ B)).Nonempty)
      (hNext : ∀ Q : Finset X, Q ⊆ Finset.univ \ (M ∪ B) →
        Q.card = min q (Finset.univ \ (M ∪ B)).card → TurnMakerWinsFrom p q ℱ true M (B ∪ Q)) :
      TurnMakerWinsFrom p q ℱ false M B

/-- Breaker has a winning strategy in the `(p, q)`-biased Maker–Breaker positional game on
$\mathcal{F}$ starting from turn `isMakerTurn`, Maker's claimed set `M`, and Breaker's claimed
set `B`. -/
inductive TurnBreakerWinsFrom [DecidableEq X] (p q : ℕ) (ℱ : Set (Finset X)) :
    Bool → Finset X → Finset X → Prop where
  | terminal {isMakerTurn : Bool} {M B : Finset X} (hEnd : Finset.univ \ (M ∪ B) = ∅)
      (hLose : ∀ S ∈ ℱ, ¬ S ⊆ M) : TurnBreakerWinsFrom p q ℱ isMakerTurn M B
  | makerStep {M B : Finset X} (hp : 0 < p) (hq : 0 < q)
      (hNe : (Finset.univ \ (M ∪ B)).Nonempty)
      (hNext : ∀ Q : Finset X, Q ⊆ Finset.univ \ (M ∪ B) →
        Q.card = min p (Finset.univ \ (M ∪ B)).card → TurnBreakerWinsFrom p q ℱ false (M ∪ Q) B) :
      TurnBreakerWinsFrom p q ℱ true M B
  | breakerStep {M B Q : Finset X} (hp : 0 < p) (hq : 0 < q)
      (hNe : (Finset.univ \ (M ∪ B)).Nonempty) (hSub : Q ⊆ Finset.univ \ (M ∪ B))
      (hCard : Q.card = min q (Finset.univ \ (M ∪ B)).card)
      (hNext : TurnBreakerWinsFrom p q ℱ true M (B ∪ Q)) : TurnBreakerWinsFrom p q ℱ false M B

/-- Maker has a winning strategy in the `(p, q)`-biased Maker–Breaker game on $\mathcal{F}$ from
the empty initial board, starting on Maker's turn iff `isMakerStart = true`. -/
def TurnMakerWins (p q : ℕ) (ℱ : Set (Finset X)) (isMakerStart : Bool) : Prop :=
  by classical exact TurnMakerWinsFrom p q ℱ isMakerStart ∅ ∅

/-- Breaker has a winning strategy in the `(p, q)`-biased Maker–Breaker game on $\mathcal{F}$ from
the empty initial board, starting on Maker's turn iff `isMakerStart = true`. -/
def TurnBreakerWins (p q : ℕ) (ℱ : Set (Finset X)) (isMakerStart : Bool) : Prop :=
  by classical exact TurnBreakerWinsFrom p q ℱ isMakerStart ∅ ∅

/-- Definitional unfolding of `Combinatorics.TurnMakerWins` for any `DecidableEq` instance. -/
lemma turnMakerWins_def [DecidableEq X] (p q : ℕ) (ℱ : Set (Finset X)) (isMakerStart : Bool) :
    TurnMakerWins p q ℱ isMakerStart ↔ TurnMakerWinsFrom p q ℱ isMakerStart ∅ ∅ := by
  simp only [TurnMakerWins]; convert Iff.rfl

/-- Definitional unfolding of `Combinatorics.TurnBreakerWins` for any `DecidableEq` instance. -/
lemma turnBreakerWins_def [DecidableEq X] (p q : ℕ) (ℱ : Set (Finset X)) (isMakerStart : Bool) :
    TurnBreakerWins p q ℱ isMakerStart ↔ TurnBreakerWinsFrom p q ℱ isMakerStart ∅ ∅ := by
  simp only [TurnBreakerWins]; convert Iff.rfl

/-- At a full board (`univ \ (M ∪ B) = ∅`), Maker wins iff Maker's set contains some member of
$\mathcal{F}$. -/
lemma turnMakerWinsFrom_terminal_iff [DecidableEq X] {p q : ℕ} {ℱ : Set (Finset X)}
    {isMakerTurn : Bool} {M B : Finset X} (hEnd : Finset.univ \ (M ∪ B) = ∅) :
    TurnMakerWinsFrom p q ℱ isMakerTurn M B ↔ ∃ S ∈ ℱ, S ⊆ M := by
  refine ⟨fun h ↦ ?_, TurnMakerWinsFrom.terminal hEnd⟩
  cases h with
  | terminal _ hWin => exact hWin
  | makerStep _ _ hNe _ _ _ => exact absurd hEnd hNe.ne_empty
  | breakerStep _ _ hNe _ => exact absurd hEnd hNe.ne_empty

/-- On Maker's turn with unclaimed cells remaining and positive biases, Maker wins iff Maker has a
legal move of size `min p |U|` leading to a Maker-winning state. -/
lemma turnMakerWinsFrom_true_iff [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    TurnMakerWinsFrom p q ℱ true M B ↔
      ∃ Q : Finset X, Q ⊆ Finset.univ \ (M ∪ B) ∧
        Q.card = min p (Finset.univ \ (M ∪ B)).card ∧ TurnMakerWinsFrom p q ℱ false (M ∪ Q) B := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hSub, hCard, hNext⟩ ↦
    TurnMakerWinsFrom.makerStep hp hq hNe hSub hCard hNext⟩
  cases h with
  | terminal hEnd _ => exact absurd hEnd hNe.ne_empty
  | makerStep _ _ _ hSub hCard hNext => exact ⟨_, hSub, hCard, hNext⟩

/-- On Breaker's turn with unclaimed cells remaining and positive biases, Maker wins iff every
legal Breaker move of size `min q |U|` leaves a Maker-winning state. -/
lemma turnMakerWinsFrom_false_iff [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    TurnMakerWinsFrom p q ℱ false M B ↔
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (M ∪ B) →
        Q.card = min q (Finset.univ \ (M ∪ B)).card → TurnMakerWinsFrom p q ℱ true M (B ∪ Q) := by
  refine ⟨fun h ↦ ?_, TurnMakerWinsFrom.breakerStep hp hq hNe⟩
  cases h with
  | terminal hEnd _ => exact absurd hEnd hNe.ne_empty
  | breakerStep _ _ _ hNext => exact hNext

/-- At a full board (`univ \ (M ∪ B) = ∅`), Breaker wins iff Maker's set contains no member of
$\mathcal{F}$. -/
lemma turnBreakerWinsFrom_terminal_iff [DecidableEq X] {p q : ℕ} {ℱ : Set (Finset X)}
    {isMakerTurn : Bool} {M B : Finset X} (hEnd : Finset.univ \ (M ∪ B) = ∅) :
    TurnBreakerWinsFrom p q ℱ isMakerTurn M B ↔ ∀ S ∈ ℱ, ¬ S ⊆ M := by
  refine ⟨fun h ↦ ?_, TurnBreakerWinsFrom.terminal hEnd⟩
  cases h with
  | terminal _ hLose => exact hLose
  | makerStep _ _ hNe _ => exact absurd hEnd hNe.ne_empty
  | breakerStep _ _ hNe _ _ _ => exact absurd hEnd hNe.ne_empty

/-- On Maker's turn with unclaimed cells remaining and positive biases, Breaker wins iff every
legal Maker move of size `min p |U|` leaves a Breaker-winning state. -/
lemma turnBreakerWinsFrom_true_iff [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    TurnBreakerWinsFrom p q ℱ true M B ↔
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (M ∪ B) →
        Q.card = min p (Finset.univ \ (M ∪ B)).card →
          TurnBreakerWinsFrom p q ℱ false (M ∪ Q) B := by
  refine ⟨fun h ↦ ?_, TurnBreakerWinsFrom.makerStep hp hq hNe⟩
  cases h with
  | terminal hEnd _ => exact absurd hEnd hNe.ne_empty
  | makerStep _ _ _ hNext => exact hNext

/-- On Breaker's turn with unclaimed cells remaining and positive biases, Breaker wins iff Breaker
has a legal move of size `min q |U|` leading to a Breaker-winning state. -/
lemma turnBreakerWinsFrom_false_iff [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    TurnBreakerWinsFrom p q ℱ false M B ↔
      ∃ Q : Finset X, Q ⊆ Finset.univ \ (M ∪ B) ∧
        Q.card = min q (Finset.univ \ (M ∪ B)).card ∧ TurnBreakerWinsFrom p q ℱ true M (B ∪ Q) := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hSub, hCard, hNext⟩ ↦
    TurnBreakerWinsFrom.breakerStep hp hq hNe hSub hCard hNext⟩
  cases h with
  | terminal hEnd _ => exact absurd hEnd hNe.ne_empty
  | breakerStep _ _ _ hSub hCard hNext => exact ⟨_, hSub, hCard, hNext⟩

/-- From any non-terminal position, Maker cannot win when Maker's bias is `0`. -/
lemma not_turnMakerWinsFrom_zero_left [DecidableEq X] (q : ℕ) (ℱ : Set (Finset X))
    (isMakerTurn : Bool) {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    ¬ TurnMakerWinsFrom 0 q ℱ isMakerTurn M B := fun h ↦ by
  cases h with | terminal hEnd _ => exact hNe.ne_empty hEnd | _ => omega

/-- From any non-terminal position, Maker cannot win when Breaker's bias is `0`. -/
lemma not_turnMakerWinsFrom_zero_right [DecidableEq X] (p : ℕ) (ℱ : Set (Finset X))
    (isMakerTurn : Bool) {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    ¬ TurnMakerWinsFrom p 0 ℱ isMakerTurn M B := fun h ↦ by
  cases h with | terminal hEnd _ => exact hNe.ne_empty hEnd | _ => omega

/-- From any non-terminal position, Breaker cannot win when Maker's bias is `0`. -/
lemma not_turnBreakerWinsFrom_zero_left [DecidableEq X] (q : ℕ) (ℱ : Set (Finset X))
    (isMakerTurn : Bool) {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    ¬ TurnBreakerWinsFrom 0 q ℱ isMakerTurn M B := fun h ↦ by
  cases h with | terminal hEnd _ => exact hNe.ne_empty hEnd | _ => omega

/-- From any non-terminal position, Breaker cannot win when Breaker's bias is `0`. -/
lemma not_turnBreakerWinsFrom_zero_right [DecidableEq X] (p : ℕ) (ℱ : Set (Finset X))
    (isMakerTurn : Bool) {M B : Finset X} (hNe : (Finset.univ \ (M ∪ B)).Nonempty) :
    ¬ TurnBreakerWinsFrom p 0 ℱ isMakerTurn M B := fun h ↦ by
  cases h with | terminal hEnd _ => exact hNe.ne_empty hEnd | _ => omega

/-- On a nonempty ground type, Maker cannot win at bias `(0, q)`. -/
@[simp] lemma not_turnMakerWins_zero_left [Nonempty X] (q : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : ¬ TurnMakerWins 0 q ℱ isMakerStart := by
  classical
  rw [turnMakerWins_def]
  exact not_turnMakerWinsFrom_zero_left q ℱ isMakerStart (by simp)

/-- On a nonempty ground type, Maker cannot win at bias `(p, 0)`. -/
@[simp] lemma not_turnMakerWins_zero_right [Nonempty X] (p : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : ¬ TurnMakerWins p 0 ℱ isMakerStart := by
  classical
  rw [turnMakerWins_def]
  exact not_turnMakerWinsFrom_zero_right p ℱ isMakerStart (by simp)

/-- On a nonempty ground type, Breaker cannot win at bias `(0, q)`. -/
@[simp] lemma not_turnBreakerWins_zero_left [Nonempty X] (q : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : ¬ TurnBreakerWins 0 q ℱ isMakerStart := by
  classical
  rw [turnBreakerWins_def]
  exact not_turnBreakerWinsFrom_zero_left q ℱ isMakerStart (by simp)

/-- On a nonempty ground type, Breaker cannot win at bias `(p, 0)`. -/
@[simp] lemma not_turnBreakerWins_zero_right [Nonempty X] (p : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : ¬ TurnBreakerWins p 0 ℱ isMakerStart := by
  classical
  rw [turnBreakerWins_def]
  exact not_turnBreakerWinsFrom_zero_right p ℱ isMakerStart (by simp)

/-! ### Finite Zermelo Determinacy -/

private lemma turnBreakerWinsFrom_iff_not_makerWinsFrom_aux [DecidableEq X] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ℱ : Set (Finset X)) :
    ∀ n : ℕ, ∀ isMakerTurn : Bool, ∀ M B : Finset X,
      (Finset.univ \ (M ∪ B)).card = n →
      (TurnBreakerWinsFrom p q ℱ isMakerTurn M B ↔ ¬ TurnMakerWinsFrom p q ℱ isMakerTurn M B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro isMakerTurn M B hCard
    by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
    · rw [turnBreakerWinsFrom_terminal_iff hEmpty,
      turnMakerWinsFrom_terminal_iff hEmpty]; push Not; rfl
    · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      cases isMakerTurn
      · rw [turnBreakerWinsFrom_false_iff hp hq hNe,
        turnMakerWinsFrom_false_iff hp hq hNe]; push Not
        refine exists_congr fun Q ↦ and_congr_right fun hSub ↦ and_congr_right fun hQCard ↦ ?_
        have hLt : (Finset.univ \ (M ∪ (B ∪ Q))).card < n := by
          rw [← hCard]; exact card_sdiff_union_right_lt hSub (nonempty_of_card_eq_min hq hNe hQCard)
        exact ih _ hLt true M (B ∪ Q) rfl
      · rw [turnBreakerWinsFrom_true_iff hp hq hNe, turnMakerWinsFrom_true_iff hp hq hNe]; push Not
        refine forall_congr' fun Q ↦ imp_congr_right fun hSub ↦ imp_congr_right fun hQCard ↦ ?_
        have hLt : (Finset.univ \ ((M ∪ Q) ∪ B)).card < n := by
          rw [← hCard]; exact card_sdiff_union_left_lt hSub (nonempty_of_card_eq_min hp hNe hQCard)
        exact ih _ hLt false (M ∪ Q) B rfl

/-- **Finite Zermelo Determinacy** (arbitrary position): for positive biases `0 < p` and `0 < q`,
Breaker wins from `(isMakerTurn, M, B)` if and only if Maker does not win from that state. -/
theorem turnBreakerWinsFrom_iff_not_makerWinsFrom [DecidableEq X] {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q)
    (ℱ : Set (Finset X)) (isMakerTurn : Bool) (M B : Finset X) :
    TurnBreakerWinsFrom p q ℱ isMakerTurn M B ↔ ¬ TurnMakerWinsFrom p q ℱ isMakerTurn M B :=
  turnBreakerWinsFrom_iff_not_makerWinsFrom_aux hp hq ℱ _ isMakerTurn M B rfl

/-- Equivalent determinacy characterization for Maker from an arbitrary position. -/
theorem turnMakerWinsFrom_iff_not_breakerWinsFrom [DecidableEq X] {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q)
    (ℱ : Set (Finset X)) (isMakerTurn : Bool) (M B : Finset X) :
    TurnMakerWinsFrom p q ℱ isMakerTurn M B ↔ ¬ TurnBreakerWinsFrom p q ℱ isMakerTurn M B := by
  rw [turnBreakerWinsFrom_iff_not_makerWinsFrom hp hq, not_not]

/-- **Finite Zermelo Determinacy** (initial board): for positive biases `0 < p` and `0 < q`,
Breaker wins if and only if Maker does not win. -/
theorem turnBreakerWins_iff_not_makerWins {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : TurnBreakerWins p q ℱ isMakerStart ↔
      ¬ TurnMakerWins p q ℱ isMakerStart := by
  classical
  rw [turnBreakerWins_def, turnMakerWins_def]
  exact turnBreakerWinsFrom_iff_not_makerWinsFrom hp hq ℱ isMakerStart ∅ ∅

/-- Equivalently, for positive biases `0 < p` and `0 < q`, Maker wins from the empty initial board
if and only if Breaker does not win. -/
theorem turnMakerWins_iff_not_breakerWins {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : TurnMakerWins p q ℱ isMakerStart ↔
      ¬ TurnBreakerWins p q ℱ isMakerStart := by
  rw [turnBreakerWins_iff_not_makerWins hp hq, not_not]

/-! ### Strategy Invariant Principles, Early Win, and Safety -/

private lemma turnMakerWinsFrom_of_mem_aux [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} :
    ∀ n : ℕ, ∀ turn : Bool, ∀ M B : Finset X, (Finset.univ \ (M ∪ B)).card = n →
      (∃ S ∈ ℱ, S ⊆ M) → TurnMakerWinsFrom p q ℱ turn M B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro turn M B hCard hWin
    by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
    · exact TurnMakerWinsFrom.terminal hEmpty hWin
    · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      cases turn
      · refine TurnMakerWinsFrom.breakerStep hp hq hNe fun Q hSub hQCard ↦
          ih _ (hCard ▸ card_sdiff_union_right_lt hSub (nonempty_of_card_eq_min hq hNe hQCard))
            true M (B ∪ Q) rfl hWin
      · obtain ⟨Q, hSub, hQCard⟩ :=
          Finset.exists_subset_card_eq (Nat.min_le_right p (Finset.univ \ (M ∪ B)).card)
        obtain ⟨S, hS, hSM⟩ := hWin
        exact TurnMakerWinsFrom.makerStep hp hq hNe hSub hQCard
          (ih _ (hCard ▸ card_sdiff_union_left_lt hSub (nonempty_of_card_eq_min hp hNe hQCard))
            false (M ∪ Q) B rfl ⟨S, hS, hSM.trans Finset.subset_union_left⟩)

/-- **Early-win property**: if `0 < p`, `0 < q`, and Maker's claimed set `M` already contains some
winning set `S ∈ ℱ`, then Maker wins from `(turn, M, B)`. -/
theorem TurnMakerWinsFrom.of_mem [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} {turn : Bool} {M B S : Finset X} (hS : S ∈ ℱ) (hSM : S ⊆ M) :
    TurnMakerWinsFrom p q ℱ turn M B :=
  turnMakerWinsFrom_of_mem_aux hp hq _ turn M B rfl ⟨S, hS, hSM⟩

/-- **Strategy invariant principle for Maker** (from `(turn₀, M₀, B₀)`). -/
theorem turnMakerWinsFrom_of_invariant [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} (Inv : Bool → Finset X → Finset X → Prop)
    {turn₀ : Bool} {M₀ B₀ : Finset X} (hInv₀ : Inv turn₀ M₀ B₀) (hDisj₀ : Disjoint M₀ B₀)
    (hTerm : ∀ turn M B, Inv turn M B → Disjoint M B → Finset.univ \ (M ∪ B) = ∅ →
      ∃ S ∈ ℱ, S ⊆ M)
    (hMaker : ∀ M B, Inv true M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      (¬ ∃ S ∈ ℱ, S ⊆ M) → ∃ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min p (Finset.univ \ (M ∪ B)).card ∧ Inv false (M ∪ Q) B)
    (hBreaker : ∀ M B, Inv false M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      (¬ ∃ S ∈ ℱ, S ⊆ M) → ∀ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min q (Finset.univ \ (M ∪ B)).card → Inv true M (B ∪ Q)) :
    TurnMakerWinsFrom p q ℱ turn₀ M₀ B₀ := by
  suffices hAux : ∀ n : ℕ, ∀ turn : Bool, ∀ M B : Finset X,
      (Finset.univ \ (M ∪ B)).card = n → Inv turn M B → Disjoint M B →
      TurnMakerWinsFrom p q ℱ turn M B from hAux _ turn₀ M₀ B₀ rfl hInv₀ hDisj₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro turn M B hCard hInv hDisj
    by_cases hWin : ∃ S ∈ ℱ, S ⊆ M
    · obtain ⟨S, hS, hSM⟩ := hWin; exact TurnMakerWinsFrom.of_mem hp hq hS hSM
    · by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
      · exact absurd (hTerm turn M B hInv hDisj hEmpty) hWin
      · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
        cases turn
        · refine TurnMakerWinsFrom.breakerStep hp hq hNe fun Q hSub hQCard ↦
            ih _ (hCard ▸ card_sdiff_union_right_lt hSub (nonempty_of_card_eq_min hq hNe hQCard))
              true M (B ∪ Q) rfl (hBreaker M B hInv hDisj hNe hWin Q hSub hQCard)
              (disjoint_union_right_of_subset_sdiff hDisj hSub)
        · obtain ⟨Q, hSub, hQCard, hInvNext⟩ := hMaker M B hInv hDisj hNe hWin
          exact TurnMakerWinsFrom.makerStep hp hq hNe hSub hQCard
            (ih _ (hCard ▸ card_sdiff_union_left_lt hSub (nonempty_of_card_eq_min hp hNe hQCard))
              false (M ∪ Q) B rfl hInvNext (disjoint_union_left_of_subset_sdiff hDisj hSub))

/-- **Strategy invariant principle for Maker** (from the empty initial board). -/
theorem turnMakerWins_of_invariant [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} (Inv : Bool → Finset X → Finset X → Prop)
    {isMakerStart : Bool} (hInv₀ : Inv isMakerStart ∅ ∅)
    (hTerm : ∀ turn M B, Inv turn M B → Disjoint M B → Finset.univ \ (M ∪ B) = ∅ →
      ∃ S ∈ ℱ, S ⊆ M)
    (hMaker : ∀ M B, Inv true M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      (¬ ∃ S ∈ ℱ, S ⊆ M) → ∃ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min p (Finset.univ \ (M ∪ B)).card ∧ Inv false (M ∪ Q) B)
    (hBreaker : ∀ M B, Inv false M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      (¬ ∃ S ∈ ℱ, S ⊆ M) → ∀ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min q (Finset.univ \ (M ∪ B)).card → Inv true M (B ∪ Q)) :
    TurnMakerWins p q ℱ isMakerStart := by
  rw [turnMakerWins_def]
  exact turnMakerWinsFrom_of_invariant hp hq Inv hInv₀ (Finset.disjoint_empty_left ∅)
    hTerm hMaker hBreaker

/-- **Strategy invariant principle for Breaker** (from `(turn₀, M₀, B₀)`). -/
theorem turnBreakerWinsFrom_of_invariant [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} (Inv : Bool → Finset X → Finset X → Prop)
    {turn₀ : Bool} {M₀ B₀ : Finset X} (hInv₀ : Inv turn₀ M₀ B₀) (hDisj₀ : Disjoint M₀ B₀)
    (hSafe : ∀ turn M B, Inv turn M B → Disjoint M B → ∀ S ∈ ℱ, ¬ S ⊆ M)
    (hMaker : ∀ M B, Inv true M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      ∀ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min p (Finset.univ \ (M ∪ B)).card → Inv false (M ∪ Q) B)
    (hBreaker : ∀ M B, Inv false M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      ∃ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min q (Finset.univ \ (M ∪ B)).card ∧ Inv true M (B ∪ Q)) :
    TurnBreakerWinsFrom p q ℱ turn₀ M₀ B₀ := by
  suffices hAux : ∀ n : ℕ, ∀ turn : Bool, ∀ M B : Finset X,
      (Finset.univ \ (M ∪ B)).card = n → Inv turn M B → Disjoint M B →
      TurnBreakerWinsFrom p q ℱ turn M B from hAux _ turn₀ M₀ B₀ rfl hInv₀ hDisj₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro turn M B hCard hInv hDisj
    by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
    · exact TurnBreakerWinsFrom.terminal hEmpty (hSafe turn M B hInv hDisj)
    · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      cases turn
      · obtain ⟨Q, hSub, hQCard, hInvNext⟩ := hBreaker M B hInv hDisj hNe
        exact TurnBreakerWinsFrom.breakerStep hp hq hNe hSub hQCard
          (ih _ (hCard ▸ card_sdiff_union_right_lt hSub (nonempty_of_card_eq_min hq hNe hQCard))
            true M (B ∪ Q) rfl hInvNext (disjoint_union_right_of_subset_sdiff hDisj hSub))
      · refine TurnBreakerWinsFrom.makerStep hp hq hNe fun Q hSub hQCard ↦
          ih _ (hCard ▸ card_sdiff_union_left_lt hSub (nonempty_of_card_eq_min hp hNe hQCard))
            false (M ∪ Q) B rfl (hMaker M B hInv hDisj hNe Q hSub hQCard)
            (disjoint_union_left_of_subset_sdiff hDisj hSub)

/-- **Strategy invariant principle for Breaker** (from the empty initial board). -/
theorem turnBreakerWins_of_invariant [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} (Inv : Bool → Finset X → Finset X → Prop)
    {isMakerStart : Bool} (hInv₀ : Inv isMakerStart ∅ ∅)
    (hSafe : ∀ turn M B, Inv turn M B → Disjoint M B → ∀ S ∈ ℱ, ¬ S ⊆ M)
    (hMaker : ∀ M B, Inv true M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      ∀ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min p (Finset.univ \ (M ∪ B)).card → Inv false (M ∪ Q) B)
    (hBreaker : ∀ M B, Inv false M B → Disjoint M B → (Finset.univ \ (M ∪ B)).Nonempty →
      ∃ Q ⊆ Finset.univ \ (M ∪ B),
        Q.card = min q (Finset.univ \ (M ∪ B)).card ∧ Inv true M (B ∪ Q)) :
    TurnBreakerWins p q ℱ isMakerStart := by
  rw [turnBreakerWins_def]
  exact turnBreakerWinsFrom_of_invariant hp hq Inv hInv₀ (Finset.disjoint_empty_left ∅)
    hSafe hMaker hBreaker

/-- **Safety / hitting criterion**: if `0 < p`, `0 < q`, `M` and `B` are disjoint, and Breaker's
set `B` already intersects every winning set `S ∈ ℱ`, then Breaker wins from `(turn, M, B)`. -/
theorem TurnBreakerWinsFrom.of_hitting [DecidableEq X] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ℱ : Set (Finset X)} {turn : Bool} {M B : Finset X} (hDisj : Disjoint M B)
    (hHit : ∀ S ∈ ℱ, (B ∩ S).Nonempty) : TurnBreakerWinsFrom p q ℱ turn M B := by
  refine turnBreakerWinsFrom_of_invariant hp hq (fun _ _ B' ↦ ∀ S ∈ ℱ, (B' ∩ S).Nonempty)
    hHit hDisj ?_ (fun _ _ hH _ _ _ _ _ ↦ hH) fun M' B' hH _ _ ↦ ?_
  · intro _ M' B' hH hDisj' S hS hSM
    obtain ⟨x, hx⟩ := hH S hS; rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hDisj' (hSM hx.2) hx.1
  · obtain ⟨Q, hSub, hCard⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_right q (Finset.univ \ (M' ∪ B')).card)
    exact ⟨Q, hSub, hCard, fun S hS ↦ (hH S hS).mono
      (Finset.inter_subset_inter Finset.subset_union_left Finset.Subset.rfl)⟩

/-! ### State, Bias, Family Monotonicity, First-Player Advantage, and Embeddings -/

private lemma turnMakerWinsFrom_of_embedding_mono_aux {Y : Type*} [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : 0 < p₁) (hq₂ : 0 < q₂) (hp : p₁ ≤ p₂) (hq : q₂ ≤ q₁) (e : X ↪ Y)
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hℱ : ∀ S ∈ ℱ₁, S.map e ∈ ℱ₂) :
    ∀ n : ℕ, ∀ turn : Bool, ∀ M₁ B₁ : Finset X, ∀ M₂ B₂ : Finset Y,
      (Finset.univ \ (M₁ ∪ B₁)).card + (Finset.univ \ (M₂ ∪ B₂)).card = n →
      Disjoint M₁ B₁ → Disjoint M₂ B₂ → M₁.map e ⊆ M₂ → (∀ x : X, e x ∈ B₂ → x ∈ B₁) →
      TurnMakerWinsFrom p₁ q₁ ℱ₁ turn M₁ B₁ → TurnMakerWinsFrom p₂ q₂ ℱ₂ turn M₂ B₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro turn M₁ B₁ M₂ B₂ hCard hDisj₁ hDisj₂ hM hB hWin
    have hp₂ : 0 < p₂ := lt_of_lt_of_le hp₁ hp
    have hq₁ : 0 < q₁ := lt_of_lt_of_le hq₂ hq
    by_cases hEmpty₁ : Finset.univ \ (M₁ ∪ B₁) = ∅
    · obtain ⟨S, hS, hSM⟩ := (turnMakerWinsFrom_terminal_iff hEmpty₁).mp hWin
      exact TurnMakerWinsFrom.of_mem hp₂ hq₂ (hℱ S hS) ((Finset.map_subset_map.mpr hSM).trans hM)
    · have hNe₁ : (Finset.univ \ (M₁ ∪ B₁)).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp hEmpty₁
      by_cases hEmpty₂ : Finset.univ \ (M₂ ∪ B₂) = ∅
      · have hFlip : TurnMakerWinsFrom p₂ q₂ ℱ₂ (!turn) M₂ B₂ := by
          cases turn
          · obtain ⟨Q₁, hQ₁Sub, hQ₁Card⟩ :=
              Finset.exists_subset_card_eq (Nat.min_le_right q₁ (Finset.univ \ (M₁ ∪ B₁)).card)
            have hLt : (Finset.univ \ (M₁ ∪ (B₁ ∪ Q₁))).card +
                (Finset.univ \ (M₂ ∪ B₂)).card < n := by
              rw [← hCard]; exact Nat.add_lt_add_right
                (card_sdiff_union_right_lt hQ₁Sub (nonempty_of_card_eq_min hq₁ hNe₁ hQ₁Card)) _
            exact ih _ hLt true M₁ (B₁ ∪ Q₁) M₂ B₂ rfl
              (disjoint_union_right_of_subset_sdiff hDisj₁ hQ₁Sub) hDisj₂ hM
              (fun x hxB₂ ↦ Finset.mem_union_left Q₁ (hB x hxB₂))
              ((turnMakerWinsFrom_false_iff hp₁ hq₁ hNe₁).mp hWin Q₁ hQ₁Sub hQ₁Card)
          · obtain ⟨Q₁, hQ₁Sub, hQ₁Card, hNext₁⟩ :=
              (turnMakerWinsFrom_true_iff hp₁ hq₁ hNe₁).mp hWin
            have hMQ₁ : (M₁ ∪ Q₁).map e ⊆ M₂ := by
              rw [Finset.map_union]
              refine Finset.union_subset hM fun y hyQ₁ ↦ ?_
              obtain ⟨x, hxQ₁, rfl⟩ := Finset.mem_map.mp hyQ₁
              have hxNotB₂ : e x ∉ B₂ := fun hxB₂ ↦
                (Finset.mem_sdiff.mp (hQ₁Sub hxQ₁)).2 (Finset.mem_union_right M₁ (hB x hxB₂))
              by_contra hxNotM₂
              have hxEmp : e x ∈ Finset.univ \ (M₂ ∪ B₂) := Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, fun hU ↦ (Finset.mem_union.mp hU).elim hxNotM₂ hxNotB₂⟩
              rw [hEmpty₂] at hxEmp; exact Finset.notMem_empty _ hxEmp
            have hLt : (Finset.univ \ ((M₁ ∪ Q₁) ∪ B₁)).card +
                (Finset.univ \ (M₂ ∪ B₂)).card < n := by
              rw [← hCard]; exact Nat.add_lt_add_right
                (card_sdiff_union_left_lt hQ₁Sub (nonempty_of_card_eq_min hp₁ hNe₁ hQ₁Card)) _
            exact ih _ hLt false (M₁ ∪ Q₁) B₁ M₂ B₂ rfl
              (disjoint_union_left_of_subset_sdiff hDisj₁ hQ₁Sub) hDisj₂ hMQ₁ hB hNext₁
        exact TurnMakerWinsFrom.terminal hEmpty₂ ((turnMakerWinsFrom_terminal_iff hEmpty₂).mp hFlip)
      · have hNe₂ : (Finset.univ \ (M₂ ∪ B₂)).Nonempty :=
          Finset.ne_empty_iff_nonempty.mp hEmpty₂
        cases turn
        · refine TurnMakerWinsFrom.breakerStep hp₂ hq₂ hNe₂ fun Q₂ hQ₂Sub hQ₂Card ↦ ?_
          let A := (Finset.univ \ (M₁ ∪ B₁)).filter (fun x ↦ e x ∈ Q₂)
          have hASubU₁ : A ⊆ Finset.univ \ (M₁ ∪ B₁) := Finset.filter_subset _ _
          have hACardLeQ₁ : A.card ≤ q₁ := by
            have hMapSub : A.map e ⊆ Q₂ := fun y hy ↦ by
              obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hy; exact (Finset.mem_filter.mp hxA).2
            have hLe := (Finset.card_le_card hMapSub).trans
              (hQ₂Card ▸ (Nat.min_le_left _ _).trans hq)
            rwa [Finset.card_map] at hLe
          obtain ⟨Q₁, hAQ₁, hQ₁Sub, hQ₁Card⟩ := exists_subset_card_eq_of_subset hASubU₁
            (le_min hACardLeQ₁ (Finset.card_le_card hASubU₁))
            (Nat.min_le_right q₁ (Finset.univ \ (M₁ ∪ B₁)).card)
          have hBNext : ∀ x : X, e x ∈ B₂ ∪ Q₂ → x ∈ B₁ ∪ Q₁ := fun x hx ↦ by
            rcases Finset.mem_union.mp hx with hxB₂ | hxQ₂
            · exact Finset.mem_union_left Q₁ (hB x hxB₂)
            · by_cases hxB₁ : x ∈ B₁
              · exact Finset.mem_union_left Q₁ hxB₁
              · have hxNotM₁ : x ∉ M₁ := fun hxM₁ ↦ (Finset.mem_sdiff.mp (hQ₂Sub hxQ₂)).2
                  (Finset.mem_union_left B₂ (hM (Finset.mem_map_of_mem e hxM₁)))
                exact Finset.mem_union_right B₁ (hAQ₁ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                    fun hU ↦ (Finset.mem_union.mp hU).elim hxNotM₁ hxB₁⟩, hxQ₂⟩))
          have hLt : (Finset.univ \ (M₁ ∪ (B₁ ∪ Q₁))).card +
              (Finset.univ \ (M₂ ∪ (B₂ ∪ Q₂))).card < n := by
            rw [← hCard]; exact Nat.add_lt_add
              (card_sdiff_union_right_lt hQ₁Sub (nonempty_of_card_eq_min hq₁ hNe₁ hQ₁Card))
              (card_sdiff_union_right_lt hQ₂Sub (nonempty_of_card_eq_min hq₂ hNe₂ hQ₂Card))
          exact ih _ hLt true M₁ (B₁ ∪ Q₁) M₂ (B₂ ∪ Q₂) rfl
            (disjoint_union_right_of_subset_sdiff hDisj₁ hQ₁Sub)
            (disjoint_union_right_of_subset_sdiff hDisj₂ hQ₂Sub) hM hBNext
            ((turnMakerWinsFrom_false_iff hp₁ hq₁ hNe₁).mp hWin Q₁ hQ₁Sub hQ₁Card)
        · obtain ⟨Q₁, hQ₁Sub, hQ₁Card, hNext₁⟩ :=
            (turnMakerWinsFrom_true_iff hp₁ hq₁ hNe₁).mp hWin
          let A := Q₁.map e ∩ (Finset.univ \ (M₂ ∪ B₂))
          have hASubU₂ : A ⊆ Finset.univ \ (M₂ ∪ B₂) := Finset.inter_subset_right
          have hACardLeP₂ : A.card ≤ p₂ :=
            (Finset.card_le_card (Finset.inter_subset_left (s₁ := Q₁.map e))).trans
              (by rw [Finset.card_map, hQ₁Card]; exact (Nat.min_le_left _ _).trans hp)
          obtain ⟨Q₂, hAQ₂, hQ₂Sub, hQ₂Card⟩ := exists_subset_card_eq_of_subset hASubU₂
            (le_min hACardLeP₂ (Finset.card_le_card hASubU₂))
            (Nat.min_le_right p₂ (Finset.univ \ (M₂ ∪ B₂)).card)
          have hMNext : (M₁ ∪ Q₁).map e ⊆ M₂ ∪ Q₂ := by
            rw [Finset.map_union]
            refine Finset.union_subset (hM.trans Finset.subset_union_left) fun y hyQ₁ ↦ ?_
            obtain ⟨x, hxQ₁, rfl⟩ := Finset.mem_map.mp hyQ₁
            by_cases hxM₂ : e x ∈ M₂
            · exact Finset.mem_union_left Q₂ hxM₂
            · have hxNotB₂ : e x ∉ B₂ := fun hxB₂ ↦
                (Finset.mem_sdiff.mp (hQ₁Sub hxQ₁)).2 (Finset.mem_union_right M₁ (hB x hxB₂))
              exact Finset.mem_union_right M₂ (hAQ₂ (Finset.mem_inter.mpr
                ⟨Finset.mem_map_of_mem e hxQ₁, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ _, fun hU ↦ (Finset.mem_union.mp hU).elim hxM₂ hxNotB₂⟩⟩))
          have hLt : (Finset.univ \ ((M₁ ∪ Q₁) ∪ B₁)).card +
              (Finset.univ \ ((M₂ ∪ Q₂) ∪ B₂)).card < n := by
            rw [← hCard]; exact Nat.add_lt_add
              (card_sdiff_union_left_lt hQ₁Sub (nonempty_of_card_eq_min hp₁ hNe₁ hQ₁Card))
              (card_sdiff_union_left_lt hQ₂Sub (nonempty_of_card_eq_min hp₂ hNe₂ hQ₂Card))
          exact TurnMakerWinsFrom.makerStep hp₂ hq₂ hNe₂ hQ₂Sub hQ₂Card
            (ih _ hLt false (M₁ ∪ Q₁) B₁ (M₂ ∪ Q₂) B₂ rfl
              (disjoint_union_left_of_subset_sdiff hDisj₁ hQ₁Sub)
              (disjoint_union_left_of_subset_sdiff hDisj₂ hQ₂Sub) hMNext hB hNext₁)

/-- **State, bias, and family monotonicity for Maker**: increasing Maker's bias, decreasing
Breaker's bias, enlarging Maker's stones, shrinking Breaker's stones, and enlarging the winning
family all preserve Maker's winning strategy. -/
theorem TurnMakerWinsFrom.mono [DecidableEq X] {p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : 0 < p₁) (hq₂ : 0 < q₂) (hp : p₁ ≤ p₂) (hq : q₂ ≤ q₁)
    {ℱ₁ ℱ₂ : Set (Finset X)} {turn : Bool} {M₁ M₂ B₁ B₂ : Finset X}
    (hDisj₁ : Disjoint M₁ B₁) (hDisj₂ : Disjoint M₂ B₂) (hM : M₁ ⊆ M₂) (hB : B₂ ⊆ B₁)
    (hℱ : ℱ₁ ⊆ ℱ₂) (hWin : TurnMakerWinsFrom p₁ q₁ ℱ₁ turn M₁ B₁) :
    TurnMakerWinsFrom p₂ q₂ ℱ₂ turn M₂ B₂ :=
  turnMakerWinsFrom_of_embedding_mono_aux hp₁ hq₂ hp hq (Function.Embedding.refl X)
    (fun S hS ↦ by simpa using hℱ hS) _ turn M₁ B₁ M₂ B₂ rfl hDisj₁ hDisj₂
    (by simpa using hM) (fun _ hx ↦ hB hx) hWin

/-- **State, bias, and family monotonicity for Breaker**: decreasing Maker's bias, increasing
Breaker's bias, shrinking Maker's stones, enlarging Breaker's stones, and shrinking the winning
family all preserve Breaker's winning strategy. -/
theorem TurnBreakerWinsFrom.mono [DecidableEq X] {p₁ p₂ q₁ q₂ : ℕ}
    (hp₂ : 0 < p₂) (hq₁ : 0 < q₁) (hp : p₂ ≤ p₁) (hq : q₁ ≤ q₂)
    {ℱ₁ ℱ₂ : Set (Finset X)} {turn : Bool} {M₁ M₂ B₁ B₂ : Finset X}
    (hDisj₁ : Disjoint M₁ B₁) (hDisj₂ : Disjoint M₂ B₂) (hM : M₂ ⊆ M₁) (hB : B₁ ⊆ B₂)
    (hℱ : ℱ₂ ⊆ ℱ₁) (hWin : TurnBreakerWinsFrom p₁ q₁ ℱ₁ turn M₁ B₁) :
    TurnBreakerWinsFrom p₂ q₂ ℱ₂ turn M₂ B₂ := by
  rw [turnBreakerWinsFrom_iff_not_makerWinsFrom hp₂ (lt_of_lt_of_le hq₁ hq)]
  rw [turnBreakerWinsFrom_iff_not_makerWinsFrom (lt_of_lt_of_le hp₂ hp) hq₁] at hWin
  exact fun hM₂ ↦ hWin (hM₂.mono hp₂ hq₁ hp hq hDisj₂ hDisj₁ hM hB hℱ)

/-- Enlarging the winning family preserves `Combinatorics.TurnMakerWinsFrom` for any biases. -/
lemma TurnMakerWinsFrom.mono_family [DecidableEq X] {p q : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hℱ : ℱ₁ ⊆ ℱ₂) {turn : Bool} {M B : Finset X} (h : TurnMakerWinsFrom p q ℱ₁ turn M B) :
    TurnMakerWinsFrom p q ℱ₂ turn M B := by
  induction h with
  | terminal hEnd hWin =>
    obtain ⟨S, hS, hSM⟩ := hWin; exact TurnMakerWinsFrom.terminal hEnd ⟨S, hℱ hS, hSM⟩
  | makerStep hp hq hNe hSub hCard _ ih => exact TurnMakerWinsFrom.makerStep hp hq hNe hSub hCard ih
  | breakerStep hp hq hNe _ ih => exact TurnMakerWinsFrom.breakerStep hp hq hNe ih

/-- Shrinking the winning family preserves `Combinatorics.TurnBreakerWinsFrom` for any biases. -/
lemma TurnBreakerWinsFrom.anti_family [DecidableEq X] {p q : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hℱ : ℱ₁ ⊆ ℱ₂) {turn : Bool} {M B : Finset X} (h : TurnBreakerWinsFrom p q ℱ₂ turn M B) :
    TurnBreakerWinsFrom p q ℱ₁ turn M B := by
  induction h with
  | terminal hEnd hLose => exact TurnBreakerWinsFrom.terminal hEnd fun S hS ↦ hLose S (hℱ hS)
  | makerStep hp hq hNe _ ih => exact TurnBreakerWinsFrom.makerStep hp hq hNe ih
  | breakerStep hp hq hNe hSub hCard _ ih =>
    exact TurnBreakerWinsFrom.breakerStep hp hq hNe hSub hCard ih

/-- Enlarging the winning family preserves a winning strategy for Maker from the empty board. -/
theorem TurnMakerWins.mono_family {p q : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)} (hℱ : ℱ₁ ⊆ ℱ₂)
    {isMakerStart : Bool} (h : TurnMakerWins p q ℱ₁ isMakerStart) :
    TurnMakerWins p q ℱ₂ isMakerStart := by
  classical
  exact (turnMakerWins_def p q ℱ₂ isMakerStart).mpr
    (((turnMakerWins_def p q ℱ₁ isMakerStart).mp h).mono_family hℱ)

/-- Shrinking the winning family preserves a winning strategy for Breaker from the empty board. -/
theorem TurnBreakerWins.anti_family {p q : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)} (hℱ : ℱ₁ ⊆ ℱ₂)
    {isMakerStart : Bool} (h : TurnBreakerWins p q ℱ₂ isMakerStart) :
    TurnBreakerWins p q ℱ₁ isMakerStart := by
  classical
  exact (turnBreakerWins_def p q ℱ₁ isMakerStart).mpr
    (((turnBreakerWins_def p q ℱ₂ isMakerStart).mp h).anti_family hℱ)

/-- Bias monotonicity for Maker from the empty initial board. -/
theorem TurnMakerWins.mono_bias {p₁ p₂ q₁ q₂ : ℕ} (hp₁ : 0 < p₁) (hq₂ : 0 < q₂)
    (hp : p₁ ≤ p₂) (hq : q₂ ≤ q₁) {ℱ : Set (Finset X)} {isMakerStart : Bool}
    (h : TurnMakerWins p₁ q₁ ℱ isMakerStart) : TurnMakerWins p₂ q₂ ℱ isMakerStart := by
  classical
  rw [turnMakerWins_def] at h ⊢
  exact h.mono hp₁ hq₂ hp hq (Finset.disjoint_empty_left ∅) (Finset.disjoint_empty_left ∅)
    Finset.Subset.rfl Finset.Subset.rfl Set.Subset.rfl

/-- Bias monotonicity for Breaker from the empty initial board. -/
theorem TurnBreakerWins.mono_bias {p₁ p₂ q₁ q₂ : ℕ} (hp₂ : 0 < p₂) (hq₁ : 0 < q₁)
    (hp : p₂ ≤ p₁) (hq : q₁ ≤ q₂) {ℱ : Set (Finset X)} {isMakerStart : Bool}
    (h : TurnBreakerWins p₁ q₁ ℱ isMakerStart) : TurnBreakerWins p₂ q₂ ℱ isMakerStart := by
  classical
  rw [turnBreakerWins_def] at h ⊢
  exact h.mono hp₂ hq₁ hp hq (Finset.disjoint_empty_left ∅) (Finset.disjoint_empty_left ∅)
    Finset.Subset.rfl Finset.Subset.rfl Set.Subset.rfl

/-- **First-player advantage for Maker**: if Maker wins starting second (`false`), then Maker also
wins starting first (`true`). -/
theorem TurnMakerWins.asFirst_of_asSecond {p q : ℕ} {ℱ : Set (Finset X)}
    (h : TurnMakerWins p q ℱ false) : TurnMakerWins p q ℱ true := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · rw [turnMakerWins_def] at h ⊢
    have hEnd : Finset.univ \ ((∅ : Finset X) ∪ ∅) = ∅ := by simp
    exact TurnMakerWinsFrom.terminal hEnd ((turnMakerWinsFrom_terminal_iff hEnd).mp h)
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact absurd h (not_turnMakerWins_zero_left q ℱ false)
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact absurd h (not_turnMakerWins_zero_right p ℱ false)
      · rw [turnMakerWins_def] at h ⊢
        have hNe : (Finset.univ \ ((∅ : Finset X) ∪ ∅)).Nonempty := by simp
        obtain ⟨Q, hSub, hQCard⟩ :=
          Finset.exists_subset_card_eq
            (Nat.min_le_right q (Finset.univ \ ((∅ : Finset X) ∪ ∅)).card)
        have hNext := (turnMakerWinsFrom_false_iff hp hq hNe).mp h Q hSub hQCard
        rw [Finset.empty_union] at hNext
        exact hNext.mono hp hq le_rfl le_rfl (Finset.disjoint_empty_left Q)
          (Finset.disjoint_empty_left ∅) Finset.Subset.rfl (Finset.empty_subset Q) Set.Subset.rfl

/-- **First-player advantage for Breaker**: if Breaker wins starting second (`true`), then Breaker
also wins starting first (`false`). -/
theorem TurnBreakerWins.asFirst_of_asSecond {p q : ℕ} {ℱ : Set (Finset X)}
    (h : TurnBreakerWins p q ℱ true) : TurnBreakerWins p q ℱ false := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · rw [turnBreakerWins_def] at h ⊢
    have hEnd : Finset.univ \ ((∅ : Finset X) ∪ ∅) = ∅ := by simp
    exact TurnBreakerWinsFrom.terminal hEnd ((turnBreakerWinsFrom_terminal_iff hEnd).mp h)
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact absurd h (not_turnBreakerWins_zero_left q ℱ true)
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact absurd h (not_turnBreakerWins_zero_right p ℱ true)
      · rw [turnBreakerWins_def] at h ⊢
        have hNe : (Finset.univ \ ((∅ : Finset X) ∪ ∅)).Nonempty := by simp
        obtain ⟨Q, hSub, hQCard⟩ :=
          Finset.exists_subset_card_eq
            (Nat.min_le_right p (Finset.univ \ ((∅ : Finset X) ∪ ∅)).card)
        have hNext := (turnBreakerWinsFrom_true_iff hp hq hNe).mp h Q hSub hQCard
        rw [Finset.empty_union] at hNext
        exact hNext.mono hp hq le_rfl le_rfl (Finset.disjoint_empty_right Q)
          (Finset.disjoint_empty_left ∅) (Finset.empty_subset Q) Finset.Subset.rfl Set.Subset.rfl

section EmbeddingsAndEquivariance
variable {Y : Type*} [Fintype Y]

/-- Embedding transfer for `Combinatorics.TurnMakerWinsFrom`: if `e : X ↪ Y` maps winning sets of
`ℱ₁` into `ℱ₂`, then a Maker-winning state `(M₁, B₁)` transfers to any compatible state `(M₂, B₂)`
on `Y`. -/
theorem TurnMakerWinsFrom.of_embedding [DecidableEq X] [DecidableEq Y] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (e : X ↪ Y) {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)}
    (hℱ : ∀ S ∈ ℱ₁, S.map e ∈ ℱ₂) {turn : Bool} {M₁ B₁ : Finset X} {M₂ B₂ : Finset Y}
    (hDisj₁ : Disjoint M₁ B₁) (hDisj₂ : Disjoint M₂ B₂) (hM : M₁.map e ⊆ M₂)
    (hB : ∀ x : X, e x ∈ B₂ → x ∈ B₁) (hWin : TurnMakerWinsFrom p q ℱ₁ turn M₁ B₁) :
    TurnMakerWinsFrom p q ℱ₂ turn M₂ B₂ :=
  turnMakerWinsFrom_of_embedding_mono_aux hp hq le_rfl le_rfl e hℱ _ turn M₁ B₁ M₂ B₂ rfl
    hDisj₁ hDisj₂ hM hB hWin

/-- Embedding transfer for Maker: if `e : X ↪ Y` maps every winning set in `ℱ₁` to a winning set
in `ℱ₂` (`0 < p`, `0 < q`), then a Maker win on `ℱ₁` transfers to `ℱ₂`. -/
theorem TurnMakerWins.of_embedding {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (e : X ↪ Y)
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hℱ : ∀ S ∈ ℱ₁, S.map e ∈ ℱ₂)
    {isMakerStart : Bool} (hWin : TurnMakerWins p q ℱ₁ isMakerStart) :
    TurnMakerWins p q ℱ₂ isMakerStart := by
  classical
  rw [turnMakerWins_def] at hWin ⊢
  exact hWin.of_embedding hp hq e hℱ (Finset.disjoint_empty_left ∅)
    (Finset.disjoint_empty_left ∅) (by simp) (fun _ h ↦ by simp at h)

/-- Dual embedding transfer for Breaker: if `e : X ↪ Y` maps every winning set in `ℱ₁` to a
winning set in `ℱ₂` (`0 < p`, `0 < q`), then a Breaker win on `ℱ₂` pulls back to `ℱ₁`. -/
theorem TurnBreakerWins.anti_embedding {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (e : X ↪ Y)
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hℱ : ∀ S ∈ ℱ₁, S.map e ∈ ℱ₂)
    {isMakerStart : Bool} (hWin : TurnBreakerWins p q ℱ₂ isMakerStart) :
    TurnBreakerWins p q ℱ₁ isMakerStart := by
  rw [turnBreakerWins_iff_not_makerWins hp hq] at hWin ⊢
  exact fun hM ↦ hWin (hM.of_embedding hp hq e hℱ)

private lemma map_sdiff_union_equiv [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)
    (M B : Finset X) :
    Finset.univ \ (M.map e.toEmbedding ∪ B.map e.toEmbedding) =
      (Finset.univ \ (M ∪ B)).map e.toEmbedding := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_map,
    Equiv.coe_toEmbedding, true_and]
  constructor
  · intro hNot
    refine ⟨e.symm y, fun hMB ↦ hNot ?_, e.apply_symm_apply y⟩
    exact hMB.elim (fun hM ↦ Or.inl ⟨e.symm y, hM, e.apply_symm_apply y⟩)
      (fun hB ↦ Or.inr ⟨e.symm y, hB, e.apply_symm_apply y⟩)
  · rintro ⟨x, hxNot, rfl⟩ (⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩)
    · exact hxNot (Or.inl (e.injective hEq ▸ hx'))
    · exact hxNot (Or.inr (e.injective hEq ▸ hx'))

omit [Fintype X] [Fintype Y] in
private lemma exists_subset_map_iff (e : X ≃ Y) {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (M : Finset X) :
    (∃ T ∈ ℱ', T ⊆ M.map e.toEmbedding) ↔ ∃ S ∈ ℱ, S ⊆ M := by
  classical
  refine ⟨fun ⟨T, hT, hTM⟩ ↦ ⟨T.map e.symm.toEmbedding, (hℱ _).mp (by
    have hEq : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    rwa [hEq]), fun x hx ↦ ?_⟩,
    fun ⟨S, hS, hSM⟩ ↦ ⟨S.map e.toEmbedding, (hℱ S).mpr hS, Finset.map_subset_map.mpr hSM⟩⟩
  obtain ⟨y, hyT, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨x', hx', hEq⟩ := Finset.mem_map.mp (hTM hyT)
  have hxEq : x' = e.symm y := by rw [← Equiv.apply_symm_apply e y] at hEq; exact e.injective hEq
  simpa [hxEq] using hx'

omit [Fintype X] [Fintype Y] in
private lemma not_exists_subset_map_iff (e : X ≃ Y) {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (M : Finset X) :
    (∀ T ∈ ℱ', ¬ T ⊆ M.map e.toEmbedding) ↔ ∀ S ∈ ℱ, ¬ S ⊆ M := by
  have h := not_congr (exists_subset_map_iff e hℱ M)
  simpa only [not_exists, not_and] using h

/-- Bijection equivariance of `Combinatorics.TurnMakerWinsFrom` for disjoint states and any biases.
-/
theorem turnMakerWinsFrom_map_iff [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (p q : ℕ)
    {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (turn : Bool) {M B : Finset X}
    (hDisj : Disjoint M B) :
    TurnMakerWinsFrom p q ℱ' turn (M.map e.toEmbedding) (B.map e.toEmbedding) ↔
      TurnMakerWinsFrom p q ℱ turn M B := by
  by_cases hPos : 0 < p ∧ 0 < q
  · have hDisj' : Disjoint (M.map e.toEmbedding) (B.map e.toEmbedding) :=
      Finset.disjoint_map e.toEmbedding |>.mpr hDisj
    refine ⟨fun h ↦ ?_, fun h ↦ h.of_embedding hPos.1 hPos.2 e.toEmbedding
      (fun S hS ↦ (hℱ S).mpr hS) hDisj hDisj' Finset.Subset.rfl fun x hxB ↦ ?_⟩
    · have hBack := h.of_embedding hPos.1 hPos.2 e.symm.toEmbedding
        (fun T hT ↦ (hℱ (T.map e.symm.toEmbedding)).mp (by
          have hEq : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
          rwa [hEq]))
        hDisj' hDisj (by simp [Finset.map_map]) fun y hyB ↦
          Finset.mem_map.mpr ⟨e.symm y, hyB, by simp⟩
      simpa [Finset.map_map] using hBack
    · obtain ⟨x', hx', hEq⟩ := Finset.mem_map.mp hxB
      simpa [← e.injective (by simpa using hEq)] using hx'
  · by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
    · have hEmpty' : Finset.univ \ (M.map e.toEmbedding ∪ B.map e.toEmbedding) = ∅ := by
        rw [map_sdiff_union_equiv, hEmpty, Finset.map_empty]
      rw [turnMakerWinsFrom_terminal_iff hEmpty', turnMakerWinsFrom_terminal_iff hEmpty]
      exact exists_subset_map_iff e hℱ M
    · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      have hNe' : (Finset.univ \ (M.map e.toEmbedding ∪ B.map e.toEmbedding)).Nonempty := by
        rw [map_sdiff_union_equiv]; exact hNe.map
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [not_turnMakerWinsFrom_zero_left q _ turn hNe,
          not_turnMakerWinsFrom_zero_left q _ turn hNe']
      · have hq0 : q = 0 := by omega
        subst hq0
        simp [not_turnMakerWinsFrom_zero_right p _ turn hNe,
          not_turnMakerWinsFrom_zero_right p _ turn hNe']

/-- Bijection equivariance of `Combinatorics.TurnBreakerWinsFrom` for disjoint states and any
biases. -/
theorem turnBreakerWinsFrom_map_iff [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (p q : ℕ)
    {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (turn : Bool) {M B : Finset X}
    (hDisj : Disjoint M B) :
    TurnBreakerWinsFrom p q ℱ' turn (M.map e.toEmbedding) (B.map e.toEmbedding) ↔
      TurnBreakerWinsFrom p q ℱ turn M B := by
  by_cases hPos : 0 < p ∧ 0 < q
  · rw [turnBreakerWinsFrom_iff_not_makerWinsFrom hPos.1 hPos.2,
      turnBreakerWinsFrom_iff_not_makerWinsFrom hPos.1 hPos.2,
      turnMakerWinsFrom_map_iff e p q hℱ turn hDisj]
  · by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
    · have hEmpty' : Finset.univ \ (M.map e.toEmbedding ∪ B.map e.toEmbedding) = ∅ := by
        rw [map_sdiff_union_equiv, hEmpty, Finset.map_empty]
      rw [turnBreakerWinsFrom_terminal_iff hEmpty', turnBreakerWinsFrom_terminal_iff hEmpty]
      exact not_exists_subset_map_iff e hℱ M
    · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      have hNe' : (Finset.univ \ (M.map e.toEmbedding ∪ B.map e.toEmbedding)).Nonempty := by
        rw [map_sdiff_union_equiv]; exact hNe.map
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [not_turnBreakerWinsFrom_zero_left q _ turn hNe,
          not_turnBreakerWinsFrom_zero_left q _ turn hNe']
      · have hq0 : q = 0 := by omega
        subst hq0
        simp [not_turnBreakerWinsFrom_zero_right p _ turn hNe,
          not_turnBreakerWinsFrom_zero_right p _ turn hNe']

/-- Maker's winning predicate is invariant under bijections of the ground type. -/
theorem turnMakerWins_mapFamily_iff (e : X ≃ Y) (p q : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) :
    TurnMakerWins p q (Finset.map e.toEmbedding '' ℱ) isMakerStart ↔
      TurnMakerWins p q ℱ isMakerStart := by
  classical
  rw [turnMakerWins_def, turnMakerWins_def]
  simpa using turnMakerWinsFrom_map_iff e p q (ℱ := ℱ) (ℱ' := Finset.map e.toEmbedding '' ℱ)
    (fun S ↦ ⟨fun ⟨T, hT, hEq⟩ ↦ Finset.map_injective e.toEmbedding hEq ▸ hT,
      fun hS ↦ ⟨S, hS, rfl⟩⟩) isMakerStart (Finset.disjoint_empty_left ∅)

/-- Breaker's winning predicate is invariant under bijections of the ground type. -/
theorem turnBreakerWins_mapFamily_iff (e : X ≃ Y) (p q : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) :
    TurnBreakerWins p q (Finset.map e.toEmbedding '' ℱ) isMakerStart ↔
      TurnBreakerWins p q ℱ isMakerStart := by
  classical
  rw [turnBreakerWins_def, turnBreakerWins_def]
  simpa using turnBreakerWinsFrom_map_iff e p q (ℱ := ℱ) (ℱ' := Finset.map e.toEmbedding '' ℱ)
    (fun S ↦ ⟨fun ⟨T, hT, hEq⟩ ↦ Finset.map_injective e.toEmbedding hEq ▸ hT,
      fun hS ↦ ⟨S, hS, rfl⟩⟩) isMakerStart (Finset.disjoint_empty_left ∅)

end EmbeddingsAndEquivariance

/-! ### Transversal-Dual Switching Theorem -/

section TransversalDual
variable [DecidableEq X]

private lemma turnMakerWinsFrom_transversalDual_iff_aux (p q : ℕ) (ℱ : Finset (Finset X)) :
    ∀ n : ℕ, ∀ isTurnA : Bool, ∀ A B : Finset X, (Finset.univ \ (A ∪ B)).card = n →
      Disjoint A B →
      (TurnMakerWinsFrom p q (ℱ.transversalDual : Set (Finset X)) isTurnA A B ↔
        TurnBreakerWinsFrom q p (ℱ : Set (Finset X)) (!isTurnA) B A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro isTurnA A B hCard hDisj
    by_cases hEmpty : Finset.univ \ (A ∪ B) = ∅
    · have hEmpty' : Finset.univ \ (B ∪ A) = ∅ := by rwa [Finset.union_comm]
      rw [turnMakerWinsFrom_terminal_iff hEmpty, turnBreakerWinsFrom_terminal_iff hEmpty']
      have hCompl : Aᶜ = B := by
        ext x; rw [Finset.mem_compl]
        refine ⟨fun hxA ↦ by_contra fun hxB ↦ ?_,
          fun hxB hxA ↦ Finset.disjoint_left.mp hDisj hxA hxB⟩
        have hxMem : x ∈ Finset.univ \ (A ∪ B) := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, fun hU ↦ (Finset.mem_union.mp hU).elim hxA hxB⟩
        rw [hEmpty] at hxMem; exact Finset.notMem_empty x hxMem
      constructor
      · rintro ⟨T, hT, hTA⟩ S hS hSB
        rw [Finset.mem_coe, Finset.mem_transversalDual_iff] at hT
        obtain ⟨x, hx⟩ := hT.1 S (Finset.mem_coe.mp hS)
        rw [Finset.mem_inter] at hx
        exact Finset.disjoint_left.mp hDisj (hTA hx.1) (hSB hx.2)
      · intro hNoSub
        have hIndep : ℱ.IsIndepFamily Aᶜ := by
          rw [Finset.isIndepFamily_iff, hCompl]
          exact fun S hS ↦ hNoSub S (Finset.mem_coe.mpr hS)
        obtain ⟨T, hTA, hTMin⟩ := Finset.exists_isMinimalTransversal_subset_of_isTransversal
          (Finset.isTransversal_iff_isIndepFamily_compl.mpr hIndep)
        exact ⟨T, Finset.mem_coe.mpr (Finset.mem_transversalDual_iff.mpr hTMin), hTA⟩
    · have hNe : (Finset.univ \ (A ∪ B)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      have hNe' : (Finset.univ \ (B ∪ A)).Nonempty := by rwa [Finset.union_comm]
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [not_turnMakerWinsFrom_zero_left q _ isTurnA hNe,
          not_turnBreakerWinsFrom_zero_right q _ (!isTurnA) hNe']
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp [not_turnMakerWinsFrom_zero_right p _ isTurnA hNe,
            not_turnBreakerWinsFrom_zero_left p _ (!isTurnA) hNe']
        · cases isTurnA
          · simp only [Bool.not_false]
            rw [turnMakerWinsFrom_false_iff hp hq hNe, turnBreakerWinsFrom_true_iff hq hp hNe']
            refine forall_congr' fun Q ↦ ?_
            rw [Finset.union_comm B A]
            refine imp_congr_right fun hSub ↦ imp_congr_right fun hQCard ↦ ?_
            have hLt : (Finset.univ \ (A ∪ (B ∪ Q))).card < n := by
              rw [← hCard]
              exact card_sdiff_union_right_lt hSub (nonempty_of_card_eq_min hq hNe hQCard)
            exact ih _ hLt true A (B ∪ Q) rfl (disjoint_union_right_of_subset_sdiff hDisj hSub)
          · simp only [Bool.not_true]
            rw [turnMakerWinsFrom_true_iff hp hq hNe, turnBreakerWinsFrom_false_iff hq hp hNe']
            refine exists_congr fun Q ↦ ?_
            rw [Finset.union_comm B A]
            refine and_congr_right fun hSub ↦ and_congr_right fun hQCard ↦ ?_
            have hLt : (Finset.univ \ ((A ∪ Q) ∪ B)).card < n := by
              rw [← hCard]
              exact card_sdiff_union_left_lt hSub (nonempty_of_card_eq_min hp hNe hQCard)
            exact ih _ hLt false (A ∪ Q) B rfl (disjoint_union_left_of_subset_sdiff hDisj hSub)

/-- **Transversal-dual switching theorem** (arbitrary disjoint position): playing Maker on
`ℱ.transversalDual` with bias `(p, q)` from `(isTurnA, A, B)` is equivalent to playing Breaker on
`ℱ` with bias `(q, p)` from `(!isTurnA, B, A)`. -/
theorem turnMakerWinsFrom_transversalDual_iff (p q : ℕ) (ℱ : Finset (Finset X))
    (isTurnA : Bool) {A B : Finset X} (hDisj : Disjoint A B) :
    TurnMakerWinsFrom p q (ℱ.transversalDual : Set (Finset X)) isTurnA A B ↔
      TurnBreakerWinsFrom q p (ℱ : Set (Finset X)) (!isTurnA) B A :=
  turnMakerWinsFrom_transversalDual_iff_aux p q ℱ _ isTurnA A B rfl hDisj

/-- **Transversal-dual switching theorem** (initial empty board): Maker wins the `(p, q)`-biased
game on `ℱ.transversalDual` starting on `isTurnA` if and only if Breaker wins the `(q, p)`-biased
game on `ℱ` starting on `!isTurnA`. -/
theorem turnMakerWins_transversalDual_iff (p q : ℕ) (ℱ : Finset (Finset X))
    (isTurnA : Bool) :
    TurnMakerWins p q (ℱ.transversalDual : Set (Finset X)) isTurnA ↔
      TurnBreakerWins q p (ℱ : Set (Finset X)) (!isTurnA) := by
  rw [turnMakerWins_def, turnBreakerWins_def]
  exact turnMakerWinsFrom_transversalDual_iff p q ℱ isTurnA (Finset.disjoint_empty_left ∅)

end TransversalDual

/-! ### Local-Degree and Small-Hyperedge Breaker Strategies -/

section LocalDegree
variable [DecidableEq X]

private lemma turnBreakerWinsFrom_one_of_two_le_card_aux {q : ℕ} (hq : 1 ≤ q)
    {ℱ : Finset (Finset X)} :
    ∀ n : ℕ, ∀ M B : Finset X, (Finset.univ \ (M ∪ B)).card = n → Disjoint M B →
      (∀ e ∈ ℱ, (e ∩ M).Nonempty → (e ∩ B).Nonempty) →
      (∀ e ∈ ℱ, Disjoint e B → 2 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card) →
      (∀ v ∈ Finset.univ \ (M ∪ B), (ℱ.filter fun e ↦ Disjoint e B ∧ v ∈ e).card ≤ q) →
      TurnBreakerWinsFrom 1 q (ℱ : Set (Finset X)) true M B ∧
        TurnBreakerWinsFrom 1 q (ℱ : Set (Finset X)) false M B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M B hCard hDisj hHit hTwo hDeg
    by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
    · refine ⟨TurnBreakerWinsFrom.terminal hEmpty fun e he heM ↦ ?_,
        TurnBreakerWinsFrom.terminal hEmpty fun e he heM ↦ ?_⟩ <;>
      · by_cases heB : Disjoint e B
        · have hLe := hTwo e (Finset.mem_coe.mp he) heB
          rw [hEmpty, Finset.inter_empty, Finset.card_empty] at hLe; omega
        · obtain ⟨x, hxE, hxB⟩ := Finset.not_disjoint_iff.mp heB
          exact Finset.disjoint_left.mp hDisj (heM hxE) hxB
    · have hNe : (Finset.univ \ (M ∪ B)).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp hEmpty
      have hqPos : 0 < q := by omega
      have hTwoAdd : ∀ Q : Finset X, ∀ e ∈ ℱ,
          Disjoint e (B ∪ Q) → 2 ≤ (e ∩ (Finset.univ \ (M ∪ (B ∪ Q)))).card := by
        intro Q e heℱ heBQ
        rw [Finset.disjoint_union_right] at heBQ
        rw [inter_sdiff_union_right_eq heBQ.2]; exact hTwo e heℱ heBQ.1
      have hDegAdd : ∀ Q : Finset X, ∀ u ∈ Finset.univ \ (M ∪ (B ∪ Q)),
          (ℱ.filter fun e ↦ Disjoint e (B ∪ Q) ∧ u ∈ e).card ≤ q := fun Q u hu ↦
        (Finset.card_le_card fun e he ↦ by
          obtain ⟨heℱ, heBQ, hue⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨heℱ, heBQ.mono_right Finset.subset_union_left, hue⟩).trans
          (hDeg u (mem_sdiff_of_mem_sdiff_union_right hu))
      have hTrue : TurnBreakerWinsFrom 1 q (ℱ : Set (Finset X)) true M B := by
        refine TurnBreakerWinsFrom.makerStep one_pos hqPos hNe fun Q₁ hQ₁Sub hQ₁Card ↦ ?_
        rw [Nat.min_eq_left hNe.card_pos] at hQ₁Card
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hQ₁Card
        have hvU : v ∈ Finset.univ \ (M ∪ B) := hQ₁Sub (Finset.mem_singleton_self v)
        have hDisj' : Disjoint (M ∪ {v}) B := disjoint_union_left_of_subset_sdiff hDisj hQ₁Sub
        by_cases hEmpty' : Finset.univ \ ((M ∪ {v}) ∪ B) = ∅
        · refine TurnBreakerWinsFrom.terminal hEmpty' fun e he heM ↦ ?_
          have hNotDisj : ¬ Disjoint e B := fun heB ↦ by
            have hCard1 := card_inter_sdiff_insert_left v (hTwo e (Finset.mem_coe.mp he) heB)
            rw [hEmpty', Finset.inter_empty, Finset.card_empty] at hCard1; omega
          obtain ⟨x, hxE, hxB⟩ := Finset.not_disjoint_iff.mp hNotDisj
          exact Finset.disjoint_left.mp hDisj' (heM hxE) hxB
        · have hNe' : (Finset.univ \ ((M ∪ {v}) ∪ B)).Nonempty :=
            Finset.ne_empty_iff_nonempty.mp hEmpty'
          let U' := Finset.univ \ ((M ∪ {v}) ∪ B)
          let ℱv := ℱ.filter fun e ↦ Disjoint e B ∧ v ∈ e
          have hWitness : ∀ e ∈ ℱv, (e ∩ U').Nonempty := fun e he ↦ by
            obtain ⟨heℱ, heB, _⟩ := Finset.mem_filter.mp he
            exact Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
              (card_inter_sdiff_insert_left v (hTwo e heℱ heB)))
          let pick : Finset X → X := fun e ↦ if h : (e ∩ U').Nonempty then h.choose else v
          let W : Finset X := ℱv.image pick
          have hPickMem : ∀ e ∈ ℱv, pick e ∈ e ∩ U' := fun e he ↦ by
            have heNe := hWitness e he; simp only [pick, heNe, ↓reduceDIte]; exact heNe.choose_spec
          have hWSubU' : W ⊆ U' := fun y hy ↦ by
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
            exact (Finset.mem_inter.mp (hPickMem e he)).2
          obtain ⟨Q₂, hWQ₂, hQ₂Sub, hQ₂Card⟩ := exists_subset_card_eq_of_subset hWSubU'
            (le_min (Finset.card_image_le.trans (hDeg v hvU)) (Finset.card_le_card hWSubU'))
            (Nat.min_le_right q U'.card)
          have hLt : (Finset.univ \ ((M ∪ {v}) ∪ (B ∪ Q₂))).card < n := by
            rw [← hCard]
            exact (card_sdiff_union_right_lt hQ₂Sub
              (nonempty_of_card_eq_min hqPos hNe' hQ₂Card)).trans
              (card_sdiff_union_left_lt hQ₁Sub (Finset.singleton_nonempty v))
          have hHit'' : ∀ e ∈ ℱ, (e ∩ (M ∪ {v})).Nonempty → (e ∩ (B ∪ Q₂)).Nonempty := by
            intro e heℱ ⟨x, hx⟩
            rw [Finset.mem_inter, Finset.mem_union] at hx
            rcases hx.2 with hxM | hxv
            · exact (hHit e heℱ ⟨x, Finset.mem_inter.mpr ⟨hx.1, hxM⟩⟩).mono
                (Finset.inter_subset_inter Finset.Subset.rfl Finset.subset_union_left)
            · rw [Finset.mem_singleton] at hxv; subst hxv
              by_cases heB : Disjoint e B
              · have heℱv : e ∈ ℱv := Finset.mem_filter.mpr ⟨heℱ, heB, hx.1⟩
                exact ⟨pick e, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hPickMem e heℱv)).1,
                  Finset.mem_union_right B (hWQ₂ (Finset.mem_image_of_mem pick heℱv))⟩⟩
              · obtain ⟨y, hyE, hyB⟩ := Finset.not_disjoint_iff.mp heB
                exact ⟨y, Finset.mem_inter.mpr ⟨hyE, Finset.mem_union_left Q₂ hyB⟩⟩
          have hTwo'' : ∀ e ∈ ℱ, Disjoint e (B ∪ Q₂) →
              2 ≤ (e ∩ (Finset.univ \ ((M ∪ {v}) ∪ (B ∪ Q₂)))).card := by
            intro e heℱ heBQ₂
            rw [Finset.disjoint_union_right] at heBQ₂
            have hvNotE : v ∉ e := fun hve ↦
              Finset.disjoint_left.mp heBQ₂.2
                (Finset.mem_inter.mp (hPickMem e (Finset.mem_filter.mpr ⟨heℱ, heBQ₂.1, hve⟩))).1
                (hWQ₂ (Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨heℱ, heBQ₂.1, hve⟩)))
            have hInterEq : e ∩ (Finset.univ \ ((M ∪ {v}) ∪ (B ∪ Q₂))) =
                e ∩ (Finset.univ \ (M ∪ B)) := by
              have hEq := inter_sdiff_union_right_eq (M := M) (B := B)
                (Finset.disjoint_union_right.mpr
                  ⟨Finset.disjoint_singleton_right.mpr hvNotE, heBQ₂.2⟩)
              convert hEq using 2; ext x
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
            rw [hInterEq]; exact hTwo e heℱ heBQ₂.1
          have hDeg'' : ∀ u ∈ Finset.univ \ ((M ∪ {v}) ∪ (B ∪ Q₂)),
              (ℱ.filter fun e ↦ Disjoint e (B ∪ Q₂) ∧ u ∈ e).card ≤ q := fun u hu ↦
            hDegAdd Q₂ u (by
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hu ⊢
              tauto)
          exact TurnBreakerWinsFrom.breakerStep one_pos hqPos hNe' hQ₂Sub hQ₂Card
            (ih _ hLt (M ∪ {v}) (B ∪ Q₂) rfl
              (disjoint_union_right_of_subset_sdiff hDisj' hQ₂Sub) hHit'' hTwo'' hDeg'').1
      have hFalse : TurnBreakerWinsFrom 1 q (ℱ : Set (Finset X)) false M B := by
        obtain ⟨Q, hQSub, hQCard⟩ :=
          Finset.exists_subset_card_eq (Nat.min_le_right q (Finset.univ \ (M ∪ B)).card)
        have hLt : (Finset.univ \ (M ∪ (B ∪ Q))).card < n := by
          rw [← hCard]
          exact card_sdiff_union_right_lt hQSub (nonempty_of_card_eq_min hqPos hNe hQCard)
        exact TurnBreakerWinsFrom.breakerStep one_pos hqPos hNe hQSub hQCard
          (ih _ hLt M (B ∪ Q) rfl (disjoint_union_right_of_subset_sdiff hDisj hQSub)
            (fun e he hx ↦ (hHit e he hx).mono
              (Finset.inter_subset_inter Finset.Subset.rfl Finset.subset_union_left))
            (hTwoAdd Q) (hDegAdd Q)).1
      exact ⟨hTrue, hFalse⟩

/-- **Local-degree Breaker strategy** (from an arbitrary position): if `1 ≤ q`, `M` and `B` are
disjoint, every hyperedge met by `M` is already blocked by `B`, every unblocked hyperedge retains
at least `2` unclaimed elements, and every unclaimed vertex lies in at most `q` unblocked
hyperedges, then Breaker wins the `(1, q)`-biased game from `(isMakerTurn, M, B)`. -/
theorem turnBreakerWinsFrom_one_of_two_le_card {q : ℕ} (hq : 1 ≤ q)
    {ℱ : Finset (Finset X)} {isMakerTurn : Bool} {M B : Finset X} (hDisj : Disjoint M B)
    (hHit : ∀ e ∈ ℱ, (e ∩ M).Nonempty → (e ∩ B).Nonempty)
    (hCard : ∀ e ∈ ℱ, Disjoint e B → 2 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card)
    (hDeg : ∀ v ∈ Finset.univ \ (M ∪ B), (ℱ.filter fun e ↦ Disjoint e B ∧ v ∈ e).card ≤ q) :
    TurnBreakerWinsFrom 1 q (ℱ : Set (Finset X)) isMakerTurn M B := by
  have hPair := turnBreakerWinsFrom_one_of_two_le_card_aux hq _ M B rfl hDisj hHit hCard hDeg
  cases isMakerTurn <;> [exact hPair.2; exact hPair.1]

/-- **Local-degree Breaker strategy** (empty initial board): if `1 ≤ q`, every hyperedge of `ℱ`
has size at least `2`, and every vertex lies in at most `q` hyperedges of `ℱ`, then Breaker wins
the `(1, q)`-biased game regardless of who moves first. -/
theorem turnBreakerWins_one_of_two_le_card {q : ℕ} (hq : 1 ≤ q)
    {ℱ : Finset (Finset X)} (hCard : ∀ e ∈ ℱ, 2 ≤ e.card)
    (hDeg : ∀ v : X, (ℱ.filter (v ∈ ·)).card ≤ q) (isMakerStart : Bool) :
    TurnBreakerWins 1 q (ℱ : Set (Finset X)) isMakerStart := by
  rw [turnBreakerWins_def]
  refine turnBreakerWinsFrom_one_of_two_le_card hq (Finset.disjoint_empty_left ∅)
    (fun e _ hM ↦ by simp at hM) (fun e he _ ↦ by simpa using hCard e he)
    (fun v _ ↦ by simpa using hDeg v)

private lemma turnBreakerWinsFrom_one_one_of_subset_singleton {ℱ : Finset (Finset X)}
    {M B e : Finset X}
    (hDisj : Disjoint M B) (hSub : ℱ.filter (Disjoint · B) ⊆ {e})
    (hCard : 2 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card) :
    TurnBreakerWinsFrom 1 1 (ℱ : Set (Finset X)) true M B ∧
      TurnBreakerWinsFrom 1 1 (ℱ : Set (Finset X)) false M B := by
  have hHitNext : ∀ v : X, v ∈ e → ∀ f ∈ (ℱ : Set (Finset X)), ((B ∪ {v}) ∩ f).Nonempty := by
    intro v hve f hf
    by_cases hfDisj : Disjoint f B
    · have hfe : f = e := Finset.mem_singleton.mp
        (hSub (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hf, hfDisj⟩))
      subst hfe
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union_right B (Finset.mem_singleton_self v), hve⟩⟩
    · obtain ⟨w, hwf, hwB⟩ := Finset.not_disjoint_iff.mp hfDisj
      exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_union_left {v} hwB, hwf⟩⟩
  have hNe : (Finset.univ \ (M ∪ B)).Nonempty := by
    rw [← Finset.card_pos]
    have hLe := Finset.card_le_card (Finset.inter_subset_right : e ∩ (Finset.univ \ (M ∪ B)) ⊆ _)
    omega
  refine ⟨?_, ?_⟩
  · refine TurnBreakerWinsFrom.makerStep one_pos one_pos hNe fun Q hQSub hQCard ↦ ?_
    rw [Nat.min_eq_left hNe.card_pos] at hQCard
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hQCard
    let U' := Finset.univ \ ((M ∪ {m}) ∪ B)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (card_inter_sdiff_insert_left m hCard))
    rw [Finset.mem_inter] at hv
    have hNe' : U'.Nonempty := ⟨v, hv.2⟩
    have hvSub : ({v} : Finset X) ⊆ U' := Finset.singleton_subset_iff.mpr hv.2
    refine TurnBreakerWinsFrom.breakerStep one_pos one_pos hNe' hvSub
      (by rw [Finset.card_singleton, Nat.min_eq_left hNe'.card_pos]) ?_
    exact TurnBreakerWinsFrom.of_hitting one_pos one_pos
      (disjoint_union_right_of_subset_sdiff
        (disjoint_union_left_of_subset_sdiff hDisj hQSub) hvSub) (hHitNext v hv.1)
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (e ∩ (Finset.univ \ (M ∪ B))).card)
    rw [Finset.mem_inter] at hv
    have hvSub : ({v} : Finset X) ⊆ Finset.univ \ (M ∪ B) :=
      Finset.singleton_subset_iff.mpr hv.2
    refine TurnBreakerWinsFrom.breakerStep one_pos one_pos hNe hvSub
      (by rw [Finset.card_singleton, Nat.min_eq_left hNe.card_pos]) ?_
    exact TurnBreakerWinsFrom.of_hitting one_pos one_pos
      (disjoint_union_right_of_subset_sdiff hDisj hvSub) (hHitNext v hv.1)

/-- **Small-hyperedge `(1, 1)` Breaker strategy**: if `M` and `B` are disjoint, every hyperedge met
by `M` is blocked by `B`, and the unblocked family `H := ℱ.filter (Disjoint · B)` either has at
most one member (with at least `2` unclaimed vertices) or is contained in `{e₁, e₂}` where `e₁` has
at least `2` unclaimed vertices and `e₂` has at least `3` unclaimed vertices, then Breaker wins the
`(1, 1)`-biased game from `(isMakerTurn, M, B)`. -/
theorem turnBreakerWinsFrom_one_one_of_card_le_two {ℱ : Finset (Finset X)}
    {isMakerTurn : Bool} {M B : Finset X} (hDisj : Disjoint M B)
    (hHit : ∀ e ∈ ℱ, (e ∩ M).Nonempty → (e ∩ B).Nonempty)
    (hSmall : ((ℱ.filter (Disjoint · B)).card ≤ 1 ∧
        ∀ e ∈ ℱ.filter (Disjoint · B), 2 ≤ (e ∩ (Finset.univ \ (M ∪ B))).card) ∨
      ∃ e₁ e₂, ℱ.filter (Disjoint · B) ⊆ {e₁, e₂} ∧
        2 ≤ (e₁ ∩ (Finset.univ \ (M ∪ B))).card ∧
        3 ≤ (e₂ ∩ (Finset.univ \ (M ∪ B))).card) :
    TurnBreakerWinsFrom 1 1 (ℱ : Set (Finset X)) isMakerTurn M B := by
  rcases hSmall with ⟨hCard1, hTwo⟩ | ⟨e₁, e₂, hSub, h1, h2⟩
  · refine turnBreakerWinsFrom_one_of_two_le_card le_rfl hDisj hHit
      (fun e he heB ↦ hTwo e (Finset.mem_filter.mpr ⟨he, heB⟩)) fun v _ ↦ ?_
    exact (Finset.card_le_card fun e he ↦ by
      obtain ⟨heℱ, heB, _⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heℱ, heB⟩).trans hCard1
  · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := by
      rw [← Finset.card_pos]
      have hLe := Finset.card_le_card (Finset.inter_subset_right : e₁ ∩ (Finset.univ \ (M ∪ B)) ⊆ _)
      omega
    have hFilterAfter : ∀ v ∈ e₁, ℱ.filter (Disjoint · (B ∪ {v})) ⊆ {e₂} := by
      intro v hve₁ f hf
      obtain ⟨hfℱ, hfBv⟩ := Finset.mem_filter.mp hf
      rw [Finset.disjoint_union_right] at hfBv
      rcases Finset.mem_insert.mp (hSub (Finset.mem_filter.mpr ⟨hfℱ, hfBv.1⟩)) with rfl | hf2
      · exact absurd (Finset.mem_singleton_self v) (Finset.disjoint_left.mp hfBv.2 hve₁)
      · exact hf2
    cases isMakerTurn
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (e₁ ∩ (Finset.univ \ (M ∪ B))).card)
      rw [Finset.mem_inter] at hv
      have hvSub : ({v} : Finset X) ⊆ Finset.univ \ (M ∪ B) :=
        Finset.singleton_subset_iff.mpr hv.2
      refine TurnBreakerWinsFrom.breakerStep one_pos one_pos hNe hvSub
        (by rw [Finset.card_singleton, Nat.min_eq_left hNe.card_pos]) ?_
      exact (turnBreakerWinsFrom_one_one_of_subset_singleton
        (disjoint_union_right_of_subset_sdiff hDisj hvSub) (hFilterAfter v hv.1)
        (card_inter_sdiff_insert_right v h2)).1
    · refine TurnBreakerWinsFrom.makerStep one_pos one_pos hNe fun Q hQSub hQCard ↦ ?_
      rw [Nat.min_eq_left hNe.card_pos] at hQCard
      obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hQCard
      let U' := Finset.univ \ ((M ∪ {m}) ∪ B)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (card_inter_sdiff_insert_left m h1))
      rw [Finset.mem_inter] at hv
      have hNe' : U'.Nonempty := ⟨v, hv.2⟩
      have hvSub : ({v} : Finset X) ⊆ U' := Finset.singleton_subset_iff.mpr hv.2
      refine TurnBreakerWinsFrom.breakerStep one_pos one_pos hNe' hvSub
        (by rw [Finset.card_singleton, Nat.min_eq_left hNe'.card_pos]) ?_
      have hDisj' := disjoint_union_right_of_subset_sdiff
        (disjoint_union_left_of_subset_sdiff hDisj hQSub) hvSub
      by_cases hve₂ : v ∈ e₂
      · refine TurnBreakerWinsFrom.of_hitting one_pos one_pos hDisj' fun f hf ↦ ?_
        by_cases hfB : Disjoint f B
        · rcases Finset.mem_insert.mp
            (hSub (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hf, hfB⟩)) with rfl | hf2
          · exact ⟨v, Finset.mem_inter.mpr
              ⟨Finset.mem_union_right B (Finset.mem_singleton_self v), hv.1⟩⟩
          · rw [Finset.mem_singleton.mp hf2]
            exact ⟨v, Finset.mem_inter.mpr
              ⟨Finset.mem_union_right B (Finset.mem_singleton_self v), hve₂⟩⟩
        · obtain ⟨w, hwf, hwB⟩ := Finset.not_disjoint_iff.mp hfB
          exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_union_left {v} hwB, hwf⟩⟩
      · have he₂Card'' : 2 ≤ (e₂ ∩ (Finset.univ \ ((M ∪ {m}) ∪ (B ∪ {v})))).card := by
          rw [inter_sdiff_union_right_eq (Finset.disjoint_singleton_right.mpr hve₂)]
          exact card_inter_sdiff_insert_left m h2
        exact (turnBreakerWinsFrom_one_one_of_subset_singleton hDisj' (hFilterAfter v hv.1)
          he₂Card'').1

end LocalDegree


end GameSemantics

/-! ### Non-Vacuity and Separation Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Positive non-vacuity witness for `Combinatorics.TurnMakerWins` on `Fin 2`. -/
lemma exists_turnMakerWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), TurnMakerWins 1 1 ℱ true := by
  refine ⟨{({0} : Finset (Fin 2))}, ?_⟩
  rw [turnMakerWins_def]
  refine TurnMakerWinsFrom.makerStep one_pos one_pos (by simp) (Q := {0}) (by simp) (by decide) ?_
  exact TurnMakerWinsFrom.of_mem one_pos one_pos (Set.mem_singleton _) (by simp)

/-- Negative separation witness for `Combinatorics.TurnMakerWins` on `Fin 2`. -/
lemma exists_not_turnMakerWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), ¬ TurnMakerWins 1 1 ℱ true := by
  let ℱ : Finset (Finset (Fin 2)) := {Finset.univ}
  refine ⟨(ℱ : Set (Finset (Fin 2))), ?_⟩
  have hB : TurnBreakerWins 1 1 (ℱ : Set (Finset (Fin 2))) true :=
    turnBreakerWins_one_of_two_le_card le_rfl
      (fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide)
      (fun v ↦ (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [ℱ])) true
  exact (turnBreakerWins_iff_not_makerWins one_pos one_pos _ true).mp hB

/-- Positive non-vacuity witness for `Combinatorics.TurnBreakerWins` on `Fin 2`. -/
lemma exists_turnBreakerWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), TurnBreakerWins 1 1 ℱ true := by
  obtain ⟨ℱ, hNot⟩ := exists_not_turnMakerWins_fin_two
  exact ⟨ℱ, (turnBreakerWins_iff_not_makerWins one_pos one_pos ℱ true).mpr hNot⟩

/-- Negative separation witness for `Combinatorics.TurnBreakerWins` on `Fin 2`. -/
lemma exists_not_turnBreakerWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), ¬ TurnBreakerWins 1 1 ℱ true := by
  obtain ⟨ℱ, hM⟩ := exists_turnMakerWins_fin_two
  exact ⟨ℱ, (turnMakerWins_iff_not_breakerWins one_pos one_pos ℱ true).mp hM⟩


end Witnesses

end Combinatorics
