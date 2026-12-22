module

public import PaperLib.Combinatorics.PositionalGame.TurnBiasedGame

/-!
# Breaker Threshold Biases for Turn-Parameterized Maker–Breaker Games

Extended (`ℕ∞`) and natural-number (`ℕ`) Breaker threshold biases for `(p, q)`-biased
Maker–Breaker positional games with explicit starting-player parameter `isMakerStart : Bool`,
together with first-player advantage, local-degree upper bounds, and separating examples on
`Fin 3`.

## Main declarations

- `Combinatorics.turnBreakerThresholdENat`, `Combinatorics.turnBreakerThreshold`,
  `Combinatorics.turnBreakerThresholdENat_def`, `Combinatorics.turnBreakerThreshold_def`,
  `Combinatorics.turnBreakerWins_one_card_false`,
  `Combinatorics.turnBreakerWins_iff_le_breakerThreshold`,
  `Combinatorics.turnBreakerThresholdENat_false_le_true`,
  `Combinatorics.turnBreakerThreshold_false_le_true`,
  `Combinatorics.turnBreakerThreshold_le_of_two_le_card`,
  `Combinatorics.turnBreakerThresholdENat_eq_natCast_of_exists`
- `Combinatorics.turnBreakerThreshold_sperner_pair_fin_three_false`,
  `Combinatorics.turnBreakerThreshold_sperner_pair_fin_three_true`

## References

* Csilla Bujtás, Pakanun Dokyeesun, Sandi Klav zar, *Thresholds for the monochromatic clique
  transversal game*, arXiv:2207.03203 (2022) (source licensed under CC BY 4.0).
-/

noncomputable section

namespace Combinatorics

section Threshold

variable {X : Type*} [Fintype X]

/-! ### Breaker Threshold Bias -/

/-- Extended Breaker threshold bias: the infimum in `ℕ∞` of all positive integer biases `q ≥ 1`
for which Breaker wins the `(p, q)`-biased game on `ℱ` starting from `isMakerStart`. -/
@[expose] public def turnBreakerThresholdENat (p : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : ℕ∞ :=
  sInf (Nat.cast '' {q : ℕ | 1 ≤ q ∧ TurnBreakerWins p q ℱ isMakerStart})

/-- Definitional unfolding of `Combinatorics.turnBreakerThresholdENat`. -/
public lemma turnBreakerThresholdENat_def (p : ℕ) (ℱ : Set (Finset X)) (isMakerStart : Bool) :
    turnBreakerThresholdENat p ℱ isMakerStart =
      sInf (Nat.cast '' {q : ℕ | 1 ≤ q ∧ TurnBreakerWins p q ℱ isMakerStart}) := rfl

/-- Natural-number Breaker threshold bias: the minimum positive integer bias `q ≥ 1` for which
Breaker wins the `(p, q)`-biased game on `ℱ` starting from `isMakerStart` (`0` if none exists). -/
@[expose] public def turnBreakerThreshold (p : ℕ) (ℱ : Set (Finset X))
    (isMakerStart : Bool) : ℕ :=
  sInf {q : ℕ | 1 ≤ q ∧ TurnBreakerWins p q ℱ isMakerStart}

/-- Definitional unfolding of `Combinatorics.turnBreakerThreshold`. -/
public lemma turnBreakerThreshold_def (p : ℕ) (ℱ : Set (Finset X)) (isMakerStart : Bool) :
    turnBreakerThreshold p ℱ isMakerStart =
      sInf {q : ℕ | 1 ≤ q ∧ TurnBreakerWins p q ℱ isMakerStart} := rfl

private lemma turnBreakerWins_of_isEmpty [IsEmpty X] (p q : ℕ) {ℱ : Set (Finset X)}
    (hEmpty : ∅ ∉ ℱ) (isMakerStart : Bool) : TurnBreakerWins p q ℱ isMakerStart := by
  classical
  rw [turnBreakerWins_def]
  refine TurnBreakerWinsFrom.terminal (by simp) fun S hS hSub ↦ ?_
  rw [Finset.subset_empty.mp hSub] at hS; exact hEmpty hS

/-- When every winning set is nonempty and `1 ≤ p`, Breaker wins as first player at bias
`q = max 1 |X|`. -/
public theorem turnBreakerWins_one_card_false {p : ℕ} (hp : 1 ≤ p) {ℱ : Set (Finset X)}
    (hNe : ∀ S ∈ ℱ, S.Nonempty) : TurnBreakerWins p (max 1 (Fintype.card X)) ℱ false := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact turnBreakerWins_of_isEmpty p _ (fun h ↦ (hNe ∅ h).ne_empty rfl) false
  · classical
    rw [turnBreakerWins_def]
    have hUnivNe : (Finset.univ \ ((∅ : Finset X) ∪ ∅)).Nonempty := by simp
    have hCardEq : (Finset.univ : Finset X).card =
        min (max 1 (Fintype.card X)) (Finset.univ \ ((∅ : Finset X) ∪ ∅)).card := by
      have hPos : 1 ≤ Fintype.card X := Fintype.card_pos; simp [max_eq_right hPos]
    refine TurnBreakerWinsFrom.breakerStep hp (by omega) hUnivNe (by simp) hCardEq ?_
    exact TurnBreakerWinsFrom.terminal (by simp) fun S hS hSub ↦
      (hNe S hS).ne_empty (Finset.subset_empty.mp hSub)

/-- When a finite threshold exists (`∃ q₀ ≥ 1, TurnBreakerWins p q₀ ℱ isMakerStart`) and `0 < p`,
for every `q ≥ 1`, Breaker wins at bias `(p, q)` iff `turnBreakerThreshold p ℱ isMakerStart ≤ q`. -/
public theorem turnBreakerWins_iff_le_breakerThreshold {p q : ℕ} (hp : 0 < p) (hq : 1 ≤ q)
    {ℱ : Set (Finset X)} {isMakerStart : Bool}
    (hEx : ∃ q₀ : ℕ, 1 ≤ q₀ ∧ TurnBreakerWins p q₀ ℱ isMakerStart) :
    TurnBreakerWins p q ℱ isMakerStart ↔ turnBreakerThreshold p ℱ isMakerStart ≤ q := by
  refine ⟨fun hW ↦ Nat.sInf_le ⟨hq, hW⟩, fun hLe ↦ ?_⟩
  have hMem := Nat.sInf_mem
    (s := {q₀ : ℕ | 1 ≤ q₀ ∧ TurnBreakerWins p q₀ ℱ isMakerStart}) hEx
  exact hMem.2.mono_bias hp hMem.1 le_rfl hLe

/-- Starting first (`false`) never requires a larger extended threshold bias for Breaker than
starting second (`true`). -/
public theorem turnBreakerThresholdENat_false_le_true (p : ℕ) (ℱ : Set (Finset X)) :
    turnBreakerThresholdENat p ℱ false ≤ turnBreakerThresholdENat p ℱ true := by
  rw [turnBreakerThresholdENat_def, turnBreakerThresholdENat_def]
  exact sInf_le_sInf (Set.image_mono fun q hq ↦ ⟨hq.1, hq.2.asFirst_of_asSecond⟩)

/-- Whenever Breaker has a finite winning bias starting second (`true`), Breaker's first-player
threshold is at most the second-player threshold. -/
public theorem turnBreakerThreshold_false_le_true {p : ℕ} {ℱ : Set (Finset X)}
    (hEx : ∃ q : ℕ, 1 ≤ q ∧ TurnBreakerWins p q ℱ true) :
    turnBreakerThreshold p ℱ false ≤ turnBreakerThreshold p ℱ true := by
  have hMem := Nat.sInf_mem (s := {q : ℕ | 1 ≤ q ∧ TurnBreakerWins p q ℱ true}) hEx
  exact Nat.sInf_le ⟨hMem.1, hMem.2.asFirst_of_asSecond⟩

/-- Local-degree upper bound on Breaker's threshold bias at `p = 1`: if `1 ≤ q`, every hyperedge
of `ℱ` has size at least `2`, and every vertex has degree at most `q` in `ℱ`, then
`turnBreakerThreshold 1 ℱ isMakerStart ≤ q`. -/
public theorem turnBreakerThreshold_le_of_two_le_card [DecidableEq X] {q : ℕ} (hq : 1 ≤ q)
    {ℱ : Finset (Finset X)} (hCard : ∀ e ∈ ℱ, 2 ≤ e.card)
    (hDeg : ∀ v : X, (ℱ.filter (v ∈ ·)).card ≤ q) (isMakerStart : Bool) :
    turnBreakerThreshold 1 (ℱ : Set (Finset X)) isMakerStart ≤ q :=
  Nat.sInf_le ⟨hq, turnBreakerWins_one_of_two_le_card hq hCard hDeg isMakerStart⟩

/-- Whenever a finite winning bias `q ≥ 1` exists for Breaker, the extended threshold
`turnBreakerThresholdENat` equals the natural-number cast of `turnBreakerThreshold`. -/
theorem turnBreakerThresholdENat_eq_natCast_of_exists {p : ℕ} {ℱ : Set (Finset X)}
    {isMakerStart : Bool} (hEx : ∃ q : ℕ, 1 ≤ q ∧ TurnBreakerWins p q ℱ isMakerStart) :
    turnBreakerThresholdENat p ℱ isMakerStart = (turnBreakerThreshold p ℱ isMakerStart : ℕ∞) := by
  rw [turnBreakerThresholdENat_def, turnBreakerThreshold_def,
    ENat.natCast_sInf (s := {q : ℕ | 1 ≤ q ∧ TurnBreakerWins p q ℱ isMakerStart}) hEx, sInf_image]


/-! ### Separating Threshold Witnesses on `Fin 3` -/

private lemma turnBreakerWins_sperner_pair_fin_three_false :
    TurnBreakerWins 1 1 (({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3)))
      false := by
  rw [turnBreakerWins_def]
  refine TurnBreakerWinsFrom.breakerStep one_pos one_pos (by simp)
    (Q := {1}) (by simp) (by decide) ?_
  refine TurnBreakerWinsFrom.of_hitting one_pos one_pos (Finset.disjoint_empty_left _) fun S hS ↦ ?_
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl <;> exact ⟨1, by simp⟩

private lemma turnMakerWins_sperner_pair_fin_three_true :
    TurnMakerWins 1 1 (({{0, 1}, {1,
      2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) true := by
  rw [turnMakerWins_def]
  refine TurnMakerWinsFrom.makerStep one_pos one_pos (by simp) (Q := {1}) (by simp) (by decide) ?_
  refine TurnMakerWinsFrom.breakerStep one_pos one_pos (by decide) fun Q hQSub hQCard ↦ ?_
  have hMin : min 1 (Finset.univ \ ((∅ ∪ {(1 : Fin 3)}) ∪ ∅)).card = 1 := by decide
  rw [hMin] at hQCard
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hQCard
  have hqMem := Finset.mem_sdiff.mp (hQSub (Finset.mem_singleton_self q))
  have hqNe1 : q ≠ 1 := by intro hEq; subst hEq; simp at hqMem
  fin_cases q
  · refine TurnMakerWinsFrom.makerStep one_pos one_pos (by decide)
      (Q := {2}) (by decide) (by decide) ?_
    exact TurnMakerWinsFrom.of_mem (S := {1, 2}) one_pos one_pos
      (Finset.mem_coe.mpr (by simp)) (by decide)
  · exact absurd rfl hqNe1
  · refine TurnMakerWinsFrom.makerStep one_pos one_pos (by decide)
      (Q := {0}) (by decide) (by decide) ?_
    exact TurnMakerWinsFrom.of_mem (S := {0, 1}) one_pos one_pos
      (Finset.mem_coe.mpr (by simp)) (by decide)

/-- Exact first-player Breaker threshold on the Sperner pair `{{0, 1}, {1, 2}}` over `Fin 3`. -/
theorem turnBreakerThreshold_sperner_pair_fin_three_false :
    turnBreakerThreshold 1
      (({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) false = 1 := by
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  change turnBreakerThreshold 1 (ℱ : Set (Finset (Fin 3))) false = 1
  refine le_antisymm (Nat.sInf_le ⟨le_rfl, turnBreakerWins_sperner_pair_fin_three_false⟩) ?_
  have hEx : ∃ q : ℕ, 1 ≤ q ∧ TurnBreakerWins 1 q (ℱ : Set (Finset (Fin 3))) false :=
    ⟨1, le_rfl, turnBreakerWins_sperner_pair_fin_three_false⟩
  exact (Nat.sInf_mem (s := {q : ℕ | 1 ≤ q ∧ TurnBreakerWins 1 q (ℱ : Set (Finset (Fin 3))) false})
    hEx).1

/-- Exact second-player Breaker threshold on the Sperner pair `{{0, 1}, {1, 2}}` over `Fin 3`,
separating first-player (`1`) and second-player (`2`) thresholds. -/
theorem turnBreakerThreshold_sperner_pair_fin_three_true :
    turnBreakerThreshold 1
      (({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) true = 2 := by
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  change turnBreakerThreshold 1 (ℱ : Set (Finset (Fin 3))) true = 2
  have hWin2 : TurnBreakerWins 1 2 (ℱ : Set (Finset (Fin 3))) true :=
    turnBreakerWins_one_of_two_le_card (by omega) (fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he2
      · decide
      · rw [Finset.mem_singleton.mp he2]; decide) (fun v ↦
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by decide)) true
  have hEx : ∃ q : ℕ, 1 ≤ q ∧ TurnBreakerWins 1 q (ℱ : Set (Finset (Fin 3))) true :=
    ⟨2, by omega, hWin2⟩
  have hLe : turnBreakerThreshold 1 (ℱ : Set (Finset (Fin 3))) true ≤ 2 :=
    Nat.sInf_le ⟨by omega, hWin2⟩
  have hNot1 : ¬ TurnBreakerWins 1 1 (ℱ : Set (Finset (Fin 3))) true :=
    (turnMakerWins_iff_not_breakerWins one_pos one_pos _ true).mp
      turnMakerWins_sperner_pair_fin_three_true
  have hMem : 1 ≤ turnBreakerThreshold 1 (ℱ : Set (Finset (Fin 3))) true ∧
      TurnBreakerWins 1 (turnBreakerThreshold 1 (ℱ : Set (Finset (Fin 3))) true)
        (ℱ : Set (Finset (Fin 3))) true :=
    Nat.sInf_mem
      (s := {q : ℕ | 1 ≤ q ∧ TurnBreakerWins 1 q (ℱ : Set (Finset (Fin 3))) true}) hEx
  have hNe1 : turnBreakerThreshold 1 (ℱ : Set (Finset (Fin 3))) true ≠ 1 := fun hEq ↦ by
    have hW2 := hMem.2
    rw [hEq] at hW2
    exact hNot1 hW2
  omega

end Threshold

end Combinatorics
