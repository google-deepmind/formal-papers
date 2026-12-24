module

public import PaperLib.Computability.Automata.ParityGame.Attractor

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-!
# Zielonka's Recursive Algorithm, Positional Determinacy, and Complexity of Parity Games

This module formalizes Zielonka's recursive winning-region algorithm on finite parity games,
establishing unconditional uniform positional determinacy, computable winning-region partitions,
decidability of `ParityGame.EveWinsFrom` and `ParityGame.AdamWinsFrom`, and an explicit
`(|S| + 1) ^ (k + 2)` recursive step-count bound on `k` distinct priorities.

## Main declarations

* `ParityGame.zielonka_all_win_step`:
  Zielonka's first-branch gluing step when the opponent's recursive winning region is empty.
* `ParityGame.finAttrStep`, `ParityGame.finAttrLayer`, `ParityGame.finAttrIter`,
  `ParityGame.coe_finAttrIter_eq_attractor`:
  computable finite-set attractor iteration stabilizing in `S.card` steps and agreeing with
  `TurnArena.attractor`.
* `ParityGame.zielonkaRun`, `ParityGame.zielonkaFinset`, `ParityGame.zielonkaSteps`,
  `ParityGame.zielonkaFinset_fst_union_snd`, `ParityGame.disjoint_zielonkaFinset`,
  `ParityGame.exists_isWinningPositionalStrategyIn_eve_zielonkaFinset`,
  `ParityGame.exists_isWinningPositionalStrategyIn_adam_zielonkaFinset`:
  instrumented computable Zielonka solver and its partition and winning-strategy soundness
  theorems.
* `ParityGame.exists_zielonka_partition`, `ParityGame.isPositionallyDetermined_of_finite`,
  `ParityGame.eveWinsFrom_iff_eveWinsPositionallyFrom_of_finite`,
  `ParityGame.adamWinsFrom_iff_adamWinsPositionallyFrom_of_finite`,
  `ParityGame.eveWinsFrom_iff_not_adamWinsFrom_of_finite`:
  unconditional Zielonka partition and uniform positional determinacy of finite sink-free parity
  games (requiring zero `Decidable` hypotheses).
* `ParityGame.mem_zielonkaFinset_univ_fst_iff`, `ParityGame.mem_zielonkaFinset_univ_snd_iff`,
  `ParityGame.decidableEveWinsFrom`, `ParityGame.decidableAdamWinsFrom`:
  exact characterization of `ParityGame.zielonkaFinset` and computable `Decidable` procedures for
  winning regions.
* `ParityGame.zielonkaSteps_le`, `ParityGame.zielonkaSteps_le_of_priority_lt`:
  parameterized `(S.card + 1) ^ (k + 2)` operation bound on `k` distinct priorities.

## References

* Michaël Cadilhac, Guillermo A. Pérez, *Acacia-Bonsai: A Modern Implementation of Downset-Based
  LTL Realizability*, arXiv:2204.06079 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ParityGame

private lemma zielonka_pow_step_ineq (n d : ℕ) :
    (2 * n + 1) + n ^ (d + 2) + n ^ (d + 3) ≤ (n + 1) ^ (d + 3) := by
  induction d with
  | zero =>
    simp only [Nat.zero_add]
    have hid : (n + 1) ^ 3 = (2 * n + 1) + n ^ 2 + n ^ 3 + (2 * n ^ 2 + n) := by ring
    omega
  | succ r ih =>
    have hmul := Nat.mul_le_mul_left (n + 1) ih
    have hpow : (n + 1) * (n + 1) ^ (r + 3) = (n + 1) ^ (r + 1 + 3) := by ring
    have hexp : (2 * n + 1) + n ^ (r + 1 + 2) + n ^ (r + 1 + 3) ≤
        (n + 1) * ((2 * n + 1) + n ^ (r + 2) + n ^ (r + 3)) := by
      have h1 : (n + 1) * ((2 * n + 1) + n ^ (r + 2) + n ^ (r + 3)) =
          (2 * n + 1) + n ^ (r + 1 + 2) + n ^ (r + 1 + 3) +
          (2 * n ^ 2 + n + n ^ (r + 2) + n ^ (r + 3)) := by ring
      omega
    exact le_trans hexp (hpow ▸ hmul)

variable {V : Type*}

/-- Core Zielonka first-branch step: if `G.priority` has finite range, `S` is a sink-free subarena
with priority lower bound `c` preferred by player `p`, `N = {v ∈ S | G.priority v = c}`,
`A = G.attractor p S N`, and `p` wins the complement `S \ A` via `f'`, then `p` wins all of `S`
positionally. -/
theorem zielonka_all_win_step {G : ParityGame V} {p : ParityPlayer} {S : Set V} {c : ℕ}
    {f' : TurnArena.PositionalStrategy V}
    (hfinP : (Set.range G.priority).Finite) (hSub : G.IsSubarena S)
    (hcMin : ∀ v ∈ S, c ≤ G.priority v) (hcPref : p.PrefersParity c)
    (hf' : G.IsWinningPositionalStrategyIn p
      (S \ G.attractor p S {v : V | v ∈ S ∧ G.priority v = c})
      (S \ G.attractor p S {v : V | v ∈ S ∧ G.priority v = c}) f') :
    ∃ f : TurnArena.PositionalStrategy V, G.IsWinningPositionalStrategyIn p S S f := by
  classical
  let N : Set V := {v : V | v ∈ S ∧ G.priority v = c}
  let A : Set V := G.attractor p S N
  let S' : Set V := S \ A
  have hNS : N ⊆ S := fun _ hv ↦ hv.1
  have hAS : A ⊆ S := G.attractor_subset p S N
  have hNA : N ⊆ A := G.subset_attractor_of_subset p hNS
  let baseN : TurnArena.PositionalStrategy V := fun v ↦
    if hv : v ∈ S then if v ∈ N then (hSub v hv).some else f' v else v
  refine ⟨G.attrPositionalStrategy p S N baseN, Set.Subset.rfl,
    fun v hvS hown ↦ ?_, fun _ _ _ _ hw ↦ hw.2, fun play h0 hplayS hfol ↦ ?_⟩
  · by_cases hvA : v ∈ A
    · by_cases hvN : v ∈ N ∩ S
      · rw [G.attrPositionalStrategy_of_mem_target hvN]
        simpa [baseN, hvS, hvN.1] using (hSub v hvS).some_mem
      · have hs := (G.attrPositionalStrategy_step (base := baseN) hvA hvN hown).1
        exact ⟨hs.1, hAS hs.2⟩
    · rw [G.attrPositionalStrategy_of_not_mem hvA]
      have hvN : v ∉ N := fun hn ↦ hvA (hNA hn)
      have hs := hf'.2.1 v ⟨hvS, hvA⟩ hown
      simpa [baseN, hvS, hvN] using ⟨hs.1, hs.2.1⟩
  · have hmemS : ∀ n : ℕ, play n ∈ S := fun n ↦ by
      cases n with | zero => exact h0 | succ k => exact (hplayS k).2
    by_cases hfreqN : ∃ᶠ n in Filter.atTop, play n ∈ N
    · have hcInf : c ∈ G.infOftenPriorities play := by
        rw [mem_infOftenPriorities_iff]; exact hfreqN.mono fun _ hn ↦ hn.2
      have hminEq : G.minInfPriority play = c := by
        apply le_antisymm (G.le_of_mem_infOftenPriorities hcInf)
        have hmemInf := G.minInfPriority_mem_infOftenPriorities hfinP play
        rw [mem_infOftenPriorities_iff, Filter.frequently_atTop] at hmemInf
        obtain ⟨n, _, heq⟩ := hmemInf 0
        exact heq ▸ hcMin (play n) (hmemS n)
      rw [G.playerWinsPlay_iff_prefersParity hfinP, hminEq]; exact hcPref
    · rw [Filter.not_frequently, Filter.eventually_atTop] at hfreqN
      obtain ⟨K, hK⟩ := hfreqN
      have hnotA : ∀ m ≥ K, play m ∉ A := by
        intro m hm hmA
        let sub : ℕ → V := fun n ↦ play (m + n)
        have hsubS : ∀ n : ℕ, sub (n + 1) ∈ G.succs (sub n) ∩ S :=
          fun n ↦ by simpa [sub, Nat.add_assoc] using hplayS (m + n)
        have hsubFol : ∀ n : ℕ, sub n ∈ A → sub n ∉ N ∩ S → G.owner (sub n) = p →
            sub (n + 1) = G.attrPositionalStrategy p S N baseN (sub n) :=
          fun n _ _ hown ↦ by simpa [sub, Nat.add_assoc] using hfol (m + n) (hmemS (m + n)) hown
        obtain ⟨k, _, hkN, _⟩ := G.attrPositionalStrategy_reaches (base := baseN) hsubS hmA hsubFol
        exact hK (m + k) (by omega) hkN.1
      let tail : ℕ → V := fun n ↦ play (K + n)
      have htailS' : ∀ n : ℕ, tail n ∈ S' := fun n ↦ ⟨hmemS (K + n), hnotA (K + n) (by omega)⟩
      have htailStep : ∀ n : ℕ, tail (n + 1) ∈ G.succs (tail n) ∩ S' :=
        fun n ↦ ⟨by simpa [tail, Nat.add_assoc] using (hplayS (K + n)).1, htailS' (n + 1)⟩
      have htailFol : ∀ n : ℕ, tail n ∈ S' → G.owner (tail n) = p →
          tail (n + 1) = f' (tail n) := by
        intro n hn hown
        have heq1 : tail (n + 1) = G.attrPositionalStrategy p S N baseN (tail n) := by
          simpa [tail, Nat.add_assoc] using hfol (K + n) hn.1 hown
        have heq2 := G.attrPositionalStrategy_of_not_mem (base := baseN) hn.2
        have hnotN : tail n ∉ N := fun hN ↦ hn.2 (hNA hN)
        have heq3 : baseN (tail n) = f' (tail n) := by simp [baseN, hn.1, hnotN]
        exact (heq1.trans heq2).trans heq3
      exact (G.playerWinsPlay_shift_iff p play K).mp
        (hf'.2.2.2 tail (htailS' 0) htailStep htailFol)

/-- Computable single-step `p`-attractor expansion on finite vertex sets `S, X : Finset V`. -/
def finAttrStep (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (p : ParityPlayer) (S X : Finset V) : Finset V :=
  X ∪ S.filter fun v ↦
    (G.owner v = p ∧ ∃ w ∈ X, w ∈ G.succs v) ∨
    (G.owner v = p.opp ∧ ∀ w ∈ S, w ∈ G.succs v → w ∈ X)

/-- Definitional unfolding of `ParityGame.finAttrStep`. -/
lemma finAttrStep_def (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (p : ParityPlayer) (S X : Finset V) :
    G.finAttrStep p S X =
      X ∪ S.filter fun v ↦
        (G.owner v = p ∧ ∃ w ∈ X, w ∈ G.succs v) ∨
        (G.owner v = p.opp ∧ ∀ w ∈ S, w ∈ G.succs v → w ∈ X) := rfl

/-- Membership characterization for `ParityGame.finAttrStep`. -/
@[simp, grind =] lemma mem_finAttrStep_iff (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S X : Finset V) (v : V) :
    v ∈ G.finAttrStep p S X ↔
      v ∈ X ∨ (v ∈ S ∧
        ((G.owner v = p ∧ ∃ w ∈ X, w ∈ G.succs v) ∨
         (G.owner v = p.opp ∧ ∀ w ∈ S, w ∈ G.succs v → w ∈ X))) := by
  simp [finAttrStep]

/-- Coercion of `ParityGame.finAttrStep` to `Set V` agrees with `TurnArena.attrStep`. -/
@[simp] lemma coe_finAttrStep (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S X : Finset V) :
    (↑(G.finAttrStep p S X) : Set V) = G.attrStep p (↑S : Set V) (↑X : Set V) := by
  ext v
  simp only [Finset.mem_coe, mem_finAttrStep_iff, TurnArena.mem_attrStep_iff, Set.Nonempty,
    Set.mem_inter_iff, Set.subset_def]
  refine ⟨?_, ?_⟩
  · rintro (hv | ⟨hvS, ⟨hown, w, hwX, hws⟩ | ⟨hown, hsub⟩⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hvS, Or.inl ⟨hown, w, hws, hwX⟩⟩
    · exact Or.inr ⟨hvS, Or.inr ⟨hown, fun w ⟨hws, hwS⟩ ↦ hsub w hwS hws⟩⟩
  · rintro (hv | ⟨hvS, ⟨hown, w, hws, hwX⟩ | ⟨hown, hsub⟩⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hvS, Or.inl ⟨hown, w, hwX, hws⟩⟩
    · exact Or.inr ⟨hvS, Or.inr ⟨hown, fun w hwS hws ↦ hsub w ⟨hws, hwS⟩⟩⟩

/-- Computable `k`-step `p`-attractor layer on finite sets `S, T : Finset V`. -/
def finAttrLayer (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (p : ParityPlayer) (S T : Finset V) : ℕ → Finset V
  | 0 => T ∩ S
  | k + 1 => G.finAttrStep p S (G.finAttrLayer p S T k)

/-- Definitional unfolding of `ParityGame.finAttrLayer`. -/
lemma finAttrLayer_def (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (p : ParityPlayer) (S T : Finset V) (k : ℕ) :
    G.finAttrLayer p S T k =
      match k with
      | 0 => T ∩ S
      | m + 1 => G.finAttrStep p S (G.finAttrLayer p S T m) := by cases k <;> rfl

/-- The `0`-th finite attractor layer is `T ∩ S`. -/
@[simp, grind =] lemma finAttrLayer_zero (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) :
    G.finAttrLayer p S T 0 = T ∩ S := rfl

/-- Step recurrence for `ParityGame.finAttrLayer`. -/
@[simp, grind =] lemma finAttrLayer_succ (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) (k : ℕ) :
    G.finAttrLayer p S T (k + 1) = G.finAttrStep p S (G.finAttrLayer p S T k) := rfl

/-- Coercion of `ParityGame.finAttrLayer` to `Set V` agrees with `TurnArena.attrLayer`. -/
@[simp] lemma coe_finAttrLayer (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) (k : ℕ) :
    (↑(G.finAttrLayer p S T k) : Set V) = G.attrLayer p (↑S : Set V) (↑T : Set V) k := by
  induction k with | zero => simp | succ _ ih => simp [ih]

/-- Every finite attractor layer `G.finAttrLayer p S T k` is a subset of `S`. -/
lemma finAttrLayer_subset (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) (k : ℕ) :
    G.finAttrLayer p S T k ⊆ S := by
  rw [← Finset.coe_subset, coe_finAttrLayer]; exact G.attrLayer_subset p _ _ k

/-- The finite attractor layers `G.finAttrLayer p S T k` are monotone in `k`. -/
lemma finAttrLayer_mono (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) :
    Monotone (G.finAttrLayer p S T) := fun _ _ hij ↦ by
  rw [← Finset.coe_subset, coe_finAttrLayer, coe_finAttrLayer]; exact G.attrLayer_mono p _ _ hij

private lemma finAttrLayer_stabilizes (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) :
    G.finAttrLayer p S T (S.card + 1) = G.finAttrLayer p S T S.card := by
  by_contra hne
  have hstrict : ∀ j ≤ S.card,
      (G.finAttrLayer p S T j).card < (G.finAttrLayer p S T (j + 1)).card := by
    intro j hj
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨G.finAttrLayer_mono p S T (Nat.le_succ j), fun heq ↦ hne ?_⟩)
    have hfix : ∀ d : ℕ, G.finAttrLayer p S T (j + d) = G.finAttrLayer p S T j := fun d ↦ by
      induction d with
      | zero => rfl
      | succ r ihr => rw [Nat.add_succ, finAttrLayer_succ, ihr, ← finAttrLayer_succ, heq]
    have h1 := hfix (S.card - j)
    have h2 := hfix (S.card + 1 - j)
    rw [Nat.add_sub_of_le hj] at h1
    rw [Nat.add_sub_of_le (Nat.le_succ_of_le hj)] at h2
    exact h2.trans h1.symm
  have hlb : ∀ m ≤ S.card + 1, m ≤ (G.finAttrLayer p S T m).card := fun m hm ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h1 := ih (Nat.le_of_lt hm)
      have h2 := hstrict j (Nat.le_of_succ_le_succ hm)
      omega
  have hcard1 := hlb (S.card + 1) le_rfl
  have hcard2 := Finset.card_le_card (G.finAttrLayer_subset p S T (S.card + 1))
  omega

/-- Computable full `p`-attractor inside a finite set `S : Finset V`, obtained by iterating
`finAttrStep` exactly `S.card` times. -/
def finAttrIter (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (p : ParityPlayer) (S T : Finset V) : Finset V :=
  G.finAttrLayer p S T S.card

/-- Definitional unfolding of `ParityGame.finAttrIter`. -/
lemma finAttrIter_def (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (p : ParityPlayer) (S T : Finset V) :
    G.finAttrIter p S T = G.finAttrLayer p S T S.card := rfl

/-- The finite attractor inside the empty set `∅` is empty. -/
@[simp, grind =] lemma finAttrIter_empty (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (T : Finset V) :
    G.finAttrIter p ∅ T = ∅ := by simp [finAttrIter]

/-- The finite attractor `G.finAttrIter p S T` is contained in `S`. -/
lemma finAttrIter_subset (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) :
    G.finAttrIter p S T ⊆ S := G.finAttrLayer_subset p S T S.card

/-- The target intersection `T ∩ S` is contained in `G.finAttrIter p S T`. -/
lemma inter_subset_finAttrIter (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) :
    T ∩ S ⊆ G.finAttrIter p S T := by
  simpa [finAttrIter] using G.finAttrLayer_mono p S T (Nat.zero_le S.card)

/-- Exactness of the computable `S.card`-step finite attractor: its coercion to `Set V` equals the
set-theoretic countable union attractor `G.attractor p ↑S ↑T`. -/
@[simp] theorem coe_finAttrIter_eq_attractor (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (p : ParityPlayer) (S T : Finset V) :
    (↑(G.finAttrIter p S T) : Set V) = G.attractor p (↑S : Set V) (↑T : Set V) := by
  have hstab : ∀ d : ℕ, G.finAttrLayer p S T (S.card + d) = G.finAttrLayer p S T S.card :=
    fun d ↦ by
      induction d with
      | zero => rfl
      | succ _ ihr =>
        rw [Nat.add_succ, finAttrLayer_succ, ihr, ← finAttrLayer_succ, finAttrLayer_stabilizes]
  apply Set.Subset.antisymm
  · rw [finAttrIter, coe_finAttrLayer]; exact fun _ hv ↦ Set.mem_iUnion.mpr ⟨S.card, hv⟩
  · refine Set.iUnion_subset fun k ↦ ?_
    rw [← coe_finAttrLayer, finAttrIter, Finset.coe_subset]
    by_cases hk : k ≤ S.card
    · exact G.finAttrLayer_mono p S T hk
    · have heq : k = S.card + (k - S.card) := by omega
      rw [heq, hstab]

private lemma card_sdiff_finAttrIter_min_lt (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] {S : Finset V} (hS : S.Nonempty) :
    let c := (S.image G.priority).min' (hS.image G.priority)
    let p : ParityPlayer := if c % 2 = 0 then .eve else .adam
    let N := S.filter fun v ↦ G.priority v = c
    (S \ G.finAttrIter p S N).card < S.card := by
  intro c p N
  obtain ⟨v, hvS, hvc⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image G.priority) _)
  have hvA : v ∈ G.finAttrIter p S N :=
    G.inter_subset_finAttrIter p S N (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvS, hvc⟩, hvS⟩)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hvS)).2 hvA⟩)

private lemma card_sdiff_finAttrIter_nonempty_lt (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (q : ParityPlayer) {S W : Finset V}
    (hW : (W ∩ S).Nonempty) : (S \ G.finAttrIter q S W).card < S.card := by
  obtain ⟨v, hv⟩ := hW
  have hvS : v ∈ S := (Finset.mem_inter.mp hv).2
  have hvB : v ∈ G.finAttrIter q S W := G.inter_subset_finAttrIter q S W hv
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ hvS)).2 hvB⟩)

/-- Instrumented computable Zielonka solver returning `((W_eve, W_adam), steps)` on a finite vertex
set `S : Finset V` by well-founded recursion on `S.card`. -/
def zielonkaRun (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (S : Finset V) : (Finset V × Finset V) × ℕ :=
  if hS : S.Nonempty then
    let c := (S.image G.priority).min' (hS.image G.priority)
    let p : ParityPlayer := if c % 2 = 0 then .eve else .adam
    let N := S.filter fun v ↦ G.priority v = c
    let A := G.finAttrIter p S N
    let res1 := G.zielonkaRun (S \ A)
    let W_opp := match p with | .eve => res1.1.2 | .adam => res1.1.1
    if hOpp : (W_opp ∩ S).Nonempty then
      let B := G.finAttrIter p.opp S W_opp
      let res2 := G.zielonkaRun (S \ B)
      (match p with | .eve => (res2.1.1, res2.1.2 ∪ B) | .adam => (res2.1.1 ∪ B, res2.1.2),
       (2 * S.card + 1) + res1.2 + res2.2)
    else
      (match p with | .eve => (S, ∅) | .adam => (∅, S), (S.card + 1) + res1.2)
  else
    ((∅, ∅), 1)
termination_by S.card
decreasing_by
  · exact G.card_sdiff_finAttrIter_min_lt hS
  · exact G.card_sdiff_finAttrIter_nonempty_lt p.opp hOpp

/-- Unfolding equation for the recursive solver `ParityGame.zielonkaRun`. -/
lemma zielonkaRun_def (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) :
    G.zielonkaRun S =
      if hS : S.Nonempty then
        let c := (S.image G.priority).min' (hS.image G.priority)
        let p : ParityPlayer := if c % 2 = 0 then .eve else .adam
        let N := S.filter fun v ↦ G.priority v = c
        let A := G.finAttrIter p S N
        let res1 := G.zielonkaRun (S \ A)
        let W_opp := match p with | .eve => res1.1.2 | .adam => res1.1.1
        if (W_opp ∩ S).Nonempty then
          let B := G.finAttrIter p.opp S W_opp
          let res2 := G.zielonkaRun (S \ B)
          (match p with | .eve => (res2.1.1, res2.1.2 ∪ B) | .adam => (res2.1.1 ∪ B, res2.1.2),
           (2 * S.card + 1) + res1.2 + res2.2)
        else
          (match p with | .eve => (S, ∅) | .adam => (∅, S), (S.card + 1) + res1.2)
      else ((∅, ∅), 1) := by
  rw [zielonkaRun]
  by_cases hS : S.Nonempty
  · simp only [hS, dite_true]; split_ifs <;> rfl
  · simp [hS]

/-- On the empty vertex set `∅`, `ParityGame.zielonkaRun` returns `((∅, ∅), 1)`. -/
@[simp, grind =] lemma zielonkaRun_empty (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] : G.zielonkaRun ∅ = ((∅, ∅), 1) := by
  rw [zielonkaRun_def]; simp

/-- Computable Zielonka winning-region partition `(W_eve, W_adam)` on a finite set `S`. -/
def zielonkaFinset (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (S : Finset V) : Finset V × Finset V := (G.zielonkaRun S).1

/-- Definitional unfolding of `ParityGame.zielonkaFinset`. -/
lemma zielonkaFinset_def (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) :
    G.zielonkaFinset S = (G.zielonkaRun S).1 := rfl

/-- On the empty vertex set `∅`, `ParityGame.zielonkaFinset` returns `(∅, ∅)`. -/
@[simp, grind =] lemma zielonkaFinset_empty (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] : G.zielonkaFinset ∅ = (∅, ∅) := by
  simp [zielonkaFinset_def]

/-- Counts one unit per solver call (including empty subgames) and per executed
    `finAttrStep` iteration. This does not count individual edge or set operations. -/
def zielonkaSteps (G : ParityGame V) [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u]
    (S : Finset V) : ℕ := (G.zielonkaRun S).2

/-- Definitional unfolding of `ParityGame.zielonkaSteps`. -/
lemma zielonkaSteps_def (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) :
    G.zielonkaSteps S = (G.zielonkaRun S).2 := rfl

/-- On the empty vertex set `∅`, `ParityGame.zielonkaSteps` performs `1` step. -/
@[simp, grind =] lemma zielonkaSteps_empty (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] : G.zielonkaSteps ∅ = 1 := by
  simp [zielonkaSteps_def]

private def playerRegion (p : ParityPlayer) (W : Finset V × Finset V) : Finset V :=
  match p with | .eve => W.1 | .adam => W.2

private def pairByPlayer (p : ParityPlayer) (Wp Wopp : Finset V) : Finset V × Finset V :=
  match p with | .eve => (Wp, Wopp) | .adam => (Wopp, Wp)

private lemma playerRegion_union (p : ParityPlayer) [DecidableEq V] (W : Finset V × Finset V) :
    playerRegion p W ∪ playerRegion p.opp W = W.1 ∪ W.2 := by
  cases p <;> simp [playerRegion, Finset.union_comm]

private lemma exists_winning_pairByPlayer {G : ParityGame V} {U Wp Wopp : Finset V}
    (p : ParityPlayer)
    (hWinP : ∃ fp, G.IsWinningPositionalStrategyIn p (↑U : Set V) (↑Wp : Set V) fp)
    (hWinOpp : ∃ fopp, G.IsWinningPositionalStrategyIn p.opp (↑U : Set V) (↑Wopp : Set V) fopp)
    (q : ParityPlayer) :
    ∃ fq, G.IsWinningPositionalStrategyIn q (↑U : Set V)
      (↑(playerRegion q (pairByPlayer p Wp Wopp)) : Set V) fq := by
  cases p <;> cases q
  · exact hWinP
  · exact hWinOpp
  · exact hWinOpp
  · exact hWinP

private lemma zielonkaRun_nonempty_eq (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] {S : Finset V} (hS : S.Nonempty)
    {c : ℕ} (hc : c = (S.image G.priority).min' (hS.image G.priority))
    {p : ParityPlayer} (hp : p = if c % 2 = 0 then .eve else .adam)
    {A : Finset V} (hA : A = G.finAttrIter p S (S.filter fun v ↦ G.priority v = c)) :
    G.zielonkaRun S =
      if (playerRegion p.opp (G.zielonkaFinset (S \ A)) ∩ S).Nonempty then
        (pairByPlayer p
          (playerRegion p (G.zielonkaFinset (S \ G.finAttrIter p.opp S
            (playerRegion p.opp (G.zielonkaFinset (S \ A))))))
          (playerRegion p.opp (G.zielonkaFinset (S \ G.finAttrIter p.opp S
            (playerRegion p.opp (G.zielonkaFinset (S \ A))))) ∪
            G.finAttrIter p.opp S (playerRegion p.opp (G.zielonkaFinset (S \ A)))),
         (2 * S.card + 1) + G.zielonkaSteps (S \ A) +
           G.zielonkaSteps (S \ G.finAttrIter p.opp S
             (playerRegion p.opp (G.zielonkaFinset (S \ A)))))
      else
        (pairByPlayer p S ∅, (S.card + 1) + G.zielonkaSteps (S \ A)) := by
  subst hc; subst hp; subst hA
  rw [zielonkaRun_def]
  simp only [hS, dite_true, zielonkaFinset_def, zielonkaSteps_def]
  by_cases hc0 : ((S.image G.priority).min' (hS.image G.priority)) % 2 = 0 <;>
    simp [hc0, playerRegion, pairByPlayer]

private lemma zielonkaFinset_partition_aux (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) :
    (G.zielonkaFinset S).1 ∪ (G.zielonkaFinset S).2 = S ∧
      Disjoint (G.zielonkaFinset S).1 (G.zielonkaFinset S).2 := by
  suffices ∀ (n : ℕ) (U : Finset V), U.card = n →
      (G.zielonkaFinset U).1 ∪ (G.zielonkaFinset U).2 = U ∧
        Disjoint (G.zielonkaFinset U).1 (G.zielonkaFinset U).2 from this S.card S rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro U hcard
    by_cases hU : U.Nonempty
    · let c := (U.image G.priority).min' (hU.image G.priority)
      let p : ParityPlayer := if c % 2 = 0 then .eve else .adam
      let A := G.finAttrIter p U (U.filter fun v ↦ G.priority v = c)
      let W_opp := playerRegion p.opp (G.zielonkaFinset (U \ A))
      have hRunU := congrArg Prod.fst (G.zielonkaRun_nonempty_eq hU rfl rfl rfl)
      rw [← zielonkaFinset_def] at hRunU
      by_cases hOpp : (W_opp ∩ U).Nonempty
      · let B := G.finAttrIter p.opp U W_opp
        have hUnfold : G.zielonkaFinset U =
            pairByPlayer p (playerRegion p (G.zielonkaFinset (U \ B)))
              (playerRegion p.opp (G.zielonkaFinset (U \ B)) ∪ B) := by
          simpa [c, p, A, W_opp, B, hOpp] using hRunU
        obtain ⟨hu2, hd2⟩ :=
          ih (U \ B).card (hcard ▸ G.card_sdiff_finAttrIter_nonempty_lt p.opp hOpp) (U \ B) rfl
        have hBU : B ⊆ U := G.finAttrIter_subset p.opp U W_opp
        have hDisj1 : Disjoint (G.zielonkaFinset (U \ B)).1 B :=
          Finset.disjoint_left.mpr fun _ hx hB ↦
            (Finset.mem_sdiff.mp (hu2 ▸ Finset.mem_union_left _ hx)).2 hB
        have hDisj2 : Disjoint (G.zielonkaFinset (U \ B)).2 B :=
          Finset.disjoint_left.mpr fun _ hx hB ↦
            (Finset.mem_sdiff.mp (hu2 ▸ Finset.mem_union_right _ hx)).2 hB
        rw [hUnfold]
        cases p
        · refine ⟨?_, Finset.disjoint_union_right.mpr ⟨hd2, hDisj1⟩⟩
          simp only [pairByPlayer, playerRegion, ParityPlayer.opp_eve]
          rw [← Finset.union_assoc, hu2, Finset.sdiff_union_of_subset hBU]
        · refine ⟨?_, Finset.disjoint_union_left.mpr ⟨hd2, hDisj2.symm⟩⟩
          simp only [pairByPlayer, playerRegion, ParityPlayer.opp_adam]
          rw [Finset.union_right_comm, hu2, Finset.sdiff_union_of_subset hBU]
      · have hUnfold : G.zielonkaFinset U = pairByPlayer p U ∅ := by
          simpa [c, p, A, W_opp, hOpp] using hRunU
        rw [hUnfold]
        cases p <;> simp [pairByPlayer]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hU; simp

/-- For any finite vertex set `S : Finset V`, the two components of `G.zielonkaFinset S` cover
`S`. -/
@[simp, grind =] theorem zielonkaFinset_fst_union_snd (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) :
    (G.zielonkaFinset S).1 ∪ (G.zielonkaFinset S).2 = S :=
  (G.zielonkaFinset_partition_aux S).1

/-- For any finite vertex set `S : Finset V`, the two components of `G.zielonkaFinset S` are
disjoint. -/
theorem disjoint_zielonkaFinset (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) :
    Disjoint (G.zielonkaFinset S).1 (G.zielonkaFinset S).2 :=
  (G.zielonkaFinset_partition_aux S).2

private lemma finAttrIter_mk_toTurnArena (G : ParityGame V) [DecidableEq V]
    [hDec : DecidableRel fun u v ↦ v ∈ G.succs u] (prio : V → ℕ)
    (q : ParityPlayer) (U T : Finset V) :
    @finAttrIter V ⟨G.toTurnArena, prio⟩ _ hDec q U T = @finAttrIter V G _ hDec q U T := by
  have hLayer : ∀ k : ℕ,
      @finAttrLayer V ⟨G.toTurnArena, prio⟩ _ hDec q U T k = @finAttrLayer V G _ hDec q U T k :=
    fun k ↦ by
      induction k with | zero => rfl | succ _ ihr => simp [finAttrLayer_succ, ihr, finAttrStep_def]
  exact hLayer U.card

private lemma zielonkaRun_congr_priority (G : ParityGame V) [DecidableEq V]
    [hDec : DecidableRel fun u v ↦ v ∈ G.succs u] (prio : V → ℕ) :
    ∀ (n : ℕ) (U : Finset V), U.card = n → (∀ v ∈ U, prio v = G.priority v) →
      @zielonkaRun V ⟨G.toTurnArena, prio⟩ _ hDec U = @zielonkaRun V G _ hDec U := by
  let G' : ParityGame V := ⟨G.toTurnArena, prio⟩
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro U hcard hPrio
    by_cases hU : U.Nonempty
    · have hImg : U.image G'.priority = U.image G.priority :=
        Finset.image_congr fun x hx ↦ hPrio x hx
      have hcEq : (U.image G'.priority).min' (hU.image G'.priority) =
          (U.image G.priority).min' (hU.image G.priority) := by simp_rw [hImg]
      let c := (U.image G.priority).min' (hU.image G.priority)
      let p : ParityPlayer := if c % 2 = 0 then .eve else .adam
      let N := U.filter fun v ↦ G.priority v = c
      have hNEq : U.filter (fun v ↦ G'.priority v = c) = N :=
        Finset.filter_congr fun x hx ↦ by simp [G', hPrio x hx]
      let A := @finAttrIter V G _ hDec p U N
      have hAEq : A = @finAttrIter V G' _ hDec p U (U.filter fun v ↦ G'.priority v = c) := by
        rw [hNEq, finAttrIter_mk_toTurnArena]
      have hRec1 := ih (U \ A).card (hcard ▸ G.card_sdiff_finAttrIter_min_lt hU) (U \ A) rfl
        fun x hx ↦ hPrio x (Finset.sdiff_subset hx)
      have hFin1 : @zielonkaFinset V G' _ hDec (U \ A) = @zielonkaFinset V G _ hDec (U \ A) :=
        congrArg Prod.fst hRec1
      have hStep1 : @zielonkaSteps V G' _ hDec (U \ A) = @zielonkaSteps V G _ hDec (U \ A) :=
        congrArg Prod.snd hRec1
      rw [@zielonkaRun_nonempty_eq V G' _ hDec U hU c hcEq.symm p rfl A hAEq,
        @zielonkaRun_nonempty_eq V G _ hDec U hU c rfl p rfl A rfl, hFin1, hStep1]
      let W_opp := playerRegion p.opp (@zielonkaFinset V G _ hDec (U \ A))
      by_cases hOpp : (W_opp ∩ U).Nonempty
      · let B := @finAttrIter V G _ hDec p.opp U W_opp
        have hBEq : @finAttrIter V G' _ hDec p.opp U W_opp = B :=
          finAttrIter_mk_toTurnArena G prio p.opp U W_opp
        have hRec2 := ih (U \ B).card (hcard ▸ G.card_sdiff_finAttrIter_nonempty_lt p.opp hOpp)
          (U \ B) rfl fun x hx ↦ hPrio x (Finset.sdiff_subset hx)
        have hFin2 : @zielonkaFinset V G' _ hDec (U \ B) = @zielonkaFinset V G _ hDec (U \ B) :=
          congrArg Prod.fst hRec2
        have hStep2 : @zielonkaSteps V G' _ hDec (U \ B) = @zielonkaSteps V G _ hDec (U \ B) :=
          congrArg Prod.snd hRec2
        simp only [W_opp, B, hOpp, ite_true, hBEq, hFin2, hStep2]
      · simp only [W_opp, hOpp, ite_false]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hU
      rw [@zielonkaRun_empty V G' _ hDec, @zielonkaRun_empty V G _ hDec]

private lemma isWinningPositionalStrategyIn_congr_priority (G : ParityGame V) (prio : V → ℕ)
    (q : ParityPlayer) {U W : Set V} {f : TurnArena.PositionalStrategy V}
    (hPrio : ∀ v ∈ U, prio v = G.priority v) :
    (ParityGame.mk G.toTurnArena prio).IsWinningPositionalStrategyIn q U W f ↔
      G.IsWinningPositionalStrategyIn q U W f := by
  let G' : ParityGame V := ⟨G.toTurnArena, prio⟩
  have hPlayEq : ∀ play : ℕ → V, play 0 ∈ W → W ⊆ U →
      (∀ n : ℕ, play (n + 1) ∈ G.succs (play n) ∩ U) →
      (G'.PlayerWinsPlay q play ↔ G.PlayerWinsPlay q play) := by
    intro play h0 hWU hstep
    have hmemU : ∀ n : ℕ, play n ∈ U := fun n ↦ by
      cases n with | zero => exact hWU h0 | succ k => exact (hstep k).2
    have hInfEq : G'.infOftenPriorities play = G.infOftenPriorities play := by
      ext d; simp only [mem_infOftenPriorities_iff]
      exact Filter.frequently_congr
        (Filter.Eventually.of_forall fun n ↦ by simp [G', hPrio (play n) (hmemU n)])
    have hMinEq : G'.minInfPriority play = G.minInfPriority play := by
      rw [minInfPriority_def, minInfPriority_def, hInfEq]
    cases q <;> simp [hInfEq, hMinEq]
  exact ⟨fun ⟨hWU, hf1, hf2, hf3⟩ ↦
      ⟨hWU, hf1, hf2, fun play h0 hs hfol ↦ (hPlayEq play h0 hWU hs).mp (hf3 play h0 hs hfol)⟩,
    fun ⟨hWU, hf1, hf2, hf3⟩ ↦
      ⟨hWU, hf1, hf2, fun play h0 hs hfol ↦ (hPlayEq play h0 hWU hs).mpr (hf3 play h0 hs hfol)⟩⟩

private lemma zielonka_inductive_step {G : ParityGame V} [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (hfinP : (Set.range G.priority).Finite)
    {U : Finset V} (hU : U.Nonempty) (hUSub : G.IsSubarena (↑U : Set V))
    (ih : ∀ U' : Finset V, U'.card < U.card → G.IsSubarena (↑U' : Set V) →
      ∀ q : ParityPlayer, ∃ fq : TurnArena.PositionalStrategy V,
        G.IsWinningPositionalStrategyIn q (↑U' : Set V)
          (↑(playerRegion q (G.zielonkaFinset U')) : Set V) fq) :
    ∀ q : ParityPlayer, ∃ fq : TurnArena.PositionalStrategy V,
      G.IsWinningPositionalStrategyIn q (↑U : Set V)
        (↑(playerRegion q (G.zielonkaFinset U)) : Set V) fq := by
  let c := (U.image G.priority).min' (hU.image G.priority)
  let p : ParityPlayer := if c % 2 = 0 then .eve else .adam
  let N := U.filter fun v ↦ G.priority v = c
  let A := G.finAttrIter p U N
  have hcMin : ∀ v ∈ (↑U : Set V), c ≤ G.priority v :=
    fun _ hv ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
  have hcPref : p.PrefersParity c := by
    by_cases hc0 : c % 2 = 0
    · simp [p, hc0, Nat.even_iff]
    · simp only [p, hc0, ↓reduceIte, ParityPlayer.prefersParity_adam_iff, Nat.odd_iff]; omega
  have hN_coe : (↑N : Set V) = {v : V | v ∈ (↑U : Set V) ∧ G.priority v = c} := by ext v; simp [N]
  have hFinBranchU : ∀ v ∈ (↑U : Set V), (G.succs v ∩ ↑U).Finite :=
    fun _ _ ↦ U.finite_toSet.subset Set.inter_subset_right
  have hSdiffA_coe : (↑(U \ A) : Set V) = (↑U : Set V) \ G.attractor p (↑U : Set V) ↑N := by
    rw [Finset.coe_sdiff, G.coe_finAttrIter_eq_attractor p U N]
  have hTrapU' : G.IsTrapIn p (↑U : Set V) (↑(U \ A) : Set V) :=
    hSdiffA_coe ▸ G.compl_attractor_isTrapIn hFinBranchU
  have hPart1 := ih (U \ A) (G.card_sdiff_finAttrIter_min_lt hU) (hTrapU'.isSubarena hUSub)
  obtain ⟨fp1, hfp1⟩ := hPart1 p
  obtain ⟨fopp1, hfopp1⟩ := hPart1 p.opp
  let W_opp := playerRegion p.opp (G.zielonkaFinset (U \ A))
  have hRunU := congrArg Prod.fst (G.zielonkaRun_nonempty_eq hU rfl rfl rfl)
  rw [← zielonkaFinset_def] at hRunU
  by_cases hOpp : (W_opp ∩ U).Nonempty
  · let B := G.finAttrIter p.opp U W_opp
    have hUnfold : G.zielonkaFinset U =
        pairByPlayer p (playerRegion p (G.zielonkaFinset (U \ B)))
          (playerRegion p.opp (G.zielonkaFinset (U \ B)) ∪ B) := by
      simpa [c, p, N, A, W_opp, B, hOpp] using hRunU
    have hSdiffB_coe :
        (↑(U \ B) : Set V) = (↑U : Set V) \ G.attractor p.opp (↑U : Set V) ↑W_opp := by
      rw [Finset.coe_sdiff, G.coe_finAttrIter_eq_attractor p.opp U W_opp]
    have hTrapU'' : G.IsTrapIn p.opp (↑U : Set V) (↑(U \ B) : Set V) :=
      hSdiffB_coe ▸ G.compl_attractor_isTrapIn hFinBranchU
    have hPart2 := ih (U \ B) (G.card_sdiff_finAttrIter_nonempty_lt p.opp hOpp)
      (hTrapU''.isSubarena hUSub)
    obtain ⟨fp2, hfp2⟩ := hPart2 p
    obtain ⟨fopp2, hfopp2⟩ := hPart2 p.opp
    have hTrapU'_opp : G.IsTrapIn p.opp.opp (↑U : Set V) (↑(U \ A) : Set V) := by
      simpa using hTrapU'
    have hWinB : G.IsWinningPositionalStrategyIn p.opp (↑U : Set V) ↑B
        (G.attrPositionalStrategy p.opp (↑U : Set V) ↑W_opp fopp1) := by
      rw [G.coe_finAttrIter_eq_attractor p.opp U W_opp]
      exact (hfopp1.of_isTrapIn_opp hTrapU'_opp).attractor
    have hfopp2_sdiff : G.IsWinningPositionalStrategyIn p.opp ((↑U : Set V) \ ↑B)
        (↑(playerRegion p.opp (G.zielonkaFinset (U \ B))) : Set V) fopp2 := by
      rwa [← Finset.coe_sdiff]
    have hfopp_glue := hWinB.sdiff_union hfopp2_sdiff
    rw [← Finset.coe_union] at hfopp_glue
    rw [hUnfold]
    exact exists_winning_pairByPlayer p ⟨fp2, hfp2.of_isTrapIn_opp hTrapU''⟩ ⟨_, hfopp_glue⟩
  · have hUnfold : G.zielonkaFinset U = pairByPlayer p U ∅ := by
      simpa [c, p, N, A, W_opp, hOpp] using hRunU
    have hWopp_sub : W_opp ⊆ U := (Finset.coe_subset.mp hfopp1.1).trans Finset.sdiff_subset
    have hWopp_emp : W_opp = ∅ := by
      rwa [Finset.inter_eq_left.mpr hWopp_sub, Finset.not_nonempty_iff_eq_empty] at hOpp
    have hWp_eq : playerRegion p (G.zielonkaFinset (U \ A)) = U \ A := by
      have hu := (playerRegion_union p (G.zielonkaFinset (U \ A))).trans
        (G.zielonkaFinset_fst_union_snd (U \ A))
      simpa [W_opp, hWopp_emp] using hu
    rw [hWp_eq, hSdiffA_coe, hN_coe] at hfp1
    rw [hUnfold]
    exact exists_winning_pairByPlayer p
      (G.zielonka_all_win_step hfinP hUSub hcMin hcPref hfp1) ⟨id, by simp⟩

private lemma zielonkaFinset_winning_aux (G : ParityGame V) [DecidableEq V]
    [hDec : DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V)
    (hSub : G.IsSubarena (↑S : Set V)) :
    ∀ q : ParityPlayer, ∃ fq : TurnArena.PositionalStrategy V,
      G.IsWinningPositionalStrategyIn q (↑S : Set V)
        (↑(playerRegion q (G.zielonkaFinset S)) : Set V) fq := by
  let prio : V → ℕ := fun v ↦ if v ∈ S then G.priority v else 0
  let G' : ParityGame V := ⟨G.toTurnArena, prio⟩
  have hfinP' : (Set.range G'.priority).Finite := by
    refine ((S.finite_toSet.image G.priority).insert 0).subset ?_
    rintro _ ⟨v, rfl⟩
    by_cases hv : v ∈ S
    · exact Or.inr ⟨v, hv, by simp [G', prio, hv]⟩
    · simp [G', prio, hv]
  have hWinG' : ∀ (n : ℕ) (U : Finset V), U.card = n → G'.IsSubarena (↑U : Set V) →
      ∀ q : ParityPlayer, ∃ fq : TurnArena.PositionalStrategy V,
        G'.IsWinningPositionalStrategyIn q (↑U : Set V)
          (↑(playerRegion q (@zielonkaFinset V G' _ hDec U)) : Set V) fq := by
    intro n; induction n using Nat.strong_induction_on with
    | ind m ih =>
      intro U hcard hUSub
      by_cases hU : U.Nonempty
      · exact @zielonka_inductive_step V G' _ hDec hfinP' U hU hUSub
          fun U' hlt hSub' ↦ ih U'.card (hcard ▸ hlt) U' rfl hSub'
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hU
        rw [@zielonkaFinset_empty V G' _ hDec]
        intro q; refine ⟨id, ?_⟩
        cases q <;> simp [playerRegion]
  have hPrioS : ∀ v ∈ S, prio v = G.priority v := fun v hv ↦ by simp [prio, hv]
  have hFinEq : @zielonkaFinset V G' _ hDec S = G.zielonkaFinset S :=
    congrArg Prod.fst (G.zielonkaRun_congr_priority prio S.card S rfl hPrioS)
  intro q
  obtain ⟨fq, hfq⟩ := hWinG' S.card S rfl hSub q
  rw [hFinEq] at hfq
  exact ⟨fq, (G.isWinningPositionalStrategyIn_congr_priority prio q hPrioS).mp hfq⟩

/-- On any finite sink-free subarena `S : Finset V`, Eve has a positional winning strategy inside
`S` on the first component `(G.zielonkaFinset S).1`. -/
theorem exists_isWinningPositionalStrategyIn_eve_zielonkaFinset (G : ParityGame V)
    [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V)
    (hSub : G.IsSubarena (↑S : Set V)) :
    ∃ f_eve : TurnArena.PositionalStrategy V,
      G.IsWinningPositionalStrategyIn .eve (↑S : Set V)
        (↑(G.zielonkaFinset S).1 : Set V) f_eve :=
  G.zielonkaFinset_winning_aux S hSub .eve

/-- On any finite sink-free subarena `S : Finset V`, Adam has a positional winning strategy inside
`S` on the second component `(G.zielonkaFinset S).2`. -/
theorem exists_isWinningPositionalStrategyIn_adam_zielonkaFinset (G : ParityGame V)
    [DecidableEq V] [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V)
    (hSub : G.IsSubarena (↑S : Set V)) :
    ∃ f_adam : TurnArena.PositionalStrategy V,
      G.IsWinningPositionalStrategyIn .adam (↑S : Set V)
        (↑(G.zielonkaFinset S).2 : Set V) f_adam :=
  G.zielonkaFinset_winning_aux S hSub .adam

/-- Zielonka's recursive partition theorem on finite sink-free subarenas (requiring zero
decidability assumptions on `V` or `G`): every finite sink-free subarena `S ⊆ V` decomposes into
disjoint winning regions `W_eve` and `W_adam` equipped with positional winning strategies. -/
theorem exists_zielonka_partition (G : ParityGame V) {S : Set V}
    (hfin : S.Finite) (hSub : G.IsSubarena S) :
    ∃ (W_eve W_adam : Set V) (f_eve f_adam : TurnArena.PositionalStrategy V),
      W_eve ∪ W_adam = S ∧
      Disjoint W_eve W_adam ∧
      G.IsWinningPositionalStrategyIn .eve S W_eve f_eve ∧
      G.IsWinningPositionalStrategyIn .adam S W_adam f_adam := by
  classical
  have hSub' : G.IsSubarena (↑hfin.toFinset : Set V) := by simpa using hSub
  obtain ⟨fe, hfe⟩ := G.exists_isWinningPositionalStrategyIn_eve_zielonkaFinset hfin.toFinset hSub'
  obtain ⟨fa, hfa⟩ := G.exists_isWinningPositionalStrategyIn_adam_zielonkaFinset hfin.toFinset hSub'
  refine ⟨↑(G.zielonkaFinset hfin.toFinset).1, ↑(G.zielonkaFinset hfin.toFinset).2, fe, fa,
    ?_, Finset.disjoint_coe.mpr (G.disjoint_zielonkaFinset hfin.toFinset),
    by simpa using hfe, by simpa using hfa⟩
  rw [← Finset.coe_union, G.zielonkaFinset_fst_union_snd, Set.Finite.coe_toFinset]

private lemma extend_isWinningPositionalStrategyIn_univ {G : ParityGame V} (hSink : G.IsSinkFree)
    {p : ParityPlayer} {W : Set V} [DecidablePred (· ∈ W)] {f : TurnArena.PositionalStrategy V}
    (hf : G.IsWinningPositionalStrategyIn p Set.univ W f) :
    let f_glob : TurnArena.PositionalStrategy V :=
      fun v ↦ if v ∈ W then f v else G.defaultPositionalStrategy v
    G.IsLegalPositionalStrategy p f_glob ∧
      ∀ v ∈ W, G.IsWinningPositionalStrategyFrom p f_glob v := by
  intro f_glob
  have hf_leg : G.IsLegalPositionalStrategy p f_glob := fun v hown ↦ by
    by_cases hv : v ∈ W
    · simpa [f_glob, hv] using (hf.2.1 v hv hown).1
    · simpa [f_glob, hv] using TurnArena.defaultPositionalStrategy_mem (hSink v)
  refine ⟨hf_leg, fun v hv ↦ ⟨hf_leg, fun play h0 hplay hfol ↦ ?_⟩⟩
  exact hf.2.2.2 play (h0 ▸ hv) (fun n ↦ ⟨hplay n, trivial⟩) fun n hn hown ↦ by
    simpa [f_glob, hn] using hfol n hown

/-- Zielonka's Positional Determinacy Theorem: every finite sink-free two-player turn-based parity
game is uniformly positionally determined. -/
theorem isPositionallyDetermined_of_finite [Finite V] (G : ParityGame V) (hSink : G.IsSinkFree) :
    G.IsPositionallyDetermined := by
  classical
  obtain ⟨We, Wa, fe, fa, hu, _, hfe, hfa⟩ :=
    G.exists_zielonka_partition Set.finite_univ hSink.isSubarena_univ
  obtain ⟨hfe_leg, hfe_win⟩ := extend_isWinningPositionalStrategyIn_univ hSink hfe
  obtain ⟨hfa_leg, hfa_win⟩ := extend_isWinningPositionalStrategyIn_univ hSink hfa
  refine ⟨_, _, hfe_leg, hfa_leg, fun v ↦ ?_⟩
  rcases (hu.symm ▸ trivial : v ∈ We ∪ Wa) with hvE | hvA
  · exact Or.inl (hfe_win v hvE)
  · exact Or.inr (hfa_win v hvA)

/-- On any finite sink-free parity game, Eve wins from `v` via a general strategy iff Eve wins from
`v` via a positional (memoryless) strategy. -/
theorem eveWinsFrom_iff_eveWinsPositionallyFrom_of_finite [Finite V] {G : ParityGame V}
    (hSink : G.IsSinkFree) (v : V) :
    G.EveWinsFrom v ↔ G.EveWinsPositionallyFrom v :=
  (G.isPositionallyDetermined_of_finite hSink).eveWinsFrom_iff_eveWinsPositionallyFrom v

/-- On any finite sink-free parity game, Adam wins from `v` via a general strategy iff Adam wins
from `v` via a positional (memoryless) strategy. -/
theorem adamWinsFrom_iff_adamWinsPositionallyFrom_of_finite [Finite V] {G : ParityGame V}
    (hSink : G.IsSinkFree) (v : V) :
    G.AdamWinsFrom v ↔ G.AdamWinsPositionallyFrom v := by
  refine ⟨fun ha ↦ ?_, AdamWinsPositionallyFrom.adamWinsFrom⟩
  obtain ⟨_, g, _, _, hfg⟩ := G.isPositionallyDetermined_of_finite hSink
  rcases hfg v with hfv | hgv
  · exact False.elim (G.not_eveWinsFrom_and_adamWinsFrom v ⟨⟨_, hfv.isWinningStrategyFrom⟩, ha⟩)
  · exact ⟨g, hgv⟩

/-- Determinacy dichotomy on finite sink-free parity games: Eve wins from `v` iff Adam does not win
from `v`. -/
theorem eveWinsFrom_iff_not_adamWinsFrom_of_finite [Finite V] {G : ParityGame V}
    (hSink : G.IsSinkFree) (v : V) :
    G.EveWinsFrom v ↔ ¬ G.AdamWinsFrom v :=
  (G.isPositionallyDetermined_of_finite hSink).eveWinsFrom_iff_not_adamWinsFrom v

/-- Exact characterization of the first component of `G.zielonkaFinset Finset.univ` as Eve's
winning region on a finite sink-free parity game. -/
theorem mem_zielonkaFinset_univ_fst_iff [Fintype V] [DecidableEq V] {G : ParityGame V}
    [DecidableRel fun u v ↦ v ∈ G.succs u] (hSink : G.IsSinkFree) (v : V) :
    v ∈ (G.zielonkaFinset Finset.univ).1 ↔ G.EveWinsFrom v := by
  have hSub : G.IsSubarena (↑(Finset.univ : Finset V) : Set V) := by
    simpa using hSink.isSubarena_univ
  have hu := G.zielonkaFinset_fst_union_snd Finset.univ
  obtain ⟨fe, hfe⟩ := G.exists_isWinningPositionalStrategyIn_eve_zielonkaFinset Finset.univ hSub
  obtain ⟨fa, hfa⟩ := G.exists_isWinningPositionalStrategyIn_adam_zielonkaFinset Finset.univ hSub
  rw [Finset.coe_univ] at hfe hfa
  refine ⟨fun hv ↦ ?_, fun heve ↦ ?_⟩
  · classical
    obtain ⟨_, hfe_win⟩ := extend_isWinningPositionalStrategyIn_univ hSink hfe
    exact EveWinsPositionallyFrom.eveWinsFrom ⟨_, hfe_win v hv⟩
  · by_contra hnot
    have hv2 : v ∈ (G.zielonkaFinset Finset.univ).2 :=
      (Finset.mem_union.mp (hu.symm ▸ Finset.mem_univ v)).resolve_left hnot
    classical
    obtain ⟨_, hfa_win⟩ := extend_isWinningPositionalStrategyIn_univ hSink hfa
    exact G.not_eveWinsFrom_and_adamWinsFrom v
      ⟨heve, AdamWinsPositionallyFrom.adamWinsFrom ⟨_, hfa_win v hv2⟩⟩

/-- Exact characterization of the second component of `G.zielonkaFinset Finset.univ` as Adam's
winning region on a finite sink-free parity game. -/
theorem mem_zielonkaFinset_univ_snd_iff [Fintype V] [DecidableEq V] {G : ParityGame V}
    [DecidableRel fun u v ↦ v ∈ G.succs u] (hSink : G.IsSinkFree) (v : V) :
    v ∈ (G.zielonkaFinset Finset.univ).2 ↔ G.AdamWinsFrom v := by
  have hu := G.zielonkaFinset_fst_union_snd Finset.univ
  have hd := G.disjoint_zielonkaFinset Finset.univ
  have hiff : v ∈ (G.zielonkaFinset Finset.univ).2 ↔ v ∉ (G.zielonkaFinset Finset.univ).1 :=
    ⟨fun hv2 hv1 ↦ Finset.disjoint_left.mp hd hv1 hv2,
     fun hnot1 ↦ (Finset.mem_union.mp (hu.symm ▸ Finset.mem_univ v)).resolve_left hnot1⟩
  rw [hiff, G.mem_zielonkaFinset_univ_fst_iff hSink,
    G.eveWinsFrom_iff_not_adamWinsFrom_of_finite hSink, not_not]

/-- Computable decision procedure for `G.EveWinsFrom v` on a finite sink-free parity game via
`zielonkaFinset`. -/
@[instance_reducible]
def decidableEveWinsFrom [Fintype V] [DecidableEq V] {G : ParityGame V}
    [DecidableRel fun u v ↦ v ∈ G.succs u] (hSink : G.IsSinkFree) (v : V) :
    Decidable (G.EveWinsFrom v) :=
  decidable_of_iff (v ∈ (G.zielonkaFinset Finset.univ).1)
    (G.mem_zielonkaFinset_univ_fst_iff hSink v)

/-- Computable decision procedure for `G.AdamWinsFrom v` on a finite sink-free parity game via
`zielonkaFinset`. -/
@[instance_reducible]
def decidableAdamWinsFrom [Fintype V] [DecidableEq V] {G : ParityGame V}
    [DecidableRel fun u v ↦ v ∈ G.succs u] (hSink : G.IsSinkFree) (v : V) :
    Decidable (G.AdamWinsFrom v) :=
  decidable_of_iff (v ∈ (G.zielonkaFinset Finset.univ).2)
    (G.mem_zielonkaFinset_univ_snd_iff hSink v)

/-- Parameterized exponential complexity bound of Zielonka's recursive solver: on any finite vertex
set `S` with `k = (S.image G.priority).card` distinct priorities, `G.zielonkaSteps S` is bounded by
`(S.card + 1) ^ (k + 2)` (polynomial in `S.card` for fixed priority count `k`, and
single-exponential in `k`). -/
theorem zielonkaSteps_le (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) :
    G.zielonkaSteps S ≤ (S.card + 1) ^ ((S.image G.priority).card + 2) := by
  suffices ∀ (n : ℕ) (U : Finset V), U.card = n →
      G.zielonkaSteps U ≤ (U.card + 1) ^ ((U.image G.priority).card + 2) from this S.card S rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro U hcard
    by_cases hU : U.Nonempty
    · let c := (U.image G.priority).min' (hU.image G.priority)
      let p : ParityPlayer := if c % 2 = 0 then .eve else .adam
      let N := U.filter fun v ↦ G.priority v = c
      let A := G.finAttrIter p U N
      have hU'_lt : (U \ A).card < m := hcard ▸ G.card_sdiff_finAttrIter_min_lt hU
      have hU'_le : (U \ A).card + 1 ≤ U.card := by omega
      have hc_notMem : c ∉ (U \ A).image G.priority := by
        intro hc'
        obtain ⟨u, huSdiff, huc⟩ := Finset.mem_image.mp hc'
        have huU : u ∈ U := (Finset.mem_sdiff.mp huSdiff).1
        have huA : u ∈ A := G.inter_subset_finAttrIter p U N
          (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨huU, huc⟩, huU⟩)
        exact (Finset.mem_sdiff.mp huSdiff).2 huA
      have hP_lt : ((U \ A).image G.priority).card < (U.image G.priority).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.image_subset_image Finset.sdiff_subset,
           fun heq ↦ hc_notMem (heq ▸ Finset.min'_mem (U.image G.priority) _)⟩)
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (U.image G.priority).card = d + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Finset.Nonempty.card_pos (hU.image G.priority)).ne'
      have h1_bound : G.zielonkaSteps (U \ A) ≤ U.card ^ (d + 2) :=
        le_trans (ih (U \ A).card hU'_lt (U \ A) rfl)
          (le_trans (Nat.pow_le_pow_left hU'_le _)
            (Nat.pow_le_pow_right (Finset.Nonempty.card_pos hU) (by omega)))
      have hRunSnd := congrArg Prod.snd (G.zielonkaRun_nonempty_eq hU rfl rfl rfl)
      rw [← zielonkaSteps_def] at hRunSnd
      let W_opp := playerRegion p.opp (G.zielonkaFinset (U \ A))
      by_cases hOpp : (W_opp ∩ U).Nonempty
      · let B := G.finAttrIter p.opp U W_opp
        have hU''_lt : (U \ B).card < m := hcard ▸ G.card_sdiff_finAttrIter_nonempty_lt p.opp hOpp
        have hU''_le : (U \ B).card + 1 ≤ U.card := by omega
        have hP2_le : ((U \ B).image G.priority).card ≤ d + 1 :=
          hd ▸ Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
        have h2_bound : G.zielonkaSteps (U \ B) ≤ U.card ^ (d + 3) :=
          le_trans (ih (U \ B).card hU''_lt (U \ B) rfl)
            (le_trans (Nat.pow_le_pow_left hU''_le _)
              (Nat.pow_le_pow_right (Finset.Nonempty.card_pos hU) (by omega)))
        have hStepEq : G.zielonkaSteps U =
            (2 * U.card + 1) + G.zielonkaSteps (U \ A) + G.zielonkaSteps (U \ B) := by
          simpa [c, p, N, A, W_opp, B, hOpp] using hRunSnd
        rw [hStepEq, hd]
        exact le_trans (Nat.add_le_add (Nat.add_le_add_left h1_bound _) h2_bound)
          (zielonka_pow_step_ineq U.card d)
      · have hStepEq : G.zielonkaSteps U = (U.card + 1) + G.zielonkaSteps (U \ A) := by
          simpa [c, p, N, A, W_opp, hOpp] using hRunSnd
        rw [hStepEq, hd]
        have hle0 : (U.card + 1) + G.zielonkaSteps (U \ A) ≤
            (2 * U.card + 1) + U.card ^ (d + 2) + U.card ^ (d + 3) := by omega
        exact le_trans hle0 (zielonka_pow_step_ineq U.card d)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hU; simp

/-- If all priorities on `S` lie in `{0, ..., d - 1}`, then `G.zielonkaSteps S` is bounded by
`(S.card + 1) ^ (d + 2)`. -/
theorem zielonkaSteps_le_of_priority_lt (G : ParityGame V) [DecidableEq V]
    [DecidableRel fun u v ↦ v ∈ G.succs u] (S : Finset V) {d : ℕ}
    (hd : ∀ v ∈ S, G.priority v < d) :
    G.zielonkaSteps S ≤ (S.card + 1) ^ (d + 2) := by
  have hsub : S.image G.priority ⊆ Finset.range d := fun c hc ↦ by
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hc; exact Finset.mem_range.mpr (hd v hvS)
  have hcard : (S.image G.priority).card ≤ d := by simpa using Finset.card_le_card hsub
  exact le_trans (G.zielonkaSteps_le S)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right hcard 2))

end ParityGame
