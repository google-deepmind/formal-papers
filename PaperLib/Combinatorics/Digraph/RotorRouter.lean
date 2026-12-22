module

public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Rotor-Router Walks on Strongly Connected Finite Digraphs

This module develops deterministic rotor-router (Eulerian walker / Propp machine) dynamics on
finite directed graphs (`Digraph V`, permitting self-loops) on universe-polymorphic vertex types:

1. **Positive degree in strongly connected digraphs**:
   `Digraph.IsStronglyConnected.outDegree_pos` and `Digraph.IsStronglyConnected.inDegree_pos`,
   deduced directly from cut expansion (`Digraph.IsStronglyConnected.exists_adj_mem_notMem`)
   without assuming looplessness.
2. **Port orderings, rotor configurations, and cover-time bound**:
   `Digraph.OutNeighborOrdering`, `Digraph.RotorPtr`, `Digraph.rotorCoverBound`
   (`Digraph.rotorCoverBound`, `|V| · ∏ v, d⁺(v)`), `Digraph.rotorStep`, and `Digraph.rotorRun`,
   together with evaluation, arc-traversal, and time-additivity APIs, eventual periodicity
   (`Digraph.rotorRun_eventually_periodic`), and universal vertex-visitation bounds
   (`Digraph.IsStronglyConnected.rotorRun_visits_all` and
   `Digraph.IsStronglyConnected.rotorRun_visits_all_from`) proved via the periodic-cycle closure
   argument.
3. **Computational adjacency-list bridge, sharpness, and quadratic lower bound**:
   `Digraph.rotorStepList`, `Digraph.rotorRunList`, `Digraph.outNeighborOrderingOfList`, and the
   exact simulation bridge `Digraph.rotorRunList_eq_rotorRun`; sharpness on a directed `3`-cycle on
   `Fin 3` (`Digraph.exists_fin_three_rotorRun_visits_all_le_two`); and a `6`-vertex `16`-arc
   strongly connected loopless witness refuting the quadratic `m²` cover-time conjecture
   (`Digraph.exists_stronglyConnected_rotorRun_coverTime_gt_arcCount_sq`).

## Main declarations

- `Digraph.IsStronglyConnected.outDegree_pos`, `Digraph.IsStronglyConnected.inDegree_pos`
- `Digraph.OutNeighborOrdering`, `Digraph.RotorPtr`, `Digraph.rotorCoverBound`,
  `Digraph.rotorStep`, `Digraph.rotorRun`
- `Digraph.rotorRun_eventually_periodic`, `Digraph.IsStronglyConnected.rotorRun_visits_all`,
  `Digraph.IsStronglyConnected.rotorRun_visits_all_from`
- `Digraph.rotorStepList`, `Digraph.rotorRunList`, `Digraph.outNeighborOrderingOfList`,
  `Digraph.rotorRunList_eq_rotorRun`
- `Digraph.exists_fin_three_rotorRun_visits_all_le_two`,
  `Digraph.exists_stronglyConnected_rotorRun_coverTime_gt_arcCount_sq`

## References

* Apostolos I. Rikos, Themistoklis Charalambous, Karl H. Johansson, Christoforos N. Hadjicostis,
  *Distributed Event-Triggered Algorithms for Finite-Time Privacy-Preserving Quantized Average
  Consensus*, arXiv:2102.06778 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

open Function

section Degrees

variable {V : Type*}

/-- Every vertex in a strongly connected digraph on a nontrivial finite vertex type has positive
outdegree. -/
theorem IsStronglyConnected.outDegree_pos [Fintype V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) : 0 < D.outDegree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  have hnu : ({v} : Set V) ≠ Set.univ := fun h ↦
    hw (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ w))
  obtain ⟨u, hu, z, -, hadj⟩ := hD.exists_adj_mem_notMem (Set.singleton_nonempty v) hnu
  rw [Set.mem_singleton_iff] at hu
  subst hu
  exact outDegree_pos_iff.mpr ⟨z, hadj⟩

/-- Every vertex in a strongly connected digraph on a nontrivial finite vertex type has positive
indegree. -/
theorem IsStronglyConnected.inDegree_pos [Fintype V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) : 0 < D.inDegree v :=
  outDegree_reverse D v ▸ hD.reverse.outDegree_pos v

end Degrees

section RotorModel

variable {V : Type*}

/-- A cyclic ordering of the out-neighborhood at every vertex `v` of a finite digraph `D`,
expressed as an equivalence `Fin (D.outDegree v) ≃ D.outNeighborSet v`. -/
abbrev OutNeighborOrdering (D : Digraph V) [Fintype V] :=
  ∀ v : V, Fin (D.outDegree v) ≃ D.outNeighborSet v

/-- A rotor pointer configuration assigning a current port index `Fin (D.outDegree v)` to every
vertex `v` of a finite digraph `D`. -/
abbrev RotorPtr (D : Digraph V) [Fintype V] :=
  ∀ v : V, Fin (D.outDegree v)

/-- The total number `|V| · ∏ v, d⁺(v)` of rotor-router states `(v, ptr)` on a finite digraph `D`.
-/
noncomputable def rotorCoverBound (D : Digraph V) [Fintype V] : ℕ :=
  Fintype.card V * ∏ v : V, D.outDegree v

/-- Definitional unfolding of `Digraph.rotorCoverBound`. -/
lemma rotorCoverBound_def (D : Digraph V) [Fintype V] :
    D.rotorCoverBound = Fintype.card V * ∏ v : V, D.outDegree v := by rfl

/-- One deterministic rotor-router step on `D` with port ordering `P`: from `(v, ptr)`, the
walker moves along port `ptr v` to `(P v (ptr v)).1`, while `ptr` advances cyclically modulo
`D.outDegree v` at `v` and stays unchanged at every `w ≠ v`. -/
noncomputable def rotorStep [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s : V × D.RotorPtr) : V × D.RotorPtr :=
  ((P s.1 (s.2 s.1)).val,
    Function.update s.2 s.1 ⟨((s.2 s.1).val + 1) % D.outDegree s.1, Nat.mod_lt _ (s.2 s.1).pos⟩)

/-- Definitional unfolding of `Digraph.rotorStep`. -/
lemma rotorStep_def [Fintype V] [DecidableEq V] {D : Digraph V} (P : D.OutNeighborOrdering)
    (s : V × D.RotorPtr) :
    D.rotorStep P s =
      ((P s.1 (s.2 s.1)).val,
        Function.update s.2 s.1
          ⟨((s.2 s.1).val + 1) % D.outDegree s.1, Nat.mod_lt _ (s.2 s.1).pos⟩) := by rfl

/-- The walker vertex after one rotor step `D.rotorStep P s` is `(P s.1 (s.2 s.1)).1`. -/
@[simp] theorem rotorStep_fst [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s : V × D.RotorPtr) :
    (D.rotorStep P s).1 = (P s.1 (s.2 s.1)).val := by rfl

/-- At the occupied vertex `s.1`, `D.rotorStep P s` increments the pointer modulo `D.outDegree s.1`.
-/
@[simp] theorem rotorStep_snd_self [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s : V × D.RotorPtr) :
    (D.rotorStep P s).2 s.1 =
      ⟨((s.2 s.1).val + 1) % D.outDegree s.1, Nat.mod_lt _ (s.2 s.1).pos⟩ := by
  simp [rotorStep_def]

/-- At any vertex `w ≠ s.1`, `D.rotorStep P s` leaves the rotor pointer unchanged. -/
@[simp] theorem rotorStep_snd_of_ne [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s : V × D.RotorPtr) {w : V} (hw : w ≠ s.1) :
    (D.rotorStep P s).2 w = s.2 w := by
  simp [rotorStep_def, Function.update_of_ne hw]

/-- Every rotor-router step traverses a directed arc of `D`. -/
theorem adj_rotorStep_fst [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s : V × D.RotorPtr) :
    D.Adj s.1 (D.rotorStep P s).1 :=
  mem_outNeighborSet_iff.mp (P s.1 (s.2 s.1)).property

/-- The rotor-router state after `t` steps from initial state `s₀`. -/
noncomputable def rotorRun [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (t : ℕ) : V × D.RotorPtr :=
  (D.rotorStep P)^[t] s₀

/-- Definitional unfolding of `Digraph.rotorRun`. -/
lemma rotorRun_def [Fintype V] [DecidableEq V] {D : Digraph V} (P : D.OutNeighborOrdering)
    (s₀ : V × D.RotorPtr) (t : ℕ) :
    D.rotorRun P s₀ t = (D.rotorStep P)^[t] s₀ := by rfl

/-- At time `0`, `D.rotorRun P s₀ 0` equals the initial state `s₀`. -/
@[simp] theorem rotorRun_zero [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) :
    D.rotorRun P s₀ 0 = s₀ := by rfl

/-- Step recurrence for `D.rotorRun`. -/
@[simp] theorem rotorRun_succ [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (t : ℕ) :
    D.rotorRun P s₀ (t + 1) = D.rotorStep P (D.rotorRun P s₀ t) :=
  iterate_succ_apply' (D.rotorStep P) t s₀

/-- Time-additivity of `D.rotorRun`. -/
theorem rotorRun_add [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (t₁ t₂ : ℕ) :
    D.rotorRun P s₀ (t₁ + t₂) = D.rotorRun P (D.rotorRun P s₀ t₁) t₂ := by
  rw [rotorRun_def, rotorRun_def, rotorRun_def, add_comm t₁ t₂, iterate_add_apply]

/-- Consecutive vertices along a rotor-router run form a directed arc of `D`. -/
theorem adj_rotorRun_fst [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (t : ℕ) :
    D.Adj (D.rotorRun P s₀ t).1 (D.rotorRun P s₀ (t + 1)).1 := by
  rw [rotorRun_succ]
  exact D.adj_rotorStep_fst P (D.rotorRun P s₀ t)

end RotorModel

section CoverBound

variable {V : Type*}

private lemma card_state_eq_rotorCoverBound [Fintype V] [DecidableEq V] (D : Digraph V) :
    Fintype.card (V × D.RotorPtr) = D.rotorCoverBound := by
  rw [rotorCoverBound_def, Fintype.card_prod, Fintype.card_pi]
  simp

/-- By the pigeonhole principle on the finite state space `V × D.RotorPtr`, any rotor-router walk
repeats a state within `D.rotorCoverBound` steps. -/
theorem rotorRun_eventually_periodic [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) :
    ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ t₂ ≤ D.rotorCoverBound ∧ D.rotorRun P s₀ t₁ = D.rotorRun P s₀ t₂ := by
  have hlt : Fintype.card (V × D.RotorPtr) < Fintype.card (Fin (D.rotorCoverBound + 1)) := by
    rw [card_state_eq_rotorCoverBound, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hne, hij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (D.rotorCoverBound +
        1) ↦ D.rotorRun P s₀ k.val)
      hlt
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact ⟨i.val, j.val, h1, Nat.lt_succ_iff.mp j.isLt, hij⟩
  · exact (hne (Fin.ext h1)).elim
  · exact ⟨j.val, i.val, h1, Nat.lt_succ_iff.mp i.isLt, hij.symm⟩

private noncomputable def visitCount [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (u : V) (t₁ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => visitCount P s₀ u t₁ k + if (D.rotorRun P s₀ (t₁ + k)).1 = u then 1 else 0

private lemma visitCount_zero [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (u : V) (t₁ : ℕ) :
    visitCount P s₀ u t₁ 0 = 0 := by rfl

private lemma visitCount_succ [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (u : V) (t₁ k : ℕ) :
    visitCount P s₀ u t₁ (k + 1) =
      visitCount P s₀ u t₁ k + if (D.rotorRun P s₀ (t₁ + k)).1 = u then 1 else 0 := by rfl

private lemma visitCount_step_cases [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (u : V) (t₁ k : ℕ) :
    visitCount P s₀ u t₁ (k + 1) = visitCount P s₀ u t₁ k ∨
      visitCount P s₀ u t₁ (k + 1) = visitCount P s₀ u t₁ k + 1 := by
  by_cases h : (D.rotorRun P s₀ (t₁ + k)).1 = u <;> simp [visitCount_succ, h]

private lemma visitCount_pos_of_mem [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (u : V) (t₁ : ℕ) :
    ∀ {m k : ℕ}, m < k → (D.rotorRun P s₀ (t₁ + m)).1 = u → 0 < visitCount P s₀ u t₁ k
  | _, 0, hmk, _ => (Nat.not_lt_zero _ hmk).elim
  | m, k + 1, hmk, hu => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt | rfl
    · have ih := visitCount_pos_of_mem P s₀ u t₁ hlt hu
      rw [visitCount_succ]
      omega
    · simp [visitCount_succ, hu]

private lemma ptr_val_add_visitCount [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (s₀ : V × D.RotorPtr) (u : V) (t₁ : ℕ) :
    ∀ k : ℕ, ((D.rotorRun P s₀ (t₁ + k)).2 u).val =
      (((D.rotorRun P s₀ t₁).2 u).val + visitCount P s₀ u t₁ k) % D.outDegree u
  | 0 => by
    simp [visitCount_zero, Nat.mod_eq_of_lt ((D.rotorRun P s₀ t₁).2 u).isLt]
  | k + 1 => by
    have ih := ptr_val_add_visitCount P s₀ u t₁ k
    rw [← add_assoc, rotorRun_succ, visitCount_succ]
    split_ifs with h
    · conv_lhs => rw [← h, rotorStep_snd_self]
      dsimp only
      rw [h, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    · rw [rotorStep_snd_of_ne P _ (Ne.symm h), ih, add_zero]

private lemma exists_unit_step_eq (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hstep : ∀ k, f (k + 1) = f k ∨ f (k + 1) = f k + 1) :
    ∀ {k₂ j : ℕ}, j < f k₂ → ∃ k < k₂, f k = j ∧ f (k + 1) = j + 1
  | 0, _, hj => by omega
  | k₂ + 1, j, hj => by
    by_cases hprev : j < f k₂
    · obtain ⟨k, hk, h1, h2⟩ := exists_unit_step_eq f hf0 hstep hprev
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · refine ⟨k₂, Nat.lt_succ_self _, ?_⟩
      rcases hstep k₂ with h | h <;> omega

private lemma dvd_of_add_mod_eq_self {a m d : ℕ} (ha : a < d) (h : (a + m) % d = a) : d ∣ m := by
  have hmod : a + m ≡ a + 0 [MOD d] := by
    change (a + m) % d = (a + 0) % d
    rw [h, add_zero, Nat.mod_eq_of_lt ha]
  exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' a hmod)

/-- In a strongly connected finite digraph, a rotor-router walk from any initial state visits
every vertex within `D.rotorCoverBound` steps. -/
theorem IsStronglyConnected.rotorRun_visits_all [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    (s₀ : V × D.RotorPtr) (w : V) :
    ∃ t ≤ D.rotorCoverBound, (D.rotorRun P s₀ t).1 = w := by
  obtain ⟨t₁, t₂, htlt, htle, heq⟩ := rotorRun_eventually_periodic P s₀
  let S : Set V := {x | ∃ t, t₁ ≤ t ∧ t < t₂ ∧ (D.rotorRun P s₀ t).1 = x}
  have hS_ne : S.Nonempty := ⟨(D.rotorRun P s₀ t₁).1, t₁, le_rfl, htlt, rfl⟩
  have hS_closed : ∀ u ∈ S, ∀ v, D.Adj u v → v ∈ S := by
    rintro u ⟨t, ht1, ht2, rfl⟩ v hadj
    set k₂ := t₂ - t₁
    have hk₂_add : t₁ + k₂ = t₂ := Nat.add_sub_of_le (le_of_lt htlt)
    have hpos : 0 < visitCount P s₀ (D.rotorRun P s₀ t).1 t₁ k₂ := by
      refine visitCount_pos_of_mem P s₀ _ t₁ (m := t - t₁) (by omega) ?_
      rw [Nat.add_sub_of_le ht1]
    have hptr_eq : ((D.rotorRun P s₀ (t₁ + k₂)).2 (D.rotorRun P s₀ t).1).val =
        ((D.rotorRun P s₀ t₁).2 (D.rotorRun P s₀ t).1).val := by
      rw [hk₂_add, ← heq]
    set u₀ := (D.rotorRun P s₀ t).1
    set d := D.outDegree u₀
    set a₀ := ((D.rotorRun P s₀ t₁).2 u₀).val
    have ha₀_lt : a₀ < d := ((D.rotorRun P s₀ t₁).2 u₀).isLt
    have hdvd : d ∣ visitCount P s₀ u₀ t₁ k₂ := by
      apply dvd_of_add_mod_eq_self ha₀_lt
      rw [← ptr_val_add_visitCount P s₀ u₀ t₁ k₂, hptr_eq]
    have hle_visits : d ≤ visitCount P s₀ u₀ t₁ k₂ := Nat.le_of_dvd hpos hdvd
    let p : Fin d := (P u₀).symm (⟨v, mem_outNeighborSet_iff.mpr hadj⟩)
    let j : ℕ := (p.val + d - a₀) % d
    have hj_lt : j < d := Nat.mod_lt _ (Nat.zero_lt_of_lt ha₀_lt)
    have hj_lt_vis : j < visitCount P s₀ u₀ t₁ k₂ := lt_of_lt_of_le hj_lt hle_visits
    obtain ⟨k, hk_lt, hvk, hvk1⟩ :=
      exists_unit_step_eq (visitCount P s₀ u₀ t₁) rfl
        (visitCount_step_cases P s₀ u₀ t₁) hj_lt_vis
    have hcur : (D.rotorRun P s₀ (t₁ + k)).1 = u₀ := by
      by_contra hne
      have hsame : visitCount P s₀ u₀ t₁ (k + 1) = visitCount P s₀ u₀ t₁ k := by
        simp [visitCount_succ, hne]
      omega
    have hptr_val : ((D.rotorRun P s₀ (t₁ + k)).2 u₀).val = p.val := by
      rw [ptr_val_add_visitCount, hvk]
      have hmod : (a₀ + (p.val + d - a₀) % d) % d = p.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_sub_of_le (le_trans (le_of_lt ha₀_lt) (Nat.le_add_left _ _)),
          Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
      exact hmod
    have hstep_eq : ∀ (x : V) (_ : x = u₀) (ptr : D.RotorPtr),
        (ptr u₀).val = p.val → (P x (ptr x)).val = v := by
      rintro _ rfl ptr hval
      have hptr : ptr u₀ = p := Fin.ext hval
      rw [hptr]
      exact congrArg Subtype.val
        (Equiv.apply_symm_apply (P u₀) ⟨v, mem_outNeighborSet_iff.mpr hadj⟩)
    have hnext : (D.rotorRun P s₀ (t₁ + k + 1)).1 = v := by
      rw [rotorRun_succ, rotorStep_fst]
      exact hstep_eq _ hcur _ hptr_val
    have hlt_t₂ : t₁ + k + 1 ≤ t₂ := by omega
    rcases lt_or_eq_of_le hlt_t₂ with hlt' | heq'
    · exact ⟨t₁ + k + 1, by omega, hlt', hnext⟩
    · refine ⟨t₁, le_rfl, htlt, ?_⟩
      rw [heq, ← heq']
      exact hnext
  have hS_univ : S = Set.univ := by
    by_contra hnu
    obtain ⟨u, hu, v, hv, hadj⟩ := hD.exists_adj_mem_notMem hS_ne hnu
    exact hv (hS_closed u hu v hadj)
  have hwS : w ∈ S := hS_univ ▸ Set.mem_univ w
  obtain ⟨t, -, ht2, hwt⟩ := hwS
  exact ⟨t, le_trans (le_of_lt ht2) htle, hwt⟩

/-- From any starting step `k`, a rotor-router walk in a strongly connected finite digraph visits
every vertex `w` at some step `t` with `k ≤ t ≤ k + D.rotorCoverBound`. -/
theorem IsStronglyConnected.rotorRun_visits_all_from [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    (s₀ : V × D.RotorPtr) (k : ℕ) (w : V) :
    ∃ t, k ≤ t ∧ t ≤ k + D.rotorCoverBound ∧ (D.rotorRun P s₀ t).1 = w := by
  obtain ⟨m, hm_le, hm_eq⟩ := hD.rotorRun_visits_all P (D.rotorRun P s₀ k) w
  refine ⟨k + m, Nat.le_add_right k m, Nat.add_le_add_left hm_le k, ?_⟩
  rw [rotorRun_add, hm_eq]

end CoverBound

section ListSimulation

variable {V : Type*}

/-- One computational step of the rotor-router walk driven by an adjacency-list map
`adjList : V → List V`. If `adjList s.1` is empty, the state is unchanged; otherwise the walker
moves to `(adjList s.1)[s.2 s.1 % (adjList s.1).length]` and advances `s.2 s.1` modulo
`(adjList s.1).length`. -/
def rotorStepList [DecidableEq V] (adjList : V → List V) (s : V × (V → ℕ)) : V × (V → ℕ) :=
  let outs := adjList s.1
  if h : 0 < outs.length then
    (outs[s.2 s.1 % outs.length]'(Nat.mod_lt _ h),
      Function.update s.2 s.1 ((s.2 s.1 + 1) % outs.length))
  else
    s

/-- Definitional unfolding of `Digraph.rotorStepList`. -/
lemma rotorStepList_def [DecidableEq V] (adjList : V → List V) (s : V × (V → ℕ)) :
    rotorStepList adjList s =
      let outs := adjList s.1
      if h : 0 < outs.length then
        (outs[s.2 s.1 % outs.length]'(Nat.mod_lt _ h),
          Function.update s.2 s.1 ((s.2 s.1 + 1) % outs.length))
      else
        s := by rfl

/-- Iterated computational rotor-router simulation for `t` steps along `adjList`. -/
def rotorRunList [DecidableEq V] (adjList : V → List V) (s₀ : V × (V → ℕ)) (t : ℕ) :
    V × (V → ℕ) :=
  (rotorStepList adjList)^[t] s₀

/-- Definitional unfolding of `Digraph.rotorRunList`. -/
lemma rotorRunList_def [DecidableEq V] (adjList : V → List V) (s₀ : V × (V → ℕ)) (t : ℕ) :
    rotorRunList adjList s₀ t = (rotorStepList adjList)^[t] s₀ := by rfl

/-- At time `0`, `rotorRunList` returns `s₀`. -/
@[simp] theorem rotorRunList_zero [DecidableEq V] (adjList : V → List V) (s₀ : V × (V → ℕ)) :
    rotorRunList adjList s₀ 0 = s₀ := by rfl

/-- Step recurrence for `rotorRunList`. -/
@[simp] theorem rotorRunList_succ [DecidableEq V] (adjList : V → List V) (s₀ : V × (V → ℕ))
    (t : ℕ) :
    rotorRunList adjList s₀ (t + 1) = rotorStepList adjList (rotorRunList adjList s₀ t) :=
  iterate_succ_apply' (rotorStepList adjList) t s₀

/-- Build an `OutNeighborOrdering` on `D` from a duplicate-free adjacency-list function
`adjList : V → List V` enumerating every out-neighborhood `D.outNeighborSet v`. -/
noncomputable def outNeighborOrderingOfList [Fintype V] (D : Digraph V) (adjList : V → List V)
    (hnodup : ∀ v : V, (adjList v).Nodup)
    (hmem : ∀ v w : V, w ∈ adjList v ↔ D.Adj v w) : D.OutNeighborOrdering := by
  classical
  intro v
  have hlen : (adjList v).length = D.outDegree v := by
    rw [outDegree_eq_card_filter, ← List.toFinset_card_of_nodup (hnodup v)]
    congr 1
    ext w
    simp [hmem]
  refine Equiv.ofBijective
    (fun i : Fin (D.outDegree v) ↦
      ⟨(adjList v)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm),
        (hmem v _).mp (List.getElem_mem _)⟩) ⟨?_, ?_⟩
  · intro i j hij
    have heq : (adjList v)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) =
        (adjList v)[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm) :=
      congrArg Subtype.val hij
    exact Fin.ext (((hnodup v).getElem_inj_iff).mp heq)
  · rintro ⟨w, hw⟩
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp ((hmem v w).mpr hw)
    exact ⟨⟨k, Nat.lt_of_lt_of_eq hk hlen⟩, Subtype.ext hkw⟩

/-- Whenever `adjList` realizes `(D, P)`—meaning `(adjList v).length = D.outDegree v` and the
`i`-th entry of `adjList v` equals `(P v i).1`—`rotorRunList` agrees step-for-step with
`D.rotorRun P` via `(s.1, fun v ↦ (s.2 v).val)`. -/
theorem rotorRunList_eq_rotorRun [Fintype V] [DecidableEq V] {D : Digraph V}
    (P : D.OutNeighborOrdering) (adjList : V → List V)
    (hlen : ∀ v : V, (adjList v).length = D.outDegree v)
    (helem : ∀ (v : V) (i : Fin (D.outDegree v)),
      (adjList v)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (hlen v).symm) = (P v i).val)
    (s₀ : V × D.RotorPtr) :
    ∀ t : ℕ, rotorRunList adjList (s₀.1, fun v ↦ (s₀.2 v).val) t =
      ((D.rotorRun P s₀ t).1, fun v ↦ ((D.rotorRun P s₀ t).2 v).val)
  | 0 => by rfl
  | t + 1 => by
    rw [rotorRunList_succ, rotorRunList_eq_rotorRun P adjList hlen helem s₀ t, rotorRun_succ]
    set s := D.rotorRun P s₀ t
    have hpos : 0 < (adjList s.1).length := by
      rw [hlen]
      exact (s.2 s.1).pos
    have hmod_lt : (s.2 s.1).val % (adjList s.1).length = (s.2 s.1).val := by
      rw [hlen]
      exact Nat.mod_eq_of_lt (s.2 s.1).isLt
    rw [rotorStepList_def]
    dsimp only
    split_ifs
    refine Prod.ext ?_ (funext fun w ↦ ?_)
    · simp_rw [hmod_lt]
      exact helem s.1 (s.2 s.1)
    · by_cases hw : w = s.1
      · subst hw
        simp [Function.update_self, hlen]
      · simp [Function.update_of_ne hw, rotorStep_snd_of_ne P s hw]

end ListSimulation

section Witnesses

private def rotorThreeCycle : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

private lemma rotorThreeCycle_isLoopless : rotorThreeCycle.IsLoopless := by
  intro v
  fin_cases v <;> simp [rotorThreeCycle]

private lemma rotorThreeCycle_isStronglyConnected : rotorThreeCycle.IsStronglyConnected := by
  have h01 : Relation.ReflTransGen rotorThreeCycle.Adj 0 1 :=
    Relation.ReflTransGen.single (by simp [rotorThreeCycle])
  have h12 : Relation.ReflTransGen rotorThreeCycle.Adj 1 2 :=
    Relation.ReflTransGen.single (by simp [rotorThreeCycle])
  have h20 : Relation.ReflTransGen rotorThreeCycle.Adj 2 0 :=
    Relation.ReflTransGen.single (by simp [rotorThreeCycle])
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact h01
  · exact h01.trans h12
  · exact h12.trans h20
  · exact .refl
  · exact h12
  · exact h20
  · exact h20.trans h01
  · exact .refl

/-- Positive sharpness witness on `Fin 3`: in a directed `3`-cycle, every rotor-router walk visits
every vertex within `2` steps. -/
theorem exists_fin_three_rotorRun_visits_all_le_two :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧
      ∀ (P : D.OutNeighborOrdering) (s₀ : Fin 3 × D.RotorPtr) (w : Fin 3),
        ∃ t ≤ 2, (D.rotorRun P s₀ t).1 = w := by
  refine ⟨rotorThreeCycle, rotorThreeCycle_isLoopless, rotorThreeCycle_isStronglyConnected, ?_⟩
  have hsucc : ∀ u v : Fin 3, rotorThreeCycle.Adj u v →
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) :=
    fun _ _ h ↦ h
  intro P s₀ w
  have hadj1 := rotorThreeCycle.adj_rotorRun_fst P s₀ 0
  have hadj2 := rotorThreeCycle.adj_rotorRun_fst P s₀ 1
  simp only [rotorRun_zero] at hadj1
  rcases hsucc _ _ hadj1 with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
  · rcases hsucc _ _ hadj2 with ⟨h1, hs2⟩ | ⟨h1, hs2⟩ | ⟨h1, hs2⟩
    · rw [hs1] at h1; cases h1
    · fin_cases w
      · exact ⟨0, by omega, hs0⟩
      · exact ⟨1, by omega, hs1⟩
      · exact ⟨2, by omega, hs2⟩
    · rw [hs1] at h1; cases h1
  · rcases hsucc _ _ hadj2 with ⟨h1, hs2⟩ | ⟨h1, hs2⟩ | ⟨h1, hs2⟩
    · rw [hs1] at h1; cases h1
    · rw [hs1] at h1; cases h1
    · fin_cases w
      · exact ⟨2, by omega, hs2⟩
      · exact ⟨0, by omega, hs0⟩
      · exact ⟨1, by omega, hs1⟩
  · rcases hsucc _ _ hadj2 with ⟨h1, hs2⟩ | ⟨h1, hs2⟩ | ⟨h1, hs2⟩
    · fin_cases w
      · exact ⟨1, by omega, hs1⟩
      · exact ⟨2, by omega, hs2⟩
      · exact ⟨0, by omega, hs0⟩
    · rw [hs1] at h1; cases h1
    · rw [hs1] at h1; cases h1

private def cliqueSink0Adj : Fin 6 → List (Fin 6)
  | 0 => [1]
  | 1 => [0, 2]
  | 2 => [0, 1, 3]
  | 3 => [0, 1, 2, 4]
  | 4 => [0, 1, 2, 3, 5]
  | 5 => [0]

private def cliqueSink0 : Digraph (Fin 6) where
  Adj u v := v ∈ cliqueSink0Adj u

private instance instDecidableRelCliqueSink0 : DecidableRel cliqueSink0.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ cliqueSink0Adj u))

private lemma cliqueSink0_adj_iff (u v : Fin 6) : cliqueSink0.Adj u v ↔ v ∈ cliqueSink0Adj u :=
  .rfl

private lemma cliqueSink0_nodup : ∀ v : Fin 6, (cliqueSink0Adj v).Nodup := by
  intro v
  fin_cases v <;> decide

private lemma cliqueSink0_isLoopless : cliqueSink0.IsLoopless := by
  intro v
  fin_cases v <;> decide

private lemma cliqueSink0_adj_of_succ :
    ∀ a b : Fin 6, (a.val + 1) % 6 = b.val → cliqueSink0.Adj a b := by
  decide

private lemma cliqueSink0_reach_succ (a b : Fin 6) (hab : (a.val + 1) % 6 = b.val) :
    Relation.ReflTransGen cliqueSink0.Adj a b :=
  .single (cliqueSink0_adj_of_succ a b hab)

private lemma cliqueSink0_reach_add : ∀ k : ℕ, ∀ a : Fin 6,
    Relation.ReflTransGen cliqueSink0.Adj a ⟨(a.val + k) % 6, Nat.mod_lt _ (by omega)⟩
  | 0, a => by
    have : (⟨a.val % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [add_zero, this]
  | k + 1, a => by
    refine (cliqueSink0_reach_add k a).trans (cliqueSink0_reach_succ _ _ ?_)
    simp [Nat.add_assoc, Nat.mod_add_mod]

private lemma cliqueSink0_isStronglyConnected : cliqueSink0.IsStronglyConnected := by
  intro u v
  have hv : (⟨(u.val + (v.val + 6 - u.val)) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = v := by
    have hu := u.isLt
    have hv' := v.isLt
    have hmod : (u.val + (v.val + 6 - u.val)) % 6 = v.val := by omega
    exact Fin.ext hmod
  rw [← hv]
  exact cliqueSink0_reach_add (v.val + 6 - u.val) u

private lemma cliqueSink0_arcCount : cliqueSink0.arcCount = 16 := by
  rw [arcCount_eq_card_filter]
  decide

private structure State6 where
  v : Fin 6
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ

private def state6Decode (st : State6) : Fin 6 × (Fin 6 → ℕ) :=
  (st.v, ![st.p0, st.p1, st.p2, st.p3, st.p4, st.p5])

private def step6 (st : State6) : State6 :=
  match st.v with
  | 0 => ⟨1, 0, st.p1, st.p2, st.p3, st.p4, st.p5⟩
  | 1 =>
    let nxt : Fin 6 := if st.p1 % 2 = 0 then 0 else 2
    ⟨nxt, st.p0, (st.p1 + 1) % 2, st.p2, st.p3, st.p4, st.p5⟩
  | 2 =>
    let nxt : Fin 6 := match st.p2 % 3 with | 0 => 0 | 1 => 1 | _ => 3
    ⟨nxt, st.p0, st.p1, (st.p2 + 1) % 3, st.p3, st.p4, st.p5⟩
  | 3 =>
    let nxt : Fin 6 := match st.p3 % 4 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4
    ⟨nxt, st.p0, st.p1, st.p2, (st.p3 + 1) % 4, st.p4, st.p5⟩
  | 4 =>
    let nxt : Fin 6 := match st.p4 % 5 with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 5
    ⟨nxt, st.p0, st.p1, st.p2, st.p3, (st.p4 + 1) % 5, st.p5⟩
  | 5 => ⟨0, st.p0, st.p1, st.p2, st.p3, st.p4, 0⟩

private lemma state6Decode_step6 (st : State6) :
    state6Decode (step6 st) = rotorStepList cliqueSink0Adj (state6Decode st) := by
  rcases st with ⟨v, p0, p1, p2, p3, p4, p5⟩
  fin_cases v
  · refine Prod.ext (by simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj])
      (funext fun w ↦ ?_)
    fin_cases w <;> simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, Nat.mod_one]
  · have hm : p1 % 2 = 0 ∨ p1 % 2 = 1 := by omega
    rcases hm with h | h <;>
      · refine Prod.ext ?_ (funext fun w ↦ ?_)
        · simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
        · fin_cases w <;> simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
  · have hm : p2 % 3 = 0 ∨ p2 % 3 = 1 ∨ p2 % 3 = 2 := by omega
    rcases hm with h | h | h <;>
      · refine Prod.ext ?_ (funext fun w ↦ ?_)
        · simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
        · fin_cases w <;> simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
  · have hm : p3 % 4 = 0 ∨ p3 % 4 = 1 ∨ p3 % 4 = 2 ∨ p3 % 4 = 3 := by omega
    rcases hm with h | h | h | h <;>
      · refine Prod.ext ?_ (funext fun w ↦ ?_)
        · simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
        · fin_cases w <;> simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
  · have hm : p4 % 5 = 0 ∨ p4 % 5 = 1 ∨ p4 % 5 = 2 ∨ p4 % 5 = 3 ∨ p4 % 5 = 4 := by omega
    rcases hm with h | h | h | h | h <;>
      · refine Prod.ext ?_ (funext fun w ↦ ?_)
        · simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
        · fin_cases w <;> simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, h]
  · refine Prod.ext (by simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj])
      (funext fun w ↦ ?_)
    fin_cases w <;> simp [state6Decode, step6, rotorStepList_def, cliqueSink0Adj, Nat.mod_one]

private lemma state6Decode_iterate (st : State6) :
    ∀ t : ℕ, state6Decode (step6^[t] st) = rotorRunList cliqueSink0Adj (state6Decode st) t
  | 0 => rfl
  | t + 1 => by
    rw [iterate_succ_apply', rotorRunList_succ, state6Decode_step6, state6Decode_iterate st t]

private def safeN : ℕ → State6 → Option State6
  | 0, st => some st
  | n + 1, st => if st.v ≠ 5 then safeN n (step6 st) else none

private lemma safeN_spec : ∀ (n : ℕ) (st st' : State6),
    safeN n st = some st' → st' = step6^[n] st ∧ ∀ t < n, (step6^[t] st).v ≠ 5
  | 0, st, st', h => by
    simp only [safeN, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun t ht ↦ (Nat.not_lt_zero t ht).elim⟩
  | n + 1, st, st', h => by
    dsimp [safeN] at h
    split_ifs at h with hv
    obtain ⟨hst', hlt⟩ := safeN_spec n (step6 st) st' h
    refine ⟨by rw [hst', iterate_succ_apply], fun t ht ↦ ?_⟩
    rcases t with _ | t
    · exact hv
    · rw [iterate_succ_apply]
      exact hlt t (Nat.succ_lt_succ_iff.mp ht)

private def safe16 (st : State6) : Option State6 :=
  safeN 16 st

private lemma safe16_spec (st st' : State6) (h : safe16 st = some st') :
    st' = step6^[16] st ∧ ∀ t < 16, (step6^[t] st).v ≠ 5 :=
  safeN_spec 16 st st' h

private def safe16Mul : ℕ → State6 → Option State6
  | 0, st => some st
  | m + 1, st => (safe16 st).bind (safe16Mul m)

private lemma safe16Mul_spec : ∀ (m : ℕ) (st st' : State6),
    safe16Mul m st = some st' →
      st' = step6^[16 * m] st ∧ ∀ t < 16 * m, (step6^[t] st).v ≠ 5
  | 0, st, st', h => by
    simp only [safe16Mul, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun t ht ↦ (Nat.not_lt_zero t ht).elim⟩
  | m + 1, st, st', h => by
    dsimp [safe16Mul] at h
    cases h1 : safe16 st with
    | none => simp [h1] at h
    | some st1 =>
      rw [h1, Option.bind_some] at h
      obtain ⟨hst1, hlt1⟩ := safe16_spec st st1 h1
      obtain ⟨hst', hlt2⟩ := safe16Mul_spec m st1 st' h
      refine ⟨by rw [hst', hst1, ← iterate_add_apply, Nat.mul_succ], fun t ht ↦ ?_⟩
      by_cases ht16 : t < 16
      · exact hlt1 t ht16
      · have ht_sub : t - 16 < 16 * m := by omega
        have hgoal := hlt2 (t - 16) ht_sub
        rw [hst1, ← iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_not_lt ht16)] at hgoal
        exact hgoal

private def check256 (st : State6) : Bool :=
  match safe16Mul 16 st with
  | none => false
  | some st' => decide (st'.v ≠ 5)

private lemma check256_spec (st : State6) (h : check256 st = true) :
    ∀ t ≤ 256, (step6^[t] st).v ≠ 5 := by
  dsimp [check256] at h
  cases hmul : safe16Mul 16 st with
  | none => simp [hmul] at h
  | some st' =>
    rw [hmul] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hst', hlt⟩ := safe16Mul_spec 16 st st' hmul
    intro t ht
    rcases lt_or_eq_of_le ht with ht_lt | rfl
    · exact hlt t ht_lt
    · exact hst' ▸ h

private lemma check256_init : check256 ⟨0, 0, 0, 0, 0, 0, 0⟩ = true := by
  decide

/-- Counterexample to the quadratic `arcCount ^ 2` rotor-router cover-time conjecture: there
exists a loopless strongly connected digraph on `Fin 6` (with `16` arcs, so `arcCount ^ 2 = 256`)
and an out-neighbor ordering, initial state, and target vertex `w` not visited in the first
`arcCount ^ 2` steps. -/
theorem exists_stronglyConnected_rotorRun_coverTime_gt_arcCount_sq :
    ∃ D : Digraph (Fin 6), D.IsLoopless ∧ D.IsStronglyConnected ∧
      ∃ (P : D.OutNeighborOrdering) (s₀ : Fin 6 × D.RotorPtr) (w : Fin 6),
        ∀ t ≤ D.arcCount ^ 2, (D.rotorRun P s₀ t).1 ≠ w := by
  let P : cliqueSink0.OutNeighborOrdering :=
    cliqueSink0.outNeighborOrderingOfList cliqueSink0Adj cliqueSink0_nodup (fun _ _ ↦ Iff.rfl)
  have hdeg_pos : ∀ v : Fin 6, 0 < cliqueSink0.outDegree v :=
    fun v ↦ cliqueSink0_isStronglyConnected.outDegree_pos v
  let s₀ : Fin 6 × cliqueSink0.RotorPtr := (0, fun v ↦ ⟨0, hdeg_pos v⟩)
  refine ⟨cliqueSink0, cliqueSink0_isLoopless, cliqueSink0_isStronglyConnected, P, s₀, 5, ?_⟩
  rw [cliqueSink0_arcCount]
  have hlen : ∀ v : Fin 6, (cliqueSink0Adj v).length = cliqueSink0.outDegree v := by
    intro v
    rw [outDegree_eq_card_filter, ← List.toFinset_card_of_nodup (cliqueSink0_nodup v)]
    congr 1
    ext w
    simp [cliqueSink0_adj_iff]
  have helem : ∀ (v : Fin 6) (i : Fin (cliqueSink0.outDegree v)),
      (cliqueSink0Adj v)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (hlen v).symm) = (P v i).val :=
    fun _ _ ↦ rfl
  have hinit : state6Decode ⟨0, 0, 0, 0, 0, 0, 0⟩ = (s₀.1, fun v ↦ (s₀.2 v).val) := by
    refine Prod.ext rfl (funext fun v ↦ ?_)
    fin_cases v <;> rfl
  intro t ht h5
  have h6 : (step6^[t] ⟨0, 0, 0, 0, 0, 0, 0⟩).v ≠ 5 :=
    check256_spec ⟨0, 0, 0, 0, 0, 0, 0⟩ check256_init t (by simpa using ht)
  have hrun := rotorRunList_eq_rotorRun P cliqueSink0Adj hlen helem s₀ t
  have hdec := state6Decode_iterate ⟨0, 0, 0, 0, 0, 0, 0⟩ t
  rw [hinit, hrun] at hdec
  have hfst := congrArg Prod.fst hdec
  exact h6 (hfst.trans h5)

end Witnesses

end Digraph
