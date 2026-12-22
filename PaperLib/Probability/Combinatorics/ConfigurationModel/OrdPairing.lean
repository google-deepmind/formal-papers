module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.StubOrder
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Finset.Max

/-!
# Order-Driven Configuration Model Exploration and Reflection Bound

Deterministic exploration machine converting a linear stub ordering `ord : StubOrder d m` into a
configuration `configOfOrd hm v₀ ord : Configuration d`, with structural invariants, connected
component decomposition between component-completion ranks, and a deterministic reflection bound
relating excess awake stubs to the running minimum of the unperturbed active stub process.

## Main definitions

- `ExplorationState`, `nRem`, `activeCount`, `stepState`, `initState`, `runExplore`, `isPairStep`,
  `awakeMid`, `livingMid`, `isCompEnd`, `configOfOrd`, `unpertActive`, `excessAwake`,
  `excessStubs`, `excessAwakeMid`, `excessStubsMid`.

## Main results

- `runExplore_invariants`, `runExplore_end`, `runExplore_congr_prefix`, `partner_eq_of_paired`,
  `awakeMid_closed_of_isCompEnd`, `reachable_in_comp_interval`, `first_comp_subset_of_compEnd`,
  `comp_of_active_interval`, `active_eq_unpertActive_add_excess`, `excessStubs_reflection`,
  `excessStubs_first_comp`.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
-/

public section

open Finset
open ProbabilityTheory.ConfigurationModel

namespace PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 1. State and Deterministic Order-Driven Exploration Machine -/

/-- State of the deterministic stub-exploration machine for a degree sequence `d : V → ℕ`. -/
structure ExplorationState {V : Type*} (d : V → ℕ) where
  /-- Vertices discovered (woken up) so far during exploration. -/
  awake : Finset V
  /-- Remaining unpaired stubs not currently held in hand. -/
  living : Finset (Stub d)
  /-- Currently active stub held in hand awaiting a partner, if any. -/
  inHand : Option (Stub d)
  /-- Partial involution recording matched stub pairs (identity on unpaired stubs). -/
  partner : Stub d → Stub d

/-- Remaining unpaired stub count `|living| + 1_{inHand ≠ none}`. -/
def nRem {V : Type*} {d : V → ℕ} (st : ExplorationState d) : ℕ :=
  #st.living + if st.inHand.isSome then 1 else 0

theorem nRem_def {V : Type*} {d : V → ℕ} (st : ExplorationState d) :
    nRem st = #st.living + if st.inHand.isSome then 1 else 0 := by rfl

/-- Number of active stubs (living stubs incident to awake vertices, plus the stub in hand). -/
def activeCount {V : Type*} [DecidableEq V] {d : V → ℕ} (st : ExplorationState d) : ℕ :=
  #(st.living.filter fun x ↦ x.1 ∈ st.awake) + if st.inHand.isSome then 1 else 0

theorem activeCount_def {V : Type*} [DecidableEq V] {d : V → ℕ} (st : ExplorationState d) :
    activeCount st =
      #(st.living.filter fun x ↦ x.1 ∈ st.awake) + if st.inHand.isSome then 1 else 0 := by rfl

/-- Single deterministic transition processing candidate stub `s`. -/
def stepState {V : Type*} [LinearOrder V] {d : V → ℕ}
    (st : ExplorationState d) (s : Stub d) : ExplorationState d :=
  if _hs : s ∈ st.living then
    match st.inHand with
    | none => st
    | some a =>
      let partner' := Function.update (Function.update st.partner a s) s a
      let awakeMid := insert s.1 st.awake
      let livingMid := st.living.erase s
      if hL : livingMid.Nonempty then
        let activeMid := livingMid.filter fun x ↦ x.1 ∈ awakeMid
        let awake' := if activeMid.Nonempty then awakeMid
          else insert ((livingMid.image Sigma.fst).min' (hL.image _)) awakeMid
        have hActive' : (livingMid.filter fun x ↦ x.1 ∈ awake').Nonempty := by
          dsimp only [awake']; split_ifs with hA
          · exact hA
          · obtain ⟨x, hxL, hxv⟩ := mem_image.mp (min'_mem _ (hL.image Sigma.fst))
            exact ⟨x, mem_filter.mpr ⟨hxL, hxv ▸ mem_insert_self _ _⟩⟩
        let aNext := minStub _ hActive'
        { awake := awake', living := livingMid.erase aNext, inHand := some aNext,
          partner := partner' }
      else { awake := awakeMid, living := ∅, inHand := none, partner := partner' }
  else st

section StepLemmas
variable {V : Type*} [LinearOrder V] {d : V → ℕ}

theorem stepState_of_notMem (st : ExplorationState d) {s : Stub d} (hs : s ∉ st.living) :
    stepState st s = st := by unfold stepState; simp only [hs, ↓reduceDIte]

theorem stepState_of_empty (st : ExplorationState d) {s a : Stub d}
    (hs : s ∈ st.living) (ha : st.inHand = some a) (hE : ¬(st.living.erase s).Nonempty) :
    stepState st s =
      { awake := insert s.1 st.awake, living := ∅, inHand := none,
        partner := Function.update (Function.update st.partner a s) s a } := by
  unfold stepState; simp only [hs, ↓reduceDIte, ha, hE]

private theorem stepState_pair (st : ExplorationState d) {s a : Stub d}
    (hs : s ∈ st.living) (ha : st.inHand = some a) :
    let st' := stepState st s
    insert s.1 st.awake ⊆ st'.awake ∧ st'.living ⊆ st.living.erase s ∧
    (∀ x, st'.inHand = some x → x ∈ st.living.erase s) ∧
    st'.partner = Function.update (Function.update st.partner a s) s a ∧
    #st'.living = (if #st.living ≤ 1 then 0 else #st.living - 2) ∧ nRem st' = nRem st - 2 ∧
    (∀ v ∈ st'.awake, v = s.1 ∨ v ∈ st.awake ∨ 0 < d v) ∧
    ((st.living.erase s).Nonempty → ∃ aN ∈ st.living.erase s,
      st'.living = (st.living.erase s).erase aN ∧ st'.inHand = some aN ∧ aN.1 ∈ st'.awake) ∧
    (((st.living.erase s).filter fun x ↦ x.1 ∈ insert s.1 st.awake).Nonempty →
      st'.awake = insert s.1 st.awake ∧ st'.inHand.isSome) ∧
    (∀ (hL : (st.living.erase s).Nonempty),
      ((st.living.erase s).filter fun x ↦ x.1 ∈ insert s.1 st.awake) = ∅ →
      let w := ((st.living.erase s).image Sigma.fst).min' (hL.image _)
      ∃ aN ∈ st.living.erase s, aN.1 = w ∧ st'.awake = insert w (insert s.1 st.awake) ∧
        st'.living = (st.living.erase s).erase aN ∧ st'.inHand = some aN) := by
  have hcardM := card_erase_of_mem hs; have hpos : 1 ≤ #st.living := card_pos.mpr ⟨s, hs⟩
  by_cases hL : (st.living.erase s).Nonempty
  · have hnot1 : ¬#st.living ≤ 1 := by have := card_pos.mpr hL; omega
    set activeMid := (st.living.erase s).filter fun x ↦ x.1 ∈ insert s.1 st.awake
    set w := ((st.living.erase s).image Sigma.fst).min' (hL.image _)
    set aw := if activeMid.Nonempty then insert s.1 st.awake else insert w (insert s.1 st.awake)
    have hAct : ((st.living.erase s).filter fun x ↦ x.1 ∈ aw).Nonempty := by
      dsimp only [aw]; split_ifs with hA
      · exact hA
      · obtain ⟨x, hxL, hxv⟩ := mem_image.mp (min'_mem _ (hL.image Sigma.fst))
        exact ⟨x, mem_filter.mpr ⟨hxL, hxv ▸ mem_insert_self _ _⟩⟩
    set aN := minStub _ hAct; obtain ⟨haL, haA⟩ := mem_filter.mp (minStub_mem _ hAct)
    have hst : stepState st s =
        { awake := aw, living := (st.living.erase s).erase aN, inHand := some aN,
          partner := Function.update (Function.update st.partner a s) s a } := by
      unfold stepState; simp only [hs, ↓reduceDIte, ha, hL]; rfl
    have hce : #((st.living.erase s).erase aN) = #(st.living.erase s) - 1 := card_erase_of_mem haL
    rw [hst]; simp only [nRem_def, ha, Option.isSome_some, ↓reduceIte, hnot1]
    refine ⟨by dsimp only [aw]; split_ifs <;> [exact Subset.rfl; exact subset_insert _ _],
      erase_subset _ _, fun _ hx ↦ Option.some.inj hx ▸ haL, trivial, by omega, by omega,
      fun v hv ↦ ?_, fun _ ↦ ⟨aN, haL, rfl, rfl, haA⟩,
      fun hA ↦ ⟨by dsimp only [aw]; simp only [hA, ↓reduceIte], trivial⟩, fun _ hE ↦ ?_⟩
    · dsimp only [aw] at hv; split_ifs at hv
      · exact (mem_insert.mp hv).imp id Or.inl
      · rcases mem_insert.mp hv with rfl | hvM
        · obtain ⟨x, _, hxv⟩ := mem_image.mp (min'_mem _ (hL.image Sigma.fst))
          exact Or.inr (Or.inr
            (by dsimp only [w]; rw [← hxv]; exact Nat.pos_of_ne_zero (Fin.pos x.2).ne'))
        · exact (mem_insert.mp hvM).imp id Or.inl
    · have hne : ¬activeMid.Nonempty := not_nonempty_iff_eq_empty.mpr hE
      have haw : aw = insert w (insert s.1 st.awake) := by
        dsimp only [aw]; simp only [hne, ↓reduceIte]
      have haA' : aN.1 ∈ insert w (insert s.1 st.awake) := haw ▸ haA
      have haW : aN.1 = w := (mem_insert.mp haA').resolve_right fun h ↦ by
        have : aN ∈ activeMid := mem_filter.mpr ⟨haL, h⟩
        rw [hE] at this; exact notMem_empty _ this
      exact ⟨aN, haL, haW, haw, rfl, rfl⟩
  · have h1 : #st.living = 1 := by
      have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hL); omega
    rw [stepState_of_empty st hs ha hL]
    exact ⟨Subset.rfl, empty_subset _, fun _ h ↦ (by cases h), rfl, by simp [h1],
      by simp [nRem_def, ha, h1], fun _ hv ↦ (mem_insert.mp hv).imp id Or.inl,
      fun h ↦ absurd h hL, fun hA ↦ absurd (hA.mono (filter_subset _ _)) hL, fun h ↦ absurd h hL⟩

/-- Transition properties of `stepState st s` when `s ∈ st.living` and `st.inHand = some a`. -/
theorem stepState_of_mem (st : ExplorationState d) {s a : Stub d}
    (hs : s ∈ st.living) (ha : st.inHand = some a) :
    let st' := stepState st s
    insert s.1 st.awake ⊆ st'.awake ∧ st'.living ⊆ st.living.erase s ∧
    st'.partner = Function.update (Function.update st.partner a s) s a ∧
    ((st.living.erase s).Nonempty → ∃ aN ∈ st.living.erase s,
      st'.living = (st.living.erase s).erase aN ∧ st'.inHand = some aN ∧ aN.1 ∈ st'.awake) ∧
    (((st.living.erase s).filter fun x ↦ x.1 ∈ insert s.1 st.awake).Nonempty →
      st'.awake = insert s.1 st.awake ∧ st'.inHand.isSome) := by
  have h := stepState_pair st hs ha
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
end StepLemmas

section Machine
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Initial exploration state starting from `v₀` (or the least positive-degree vertex if
`d v₀ = 0`). -/
def initState (d : V → ℕ) (v₀ : V) : ExplorationState d :=
  if h : ∃ v : V, 0 < d v then
    have hF : (univ.filter fun v : V ↦ 0 < d v).Nonempty := by
      obtain ⟨v, hv⟩ := h; exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
    let v₁ : V := if 0 < d v₀ then v₀ else (univ.filter fun v : V ↦ 0 < d v).min' hF
    have hv₁ : 0 < d v₁ := by
      dsimp only [v₁]; split_ifs with h0 <;> [exact h0; exact (mem_filter.mp (min'_mem _ hF)).2]
    let a₁ : Stub d := ⟨v₁, ⟨0, hv₁⟩⟩
    { awake := {v₁}, living := univ.erase a₁, inHand := some a₁, partner := id }
  else { awake := ∅, living := ∅, inHand := none, partner := id }

theorem initState_of_pos (d : V → ℕ) (v₀ : V) (h : ∃ v : V, 0 < d v) :
    ∃ (v₁ : V) (hv₁ : 0 < d v₁), (0 < d v₀ → v₁ = v₀) ∧
      initState d v₀ =
        { awake := {v₁}, living := univ.erase ⟨v₁, ⟨0, hv₁⟩⟩,
          inHand := some ⟨v₁, ⟨0, hv₁⟩⟩, partner := id } := by
  have hF : (univ.filter fun v : V ↦ 0 < d v).Nonempty := by
    obtain ⟨v, hv⟩ := h; exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
  set v₁ : V := if 0 < d v₀ then v₀ else (univ.filter fun v : V ↦ 0 < d v).min' hF
  have hv₁ : 0 < d v₁ := by
    dsimp only [v₁]; split_ifs with h0 <;> [exact h0; exact (mem_filter.mp (min'_mem _ hF)).2]
  exact ⟨v₁, hv₁, fun h0 ↦ by simp [v₁, h0], by unfold initState; simp only [h, ↓reduceDIte, v₁]⟩

theorem initState_of_zero (d : V → ℕ) (v₀ : V) (h : ∀ v, d v = 0) :
    initState d v₀ = { awake := ∅, living := ∅, inHand := none, partner := id } := by
  have hne : ¬∃ v : V, 0 < d v := fun ⟨v, hv⟩ ↦ by have := h v; omega
  unfold initState; simp only [hne, ↓reduceDIte]

/-- Run the deterministic exploration machine for `r` steps along stub ordering `ord`. -/
def runExplore (d : V → ℕ) (v₀ : V) {m : ℕ} (ord : StubOrder d m) : ℕ → ExplorationState d
  | 0 => initState d v₀
  | r + 1 =>
    if h : r < 2 * m then stepState (runExplore d v₀ ord r) (ord ⟨r, h⟩) else runExplore d v₀ ord r

@[simp] theorem runExplore_zero (d : V → ℕ) (v₀ : V) {m : ℕ} (ord : StubOrder d m) :
    runExplore d v₀ ord 0 = initState d v₀ := by rfl

theorem runExplore_succ (d : V → ℕ) (v₀ : V) {m : ℕ} (ord : StubOrder d m) (r : ℕ) :
    runExplore d v₀ ord (r + 1) =
      if h : r < 2 * m then stepState (runExplore d v₀ ord r) (ord ⟨r, h⟩)
      else runExplore d v₀ ord r := by rfl

theorem runExplore_succ_of_lt (d : V → ℕ) (v₀ : V) {m : ℕ} (ord : StubOrder d m) {r : ℕ}
    (hr : r < 2 * m) :
    runExplore d v₀ ord (r + 1) = stepState (runExplore d v₀ ord r) (ord ⟨r, hr⟩) := by
  rw [runExplore_succ]; simp only [hr, ↓reduceDIte]

theorem runExplore_succ_of_le (d : V → ℕ) (v₀ : V) {m : ℕ} (ord : StubOrder d m) {r : ℕ}
    (hr : 2 * m ≤ r) : runExplore d v₀ ord (r + 1) = runExplore d v₀ ord r := by
  rw [runExplore_succ]; simp only [Nat.not_lt.mpr hr, ↓reduceDIte]

section ImplicitDeg
variable {d : V → ℕ} {m : ℕ}

/-- Predicate asserting that rank `r` performs a genuine pairing step. -/
def isPairStep (ord : StubOrder d m) (v₀ : V) (r : ℕ) : Prop :=
  ∃ h : r < 2 * m, ord ⟨r, h⟩ ∈ (runExplore d v₀ ord r).living

theorem isPairStep_iff (ord : StubOrder d m) (v₀ : V) (r : ℕ) :
    isPairStep ord v₀ r ↔ ∃ h : r < 2 * m, ord ⟨r, h⟩ ∈ (runExplore d v₀ ord r).living := by rfl

/-- Mid-step awake vertex set immediately after pairing `ord r` (before any new component wakes). -/
def awakeMid (v₀ : V) (ord : StubOrder d m) (r : ℕ) : Finset V :=
  if h : r < 2 * m then
    if ord ⟨r, h⟩ ∈ (runExplore d v₀ ord r).living then
      insert (ord ⟨r, h⟩).1 (runExplore d v₀ ord r).awake
    else (runExplore d v₀ ord r).awake
  else (runExplore d v₀ ord r).awake

theorem awakeMid_def (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    awakeMid v₀ ord r = if h : r < 2 * m then
      if ord ⟨r, h⟩ ∈ (runExplore d v₀ ord r).living then
        insert (ord ⟨r, h⟩).1 (runExplore d v₀ ord r).awake
      else (runExplore d v₀ ord r).awake
    else (runExplore d v₀ ord r).awake := by rfl

/-- Mid-step living stub set immediately after removing `ord r`. -/
def livingMid (v₀ : V) (ord : StubOrder d m) (r : ℕ) : Finset (Stub d) :=
  if h : r < 2 * m then (runExplore d v₀ ord r).living.erase (ord ⟨r, h⟩)
  else (runExplore d v₀ ord r).living

theorem livingMid_def (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    livingMid v₀ ord r = if h : r < 2 * m then (runExplore d v₀ ord r).living.erase (ord ⟨r, h⟩)
      else (runExplore d v₀ ord r).living := by rfl

/-- Predicate asserting that rank `r` completes a connected component. -/
def isCompEnd (v₀ : V) (ord : StubOrder d m) (r : ℕ) : Prop :=
  ∃ h : r < 2 * m, ord ⟨r, h⟩ ∈ (runExplore d v₀ ord r).living ∧
    ((runExplore d v₀ ord r).living.erase (ord ⟨r, h⟩)).filter
      (fun x ↦ x.1 ∈ insert (ord ⟨r, h⟩).1 (runExplore d v₀ ord r).awake) = ∅

theorem isCompEnd_iff (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    isCompEnd v₀ ord r ↔ ∃ h : r < 2 * m, ord ⟨r, h⟩ ∈ (runExplore d v₀ ord r).living ∧
      ((runExplore d v₀ ord r).living.erase (ord ⟨r, h⟩)).filter
        (fun x ↦ x.1 ∈ insert (ord ⟨r, h⟩).1 (runExplore d v₀ ord r).awake) = ∅ := by rfl

private theorem awakeMid_eq_insert (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r < 2 * m)
    (hs : ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living) :
    awakeMid v₀ ord r = insert (ord ⟨r, hr⟩).1 (runExplore d v₀ ord r).awake := by
  rw [awakeMid_def]; simp only [hr, ↓reduceDIte, hs, ↓reduceIte]

/-! ### 2. Structural Invariants and Prefix Determinism -/

private structure StateInv (ord : StubOrder d m) (r : ℕ) (st : ExplorationState d) : Prop where
  inHand_spec : ∀ a, st.inHand = some a → a ∉ st.living ∧ a.1 ∈ st.awake
  living_imp_inHand : st.living.Nonempty → st.inHand.isSome
  rank_ge : ∀ s ∈ st.living, r ≤ (ord.symm s).val
  sleeping_living : ∀ v ∉ st.awake, ∀ i : Fin (d v), ⟨v, i⟩ ∈ st.living
  awake_pos : ∀ v ∈ st.awake, 0 < d v
  partner_inv : ∀ s, st.partner (st.partner s) = s
  partner_fix : ∀ s, st.partner s = s ↔ s ∈ st.living ∨ st.inHand = some s
  paired_awake : ∀ s, s ∉ st.living → st.inHand ≠ some s →
    (st.partner s).1 ∈ st.awake ∧ s.1 ∈ st.awake

private theorem nRem_eq_sleeping_add_active {st : ExplorationState d}
    (hsleep : ∀ v ∉ st.awake, ∀ i : Fin (d v), ⟨v, i⟩ ∈ st.living) :
    nRem st = (∑ v ∉ st.awake, d v) + activeCount st := by
  have hpart : #st.living =
      #(st.living.filter fun x ↦ x.1 ∉ st.awake) + #(st.living.filter fun x ↦ x.1 ∈ st.awake) := by
    rw [add_comm, card_filter_add_card_filter_not]
  have hsleep_eq : st.living.filter (fun x ↦ x.1 ∉ st.awake) =
      univ.filter (fun x : Stub d ↦ x.1 ∈ st.awakeᶜ) := by
    ext ⟨v, i⟩; simp only [mem_filter, mem_univ, true_and, mem_compl]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hsleep v hv i, hv⟩⟩
  rw [nRem_def, activeCount_def, hpart, hsleep_eq, card_filter_stub_fst_mem]; omega

private theorem initState_inv (ord : StubOrder d m) (v₀ : V) : StateInv ord 0 (initState d v₀) := by
  by_cases h : ∃ v : V, 0 < d v
  · obtain ⟨v₁, hv₁, _, hinit⟩ := initState_of_pos d v₀ h
    rw [hinit]; set a₁ : Stub d := ⟨v₁, ⟨0, hv₁⟩⟩
    exact ⟨fun a ha ↦ (by cases ha; exact ⟨notMem_erase _ _, mem_singleton_self _⟩), fun _ ↦ rfl,
      fun _ _ ↦ Nat.zero_le _, fun v hv i ↦ mem_erase.mpr
        ⟨fun heq ↦ hv (by rw [show v = v₁ from congrArg Sigma.fst heq]; simp), mem_univ _⟩,
      fun v hv ↦ (mem_singleton.mp hv) ▸ hv₁, fun _ ↦ rfl,
      fun s ↦ (by by_cases hs : s = a₁ <;> simp [hs]), fun s h1 h2 ↦
        absurd (mem_erase.mpr ⟨fun heq ↦ h2 (congrArg some heq.symm), mem_univ _⟩) h1⟩
  · push Not at h; rw [initState_of_zero d v₀ fun v ↦ Nat.eq_zero_of_le_zero (h v)]
    exact ⟨fun _ ha ↦ (by cases ha), fun hne ↦ absurd hne Finset.not_nonempty_empty,
      fun _ hs ↦ absurd hs (notMem_empty _), fun v _ i ↦ absurd i.isLt (by have := h v; omega),
      fun _ hv ↦ absurd hv (notMem_empty _), fun _ ↦ rfl,
      fun s ↦ absurd s.2.isLt (by have := h s.1; omega),
      fun s ↦ absurd s.2.isLt (by have := h s.1; omega)⟩

omit [Fintype V] in
private theorem stepState_inv (ord : StubOrder d m) {r : ℕ} (hr : r < 2 * m)
    {st : ExplorationState d} (hI : StateInv ord r st) :
    StateInv ord (r + 1) (stepState st (ord ⟨r, hr⟩)) := by
  set s := ord ⟨r, hr⟩
  have hrank_ne : ∀ x ∈ st.living, x ≠ s → r + 1 ≤ (ord.symm x).val := fun x hx hne ↦ by
    have := hI.rank_ge x hx
    have : (ord.symm x).val ≠ r := fun heq ↦
      hne (by simpa [s] using congrArg ord (Fin.ext heq : ord.symm x = ⟨r, hr⟩))
    omega
  by_cases hs : s ∈ st.living
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hI.living_imp_inHand ⟨s, hs⟩)
    obtain ⟨haL, haA⟩ := hI.inHand_spec a ha; have has : a ≠ s := fun heq ↦ haL (heq ▸ hs)
    have hpa : st.partner a = a := (hI.partner_fix a).mpr (Or.inr ha)
    have hps : st.partner s = s := (hI.partner_fix s).mpr (Or.inl hs)
    obtain ⟨hsub, hLsub, _, hpEq, _, _, hposA, hneA, _, _⟩ := stepState_pair st hs ha
    set st' := stepState st s
    have hp_inv : ∀ x, st'.partner (st'.partner x) = x := fun x ↦ by
      rw [hpEq]; by_cases hxs : x = s
      · subst hxs; simp [Function.update_of_ne has]
      · by_cases hxa : x = a
        · subst hxa; simp [Function.update_of_ne has]
        · have hya : st.partner x ≠ a := fun h ↦ hxa (by rw [← hI.partner_inv x, h, hpa])
          have hys : st.partner x ≠ s := fun h ↦ hxs (by rw [← hI.partner_inv x, h, hps])
          simp [Function.update_of_ne hxs, Function.update_of_ne hxa,
            Function.update_of_ne hys, Function.update_of_ne hya, hI.partner_inv x]
    have hp_fix : ∀ x, st'.partner x = x ↔ x ∈ st.living.erase s := fun x ↦ by
      rw [hpEq]; simp only [Function.update_apply, mem_erase]; split_ifs with h1 h2
      · subst h1; exact ⟨fun h ↦ absurd h has, fun h ↦ absurd rfl h.1⟩
      · subst h2; exact ⟨fun h ↦ absurd h.symm has, fun h ↦ absurd h.2 haL⟩
      · rw [hI.partner_fix x, ha]; simp [h1, Ne.symm h2]
    have hpaired : ∀ x, x ∉ st.living.erase s →
        (st'.partner x).1 ∈ st'.awake ∧ x.1 ∈ st'.awake := fun x hx ↦ by
      rw [hpEq]; simp only [Function.update_apply]; split_ifs with h1 h2
      · subst h1; exact ⟨hsub (mem_insert_of_mem haA), hsub (mem_insert_self _ _)⟩
      · subst h2; exact ⟨hsub (mem_insert_self _ _), hsub (mem_insert_of_mem haA)⟩
      · obtain ⟨h3, h4⟩ := hI.paired_awake x (fun h ↦ hx (mem_erase.mpr ⟨h1, h⟩))
          (by rw [ha]; exact fun h ↦ h2 (Option.some.inj h).symm)
        exact ⟨hsub (mem_insert_of_mem h3), hsub (mem_insert_of_mem h4)⟩
    have haw_pos : ∀ v ∈ st'.awake, 0 < d v := fun v hv ↦
      (hposA v hv).elim (fun h ↦ h ▸ Nat.pos_of_ne_zero (Fin.pos s.2).ne')
        fun h ↦ h.elim (hI.awake_pos v) id
    have hrank' : ∀ x ∈ st'.living, r + 1 ≤ (ord.symm x).val := fun x hx ↦
      hrank_ne x (mem_of_mem_erase (hLsub hx)) (ne_of_mem_erase (hLsub hx))
    by_cases hL : (st.living.erase s).Nonempty
    · obtain ⟨aN, haNL, hLeq, hHeq, haNA⟩ := hneA hL
      refine ⟨fun b hb ↦ (by rw [hHeq] at hb; cases hb; exact ⟨hLeq ▸ notMem_erase _ _, haNA⟩),
        fun _ ↦ by rw [hHeq]; rfl, hrank', ?_, haw_pos, hp_inv, ?_, ?_⟩
      · intro v hv i; have hvM : v ∉ insert s.1 st.awake := fun h ↦ hv (hsub h); rw [hLeq]
        refine mem_erase.mpr ⟨fun h ↦ hv ?_, mem_erase.mpr ⟨fun h ↦ hvM ?_,
          hI.sleeping_living v (fun h ↦ hvM (mem_insert_of_mem h)) i⟩⟩
        · rw [show v = aN.1 from congrArg Sigma.fst h]; exact haNA
        · rw [show v = s.1 from congrArg Sigma.fst h]; exact mem_insert_self _ _
      · intro x; rw [hp_fix x, hLeq, hHeq]
        by_cases hxa : x = aN
        · subst hxa; simp [haNL]
        · simp [mem_erase, hxa, Ne.symm hxa]
      · intro x hxL hxH; refine hpaired x fun h ↦ ?_
        by_cases hxa : x = aN
        · exact hxH (hHeq.trans (congrArg some hxa.symm))
        · exact hxL (hLeq ▸ mem_erase.mpr ⟨hxa, h⟩)
    · have hE := not_nonempty_iff_eq_empty.mp hL
      have hst' : st' =
          { awake := insert s.1 st.awake, living := ∅, inHand := none,
            partner := Function.update (Function.update st.partner a s) s a } :=
        stepState_of_empty st hs ha hL
      refine ⟨fun _ hb ↦ (by rw [hst'] at hb; cases hb),
        fun hne ↦ absurd (hst' ▸ hne) Finset.not_nonempty_empty, hrank', fun v hv i ↦ absurd
          ⟨⟨v, i⟩, mem_erase.mpr ⟨fun h ↦ hv (hsub (by
            rw [show v = s.1 from congrArg Sigma.fst h]; simp)),
            hI.sleeping_living v (fun h ↦ hv (hsub (mem_insert_of_mem h))) i⟩⟩ hL,
        haw_pos, hp_inv, fun x ↦ (by rw [hp_fix x, hst']; simp [hE]),
        fun x _ _ ↦ hpaired x (by simp [hE])⟩
  · rw [stepState_of_notMem st hs]
    exact ⟨hI.inHand_spec, hI.living_imp_inHand, fun x hx ↦ hrank_ne x hx (fun h ↦ hs (h ▸ hx)),
      hI.sleeping_living, hI.awake_pos, hI.partner_inv, hI.partner_fix, hI.paired_awake⟩

private theorem runExplore_stateInv (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    StateInv ord r (runExplore d v₀ ord r) := by
  induction r with
  | zero => exact initState_inv ord v₀
  | succ r ih =>
    have hlt := Nat.lt_of_succ_le hr
    rw [runExplore_succ_of_lt d v₀ ord hlt]; exact stepState_inv ord hlt (ih hlt.le)

/-- Initial remaining stub count equals `2 * m`. -/
theorem nRem_zero (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m) :
    nRem (runExplore d v₀ ord 0) = 2 * m := by
  rw [runExplore_zero, nRem_def]; by_cases h : ∃ v : V, 0 < d v
  · obtain ⟨_, _, _, hinit⟩ := initState_of_pos d v₀ h; rw [hinit]
    simp only [Option.isSome_some, ↓reduceIte]
    have hpos : 0 < Fintype.card (Stub d) := by
      rw [card_stub, degreeSequenceSum_def]; obtain ⟨v, hv⟩ := h
      exact lt_of_lt_of_le hv (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v))
    rw [card_erase_of_mem (mem_univ _), card_univ, card_stub, hm] at *; omega
  · push Not at h; rw [initState_of_zero d v₀ fun v ↦ Nat.eq_zero_of_le_zero (h v)]
    have : degreeSequenceSum d = 0 :=
      degreeSequenceSum_def d ▸ sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (h v)
    simp; omega

/-- Living stub cardinality update across one exploration step. -/
theorem living_card_step (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r < 2 * m) :
    #(runExplore d v₀ ord (r + 1)).living =
      if ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living then
        if #(runExplore d v₀ ord r).living ≤ 1 then 0 else #(runExplore d v₀ ord r).living - 2
      else #(runExplore d v₀ ord r).living := by
  rw [runExplore_succ_of_lt d v₀ ord hr]
  by_cases hs : ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living
  · obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
      ((runExplore_stateInv v₀ ord hr.le).living_imp_inHand ⟨_, hs⟩)
    simp only [hs, ↓reduceIte, (stepState_pair _ hs ha).2.2.2.2.1]
  · simp only [hs, ↓reduceIte, stepState_of_notMem _ hs]

/-- Remaining stub count decreases by `2` on a pairing step and stays constant otherwise. -/
theorem nRem_step (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r < 2 * m) :
    nRem (runExplore d v₀ ord (r + 1)) =
      if ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living then nRem (runExplore d v₀ ord r) - 2
      else nRem (runExplore d v₀ ord r) := by
  rw [runExplore_succ_of_lt d v₀ ord hr]
  by_cases hs : ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living
  · obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
      ((runExplore_stateInv v₀ ord hr.le).living_imp_inHand ⟨_, hs⟩)
    simp only [hs, ↓reduceIte, (stepState_pair _ hs ha).2.2.2.2.2.1]
  · simp only [hs, ↓reduceIte, stepState_of_notMem _ hs]

/-- `nRem` is antitone along the exploration. -/
theorem nRem_antitone (v₀ : V) (ord : StubOrder d m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    nRem (runExplore d v₀ ord r₂) ≤ nRem (runExplore d v₀ ord r₁) := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    by_cases hk : k < 2 * m
    · rw [nRem_step v₀ ord hk]; split_ifs <;> omega
    · rw [runExplore_succ_of_le d v₀ ord (Nat.not_lt.mp hk)]; exact ih

private theorem even_nRem (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m)
    (r : ℕ) : Even (nRem (runExplore d v₀ ord r)) := by
  induction r with
  | zero => rw [nRem_zero hm]; exact ⟨m, by omega⟩
  | succ r ih =>
    by_cases hr : r < 2 * m
    · rw [nRem_step v₀ ord hr]; split_ifs <;> [exact ih.elim fun k hk ↦ ⟨k - 1, by omega⟩; exact ih]
    · rw [runExplore_succ_of_le d v₀ ord (Nat.not_lt.mp hr)]; exact ih

/-- All structural invariants of `runExplore` at every rank `r ≤ 2 * m`. -/
theorem runExplore_invariants (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    let st := runExplore d v₀ ord r
    (∀ a, st.inHand = some a → a ∉ st.living ∧ a.1 ∈ st.awake) ∧
    (st.living.Nonempty → st.inHand.isSome) ∧ (∀ s ∈ st.living, r ≤ (ord.symm s).val) ∧
    (∀ v ∉ st.awake, ∀ i : Fin (d v), ⟨v, i⟩ ∈ st.living) ∧ (∀ v ∈ st.awake, 0 < d v) ∧
    Even (nRem st) ∧ nRem st = (∑ v ∉ st.awake, d v) + activeCount st ∧
    (∀ s, st.partner (st.partner s) = s) ∧
    (∀ s, st.partner s = s ↔ s ∈ st.living ∨ st.inHand = some s) ∧
    (∀ s, s ∉ st.living → st.inHand ≠ some s → (st.partner s).1 ∈ st.awake ∧ s.1 ∈ st.awake) := by
  have hI := runExplore_stateInv v₀ ord hr
  exact ⟨hI.inHand_spec, hI.living_imp_inHand, hI.rank_ge, hI.sleeping_living, hI.awake_pos,
    even_nRem hm v₀ ord r, nRem_eq_sleeping_add_active hI.sleeping_living,
    hI.partner_inv, hI.partner_fix, hI.paired_awake⟩

/-- At `r = 2 * m`, no unpaired stubs remain and `partner` is a fixed-point-free involution. -/
theorem runExplore_end (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m) :
    let st := runExplore d v₀ ord (2 * m)
    st.living = ∅ ∧ st.inHand = none ∧ nRem st = 0 ∧ ∀ s, st.partner s ≠ s := by
  have hI := runExplore_stateInv v₀ ord le_rfl; have hev := even_nRem hm v₀ ord (2 * m)
  set st := runExplore d v₀ ord (2 * m)
  have hL : st.living = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
    have := hI.rank_ge s hs; have := (ord.symm s).isLt; omega
  have hH : st.inHand = none := by
    cases h : st.inHand with
    | none => rfl
    | some _ => obtain ⟨k, hk⟩ := hev; rw [nRem_def, hL, h] at hk; simp at hk; omega
  exact ⟨hL, hH, by rw [nRem_def, hL, hH]; simp, fun s hs ↦
    ((hI.partner_fix s).mp hs).elim (fun h1 ↦ notMem_empty s (hL ▸ h1))
      fun h2 ↦ by rw [hH] at h2; cases h2⟩

/-- The configuration constructed deterministically from stub ordering `ord`. -/
def configOfOrd (hm : degreeSequenceSum d = 2 * m) (v₀ : V) (ord : StubOrder d m) :
    Configuration d :=
  FixedPointFreeInvolution.ofFun (runExplore d v₀ ord (2 * m)).partner
    (runExplore_stateInv v₀ ord le_rfl).partner_inv (runExplore_end hm v₀ ord).2.2.2

@[simp] theorem configOfOrd_apply (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) (s : Stub d) :
    configOfOrd hm v₀ ord s = (runExplore d v₀ ord (2 * m)).partner s := by rfl

/-- Prefix determinism: `runExplore` at rank `r` depends only on the first `r` entries of `ord`. -/
theorem runExplore_congr_prefix (v₀ : V) (ord₁ ord₂ : StubOrder d m)
    {r : ℕ} (h : ∀ i : Fin (2 * m), i.val < r → ord₁ i = ord₂ i) :
    runExplore d v₀ ord₁ r = runExplore d v₀ ord₂ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [runExplore_succ, runExplore_succ, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]
    split_ifs with hr <;> [rw [h ⟨r, hr⟩ (Nat.lt_succ_self r)]; rfl]

/-! ### 3. Connected Component Decomposition of `configOfOrd` -/

private theorem awake_sub_awakeMid (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    (runExplore d v₀ ord r).awake ⊆ awakeMid v₀ ord r := by
  rw [awakeMid_def]; split_ifs <;> [exact subset_insert _ _; exact Subset.rfl; exact Subset.rfl]

private theorem awakeMid_sub_succ (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    awakeMid v₀ ord r ⊆ (runExplore d v₀ ord (r + 1)).awake := by
  rw [awakeMid_def, runExplore_succ]; split_ifs with hr hs
  · obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
      ((runExplore_stateInv v₀ ord hr.le).living_imp_inHand ⟨_, hs⟩)
    exact (stepState_pair _ hs ha).1
  · rw [stepState_of_notMem _ hs]
  · exact Subset.rfl

private theorem awake_mono (v₀ : V) (ord : StubOrder d m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (runExplore d v₀ ord r₁).awake ⊆ (runExplore d v₀ ord r₂).awake := by
  induction h with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    exact ih.trans ((awake_sub_awakeMid v₀ ord k).trans (awakeMid_sub_succ v₀ ord k))

private theorem awake_succ_of_not_isCompEnd (v₀ : V) (ord : StubOrder d m) {r : ℕ}
    (hr : r < 2 * m) (hnc : ¬ isCompEnd v₀ ord r) :
    (runExplore d v₀ ord (r + 1)).awake = awakeMid v₀ ord r := by
  rw [runExplore_succ_of_lt d v₀ ord hr, awakeMid_def]; simp only [hr, ↓reduceDIte]
  by_cases hs : ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living
  · simp only [hs, ↓reduceIte]
    obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
      ((runExplore_stateInv v₀ ord hr.le).living_imp_inHand ⟨_, hs⟩)
    exact ((stepState_pair _ hs ha).2.2.2.2.2.2.2.2.1
      (ne_empty_iff_nonempty.mp fun hE ↦ hnc ⟨hr, hs, hE⟩)).1
  · simp only [hs, ↓reduceIte, stepState_of_notMem _ hs]

private theorem living_sub_livingMid (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    (runExplore d v₀ ord (r + 1)).living ⊆ livingMid v₀ ord r := by
  rw [runExplore_succ, livingMid_def]; split_ifs with hr
  · by_cases hs : ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living
    · obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
        ((runExplore_stateInv v₀ ord hr.le).living_imp_inHand ⟨_, hs⟩)
      exact (stepState_pair _ hs ha).2.1
    · rw [stepState_of_notMem _ hs, erase_eq_of_notMem hs]
  · exact Subset.rfl

private theorem living_antitone (v₀ : V) (ord : StubOrder d m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (runExplore d v₀ ord r₂).living ⊆ (runExplore d v₀ ord r₁).living := by
  induction h with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    refine (living_sub_livingMid v₀ ord k).trans ?_
    rw [livingMid_def]; split_ifs <;> [exact (erase_subset _ _).trans ih; exact ih]

private theorem paired_persists (v₀ : V) (ord : StubOrder d m) {r r' : ℕ}
    (hrr' : r ≤ r') (hr' : r' ≤ 2 * m) {s : Stub d}
    (hL : s ∉ (runExplore d v₀ ord r).living) (hH : (runExplore d v₀ ord r).inHand ≠ some s) :
    s ∉ (runExplore d v₀ ord r').living ∧ (runExplore d v₀ ord r').inHand ≠ some s ∧
      (runExplore d v₀ ord r').partner s = (runExplore d v₀ ord r).partner s := by
  induction hrr' with
  | refl => exact ⟨hL, hH, rfl⟩
  | @step k _ ih =>
    have hk := Nat.lt_of_succ_le hr'; obtain ⟨hkL, hkH, hkP⟩ := ih hk.le
    rw [runExplore_succ_of_lt d v₀ ord hk]; set st := runExplore d v₀ ord k; set t := ord ⟨k, hk⟩
    by_cases ht : t ∈ st.living
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
        ((runExplore_stateInv v₀ ord hk.le).living_imp_inHand ⟨t, ht⟩)
      obtain ⟨_, hLsub, hHmem, hpEq, _⟩ := stepState_pair st ht ha
      have hst : s ≠ t := fun h ↦ hkL (h ▸ ht); have hsa : s ≠ a := fun h ↦ hkH (by rw [ha, h])
      exact ⟨fun h ↦ hkL (mem_of_mem_erase (hLsub h)),
        fun h ↦ hkL (mem_of_mem_erase (hHmem s h)),
        by rw [hpEq, Function.update_of_ne hst, Function.update_of_ne hsa, hkP]⟩
    · rw [stepState_of_notMem st ht]; exact ⟨hkL, hkH, hkP⟩

/-- Once a stub is paired at rank `r`, its final partner in `configOfOrd` equals its partner at
rank `r`. -/
theorem partner_eq_of_paired (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) {s : Stub d}
    (hL : s ∉ (runExplore d v₀ ord r).living) (hH : (runExplore d v₀ ord r).inHand ≠ some s) :
    configOfOrd hm v₀ ord s = (runExplore d v₀ ord r).partner s := by
  rw [configOfOrd_apply]; exact (paired_persists v₀ ord hr le_rfl hL hH).2.2

private theorem pair_step_config (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r < 2 * m) {a : Stub d}
    (hs : ord ⟨r, hr⟩ ∈ (runExplore d v₀ ord r).living)
    (ha : (runExplore d v₀ ord r).inHand = some a) :
    configOfOrd hm v₀ ord a = ord ⟨r, hr⟩ ∧ configOfOrd hm v₀ ord (ord ⟨r, hr⟩) = a := by
  have haL := ((runExplore_stateInv v₀ ord hr.le).inHand_spec a ha).1
  obtain ⟨_, hLsub, hHmem, hpEq, _⟩ := stepState_pair _ hs ha
  have has : a ≠ ord ⟨r, hr⟩ := fun h ↦ haL (h ▸ hs)
  have hCa : configOfOrd hm v₀ ord a = ord ⟨r, hr⟩ := by
    rw [partner_eq_of_paired hm v₀ ord hr
      (by rw [runExplore_succ_of_lt d v₀ ord hr]; exact fun h ↦ haL (mem_of_mem_erase (hLsub h)))
      (by rw [runExplore_succ_of_lt d v₀ ord hr]; exact fun h ↦ haL (mem_of_mem_erase (hHmem a h))),
      runExplore_succ_of_lt d v₀ ord hr, hpEq]
    simp [Function.update_of_ne has]
  exact ⟨hCa, by rw [← hCa, FixedPointFreeInvolution.apply_apply]⟩

/-- At a component-completion rank `r`, `awakeMid v₀ ord r` is closed under adjacency in
`configOfOrd`. -/
theorem awakeMid_closed_of_isCompEnd (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hce : isCompEnd v₀ ord r)
    {u v : V} (hu : u ∈ awakeMid v₀ ord r)
    (hadj : (configOfOrd hm v₀ ord).toSimpleGraph.Adj u v) : v ∈ awakeMid v₀ ord r := by
  obtain ⟨hr, hs, hE⟩ := hce; rw [awakeMid_eq_insert v₀ ord hr hs] at hu ⊢
  obtain ⟨_, i, hi⟩ := (Configuration.toSimpleGraph_adj _ _ _).mp hadj
  have hI := runExplore_stateInv v₀ ord hr.le
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hI.living_imp_inHand ⟨_, hs⟩)
  obtain ⟨hCa, hCs⟩ := pair_step_config hm v₀ ord hr hs ha
  set x : Stub d := ⟨u, i⟩; rw [← hi]
  by_cases hxs : x = ord ⟨r, hr⟩
  · rw [hxs, hCs]; exact mem_insert_of_mem (hI.inHand_spec a ha).2
  · by_cases hxa : x = a
    · rw [hxa, hCa]; exact mem_insert_self _ _
    · have hxL : x ∉ (runExplore d v₀ ord r).living := fun h ↦
        notMem_empty x (hE ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hxs, h⟩, hu⟩)
      have hxH : (runExplore d v₀ ord r).inHand ≠ some x := by
        rw [ha]; exact fun h ↦ hxa (Option.some.inj h).symm
      rw [partner_eq_of_paired hm v₀ ord hr.le hxL hxH]
      exact mem_insert_of_mem (hI.paired_awake x hxL hxH).1

private theorem nRem_succ_of_isCompEnd (v₀ : V) (ord : StubOrder d m) {r : ℕ}
    (hce : isCompEnd v₀ ord r) :
    nRem (runExplore d v₀ ord (r + 1)) = ∑ v ∉ awakeMid v₀ ord r, d v := by
  obtain ⟨hr, hs, hE⟩ := hce; have hI := runExplore_stateInv v₀ ord hr.le
  obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp (hI.living_imp_inHand ⟨_, hs⟩)
  have hawM := awakeMid_eq_insert v₀ ord hr hs
  have hcardLM : #((runExplore d v₀ ord r).living.erase (ord ⟨r, hr⟩)) =
      ∑ v ∉ awakeMid v₀ ord r, d v := by
    rw [← card_filter_stub_fst_mem]; congr 1; ext ⟨v, i⟩
    simp only [mem_erase, mem_filter, mem_univ, true_and, mem_compl, hawM]
    exact ⟨fun ⟨hne, hL⟩ hv ↦ notMem_empty _ (hE ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hL⟩, hv⟩),
      fun hv ↦ ⟨fun h ↦ hv (by rw [show v = (ord ⟨r, hr⟩).1 from congrArg Sigma.fst h]; simp),
        hI.sleeping_living v (fun h ↦ hv (mem_insert_of_mem h)) i⟩⟩
  rw [nRem_def, runExplore_succ_of_lt d v₀ ord hr]
  by_cases hL : ((runExplore d v₀ ord r).living.erase (ord ⟨r, hr⟩)).Nonempty
  · obtain ⟨_, haNL, _, _, hLeq, hHeq⟩ := (stepState_pair _ hs ha).2.2.2.2.2.2.2.2.2 hL hE
    rw [hLeq, hHeq]; simp only [Option.isSome_some, ↓reduceIte]
    have : 0 < ∑ v ∉ awakeMid v₀ ord r, d v := hcardLM ▸ card_pos.mpr hL
    rw [card_erase_of_mem haNL, hcardLM]; omega
  · rw [stepState_of_empty _ hs ha hL]
    simp only [card_empty, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [← hcardLM, not_nonempty_iff_eq_empty.mp hL, card_empty]

private theorem awake_pos_of_mem_awakeMid (v₀ : V) (ord : StubOrder d m)
    {r : ℕ} (hr : r ≤ 2 * m) {v : V} (hv : v ∈ awakeMid v₀ ord r) : 0 < d v := by
  have hI := runExplore_stateInv v₀ ord hr; rw [awakeMid_def] at hv
  split_ifs at hv with hlt hs
  · exact (mem_insert.mp hv).elim (fun h ↦ h ▸ Nat.pos_of_ne_zero (Fin.pos (ord ⟨r, hlt⟩).2).ne')
      (hI.awake_pos v)
  · exact hI.awake_pos v hv
  · exact hI.awake_pos v hv

private theorem card_awakeMid_le_of_isCompEnd (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hce : isCompEnd v₀ ord r) :
    #(awakeMid v₀ ord r) ≤ 2 * m - nRem (runExplore d v₀ ord (r + 1)) := by
  have h1 : ∑ v ∈ awakeMid v₀ ord r, d v + ∑ v ∉ awakeMid v₀ ord r, d v = 2 * m := by
    rw [sum_add_sum_compl, ← degreeSequenceSum_def, hm]
  have := nRem_succ_of_isCompEnd v₀ ord hce
  have : #(awakeMid v₀ ord r) ≤ ∑ v ∈ awakeMid v₀ ord r, d v :=
    (card_eq_sum_ones _).le.trans
      (sum_le_sum fun _ hv ↦ awake_pos_of_mem_awakeMid v₀ ord hce.1.le hv)
  omega

private theorem comp_start_seed (v₀ : V) (ord : StubOrder d m) {r₁ r₂ : ℕ} (h₁₂ : r₁ ≤ r₂)
    (h₂ : r₂ < 2 * m) (hce₂ : isCompEnd v₀ ord r₂) (hstart : r₁ = 0 ∨ isCompEnd v₀ ord (r₁ - 1)) :
    let B := if r₁ = 0 then (∅ : Finset V) else awakeMid v₀ ord (r₁ - 1)
    ∃ w₀ a₀, B ⊆ (runExplore d v₀ ord r₁).awake ∧ (runExplore d v₀ ord r₁).awake = insert w₀ B ∧
      w₀ ∉ B ∧ (runExplore d v₀ ord r₁).inHand = some a₀ ∧ a₀.1 = w₀ ∧
      ∀ x ∈ (runExplore d v₀ ord r₁).living, x.1 ∉ B := by
  intro B; rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁_pos
  · obtain ⟨v₁, hv₁, _, hinit⟩ := initState_of_pos d v₀
      ⟨(ord ⟨r₂, h₂⟩).1, Nat.pos_of_ne_zero (Fin.pos (ord ⟨r₂, h₂⟩).2).ne'⟩
    rw [runExplore_zero, hinit]
    exact ⟨v₁, ⟨v₁, ⟨0, hv₁⟩⟩, by simp [B], by simp [B], by simp [B], rfl, rfl,
      fun _ _ ↦ by simp [B]⟩
  · obtain ⟨hr₁', hs₁, hE₁⟩ := hstart.resolve_left hr₁_pos.ne'
    have hr₁_eq : r₁ - 1 + 1 = r₁ := Nat.sub_add_cancel hr₁_pos
    have hB : B = insert (ord ⟨r₁ - 1, hr₁'⟩).1 (runExplore d v₀ ord (r₁ - 1)).awake := by
      simp [B, hr₁_pos.ne', awakeMid_eq_insert v₀ ord hr₁' hs₁]
    obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
      ((runExplore_stateInv v₀ ord hr₁'.le).living_imp_inHand ⟨_, hs₁⟩)
    have hLM_ne : ((runExplore d v₀ ord (r₁ - 1)).living.erase (ord ⟨r₁ - 1, hr₁'⟩)).Nonempty := by
      have hmem := living_sub_livingMid v₀ ord (r₁ -
        1) (hr₁_eq ▸ living_antitone v₀ ord h₁₂ hce₂.2.1)
      rw [livingMid_def] at hmem; simp only [hr₁', ↓reduceDIte] at hmem; exact ⟨_, hmem⟩
    have hstep : runExplore d v₀ ord r₁ =
        stepState (runExplore d v₀ ord (r₁ - 1)) (ord ⟨r₁ - 1, hr₁'⟩) := by
      conv_lhs => rw [← hr₁_eq]
      exact runExplore_succ_of_lt d v₀ ord hr₁'
    obtain ⟨aN, _, haNW, hawEq, hLeq, hHeq⟩ :=
      (stepState_pair _ hs₁ ha).2.2.2.2.2.2.2.2.2 hLM_ne hE₁
    rw [hstep, hawEq, hLeq, hHeq]
    set w₀ := (((runExplore d v₀ ord (r₁ - 1)).living.erase (ord ⟨r₁ - 1, hr₁'⟩)).image
      Sigma.fst).min' (hLM_ne.image _)
    refine ⟨w₀, aN, by rw [hB]; exact subset_insert _ _, by rw [hB], fun hwB ↦ ?_, rfl, haNW,
      fun x hx hxB ↦ notMem_empty x (hE₁ ▸ mem_filter.mpr ⟨mem_of_mem_erase hx, hB ▸ hxB⟩)⟩
    obtain ⟨x, hxLM, hxv⟩ := mem_image.mp (min'_mem _ (hLM_ne.image Sigma.fst))
    exact notMem_empty x (hE₁ ▸ mem_filter.mpr ⟨hxLM, hxv.symm ▸ (hB ▸ hwB)⟩)

/-- Between two consecutive component-completion ranks `r₁` and `r₂` (`r₁ ≤ r₂ < 2 * m`), the
newly woken vertices `K` form a nonempty connected component of `configOfOrd` with exact total
degree `nRem r₁ - nRem (r₂ + 1)`. -/
theorem reachable_in_comp_interval (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r₁ r₂ : ℕ} (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ < 2 * m)
    (hce₂ : isCompEnd v₀ ord r₂) (hno : ∀ u, r₁ ≤ u → u < r₂ → ¬ isCompEnd v₀ ord u)
    (hstart : r₁ = 0 ∨ isCompEnd v₀ ord (r₁ - 1)) :
    let B := if r₁ = 0 then (∅ : Finset V) else awakeMid v₀ ord (r₁ - 1)
    let K := awakeMid v₀ ord r₂ \ B
    let G := (configOfOrd hm v₀ ord).toSimpleGraph
    K.Nonempty ∧ (∀ u ∈ K, ∀ v ∈ K, G.Reachable u v) ∧ (∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K) ∧
    ∑ v ∈ K, d v = nRem (runExplore d v₀ ord r₁) - nRem (runExplore d v₀ ord (r₂ + 1)) := by
  intro B K G
  obtain ⟨w₀, a₀, hBsub, haw₁, hw₀B, ha₀H, ha₀fst, hLdisj⟩ :=
    comp_start_seed v₀ ord h₁₂ h₂ hce₂ hstart
  have hpair_reach : ∀ k (hk : k < 2 * m) (hs : ord ⟨k, hk⟩ ∈ (runExplore d v₀ ord k).living),
      (∀ a, (runExplore d v₀ ord k).inHand = some a → G.Reachable w₀ a.1) →
      G.Reachable w₀ (ord ⟨k, hk⟩).1 := fun k hk hs hreach ↦ by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
      ((runExplore_stateInv v₀ ord hk.le).living_imp_inHand ⟨_, hs⟩)
    have hCa := (pair_step_config hm v₀ ord hk hs ha).1
    by_cases heq : a.1 = (ord ⟨k, hk⟩).1
    · exact heq ▸ hreach a ha
    · exact (hreach a ha).trans (SimpleGraph.Adj.reachable
        ((Configuration.toSimpleGraph_adj _ _ _).mpr ⟨heq, a.2, by rw [hCa]⟩))
  have hstep_inv : ∀ t, r₁ ≤ t → t ≤ r₂ → B ⊆ (runExplore d v₀ ord t).awake ∧
      (∀ v ∈ (runExplore d v₀ ord t).awake \ B, G.Reachable w₀ v) ∧
      (∀ a, (runExplore d v₀ ord t).inHand = some a → a.1 ∈ (runExplore d v₀ ord t).awake \ B) := by
    intro t ht₁ ht₂
    induction ht₁ with
    | refl =>
      refine ⟨hBsub, fun v hv ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨hvA, hvB⟩ := mem_sdiff.mp hv; rw [haw₁] at hvA
        exact (mem_insert.mp hvA).elim (fun h ↦ h ▸ SimpleGraph.Reachable.refl _)
          (fun h ↦ absurd h hvB)
      · rw [ha₀H] at ha; cases ha
        exact mem_sdiff.mpr ⟨by rw [ha₀fst, haw₁]; exact mem_insert_self _ _, ha₀fst ▸ hw₀B⟩
    | @step k hk₁ ih =>
      have hk₂ := Nat.lt_of_succ_le ht₂; have hk_lt := hk₂.trans h₂
      have hnc := hno k hk₁ hk₂; obtain ⟨hBk, hreachk, hHk⟩ := ih hk₂.le
      refine ⟨hBk.trans (awake_mono v₀ ord (Nat.le_succ k)), fun v hv ↦ ?_, fun a' ha' ↦ ?_⟩
      · obtain ⟨hvA, hvB⟩ := mem_sdiff.mp hv
        rw [awake_succ_of_not_isCompEnd v₀ ord hk_lt hnc, awakeMid_def] at hvA
        simp only [hk_lt, ↓reduceDIte] at hvA
        split_ifs at hvA with hs
        · exact (mem_insert.mp hvA).elim (fun h ↦ h ▸ hpair_reach k hk_lt hs fun a ha ↦
            hreachk a.1 (hHk a ha)) (fun hvold ↦ hreachk v (mem_sdiff.mpr ⟨hvold, hvB⟩))
        · exact hreachk v (mem_sdiff.mpr ⟨hvA, hvB⟩)
      · refine mem_sdiff.mpr
          ⟨((runExplore_stateInv v₀ ord (Nat.succ_le_of_lt hk_lt)).inHand_spec a' ha').2, ?_⟩
        rw [runExplore_succ_of_lt d v₀ ord hk_lt] at ha'
        by_cases hs : ord ⟨k, hk_lt⟩ ∈ (runExplore d v₀ ord k).living
        · obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
            ((runExplore_stateInv v₀ ord hk_lt.le).living_imp_inHand ⟨_, hs⟩)
          exact hLdisj _ (living_antitone v₀ ord hk₁
            (mem_of_mem_erase ((stepState_pair _ hs ha).2.2.1 a' ha')))
        · rw [stepState_of_notMem _ hs] at ha'; exact (mem_sdiff.mp (hHk a' ha')).2
  obtain ⟨hBr₂, hreach₂, hH₂⟩ := hstep_inv r₂ h₁₂ le_rfl; have ⟨hr₂, hs₂, _⟩ := hce₂
  have hreach_K : ∀ v ∈ K, G.Reachable w₀ v := fun v hv ↦ by
    obtain ⟨hvA, hvB⟩ := mem_sdiff.mp hv; rw [awakeMid_eq_insert v₀ ord hr₂ hs₂] at hvA
    exact (mem_insert.mp hvA).elim (fun h ↦ h ▸ hpair_reach r₂ hr₂ hs₂ fun a ha ↦
      hreach₂ a.1 (hH₂ a ha)) (fun hvold ↦ hreach₂ v (mem_sdiff.mpr ⟨hvold, hvB⟩))
  have hw₀K : w₀ ∈ K := mem_sdiff.mpr
    ⟨awake_sub_awakeMid v₀ ord r₂ (awake_mono v₀ ord h₁₂ (by rw [haw₁]; exact mem_insert_self _ _)),
      hw₀B⟩
  have hKclosed : ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K := fun u hu v hadj ↦ by
    obtain ⟨huM, huB⟩ := mem_sdiff.mp hu
    refine mem_sdiff.mpr ⟨awakeMid_closed_of_isCompEnd hm v₀ ord hce₂ huM hadj, fun hvB ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁_pos
    · exact notMem_empty v hvB
    · have hB_eq : B = awakeMid v₀ ord (r₁ - 1) := by simp [B, hr₁_pos.ne']
      rw [hB_eq] at hvB huB
      exact huB (awakeMid_closed_of_isCompEnd hm v₀ ord
        (hstart.resolve_left hr₁_pos.ne') hvB hadj.symm)
  have hsumB : ∑ v ∉ B, d v = nRem (runExplore d v₀ ord r₁) := by
    rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁_pos
    · rw [show B = ∅ from rfl, compl_empty, nRem_zero hm, ← degreeSequenceSum_def, hm]
    · rw [show B = awakeMid v₀ ord (r₁ - 1) by simp [B, hr₁_pos.ne'],
        ← nRem_succ_of_isCompEnd v₀ ord (hstart.resolve_left hr₁_pos.ne'),
        Nat.sub_add_cancel hr₁_pos]
  have hsumM₂ := (nRem_succ_of_isCompEnd v₀ ord hce₂).symm
  have htot : ∀ S : Finset V, (∑ v ∈ S, d v) + (∑ v ∉ S, d v) = 2 * m := fun S ↦ by
    rw [sum_add_sum_compl, ← degreeSequenceSum_def, hm]
  have hsplit : ∑ v ∈ K, d v + ∑ v ∈ B, d v = ∑ v ∈ awakeMid v₀ ord r₂, d v :=
    sum_sdiff (hBr₂.trans (awake_sub_awakeMid v₀ ord r₂))
  have := htot B; have := htot (awakeMid v₀ ord r₂)
  exact ⟨⟨w₀, hw₀K⟩, fun u hu v hv ↦ (hreach_K u hu).symm.trans (hreach_K v hv), hKclosed, by omega⟩

omit [Fintype V] [LinearOrder V] in
private theorem reachable_mem_of_closed {G : SimpleGraph V} {S : Finset V}
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) {u v : V} (hu : u ∈ S) (h : G.Reachable u v) :
    v ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

/-- If `d v₀ > 0` and `r` is the first component-completion rank, then `awakeMid v₀ ord r` is
precisely the connected component of `v₀`, with size at most `2 * m - nRem (r + 1)`. -/
theorem first_comp_subset_of_compEnd (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) (hv₀ : 0 < d v₀) {r : ℕ} (hr : r < 2 * m)
    (hce : isCompEnd v₀ ord r) (hfirst : ∀ u < r, ¬ isCompEnd v₀ ord u) :
    (∀ v, (configOfOrd hm v₀ ord).toSimpleGraph.Reachable v₀ v ↔ v ∈ awakeMid v₀ ord r) ∧
    #(awakeMid v₀ ord r) ≤ 2 * m - nRem (runExplore d v₀ ord (r + 1)) := by
  have h := reachable_in_comp_interval hm v₀ ord (Nat.zero_le r) hr hce
    (fun u _ hu ↦ hfirst u hu) (Or.inl rfl)
  simp only [↓reduceIte, sdiff_empty] at h; obtain ⟨_, hreach, hclosed, _⟩ := h
  obtain ⟨_, _, hv₁, hinit⟩ := initState_of_pos d v₀ ⟨v₀, hv₀⟩
  have hv₀M : v₀ ∈ awakeMid v₀ ord r := awake_sub_awakeMid v₀ ord r
    (awake_mono v₀ ord (Nat.zero_le r) (by rw [runExplore_zero, hinit]; simp [hv₁ hv₀]))
  exact ⟨fun v ↦ ⟨reachable_mem_of_closed hclosed hv₀M, hreach v₀ hv₀M v⟩,
    card_awakeMid_le_of_isCompEnd hm v₀ ord hce⟩

/-- Every active interval `[r_lo, r_hi)` with no component completions determines an exact
connected component `K_verts` bounded by consecutive component completions `R₁ ≤ r_lo` and
`r_hi ≤ R₂ < 2 * m`, and every other component is either an isolated degree-`0` vertex, contained
in the prefix before `R₁`, or contained in the suffix after `R₂`. -/
theorem comp_of_active_interval (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r_lo r_hi : ℕ} (hlo_hi : r_lo ≤ r_hi) (hhi : r_hi < 2 * m)
    (hno : ∀ u, r_lo ≤ u → u < r_hi → ¬ isCompEnd v₀ ord u)
    (hact : (runExplore d v₀ ord r_lo).inHand.isSome) :
    ∃ R₁ R₂ : ℕ, R₁ ≤ r_lo ∧ r_hi ≤ R₂ ∧ R₂ < 2 * m ∧
      (R₁ = 0 ∨ isCompEnd v₀ ord (R₁ - 1)) ∧ isCompEnd v₀ ord R₂ ∧
      (∀ u, R₁ ≤ u → u < R₂ → ¬ isCompEnd v₀ ord u) ∧
      let B := if R₁ = 0 then (∅ : Finset V) else awakeMid v₀ ord (R₁ - 1)
      let K_verts := awakeMid v₀ ord R₂ \ B
      let G := (configOfOrd hm v₀ ord).toSimpleGraph
      K_verts.Nonempty ∧ (∀ u ∈ K_verts, ∀ v ∈ K_verts, G.Reachable u v) ∧
      (∀ u ∈ K_verts, ∀ v, G.Adj u v → v ∈ K_verts) ∧
      ∑ v ∈ K_verts, d v = nRem (runExplore d v₀ ord R₁) - nRem (runExplore d v₀ ord (R₂ + 1)) ∧
      ∀ w ∉ K_verts, ∃ K' : Finset V, (∀ v, v ∈ K' ↔ G.Reachable w v) ∧
        ((d w = 0 ∧ K' = {w}) ∨
        (0 < R₁ ∧ K' ⊆ awakeMid v₀ ord (R₁ - 1) ∧
          #K' ≤ 2 * m - nRem (runExplore d v₀ ord r_lo)) ∨
        K' ⊆ univ \ awakeMid v₀ ord R₂) := by
  classical
  have hstay : ∀ k, r_lo ≤ k → k ≤ 2 * m →
      (∀ u, r_lo ≤ u → u < k → ¬ isCompEnd v₀ ord u) → (runExplore d v₀ ord k).inHand.isSome := by
    intro k hk₁ hk₂ hnc_all
    induction hk₁ with
    | refl => exact hact
    | @step t ht ih =>
      have ht_lt := Nat.lt_of_succ_le hk₂
      have hprev := ih ht_lt.le fun u hu₁ hu₂ ↦ hnc_all u hu₁ (Nat.lt_succ_of_lt hu₂)
      rw [runExplore_succ_of_lt d v₀ ord ht_lt]
      by_cases hs : ord ⟨t, ht_lt⟩ ∈ (runExplore d v₀ ord t).living
      · obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp hprev
        exact ((stepState_pair _ hs ha).2.2.2.2.2.2.2.2.1
          (ne_empty_iff_nonempty.mp fun hE ↦ hnc_all t ht (Nat.lt_succ_self t) ⟨ht_lt, hs, hE⟩)).2
      · rw [stepState_of_notMem _ hs]; exact hprev
  have hexR₂ : ∃ r ∈ Ico r_hi (2 * m), isCompEnd v₀ ord r := by
    by_contra hall; push Not at hall
    have hend := hstay (2 * m) (hlo_hi.trans hhi.le) le_rfl fun u hu₁ hu₂ ↦
      if hlt : u < r_hi then hno u hu₁ hlt else hall u (mem_Ico.mpr ⟨Nat.not_lt.mp hlt, hu₂⟩)
    rw [(runExplore_end hm v₀ ord).2.1] at hend; simp at hend
  set S₂ := (Ico r_hi (2 * m)).filter (isCompEnd v₀ ord)
  have hS₂ : S₂.Nonempty := by obtain ⟨r, hr, hce⟩ := hexR₂; exact ⟨r, mem_filter.mpr ⟨hr, hce⟩⟩
  set R₂ := S₂.min' hS₂; have hR₂_mem := mem_filter.mp (min'_mem S₂ hS₂)
  obtain ⟨hR₂_ge, hR₂_lt⟩ := mem_Ico.mp hR₂_mem.1; have hR₂_ce := hR₂_mem.2
  set S₁ := (range r_lo).filter (isCompEnd v₀ ord)
  let R₁ : ℕ := if hS₁ : S₁.Nonempty then S₁.max' hS₁ + 1 else 0
  have hR₁_le : R₁ ≤ r_lo := by
    dsimp only [R₁]; split_ifs with hS₁
    · exact Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp (max'_mem S₁ hS₁)).1)
    · exact Nat.zero_le _
  have hR₁_start : R₁ = 0 ∨ isCompEnd v₀ ord (R₁ - 1) := by
    dsimp only [R₁]; split_ifs with hS₁
    · exact Or.inr (by simpa using (mem_filter.mp (max'_mem S₁ hS₁)).2)
    · exact Or.inl rfl
  have hR₁_no : ∀ u, R₁ ≤ u → u < R₂ → ¬ isCompEnd v₀ ord u := fun u hu₁ hu₂ hce ↦ by
    by_cases hlt_lo : u < r_lo
    · have hS₁ : S₁.Nonempty := ⟨u, mem_filter.mpr ⟨mem_range.mpr hlt_lo, hce⟩⟩
      have hR₁_eq : R₁ = S₁.max' hS₁ + 1 := by simp only [R₁, hS₁, ↓reduceDIte]
      have := le_max' S₁ u (mem_filter.mpr ⟨mem_range.mpr hlt_lo, hce⟩); omega
    · by_cases hlt_hi : u < r_hi
      · exact hno u (Nat.not_lt.mp hlt_lo) hlt_hi hce
      · exact not_lt_of_ge (min'_le S₂ u (mem_filter.mpr
          ⟨mem_Ico.mpr ⟨Nat.not_lt.mp hlt_hi, hu₂.trans hR₂_lt⟩, hce⟩)) hu₂
  obtain ⟨hKne, hKreach, hKclosed, hKsum⟩ := reachable_in_comp_interval hm v₀ ord
    (hR₁_le.trans (hlo_hi.trans hR₂_ge)) hR₂_lt hR₂_ce hR₁_no hR₁_start
  refine ⟨R₁, R₂, hR₁_le, hR₂_ge, hR₂_lt, hR₁_start, hR₂_ce, hR₁_no,
    hKne, hKreach, hKclosed, hKsum, fun w hwK ↦ ?_⟩
  set B := if R₁ = 0 then (∅ : Finset V) else awakeMid v₀ ord (R₁ - 1)
  set G := (configOfOrd hm v₀ ord).toSimpleGraph
  refine ⟨univ.filter (G.Reachable w), fun v ↦ by simp, ?_⟩
  by_cases hdw : d w = 0
  · refine Or.inl ⟨hdw, ?_⟩
    ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h ▸ SimpleGraph.Reachable.refl v⟩
    cases p with
    | nil => rfl
    | cons hadj _ =>
      obtain ⟨_, i, _⟩ := (Configuration.toSimpleGraph_adj _ _ _).mp hadj
      exact absurd i.isLt (by omega)
  · by_cases hwM₂ : w ∈ awakeMid v₀ ord R₂
    · have hwB : w ∈ B := by by_contra h; exact hwK (mem_sdiff.mpr ⟨hwM₂, h⟩)
      have hR₁_pos : 0 < R₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [B, h0] at hwB
      have hce₁ := hR₁_start.resolve_left hR₁_pos.ne'
      have hsub : univ.filter (G.Reachable w) ⊆ awakeMid v₀ ord (R₁ - 1) := fun v hv ↦
        reachable_mem_of_closed
          (fun u hu x hadj ↦ awakeMid_closed_of_isCompEnd hm v₀ ord hce₁ hu hadj)
          (by simpa [B, hR₁_pos.ne'] using hwB) (mem_filter.mp hv).2
      have hcardB := card_awakeMid_le_of_isCompEnd hm v₀ ord hce₁
      rw [Nat.sub_add_cancel hR₁_pos] at hcardB
      exact Or.inr (Or.inl ⟨hR₁_pos, hsub, (card_le_card hsub).trans
        (hcardB.trans (Nat.sub_le_sub_left (nRem_antitone v₀ ord hR₁_le) _))⟩)
    · exact Or.inr (Or.inr fun v hv ↦ mem_sdiff.mpr ⟨mem_univ v, fun hvM₂ ↦ hwM₂
        (reachable_mem_of_closed
          (fun u hu x hadj ↦ awakeMid_closed_of_isCompEnd hm v₀ ord hR₂_ce hu hadj)
          hvM₂ (show G.Reachable w v from (mem_filter.mp hv).2).symm)⟩)

/-! ### 4. Deterministic Reflection Bound -/

/-- Unperturbed active-stub difference `nRem(r) - unpertStubCount(r)` in `ℤ`. -/
def unpertActive (v₀ : V) (ord : StubOrder d m) (r : ℕ) : ℤ :=
  (nRem (runExplore d v₀ ord r) : ℤ) - (unpertStubCount ord r : ℤ)

theorem unpertActive_def (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    unpertActive v₀ ord r = (nRem (runExplore d v₀ ord r) : ℤ) - (unpertStubCount ord r : ℤ) := by
  rfl

/-- Awake vertices all of whose stubs still have rank at least `r`. -/
def excessAwake (v₀ : V) (ord : StubOrder d m) (r : ℕ) : Finset V :=
  (runExplore d v₀ ord r).awake.filter fun v ↦ ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val

theorem excessAwake_def (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    excessAwake v₀ ord r =
      (runExplore d v₀ ord r).awake.filter fun v ↦ ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val := by
  rfl

/-- Total stub count of `excessAwake` vertices at rank `r`. -/
def excessStubs (v₀ : V) (ord : StubOrder d m) (r : ℕ) : ℕ := ∑ v ∈ excessAwake v₀ ord r, d v

theorem excessStubs_def (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    excessStubs v₀ ord r = ∑ v ∈ excessAwake v₀ ord r, d v := by rfl

/-- Mid-step awake vertices all of whose stubs have rank at least `r + 1`. -/
def excessAwakeMid (v₀ : V) (ord : StubOrder d m) (r : ℕ) : Finset V :=
  (awakeMid v₀ ord r).filter fun v ↦ ∀ i : Fin (d v), r + 1 ≤ (ord.symm ⟨v, i⟩).val

theorem excessAwakeMid_def (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    excessAwakeMid v₀ ord r =
      (awakeMid v₀ ord r).filter fun v ↦ ∀ i : Fin (d v), r + 1 ≤ (ord.symm ⟨v, i⟩).val := by rfl

/-- Total stub count of `excessAwakeMid` vertices at rank `r`. -/
def excessStubsMid (v₀ : V) (ord : StubOrder d m) (r : ℕ) : ℕ := ∑ v ∈ excessAwakeMid v₀ ord r, d v

theorem excessStubsMid_def (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    excessStubsMid v₀ ord r = ∑ v ∈ excessAwakeMid v₀ ord r, d v := by rfl

/-- Exact decomposition of `unpertStubCount` into sleeping stubs plus `excessStubs`. -/
theorem unpertStubCount_eq_sleeping_add_excess (v₀ : V) (ord : StubOrder d m) {r : ℕ}
    (hr : r ≤ 2 * m) :
    unpertStubCount ord r = (∑ v ∉ (runExplore d v₀ ord r).awake, d v) + excessStubs v₀ ord r := by
  have hI := runExplore_stateInv v₀ ord hr
  rw [unpertStubCount_def, excessStubs_def, excessAwake_def,
    ← sum_add_sum_compl (runExplore d v₀ ord r).awake, add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr fun hc ↦
    absurd (fun i ↦ hI.rank_ge ⟨v, i⟩ (hI.sleeping_living v (mem_compl.mp hv) i)) hc)
    (sum_filter _ _).symm

/-- Exact algebraic identity linking `activeCount`, `unpertActive`, and `excessStubs`. -/
theorem active_eq_unpertActive_add_excess (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    (activeCount (runExplore d v₀ ord r) : ℤ) =
      unpertActive v₀ ord r + (excessStubs v₀ ord r : ℤ) := by
  have := nRem_eq_sleeping_add_active (runExplore_stateInv v₀ ord hr).sleeping_living
  have := unpertStubCount_eq_sleeping_add_excess v₀ ord hr; rw [unpertActive_def]; omega

/-- Mid-step excess stubs never exceed the pre-step excess stubs. -/
theorem excessStubsMid_le (v₀ : V) (ord : StubOrder d m) (r : ℕ) :
    excessStubsMid v₀ ord r ≤ excessStubs v₀ ord r := by
  rw [excessStubsMid_def, excessStubs_def]
  refine sum_le_sum_of_subset fun v hv ↦ ?_
  obtain ⟨hvM, hall⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨?_, fun i ↦ Nat.le_of_succ_le (hall i)⟩
  rw [awakeMid_def] at hvM
  split_ifs at hvM with hr hs
  · exact (mem_insert.mp hvM).resolve_left fun h ↦ by
      subst h; have := hall (ord ⟨r, hr⟩).2
      have : (ord.symm ⟨(ord ⟨r, hr⟩).1, (ord ⟨r, hr⟩).2⟩).val = r := by simp
      omega
  · exact hvM
  · exact hvM

/-- Outside component-completion ranks, `excessStubs` is non-increasing. -/
theorem excessStubs_step_le_of_not_isCompEnd (v₀ : V) (ord : StubOrder d m) {r : ℕ}
    (hr : r < 2 * m) (hnc : ¬ isCompEnd v₀ ord r) :
    excessStubs v₀ ord (r + 1) ≤ excessStubs v₀ ord r := by
  have : excessStubs v₀ ord (r + 1) = excessStubsMid v₀ ord r := by
    rw [excessStubs_def, excessStubsMid_def, excessAwake_def, excessAwakeMid_def,
      awake_succ_of_not_isCompEnd v₀ ord hr hnc]
  exact this ▸ excessStubsMid_le v₀ ord r

private theorem excessStubs_zero_le_maxDeg (v₀ : V) (ord : StubOrder d m) :
    excessStubs v₀ ord 0 ≤ maxDeg d := by
  rw [excessStubs_def, excessAwake_def, runExplore_zero]
  by_cases h : ∃ v : V, 0 < d v
  · obtain ⟨v₁, _, _, hinit⟩ := initState_of_pos d v₀ h
    rw [hinit]
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans
      ((sum_singleton d v₁).le.trans (le_maxDeg d v₁))
  · push Not at h; rw [initState_of_zero d v₀ fun v ↦ Nat.eq_zero_of_le_zero (h v)]; simp

private theorem activeCount_succ_le_maxDeg_of_isCompEnd (v₀ : V) (ord : StubOrder d m) {r : ℕ}
    (hce : isCompEnd v₀ ord r) :
    activeCount (runExplore d v₀ ord (r + 1)) ≤ maxDeg d := by
  obtain ⟨hr, hs, hE⟩ := hce
  obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp
    ((runExplore_stateInv v₀ ord hr.le).living_imp_inHand ⟨_, hs⟩)
  rw [activeCount_def, runExplore_succ_of_lt d v₀ ord hr]
  by_cases hL : ((runExplore d v₀ ord r).living.erase (ord ⟨r, hr⟩)).Nonempty
  · obtain ⟨aN, _, haNW, hawEq, hLeq, hHeq⟩ :=
      (stepState_pair _ hs ha).2.2.2.2.2.2.2.2.2 hL hE
    rw [hawEq, hLeq, hHeq]; simp only [Option.isSome_some, ↓reduceIte]
    set w := (((runExplore d v₀ ord r).living.erase (ord ⟨r, hr⟩)).image Sigma.fst).min'
      (hL.image _)
    have hsub : (((runExplore d v₀ ord r).living.erase (ord ⟨r, hr⟩)).erase aN).filter
          (fun x ↦ x.1 ∈ insert w (insert (ord ⟨r, hr⟩).1 (runExplore d v₀ ord r).awake)) ⊆
        (univ.filter (fun x : Stub d ↦ x.1 ∈ ({w} : Finset V))).erase aN := fun x hx ↦ by
      obtain ⟨hxL, hxA⟩ := mem_filter.mp hx
      refine mem_erase.mpr ⟨ne_of_mem_erase hxL, mem_filter.mpr ⟨mem_univ x, mem_singleton.mpr ?_⟩⟩
      exact (mem_insert.mp hxA).resolve_right fun hmem ↦
        notMem_empty x (hE ▸ mem_filter.mpr ⟨mem_of_mem_erase hxL, hmem⟩)
    have haNw : aN ∈ univ.filter (fun x : Stub d ↦ x.1 ∈ ({w} : Finset V)) :=
      mem_filter.mpr ⟨mem_univ _, mem_singleton.mpr haNW⟩
    have hcw : #(univ.filter fun x : Stub d ↦ x.1 ∈ ({w} : Finset V)) = d w := by
      rw [card_filter_stub_fst_mem, sum_singleton]
    have hle := card_le_card hsub; rw [card_erase_of_mem haNw, hcw] at hle
    have : 1 ≤ d w := hcw ▸ card_pos.mpr ⟨aN, haNw⟩; have := le_maxDeg d w; omega
  · rw [stepState_of_empty _ hs ha hL]; simp

/-- Deterministic Skorokhod-type reflection bound on `excessStubs`. -/
theorem excessStubs_reflection (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    (excessStubs v₀ ord r : ℤ) ≤
      (((range (r + 1)).sup (fun u ↦ (-unpertActive v₀ ord u).toNat) : ℕ) : ℤ) +
        (maxDeg d : ℤ) := by
  induction r with
  | zero => have := excessStubs_zero_le_maxDeg v₀ ord; omega
  | succ r ih =>
    have hr_lt := Nat.lt_of_succ_le hr
    by_cases hce : isCompEnd v₀ ord r
    · have := activeCount_succ_le_maxDeg_of_isCompEnd v₀ ord hce
      have := active_eq_unpertActive_add_excess v₀ ord hr
      have : (-unpertActive v₀ ord (r + 1)).toNat ≤
          (range (r + 1 + 1)).sup (fun u ↦ (-unpertActive v₀ ord u).toNat) :=
        Finset.le_sup (f := fun u ↦ (-unpertActive v₀ ord u).toNat)
          (mem_range.mpr (Nat.lt_succ_self (r + 1)))
      omega
    · have := excessStubs_step_le_of_not_isCompEnd v₀ ord hr_lt hce
      have : (range (r + 1)).sup (fun u ↦ (-unpertActive v₀ ord u).toNat) ≤
          (range (r + 1 + 1)).sup (fun u ↦ (-unpertActive v₀ ord u).toNat) :=
        Finset.sup_mono (range_mono (Nat.le_succ (r + 1)))
      have := ih hr_lt.le; omega

/-- Deterministic reflection bound for `excessStubsMid` at any rank `r < 2 * m`. -/
theorem excessStubsMid_reflection (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r < 2 * m) :
    (excessStubsMid v₀ ord r : ℤ) ≤
      (((range (r + 1)).sup (fun u ↦ (-unpertActive v₀ ord u).toNat) : ℕ) : ℤ) + (maxDeg d : ℤ) :=
  (Int.ofNat_le.mpr (excessStubsMid_le v₀ ord r)).trans (excessStubs_reflection v₀ ord hr.le)

/-- Before the first component completion, `excessStubs` never exceeds `maxDeg d`. -/
theorem excessStubs_first_comp (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m)
    (hno : ∀ u < r, ¬ isCompEnd v₀ ord u) : excessStubs v₀ ord r ≤ maxDeg d := by
  induction r with
  | zero => exact excessStubs_zero_le_maxDeg v₀ ord
  | succ r ih =>
    have hr_lt := Nat.lt_of_succ_le hr
    exact (excessStubs_step_le_of_not_isCompEnd v₀ ord hr_lt (hno r (Nat.lt_succ_self r))).trans
      (ih hr_lt.le fun u hu ↦ hno u (Nat.lt_succ_of_lt hu))

/-- Every vertex in `excessAwake` has degree at least `1`, so `#(excessAwake) ≤ excessStubs`. -/
theorem card_excessAwake_le_excessStubs (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    #(excessAwake v₀ ord r) ≤ excessStubs v₀ ord r :=
  (card_eq_sum_ones _).le.trans
    (sum_le_sum fun v hv ↦ (runExplore_stateInv v₀ ord hr).awake_pos v (mem_filter.mp hv).1)

/-- Every vertex in `excessAwakeMid` has degree at least `1`, so
`#(excessAwakeMid) ≤ excessStubsMid`. -/
theorem card_excessAwakeMid_le_excessStubsMid (v₀ : V) (ord : StubOrder d m) {r : ℕ}
    (hr : r ≤ 2 * m) : #(excessAwakeMid v₀ ord r) ≤ excessStubsMid v₀ ord r :=
  (card_eq_sum_ones _).le.trans
    (sum_le_sum fun _v hv ↦ awake_pos_of_mem_awakeMid v₀ ord hr (mem_filter.mp hv).1)

end ImplicitDeg
end Machine
end PaperLib.ProbabilityTheory.ConfigurationModel
