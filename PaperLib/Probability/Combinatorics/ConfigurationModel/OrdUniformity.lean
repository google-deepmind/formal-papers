module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.OrdPairing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Law Pushforward and Component-End Conditioning for Order-Driven Exploration

Exact pushforward uniformity of the deterministic exploration map `configOfOrd` from
`StubOrder d m` onto `Configuration d`, together with component-end stopping ranks,
configuration restriction to unexplored vertices, and prefix-conditioned uniformity.

## Main definitions

- `firstCompEndFrom`, `remDeg`, `restrictConfigOfCompEnd`.

## Main results

- `ordMean_configOfOrd`, `ordProb_configOfOrd`, `firstCompEndFrom_of_ge`,
  `firstCompEndFrom_eq_some_iff`, `firstCompEndFrom_isSome`, `firstCompEndFrom_prefix_dep`,
  `degreeSequenceSum_remDeg_eq`, `restrictConfigOfCompEnd_val`, `restrictConfigOfCompEnd_fst`,
  `restrictConfigOfCompEnd_adj_iff`, `restrictConfigOfCompEnd_comp_card`,
  `ordProb_cond_compEnd_le`.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
-/

public section

open Finset
open ProbabilityTheory.ConfigurationModel

namespace PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 1. List Execution and Sequential Peeling Bijections -/

section PeelingEngine

private theorem card_equiv_eq_factorial {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} (hα : Fintype.card α = n) (hβ : Fintype.card β = n) :
    Fintype.card (α ≃ β) = n.factorial := by
  have e : (α ≃ β) ≃ Equiv.Perm (Fin n) :=
    Equiv.equivCongr (Fintype.equivOfCardEq (by rw [hα, Fintype.card_fin]))
      (Fintype.equivOfCardEq (by rw [hβ, Fintype.card_fin]))
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

private theorem list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := le_antisymm
      ((List.mem_cons.mp ((h b).mpr List.mem_cons_self)).elim (fun heq ↦ heq.symm.le)
        fun hb ↦ (h₁.1 b hb).le)
      ((List.mem_cons.mp ((h a).mp List.mem_cons_self)).elim (fun heq ↦ heq.symm.le)
        fun ha ↦ (h₂.1 a ha).le)
    subst hab; congr 1
    refine list_eq_of_pairwise_lt h₁.2 h₂.2 fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact (List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx))).resolve_left
        (ne_of_gt (h₁.1 x hx))
    · exact (List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx))).resolve_left
        (ne_of_gt (h₂.1 x hx))

private theorem list_filter_ofFn_succAbove {α : Type*} :
    ∀ {n : ℕ} (f : Fin (n + 1) → α) (p : Fin (n + 1)) (P : α → Bool),
      P (f p) = false → (∀ i : Fin n, P (f (p.succAbove i)) = true) →
      (List.ofFn f).filter P = List.ofFn (fun i : Fin n ↦ f (p.succAbove i))
  | 0, f, p, P, hp, _ => by
    have hp0 : p = 0 := Fin.ext (by omega)
    subst hp0; simp [List.ofFn_succ, hp]
  | n + 1, f, p, P, hp, hne => by
    revert hp hne; refine Fin.cases ?_ ?_ p
    · intro hp hne; rw [List.ofFn_succ, List.filter_cons, hp]
      have hall : ∀ x ∈ List.ofFn (fun i : Fin (n + 1) ↦ f i.succ), P x = true := by
        rintro _ hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        simpa [Fin.succAbove_zero] using hne i
      simpa [Fin.succAbove_zero] using List.filter_eq_self.mpr hall
    · intro q hp hne
      have hq0 : q.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt q.succ 0 (Fin.succ_pos q)
      have h0 : P (f 0) = true := by simpa [hq0] using hne 0
      rw [List.ofFn_succ, List.filter_cons, h0]
      have ih := list_filter_ofFn_succAbove (fun j : Fin (n + 1) ↦ f j.succ) q P hp fun i ↦ by
        simpa [Fin.succ_succAbove_succ] using hne i.succ
      rw [ih, List.ofFn_succ]; simp [hq0, Fin.succ_succAbove_succ]

private noncomputable def equivPeelTwo {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hcard : Fintype.card α = n + 2) (a₀ : α) :
    (Fin (n + 2) ≃ α) ≃
      Fin (n + 2) × Σ b : {x : α // x ≠ a₀}, (Fin n ≃ {x : α // x ≠ a₀ ∧ x ≠ b.val}) :=
  let toF : (Fin (n + 2) ≃ α) →
      Fin (n + 2) × Σ b : {x : α // x ≠ a₀}, (Fin n ≃ {x : α // x ≠ a₀ ∧ x ≠ b.val}) := fun ord ↦
    let p := ord.symm a₀
    let b : {x : α // x ≠ a₀} :=
      ⟨ord (p.succAbove 0),
        fun h ↦ p.succAbove_ne 0 (ord.injective (h.trans (ord.apply_symm_apply a₀).symm))⟩
    let f : Fin n → {x : α // x ≠ a₀ ∧ x ≠ b.val} := fun i ↦
      ⟨ord (p.succAbove i.succ),
        fun h ↦ p.succAbove_ne i.succ (ord.injective (h.trans (ord.apply_symm_apply a₀).symm)),
        fun h ↦ Fin.succ_ne_zero i (Fin.succAbove_right_injective (ord.injective h))⟩
    have hfinj : Function.Injective f := fun _ _ h ↦
      Fin.succ_injective _ (Fin.succAbove_right_injective (ord.injective (congrArg Subtype.val h)))
    have hcard2 : Fintype.card {x : α // x ≠ a₀ ∧ x ≠ b.val} = n := by
      rw [FixedPointFreeInvolution.card_compl_pair, hcard]; omega
    (p, ⟨b, Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard2]⟩)⟩)
  have hinj : Function.Injective toF := fun ord₁ ord₂ h ↦ by
    have hp : ord₁.symm a₀ = ord₂.symm a₀ := congrArg Prod.fst h
    have hsnd : (toF ord₁).2 = (toF ord₂).2 := congrArg Prod.snd h
    have hb : ord₁ ((ord₁.symm a₀).succAbove 0) = ord₂ ((ord₂.symm a₀).succAbove 0) :=
      congrArg (fun q ↦ q.1.val) hsnd
    have htail : ∀ i : Fin n,
        ord₁ ((ord₁.symm a₀).succAbove i.succ) = ord₂ ((ord₂.symm a₀).succAbove i.succ) :=
          fun i ↦ by
      have h3 : ∀ {b₁ b₂ : {x : α // x ≠ a₀}}
          {f₁ : Fin n ≃ {x : α // x ≠ a₀ ∧ x ≠ b₁.val}}
          {f₂ : Fin n ≃ {x : α // x ≠ a₀ ∧ x ≠ b₂.val}},
          (⟨b₁, f₁⟩ : Σ b : {x : α // x ≠ a₀}, Fin n ≃ {x : α // x ≠ a₀ ∧ x ≠ b.val}) =
            ⟨b₂, f₂⟩ →
          (f₁ i).val = (f₂ i).val := by intro _ _ _ _ heq; cases heq; rfl
      simpa [toF, Equiv.ofBijective_apply] using h3 hsnd
    ext j; by_cases hj : j = ord₁.symm a₀
    · rw [hj, ord₁.apply_symm_apply, hp, ord₂.apply_symm_apply]
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hj
      refine Fin.cases ?_ ?_ q
      · simpa [hp] using hb
      · intro i; simpa [hp] using htail i
  have hcards : Fintype.card (Fin (n + 2) ≃ α) =
      Fintype.card (Fin (n + 2) ×
        Σ b : {x : α // x ≠ a₀}, (Fin n ≃ {x : α // x ≠ a₀ ∧ x ≠ b.val})) := by
    rw [card_equiv_eq_factorial (Fintype.card_fin _) hcard, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_sigma]
    have hsub : ∀ b : {x : α // x ≠ a₀},
        Fintype.card (Fin n ≃ {x : α // x ≠ a₀ ∧ x ≠ b.val}) = n.factorial := fun b ↦
      card_equiv_eq_factorial (Fintype.card_fin n)
        (by rw [FixedPointFreeInvolution.card_compl_pair, hcard]; omega)
    simp_rw [hsub, sum_const, card_univ, smul_eq_mul, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, hcard, show n + 2 - 1 = n + 1 by omega]
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcards⟩)

private def fpfCongr {α β : Type*} (e : α ≃ β) :
    FixedPointFreeInvolution α ≃ FixedPointFreeInvolution β where
  toFun σ := FixedPointFreeInvolution.ofFun (fun y ↦ e (σ (e.symm y)))
    (fun y ↦ by simp) (fun y h ↦ σ.apply_ne_self (e.symm y) (e.injective (by simpa using h)))
  invFun τ := FixedPointFreeInvolution.ofFun (fun x ↦ e.symm (τ (e x)))
    (fun x ↦ by simp) (fun x h ↦ τ.apply_ne_self (e x) (e.symm.injective (by simpa using h)))
  left_inv σ := by ext x; simp
  right_inv τ := by ext y; simp

/-! ### 2. Remaining-Stub State Invariant and Uniform `runSeq` Induction -/

variable {V : Type*} [LinearOrder V] {d : V → ℕ}

private def remFinset (st : ExplorationState d) : Finset (Stub d) :=
  match st.inHand with
  | none => st.living
  | some a => insert a st.living

private theorem mem_remFinset_iff (st : ExplorationState d) (s : Stub d) :
    s ∈ remFinset st ↔ s ∈ st.living ∨ st.inHand = some s := by
  unfold remFinset; cases h : st.inHand with
  | none => simp
  | some a =>
    simp only [mem_insert, Option.some.injEq]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr h1.symm) Or.inl,
      fun h ↦ h.elim Or.inr fun h1 ↦ Or.inl h1.symm⟩

private structure RemStateInv (st : ExplorationState d) : Prop where
  inHand_not_living : ∀ a, st.inHand = some a → a ∉ st.living
  living_imp_inHand : st.living.Nonempty → st.inHand.isSome
  partner_inv : ∀ s, st.partner (st.partner s) = s
  partner_fix : ∀ s, st.partner s = s ↔ s ∈ st.living ∨ st.inHand = some s

private theorem card_remFinset_eq_nRem {st : ExplorationState d} (hI : RemStateInv st) :
    #(remFinset st) = nRem st := by
  unfold remFinset; rw [nRem_def]; cases h : st.inHand with
  | none => simp
  | some a => rw [card_insert_of_notMem (hI.inHand_not_living a h)]; simp [add_comm]

private theorem remFinset_stepState_of_mem {st : ExplorationState d} (hI : RemStateInv st)
    {s a : Stub d} (hs : s ∈ st.living) (ha : st.inHand = some a) :
    remFinset (stepState st s) = st.living.erase s ∧
      remFinset (stepState st s) = ((remFinset st).erase a).erase s := by
  have haL := hI.inHand_not_living a ha
  obtain ⟨_, _, _, hneA, _⟩ := stepState_of_mem st hs ha
  have h1 : remFinset (stepState st s) = st.living.erase s := by
    by_cases hL : (st.living.erase s).Nonempty
    · obtain ⟨aN, haNL, hLeq, hHeq, _⟩ := hneA hL
      ext x; rw [mem_remFinset_iff, hLeq, hHeq, mem_erase, Option.some.injEq]
      by_cases hxa : x = aN <;> [subst hxa; skip] <;> simp_all [Ne.symm]
    · have hE := not_nonempty_iff_eq_empty.mp hL
      ext x; rw [mem_remFinset_iff, stepState_of_empty st hs ha hL]; simp [hE]
  refine ⟨h1, ?_⟩
  rw [h1]; ext x; simp only [mem_erase, mem_remFinset_iff, ha, Option.some.injEq]
  by_cases hxa : x = a <;> [subst hxa; skip] <;> simp_all [Ne.symm]

private theorem remStateInv_stepState {st : ExplorationState d} (hI : RemStateInv st) (s : Stub d) :
    let st' := stepState st s
    RemStateInv st' ∧ st'.living ⊆ st.living ∧ remFinset st' ⊆ remFinset st ∧
    (∀ x ∉ remFinset st, st'.partner x = st.partner x) := by
  by_cases hs : s ∈ st.living
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hI.living_imp_inHand ⟨s, hs⟩)
    have haL := hI.inHand_not_living a ha; have has : a ≠ s := fun h ↦ haL (h ▸ hs)
    have hpa : st.partner a = a := (hI.partner_fix a).mpr (Or.inr ha)
    have hps : st.partner s = s := (hI.partner_fix s).mpr (Or.inl hs)
    obtain ⟨_, hLsub, hpEq, hneA, _⟩ := stepState_of_mem st hs ha
    set st' := stepState st s
    have hrem_eq : remFinset st' = st.living.erase s := (remFinset_stepState_of_mem hI hs ha).1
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
    have hI' : RemStateInv st' := by
      by_cases hL : (st.living.erase s).Nonempty
      · obtain ⟨aN, _, hLeq, hHeq, _⟩ := hneA hL
        exact ⟨fun b hb ↦ by rw [hHeq] at hb; cases hb; exact hLeq ▸ notMem_erase _ _,
          fun _ ↦ by rw [hHeq]; rfl, hp_inv, fun x ↦ by rw [hp_fix x, ← hrem_eq, mem_remFinset_iff]⟩
      · have hst' : st' =
            { awake := insert s.1 st.awake, living := ∅, inHand := none,
              partner := Function.update (Function.update st.partner a s) s a } :=
          stepState_of_empty st hs ha hL
        exact ⟨fun _ hb ↦ (by rw [hst'] at hb; cases hb),
          fun hne ↦ absurd (hst' ▸ hne) Finset.not_nonempty_empty,
          hp_inv, fun x ↦ by rw [hp_fix x, ← hrem_eq, mem_remFinset_iff]⟩
    refine ⟨hI', hLsub.trans (erase_subset _ _),
      hrem_eq ▸ (erase_subset _ _).trans (fun x hx ↦ (mem_remFinset_iff st x).mpr (Or.inl hx)),
      fun x hx ↦ ?_⟩
    rw [mem_remFinset_iff, not_or] at hx
    have hxs : x ≠ s := fun h ↦ hx.1 (h ▸ hs)
    have hxa : x ≠ a := fun h ↦ hx.2 (by rw [ha, h])
    rw [hpEq, Function.update_of_ne hxs, Function.update_of_ne hxa]
  · rw [stepState_of_notMem st hs]
    exact ⟨hI, Subset.rfl, Subset.rfl, fun _ _ ↦ rfl⟩

private def runSeq (st : ExplorationState d) : List (Stub d) → ExplorationState d
  | [] => st
  | s :: L => runSeq (stepState st s) L

private theorem runSeq_inv {st : ExplorationState d} (hI : RemStateInv st) (L : List (Stub d)) :
    RemStateInv (runSeq st L) ∧ (runSeq st L).living ⊆ st.living ∧
    remFinset (runSeq st L) ⊆ remFinset st ∧
    (∀ x ∉ remFinset st, (runSeq st L).partner x = st.partner x) := by
  induction L generalizing st with
  | nil => exact ⟨hI, Subset.rfl, Subset.rfl, fun _ _ ↦ rfl⟩
  | cons s L ih =>
    obtain ⟨hI1, hL1, hR1, hP1⟩ := remStateInv_stepState hI s
    obtain ⟨hI2, hL2, hR2, hP2⟩ := ih hI1
    exact ⟨hI2, hL2.trans hL1, hR2.trans hR1,
      fun x hx ↦ (hP2 x fun h ↦ hx (hR1 h)).trans (hP1 x hx)⟩

private theorem runSeq_filter {st : ExplorationState d} (hI : RemStateInv st)
    {S : Finset (Stub d)} (hS : st.living ⊆ S) (L : List (Stub d)) :
    runSeq st (L.filter fun x ↦ decide (x ∈ S)) = runSeq st L := by
  induction L generalizing st with
  | nil => rfl
  | cons s L ih =>
    rw [List.filter_cons]; by_cases hs : s ∈ S
    · simp only [hs, decide_true, runSeq]
      exact ih (remStateInv_stepState hI s).1 ((remStateInv_stepState hI s).2.1.trans hS)
    · simp only [hs, decide_false, runSeq]
      rw [stepState_of_notMem st fun h ↦ hs (hS h)]; exact ih hI hS

private theorem runSeq_end_of_mem {st : ExplorationState d} (hI : RemStateInv st)
    {k : ℕ} (hcard : #(remFinset st) = 2 * k) {L : List (Stub d)}
    (hmem : ∀ x ∈ st.living, x ∈ L) : remFinset (runSeq st L) = ∅ := by
  have hLempty : ∀ {st : ExplorationState d}, RemStateInv st →
      ∀ (L : List (Stub d)), (∀ x ∈ st.living, x ∈ L) → (runSeq st L).living = ∅ := by
    intro st hI L; induction L generalizing st with
    | nil =>
      intro h; exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ absurd (h x hx) List.not_mem_nil
    | cons s L ih =>
      intro h; rw [runSeq]; obtain ⟨hI1, hL1, _, _⟩ := remStateInv_stepState hI s
      refine ih hI1 fun x hx ↦ (List.mem_cons.mp (h x (hL1 hx))).resolve_left ?_
      by_cases hs : s ∈ st.living
      · obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp (hI.living_imp_inHand ⟨s, hs⟩)
        exact ne_of_mem_erase ((stepState_of_mem st hs ha).2.1 hx)
      · exact fun heq ↦ hs (heq ▸ hL1 hx)
  have heven : ∀ {st : ExplorationState d}, RemStateInv st → Even #(remFinset st) →
      ∀ (L : List (Stub d)), Even #(remFinset (runSeq st L)) := by
    intro st hI hev L; induction L generalizing st with
    | nil => exact hev
    | cons s L ih =>
      rw [runSeq]; refine ih (remStateInv_stepState hI s).1 ?_
      by_cases hs : s ∈ st.living
      · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hI.living_imp_inHand ⟨s, hs⟩)
        have haR : a ∈ remFinset st := (mem_remFinset_iff st a).mpr (Or.inr ha)
        have hsR : s ∈ (remFinset st).erase a := mem_erase.mpr
          ⟨fun h ↦ hI.inHand_not_living a ha (h ▸ hs), (mem_remFinset_iff st s).mpr (Or.inl hs)⟩
        rw [(remFinset_stepState_of_mem hI hs ha).2, card_erase_of_mem hsR, card_erase_of_mem haR]
        obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩
      · rw [stepState_of_notMem st hs]; exact hev
  have hL0 := hLempty hI L hmem; have hev0 := heven hI ⟨k, by omega⟩ L
  have hI0 := (runSeq_inv hI L).1
  cases hH : (runSeq st L).inHand with
  | none => unfold remFinset; rw [hH, hL0]
  | some _ =>
    have : #(remFinset (runSeq st L)) = 1 := by
      rw [card_remFinset_eq_nRem hI0, nRem_def, hL0, hH]; simp
    obtain ⟨t, ht⟩ := hev0; omega

private def listOfEquiv {S : Finset (Stub d)} {n : ℕ} (ord : Fin n ≃ ↥S) : List (Stub d) :=
  List.ofFn fun i : Fin n ↦ (ord i).val

private def fpfOfRun (st : ExplorationState d) (hI : RemStateInv st) {k : ℕ}
    (hcard : #(remFinset st) = 2 * k) (ord : Fin (2 * k) ≃ ↥(remFinset st)) :
    FixedPointFreeInvolution ↥(remFinset st) :=
  let fin := runSeq st (listOfEquiv ord)
  have hEnd : remFinset fin = ∅ := runSeq_end_of_mem hI hcard fun x hx ↦
    List.mem_ofFn.mpr ⟨ord.symm ⟨x, (mem_remFinset_iff st x).mpr (Or.inl hx)⟩, by simp⟩
  have hInv := runSeq_inv hI (listOfEquiv ord)
  have hClosed : ∀ x : ↥(remFinset st), fin.partner x.val ∈ remFinset st := fun x ↦ by
    by_contra hnot
    have hpx : st.partner (fin.partner x.val) = x.val :=
      (hInv.2.2.2 (fin.partner x.val) hnot).symm.trans (hInv.1.partner_inv x.val)
    have hstx : st.partner x.val = x.val :=
      (hI.partner_fix x.val).mpr ((mem_remFinset_iff st x.val).mp x.property)
    have hEq : fin.partner x.val = x.val := by
      rw [← hI.partner_inv (fin.partner x.val), hpx, hstx]
    exact notMem_empty _ (hEnd ▸ (mem_remFinset_iff fin x.val).mpr
      ((hInv.1.partner_fix x.val).mp hEq))
  FixedPointFreeInvolution.ofFun (fun x ↦ ⟨fin.partner x.val, hClosed x⟩)
    (fun x ↦ Subtype.ext (hInv.1.partner_inv x.val))
    (fun x h ↦ notMem_empty _ (hEnd ▸ (mem_remFinset_iff fin x.val).mpr
      ((hInv.1.partner_fix x.val).mp (congrArg Subtype.val h))))

private theorem sum_fpfOfRun_eq (k : ℕ) :
    ∀ (st : ExplorationState d) (hI : RemStateInv st) (hcard : #(remFinset st) = 2 * k)
      (g : FixedPointFreeInvolution ↥(remFinset st) → ℝ),
      ∑ ord : Fin (2 * k) ≃ ↥(remFinset st), g (fpfOfRun st hI hcard ord) =
        ((2 ^ k * k.factorial : ℕ) : ℝ) *
          ∑ τ : FixedPointFreeInvolution ↥(remFinset st), g τ := by
  induction k with
  | zero =>
    intro st hI hcard g
    have hempty : IsEmpty ↥(remFinset st) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe, hcard]
    have hempty0 : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Nat.not_lt_zero i.val i.isLt⟩
    have : Unique (Fin (2 * 0) ≃ ↥(remFinset st)) :=
      ⟨⟨@Equiv.equivOfIsEmpty _ _ hempty0 hempty⟩, fun e ↦ Equiv.ext fun i ↦ hempty0.elim i⟩
    have : Unique (FixedPointFreeInvolution ↥(remFinset st)) :=
      FixedPointFreeInvolution.instUniqueOfIsEmpty
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have heq : fpfOfRun st hI hcard default = default := Subsingleton.elim _ _
    simp [heq]
  | succ k ih =>
    intro st hI hcard g
    have hHsome : st.inHand.isSome := by
      cases hH : st.inHand with
      | some _ => rfl
      | none =>
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(remFinset st))
        exact absurd (hI.living_imp_inHand
          ⟨x, ((mem_remFinset_iff st x).mp hx).resolve_right (by rw [hH]; simp)⟩) (by rw [hH]; simp)
    obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.mp hHsome
    let a₀' : ↥(remFinset st) := ⟨a₀, (mem_remFinset_iff st a₀).mpr (Or.inr ha₀)⟩
    have ha₀L : a₀ ∉ st.living := hI.inHand_not_living a₀ ha₀
    let ePeel : (Fin (2 * (k + 1)) ≃ ↥(remFinset st)) ≃
        Fin (2 * (k + 1)) × Σ b : {x : ↥(remFinset st) // x ≠ a₀'},
          (Fin (2 * k) ≃ {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b.val}) :=
      equivPeelTwo (n := 2 * k) (by rw [Fintype.card_coe, hcard]; rfl) a₀'
    rw [(Fintype.sum_equiv ePeel.symm _ _ fun _ ↦ rfl).symm, Fintype.sum_prod_type]
    have hinner : ∀ p : Fin (2 * (k + 1)),
        ∑ s : Σ b : {x : ↥(remFinset st) // x ≠ a₀'},
            (Fin (2 * k) ≃ {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b.val}),
          g (fpfOfRun st hI hcard (ePeel.symm (p, s))) =
        ((2 ^ k * k.factorial : ℕ) : ℝ) *
          ∑ τ : FixedPointFreeInvolution ↥(remFinset st), g τ := by
      intro p; rw [Fintype.sum_sigma]
      have hterm : ∀ b : {x : ↥(remFinset st) // x ≠ a₀'},
          ∑ ord' : Fin (2 * k) ≃ {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b.val},
            g (fpfOfRun st hI hcard (ePeel.symm (p, ⟨b, ord'⟩))) =
          ((2 ^ k * k.factorial : ℕ) : ℝ) *
            ∑ τ : FixedPointFreeInvolution {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b.val},
              g (FixedPointFreeInvolution.extendPair a₀' b.val b.property τ) := by
        intro b
        have hbL : b.val.val ∈ st.living :=
          ((mem_remFinset_iff st b.val.val).mp b.val.property).resolve_right
            (by rw [ha₀]; exact fun h ↦ b.property (Subtype.ext (Option.some.inj h).symm))
        let st1 := stepState st b.val.val
        have hI1 : RemStateInv st1 := (remStateInv_stepState hI b.val.val).1
        have hRem1 : remFinset st1 = ((remFinset st).erase a₀).erase b.val.val :=
          (remFinset_stepState_of_mem hI hbL ha₀).2
        have hcard1 : #(remFinset st1) = 2 * k := by
          have hbE : b.val.val ∈ (remFinset st).erase a₀ :=
            mem_erase.mpr ⟨fun h ↦ b.property (Subtype.ext h), b.val.property⟩
          rw [hRem1, card_erase_of_mem hbE, card_erase_of_mem a₀'.property, hcard]; omega
        let eRem : {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b.val} ≃ ↥(remFinset st1) :=
          { toFun := fun x ↦ ⟨x.val.val, by
              rw [hRem1]; exact mem_erase.mpr ⟨fun h ↦ x.property.2 (Subtype.ext h),
                mem_erase.mpr ⟨fun h ↦ x.property.1 (Subtype.ext h), x.val.property⟩⟩⟩
            invFun := fun x ↦
              have hx : x.val ∈ ((remFinset st).erase a₀).erase b.val.val := hRem1 ▸ x.property
              ⟨⟨x.val, mem_of_mem_erase (mem_of_mem_erase hx)⟩,
                fun h ↦ ne_of_mem_erase (mem_of_mem_erase hx) (congrArg Subtype.val h),
                fun h ↦ ne_of_mem_erase hx (congrArg Subtype.val h)⟩
            left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hcongr : ∀ ord' : Fin (2 * k) ≃ {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b.val},
            fpfOfRun st hI hcard (ePeel.symm (p, ⟨b, ord'⟩)) =
              FixedPointFreeInvolution.extendPair a₀' b.val b.property
                ((fpfCongr eRem.symm) (fpfOfRun st1 hI1 hcard1 (ord'.trans eRem))) := by
          intro ord'
          set ord := ePeel.symm (p, ⟨b, ord'⟩)
          have hpe : ePeel ord = (p, ⟨b, ord'⟩) := ePeel.apply_symm_apply _
          have hp_eq : ord p = a₀' := by
            have h1 : ord.symm a₀' = p := congrArg Prod.fst hpe
            rw [← h1, ord.apply_symm_apply]
          have hb_eq : b.val = ord (p.succAbove 0) := by
            have h1 : ord.symm a₀' = p := congrArg Prod.fst hpe
            have h2 := congrArg (fun q ↦ q.2.1.val) hpe
            simpa [ePeel, equivPeelTwo, Equiv.ofBijective_apply, h1] using h2.symm
          have hord'_eq : ∀ i : Fin (2 * k), (ord' i).val = ord (p.succAbove i.succ) := fun i ↦ by
            have h1 : ord.symm a₀' = p := congrArg Prod.fst hpe
            have h3 : ∀ {b₁ b₂ : {x : ↥(remFinset st) // x ≠ a₀'}}
                {f₁ : Fin (2 * k) ≃ {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b₁.val}}
                {f₂ : Fin (2 * k) ≃ {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b₂.val}},
                (⟨b₁, f₁⟩ : Σ b : {x : ↥(remFinset st) // x ≠ a₀'},
                  Fin (2 * k) ≃ {x : ↥(remFinset st) // x ≠ a₀' ∧ x ≠ b.val}) = ⟨b₂, f₂⟩ →
                (f₁ i).val = (f₂ i).val := by intro _ _ _ _ heq; cases heq; rfl
            have h4 := h3 (congrArg Prod.snd hpe)
            have h5 : ((ePeel ord).2.2 i).val = ord (p.succAbove i.succ) := by
              rw [← h1]; rfl
            exact h4.symm.trans h5
          have ha_not1 : a₀ ∉ remFinset st1 := by
            rw [hRem1]; exact fun h ↦ notMem_erase a₀ (remFinset st) (mem_of_mem_erase h)
          have hb_not1 : b.val.val ∉ remFinset st1 := by rw [hRem1]; exact notMem_erase _ _
          have hrun_eq : runSeq st (listOfEquiv ord) =
              runSeq st1 (listOfEquiv (ord'.trans eRem)) := by
            have hlist_filt : (listOfEquiv ord).filter (fun x ↦ decide (x ∈ remFinset st1)) =
                listOfEquiv (ord'.trans eRem) := by
              have hP1 : (listOfEquiv ord).filter (fun x ↦ decide (x ≠ a₀)) =
                  List.ofFn (fun i : Fin (2 * k + 1) ↦ (ord (p.succAbove i)).val) := by
                refine list_filter_ofFn_succAbove (fun j : Fin (2 * (k + 1)) ↦ (ord j).val) p
                  (fun x ↦ decide (x ≠ a₀)) (by simp [hp_eq, a₀']) fun i ↦ ?_
                simp only [decide_eq_true_eq]
                exact fun h ↦ p.succAbove_ne i (ord.injective ((Subtype.ext h).trans hp_eq.symm))
              have hfilt_eq : (listOfEquiv ord).filter (fun x ↦ decide (x ∈ remFinset st1)) =
                  ((listOfEquiv ord).filter (fun x ↦ decide (x ≠ a₀))).filter
                    (fun x ↦ decide (x ∈ remFinset st1)) := by
                rw [List.filter_filter]; refine List.filter_congr fun x _ ↦ ?_
                by_cases hx : x ∈ remFinset st1
                · simp [hx, ne_of_mem_erase (mem_of_mem_erase (hRem1 ▸ hx))]
                · simp [hx]
              rw [hfilt_eq, hP1, List.ofFn_succ, List.filter_cons]
              have hbn : (ord (p.succAbove 0)).val ∉ remFinset st1 := hb_eq ▸ hb_not1
              simp only [hbn, decide_false]
              have hall : ∀ x ∈ List.ofFn (fun i : Fin (2 * k) ↦ (ord (p.succAbove i.succ)).val),
                  decide (x ∈ remFinset st1) = true := by
                rintro _ hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
                simp only [decide_eq_true_eq, hRem1, mem_erase]
                refine ⟨fun h ↦ Fin.succ_ne_zero i (Fin.succAbove_right_injective
                  (ord.injective ((Subtype.ext h).trans hb_eq))),
                  fun h ↦ p.succAbove_ne i.succ (ord.injective ((Subtype.ext h).trans hp_eq.symm)),
                  (ord (p.succAbove i.succ)).property⟩
              rw [List.filter_eq_self.mpr hall]
              unfold listOfEquiv; apply congrArg List.ofFn; funext i
              exact congrArg Subtype.val (hord'_eq i).symm
            have hsub1 : st1.living ⊆ remFinset st1 :=
              fun x hx ↦ (mem_remFinset_iff st1 x).mpr (Or.inl hx)
            rw [← hlist_filt]; unfold listOfEquiv; rw [List.ofFn_succ, runSeq]
            by_cases hp0 : p = 0
            · have hord0 : (ord 0).val = a₀ := congrArg Subtype.val (hp0 ▸ hp_eq)
              have hord1 : (ord (Fin.succ 0)).val = b.val.val := by
                rw [hb_eq, hp0, Fin.succAbove_zero]
              rw [hord0, stepState_of_notMem st ha₀L, List.ofFn_succ, runSeq, hord1,
                ← runSeq_filter hI1 hsub1]
              congr 1; simp only [List.filter_cons, ha_not1, hb_not1, decide_false,
                Bool.false_eq_true, ↓reduceIte]
            · have hord0 : (ord 0).val = b.val.val := by
                rw [hb_eq, Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_of_ne_zero hp0)]; rfl
              rw [hord0, ← runSeq_filter hI1 hsub1]
              congr 1; simp only [List.filter_cons, hb_not1, decide_false, Bool.false_eq_true,
                ↓reduceIte]
          apply FixedPointFreeInvolution.ext; intro x; apply Subtype.ext
          have hst1_p := (stepState_of_mem st hbL ha₀).2.2.1
          have hne_ab : a₀ ≠ b.val.val := fun h ↦ b.property (Subtype.ext h.symm)
          by_cases hxa : x = a₀'
          · subst hxa; simp only [FixedPointFreeInvolution.extendPair_apply_left]
            change (runSeq st (listOfEquiv ord)).partner a₀ = b.val.val
            rw [hrun_eq, (runSeq_inv hI1 _).2.2.2 a₀ ha_not1, hst1_p,
              Function.update_of_ne hne_ab, Function.update_self]
          · by_cases hxb : x = b.val
            · subst hxb; simp only [FixedPointFreeInvolution.extendPair_apply_right]
              change (runSeq st (listOfEquiv ord)).partner b.val.val = a₀
              rw [hrun_eq, (runSeq_inv hI1 _).2.2.2 b.val.val hb_not1, hst1_p, Function.update_self]
            · simp only [FixedPointFreeInvolution.extendPair_apply_of_ne a₀' b.val b.property _
                ⟨hxa, hxb⟩]
              change (runSeq st (listOfEquiv ord)).partner x.val =
                (runSeq st1 (listOfEquiv (ord'.trans eRem))).partner x.val
              rw [hrun_eq]
        simp_rw [hcongr]
        have heqOrd := Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) eRem)
          (fun ord' ↦ g (FixedPointFreeInvolution.extendPair a₀' b.val b.property
            ((fpfCongr eRem.symm) (fpfOfRun st1 hI1 hcard1 (ord'.trans eRem)))))
          (fun ord1 ↦ g (FixedPointFreeInvolution.extendPair a₀' b.val b.property
            ((fpfCongr eRem.symm) (fpfOfRun st1 hI1 hcard1 ord1)))) (fun _ ↦ by congr 2)
        rw [heqOrd, ih st1 hI1 hcard1
          (fun τ ↦ g (FixedPointFreeInvolution.extendPair a₀' b.val b.property
            ((fpfCongr eRem.symm) τ)))]
        exact congrArg _ (Fintype.sum_equiv (fpfCongr eRem.symm) _ _ fun _ ↦ rfl)
      simp_rw [hterm, ← mul_sum]; congr 1
      have hpeel := Fintype.sum_equiv (FixedPointFreeInvolution.peelEquiv a₀') g
        (fun q ↦ g ((FixedPointFreeInvolution.peelEquiv a₀').symm q)) (fun _ ↦ by simp)
      rw [hpeel, Fintype.sum_sigma]; rfl
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; congr 1
    exact_mod_cast show 2 * (k + 1) * (2 ^ k * k.factorial) = 2 ^ (k + 1) * (k + 1).factorial by
      rw [pow_succ, Nat.factorial_succ]; ring

end PeelingEngine

/-! ### 3. Exact Uniform Law Pushforward of `configOfOrd` -/

section UniformLaw

variable {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ} {m : ℕ}

private theorem runExplore_eq_runSeq_slice (v₀ : V) (ord : StubOrder d m)
    {a k : ℕ} (hak : a + k ≤ 2 * m) :
    runExplore d v₀ ord (a + k) =
      runSeq (runExplore d v₀ ord a) (List.ofFn fun i : Fin k ↦ ord ⟨a + i.val, by omega⟩) := by
  induction k generalizing a with
  | zero => simp [runSeq]
  | succ k ih =>
    rw [List.ofFn_succ, runSeq]
    have ha : a < 2 * m := by omega
    have h0 : (⟨a + (0 : Fin (k + 1)).val, by omega⟩ : Fin (2 * m)) = ⟨a, ha⟩ :=
      Fin.ext (Nat.add_zero a)
    rw [h0, ← runExplore_succ_of_lt d v₀ ord ha, show a + (k + 1) = a + 1 + k by omega,
      ih (a := a + 1) (by omega)]
    congr 1; apply congrArg List.ofFn; funext i
    congr 1; apply Fin.ext; simp [add_comm, add_left_comm]

private theorem remStateInv_runExplore (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : ℕ} (hr : r ≤ 2 * m) :
    RemStateInv (runExplore d v₀ ord r) := by
  have hI := runExplore_invariants hm v₀ ord hr
  exact ⟨fun a ha ↦ (hI.1 a ha).1, hI.2.1, hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1⟩

/-- Exact pushforward expectation of any functional `f : Configuration d → ℝ` under `configOfOrd`:
a uniform stub ordering produces a uniformly random configuration in $\mathbb{CM}(\mathbf{d})$. -/
theorem ordMean_configOfOrd (hm : degreeSequenceSum d = 2 * m) (v₀ : V)
    (f : Configuration d → ℝ) :
    ordMean (d := d) (m := m) (fun ord ↦ f (configOfOrd hm v₀ ord)) =
      (∑ C : Configuration d, f C) / (Fintype.card (Configuration d) : ℝ) := by
  have hcardStub : Fintype.card (Stub d) = 2 * m := by rw [card_stub, hm]
  obtain ⟨ord₀⟩ : Nonempty (StubOrder d m) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardStub])⟩
  set st0 := initState d v₀
  have hI0 : RemStateInv st0 := by
    simpa [st0] using remStateInv_runExplore hm v₀ ord₀ (Nat.zero_le _)
  have hcard0 : #(remFinset st0) = 2 * m := by
    rw [card_remFinset_eq_nRem hI0]; simpa [st0, runExplore_zero] using nRem_zero hm v₀ ord₀
  have hremUniv : remFinset st0 = univ := eq_univ_of_card _ (by rw [hcard0, hcardStub])
  let eU : Stub d ≃ ↥(remFinset st0) :=
    { toFun := fun s ↦ ⟨s, hremUniv ▸ mem_univ s⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcfg : ∀ ord : StubOrder d m,
      configOfOrd hm v₀ ord = (fpfCongr eU.symm) (fpfOfRun st0 hI0 hcard0 (ord.trans eU)) := by
    intro ord; apply FixedPointFreeInvolution.ext; intro s; rw [configOfOrd_apply]
    have hrun := runExplore_eq_runSeq_slice v₀ ord (a := 0) (k := 2 * m) (by omega)
    simp only [Nat.zero_add, runExplore_zero] at hrun
    change (runExplore d v₀ ord (2 * m)).partner s =
      (runSeq st0 (listOfEquiv (ord.trans eU))).partner s
    rw [hrun]; rfl
  have hsum : ∑ ord : StubOrder d m, f (configOfOrd hm v₀ ord) =
      ((2 ^ m * m.factorial : ℕ) : ℝ) * ∑ C : Configuration d, f C := by
    simp_rw [hcfg]
    rw [Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) eU) _
      (fun ord1 ↦ f ((fpfCongr eU.symm) (fpfOfRun st0 hI0 hcard0 ord1))) (fun _ ↦ by congr 2),
      sum_fpfOfRun_eq m st0 hI0 hcard0 (fun τ ↦ f ((fpfCongr eU.symm) τ))]
    exact congrArg _ (Fintype.sum_equiv (fpfCongr eU.symm) _ _ fun _ ↦ rfl)
  rw [ordMean_def, hsum, card_stubOrder hm, card_configuration_eq_pairingCount hm]
  have hfac : ((2 * m).factorial : ℝ) =
      (pairingCount m : ℝ) * ((2 ^ m * m.factorial : ℕ) : ℝ) := by
    exact_mod_cast (pairingCount_mul_two_pow_mul_factorial m).symm
  have hpos : ((2 ^ m * m.factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos (by decide) m) (Nat.factorial_pos m)).ne'
  rw [hfac, mul_comm ((2 ^ m * m.factorial : ℕ) : ℝ), mul_div_mul_right _ _ hpos]

/-- Exact pushforward probability: the event `P (configOfOrd hm v₀ ord)` under uniform
`StubOrder d m` has the exact same probability as `P` under uniform `Configuration d`. -/
theorem ordProb_configOfOrd (hm : degreeSequenceSum d = 2 * m) (v₀ : V)
    (P : Configuration d → Prop) [DecidablePred P] :
    ordProb (d := d) (m := m) (fun ord ↦ P (configOfOrd hm v₀ ord)) = configProb d P := by
  rw [ordProb_eq_ordMean_indicator,
    ordMean_configOfOrd hm v₀ (fun C ↦ if P C then (1 : ℝ) else 0), configProb_def, sum_boole]

end UniformLaw

/-! ### 4. Component-End Stopping Rank, Restriction, and Prefix-Conditioned Uniformity -/

section CompEnd

variable {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ} {m : ℕ}

private theorem mem_filter_c {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ @Finset.filter _ p (Classical.decPred p) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter _ p (Classical.decPred p) s x

/-- First component-completion rank at or after `r_lo`, or `none` if none exists. -/
noncomputable def firstCompEndFrom (v₀ : V) (ord : StubOrder d m) (r_lo : ℕ) :
    Option (Fin (2 * m)) :=
  if h : (@Finset.filter _ (fun r : Fin (2 * m) ↦ r_lo ≤ r.val ∧ isCompEnd v₀ ord r.val)
      (Classical.decPred _) univ).Nonempty then
    some (Finset.min' _ h)
  else none

/-- When `2 * m ≤ r_lo`, no rank at or after `r_lo` exists in `Fin (2 * m)`. -/
@[simp] theorem firstCompEndFrom_of_ge (v₀ : V) (ord : StubOrder d m) {r_lo : ℕ}
    (h : 2 * m ≤ r_lo) : firstCompEndFrom v₀ ord r_lo = none := by
  unfold firstCompEndFrom
  have hempty : ¬(@Finset.filter _ (fun r : Fin (2 * m) ↦ r_lo ≤ r.val ∧ isCompEnd v₀ ord r.val)
      (Classical.decPred _) univ).Nonempty := by
    rintro ⟨r, hr⟩; have := (mem_filter_c.mp hr).2.1; omega
  simp only [hempty, ↓reduceDIte]

/-- Characterization of `firstCompEndFrom v₀ ord r_lo = some r`. -/
theorem firstCompEndFrom_eq_some_iff (v₀ : V) (ord : StubOrder d m) (r_lo : ℕ)
    (r : Fin (2 * m)) :
    firstCompEndFrom v₀ ord r_lo = some r ↔
      r_lo ≤ r.val ∧ isCompEnd v₀ ord r.val ∧
        ∀ u, r_lo ≤ u → u < r.val → ¬ isCompEnd v₀ ord u := by
  unfold firstCompEndFrom
  set S := @Finset.filter _ (fun x : Fin (2 * m) ↦ r_lo ≤ x.val ∧ isCompEnd v₀ ord x.val)
    (Classical.decPred _) univ
  constructor
  · intro h; split_ifs at h with hne
    have hr : S.min' hne = r := Option.some.inj h
    have hmem := mem_filter_c.mp (hr ▸ min'_mem S hne)
    refine ⟨hmem.2.1, hmem.2.2, fun u hu1 hu2 hce ↦ ?_⟩
    exact not_lt_of_ge
      (hr ▸ min'_le S ⟨u, hu2.trans r.isLt⟩ (mem_filter_c.mpr ⟨mem_univ _, hu1, hce⟩)) hu2
  · rintro ⟨hr1, hr2, hno⟩
    have hmem : r ∈ S := mem_filter_c.mpr ⟨mem_univ _, hr1, hr2⟩
    have hne : S.Nonempty := ⟨r, hmem⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    refine le_antisymm (min'_le S r hmem) ?_
    by_contra hlt
    have hmin_mem := mem_filter_c.mp (min'_mem S hne)
    exact hno (S.min' hne).val hmin_mem.2.1 (lt_of_not_ge hlt) hmin_mem.2.2

/-- Whenever `r_lo < 2 * m` and a stub is held in hand at rank `r_lo`, a component completion
occurs at or after `r_lo`. -/
theorem firstCompEndFrom_isSome (v₀ : V) (ord : StubOrder d m) {r_lo : ℕ}
    (hr_lo : r_lo < 2 * m) (hact : (runExplore d v₀ ord r_lo).inHand.isSome) :
    (firstCompEndFrom v₀ ord r_lo).isSome := by
  have hm : degreeSequenceSum d = 2 * m := by
    rw [← card_stub, ← Fintype.card_congr ord, Fintype.card_fin]
  obtain ⟨_, R₂, _, hloR₂, hR₂lt, _, hR₂ce, _⟩ :=
    comp_of_active_interval hm v₀ ord le_rfl hr_lo (fun _ h1 h2 ↦ by omega) hact
  have hne : (@Finset.filter _ (fun r : Fin (2 * m) ↦ r_lo ≤ r.val ∧ isCompEnd v₀ ord r.val)
      (Classical.decPred _) univ).Nonempty :=
    ⟨⟨R₂, hR₂lt⟩, mem_filter_c.mpr ⟨mem_univ _, hloR₂, hR₂ce⟩⟩
  unfold firstCompEndFrom; simp only [hne, ↓reduceDIte]; rfl

/-- Prefix measurability of the stopping event `firstCompEndFrom v₀ ord r_lo = some r`. -/
theorem firstCompEndFrom_prefix_dep (v₀ : V) (ord₁ ord₂ : StubOrder d m) (r_lo : ℕ)
    (r : Fin (2 * m)) (h : ∀ i : Fin (2 * m), i.val ≤ r.val → ord₁ i = ord₂ i) :
    firstCompEndFrom v₀ ord₁ r_lo = some r ↔ firstCompEndFrom v₀ ord₂ r_lo = some r := by
  have hce_eq : ∀ u ≤ r.val, isCompEnd v₀ ord₁ u ↔ isCompEnd v₀ ord₂ u := fun u hu ↦ by
    have hlt : u < 2 * m := hu.trans_lt r.isLt
    have hrun := runExplore_congr_prefix v₀ ord₁ ord₂ fun i hi ↦ h i (hi.le.trans hu)
    have hord := h ⟨u, hlt⟩ hu
    rw [isCompEnd_iff, isCompEnd_iff]; simp only [hlt, exists_true_left, hrun, hord]
  rw [firstCompEndFrom_eq_some_iff, firstCompEndFrom_eq_some_iff, hce_eq r.val le_rfl]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun u ↦ imp_congr_right fun _ ↦ imp_congr_right fun hu ↦
      not_congr (hce_eq u hu.le)

/-- Degree sequence restricted to a subset `W : Finset V` of vertices. -/
abbrev remDeg {V : Type*} (d : V → ℕ) (W : Finset V) : {v : V // v ∈ W} → ℕ :=
  fun v ↦ d v.val

private theorem livingMid_eq_filter_sdiff (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val) :
    livingMid v₀ ord r.val =
      univ.filter fun s : Stub d ↦ s.1 ∈ univ \ awakeMid v₀ ord r.val := by
  obtain ⟨hr, hs, hE⟩ := (isCompEnd_iff _ _ _).mp hce
  have hI := runExplore_invariants hm v₀ ord hr.le
  have haw : awakeMid v₀ ord r.val = insert (ord r).1 (runExplore d v₀ ord r.val).awake := by
    rw [awakeMid_def]; simp only [hr, ↓reduceDIte, hs, ↓reduceIte]
  rw [livingMid_def]; simp only [hr, ↓reduceDIte]
  ext ⟨v, i⟩; simp only [mem_erase, mem_filter, mem_univ, true_and, mem_sdiff, haw]
  refine ⟨fun ⟨hne, hL⟩ hv ↦ notMem_empty _ (hE ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hL⟩, hv⟩),
    fun hv ↦ ⟨fun h ↦ hv (by rw [show v = (ord r).1 from congrArg Sigma.fst h]; simp),
      hI.2.2.2.1 v (fun h ↦ hv (mem_insert_of_mem h)) i⟩⟩

/-- At a component-completion rank `r`, the total remaining degree on `univ \ awakeMid` equals
`#(livingMid v₀ ord r.val)` and is even. -/
theorem degreeSequenceSum_remDeg_eq (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val) :
    degreeSequenceSum (remDeg d (univ \ awakeMid v₀ ord r.val)) = #(livingMid v₀ ord r.val) ∧
      Even (degreeSequenceSum (remDeg d (univ \ awakeMid v₀ ord r.val))) := by
  set W := univ \ awakeMid v₀ ord r.val
  have hsum : degreeSequenceSum (remDeg d W) = #(livingMid v₀ ord r.val) := by
    rw [livingMid_eq_filter_sdiff hm v₀ ord hce, card_filter_stub_fst_mem,
      degreeSequenceSum_def, sum_coe_sort W d]
  refine ⟨hsum, ?_⟩
  rw [hsum]; obtain ⟨hr, hs, _⟩ := (isCompEnd_iff _ _ _).mp hce
  have hI := runExplore_invariants hm v₀ ord hr.le
  have hev : Even (nRem (runExplore d v₀ ord r.val)) := hI.2.2.2.2.2.1
  rw [nRem_def] at hev; simp only [hI.2.1 ⟨_, hs⟩, ↓reduceIte] at hev
  rw [livingMid_def]; simp only [hr, ↓reduceDIte, card_erase_of_mem hs]
  obtain ⟨k, hk⟩ := hev; have : 1 ≤ #(runExplore d v₀ ord r.val).living := card_pos.mpr ⟨_, hs⟩
  exact ⟨k - 1, by omega⟩

private theorem configOfOrd_mem_sdiff_of_isCompEnd (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val)
    {s : Stub d} (hs : s.1 ∈ univ \ awakeMid v₀ ord r.val) :
    (configOfOrd hm v₀ ord s).1 ∈ univ \ awakeMid v₀ ord r.val := by
  by_cases heq : (configOfOrd hm v₀ ord s).1 = s.1
  · exact heq ▸ hs
  · refine mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦ (mem_sdiff.mp hs).2 ?_⟩
    exact awakeMid_closed_of_isCompEnd hm v₀ ord hce hmem
      ((Configuration.toSimpleGraph_adj _ _ _).mpr ⟨Ne.symm heq, s.2, rfl⟩).symm

/-- Restriction of `configOfOrd hm v₀ ord` to the unexplored vertices `univ \ awakeMid v₀ ord r.val`
at a component-completion rank `r`. -/
def restrictConfigOfCompEnd (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val) :
    Configuration (remDeg d (univ \ awakeMid v₀ ord r.val)) :=
  FixedPointFreeInvolution.ofFun
    (fun s ↦
      let t := configOfOrd hm v₀ ord ⟨s.1.val, s.2⟩
      ⟨⟨t.1, configOfOrd_mem_sdiff_of_isCompEnd hm v₀ ord hce s.1.property⟩, t.2⟩)
    (fun s ↦ by
      have h := (configOfOrd hm v₀ ord).apply_apply ⟨s.1.val, s.2⟩
      rcases s with ⟨⟨v, hv⟩, i⟩
      exact Sigma.ext (Subtype.ext (congrArg Sigma.fst h)) (Sigma.ext_iff.mp h).2)
    (fun s h ↦ (configOfOrd hm v₀ ord).apply_ne_self ⟨s.1.val, s.2⟩
      (Sigma.ext (congrArg (fun x : Stub (remDeg d _) ↦ x.1.val) h) (Sigma.ext_iff.mp h).2))

/-- The host vertex and local stub index of `restrictConfigOfCompEnd` agree with `configOfOrd`. -/
theorem restrictConfigOfCompEnd_val (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val)
    (s : Stub (remDeg d (univ \ awakeMid v₀ ord r.val))) :
    (⟨(restrictConfigOfCompEnd hm v₀ ord hce s).1.val,
      (restrictConfigOfCompEnd hm v₀ ord hce s).2⟩ : Stub d) =
      configOfOrd hm v₀ ord ⟨s.1.val, s.2⟩ := by rfl

/-- Host vertex projection of `restrictConfigOfCompEnd`. -/
@[simp] theorem restrictConfigOfCompEnd_fst (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val)
    (s : Stub (remDeg d (univ \ awakeMid v₀ ord r.val))) :
    (restrictConfigOfCompEnd hm v₀ ord hce s).1.val =
      (configOfOrd hm v₀ ord ⟨s.1.val, s.2⟩).1 := by
  rfl

/-- Adjacency in the restricted configuration coincides with adjacency in `configOfOrd`. -/
theorem restrictConfigOfCompEnd_adj_iff (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val)
    (u v : {x : V // x ∈ univ \ awakeMid v₀ ord r.val}) :
    (restrictConfigOfCompEnd hm v₀ ord hce).toSimpleGraph.Adj u v ↔
      (configOfOrd hm v₀ ord).toSimpleGraph.Adj u.val v.val := by
  rw [Configuration.toSimpleGraph_adj, Configuration.toSimpleGraph_adj]
  refine and_congr (not_congr Subtype.ext_iff) (exists_congr fun i ↦ ?_)
  have hval := restrictConfigOfCompEnd_fst hm v₀ ord hce ⟨u, i⟩
  exact ⟨fun h ↦ hval.symm.trans (congrArg Subtype.val h), fun h ↦ Subtype.ext (hval.trans h)⟩

/-- Any connected component of `configOfOrd` contained in `univ \ awakeMid v₀ ord r.val` appears
with identical cardinality as a connected component of `restrictConfigOfCompEnd`. -/
theorem restrictConfigOfCompEnd_comp_card (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (ord : StubOrder d m) {r : Fin (2 * m)} (hce : isCompEnd v₀ ord r.val)
    (K : (configOfOrd hm v₀ ord).toSimpleGraph.ConnectedComponent)
    (hKW : ∀ v ∈ K.supp, v ∈ univ \ awakeMid v₀ ord r.val) :
    ∃ K' : (restrictConfigOfCompEnd hm v₀ ord hce).toSimpleGraph.ConnectedComponent,
      #(@Finset.filter _ (· ∈ K'.supp) (Classical.decPred _) univ) =
        #(@Finset.filter _ (· ∈ K.supp) (Classical.decPred _) univ) := by
  let G := (configOfOrd hm v₀ ord).toSimpleGraph
  let G' := (restrictConfigOfCompEnd hm v₀ ord hce).toSimpleGraph
  obtain ⟨v₁, hK⟩ := K.exists_rep
  have hv₁W : v₁ ∈ univ \ awakeMid v₀ ord r.val :=
    hKW v₁ (hK ▸ (rfl : G.connectedComponentMk v₁ = G.connectedComponentMk v₁))
  refine ⟨G'.connectedComponentMk ⟨v₁, hv₁W⟩, ?_⟩
  have hwalk1 : ∀ {a b : {x : V // x ∈ univ \ awakeMid v₀ ord r.val}},
      G'.Walk a b → G.Reachable a.val b.val := by
    intro a b p; induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ hadj _ ih =>
      exact ((restrictConfigOfCompEnd_adj_iff hm v₀ ord hce x y).mp hadj).reachable.trans ih
  have hwalk2 : ∀ {a b : V}, G.Walk a b → G.Reachable v₁ a →
      ∀ ha hb, G'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p; induction p with
    | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
    | @cons x y _ hadj _ ih =>
      intro hrx hx hz
      have hry : G.Reachable v₁ y := hrx.trans hadj.reachable
      have hy : y ∈ univ \ awakeMid v₀ ord r.val :=
        hKW y (by rw [← hK]; exact SimpleGraph.ConnectedComponent.eq.mpr hry.symm)
      exact ((restrictConfigOfCompEnd_adj_iff hm v₀ ord hce ⟨x, hx⟩ ⟨y, hy⟩).mpr
        hadj).reachable.trans (ih hry hy hz)
  have hsupp : ∀ u : {x : V // x ∈ univ \ awakeMid v₀ ord r.val},
      u ∈ (G'.connectedComponentMk ⟨v₁, hv₁W⟩).supp ↔ u.val ∈ K.supp := by
    intro u; rw [← hK]
    change G'.connectedComponentMk u = G'.connectedComponentMk ⟨v₁, hv₁W⟩ ↔
      G.connectedComponentMk u.val = G.connectedComponentMk v₁
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun ⟨p⟩ ↦ hwalk1 p, fun h ↦ ?_⟩
    obtain ⟨p⟩ := h.symm
    exact (hwalk2 p (SimpleGraph.Reachable.refl v₁) hv₁W u.property).symm
  refine card_bij (fun u _ ↦ u.val)
    (fun u hu ↦ mem_filter_c.mpr ⟨mem_univ _, (hsupp u).mp (mem_filter_c.mp hu).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
  have hvK := (mem_filter_c.mp hv).2
  exact ⟨⟨v, hKW v hvK⟩, mem_filter_c.mpr ⟨mem_univ _, (hsupp ⟨v, hKW v hvK⟩).mpr hvK⟩, rfl⟩

/-! ### 5. Sub-Ordering Uniformity and Prefix-Conditioned Inequality -/

private noncomputable def subOrderEquiv {α : Type*} [DecidableEq α] {U L₀ : Finset α}
    (hLU : L₀ ⊆ U) {N M : ℕ} (hN : #U = N) (hM : #L₀ = M) :
    (Fin N ≃ ↥U) ≃
      Σ I : {I : Finset (Fin N) // #I = M},
        (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀}) :=
  let toF : (Fin N ≃ ↥U) → Σ I : {I : Finset (Fin N) // #I = M},
      (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀}) := fun suf ↦
    let I : Finset (Fin N) := univ.filter fun i : Fin N ↦ (suf i).val ∈ L₀
    have hI : #I = M := by
      rw [← hM]; exact card_bij (fun i _ ↦ (suf i).val) (fun _ hi ↦ (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ suf.injective (Subtype.ext h))
        (fun x hx ↦ ⟨suf.symm ⟨x, hLU hx⟩, mem_filter.mpr ⟨mem_univ _, by simp [hx]⟩, by simp⟩)
    let fL : Fin M → ↥L₀ := fun j ↦ ⟨(suf (I.orderIsoOfFin hI j).val).val,
      (mem_filter.mp (I.orderIsoOfFin hI j).property).2⟩
    have hfL : Function.Injective fL := fun j₁ j₂ h ↦ by
      have h1 : (fL j₁).val = (fL j₂).val := congrArg Subtype.val h
      exact (I.orderIsoOfFin hI).injective (Subtype.ext (suf.injective (Subtype.ext h1)))
    let fR : {i : Fin N // i ∉ I} → {x : ↥U // x.val ∉ L₀} :=
      fun i ↦ ⟨suf i.val, fun h ↦ i.property (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    have hfR : Function.Injective fR :=
      fun _ _ h ↦ Subtype.ext (suf.injective (congrArg Subtype.val h))
    have hcR1 : Fintype.card {i : Fin N // i ∉ I} = N - M := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI]
    have hcR2 : Fintype.card {x : ↥U // x.val ∉ L₀} = N - M := by
      have heq : Fintype.card {x : ↥U // x.val ∈ L₀} = M := by
        rw [← hM, Fintype.card_subtype]; exact card_bij (fun x _ ↦ x.val)
          (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, hLU hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hN, heq]
    ⟨⟨I, hI⟩,
      (Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
        ⟨hfL, by rw [Fintype.card_fin, Fintype.card_coe, hM]⟩),
       Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
        ⟨hfR, by rw [hcR1, hcR2]⟩))⟩
  have hinj : Function.Injective toF := fun suf₁ suf₂ h ↦ by
    have hIeq : (toF suf₁).1 = (toF suf₂).1 := congrArg Sigma.fst h
    have h3 : ∀ {J₁ J₂ : {I : Finset (Fin N) // #I = M}}
        {p₁ : (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ J₁.val} ≃ {x : ↥U // x.val ∉ L₀})}
        {p₂ : (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ J₂.val} ≃ {x : ↥U // x.val ∉ L₀})},
        (⟨J₁, p₁⟩ : Σ I : {I : Finset (Fin N) // #I = M},
          (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀})) = ⟨J₂, p₂⟩ →
        (∀ j, (p₁.1 j).val = (p₂.1 j).val) ∧
          ∀ i h1 h2, (p₁.2 ⟨i, h1⟩).val = (p₂.2 ⟨i, h2⟩).val := by
      intro _ _ _ _ heq; cases heq; exact ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    obtain ⟨hL, hR⟩ := h3 h
    apply Equiv.ext; intro i; apply Subtype.ext
    by_cases hi : i ∈ (toF suf₁).1.val
    · have hi2 : i ∈ (toF suf₂).1.val := congrArg Subtype.val hIeq ▸ hi
      let j := ((toF suf₁).1.val.orderIsoOfFin (toF suf₁).1.property).symm ⟨i, hi⟩
      have hordEq : ∀ (J₁ J₂ : Finset (Fin N)) (hJ : J₁ = J₂) (h1 : #J₁ = M) (h2 : #J₂ = M),
          (J₁.orderIsoOfFin h1 j).val = (J₂.orderIsoOfFin h2 j).val := by
        intro _ _ hJ _ _; subst hJ; rfl
      have hj1 : ((toF suf₁).1.val.orderIsoOfFin (toF suf₁).1.property j).val = i :=
        congrArg Subtype.val (OrderIso.apply_symm_apply _ ⟨i, hi⟩)
      have hj2 : ((toF suf₂).1.val.orderIsoOfFin (toF suf₂).1.property j).val = i :=
        (hordEq _ _ (congrArg Subtype.val hIeq).symm _ _).trans hj1
      have hLj := hL j
      change (suf₁ ((toF suf₁).1.val.orderIsoOfFin (toF suf₁).1.property j).val).val =
        (suf₂ ((toF suf₂).1.val.orderIsoOfFin (toF suf₂).1.property j).val).val at hLj
      rwa [hj1, hj2] at hLj
    · have hi2 : i ∉ (toF suf₂).1.val := congrArg Subtype.val hIeq ▸ hi
      exact congrArg Subtype.val (hR i hi hi2)
  have hcards : Fintype.card (Fin N ≃ ↥U) =
      @Fintype.card (Σ I : {I : Finset (Fin N) // #I = M},
        (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀})) Sigma.instFintype := by
    let _ : Fintype (Σ I : {I : Finset (Fin N) // #I = M},
      (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀})) := Sigma.instFintype
    have hcR2 : Fintype.card {x : ↥U // x.val ∉ L₀} = N - M := by
      have heq : Fintype.card {x : ↥U // x.val ∈ L₀} = M := by
        rw [← hM, Fintype.card_subtype]; exact card_bij (fun x _ ↦ x.val)
          (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, hLU hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩)
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hN, heq]
    have hMleN : M ≤ N := by rw [← hM, ← hN]; exact card_le_card hLU
    rw [card_equiv_eq_factorial (Fintype.card_fin N) (by rw [Fintype.card_coe, hN]),
      Fintype.card_sigma]
    have hterm : ∀ I : {I : Finset (Fin N) // #I = M},
        Fintype.card ((Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀})) =
          M.factorial * (N - M).factorial := fun I ↦ by
      rw [Fintype.card_prod,
        card_equiv_eq_factorial (Fintype.card_fin M) (by rw [Fintype.card_coe, hM]),
        card_equiv_eq_factorial
          (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, I.property]) hcR2]
    simp_rw [hterm, sum_const, card_univ, smul_eq_mul]
    have hcI : Fintype.card {I : Finset (Fin N) // #I = M} = N.choose M := by
      rw [Fintype.card_subtype,
        show (univ.filter fun I : Finset (Fin N) ↦ #I = M) = powersetCard M univ by
          ext I; simp [mem_powersetCard], card_powersetCard, card_univ, Fintype.card_fin]
    rw [hcI, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hMleN]
  let _ : Fintype (Σ I : {I : Finset (Fin N) // #I = M},
    (Fin M ≃ ↥L₀) × ({i : Fin N // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀})) := Sigma.instFintype
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcards⟩)

private theorem list_filter_subOrderEquiv {α : Type*} [DecidableEq α] {U L₀ : Finset α}
    (hLU : L₀ ⊆ U) {N M : ℕ} (hN : #U = N) (hM : #L₀ = M) (suf : Fin N ≃ ↥U) :
    (List.ofFn fun i : Fin N ↦ (suf i).val).filter (fun x ↦ decide (x ∈ L₀)) =
      List.ofFn fun j : Fin M ↦ ((subOrderEquiv hLU hN hM suf).2.1 j).val := by
  let I : Finset (Fin N) := univ.filter fun i : Fin N ↦ (suf i).val ∈ L₀
  have hI : #I = M := (subOrderEquiv hLU hN hM suf).1.property
  have hfin : (List.finRange N).filter (fun i ↦ decide (i ∈ I)) =
      List.ofFn fun j : Fin M ↦ (I.orderIsoOfFin hI j).val := by
    refine list_eq_of_pairwise_lt ((List.pairwise_lt_finRange N).filter _)
      (List.pairwise_ofFn.mpr fun _ _ hj ↦ (I.orderIsoOfFin hI).strictMono hj) fun i ↦ ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
    exact ⟨fun hi ↦ ⟨(I.orderIsoOfFin hI).symm ⟨i, hi⟩, by simp⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ (I.orderIsoOfFin hI j).property⟩
  rw [List.ofFn_eq_map, List.filter_map,
    show ((fun x ↦ decide (x ∈ L₀)) ∘ fun i : Fin N ↦ (suf i).val) =
      fun i : Fin N ↦ decide (i ∈ I) from funext fun i ↦ by simp [I], hfin, List.map_ofFn]
  rfl

private noncomputable def prefixFiberEquiv (hm : degreeSequenceSum d = 2 * m) (r : Fin (2 * m))
    (pref : Fin (r.val + 1) → Stub d) (hinj : Function.Injective pref) :
    ↥(univ.filter fun ord : StubOrder d m ↦
        (fun i : Fin (r.val + 1) ↦ ord ⟨i.val, by omega⟩) = pref) ≃
      (Fin (2 * m - (r.val + 1)) ≃ ↥(univ \ univ.image pref)) where
  toFun ord :=
    have hge : ∀ x : ↥(univ \ univ.image pref), r.val + 1 ≤ (ord.val.symm x.val).val := fun x ↦ by
      by_contra hlt; push Not at hlt
      refine (mem_sdiff.mp x.property).2
        (mem_image.mpr ⟨⟨(ord.val.symm x.val).val, hlt⟩, mem_univ _, ?_⟩)
      simpa using (congrFun (mem_filter.mp ord.property).2 ⟨(ord.val.symm x.val).val, hlt⟩).symm
    { toFun := fun j ↦ ⟨ord.val ⟨r.val + 1 + j.val, by omega⟩, mem_sdiff.mpr ⟨mem_univ _,
        fun hm' ↦ by
        obtain ⟨i, _, hi⟩ := mem_image.mp hm'
        have h2 := congrArg Fin.val
          (ord.val.injective ((congrFun (mem_filter.mp ord.property).2 i).trans hi))
        dsimp only at h2; omega⟩⟩
      invFun := fun x ↦ ⟨(ord.val.symm x.val).val - (r.val + 1), by have := hge x; omega⟩
      left_inv := fun j ↦ Fin.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by
        have hgx := hge x
        have hidx : (⟨r.val + 1 + ((ord.val.symm x.val).val - (r.val + 1)), by omega⟩ :
              Fin (2 * m)) = ord.val.symm x.val := Fin.ext (by dsimp only; omega)
        change ord.val ⟨r.val + 1 + ((ord.val.symm x.val).val - (r.val + 1)), by omega⟩ = x.val
        rw [hidx, Equiv.apply_symm_apply]) }
  invFun suf :=
    let f : Fin (2 * m) → Stub d := fun i ↦
      if hi : i.val < r.val + 1 then pref ⟨i.val, hi⟩
      else (suf ⟨i.val - (r.val + 1), by omega⟩).val
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      dsimp only [f] at hij; split_ifs at hij with hi hj hj
      · have h1 := congrArg Fin.val (hinj hij); exact Fin.ext h1
      · exact absurd (mem_image.mpr ⟨⟨i.val, hi⟩, mem_univ _, hij⟩)
          (mem_sdiff.mp (suf ⟨j.val - (r.val + 1), by omega⟩).property).2
      · exact absurd (mem_image.mpr ⟨⟨j.val, hj⟩, mem_univ _, hij.symm⟩)
          (mem_sdiff.mp (suf ⟨i.val - (r.val + 1), by omega⟩).property).2
      · have h1 := congrArg Fin.val (suf.injective (Subtype.ext hij)); dsimp only at h1
        exact Fin.ext (by omega)
    ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by rw [Fintype.card_fin, card_stub, hm]⟩),
      mem_filter.mpr ⟨mem_univ _, funext fun i ↦ by
        change f ⟨i.val, by omega⟩ = pref i; simp only [f, i.isLt, ↓reduceDIte]⟩⟩
  left_inv := fun ⟨ord, hord⟩ ↦ by
    apply Subtype.ext; apply Equiv.ext; intro i
    change (if hi : i.val < r.val + 1 then pref ⟨i.val, hi⟩
      else ord ⟨r.val + 1 + (i.val - (r.val + 1)), _⟩) = ord i
    split_ifs with hi
    · exact (congrFun (mem_filter.mp hord).2 ⟨i.val, hi⟩).symm
    · exact congrArg ord (Fin.ext (by dsimp only; omega))
  right_inv := fun suf ↦ by
    apply Equiv.ext; intro j; apply Subtype.ext
    change (if hi : r.val + 1 + j.val < r.val + 1 then _
      else (suf ⟨r.val + 1 + j.val - (r.val + 1), _⟩).val) = (suf j).val
    have hnot : ¬ (r.val + 1 + j.val < r.val + 1) := by omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg (fun k ↦ (suf k).val) (Fin.ext (by dsimp only; omega))

private theorem fiber_bound_of_compEnd (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (r_lo : ℕ) (Q : ∀ (W : Finset V), Configuration (remDeg d W) → Prop)
    (δ : ℝ) (r : Fin (2 * m)) (pref : Fin (r.val + 1) → Stub d)
    (ord₀ : StubOrder d m) (hpref₀ : (fun i : Fin (r.val + 1) ↦ ord₀ ⟨i.val, by omega⟩) = pref)
    (hfirst₀ : firstCompEndFrom v₀ ord₀ r_lo = some r)
    (hbound : @configProb _ _ _ (remDeg d (univ \ awakeMid v₀ ord₀ r.val))
      (Q (univ \ awakeMid v₀ ord₀ r.val)) (Classical.decPred _) ≤ δ) :
    let F := univ.filter fun ord : StubOrder d m ↦
      (fun i : Fin (r.val + 1) ↦ ord ⟨i.val, by omega⟩) = pref
    (#(@Finset.filter _ (fun ord : StubOrder d m ↦ ∃ (hce : isCompEnd v₀ ord r.val),
        Q (univ \ awakeMid v₀ ord r.val) (restrictConfigOfCompEnd hm v₀ ord hce))
        (Classical.decPred _) F) : ℝ) ≤ δ * (#F : ℝ) := by
  classical
  intro F
  have hagree : ∀ ord ∈ F, ∀ i : Fin (2 * m), i.val ≤ r.val → ord i = ord₀ i :=
    fun ord hord i hi ↦ by
      simpa using congrFun ((mem_filter.mp hord).2.trans hpref₀.symm) ⟨i.val, Nat.lt_succ_of_le hi⟩
  have hce₀ : isCompEnd v₀ ord₀ r.val := ((firstCompEndFrom_eq_some_iff _ _ _ _).mp hfirst₀).2.1
  set W := univ \ awakeMid v₀ ord₀ r.val; set L₀ := livingMid v₀ ord₀ r.val
  set st1 := runExplore d v₀ ord₀ (r.val + 1)
  have hI1 : RemStateInv st1 := remStateInv_runExplore hm v₀ ord₀ (Nat.succ_le_of_lt r.isLt)
  have hRem1 : remFinset st1 = L₀ := by
    obtain ⟨hr, hs, _⟩ := (isCompEnd_iff _ _ _).mp hce₀
    have hIr := remStateInv_runExplore hm v₀ ord₀ hr.le
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hIr.living_imp_inHand ⟨_, hs⟩)
    rw [show st1 = stepState (runExplore d v₀ ord₀ r.val) (ord₀ r) from
      runExplore_succ_of_lt d v₀ ord₀ hr, (remFinset_stepState_of_mem hIr hs ha).1]
    change (runExplore d v₀ ord₀ r.val).living.erase (ord₀ r) = livingMid v₀ ord₀ r.val
    rw [livingMid_def]; simp only [hr, ↓reduceDIte]
  obtain ⟨hdegL₀, ⟨k, hk⟩⟩ := degreeSequenceSum_remDeg_eq hm v₀ ord₀ hce₀
  change degreeSequenceSum (remDeg d W) = #L₀ at hdegL₀
  change degreeSequenceSum (remDeg d W) = k + k at hk
  have hk2 : degreeSequenceSum (remDeg d W) = 2 * k := by omega
  have hcardL₀ : #L₀ = 2 * k := by omega
  have hcard1 : #(remFinset st1) = 2 * k := hRem1.symm ▸ hcardL₀
  have hinj : Function.Injective pref := by
    rw [← hpref₀]; intro i j h; have h1 := congrArg Fin.val (ord₀.injective h); exact Fin.ext h1
  let U : Finset (Stub d) := univ \ univ.image pref
  have hcardU : #U = 2 * m - (r.val + 1) := by
    rw [card_sdiff, inter_univ, card_univ, card_stub, hm,
      card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hLU : L₀ ⊆ U := by
    intro s hs; have hIr := runExplore_invariants hm v₀ ord₀ r.isLt.le
    have hs' : s ∈ (runExplore d v₀ ord₀ r.val).living.erase (ord₀ r) := by
      have : L₀ = (runExplore d v₀ ord₀ r.val).living.erase (ord₀ r) := by
        change livingMid v₀ ord₀ r.val = _; rw [livingMid_def]; simp only [r.isLt, ↓reduceDIte]
      exact this ▸ hs
    have hge := hIr.2.2.1 s (mem_of_mem_erase hs')
    have hne : (ord₀.symm s).val ≠ r.val := fun h ↦
      ne_of_mem_erase hs' (by simpa using congrArg ord₀ (Fin.ext h : ord₀.symm s = r))
    refine mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem; rw [← hpref₀] at hj
    have hidx := congrArg Fin.val (ord₀.injective (by simpa using hj.symm : ord₀ (ord₀.symm s) = _))
    dsimp only at hidx; omega
  let eF := prefixFiberEquiv hm r pref hinj
  have hLfilt : L₀ = univ.filter (fun s : Stub d ↦ s.1 ∈ W) :=
    livingMid_eq_filter_sdiff hm v₀ ord₀ hce₀
  let eStub : ↥(remFinset st1) ≃ Stub (remDeg d W) :=
    { toFun := fun s ↦
        have hs2 : s.val ∈ univ.filter (fun x : Stub d ↦ x.1 ∈ W) := by
          rw [← hLfilt, ← hRem1]; exact s.property
        ⟨⟨s.val.1, (mem_filter.mp hs2).2⟩, s.val.2⟩
      invFun := fun s ↦ ⟨⟨s.1.val, s.2⟩, by rw [hRem1, hLfilt]; exact mem_filter.mpr ⟨mem_univ _,
        s.1.property⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eRemL : ↥L₀ ≃ ↥(remFinset st1) :=
    { toFun := fun x ↦ ⟨x.val, hRem1.symm ▸ x.property⟩,
      invFun := fun x ↦ ⟨x.val, hRem1 ▸ x.property⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpred : ∀ ord : ↥F,
      (∃ (hce : isCompEnd v₀ ord.val r.val),
        Q (univ \ awakeMid v₀ ord.val r.val) (restrictConfigOfCompEnd hm v₀ ord.val hce)) ↔
      Q W ((fpfCongr eStub) (fpfOfRun st1 hI1 hcard1
        (((subOrderEquiv hLU hcardU hcardL₀ (eF ord)).2.1).trans eRemL))) := by
    intro ord
    have hrun_r := runExplore_congr_prefix v₀ ord.val ord₀ fun i hi ↦
      hagree ord.val ord.property i hi.le
    have hrun_r1 : runExplore d v₀ ord.val (r.val + 1) = st1 :=
      runExplore_congr_prefix v₀ ord.val ord₀ fun i hi ↦
        hagree ord.val ord.property i (Nat.lt_succ_iff.mp hi)
    have hord_r : ord.val r = ord₀ r := hagree ord.val ord.property r le_rfl
    have hce_ord : isCompEnd v₀ ord.val r.val := by
      rw [isCompEnd_iff] at hce₀ ⊢
      simp only [r.isLt, exists_true_left, hrun_r, hord_r] at hce₀ ⊢
      exact hce₀
    have haw_eq : awakeMid v₀ ord.val r.val = awakeMid v₀ ord₀ r.val := by
      rw [awakeMid_def, awakeMid_def]; simp only [r.isLt, ↓reduceDIte, hrun_r, hord_r]
    have hrun_end : runExplore d v₀ ord.val (2 * m) =
        runSeq st1 (listOfEquiv (((subOrderEquiv hLU hcardU hcardL₀ (eF ord)).2.1).trans eRemL))
          := by
      have h2m : runExplore d v₀ ord.val (2 * m) =
          runExplore d v₀ ord.val (r.val + 1 + (2 * m - (r.val + 1))) :=
        congrArg (runExplore d v₀ ord.val) (by omega)
      rw [h2m, runExplore_eq_runSeq_slice v₀ ord.val (a := r.val + 1) (k :=
        2 * m - (r.val + 1)) (by omega),
        hrun_r1, ← runSeq_filter hI1 (hRem1 ▸ fun x hx ↦ (mem_remFinset_iff st1 x).mpr (Or.inl hx))]
      exact congrArg (runSeq st1) (list_filter_subOrderEquiv hLU hcardU hcardL₀ (eF ord))
    have hcfg_eq : ∀ (hce : isCompEnd v₀ ord.val r.val),
        (⟨univ \ awakeMid v₀ ord.val r.val, restrictConfigOfCompEnd hm v₀ ord.val hce⟩ :
          Σ W' : Finset V, Configuration (remDeg d W')) =
        ⟨W, (fpfCongr eStub) (fpfOfRun st1 hI1 hcard1
          (((subOrderEquiv hLU hcardU hcardL₀ (eF ord)).2.1).trans eRemL))⟩ := fun hce ↦ by
      refine Sigma.ext (by simp [W, haw_eq]) ?_
      have hheq : ∀ {W₁ W₂ : Finset V} (hW : W₁ = W₂)
          (C₁ : Configuration (remDeg d W₁)) (C₂ : Configuration (remDeg d W₂)),
          (∀ v hv1 hv2 i, (⟨(C₁ ⟨⟨v, hv1⟩, i⟩).1.val, (C₁ ⟨⟨v, hv1⟩, i⟩).2⟩ : Stub d) =
            ⟨(C₂ ⟨⟨v, hv2⟩, i⟩).1.val, (C₂ ⟨⟨v, hv2⟩, i⟩).2⟩) → C₁ ≍ C₂ := by
        intro _ _ hW C₁ C₂ hval; subst hW
        refine heq_of_eq (FixedPointFreeInvolution.ext fun ⟨⟨v, hv⟩, i⟩ ↦ ?_)
        have h := hval v hv hv i
        exact Sigma.ext (Subtype.ext (congrArg Sigma.fst h)) (Sigma.ext_iff.mp h).2
      refine hheq (by simp [W, haw_eq]) _ _ fun _ _ _ _ ↦ ?_
      rw [restrictConfigOfCompEnd_val, configOfOrd_apply, hrun_end]; rfl
    refine ⟨fun ⟨hce, hQ⟩ ↦ ?_, fun hQ ↦ ⟨hce_ord, ?_⟩⟩
    · have h1 : (fun p : Σ W' : Finset V, Configuration (remDeg d W') ↦ Q p.1 p.2)
          ⟨univ \ awakeMid v₀ ord.val r.val, restrictConfigOfCompEnd hm v₀ ord.val hce⟩ := hQ
      rwa [hcfg_eq hce] at h1
    · have h1 : (fun p : Σ W' : Finset V, Configuration (remDeg d W') ↦ Q p.1 p.2)
          ⟨W, (fpfCongr eStub) (fpfOfRun st1 hI1 hcard1
            (((subOrderEquiv hLU hcardU hcardL₀ (eF ord)).2.1).trans eRemL))⟩ := hQ
      rwa [← hcfg_eq hce_ord] at h1
  let P_ord : ↥F → Prop := fun ord ↦
    ∃ (hce : isCompEnd v₀ ord.val r.val),
      Q (univ \ awakeMid v₀ ord.val r.val) (restrictConfigOfCompEnd hm v₀ ord.val hce)
  have hLHS : (#(@Finset.filter _ (fun ord : StubOrder d m ↦ ∃ (hce : isCompEnd v₀ ord r.val),
      Q (univ \ awakeMid v₀ ord r.val) (restrictConfigOfCompEnd hm v₀ ord hce))
      (Classical.decPred _) F) : ℝ) = ∑ ord : ↥F, if P_ord ord then (1 : ℝ) else 0 := by
    rw [sum_boole, Nat.cast_inj]
    refine card_bij (fun ord h ↦ ⟨ord, (mem_filter_c.mp h).1⟩)
      (fun _ h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter_c.mp h).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨ord, hF⟩ h ↦ ⟨ord, mem_filter_c.mpr ⟨hF, (mem_filter.mp h).2⟩, rfl⟩)
  rw [hLHS, show (#F : ℝ) = ∑ _ord : ↥F, (1 : ℝ) by simp, mul_sum]
  let eAll := eF.trans (subOrderEquiv hLU hcardU hcardL₀)
  let _ : Fintype (Σ I : {I : Finset (Fin (2 * m - (r.val + 1))) // #I = 2 * k},
      (Fin (2 * k) ≃ ↥L₀) ×
        ({i : Fin (2 * m - (r.val + 1)) // i ∉ I.val} ≃ {x : ↥U // x.val ∉ L₀})) :=
    Sigma.instFintype
  rw [Fintype.sum_equiv eAll _ (fun q ↦ if Q W ((fpfCongr eStub)
        (fpfOfRun st1 hI1 hcard1 (q.2.1.trans eRemL))) then (1 : ℝ) else 0)
      (fun ord ↦ if_congr (hpred ord) rfl rfl),
    Fintype.sum_equiv eAll _ (fun _ ↦ δ * 1) (fun _ ↦ rfl),
    Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_le_sum fun I _ ↦ ?_
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_le_sum fun rest _ ↦ ?_
  have hsum_ord : ∑ ordL : Fin (2 * k) ≃ ↥L₀,
      (if Q W ((fpfCongr eStub) (fpfOfRun st1 hI1 hcard1 (ordL.trans eRemL))) then (1 : ℝ) else 0) =
      ((2 * k).factorial : ℝ) * @configProb _ _ _ (remDeg d W) (Q W) (Classical.decPred _) := by
    rw [Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) eRemL) _
        (fun ord1 ↦ if Q W ((fpfCongr eStub) (fpfOfRun st1 hI1 hcard1 ord1)) then (1 : ℝ) else 0)
        (fun _ ↦ by congr 2),
      sum_fpfOfRun_eq k st1 hI1 hcard1 (fun τ ↦ if Q W ((fpfCongr eStub) τ) then (1 : ℝ) else 0),
      Fintype.sum_equiv (fpfCongr eStub) _ (fun C ↦ if Q W C then (1 : ℝ) else 0) (fun _ ↦ rfl),
      sum_boole, configProb_def, card_configuration_eq_pairingCount hk2]
    have hfac : ((2 * k).factorial : ℝ) =
        (pairingCount k : ℝ) * ((2 ^ k * k.factorial : ℕ) : ℝ) := by
      exact_mod_cast (pairingCount_mul_two_pow_mul_factorial k).symm
    have hpos : (pairingCount k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pairingCount_pos k).ne'
    have hdec : (#(@Finset.filter _ (Q W) (Classical.decPred _) univ) : ℝ) =
        (#(univ.filter (Q W)) : ℝ) := by congr 2
    rw [hfac, hdec, mul_comm (pairingCount k : ℝ), mul_assoc, mul_div_cancel₀ _ hpos]
  rw [hsum_ord, sum_const, card_univ, nsmul_eq_mul, mul_one,
    card_equiv_eq_factorial (Fintype.card_fin (2 * k)) (by rw [Fintype.card_coe, hcardL₀])]
  exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

/-- Prefix-conditioned uniformity at the first component-completion rank `≥ r_lo`: if every
prefix-measurable stopping event `(r, Good)` has conditional remaining-graph probability
`configProb (remDeg d (univ \ awakeMid)) (Q _) ≤ δ`, then the overall probability of stopping at
a `Good` rank and satisfying `Q` on the remaining configuration is at most `δ`. -/
theorem ordProb_cond_compEnd_le (hm : degreeSequenceSum d = 2 * m)
    (v₀ : V) (r_lo : ℕ) (Good : StubOrder d m → Fin (2 * m) → Prop)
    (hGood_prefix : ∀ ord₁ ord₂ r,
      (∀ i : Fin (2 * m), i.val ≤ r.val → ord₁ i = ord₂ i) → (Good ord₁ r ↔ Good ord₂ r))
    (Q : ∀ (W : Finset V), Configuration (remDeg d W) → Prop)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbound : ∀ (ord : StubOrder d m) (r : Fin (2 * m)),
      firstCompEndFrom v₀ ord r_lo = some r → Good ord r →
      @configProb _ _ _ (remDeg d (univ \ awakeMid v₀ ord r.val))
        (Q (univ \ awakeMid v₀ ord r.val)) (Classical.decPred _) ≤ δ) :
    @ordProb _ _ _ d m (fun ord ↦
      ∃ (r : Fin (2 * m)) (hce : isCompEnd v₀ ord r.val),
        firstCompEndFrom v₀ ord r_lo = some r ∧ Good ord r ∧
          Q (univ \ awakeMid v₀ ord r.val) (restrictConfigOfCompEnd hm v₀ ord hce))
      (Classical.decPred _) ≤ δ := by
  classical
  let Ev : StubOrder d m → Prop := fun ord ↦
    ∃ (r : Fin (2 * m)) (hce : isCompEnd v₀ ord r.val),
      firstCompEndFrom v₀ ord r_lo = some r ∧ Good ord r ∧
        Q (univ \ awakeMid v₀ ord r.val) (restrictConfigOfCompEnd hm v₀ ord hce)
  let G_r : Fin (2 * m) → Finset (StubOrder d m) := fun r ↦
    univ.filter fun ord ↦ firstCompEndFrom v₀ ord r_lo = some r ∧ Good ord r
  let E_r : Fin (2 * m) → Finset (StubOrder d m) := fun r ↦
    (G_r r).filter fun ord ↦ ∃ (hce : isCompEnd v₀ ord r.val),
      Q (univ \ awakeMid v₀ ord r.val) (restrictConfigOfCompEnd hm v₀ ord hce)
  have hdisjG : Set.PairwiseDisjoint (univ : Finset (Fin (2 * m))) G_r := fun _ _ _ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro _ h1 h2
    exact hne (Option.some.inj ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))
  have hdisjE : Set.PairwiseDisjoint (univ : Finset (Fin (2 * m))) E_r :=
    fun _ h1 _ h2 hne ↦ (hdisjG h1 h2 hne).mono (filter_subset _ _) (filter_subset _ _)
  have hpartE : @Finset.filter _ Ev (Classical.decPred _) univ = univ.biUnion E_r := by
    ext ord; simp only [mem_filter, mem_univ, true_and, mem_biUnion, E_r, G_r, Ev]
    exact ⟨fun ⟨r, hce, hf, hg, hQ⟩ ↦ ⟨r, ⟨hf, hg⟩, hce, hQ⟩,
      fun ⟨r, ⟨hf, hg⟩, hce, hQ⟩ ↦ ⟨r, hce, hf, hg, hQ⟩⟩
  have hbound_r : ∀ r : Fin (2 * m), (#(E_r r) : ℝ) ≤ δ * (#(G_r r) : ℝ) := fun r ↦ by
    let pfun : StubOrder d m → (Fin (r.val + 1) → Stub d) := fun ord i ↦ ord ⟨i.val, by omega⟩
    let Prefs := (G_r r).image pfun
    have hEqG : #(G_r r) = ∑ pref ∈ Prefs, #((G_r r).filter fun ord ↦ pfun ord = pref) :=
      card_eq_sum_card_fiberwise (fun _ h ↦ mem_image_of_mem pfun h)
    have hEqE : #(E_r r) = ∑ pref ∈ Prefs, #((E_r r).filter fun ord ↦ pfun ord = pref) :=
      card_eq_sum_card_fiberwise fun _ h ↦ mem_image_of_mem pfun (filter_subset _ _ h)
    rw [hEqE, hEqG, Nat.cast_sum, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun pref hpref ↦ ?_
    obtain ⟨ord₀, hord₀G, hpref₀⟩ := mem_image.mp hpref
    obtain ⟨hfirst₀, hGood₀⟩ := (mem_filter.mp hord₀G).2
    let F := univ.filter fun ord : StubOrder d m ↦ pfun ord = pref
    have hG_eq : (G_r r).filter (fun ord ↦ pfun ord = pref) = F := by
      ext ord; simp only [mem_filter, mem_univ, true_and, G_r, F]
      refine ⟨fun h ↦ h.2, fun hp ↦ ⟨?_, hp⟩⟩
      have hagree : ∀ i : Fin (2 * m), i.val ≤ r.val → ord i = ord₀ i := fun i hi ↦ by
        simpa [pfun] using congrFun (hp.trans hpref₀.symm) ⟨i.val, Nat.lt_succ_of_le hi⟩
      exact ⟨(firstCompEndFrom_prefix_dep v₀ ord ord₀ r_lo r hagree).mpr hfirst₀,
        (hGood_prefix ord ord₀ r hagree).mpr hGood₀⟩
    have hE_eq : (E_r r).filter (fun ord ↦ pfun ord = pref) =
        @Finset.filter _ (fun ord : StubOrder d m ↦ ∃ (hce : isCompEnd v₀ ord r.val),
          Q (univ \ awakeMid v₀ ord r.val) (restrictConfigOfCompEnd hm v₀ ord hce))
          (Classical.decPred _) F := by
      ext ord; simp only [mem_filter, E_r, ← hG_eq]; tauto
    rw [hG_eq, hE_eq]
    exact fiber_bound_of_compEnd hm v₀ r_lo Q δ r pref ord₀
      hpref₀ hfirst₀ (hbound ord₀ r hfirst₀ hGood₀)
  rw [ordProb_def]
  have hpos : (0 : ℝ) < (Fintype.card (StubOrder d m) : ℝ) := by
    rw [card_stubOrder hm]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hpos]
  calc (#(@Finset.filter _ Ev (Classical.decPred _) univ) : ℝ)
      = ∑ r : Fin (2 * m), (#(E_r r) : ℝ) := by rw [hpartE, card_biUnion hdisjE, Nat.cast_sum]
    _ ≤ ∑ r : Fin (2 * m), δ * (#(G_r r) : ℝ) := sum_le_sum fun r _ ↦ hbound_r r
    _ = δ * (#(univ.biUnion G_r) : ℝ) := by rw [← mul_sum, ← Nat.cast_sum, ← card_biUnion hdisjG]
    _ ≤ δ * (Fintype.card (StubOrder d m) : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hδ
        exact_mod_cast (card_le_card (subset_univ (univ.biUnion G_r))).trans_eq card_univ

end CompEnd

end PaperLib.ProbabilityTheory.ConfigurationModel
