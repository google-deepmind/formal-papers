module

public import PaperLib.Computability.Halting.Completeness
public import PaperLib.Computability.Halting.MinskyReachability

import PaperLib.Computability.Primrec.NormalForm
import Mathlib.Tactic.FinCases
import TauCeti.Computability.RE

/-!
# Undecidability and One-One Completeness of Minsky Machine Problems

This module establishes computable enumerability, one-one completeness, undecidability, and
decidable nontrivial examples for deterministic two-register Minsky machines
(`Minsky.Machine`) under standard Lean axioms:

- `Minsky.encodeRegs_single_zero`: prime-power encoding of `[e, 0, ...]` equals `2 ^ e`.
- `Minsky.Machine.rePred_reachable`, `Minsky.Machine.rePred_halts`: computable enumerability
  (`REPred`) of single-source reachability and halting for finite-state two-register machines.
- `Minsky.Machine.exists_oneOneComplete_reachable`,
  `Minsky.Machine.exists_undecidable_secondConfigProblem`,
  `Minsky.Machine.exists_undecidable_reachable`: one-one completeness and undecidability of
  single-source two-register reachability (second configuration problem) via dovetailing and
  unique-witness recovery for `Nat.KleeneT`.
- `Minsky.Machine.exists_oneOneComplete_halts`, `Minsky.Machine.exists_undecidable_halts`:
  one-one completeness and undecidability of the two-register halting problem via
  halting-preserving counter-machine compilation.
- `Minsky.loopMachine_reachable_iff`, `Minsky.computablePred_loopMachine_reachable`,
  `Minsky.Machine.exists_decidable_reachable_nontrivial`, `Minsky.loopMachine_halts_iff`,
  `Minsky.computablePred_loopMachine_halts`, `Minsky.Machine.exists_decidable_halts_nontrivial`:
  decidable nontrivial examples on `Fin 2`.

## References

* Qian Chen, Tenyo Takahashi, *Most Properties are Undecidable for Transitive Tense Logics*,
  arXiv:2606.31863 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Minsky

/-! ### Prime-power singleton encoding and computable enumerability -/

/-- Prime-power encoding of a register vector supported only at counter `0` with value `e`
equals `2 ^ e`. -/
theorem encodeRegs_single_zero {k : ℕ} (hk : 1 ≤ k) (e : ℕ) :
    encodeRegs (fun i : Fin k ↦ if i.val = 0 then e else 0) = 2 ^ e := by
  rw [encodeRegs_def, Finset.prod_eq_single ⟨0, hk⟩
    (fun i _ hi ↦ by
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [Nat.nth_prime_zero_eq_two]

section ComputableEnum

private def instTag {S : Type*} (M : Machine S) (s : S) : ℕ :=
  match M.trans s with
  | none => 0
  | some (.incLeft _) => 1
  | some (.incRight _) => 2
  | some (.decLeft _ _) => 3
  | some (.decRight _ _) => 4

private def instTarget₁ {S : Type*} (M : Machine S) (s : S) : S :=
  match M.trans s with
  | none => s
  | some (.incLeft n) => n
  | some (.incRight n) => n
  | some (.decLeft p _) => p
  | some (.decRight p _) => p

private def instTarget₂ {S : Type*} (M : Machine S) (s : S) : S :=
  match M.trans s with
  | none => s
  | some (.incLeft n) => n
  | some (.incRight n) => n
  | some (.decLeft _ z) => z
  | some (.decRight _ z) => z

private theorem instTag_eq_zero_iff {S : Type*} (M : Machine S) (s : S) :
    instTag M s = 0 ↔ M.trans s = none := by
  cases h : M.trans s with
  | none => simp [instTag, h]
  | some i => cases i <;> simp [instTag, h]

private theorem machine_step_eq_ite {S : Type*} (M : Machine S) (c : Config S) :
    M.step c =
      if instTag M c.state = 0 then none
      else if instTag M c.state = 1 then some ⟨instTarget₁ M c.state, c.reg₁ + 1, c.reg₂⟩
      else if instTag M c.state = 2 then some ⟨instTarget₁ M c.state, c.reg₁, c.reg₂ + 1⟩
      else if instTag M c.state = 3 then
        if c.reg₁ = 0 then some ⟨instTarget₂ M c.state, 0, c.reg₂⟩
        else some ⟨instTarget₁ M c.state, c.reg₁ - 1, c.reg₂⟩
      else
        if c.reg₂ = 0 then some ⟨instTarget₂ M c.state, c.reg₁, 0⟩
        else some ⟨instTarget₁ M c.state, c.reg₁, c.reg₂ - 1⟩ := by
  rw [Machine.step_def]
  cases h : M.trans c.state with
  | none => simp [instTag, h]
  | some i =>
    cases i with
    | incLeft n => simp [instTag, instTarget₁, h]
    | incRight n => simp [instTag, instTarget₁, h]
    | decLeft p z => cases c.reg₁ <;> simp [instTag, instTarget₁, instTarget₂, h]
    | decRight p z => cases c.reg₂ <;> simp [instTag, instTarget₁, instTarget₂, h]

private theorem primrec_config_state {S : Type*} [Primcodable S] :
    Primrec fun c : Config S ↦ c.state :=
  (Primrec.fst.comp (Primrec.of_equiv (e := Config.equivProd S))).of_eq fun c ↦ by simp

private theorem primrec_config_reg₁ {S : Type*} [Primcodable S] :
    Primrec fun c : Config S ↦ c.reg₁ :=
  ((Primrec.fst.comp Primrec.snd).comp
    (Primrec.of_equiv (e := Config.equivProd S))).of_eq fun c ↦ by simp

private theorem primrec_config_reg₂ {S : Type*} [Primcodable S] :
    Primrec fun c : Config S ↦ c.reg₂ :=
  ((Primrec.snd.comp Primrec.snd).comp
    (Primrec.of_equiv (e := Config.equivProd S))).of_eq fun c ↦ by simp

private theorem primrec_machine_step {S : Type*} [Finite S] [Primcodable S] (M : Machine S) :
    Primrec M.step := by
  have hmk : Primrec (Config.equivProd S).symm := Primrec.of_equiv_symm
  have hstate : Primrec fun c : Config S ↦ c.state := primrec_config_state
  have hr1 : Primrec fun c : Config S ↦ c.reg₁ := primrec_config_reg₁
  have hr2 : Primrec fun c : Config S ↦ c.reg₂ := primrec_config_reg₂
  have htag : Primrec fun c : Config S ↦ instTag M c.state :=
    (Primrec.dom_finite (instTag M)).comp hstate
  have hp : Primrec fun c : Config S ↦ instTarget₁ M c.state :=
    (Primrec.dom_finite (instTarget₁ M)).comp hstate
  have hz : Primrec fun c : Config S ↦ instTarget₂ M c.state :=
    (Primrec.dom_finite (instTarget₂ M)).comp hstate
  have hmkCfg {fs : Config S → S} {f1 f2 : Config S → ℕ}
      (hs : Primrec fs) (h1 : Primrec f1) (h2 : Primrec f2) :
      Primrec fun c : Config S ↦ some (⟨fs c, f1 c, f2 c⟩ : Config S) :=
    Primrec.option_some.comp <| (hmk.comp (hs.pair (h1.pair h2))).of_eq fun c ↦ by simp
  have hb4 := Primrec.ite (Primrec.eq.comp hr2 (Primrec.const 0))
    (hmkCfg hz hr1 (Primrec.const 0)) (hmkCfg hp hr1 (Primrec.pred.comp hr2))
  have hb3 := Primrec.ite (Primrec.eq.comp hr1 (Primrec.const 0))
    (hmkCfg hz (Primrec.const 0) hr2) (hmkCfg hp (Primrec.pred.comp hr1) hr2)
  have hb2 := Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
    (hmkCfg hp hr1 (Primrec.succ.comp hr2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hb3 hb4)
  have hall := Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.const none)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (hmkCfg hp (Primrec.succ.comp hr1) hr2) hb2)
  exact hall.of_eq fun c ↦ (machine_step_eq_ite M c).symm

private theorem evalSteps_eq_iterate {S : Type*} (M : Machine S) (n : ℕ) (c : Config S) :
    M.evalSteps n c = (fun o : Option (Config S) ↦ o.bind M.step)^[n] (some c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Machine.evalSteps_succ_right, ih, Function.iterate_succ_apply']

private theorem primrec_machine_evalSteps {S : Type*} [Finite S] [Primcodable S] (M : Machine S) :
    Primrec fun p : Config S × ℕ ↦ M.evalSteps p.2 p.1 := by
  have hstep : Primrec fun o : Option (Config S) ↦ o.bind M.step :=
    Primrec.option_bind₁ (primrec_machine_step M)
  have hit := Primrec.nat_iterate Primrec.snd (Primrec.option_some.comp Primrec.fst)
    (hstep.comp Primrec.snd).to₂
  exact hit.of_eq fun p ↦ (evalSteps_eq_iterate M p.2 p.1).symm

/-- Reachability from a fixed initial configuration `c₀` in any finite-state two-register
Minsky machine is computably enumerable (`REPred`). -/
theorem Machine.rePred_reachable {S : Type*} [Finite S] [Primcodable S]
    (M : Machine S) (c₀ : Config S) :
    REPred fun c : Config S ↦ M.Reachable c₀ c := by
  have hpred : PrimrecPred fun p : Config S × ℕ ↦ M.evalSteps p.2 c₀ = some p.1 :=
    Primrec.eq.comp ((primrec_machine_evalSteps M).comp ((Primrec.const c₀).pair Primrec.snd))
      (Primrec.option_some.comp Primrec.fst)
  have hcomp : ComputablePred fun p : Config S × ℕ ↦ M.evalSteps p.2 c₀ = some p.1 :=
    hpred.computablePred
  exact (ComputablePred.rePred_exists
    (p := fun (c : Config S) (n : ℕ) ↦ M.evalSteps n c₀ = some c) hcomp).of_eq fun c ↦ by
      simp [Machine.reachable_iff_exists_evalSteps]

/-- Halting from arbitrary initial configurations in any finite-state two-register Minsky
machine is computably enumerable (`REPred`). -/
theorem Machine.rePred_halts {S : Type*} [Finite S] [Primcodable S] (M : Machine S) :
    REPred fun c : Config S ↦ M.Halts c := by
  have hzero : Primrec fun c : Config S ↦ decide (instTag M c.state = 0) :=
    (Primrec.eq.comp ((Primrec.dom_finite (instTag M)).comp primrec_config_state)
      (Primrec.const 0)).decide
  have heval : Primrec (β := Bool) fun p : Config S × ℕ ↦
      (Option.casesOn (M.evalSteps p.2 p.1) false
        (fun c' ↦ decide (instTag M c'.state = 0)) : Bool) :=
    Primrec.option_casesOn (primrec_machine_evalSteps M) (Primrec.const false)
      (hzero.comp Primrec.snd).to₂
  have hpred : PrimrecPred fun p : Config S × ℕ ↦
      Option.casesOn (M.evalSteps p.2 p.1) false
        (fun c' ↦ decide (instTag M c'.state = 0)) = true :=
    Primrec.eq.comp heval (Primrec.const true)
  refine (ComputablePred.rePred_exists
    (p := fun (c : Config S) (n : ℕ) ↦
      Option.casesOn (M.evalSteps n c) false
        (fun c' ↦ decide (instTag M c'.state = 0)) = true)
    hpred.computablePred).of_eq fun c ↦ ?_
  rw [Machine.halts_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨c', hc', hh⟩ ↦ ?_⟩
  · cases ho : M.evalSteps n c with
    | none => rw [ho] at hn; simp at hn
    | some c' =>
      rw [ho] at hn
      exact ⟨c', Machine.Reachable.of_evalSteps ho, (Machine.isHalted_iff M c').2
        ((instTag_eq_zero_iff M c'.state).1 (by simpa using hn))⟩
  · obtain ⟨n, hn⟩ := (Machine.reachable_iff_exists_evalSteps M c c').1 hc'
    refine ⟨n, ?_⟩
    rw [hn]
    simp [(instTag_eq_zero_iff M c'.state).2 ((Machine.isHalted_iff M c').1 hh)]

end ComputableEnum

/-! ### Diagonal predicate and shared counter-program relocation helpers -/

section Helpers

private def diagHit (z : ℕ) : ℕ :=
  if Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2 then 1 else 0

private theorem diagHit_eq_one {z : ℕ} (h : Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2) :
    diagHit z = 1 :=
  ite_eq_left_iff.mpr fun hne ↦ absurd h hne

private theorem diagHit_eq_zero {z : ℕ} (h : ¬ Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2) :
    diagHit z = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private theorem natPrimrec_diagHit : Nat.Primrec diagHit := by
  have hpair : Primrec fun z : ℕ ↦ (z.unpair.1, z.unpair.1, z.unpair.2) :=
    (Primrec.fst.comp Primrec.unpair).pair
      ((Primrec.fst.comp Primrec.unpair).pair (Primrec.snd.comp Primrec.unpair))
  exact Primrec.nat_iff.1
    (Primrec.ite (Primrec.nat_kleeneT.comp hpair) (Primrec.const 1) (Primrec.const 0))

private abbrev progStates {k m : ℕ} (_ : CounterProgram k (Fin m)) : ℕ := m

private abbrev DiagSpec {kf mf : ℕ} (P_diag : CounterProgram kf (Fin mf)) : Prop :=
  ∀ x, P_diag.toMachine.Reachable ⟨P_diag.entry, fun i ↦ if i.val = 0 then x else 0⟩
    ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then diagHit x else 0⟩

private theorem reach_of_regs_eq {k : ℕ} {S : Type*} {M : CounterMachine k S}
    {s₀ s₁ : S} {r₀ r₁ r₂ : Fin k → ℕ}
    (h : M.Reachable ⟨s₀, r₀⟩ ⟨s₁, r₁⟩) (heq : r₁ = r₂) :
    M.Reachable ⟨s₀, r₀⟩ ⟨s₁, r₂⟩ :=
  heq ▸ h

private theorem evalSteps_append_all {k : ℕ} {S : Type*} {M : CounterMachine k S}
    {P : CounterConfig k S → Prop} {T₁ T₂ : ℕ} {c₀ c₁ c₂ : CounterConfig k S}
    (h₁ : M.evalSteps T₁ c₀ = some c₁) (h₂ : M.evalSteps T₂ c₁ = some c₂)
    (hm₁ : ∀ t < T₁, ∃ c, M.evalSteps t c₀ = some c ∧ P c)
    (hm₂ : ∀ t < T₂, ∃ c, M.evalSteps t c₁ = some c ∧ P c) :
    M.evalSteps (T₁ + T₂) c₀ = some c₂ ∧
      ∀ t < T₁ + T₂, ∃ c, M.evalSteps t c₀ = some c ∧ P c := by
  refine ⟨by rw [CounterMachine.evalSteps_add, h₁, Option.bind_some, h₂], fun t ht ↦ ?_⟩
  by_cases hlt : t < T₁
  · exact hm₁ t hlt
  · obtain ⟨c, hc, hPc⟩ := hm₂ (t - T₁) (by omega)
    exact ⟨c, by rw [show t = T₁ + (t - T₁) by omega, CounterMachine.evalSteps_add, h₁,
      Option.bind_some, hc], hPc⟩

private theorem trace_step_embed {K m : ℕ} {S : Type*} {M : CounterMachine K S} (bad : S)
    (P : CounterProgram K (Fin m)) {ι : Fin m → S} {exit : S}
    (hM : ∀ q, M.trans (ι q) = some ((P.next q).map (resolveExit ι exit)))
    {c₀ : CounterConfig K S} {r₀ r₁ : Fin K → ℕ}
    (hs : M.step c₀ = some ⟨resolveExit ι exit P.entry, r₀⟩)
    (hc₀ : c₀.state ≠ bad) (hι : ∀ q : Fin m, ι q ≠ bad)
    (hrun : P.toMachine.Reachable ⟨P.entry, r₀⟩ ⟨none, r₁⟩) :
    ∃ T > 0, M.evalSteps T c₀ = some ⟨exit, r₁⟩ ∧
      ∀ t < T, ∃ c, M.evalSteps t c₀ = some c ∧ c.state ≠ bad := by
  obtain ⟨Tp, hTp⟩ := (CounterMachine.reachable_iff_exists_evalSteps _ _ _).1 hrun
  obtain ⟨hfin, hmid⟩ := P.embed_evalSteps hM hTp
  have h1 : M.evalSteps 1 c₀ = some ⟨resolveExit ι exit P.entry, r₀⟩ ∧
      ∀ t < 1, ∃ c, M.evalSteps t c₀ = some c ∧ c.state ≠ bad :=
    ⟨by simpa [CounterMachine.evalSteps_one] using hs, fun t ht ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.1 ht; exact ⟨c₀, by simp, hc₀⟩⟩
  have h2 : ∀ t < Tp, ∃ c, M.evalSteps t ⟨resolveExit ι exit P.entry, r₀⟩ = some c ∧
      c.state ≠ bad := fun t ht ↦ by
    obtain ⟨ct, q, _, _, hMt⟩ := hmid t ht; exact ⟨⟨ι q, ct.regs⟩, hMt, hι q⟩
  obtain ⟨hall, hmid'⟩ := evalSteps_append_all h1.1 hfin h1.2 h2
  exact ⟨1 + Tp, by omega, hall, hmid'⟩

private theorem castLE_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (Fin.castLE h) :=
  fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)

private def callRegMap {K kf : ℕ} (hK : 12 + kf ≤ K) (arg dst : Fin 12) (i : Fin kf) : Fin K :=
  if _ : i.val = 0 then ⟨arg.val, by omega⟩
  else if _ : i.val = 1 then ⟨dst.val, by omega⟩
  else ⟨12 + (i.val - 2), by omega⟩

private theorem callRegMap_val {K kf : ℕ} (hK : 12 + kf ≤ K) (arg dst : Fin 12) (i : Fin kf) :
    (callRegMap hK arg dst i).val =
      if i.val = 0 then arg.val else if i.val = 1 then dst.val else 12 + (i.val - 2) := by
  dsimp only [callRegMap]; split_ifs <;> rfl

private theorem callRegMap_ge {K kf : ℕ} (hK : 12 + kf ≤ K) (arg dst : Fin 12) (i : Fin kf)
    (hi : 2 ≤ i.val) : (callRegMap hK arg dst i).val = 12 + (i.val - 2) := by
  rw [callRegMap_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private theorem callRegMap_inj {K kf : ℕ} (hK : 12 + kf ≤ K) {arg dst : Fin 12}
    (hne : arg ≠ dst) : Function.Injective (callRegMap hK arg dst) := fun i j h ↦ by
  have ha := arg.isLt; have hd := dst.isLt
  have hne' : arg.val ≠ dst.val := fun heq ↦ hne (Fin.ext heq)
  have hv := congrArg Fin.val h; rw [callRegMap_val, callRegMap_val] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private theorem callRegMap_reachable {K kf mf : ℕ} (hK : 12 + kf ≤ K) (hk2 : 2 ≤ kf)
    {arg dst : Fin 12} (hne : arg ≠ dst) {P : CounterProgram kf (Fin mf)} {f : ℕ → ℕ}
    (hP : ∀ x, P.toMachine.Reachable ⟨P.entry, fun i ↦ if i.val = 0 then x else 0⟩
      ⟨none, fun i ↦ if i.val = 0 then x else if i.val = 1 then f x else 0⟩)
    {R : Fin K → ℕ} (hd0 : R ⟨dst.val, by omega⟩ = 0)
    (hhi : ∀ j : Fin K, 12 ≤ j.val → R j = 0) :
    (P.mapRegs (callRegMap hK arg dst)).toMachine.Reachable
      ⟨(P.mapRegs (callRegMap hK arg dst)).entry, R⟩
      ⟨none, Function.update R ⟨dst.val, by omega⟩ (f (R ⟨arg.val, by omega⟩))⟩ := by
  have hcomp : R ∘ callRegMap hK arg dst =
      fun i ↦ if i.val = 0 then R ⟨arg.val, by omega⟩ else 0 := by
    ext i; dsimp only [Function.comp_apply, callRegMap]
    split_ifs <;> [rfl; exact hd0; exact hhi ⟨12 + (i.val - 2), by omega⟩ (by dsimp; omega)]
  obtain ⟨out', ho1, ho2, hr⟩ := CounterProgram.mapRegs_reachable (callRegMap_inj hK hne)
    (R := R) (hcomp ▸ hP (R ⟨arg.val, by omega⟩))
  rwa [show out' = Function.update R ⟨dst.val, by omega⟩ (f (R ⟨arg.val, by omega⟩)) by
    ext j
    by_cases hj0 : j.val = arg.val
    · have hjc : j = callRegMap hK arg dst ⟨0, by omega⟩ := Fin.ext (by simp [callRegMap, hj0])
      rw [hjc, ho1]
      have hneq : callRegMap hK arg dst ⟨0, by omega⟩ ≠ ⟨dst.val, by omega⟩ := fun heq ↦
        hne (Fin.ext (by simpa [callRegMap] using congrArg Fin.val heq))
      rw [Function.update_of_ne hneq]; simp [callRegMap]
    · by_cases hj1 : j.val = dst.val
      · have hjc : j = callRegMap hK arg dst ⟨1, by omega⟩ := Fin.ext (by simp [callRegMap, hj1])
        have heq : callRegMap hK arg dst ⟨1, by omega⟩ = ⟨dst.val, by omega⟩ :=
          Fin.ext (by simp [callRegMap])
        rw [hjc, ho1, heq, Function.update_self]; simp
      · by_cases hj12 : j.val < 12
        · have hnot : ∀ i : Fin kf, callRegMap hK arg dst i ≠ j := fun i hi ↦ by
            have hv := congrArg Fin.val hi; rw [callRegMap_val] at hv
            split_ifs at hv <;> omega
          rw [ho2 j hnot, Function.update_of_ne (fun heq ↦ hj1 (congrArg Fin.val heq))]
        · have hneq : j ≠ ⟨dst.val, by omega⟩ := fun heq ↦ by
            have hv := congrArg Fin.val heq; have hd := dst.isLt; dsimp at hv; omega
          rw [Function.update_of_ne hneq, hhi j (by omega)]
          by_cases hlt : j.val - 12 + 2 < kf
          · have hjc : j = callRegMap hK arg dst ⟨j.val - 12 + 2, hlt⟩ :=
              Fin.ext (by rw [callRegMap_ge hK arg dst _ (by dsimp; omega)]; dsimp; omega)
            rw [hjc, ho1]; simp
          · refine (ho2 j fun i hi ↦ ?_).trans (hhi j (by omega))
            have hv := congrArg Fin.val hi; rw [callRegMap_val] at hv
            have ha := arg.isLt; have hd := dst.isLt; split_ifs at hv <;> omega] at hr

private theorem mapRegs_pair_reachable {K : ℕ} (h12 : 12 ≤ K) {σ : Fin 8 → Fin 12}
    (hσ : Function.Injective σ) {R : Fin K → ℕ}
    (hz : ∀ i : Fin 8, 2 ≤ i.val → R (Fin.castLE h12 (σ i)) = 0) :
    (CounterProgram.pairProg.mapRegs (Fin.castLE h12 ∘ σ)).toMachine.Reachable
      ⟨(CounterProgram.pairProg.mapRegs (Fin.castLE h12 ∘ σ)).entry, R⟩
      ⟨none, Function.update R (Fin.castLE h12 (σ 2))
        (Nat.pair (R (Fin.castLE h12 (σ 0))) (R (Fin.castLE h12 (σ 1))))⟩ := by
  let τ := Fin.castLE h12 ∘ σ
  have hτ : Function.Injective τ := (castLE_injective h12).comp hσ
  obtain ⟨out', ho1, ho2, hr⟩ := CounterProgram.mapRegs_reachable hτ (R := R) (by
    rw [show R ∘ τ = ![R (τ 0), R (τ 1), 0, 0, 0, 0, 0, 0] by
      ext i; fin_cases i <;> simp [τ, hz]]
    exact CounterProgram.pairProg_reachable)
  rwa [show out' = Function.update R (τ 2) (Nat.pair (R (τ 0)) (R (τ 1))) by
    ext j
    by_cases hex : ∃ i : Fin 8, τ i = j
    · obtain ⟨i, rfl⟩ := hex; rw [ho1 i]
      fin_cases i <;> simp only [Function.update_apply] <;> split_ifs with h <;>
        first | rfl | exact (hz _ (by decide)).symm | exact absurd (hτ h) (by decide) |
          exact absurd rfl h
    · rw [ho2 j fun i hi ↦ hex ⟨i, hi⟩,
        Function.update_of_ne fun heq ↦ hex ⟨2, heq.symm⟩]] at hr

private theorem mapRegs_unpair_reachable {K : ℕ} (h12 : 12 ≤ K) {σ : Fin 11 → Fin 12}
    (hσ : Function.Injective σ) {R : Fin K → ℕ}
    (hz : ∀ i : Fin 11, i.val ≠ 0 → R (Fin.castLE h12 (σ i)) = 0) :
    (CounterProgram.unpairProg.mapRegs (Fin.castLE h12 ∘ σ)).toMachine.Reachable
      ⟨(CounterProgram.unpairProg.mapRegs (Fin.castLE h12 ∘ σ)).entry, R⟩
      ⟨none, Function.update
        (Function.update R (Fin.castLE h12 (σ 1)) (R (Fin.castLE h12 (σ 0))).unpair.1)
        (Fin.castLE h12 (σ 2)) (R (Fin.castLE h12 (σ 0))).unpair.2⟩ := by
  let τ := Fin.castLE h12 ∘ σ
  have hτ : Function.Injective τ := (castLE_injective h12).comp hσ
  obtain ⟨out', ho1, ho2, hr⟩ := CounterProgram.mapRegs_reachable hτ (R := R) (by
    rw [show R ∘ τ = ![R (τ 0), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by
      ext i; fin_cases i <;> simp [τ, hz]]
    exact CounterProgram.unpairProg_reachable (R (τ 0)))
  rwa [show out' = Function.update (Function.update R (τ 1) (R (τ 0)).unpair.1)
      (τ 2) (R (τ 0)).unpair.2 by
    ext j
    by_cases hex : ∃ i : Fin 11, τ i = j
    · obtain ⟨i, rfl⟩ := hex; rw [ho1 i]
      fin_cases i <;> simp only [Function.update_apply] <;> split_ifs with h₁ h₂ <;>
        first | rfl | exact (hz _ (by decide)).symm | exact absurd (hτ h₁) (by decide) |
          exact absurd (hτ h₂) (by decide) | exact absurd rfl h₁ | exact absurd rfl h₂
    · rw [ho2 j fun i hi ↦ hex ⟨i, hi⟩,
        Function.update_of_ne fun heq ↦ hex ⟨2, heq.symm⟩,
        Function.update_of_ne fun heq ↦ hex ⟨1, heq.symm⟩]] at hr

private theorem primrec_pow2_config {q : ℕ} (s : Fin q) :
    Primrec (fun e : ℕ ↦ (⟨s, 2 ^ e, 0⟩ : Config (Fin q))) ∧
      Function.Injective (fun e : ℕ ↦ (⟨s, 2 ^ e, 0⟩ : Config (Fin q))) := by
  have hpow : Primrec (fun e : ℕ ↦ 2 ^ e) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hp : Primrec fun e : ℕ ↦ (⟨s, 2 ^ e, 0⟩ : Config (Fin q)) :=
    ((Primrec.of_equiv_symm (e := Config.equivProd (Fin q))).comp
      ((Primrec.const s).pair (hpow.pair (Primrec.const 0)))).of_eq fun _ ↦ by simp
  exact ⟨hp, fun _ _ heq ↦ Nat.pow_right_injective (by decide) (congrArg Config.reg₁ heq)⟩

end Helpers

/-! ### Undecidability and one-one completeness of Minsky reachability -/

section ReachabilityReduction

private inductive DovetailState (m1 m2 m3 m4 m5 m6 : ℕ) : Type
  | loopHead | loopDiag (q : Fin m1) | loopBranch | loopInc | loopExtract (q : Fin m2)
  | visitState | visitMove (q : Fin m3)
  | recoverHead | recoverPre (q : Fin m4) | recoverBranch
  | recoverFail (q : Fin m5) | recoverSucc (q : Fin m6)
  deriving DecidableEq

private def dovetailEquivFin (m1 m2 m3 m4 m5 m6 : ℕ) :
    DovetailState m1 m2 m3 m4 m5 m6 ≃
      Fin (6 + (m1 + (m2 + (m3 + (m4 + (m5 + m6)))))) :=
  let eSum : DovetailState m1 m2 m3 m4 m5 m6 ≃
      Fin 6 ⊕ (Fin m1 ⊕ (Fin m2 ⊕ (Fin m3 ⊕ (Fin m4 ⊕ (Fin m5 ⊕ Fin m6))))) :=
    { toFun := fun
        | .loopHead => .inl 0 | .loopBranch => .inl 1 | .loopInc => .inl 2
        | .visitState => .inl 3 | .recoverHead => .inl 4 | .recoverBranch => .inl 5
        | .loopDiag q => .inr (.inl q) | .loopExtract q => .inr (.inr (.inl q))
        | .visitMove q => .inr (.inr (.inr (.inl q)))
        | .recoverPre q => .inr (.inr (.inr (.inr (.inl q))))
        | .recoverFail q => .inr (.inr (.inr (.inr (.inr (.inl q)))))
        | .recoverSucc q => .inr (.inr (.inr (.inr (.inr (.inr q)))))
      invFun := fun
        | .inl ⟨0, _⟩ => .loopHead | .inl ⟨1, _⟩ => .loopBranch | .inl ⟨2, _⟩ => .loopInc
        | .inl ⟨3, _⟩ => .visitState | .inl ⟨4, _⟩ => .recoverHead
        | .inl ⟨5, _⟩ => .recoverBranch | .inr (.inl q) => .loopDiag q
        | .inr (.inr (.inl q)) => .loopExtract q | .inr (.inr (.inr (.inl q))) => .visitMove q
        | .inr (.inr (.inr (.inr (.inl q)))) => .recoverPre q
        | .inr (.inr (.inr (.inr (.inr (.inl q))))) => .recoverFail q
        | .inr (.inr (.inr (.inr (.inr (.inr q))))) => .recoverSucc q
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun y ↦ by
        rcases y with ⟨i, hi⟩ | q
        · rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
        · rcases q with q | q | q | q | q | q <;> rfl }
  eSum.trans <| ((Equiv.refl (Fin 6)).sumCongr ((Equiv.refl (Fin m1)).sumCongr
    ((Equiv.refl (Fin m2)).sumCongr ((Equiv.refl (Fin m3)).sumCongr
      ((Equiv.refl (Fin m4)).sumCongr finSumFinEquiv |>.trans finSumFinEquiv)
      |>.trans finSumFinEquiv) |>.trans finSumFinEquiv) |>.trans finSumFinEquiv)).trans
    finSumFinEquiv

private def σuMap : Fin 11 → Fin 12 := ![4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10]

private theorem σuMap_inj : Function.Injective σuMap := fun a b h ↦ by
  fin_cases a <;> fin_cases b <;> simp_all [σuMap]

private def σpMap : Fin 8 → Fin 12 := ![5, 6, 7, 0, 1, 2, 3, 4]

private theorem σpMap_inj : Function.Injective σpMap := fun a b h ↦ by
  fin_cases a <;> fin_cases b <;> simp_all [σpMap]

private def dtDiagLoop {kf mf : ℕ} (P_diag : CounterProgram kf (Fin mf)) :=
  P_diag.mapRegs (callRegMap (K := 12 + kf) le_rfl ⟨4, by decide⟩ ⟨8, by decide⟩)

private def dtExtract (kf : ℕ) :=
  CounterProgram.seq
    (CounterProgram.unpairProg.mapRegs
      ((Fin.castLE (by omega) : Fin 12 → Fin (12 + kf)) ∘ σuMap))
    (CounterProgram.seq (CounterProgram.clearReg (12 + kf) ⟨1, by omega⟩)
      (CounterProgram.clearReg (12 + kf) ⟨4, by omega⟩))

private def dtVisitMove (kf : ℕ) :=
  CounterProgram.moveAdd (12 + kf) ⟨0, by omega⟩ ⟨5, by omega⟩

private def dtRecPre {kf mf : ℕ} (P_diag : CounterProgram kf (Fin mf)) :=
  CounterProgram.seq
    (CounterProgram.pairProg.mapRegs
      ((Fin.castLE (by omega) : Fin 12 → Fin (12 + kf)) ∘ σpMap))
    (P_diag.mapRegs (callRegMap (K := 12 + kf) le_rfl ⟨7, by decide⟩ ⟨8, by decide⟩))

private def dtRecFail (kf : ℕ) :=
  CounterProgram.seq (CounterProgram.clearReg (12 + kf) ⟨7, by omega⟩)
    (CounterProgram.inc1 (12 + kf) ⟨6, by omega⟩)

private def dtRecSucc (kf : ℕ) :=
  CounterProgram.seq (CounterProgram.clearReg (12 + kf) ⟨5, by omega⟩)
    (CounterProgram.seq (CounterProgram.clearReg (12 + kf) ⟨6, by omega⟩)
      (CounterProgram.seq (CounterProgram.moveAdd (12 + kf) ⟨7, by omega⟩ ⟨4, by omega⟩)
        (CounterProgram.inc1 (12 + kf) ⟨4, by omega⟩)))

private abbrev DtState (kf mf : ℕ) :=
  DovetailState mf (progStates (dtExtract kf)) (progStates (dtVisitMove kf))
    (progStates CounterProgram.pairProg + mf) (progStates (dtRecFail kf))
    (progStates (dtRecSucc kf))

private def dovetailMachine {kf mf : ℕ} (P_diag : CounterProgram kf (Fin mf)) :
    CounterMachine (12 + kf) (DtState kf mf) where
  trans
    | .loopHead =>
      let t := resolveExit .loopDiag .loopBranch (dtDiagLoop P_diag).entry
      some (.dec ⟨8, by omega⟩ t t)
    | .loopDiag q => some (((dtDiagLoop P_diag).next q).map (resolveExit .loopDiag .loopBranch))
    | .loopBranch => some (.dec ⟨8, by omega⟩
        (resolveExit .loopExtract .visitState (dtExtract kf).entry) .loopInc)
    | .loopInc => some (.inc ⟨4, by omega⟩ .loopHead)
    | .loopExtract q => some (((dtExtract kf).next q).map (resolveExit .loopExtract .visitState))
    | .visitState =>
      let t := resolveExit .visitMove .recoverHead (dtVisitMove kf).entry
      some (.dec ⟨8, by omega⟩ t t)
    | .visitMove q => some (((dtVisitMove kf).next q).map (resolveExit .visitMove .recoverHead))
    | .recoverHead =>
      let t := resolveExit .recoverPre .recoverBranch (dtRecPre P_diag).entry
      some (.dec ⟨8, by omega⟩ t t)
    | .recoverPre q =>
      some (((dtRecPre P_diag).next q).map (resolveExit .recoverPre .recoverBranch))
    | .recoverBranch => some (.dec ⟨8, by omega⟩
        (resolveExit .recoverSucc .loopHead (dtRecSucc kf).entry)
        (resolveExit .recoverFail .recoverHead (dtRecFail kf).entry))
    | .recoverFail q =>
      some (((dtRecFail kf).next q).map (resolveExit .recoverFail .recoverHead))
    | .recoverSucc q =>
      some (((dtRecSucc kf).next q).map (resolveExit .recoverSucc .loopHead))

private def rLoop (K z : ℕ) : Fin K → ℕ := fun i ↦ if i.val = 4 then z else 0

private def rLoopBranch (K z : ℕ) : Fin K → ℕ :=
  fun i ↦ if i.val = 4 then z else if i.val = 8 then diagHit z else 0

private def rVisit (K e : ℕ) : Fin K → ℕ := fun i ↦ if i.val = 0 then e else 0

private def rRecover (K e w' : ℕ) : Fin K → ℕ :=
  fun i ↦ if i.val = 5 then e else if i.val = 6 then w' else 0

private def rRecBranch (K e w' : ℕ) : Fin K → ℕ :=
  fun i ↦ if i.val = 5 then e else if i.val = 6 then w'
    else if i.val = 7 then Nat.pair e w' else if i.val = 8 then diagHit (Nat.pair e w') else 0

private def rRecBranch0 (K e w' : ℕ) : Fin K → ℕ :=
  fun i ↦ if i.val = 5 then e else if i.val = 6 then w'
    else if i.val = 7 then Nat.pair e w' else 0

private def cfgLoop (kf mf z : ℕ) : CounterConfig (12 + kf) (DtState kf mf) :=
  ⟨.loopHead, rLoop (12 + kf) z⟩

private def cfgVisit (kf mf e : ℕ) : CounterConfig (12 + kf) (DtState kf mf) :=
  ⟨.visitState, rVisit (12 + kf) e⟩

private def cfgRecover (kf mf e w' : ℕ) : CounterConfig (12 + kf) (DtState kf mf) :=
  ⟨.recoverHead, rRecover (12 + kf) e w'⟩

private theorem dtDiagLoop_reachable {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (z : ℕ) :
    (dtDiagLoop P_diag).toMachine.Reachable ⟨(dtDiagLoop P_diag).entry, rLoop (12 + kf) z⟩
      ⟨none, rLoopBranch (12 + kf) z⟩ := by
  have hne : (⟨4, by decide⟩ : Fin 12) ≠ ⟨8, by decide⟩ := by decide
  have hr := callRegMap_reachable (K := 12 + kf) le_rfl hkf hne hP
    (R := rLoop (12 + kf) z) (by simp [rLoop]) (fun j hj ↦ by simp [rLoop]; omega)
  refine reach_of_regs_eq hr ?_
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;>
    simp [rLoop, rLoopBranch, Fin.ext_iff]

private theorem dtExtract_reachable (kf z : ℕ) :
    (dtExtract kf).toMachine.Reachable ⟨(dtExtract kf).entry, rLoop (12 + kf) z⟩
      ⟨none, rVisit (12 + kf) z.unpair.1⟩ := by
  have h1 := mapRegs_unpair_reachable (K := 12 + kf) (by omega) σuMap_inj
    (R := rLoop (12 + kf) z) fun i hi ↦ by
      fin_cases i <;> first | exact absurd rfl hi | simp [σuMap, rLoop]
  have hr1 : Function.update (Function.update (rLoop (12 + kf) z)
      (Fin.castLE (by omega) (σuMap 1))
      (rLoop (12 + kf) z (Fin.castLE (by omega) (σuMap 0))).unpair.1)
      (Fin.castLE (by omega) (σuMap 2))
      (rLoop (12 + kf) z (Fin.castLE (by omega) (σuMap 0))).unpair.2 =
      Function.update (Function.update (rLoop (12 + kf) z) ⟨0, by omega⟩ z.unpair.1)
        ⟨1, by omega⟩ z.unpair.2 := rfl
  refine CounterProgram.seq_reachable (reach_of_regs_eq h1 hr1) <| CounterProgram.seq_reachable
    (CounterProgram.clearReg_reachable (12 + kf) ⟨1, by omega⟩ _)
    (reach_of_regs_eq (CounterProgram.clearReg_reachable (12 + kf) ⟨4, by omega⟩ _) ?_)
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | v <;> simp [rLoop, rVisit, Fin.ext_iff]

private theorem dtVisitMove_reachable (kf e : ℕ) :
    (dtVisitMove kf).toMachine.Reachable ⟨(dtVisitMove kf).entry, rVisit (12 + kf) e⟩
      ⟨none, rRecover (12 + kf) e 0⟩ := by
  refine reach_of_regs_eq (CounterProgram.moveAdd_reachable (k := 12 + kf)
    (src := ⟨0, by omega⟩) (dst := ⟨5, by omega⟩) (by simp [Fin.ext_iff])
    (rVisit (12 + kf) e)) ?_
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | _ | v <;> simp [rVisit, rRecover, Fin.ext_iff]

private theorem dtRecPre_reachable {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (e w' : ℕ) :
    (dtRecPre P_diag).toMachine.Reachable ⟨(dtRecPre P_diag).entry, rRecover (12 + kf) e w'⟩
      ⟨none, rRecBranch (12 + kf) e w'⟩ := by
  have h1 := mapRegs_pair_reachable (K := 12 + kf) (by omega) σpMap_inj
    (R := rRecover (12 + kf) e w') fun i hi ↦ by
      fin_cases i <;> first | exact absurd (by decide) hi.not_gt | simp [σpMap, rRecover]
  let rMid := Function.update (rRecover (12 + kf) e w') ⟨7, by omega⟩ (Nat.pair e w')
  have hrMid : Function.update (rRecover (12 + kf) e w') (Fin.castLE (by omega) (σpMap 2))
      (Nat.pair (rRecover (12 + kf) e w' (Fin.castLE (by omega) (σpMap 0)))
        (rRecover (12 + kf) e w' (Fin.castLE (by omega) (σpMap 1)))) = rMid := rfl
  have h2 := callRegMap_reachable (K := 12 + kf) le_rfl hkf
    (by decide : (⟨7, by decide⟩ : Fin 12) ≠ ⟨8, by decide⟩) hP (R := rMid)
    (by
      dsimp only [rMid]
      rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      simp [rRecover])
    (fun j hj ↦ by
      dsimp only [rMid]
      rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      simp [rRecover, show j.val ≠ 5 by omega, show j.val ≠ 6 by omega])
  refine CounterProgram.seq_reachable (reach_of_regs_eq h1 hrMid) (reach_of_regs_eq h2 ?_)
  have hr7 : rMid ⟨7, by omega⟩ = Nat.pair e w' := by simp [rMid]
  rw [hr7]
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;>
    simp [rMid, rRecover, rRecBranch, Fin.ext_iff]

private theorem dtRecFail_reachable (kf e w' : ℕ) :
    (dtRecFail kf).toMachine.Reachable ⟨(dtRecFail kf).entry, rRecBranch0 (12 + kf) e w'⟩
      ⟨none, rRecover (12 + kf) e (w' + 1)⟩ := by
  refine CounterProgram.seq_reachable
    (CounterProgram.clearReg_reachable (12 + kf) ⟨7, by omega⟩ (rRecBranch0 (12 + kf) e w'))
    (reach_of_regs_eq (CounterProgram.inc1_reachable (12 + kf) ⟨6, by omega⟩ _) ?_)
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v <;>
    simp [rRecBranch0, rRecover, Fin.ext_iff]

private theorem dtRecSucc_reachable (kf e w' : ℕ) :
    (dtRecSucc kf).toMachine.Reachable ⟨(dtRecSucc kf).entry, rRecBranch0 (12 + kf) e w'⟩
      ⟨none, rLoop (12 + kf) (Nat.pair e w' + 1)⟩ := by
  refine CounterProgram.seq_reachable
    (CounterProgram.clearReg_reachable (12 + kf) ⟨5, by omega⟩ _) <|
    CounterProgram.seq_reachable (CounterProgram.clearReg_reachable (12 + kf) ⟨6, by omega⟩ _) <|
      CounterProgram.seq_reachable (CounterProgram.moveAdd_reachable (k := 12 + kf)
        (src := ⟨7, by omega⟩) (dst := ⟨4, by omega⟩) (by simp [Fin.ext_iff]) _)
        (reach_of_regs_eq (CounterProgram.inc1_reachable (12 + kf) ⟨4, by omega⟩ _) ?_)
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v <;>
    simp [rRecBranch0, rLoop, Fin.ext_iff]

private theorem dovetail_loop_to_branch {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (z : ℕ) :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgLoop kf mf z) =
        some ⟨.loopBranch, rLoopBranch (12 + kf) z⟩ ∧
      ∀ t < T, ∃ c, (dovetailMachine P_diag).evalSteps t (cfgLoop kf mf z) = some c ∧
        c.state ≠ .visitState :=
  trace_step_embed (M := dovetailMachine P_diag) .visitState (dtDiagLoop P_diag) (fun _ ↦ rfl)
    (CounterMachine.step_of_trans_dec_zero (c := cfgLoop kf mf z) rfl (by simp [cfgLoop, rLoop]))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h) (dtDiagLoop_reachable hkf hP z)

private theorem dovetail_recover_to_branch {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (e w' : ℕ) :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgRecover kf mf e w') =
        some ⟨.recoverBranch, rRecBranch (12 + kf) e w'⟩ ∧
      ∀ t < T, ∃ c, (dovetailMachine P_diag).evalSteps t (cfgRecover kf mf e w') = some c ∧
        c.state ≠ .visitState :=
  trace_step_embed (M := dovetailMachine P_diag) .visitState (dtRecPre P_diag) (fun _ ↦ rfl)
    (CounterMachine.step_of_trans_dec_zero (c := cfgRecover kf mf e w') rfl
      (by simp [cfgRecover, rRecover]))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h) (dtRecPre_reachable hkf hP e w')

private theorem dovetail_loop_zero {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag)
    (z : ℕ) (hz : ¬ Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2) :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgLoop kf mf z) =
        some (cfgLoop kf mf (z + 1)) ∧
      ∀ t < T, ∃ c, (dovetailMachine P_diag).evalSteps t (cfgLoop kf mf z) = some c ∧
        c.state ≠ .visitState := by
  let D := dovetailMachine P_diag
  obtain ⟨Tb, _, hbe, hbm⟩ := dovetail_loop_to_branch hkf hP z
  have hhit0 : diagHit z = 0 := diagHit_eq_zero hz
  have hbr : D.step ⟨.loopBranch, rLoopBranch (12 + kf) z⟩ =
      some ⟨.loopInc, rLoopBranch (12 + kf) z⟩ :=
    CounterMachine.step_of_trans_dec_zero rfl (by simp [rLoopBranch, hhit0])
  have hinc : D.step ⟨.loopInc, rLoopBranch (12 + kf) z⟩ = some (cfgLoop kf mf (z + 1)) := by
    have hs := CounterMachine.step_of_trans_inc
      (c := ⟨.loopInc, rLoopBranch (12 + kf) z⟩) (M := D) rfl
    rwa [show Function.update (rLoopBranch (12 + kf) z) ⟨4, by omega⟩
        (rLoopBranch (12 + kf) z ⟨4, by omega⟩ + 1) = rLoop (12 + kf) (z + 1) by
      ext ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;>
        simp [rLoopBranch, rLoop, Fin.ext_iff, hhit0]] at hs
  obtain ⟨ht1e, ht1m⟩ := evalSteps_append_all hbe
    (show D.evalSteps 1 ⟨.loopBranch, rLoopBranch (12 + kf) z⟩ =
      some ⟨.loopInc, rLoopBranch (12 + kf) z⟩ by simpa [CounterMachine.evalSteps_one] using hbr)
    hbm fun t ht ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
      exact ⟨_, D.evalSteps_zero _, fun h ↦ by cases h⟩
  obtain ⟨ht2e, ht2m⟩ := evalSteps_append_all ht1e
    (show D.evalSteps 1 ⟨.loopInc, rLoopBranch (12 + kf) z⟩ =
      some (cfgLoop kf mf (z + 1)) by simpa [CounterMachine.evalSteps_one] using hinc)
    ht1m fun t ht ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
      exact ⟨_, D.evalSteps_zero _, fun h ↦ by cases h⟩
  exact ⟨Tb + 1 + 1, by omega, ht2e, ht2m⟩

private theorem dovetail_loop_to_visit {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag)
    (z : ℕ) (hz : Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2) :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgLoop kf mf z) =
        some (cfgVisit kf mf z.unpair.1) ∧
      ∀ t < T, ∃ c, (dovetailMachine P_diag).evalSteps t (cfgLoop kf mf z) = some c ∧
        c.state ≠ .visitState := by
  let D := dovetailMachine P_diag
  obtain ⟨Tb, _, hbe, hbm⟩ := dovetail_loop_to_branch hkf hP z
  have hhit1 : diagHit z = 1 := diagHit_eq_one hz
  have hbr : D.step ⟨.loopBranch, rLoopBranch (12 + kf) z⟩ =
      some ⟨resolveExit .loopExtract .visitState (dtExtract kf).entry, rLoop (12 + kf) z⟩ := by
    have hs := CounterMachine.step_of_trans_dec_succ
      (c := ⟨.loopBranch, rLoopBranch (12 + kf) z⟩) (M := D) (v := 0) rfl
      (by simp [rLoopBranch, hhit1])
    rwa [show Function.update (rLoopBranch (12 + kf) z) ⟨8, by omega⟩ 0 =
        rLoop (12 + kf) z by
      ext ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;>
        simp [rLoopBranch, rLoop, Fin.ext_iff]] at hs
  obtain ⟨Te, _, hee, hem⟩ := trace_step_embed (M := D) .visitState (dtExtract kf) (fun _ ↦ rfl)
    hbr (fun h ↦ by cases h) (fun _ h ↦ by cases h) (dtExtract_reachable kf z)
  obtain ⟨hall, hmid⟩ := evalSteps_append_all hbe hee hbm hem
  exact ⟨Tb + Te, by omega, hall, hmid⟩

private theorem dovetail_visit_to_recover {kf mf : ℕ} (P_diag : CounterProgram kf (Fin mf))
    (e : ℕ) :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgVisit kf mf e) =
        some (cfgRecover kf mf e 0) ∧
      ∀ t, 0 < t → t < T → ∃ c, (dovetailMachine P_diag).evalSteps t (cfgVisit kf mf e) = some c ∧
        c.state ≠ .visitState := by
  let D := dovetailMachine P_diag
  have hs0 : D.step (cfgVisit kf mf e) =
      some ⟨resolveExit .visitMove .recoverHead (dtVisitMove kf).entry, rVisit (12 + kf) e⟩ :=
    CounterMachine.step_of_trans_dec_zero (c := cfgVisit kf mf e) rfl (by simp [cfgVisit, rVisit])
  obtain ⟨Tm, hTm⟩ := (CounterMachine.reachable_iff_exists_evalSteps _ _ _).1
    (dtVisitMove_reachable kf e)
  obtain ⟨hme, hmm⟩ := (dtVisitMove kf).embed_evalSteps (M := D)
    (ι := .visitMove) (exit := .recoverHead) (fun _ ↦ rfl) hTm
  refine ⟨1 + Tm, by omega, by
    rw [CounterMachine.evalSteps_add, CounterMachine.evalSteps_one, hs0, Option.bind_some, hme]
    rfl, fun t ht hlt ↦ ?_⟩
  obtain ⟨ct, q, _, _, hc⟩ := hmm (t - 1) (by omega)
  exact ⟨⟨.visitMove q, ct.regs⟩, by
    rw [show t = 1 + (t - 1) by omega, CounterMachine.evalSteps_add,
      CounterMachine.evalSteps_one, hs0, Option.bind_some, hc], fun h ↦ by cases h⟩

private theorem dovetail_recover_fail {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag)
    (e w' : ℕ) (hne : ¬ Nat.KleeneT e e w') :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgRecover kf mf e w') =
        some (cfgRecover kf mf e (w' + 1)) ∧
      ∀ t < T, ∃ c, (dovetailMachine P_diag).evalSteps t (cfgRecover kf mf e w') = some c ∧
        c.state ≠ .visitState := by
  let D := dovetailMachine P_diag
  obtain ⟨Tb, _, hbe, hbm⟩ := dovetail_recover_to_branch hkf hP e w'
  have hhit0 : diagHit (Nat.pair e w') = 0 := diagHit_eq_zero (by simpa using hne)
  have hbr : D.step ⟨.recoverBranch, rRecBranch (12 + kf) e w'⟩ =
      some ⟨resolveExit .recoverFail .recoverHead (dtRecFail kf).entry,
        rRecBranch0 (12 + kf) e w'⟩ := by
    have heq : rRecBranch (12 + kf) e w' = rRecBranch0 (12 + kf) e w' := by
      ext i; simp only [rRecBranch, rRecBranch0, hhit0]; split_ifs <;> rfl
    have hs := CounterMachine.step_of_trans_dec_zero
      (c := ⟨.recoverBranch, rRecBranch (12 + kf) e w'⟩) (M := D) rfl
      (by simp [rRecBranch, hhit0])
    simpa [heq] using hs
  obtain ⟨Tf, _, hfe, hfm⟩ := trace_step_embed (M := D) .visitState (dtRecFail kf) (fun _ ↦ rfl)
    hbr (fun h ↦ by cases h) (fun _ h ↦ by cases h) (dtRecFail_reachable kf e w')
  obtain ⟨hall, hmid⟩ := evalSteps_append_all hbe hfe hbm hfm
  exact ⟨Tb + Tf, by omega, hall, hmid⟩

private theorem dovetail_recover_succ {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag)
    (e w : ℕ) (hw : Nat.KleeneT e e w) :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgRecover kf mf e w) =
        some (cfgLoop kf mf (Nat.pair e w + 1)) ∧
      ∀ t < T, ∃ c, (dovetailMachine P_diag).evalSteps t (cfgRecover kf mf e w) = some c ∧
        c.state ≠ .visitState := by
  let D := dovetailMachine P_diag
  obtain ⟨Tb, _, hbe, hbm⟩ := dovetail_recover_to_branch hkf hP e w
  have hhit1 : diagHit (Nat.pair e w) = 1 := diagHit_eq_one (by simpa using hw)
  have hbr : D.step ⟨.recoverBranch, rRecBranch (12 + kf) e w⟩ =
      some ⟨resolveExit .recoverSucc .loopHead (dtRecSucc kf).entry,
        rRecBranch0 (12 + kf) e w⟩ := by
    have hs := CounterMachine.step_of_trans_dec_succ
      (c := ⟨.recoverBranch, rRecBranch (12 + kf) e w⟩) (M := D) (v := 0) rfl
      (by simp [rRecBranch, hhit1])
    rwa [show Function.update (rRecBranch (12 + kf) e w) ⟨8, by omega⟩ 0 =
        rRecBranch0 (12 + kf) e w by
      ext ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;>
        simp [rRecBranch, rRecBranch0, Fin.ext_iff]] at hs
  obtain ⟨Ts, _, hse, hsm⟩ := trace_step_embed (M := D) .visitState (dtRecSucc kf) (fun _ ↦ rfl)
    hbr (fun h ↦ by cases h) (fun _ h ↦ by cases h) (dtRecSucc_reachable kf e w)
  obtain ⟨hall, hmid⟩ := evalSteps_append_all hbe hse hbm hsm
  exact ⟨Tb + Ts, by omega, hall, hmid⟩

private theorem dovetail_recover_multi {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag)
    {e w : ℕ} (hw : Nat.KleeneT e e w) (k : ℕ) (hk : k ≤ w) :
    ∃ T, (dovetailMachine P_diag).evalSteps T (cfgRecover kf mf e 0) =
        some (cfgRecover kf mf e k) ∧
      ∀ t < T, ∃ c, (dovetailMachine P_diag).evalSteps t (cfgRecover kf mf e 0) = some c ∧
        c.state ≠ .visitState := by
  induction k with
  | zero => exact ⟨0, by simp, fun t ht ↦ by omega⟩
  | succ k ih =>
    obtain ⟨T1, h1e, h1m⟩ := ih (Nat.le_of_succ_le hk)
    have hne : ¬ Nat.KleeneT e e k := fun h ↦ by have := h.unique hw; omega
    obtain ⟨T2, _, h2e, h2m⟩ := dovetail_recover_fail hkf hP e k hne
    exact ⟨T1 + T2, evalSteps_append_all h1e h2e h1m h2m⟩

private theorem dovetail_loop_cycle {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (z : ℕ) :
    ∃ T > 0, (dovetailMachine P_diag).evalSteps T (cfgLoop kf mf z) =
        some (cfgLoop kf mf (z + 1)) ∧
      (Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2 →
        (dovetailMachine P_diag).Reachable (cfgLoop kf mf z) (cfgVisit kf mf z.unpair.1)) ∧
      ∀ t < T, ∀ c, (dovetailMachine P_diag).evalSteps t (cfgLoop kf mf z) = some c →
        c.state = .visitState →
          Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2 ∧ c = cfgVisit kf mf z.unpair.1 := by
  let D := dovetailMachine P_diag
  by_cases hz : Nat.KleeneT z.unpair.1 z.unpair.1 z.unpair.2
  · obtain ⟨T₁, _, h1e, h1m⟩ := dovetail_loop_to_visit hkf hP z hz
    obtain ⟨T₂, _, h2e, h2m⟩ := dovetail_visit_to_recover P_diag z.unpair.1
    obtain ⟨T₃, h3e, h3m⟩ := dovetail_recover_multi hkf hP hz z.unpair.2 le_rfl
    obtain ⟨T₄, _, h4e, h4m⟩ := dovetail_recover_succ hkf hP z.unpair.1 z.unpair.2 hz
    rw [Nat.pair_unpair z] at h4e
    obtain ⟨h34e, h34m⟩ := evalSteps_append_all h3e h4e h3m h4m
    have h24e : D.evalSteps (T₂ + (T₃ + T₄)) (cfgVisit kf mf z.unpair.1) =
        some (cfgLoop kf mf (z + 1)) := by
      rw [CounterMachine.evalSteps_add, h2e, Option.bind_some, h34e]
    have h14e : D.evalSteps (T₁ + (T₂ + (T₃ + T₄))) (cfgLoop kf mf z) =
        some (cfgLoop kf mf (z + 1)) := by
      rw [CounterMachine.evalSteps_add, h1e, Option.bind_some, h24e]
    refine ⟨T₁ + (T₂ + (T₃ + T₄)), by omega, h14e,
      fun _ ↦ CounterMachine.Reachable.of_evalSteps h1e, fun t ht c hc hsv ↦ ?_⟩
    rcases Nat.lt_trichotomy t T₁ with hlt1 | rfl | hgt1
    · obtain ⟨c', hc', hne⟩ := h1m t hlt1
      rw [hc', Option.some.injEq] at hc; exact absurd (hc ▸ hsv) hne
    · rw [h1e, Option.some.injEq] at hc; exact ⟨hz, hc.symm⟩
    · have hc' : D.evalSteps (t - T₁) (cfgVisit kf mf z.unpair.1) = some c := by
        rw [show t = T₁ + (t - T₁) by omega, CounterMachine.evalSteps_add, h1e,
          Option.bind_some] at hc
        exact hc
      by_cases hlt2 : t - T₁ < T₂
      · obtain ⟨c'', hc'', hne⟩ := h2m (t - T₁) (by omega) hlt2
        rw [hc'', Option.some.injEq] at hc'; exact absurd (hc' ▸ hsv) hne
      · have hc'' : D.evalSteps (t - T₁ - T₂) (cfgRecover kf mf z.unpair.1 0) = some c := by
          rw [show t - T₁ = T₂ + (t - T₁ - T₂) by omega, CounterMachine.evalSteps_add, h2e,
            Option.bind_some] at hc'
          exact hc'
        obtain ⟨c''', hc''', hne⟩ := h34m (t - T₁ - T₂) (by omega)
        rw [hc''', Option.some.injEq] at hc''; exact absurd (hc'' ▸ hsv) hne
  · obtain ⟨T, hT, he, hm⟩ := dovetail_loop_zero hkf hP z hz
    refine ⟨T, hT, he, fun h ↦ absurd h hz, fun t ht c hc hsv ↦ ?_⟩
    obtain ⟨c', hc', hne⟩ := hm t ht
    rw [hc', Option.some.injEq] at hc; exact absurd (hc ▸ hsv) hne

private theorem dovetail_reachable_visit_iff {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (e : ℕ) :
    (dovetailMachine P_diag).Reachable (cfgLoop kf mf 0) (cfgVisit kf mf e) ↔
      ∃ w, Nat.KleeneT e e w := by
  let D := dovetailMachine P_diag
  have hloop : ∀ z, D.Reachable (cfgLoop kf mf 0) (cfgLoop kf mf z) := fun z ↦ by
    induction z with
    | zero => exact CounterMachine.Reachable.refl _
    | succ z ih =>
      obtain ⟨T, _, hTe, _⟩ := dovetail_loop_cycle hkf hP z
      exact ih.trans (CounterMachine.Reachable.of_evalSteps hTe)
  refine ⟨fun hr ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (CounterMachine.reachable_iff_exists_evalSteps _ _ _).1 hr
    have hback : ∀ N z c, D.evalSteps N (cfgLoop kf mf z) = some c → c.state = .visitState →
        ∃ e' w, Nat.KleeneT e' e' w ∧ c = cfgVisit kf mf e' := fun N ↦ by
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro z c hc hsv
        obtain ⟨T, _, hTe, _, hsub⟩ := dovetail_loop_cycle hkf hP z
        by_cases hlt : N < T
        · obtain ⟨hk, rfl⟩ := hsub N hlt c hc hsv
          exact ⟨z.unpair.1, z.unpair.2, hk, rfl⟩
        · have hc' : D.evalSteps (N - T) (cfgLoop kf mf (z + 1)) = some c := by
            rw [show N = T + (N - T) by omega, CounterMachine.evalSteps_add, hTe,
              Option.bind_some] at hc
            exact hc
          exact ih (N - T) (by omega) (z + 1) c hc' hsv
    obtain ⟨e', w, hw, heq⟩ := hback N 0 (cfgVisit kf mf e) hN rfl
    have heeq : e = e' := by
      have := congrArg (fun c ↦ c.regs ⟨0, by omega⟩) heq
      simpa [cfgVisit, rVisit] using this
    exact ⟨w, heeq ▸ hw⟩
  · have hz : Nat.KleeneT (Nat.pair e w).unpair.1 (Nat.pair e w).unpair.1
        (Nat.pair e w).unpair.2 := by simpa using hw
    obtain ⟨_, _, _, hvis, _⟩ := dovetail_loop_cycle hkf hP (Nat.pair e w)
    exact (hloop (Nat.pair e w)).trans (by simpa using hvis hz)

/-- There exists a finite-state two-register Minsky machine `M` and initial configuration `c₀`
whose reachability predicate `fun c ↦ M.Reachable c₀ c` is one-one complete
(`REPred.IsOneOneComplete`). -/
theorem Machine.exists_oneOneComplete_reachable :
    ∃ (q : ℕ) (_ : NeZero q) (M : Machine (Fin q)) (c₀ : Config (Fin q)),
      REPred.IsOneOneComplete (fun c : Config (Fin q) ↦ M.Reachable c₀ c) := by
  obtain ⟨kf, mf, hkf, P_diag, hP_diag⟩ := CounterProgram.exists_of_natPrimrec natPrimrec_diagHit
  let m2 := progStates (dtExtract kf); let m3 := progStates (dtVisitMove kf)
  let m4 := progStates CounterProgram.pairProg + mf
  let m5 := progStates (dtRecFail kf); let m6 := progStates (dtRecSucc kf)
  let n := 6 + (mf + (m2 + (m3 + (m4 + (m5 + m6)))))
  have : NeZero n := ⟨by omega⟩
  let eState : DtState kf mf ≃ Fin n := dovetailEquivFin mf m2 m3 m4 m5 m6
  let Dfin : CounterMachine (12 + kf) (Fin n) := (dovetailMachine P_diag).mapEquiv eState
  let q := compiledStateCount (12 + kf) n
  let M : Machine (Fin q) := Dfin.compile
  let c₀ : Config (Fin q) :=
    CounterMachine.embedConfig (12 + kf) n ((cfgLoop kf mf 0).map eState)
  refine ⟨q, inferInstance, M, c₀, (REPred.isOneOneComplete_iff).2
    ⟨Machine.rePred_reachable M c₀, fun p hp ↦ ?_⟩⟩
  have hKdiag := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.oneOneReducible hp
  let sVisit : Fin q := CompiledState.equivFin (12 + kf) n (.entry (eState .visitState))
  let f : ℕ → Config (Fin q) := fun e ↦ ⟨sVisit, 2 ^ e, 0⟩
  obtain ⟨hf_prim, hf_inj⟩ := primrec_pow2_config sVisit
  have hf_embed (e : ℕ) :
      CounterMachine.embedConfig (12 + kf) n ((cfgVisit kf mf e).map eState) = f e := by
    rw [CounterMachine.embedConfig_def]
    simp only [CounterConfig.map_state, CounterConfig.map_regs, cfgVisit]
    rw [show rVisit (12 + kf) e = fun i : Fin (12 + kf) ↦ if i.val = 0 then e else 0 from rfl,
      encodeRegs_single_zero (by omega) e]
  have hred :
      (· ∈ Nat.Partrec.diagonalHaltingSet) ≤₁ (fun c : Config (Fin q) ↦ M.Reachable c₀ c) :=
    ⟨f, hf_prim.to_comp, hf_inj, fun e ↦ by
      dsimp only
      rw [Nat.Partrec.mem_diagonalHaltingSet, Nat.dom_eval_ofNat_iff_exists_kleeneT,
        ← dovetail_reachable_visit_iff hkf hP_diag e,
        ← CounterMachine.reachable_mapEquiv_iff eState (dovetailMachine P_diag)
          (cfgLoop kf mf 0) (cfgVisit kf mf e),
        CounterMachine.compile_reachable_iff Dfin, hf_embed e]⟩
  exact hKdiag.trans hred

/-- **Undecidability of the second configuration problem**: there exists a finite-state
two-register Minsky machine `M` and initial configuration `c₀` such that reachability from `c₀`
is not computable (`¬ ComputablePred (fun c ↦ M.Reachable c₀ c)`). -/
theorem Machine.exists_undecidable_secondConfigProblem :
    ∃ (q : ℕ) (_ : NeZero q) (M : Machine (Fin q)) (c₀ : Config (Fin q)),
      ¬ ComputablePred (fun c : Config (Fin q) ↦ M.Reachable c₀ c) :=
  let ⟨q, hq, M, c₀, hcomp⟩ := Machine.exists_oneOneComplete_reachable
  ⟨q, hq, M, c₀, hcomp.isManyOneComplete.not_computablePred⟩

/-- Alias for `Minsky.Machine.exists_undecidable_secondConfigProblem`: there exists a finite-state
two-register Minsky machine `M` and initial configuration `c₀` such that reachability from `c₀`
is not computable (`¬ ComputablePred (fun c ↦ M.Reachable c₀ c)`). -/
theorem Machine.exists_undecidable_reachable :
    ∃ (q : ℕ) (_ : NeZero q) (M : Machine (Fin q)) (c₀ : Config (Fin q)),
      ¬ ComputablePred (fun c : Config (Fin q) ↦ M.Reachable c₀ c) :=
  Machine.exists_undecidable_secondConfigProblem

end ReachabilityReduction

/-! ### Halting-preserving compilation and undecidability of Minsky halting -/

section HaltingReduction

private noncomputable def compileHaltMulEmb {k n : ℕ} (s : Fin n) (r : Fin k) :
    MulState (Nat.nth Nat.Prime r.val) → CompiledState k n
  | .loop => .entry s | .addRight j => .mulAdd s r j
  | .restoreLoop => .mulRestore s | .restoreInc => .mulRestoreInc s

private noncomputable def compileHaltDivEmb {k n : ℕ} (s : Fin n) (r : Fin k) :
    DivState (Nat.nth Nat.Prime r.val) → CompiledState k n
  | .sub j => if j.val = 0 then .entry s else .divSub s r j
  | .incQuo => .divIncQuo s | .movePos => .divMovePos s | .movePosInc => .divMovePosInc s
  | .addBack j => .divAddBack s r j | .restoreMul => .divRestoreMul s
  | .restoreAdd j => .divRestoreAdd s r j

private noncomputable def haltMulFor {k n : ℕ} (s next : Fin n) (r : Fin k)
    (q : MulState (Nat.nth Nat.Prime r.val)) : Option (Instruction (CompiledState k n)) :=
  some (mulConst (Nat.nth Nat.Prime r.val) ((Nat.nth_mem_of_infinite
    Nat.infinite_setOfPred_prime r.val).pos) (compileHaltMulEmb s r) (.entry next) q)

private noncomputable def haltDivFor {k n : ℕ} (s p z : Fin n) (r : Fin k)
    (q : DivState (Nat.nth Nat.Prime r.val)) : Option (Instruction (CompiledState k n)) :=
  some (divBranchConst (Nat.nth Nat.Prime r.val) ((Nat.nth_mem_of_infinite
    Nat.infinite_setOfPred_prime r.val).pos) (compileHaltDivEmb s r) (.entry p) (.entry z) q)

private noncomputable def haltOnInc {k n : ℕ} (M : CounterMachine k (Fin n)) (s : Fin n)
    (f : (r : Fin k) → Option (MulState (Nat.nth Nat.Prime r.val))) :
    Option (Instruction (CompiledState k n)) :=
  match M.trans s with | some (.inc r next) => (f r).bind (haltMulFor s next r) | _ => none

private noncomputable def haltOnDec {k n : ℕ} (M : CounterMachine k (Fin n)) (s : Fin n)
    (f : (r : Fin k) → Option (DivState (Nat.nth Nat.Prime r.val))) :
    Option (Instruction (CompiledState k n)) :=
  match M.trans s with | some (.dec r p z) => (f r).bind (haltDivFor s p z r) | _ => none

private noncomputable def compileHaltBase {k n : ℕ} (M : CounterMachine k (Fin n)) :
    Machine (CompiledState k n) where
  trans
    | .entry s => match M.trans s with
      | none => none
      | some (.inc r next) => haltMulFor s next r .loop
      | some (.dec r p z) => haltDivFor s p z r
          (.sub ⟨0, (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r.val).pos⟩)
    | .mulAdd s r j =>
      haltOnInc M s fun r' ↦ if h : r = r' then some (.addRight (h ▸ j)) else none
    | .mulRestore s => haltOnInc M s fun _ ↦ some .restoreLoop
    | .mulRestoreInc s => haltOnInc M s fun _ ↦ some .restoreInc
    | .divSub s r j => haltOnDec M s fun r' ↦ if h : r = r' then some (.sub (h ▸ j)) else none
    | .divIncQuo s => haltOnDec M s fun _ ↦ some .incQuo
    | .divMovePos s => haltOnDec M s fun _ ↦ some .movePos
    | .divMovePosInc s => haltOnDec M s fun _ ↦ some .movePosInc
    | .divAddBack s r j =>
      haltOnDec M s fun r' ↦ if h : r = r' then some (.addBack (h ▸ j)) else none
    | .divRestoreMul s => haltOnDec M s fun _ ↦ some .restoreMul
    | .divRestoreAdd s r j =>
      haltOnDec M s fun r' ↦ if h : r = r' then some (.restoreAdd (h ▸ j)) else none

private theorem compileHaltBase_trans_entry_none {k n : ℕ} {M : CounterMachine k (Fin n)}
    {s : Fin n} (h : M.trans s = none) : (compileHaltBase M).trans (.entry s) = none := by
  simp [compileHaltBase, h]

private theorem compileHaltBase_trans_mulEmb {k n : ℕ} {M : CounterMachine k (Fin n)}
    {s next : Fin n} {r : Fin k} (h : M.trans s = some (.inc r next))
    (q : MulState (Nat.nth Nat.Prime r.val)) :
    (compileHaltBase M).trans (compileHaltMulEmb s r q) = some
      (mulConst (Nat.nth Nat.Prime r.val) ((Nat.nth_mem_of_infinite
        Nat.infinite_setOfPred_prime r.val).pos) (compileHaltMulEmb s r) (.entry next) q) := by
  cases q <;> simp [compileHaltBase, compileHaltMulEmb, haltOnInc, haltMulFor, h]

private theorem compileHaltBase_trans_divEmb {k n : ℕ} {M : CounterMachine k (Fin n)}
    {s posNext zeroNext : Fin n} {r : Fin k} (h : M.trans s = some (.dec r posNext zeroNext))
    (q : DivState (Nat.nth Nat.Prime r.val)) :
    (compileHaltBase M).trans (compileHaltDivEmb s r q) = some
      (divBranchConst (Nat.nth Nat.Prime r.val) ((Nat.nth_mem_of_infinite
        Nat.infinite_setOfPred_prime r.val).pos) (compileHaltDivEmb s r)
        (.entry posNext) (.entry zeroNext) q) := by
  cases q <;> first
    | (dsimp [compileHaltDivEmb]; split_ifs with hj
       · obtain rfl : _ = ⟨0, (Nat.nth_mem_of_infinite
             Nat.infinite_setOfPred_prime r.val).pos⟩ := Fin.ext hj
         simp [compileHaltBase, haltDivFor, h]
       · simp [compileHaltBase, haltOnDec, haltDivFor, h])
    | simp [compileHaltBase, compileHaltDivEmb, haltOnDec, haltDivFor, h]

private noncomputable def embedHaltBase {k n : ℕ} (c : CounterConfig k (Fin n)) :
    Config (CompiledState k n) :=
  ⟨.entry c.state, encodeRegs c.regs, 0⟩

private theorem compileHaltBase_macro_step {k n : ℕ} (M : CounterMachine k (Fin n))
    {c₀ : CounterConfig k (Fin n)} {inst : CounterInstruction k (Fin n)}
    (h : M.trans c₀.state = some inst) :
    ∃ T c₁, 0 < T ∧ M.step c₀ = some c₁ ∧
      (compileHaltBase M).evalSteps T (embedHaltBase c₀) = some (embedHaltBase c₁) ∧
      ∀ t < T, ∃ c, (compileHaltBase M).evalSteps t (embedHaltBase c₀) = some c ∧
        (compileHaltBase M).trans c.state ≠ none := by
  cases inst with
  | inc r next =>
    obtain ⟨T, hT, hfin, hmid⟩ :=
      mulConst_exec (compileHaltBase_trans_mulEmb (M := M) h) (encodeRegs c₀.regs)
    refine ⟨T, ⟨next, Function.update c₀.regs r (c₀.regs r + 1)⟩, hT,
      CounterMachine.step_of_trans_inc h,
      by simpa [embedHaltBase, compileHaltMulEmb, encodeRegs_update_succ, mul_comm] using hfin,
      fun t ht ↦ ?_⟩
    cases t with
    | zero =>
      exact ⟨embedHaltBase c₀, by simp, by
        rw [embedHaltBase, ← show compileHaltMulEmb c₀.state r .loop = .entry c₀.state from rfl,
          compileHaltBase_trans_mulEmb h .loop]; simp⟩
    | succ t' =>
      obtain ⟨c, hc, q, hq, _⟩ := hmid (t' + 1) (Nat.succ_pos t') ht
      exact ⟨c, hc, by rw [hq, compileHaltBase_trans_mulEmb h q]; simp⟩
  | dec r posNext zeroNext =>
    obtain ⟨T, hT, hfin, hmid⟩ :=
      divBranchConst_exec (compileHaltBase_trans_divEmb (M := M) h) (encodeRegs c₀.regs)
    have hfin' : (compileHaltBase M).evalSteps T (embedHaltBase c₀) =
        some (if Nat.nth Nat.Prime r.val ∣ encodeRegs c₀.regs then
          ⟨.entry posNext, encodeRegs c₀.regs / Nat.nth Nat.Prime r.val, 0⟩
        else ⟨.entry zeroNext, encodeRegs c₀.regs, 0⟩) := by
      simpa [embedHaltBase, compileHaltDivEmb] using hfin
    have hmid' : ∀ t < T, ∃ c, (compileHaltBase M).evalSteps t (embedHaltBase c₀) = some c ∧
        (compileHaltBase M).trans c.state ≠ none := fun t ht ↦ by
      cases t with
      | zero =>
        exact ⟨embedHaltBase c₀, by simp, by
          have hp0 := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r.val).pos
          have heq : compileHaltDivEmb c₀.state r (.sub ⟨0, hp0⟩) = .entry c₀.state := by
            simp [compileHaltDivEmb]
          rw [embedHaltBase, ← heq, compileHaltBase_trans_divEmb h (.sub ⟨0, hp0⟩)]; simp⟩
      | succ t' =>
        obtain ⟨c, hc, q, hq, _⟩ := hmid (t' + 1) (Nat.succ_pos t') ht
        exact ⟨c, by simpa [embedHaltBase, compileHaltDivEmb] using hc,
          by rw [hq, compileHaltBase_trans_divEmb h q]; simp⟩
    have hdvd := nthPrime_dvd_encodeRegs_iff c₀.regs r
    rcases hr : c₀.regs r with _ | v
    · exact ⟨T, ⟨zeroNext, c₀.regs⟩, hT, CounterMachine.step_of_trans_dec_zero h hr,
        by simpa [embedHaltBase, hdvd, hr] using hfin', hmid'⟩
    · exact ⟨T, ⟨posNext, Function.update c₀.regs r v⟩, hT,
        CounterMachine.step_of_trans_dec_succ h hr,
        by simpa [embedHaltBase, hdvd, hr,
          encodeRegs_div_nthPrime c₀.regs r hr] using hfin', hmid'⟩

private theorem compileHaltBase_halts_iff {k n : ℕ} (M : CounterMachine k (Fin n))
    (c₀ : CounterConfig k (Fin n)) :
    M.Halts c₀ ↔ (compileHaltBase M).Halts (embedHaltBase c₀) := by
  rw [CounterMachine.halts_iff, Machine.halts_iff]
  refine ⟨fun ⟨c', hr, hh⟩ ↦ ?_, fun ⟨d, hdR, hd⟩ ↦ ?_⟩
  · have hreach : (compileHaltBase M).Reachable (embedHaltBase c₀) (embedHaltBase c') := by
      refine CounterMachine.Reachable.head_induction
        (P := fun x ↦ (compileHaltBase M).Reachable (embedHaltBase x) (embedHaltBase c'))
        (Machine.Reachable.refl _) (fun {c₁ c₂} hs _ ih ↦ ?_) hr
      rcases hm : M.trans c₁.state with _ | inst
      · rw [CounterMachine.step_of_trans_none hm] at hs; cases hs
      · obtain ⟨T, c₂', _, hs', hev, _⟩ := compileHaltBase_macro_step M hm
        rw [hs] at hs'; cases hs'; exact (Machine.Reachable.of_evalSteps hev).trans ih
    exact ⟨embedHaltBase c', hreach, (Machine.isHalted_iff _ _).2 <|
      compileHaltBase_trans_entry_none ((CounterMachine.isHalted_iff M c').1 hh)⟩
  · obtain ⟨N, hN⟩ := (Machine.reachable_iff_exists_evalSteps _ _ _).1 hdR
    clear hdR
    rw [Machine.isHalted_iff] at hd
    have hback : ∀ N c₀, (compileHaltBase M).evalSteps N (embedHaltBase c₀) = some d →
        ∃ c', M.Reachable c₀ c' ∧ M.IsHalted c' := fun N ↦ by
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro c₀ hNc
        rcases hm : M.trans c₀.state with _ | inst
        · exact ⟨c₀, CounterMachine.Reachable.refl _, (CounterMachine.isHalted_iff _ _).2 hm⟩
        · obtain ⟨T, c₁, _, hstep, hev, hno⟩ := compileHaltBase_macro_step M hm
          by_cases hlt : N < T
          · obtain ⟨c, hc, hne⟩ := hno N hlt
            rw [hc, Option.some.injEq] at hNc; subst hNc; exact absurd hd hne
          · have hc' : (compileHaltBase M).evalSteps (N - T) (embedHaltBase c₁) = some d := by
              rw [show N = T + (N - T) by omega, Machine.evalSteps_add, hev,
                Option.bind_some] at hNc
              exact hNc
            obtain ⟨c', hr', hh'⟩ := ih (N - T) (by omega) c₁ hc'
            exact ⟨c', (CounterMachine.Reachable.step hstep).trans hr', hh'⟩
    exact hback N c₀ hN

private noncomputable def compileHalt {k n : ℕ} (M : CounterMachine k (Fin n)) :
    Machine (Fin (compiledStateCount k n)) :=
  (compileHaltBase M).mapEquiv (CompiledState.equivFin k n)

private theorem compileHalt_halts_iff {k n : ℕ} (M : CounterMachine k (Fin n))
    (c₀ : CounterConfig k (Fin n)) :
    M.Halts c₀ ↔ (compileHalt M).Halts (CounterMachine.embedConfig k n c₀) := by
  have hemb : CounterMachine.embedConfig k n c₀ =
      (embedHaltBase c₀).map (CompiledState.equivFin k n) := by
    rw [CounterMachine.embedConfig_def, Config.map_def, embedHaltBase]
  rw [hemb, compileHalt, Machine.halts_mapEquiv_iff]
  exact compileHaltBase_halts_iff M c₀

private inductive HaltState (m1 m2 : ℕ) : Type
  | searchHead | searchPre (q : Fin m1) | searchBranch | searchFail (q : Fin m2) | haltState
  deriving DecidableEq

private def haltEquivFin (m1 m2 : ℕ) : HaltState m1 m2 ≃ Fin (3 + (m1 + m2)) :=
  let eSum : HaltState m1 m2 ≃ Fin 3 ⊕ (Fin m1 ⊕ Fin m2) :=
    { toFun := fun | .searchHead => .inl 0 | .searchBranch => .inl 1 | .haltState => .inl 2
                   | .searchPre q => .inr (.inl q) | .searchFail q => .inr (.inr q)
      invFun := fun | .inl ⟨0, _⟩ => .searchHead | .inl ⟨1, _⟩ => .searchBranch
                    | .inl ⟨2, _⟩ => .haltState | .inr (.inl q) => .searchPre q
                    | .inr (.inr q) => .searchFail q
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun y ↦ by
        rcases y with ⟨i, hi⟩ | (q | q)
        · rcases i with _ | _ | _ | i <;> first | rfl | omega
        · rfl
        · rfl }
  eSum.trans (((Equiv.refl (Fin 3)).sumCongr finSumFinEquiv).trans finSumFinEquiv)

private def σidMap : Fin 8 → Fin 12 := fun i ↦ ⟨i.val, by omega⟩

private theorem σidMap_inj : Function.Injective σidMap := fun _ _ h ↦
  Fin.ext (by simpa [σidMap] using congrArg Fin.val h)

private def htPre {kf mf : ℕ} (P_diag : CounterProgram kf (Fin mf)) :=
  CounterProgram.seq
    (CounterProgram.pairProg.mapRegs
      ((Fin.castLE (by omega) : Fin 12 → Fin (12 + kf)) ∘ σidMap))
    (P_diag.mapRegs (callRegMap (K := 12 + kf) le_rfl ⟨2, by decide⟩ ⟨8, by decide⟩))

private def htFail (kf : ℕ) :=
  CounterProgram.seq (CounterProgram.clearReg (12 + kf) ⟨2, by omega⟩)
    (CounterProgram.inc1 (12 + kf) ⟨1, by omega⟩)

private abbrev HtState (kf mf : ℕ) :=
  HaltState (progStates CounterProgram.pairProg + mf) (progStates (htFail kf))

private def haltMachine {kf mf : ℕ} (P_diag : CounterProgram kf (Fin mf)) :
    CounterMachine (12 + kf) (HtState kf mf) where
  trans
    | .searchHead =>
      let tgt := resolveExit .searchPre .searchBranch (htPre P_diag).entry
      some (.dec ⟨8, by omega⟩ tgt tgt)
    | .searchPre q => some (((htPre P_diag).next q).map (resolveExit .searchPre .searchBranch))
    | .searchBranch => some (.dec ⟨8, by omega⟩ .haltState
        (resolveExit .searchFail .searchHead (htFail kf).entry))
    | .searchFail q => some (((htFail kf).next q).map (resolveExit .searchFail .searchHead))
    | .haltState => none

private def rSearch (K e w' : ℕ) : Fin K → ℕ :=
  fun i ↦ if i.val = 0 then e else if i.val = 1 then w' else 0

private def rSearchBranch (K e w' : ℕ) : Fin K → ℕ :=
  fun i ↦ if i.val = 0 then e else if i.val = 1 then w'
    else if i.val = 2 then Nat.pair e w' else if i.val = 8 then diagHit (Nat.pair e w') else 0

private def rSearchBranch0 (K e w' : ℕ) : Fin K → ℕ :=
  fun i ↦ if i.val = 0 then e else if i.val = 1 then w'
    else if i.val = 2 then Nat.pair e w' else 0

private def cfgSearch (kf mf e w' : ℕ) : CounterConfig (12 + kf) (HtState kf mf) :=
  ⟨.searchHead, rSearch (12 + kf) e w'⟩

private theorem htPre_reachable {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (e w' : ℕ) :
    (htPre P_diag).toMachine.Reachable ⟨(htPre P_diag).entry, rSearch (12 + kf) e w'⟩
      ⟨none, rSearchBranch (12 + kf) e w'⟩ := by
  have h1 := mapRegs_pair_reachable (K := 12 + kf) (by omega) σidMap_inj
    (R := rSearch (12 + kf) e w') fun i hi ↦ by
      fin_cases i <;> first | exact absurd (by decide) hi.not_gt | simp [σidMap, rSearch]
  let rMid := Function.update (rSearch (12 + kf) e w') ⟨2, by omega⟩ (Nat.pair e w')
  have hrMid : Function.update (rSearch (12 + kf) e w') (Fin.castLE (by omega) (σidMap 2))
      (Nat.pair (rSearch (12 + kf) e w' (Fin.castLE (by omega) (σidMap 0)))
        (rSearch (12 + kf) e w' (Fin.castLE (by omega) (σidMap 1)))) = rMid := rfl
  have h2 := callRegMap_reachable (K := 12 + kf) le_rfl hkf
    (by decide : (⟨2, by decide⟩ : Fin 12) ≠ ⟨8, by decide⟩) hP (R := rMid)
    (by
      dsimp only [rMid]
      rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      simp [rSearch])
    (fun j hj ↦ by
      dsimp only [rMid]
      rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      simp [rSearch, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega])
  refine CounterProgram.seq_reachable (reach_of_regs_eq h1 hrMid) (reach_of_regs_eq h2 ?_)
  have hr2 : rMid ⟨2, by omega⟩ = Nat.pair e w' := by simp [rMid]
  rw [hr2]
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;>
    simp [rMid, rSearch, rSearchBranch, Fin.ext_iff]

private theorem htFail_reachable (kf e w' : ℕ) :
    (htFail kf).toMachine.Reachable ⟨(htFail kf).entry, rSearchBranch0 (12 + kf) e w'⟩
      ⟨none, rSearch (12 + kf) e (w' + 1)⟩ := by
  refine CounterProgram.seq_reachable
    (CounterProgram.clearReg_reachable (12 + kf) ⟨2, by omega⟩ (rSearchBranch0 (12 + kf) e w'))
    (reach_of_regs_eq (CounterProgram.inc1_reachable (12 + kf) ⟨1, by omega⟩ _) ?_)
  ext ⟨v, hv⟩
  rcases v with _ | _ | _ | v <;> simp [rSearchBranch0, rSearch, Fin.ext_iff]

private theorem haltMachine_step_fail {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag)
    (e w' : ℕ) (hne : ¬ Nat.KleeneT e e w') :
    ∃ T > 0, (haltMachine P_diag).evalSteps T (cfgSearch kf mf e w') =
        some (cfgSearch kf mf e (w' + 1)) ∧
      ∀ t < T, ∃ c, (haltMachine P_diag).evalSteps t (cfgSearch kf mf e w') = some c ∧
        c.state ≠ .haltState := by
  let H := haltMachine P_diag
  obtain ⟨Tp, _, hpe, hpm⟩ := trace_step_embed (M := H) .haltState (htPre P_diag) (fun _ ↦ rfl)
    (CounterMachine.step_of_trans_dec_zero (c := cfgSearch kf mf e w') rfl
      (by simp [cfgSearch, rSearch]))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h) (htPre_reachable hkf hP e w')
  have hhit0 : diagHit (Nat.pair e w') = 0 := diagHit_eq_zero (by simpa using hne)
  have hbr : H.step ⟨.searchBranch, rSearchBranch (12 + kf) e w'⟩ =
      some ⟨resolveExit .searchFail .searchHead (htFail kf).entry,
        rSearchBranch0 (12 + kf) e w'⟩ := by
    have heq : rSearchBranch (12 + kf) e w' = rSearchBranch0 (12 + kf) e w' := by
      ext i; simp only [rSearchBranch, rSearchBranch0, hhit0]; split_ifs <;> rfl
    have hs := CounterMachine.step_of_trans_dec_zero
      (c := ⟨.searchBranch, rSearchBranch (12 + kf) e w'⟩) (M := H) rfl
      (by simp [rSearchBranch, hhit0])
    simpa [heq] using hs
  obtain ⟨Tf, _, hfe, hfm⟩ := trace_step_embed (M := H) .haltState (htFail kf) (fun _ ↦ rfl)
    hbr (fun h ↦ by cases h) (fun _ h ↦ by cases h) (htFail_reachable kf e w')
  obtain ⟨hall, hmid⟩ := evalSteps_append_all hpe hfe hpm hfm
  exact ⟨Tp + Tf, by omega, hall, hmid⟩

private theorem haltMachine_step_succ {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag)
    (e w : ℕ) (hw : Nat.KleeneT e e w) :
    (haltMachine P_diag).Halts (cfgSearch kf mf e w) := by
  let H := haltMachine P_diag
  obtain ⟨Tp, _, hpe, _⟩ := trace_step_embed (M := H) .haltState (htPre P_diag) (fun _ ↦ rfl)
    (CounterMachine.step_of_trans_dec_zero (c := cfgSearch kf mf e w) rfl
      (by simp [cfgSearch, rSearch]))
    (fun h ↦ by cases h) (fun _ h ↦ by cases h) (htPre_reachable hkf hP e w)
  have hhit1 : diagHit (Nat.pair e w) = 1 := diagHit_eq_one (by simpa using hw)
  have hbr : H.step ⟨.searchBranch, rSearchBranch (12 + kf) e w⟩ =
      some ⟨.haltState, rSearchBranch0 (12 + kf) e w⟩ := by
    have hs := CounterMachine.step_of_trans_dec_succ
      (c := ⟨.searchBranch, rSearchBranch (12 + kf) e w⟩) (M := H) (v := 0) rfl
      (by simp [rSearchBranch, hhit1])
    rwa [show Function.update (rSearchBranch (12 + kf) e w) ⟨8, by omega⟩ 0 =
        rSearchBranch0 (12 + kf) e w by
      ext ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v <;>
        simp [rSearchBranch, rSearchBranch0, Fin.ext_iff]] at hs
  rw [CounterMachine.halts_iff]
  exact ⟨⟨.haltState, rSearchBranch0 (12 + kf) e w⟩,
    (CounterMachine.Reachable.of_evalSteps hpe).trans (CounterMachine.Reachable.step hbr),
    (CounterMachine.isHalted_iff _ _).2 rfl⟩

private theorem haltMachine_halts_iff {kf mf : ℕ} (hkf : 2 ≤ kf)
    {P_diag : CounterProgram kf (Fin mf)} (hP : DiagSpec P_diag) (e : ℕ) :
    (haltMachine P_diag).Halts (cfgSearch kf mf e 0) ↔ ∃ w, Nat.KleeneT e e w := by
  let H := haltMachine P_diag
  rw [CounterMachine.halts_iff]
  refine ⟨fun ⟨c', hr, hh⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (CounterMachine.reachable_iff_exists_evalSteps _ _ _).1 hr
    clear hr
    have hhalt_st : c'.state = .haltState := by
      rw [CounterMachine.isHalted_iff] at hh
      cases hs : c'.state <;> simp [haltMachine, hs] at hh; rfl
    have hback : ∀ N w', H.evalSteps N (cfgSearch kf mf e w') = some c' →
        ∃ w, Nat.KleeneT e e w := fun N ↦ by
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro w' hc
        by_cases hw' : Nat.KleeneT e e w'
        · exact ⟨w', hw'⟩
        · obtain ⟨T, _, hTe, hm⟩ := haltMachine_step_fail hkf hP e w' hw'
          by_cases hlt : N < T
          · obtain ⟨c, hce, hne⟩ := hm N hlt
            rw [hce, Option.some.injEq] at hc; subst hc; exact absurd hhalt_st hne
          · have hc' : H.evalSteps (N - T) (cfgSearch kf mf e (w' + 1)) = some c' := by
              rw [show N = T + (N - T) by omega, CounterMachine.evalSteps_add, hTe,
                Option.bind_some] at hc
              exact hc
            exact ih (N - T) (by omega) (w' + 1) hc'
    exact hback N 0 hN
  · have hreach :
        ∀ k ≤ w, H.Reachable (cfgSearch kf mf e 0) (cfgSearch kf mf e k) := fun k hk ↦ by
      induction k with
      | zero => exact CounterMachine.Reachable.refl _
      | succ k ih =>
        have hne : ¬ Nat.KleeneT e e k := fun h ↦ by have := h.unique hw; omega
        obtain ⟨T, _, hTe, _⟩ := haltMachine_step_fail hkf hP e k hne
        exact (ih (Nat.le_of_succ_le hk)).trans (CounterMachine.Reachable.of_evalSteps hTe)
    obtain ⟨c', hrc, hhc⟩ :=
      (CounterMachine.halts_iff _ _).1 (haltMachine_step_succ hkf hP e w hw)
    exact ⟨c', (hreach w le_rfl).trans hrc, hhc⟩

/-- There exists a finite-state two-register Minsky machine `M` whose halting predicate
`fun c ↦ M.Halts c` is one-one complete (`REPred.IsOneOneComplete`). -/
theorem Machine.exists_oneOneComplete_halts :
    ∃ (q : ℕ) (_ : NeZero q) (M : Machine (Fin q)),
      REPred.IsOneOneComplete (fun c : Config (Fin q) ↦ M.Halts c) := by
  obtain ⟨kf, mf, hkf, P_diag, hP_diag⟩ := CounterProgram.exists_of_natPrimrec natPrimrec_diagHit
  let m1 := progStates CounterProgram.pairProg + mf; let m2 := progStates (htFail kf)
  let n := 3 + (m1 + m2)
  have : NeZero n := ⟨by omega⟩
  let eH : HtState kf mf ≃ Fin n := haltEquivFin m1 m2
  let Hfin : CounterMachine (12 + kf) (Fin n) := (haltMachine P_diag).mapEquiv eH
  let q := compiledStateCount (12 + kf) n
  let M : Machine (Fin q) := compileHalt Hfin
  refine ⟨q, inferInstance, M, (REPred.isOneOneComplete_iff).2
    ⟨Machine.rePred_halts M, fun p hp ↦ ?_⟩⟩
  have hKdiag := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.oneOneReducible hp
  let sSearch : Fin q := CompiledState.equivFin (12 + kf) n (.entry (eH .searchHead))
  let f : ℕ → Config (Fin q) := fun e ↦ ⟨sSearch, 2 ^ e, 0⟩
  obtain ⟨hf_prim, hf_inj⟩ := primrec_pow2_config sSearch
  have hf_embed (e : ℕ) :
      CounterMachine.embedConfig (12 + kf) n ((cfgSearch kf mf e 0).map eH) = f e := by
    rw [CounterMachine.embedConfig_def]
    simp only [CounterConfig.map_state, CounterConfig.map_regs, cfgSearch]
    rw [show rSearch (12 + kf) e 0 = fun i : Fin (12 + kf) ↦ if i.val = 0 then e else 0 by
      ext i; simp only [rSearch]; split_ifs <;> rfl]
    rw [encodeRegs_single_zero (by omega) e]
  have hred : (· ∈ Nat.Partrec.diagonalHaltingSet) ≤₁ (fun c : Config (Fin q) ↦ M.Halts c) :=
    ⟨f, hf_prim.to_comp, hf_inj, fun e ↦ by
      dsimp only
      rw [Nat.Partrec.mem_diagonalHaltingSet, Nat.dom_eval_ofNat_iff_exists_kleeneT,
        ← haltMachine_halts_iff hkf hP_diag e,
        ← CounterMachine.halts_mapEquiv_iff eH (haltMachine P_diag) (cfgSearch kf mf e 0),
        compileHalt_halts_iff Hfin, hf_embed e]⟩
  exact hKdiag.trans hred

/-- **Undecidability of the Minsky halting problem**: there exists a finite-state two-register
Minsky machine `M` whose halting predicate `fun c ↦ M.Halts c` is not computable. -/
theorem Machine.exists_undecidable_halts :
    ∃ (q : ℕ) (_ : NeZero q) (M : Machine (Fin q)),
      ¬ ComputablePred (fun c : Config (Fin q) ↦ M.Halts c) :=
  let ⟨q, hq, M, hcomp⟩ := Machine.exists_oneOneComplete_halts
  ⟨q, hq, M, hcomp.isManyOneComplete.not_computablePred⟩

end HaltingReduction

/-! ### Decidable non-tautology witnesses -/

section DecidableWitnesses

private theorem loopMachine_evalSteps_from_zero (n a : ℕ) :
    loopMachine.evalSteps n ⟨0, a, 0⟩ = some ⟨0, a + n, 0⟩ := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hstep : loopMachine.step ⟨0, a, 0⟩ = some ⟨0, a + 1, 0⟩ :=
      Machine.step_of_trans_incLeft (M := loopMachine) (by rw [loopMachine_def])
    rw [Machine.evalSteps_succ, hstep, Option.bind_some, ih (a + 1)]
    congr 2; omega

private theorem loopMachine_evalSteps_state_zero {n : ℕ} {c₀ c : Config (Fin 2)}
    (h : loopMachine.evalSteps n c₀ = some c) (hs : c₀.state = 0) : c.state = 0 := by
  induction n generalizing c₀ with
  | zero => simp only [Machine.evalSteps_zero, Option.some.injEq] at h; exact h ▸ hs
  | succ n ih =>
    have hstep : loopMachine.step c₀ = some ⟨0, c₀.reg₁ + 1, c₀.reg₂⟩ :=
      Machine.step_of_trans_incLeft (by rw [loopMachine_def, hs])
    rw [Machine.evalSteps_succ, hstep, Option.bind_some] at h
    exact ih h rfl

/-- Exact decidable characterization of reachability from `⟨0, 0, 0⟩` in `loopMachine`. -/
theorem loopMachine_reachable_iff (c : Config (Fin 2)) :
    loopMachine.Reachable ⟨0, 0, 0⟩ c ↔ c.state = 0 ∧ c.reg₂ = 0 := by
  rw [Machine.reachable_iff_exists_evalSteps]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [loopMachine_evalSteps_from_zero n 0, Option.some.injEq] at hn
    subst hn; simp
  · refine ⟨c.reg₁, ?_⟩
    rw [loopMachine_evalSteps_from_zero c.reg₁ 0, Option.some.injEq]
    exact Config.ext h1.symm (Nat.zero_add c.reg₁) h2.symm

/-- Reachability from `⟨0, 0, 0⟩` in `loopMachine` is a computable predicate. -/
theorem computablePred_loopMachine_reachable :
    ComputablePred (fun c : Config (Fin 2) ↦ loopMachine.Reachable ⟨0, 0, 0⟩ c) := by
  have hp : PrimrecPred fun c : Config (Fin 2) ↦ c.state = 0 ∧ c.reg₂ = 0 :=
    (Primrec.eq.comp primrec_config_state (Primrec.const 0)).and
      (Primrec.eq.comp primrec_config_reg₂ (Primrec.const 0))
  exact hp.computablePred.of_eq fun c ↦ (loopMachine_reachable_iff c).symm

/-- Non-tautology witness for reachability: `loopMachine` has a computable reachability
predicate from `⟨0, 0, 0⟩` with both reachable and unreachable target configurations. -/
theorem Machine.exists_decidable_reachable_nontrivial :
    ∃ (q : ℕ) (_ : NeZero q) (M : Machine (Fin q)) (c₀ : Config (Fin q)),
      (∃ c, M.Reachable c₀ c) ∧ (∃ c, ¬ M.Reachable c₀ c) ∧
        ComputablePred (fun c : Config (Fin q) ↦ M.Reachable c₀ c) :=
  ⟨2, inferInstance, loopMachine, ⟨0, 0, 0⟩, ⟨⟨0, 0, 0⟩, Machine.Reachable.refl _⟩,
    ⟨⟨1, 0, 0⟩, not_reachable_loopMachine⟩, computablePred_loopMachine_reachable⟩

/-- Exact decidable characterization of halting in `loopMachine`. -/
theorem loopMachine_halts_iff (c : Config (Fin 2)) :
    loopMachine.Halts c ↔ c.state = 1 := by
  rw [Machine.halts_iff]
  refine ⟨fun ⟨c', hr, hh⟩ ↦ ?_, fun hs ↦ ⟨c, Machine.Reachable.refl c, ?_⟩⟩
  · obtain ⟨n, hn⟩ := (Machine.reachable_iff_exists_evalSteps _ _ _).1 hr
    rcases hc : c.state with ⟨v, hv⟩
    rcases v with _ | _ | v
    · have h0 := loopMachine_evalSteps_state_zero hn hc
      rw [Machine.isHalted_iff, loopMachine_def, h0] at hh; cases hh
    · rfl
    · omega
  · rw [Machine.isHalted_iff, loopMachine_def, hs]

/-- Halting in `loopMachine` is a computable predicate. -/
theorem computablePred_loopMachine_halts :
    ComputablePred (fun c : Config (Fin 2) ↦ loopMachine.Halts c) := by
  have hp : PrimrecPred fun c : Config (Fin 2) ↦ c.state = 1 :=
    Primrec.eq.comp primrec_config_state (Primrec.const 1)
  exact hp.computablePred.of_eq fun c ↦ (loopMachine_halts_iff c).symm

/-- Non-tautology witness for halting: `loopMachine` has a computable halting predicate with
both halting and non-halting configurations. -/
theorem Machine.exists_decidable_halts_nontrivial :
    ∃ (q : ℕ) (_ : NeZero q) (M : Machine (Fin q)),
      (∃ c, M.Halts c) ∧ (∃ c, ¬ M.Halts c) ∧
        ComputablePred (fun c : Config (Fin q) ↦ M.Halts c) :=
  ⟨2, inferInstance, loopMachine, ⟨⟨1, 0, 0⟩, (loopMachine_halts_iff _).2 rfl⟩,
    ⟨⟨0, 0, 0⟩, not_halts_loopMachine⟩, computablePred_loopMachine_halts⟩

end DecidableWitnesses

end Minsky
