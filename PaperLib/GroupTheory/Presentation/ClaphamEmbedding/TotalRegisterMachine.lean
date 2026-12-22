module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.RegisterMachine

import Mathlib.Tactic.FinCases
import TauCeti.Computability.RE

/-!
# Universally Terminating Register Machines and Decidable Halting Sets

A deterministic $r$-register Minsky machine `M : RegisterMachine.Program m r` is **universally
terminating** (`RegisterMachine.Program.TerminatesFromAll`) if it reaches `Fin.last m` from
*every* configuration `c : RegisterMachine.Config m r`. Universal termination yields decidability
of `M.HaltsAtZero` (and of its `Fin (r + 1) → ℤ` encoding), is preserved by structured combinators,
and realizes every `Nat.Primrec'` function and every `ComputablePred` on `ℕ`.

## Main declarations

- `RegisterMachine.Instr.reg`: register index accessed by an instruction.
- `RegisterMachine.Program.TerminatesFromAll`, `terminatesFromAll_def`, `terminatesFromAll_iff`,
  `TerminatesFromAll.exists_minimal`, `TerminatesFromAll.exists_terminates`,
  `primrec_stepOrStay`, `primrec₂_run`, `TerminatesFromAll.computablePred_haltsAtZero`,
  `TerminatesFromAll.computablePred_haltsAtZero_intSnoc`.
- `RegisterMachine.Program.PreservesReg`, `preservesReg_def`, `preservesReg_iff`,
  `preservesReg_iff_instr_reg_ne`, `PreservesReg.run_eq`, and closure for `empty`, `incReg`,
  `clearReg`, `mapRegs`, `seqTotal`, `loopTotal`, `clearAllTotal`, `addMoveRegTotal`,
  `moveRegTotal`, `copyRegTotal`, `branchZero`.
- `RegisterMachine.exists_total_computes_of_primrec'`: compilation of `Nat.Primrec'` into
  universally terminating register machines.
- `ComputablePred.exists_total_registerMachine`: every `ComputablePred` on `ℕ` is accepted at
  zero by a universally terminating register machine with computable `HaltsAtZero`.
- `RegisterMachine.isZeroProg`, `isZeroProg_terminatesFromAll`, `isZeroProg_haltsAtZero_iff`:
  concrete universally terminating witness accepting `{0}`.
-/

public section

namespace PaperLib.RegisterMachine

open _root_.RegisterMachine

/-! ### Instruction register accessor -/

/-- The register index accessed by an instruction. -/
def Instr.reg {m r : ℕ} : Instr m r → Fin r
  | .inc j _ => j
  | .jzdec j _ _ => j

@[simp, grind =] theorem Instr.reg_inc {m r : ℕ} (j : Fin r) (q' : Fin (m + 1)) :
    Instr.reg (Instr.inc j q') = j := (rfl)

@[simp, grind =] theorem Instr.reg_jzdec {m r : ℕ} (j : Fin r) (q₀ q₁ : Fin (m + 1)) :
    Instr.reg (Instr.jzdec j q₀ q₁) = j := (rfl)

@[simp, grind =] theorem Instr.reg_mapStates {m₁ m₂ r : ℕ} (φ : Fin (m₁ + 1) → Fin (m₂ + 1))
    (ins : Instr m₁ r) : Instr.reg (ins.mapStates φ) = Instr.reg ins := by cases ins <;> simp

@[simp, grind =] theorem Instr.reg_mapRegs {m r₁ r₂ : ℕ} (ρ : Fin r₁ → Fin r₂)
    (ins : Instr m r₁) : Instr.reg (ins.mapRegs ρ) = ρ (Instr.reg ins) := by cases ins <;> simp

namespace Program

open _root_.RegisterMachine.Program

/-! ### Universal termination and decidability of `HaltsAtZero` -/

/-- Program `M` terminates from all configurations if every `c : Config m r` reaches `Fin.last m`
in finitely many steps. -/
def TerminatesFromAll {m r : ℕ} (M : Program m r) : Prop :=
  ∀ c : Config m r, ∃ k : ℕ, (M.run k c).1 = Fin.last m

/-- Definitional unfolding of `RegisterMachine.Program.TerminatesFromAll`. -/
theorem terminatesFromAll_def {m r : ℕ} (M : Program m r) :
    TerminatesFromAll M = ∀ c : Config m r, ∃ k : ℕ, (M.run k c).1 = Fin.last m := (rfl)

@[grind =] theorem terminatesFromAll_iff {m r : ℕ} (M : Program m r) :
    TerminatesFromAll M ↔ ∀ c : Config m r, ∃ k : ℕ, (M.run k c).1 = Fin.last m := Iff.rfl

/-- Every configuration of a universally terminating program admits a least halting step count. -/
theorem TerminatesFromAll.exists_minimal {m r : ℕ} {M : Program m r}
    (h : TerminatesFromAll M) (c : Config m r) :
    ∃ k : ℕ, (M.run k c).1 = Fin.last m ∧ ∀ t < k, (M.run t c).1 ≠ Fin.last m := by
  classical exact ⟨Nat.find (h c), Nat.find_spec (h c), fun t ht ↦ Nat.find_min (h c) ht⟩

/-- A universally terminating program terminates from every initial register state `reg`. -/
theorem TerminatesFromAll.exists_terminates {m r : ℕ} {M : Program m r}
    (h : TerminatesFromAll M) (reg : Fin r → ℕ) : ∃ reg' : Fin r → ℕ, M.Terminates reg reg' := by
  obtain ⟨k, hk⟩ := h (0, reg)
  exact ⟨(M.run k (0, reg)).2, (terminates_iff _ _ _).2 ⟨k, Prod.ext hk rfl⟩⟩

private theorem primrec_fin_eval {r : ℕ} {σ : Type*} [Primcodable σ] (j : Fin r) :
    Primrec fun reg : Fin r → σ ↦ reg j := Primrec.fin_app.comp Primrec.id (Primrec.const j)

private theorem primrec_fin_update_const {r : ℕ} {σ : Type*} [Primcodable σ]
    (j : Fin r) {g : (Fin r → σ) → σ} (hg : Primrec g) :
    Primrec fun reg : Fin r → σ ↦ Function.update reg j (g reg) := by
  rw [Primrec.fin_curry]; refine Primrec₂.swap (Primrec.fin_curry₁.2 fun k ↦ ?_)
  by_cases hkj : k = j
  · subst hkj; exact hg.of_eq fun reg ↦ by simp
  · exact (primrec_fin_eval k).of_eq fun reg ↦ by simp [hkj]

/-- Single-step execution `M.stepOrStay` of any register machine is primitive recursive. -/
theorem primrec_stepOrStay {m r : ℕ} (M : Program m r) : Primrec M.stepOrStay := by
  have hcur : Primrec₂ fun (q : Fin (m + 1)) (reg : Fin r → ℕ) ↦ M.stepOrStay (q, reg) := by
    rw [Primrec.fin_curry₁]; intro q; refine Fin.lastCases ?_ (fun i ↦ ?_) q
    · exact ((Primrec.const (Fin.last m)).pair Primrec.id).of_eq fun reg ↦ by simp
    · cases hM : M i with
      | inc j q' =>
        exact ((Primrec.const q').pair
          (primrec_fin_update_const j (Primrec.succ.comp (primrec_fin_eval j)))).of_eq fun reg ↦ by
          rw [stepOrStay_of_step (step_castSucc_inc M hM reg)]
      | jzdec j q₀ q₁ =>
        have hc : PrimrecPred fun reg : Fin r → ℕ ↦ reg j = 0 :=
          Primrec.eq.comp (primrec_fin_eval j) (Primrec.const 0)
        have h1 : Primrec fun reg : Fin r → ℕ ↦ (q₁, Function.update reg j (reg j - 1)) :=
          (Primrec.const q₁).pair (primrec_fin_update_const j
            (Primrec.nat_sub.comp (primrec_fin_eval j) (Primrec.const 1)))
        refine (Primrec.ite hc ((Primrec.const q₀).pair Primrec.id) h1).of_eq fun reg ↦ ?_
        cases hj : reg j with
        | zero =>
          simp only [↓reduceIte, id_eq]; rw [stepOrStay_of_step (step_castSucc_jzdec_zero M hM hj)]
        | succ d =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [stepOrStay_of_step (step_castSucc_jzdec_pos M hM hj)]
  exact hcur

/-- Multi-step execution `(c, k) ↦ M.run k c` of any register machine is primitive recursive. -/
theorem primrec₂_run {m r : ℕ} (M : Program m r) :
    Primrec₂ fun (c : Config m r) (k : ℕ) ↦ M.run k c := by
  have hstep : Primrec₂ fun (_ : Config m r) (p : ℕ × Config m r) ↦ M.stepOrStay p.2 :=
    ((primrec_stepOrStay M).comp (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_rec Primrec.id hstep).of_eq fun c k ↦ ?_
  induction k with
  | zero => exact (run_zero M c).symm
  | succ k ih => dsimp only at ih ⊢; rw [run_succ', ih]

/-- If `M` terminates from every configuration, then `M.HaltsAtZero` is computable on
`Config m r`. -/
theorem TerminatesFromAll.computablePred_haltsAtZero {m r : ℕ} {M : Program m r}
    (hM : TerminatesFromAll M) : ComputablePred M.HaltsAtZero := by
  have hhalt : PrimrecPred fun p : Config m r × ℕ ↦ (M.run p.2 p.1).1 = Fin.last m :=
    Primrec.eq.comp (Primrec.fst.comp (primrec₂_run M)) (Primrec.const (Fin.last m))
  have hreg : Computable fun c : Config m r ↦ (M.run (Nat.find (hM c)) c).2 :=
    Computable.snd.comp ((primrec₂_run M).to_comp.comp Computable.id
      (Computable.find hhalt.computablePred hM))
  have hzero : ComputablePred fun c : Config m r ↦ (M.run (Nat.find (hM c)) c).2 = fun _ ↦ 0 := by
    rw [computablePred_iff_computable_decide]
    have heq : Primrec fun p : (Fin r → ℕ) × (Fin r → ℕ) ↦ decide (p.1 = p.2) := Primrec.eq.decide
    exact heq.to_comp.comp (hreg.pair (Computable.const (fun _ ↦ 0)))
  refine hzero.of_eq fun c ↦ ?_; rw [haltsAtZero_iff]
  refine ⟨fun hr ↦ ⟨Nat.find (hM c), Prod.ext (Nat.find_spec (hM c)) hr⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hstay := run_eq_of_le (Prod.ext (Nat.find_spec (hM c)) rfl)
    (Nat.find_min' (hM c) (congrArg Prod.fst hk))
  rw [hk] at hstay; exact congrArg Prod.snd hstay.symm

private theorem primrec_intEquiv : Primrec Equiv.intEquivNatSumNat :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun z ↦ by cases z <;> rfl

private theorem primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.sumCasesOn primrec_intEquiv Primrec.snd.to₂ (Primrec.const 0).to₂).of_eq fun z ↦ by
    cases z <;> rfl

private theorem primrecPred_int_nonneg : PrimrecPred fun z : ℤ ↦ 0 ≤ z := by
  have h : Primrec fun z : ℤ ↦ Sum.isLeft (Equiv.intEquivNatSumNat z) :=
    (Primrec.sumCasesOn primrec_intEquiv (Primrec.const true).to₂
      (Primrec.const false).to₂).of_eq fun z ↦ by cases z <;> rfl
  refine (Primrec.eq.comp h (Primrec.const true)).of_eq fun z ↦ ?_
  cases z with
  | ofNat n => change Sum.isLeft (Sum.inl n : ℕ ⊕ ℕ) = true ↔ 0 ≤ (n : ℤ); simp
  | negSucc n => change Sum.isLeft (Sum.inr n : ℕ ⊕ ℕ) = true ↔ 0 ≤ Int.negSucc n; simp

private theorem computablePred_comp_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Primrec f) :
    ComputablePred fun a ↦ p (f a) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hp
  exact ComputablePred.computable_iff.2 ⟨g ∘ f, hg.comp hf.to_comp, rfl⟩

/-- If `M` terminates from every configuration, then the image of `M.HaltsAtZero` inside
`Fin (r + 1) → ℤ` under `(q, reg) ↦ Fin.snoc (fun j ↦ (reg j : ℤ)) (q.1 : ℤ)` is computable. -/
theorem TerminatesFromAll.computablePred_haltsAtZero_intSnoc {m r : ℕ} {M : Program m r}
    (hM : TerminatesFromAll M) :
    ComputablePred fun v : Fin (r + 1) → ℤ ↦
      ∃ c : Config m r, M.HaltsAtZero c ∧
        Fin.snoc (fun j : Fin r ↦ (c.2 j : ℤ)) (c.1.val : ℤ) = v := by
  let decodeState : (Fin (r + 1) → ℤ) → Fin (m + 1) := fun v ↦
    if h : (v (Fin.last r)).toNat < m + 1 then ⟨(v (Fin.last r)).toNat, h⟩ else 0
  let decodeCfg : (Fin (r + 1) → ℤ) → Config m r :=
    fun v ↦ (decodeState v, fun j ↦ (v j.castSucc).toNat)
  have hltP : PrimrecPred fun v : Fin (r + 1) → ℤ ↦ (v (Fin.last r)).toNat < m + 1 :=
    Primrec.nat_lt.comp (primrec_int_toNat.comp (primrec_fin_eval (Fin.last r)))
      (Primrec.const (m + 1))
  have hval : Primrec fun v : Fin (r + 1) → ℤ ↦ (decodeState v).val :=
    (Primrec.ite hltP (primrec_int_toNat.comp (primrec_fin_eval (Fin.last r)))
      (Primrec.const 0)).of_eq fun v ↦ by dsimp only [decodeState]; split_ifs <;> rfl
  have hcfg : Primrec decodeCfg := (Primrec.fin_val_iff.1 hval).pair (by
    rw [Primrec.fin_curry]; exact Primrec₂.swap (Primrec.fin_curry₁.2 fun j ↦
      primrec_int_toNat.comp (primrec_fin_eval j.castSucc)))
  have hnnAll : ComputablePred fun v : Fin (r + 1) → ℤ ↦ ∀ j : Fin (r + 1), 0 ≤ v j := by
    have haux : ∀ k (hk : k ≤ r + 1),
        ComputablePred fun v : Fin (r + 1) → ℤ ↦ ∀ i : Fin (r + 1), i.val < k → 0 ≤ v i := by
      intro k; induction k with
      | zero =>
        intro _; exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).computablePred.of_eq
          fun _ ↦ ⟨fun _ _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ ↦ rfl⟩
      | succ k ih =>
        intro hk; refine ((ih (Nat.le_of_succ_le hk)).and
          (primrecPred_int_nonneg.comp (primrec_fin_eval ⟨k, hk⟩)).computablePred).of_eq fun v ↦
            ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun hall ↦
              ⟨fun i hi ↦ hall i (Nat.lt_succ_of_lt hi), hall ⟨k, hk⟩ (Nat.lt_succ_self k)⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
        · exact h1 i hlt
        · rw [show i = ⟨k, hk⟩ from Fin.ext heq]; exact h2
    exact (haux (r + 1) le_rfl).of_eq fun v ↦ ⟨fun h i ↦ h i i.isLt, fun h i _ ↦ h i⟩
  refine ((hnnAll.and hltP.computablePred).and
      (computablePred_comp_primrec hM.computablePred_haltsAtZero hcfg)).of_eq fun v ↦ ?_
  constructor
  · rintro ⟨⟨hnn, hlt⟩, hh⟩
    refine ⟨decodeCfg v, hh, funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · simp only [Fin.snoc_last, decodeCfg, decodeState, hlt, ↓reduceDIte]
      exact Int.toNat_of_nonneg (hnn (Fin.last r))
    · simp only [Fin.snoc_castSucc, decodeCfg]; exact Int.toNat_of_nonneg (hnn j.castSucc)
  · rintro ⟨⟨q, reg⟩, hh, rfl⟩
    let w : Fin (r + 1) → ℤ := Fin.snoc (fun j : Fin r ↦ (reg j : ℤ)) (q.val : ℤ)
    have hnn : ∀ i : Fin (r + 1), 0 ≤ w i :=
      fun i ↦ Fin.lastCases (by simp [w]) (fun j ↦ by simp [w]) i
    have hdec : decodeCfg w = (q, reg) := Prod.ext
      (Fin.ext (by dsimp only [decodeCfg, decodeState, w]; rw [Fin.snoc_last, Int.toNat_natCast]
                   simp only [q.isLt, ↓reduceDIte]))
      (funext fun j ↦ by simp [decodeCfg, w])
    exact ⟨⟨hnn, by simp [q.isLt]⟩, by rwa [hdec]⟩

/-! ### Register preservation and upstream combinator closure -/

/-- Program `M` preserves register `j` if every single step leaves register `j` unchanged. -/
def PreservesReg {m r : ℕ} (M : Program m r) (j : Fin r) : Prop :=
  ∀ c : Config m r, (M.stepOrStay c).2 j = c.2 j

/-- Definitional unfolding of `RegisterMachine.Program.PreservesReg`. -/
theorem preservesReg_def {m r : ℕ} (M : Program m r) (j : Fin r) :
    PreservesReg M j = ∀ c : Config m r, (M.stepOrStay c).2 j = c.2 j := (rfl)

@[grind =] theorem preservesReg_iff {m r : ℕ} (M : Program m r) (j : Fin r) :
    PreservesReg M j ↔ ∀ c : Config m r, (M.stepOrStay c).2 j = c.2 j := Iff.rfl

/-- Syntactic characterization: `M` preserves register `j` iff no instruction accesses `j`. -/
theorem preservesReg_iff_instr_reg_ne {m r : ℕ} (M : Program m r) (j : Fin r) :
    PreservesReg M j ↔ ∀ i : Fin m, Instr.reg (M i) ≠ j := by
  constructor
  · intro hpres i hij; cases hM : M i with
    | inc j' q' =>
      rw [hM, Instr.reg_inc] at hij; subst hij; have h := hpres (i.castSucc, fun _ ↦ 0)
      rw [stepOrStay_of_step (step_castSucc_inc M hM _)] at h; simp at h
    | jzdec j' q₀ q₁ =>
      rw [hM, Instr.reg_jzdec] at hij; subst hij; have h := hpres (i.castSucc, fun _ ↦ 1)
      rw [stepOrStay_of_step (step_castSucc_jzdec_pos M hM (k := 0) rfl)] at h; simp at h
  · intro hne ⟨q, reg⟩; refine Fin.lastCases (by simp) (fun i ↦ ?_) q; have hi := hne i
    cases hM : M i with
    | inc j' q' =>
      rw [hM, Instr.reg_inc] at hi; rw [stepOrStay_of_step (step_castSucc_inc M hM reg)]
      simp [hi.symm]
    | jzdec j' q₀ q₁ =>
      rw [hM, Instr.reg_jzdec] at hi; cases hj : reg j' with
      | zero => rw [stepOrStay_of_step (step_castSucc_jzdec_zero M hM hj)]
      | succ d => rw [stepOrStay_of_step (step_castSucc_jzdec_pos M hM hj)]; simp [hi.symm]

/-- A preserved register retains its initial value along every multi-step run. -/
theorem PreservesReg.run_eq {m r : ℕ} {M : Program m r} {j : Fin r}
    (h : PreservesReg M j) (k : ℕ) (c : Config m r) : (M.run k c).2 j = c.2 j := by
  induction k generalizing c with | zero => rw [run_zero] | succ k ih => rw [run_succ, ih, h c]

theorem preservesReg_empty (r : ℕ) (j : Fin r) : PreservesReg (empty r) j :=
  (preservesReg_iff_instr_reg_ne _ _).2 fun i ↦ Fin.elim0 i

theorem terminatesFromAll_empty (r : ℕ) : TerminatesFromAll (empty r) := fun ⟨q, _⟩ ↦
  ⟨0, by rw [run_zero]; exact Fin.eq_last_of_not_lt (by omega)⟩

theorem terminatesFromAll_incReg {r : ℕ} (j : Fin r) : TerminatesFromAll (incReg j) := by
  rintro ⟨q, reg⟩; refine Fin.lastCases ⟨0, by rw [run_zero]⟩ (fun i ↦ ?_) q
  rw [show i.castSucc = (0 : Fin 2) from Fin.ext (by simp)]
  obtain ⟨k, hk⟩ :=
    (terminates_iff _ _ _).1 (terminates_incReg j reg); exact ⟨k, congrArg Prod.fst hk⟩

theorem terminatesFromAll_clearReg {r : ℕ} (j : Fin r) : TerminatesFromAll (clearReg j) := by
  rintro ⟨q, reg⟩; refine Fin.lastCases ⟨0, by rw [run_zero]⟩ (fun i ↦ ?_) q
  rw [show i.castSucc = (0 : Fin 2) from Fin.ext (by simp)]
  obtain ⟨k, hk⟩ := (terminates_iff _ _ _).1 (terminates_clearReg j reg)
  exact ⟨k, congrArg Prod.fst hk⟩

theorem terminatesFromAll_mapRegs {m r₁ r₂ : ℕ} {ρ : Fin r₁ → Fin r₂}
    (hρ : Function.Injective ρ) {M : Program m r₁} (hM : TerminatesFromAll M) :
    TerminatesFromAll (M.mapRegs ρ) := by
  rintro ⟨q, reg₂⟩; obtain ⟨k, hk⟩ := hM (q, reg₂ ∘ ρ)
  obtain ⟨_, hrun, _, _⟩ := run_mapRegs hρ M k q reg₂; exact ⟨k, by rw [hrun, hk]⟩

theorem preservesReg_mapRegs_of_not_mem_range {m r₁ r₂ : ℕ} {ρ : Fin r₁ → Fin r₂}
    (hρ : Function.Injective ρ) (M : Program m r₁) {k : Fin r₂} (hk : k ∉ Set.range ρ) :
    PreservesReg (M.mapRegs ρ) k := by
  rintro ⟨q, reg₂⟩; obtain ⟨_, hrun, _, hout⟩ := run_mapRegs hρ M 1 q reg₂
  rw [run_succ, run_zero] at hrun; exact (congrFun (congrArg Prod.snd hrun) k).trans (hout k hk)

private theorem preservesReg_of_one_state_changes {r : ℕ} {M : Program 1 r} {j k : Fin r}
    (hjk : j ≠ k) {reg reg' : Fin r → ℕ} (ht : M.Terminates reg reg') (hch : reg' j ≠ reg j) :
    PreservesReg M k := by
  rw [preservesReg_iff_instr_reg_ne]; intro i hik
  have hp : PreservesReg M j := (preservesReg_iff_instr_reg_ne M j).2 fun i' ↦ by
    rw [Subsingleton.elim i' i, hik]; exact hjk.symm
  obtain ⟨t, ht'⟩ := (terminates_iff _ _ _).1 ht
  have heq := hp.run_eq t (0, reg); rw [ht'] at heq; exact hch heq

theorem preservesReg_incReg {r : ℕ} {j k : Fin r} (hjk : j ≠ k) : PreservesReg (incReg j) k :=
  preservesReg_of_one_state_changes hjk (terminates_incReg j (fun _ ↦ 0)) (by simp)

theorem preservesReg_clearReg {r : ℕ} {j k : Fin r} (hjk : j ≠ k) : PreservesReg (clearReg j) k :=
  preservesReg_of_one_state_changes hjk
    (terminates_clearReg j (Function.update (fun _ ↦ 0) j 1)) (by simp)

/-! ### API-equipped total combinators and register primitives -/

private theorem step_of_embed {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r}
    (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (ψ : Fin m₁ → Fin m₂)
    (hφ : ∀ i : Fin m₁, φ i.castSucc = (ψ i).castSucc)
    (hM : ∀ i : Fin m₁, M₂ (ψ i) = (M₁ i).mapStates φ)
    {q q' : Fin (m₁ + 1)} {reg reg' : Fin r → ℕ}
    (h : M₁.step (q, reg) = some (q', reg')) : M₂.step (φ q, reg) = some (φ q', reg') := by
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q h; rw [hφ i]
  cases hMi : M₁ i with
  | inc j q₁ =>
    simp only [step_castSucc_inc M₁ hMi, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact step_castSucc_inc M₂ (by rw [hM i, hMi,
      Instr.mapStates_inc]) reg
  | jzdec j q₀ q₁ =>
    cases hj : reg j with
    | zero =>
      simp only [step_castSucc_jzdec_zero M₁ hMi hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact step_castSucc_jzdec_zero M₂ (q₁ := φ q₁) (by rw [hM i, hMi, Instr.mapStates_jzdec]) hj
    | succ d =>
      simp only [step_castSucc_jzdec_pos M₁ hMi hj, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact step_castSucc_jzdec_pos M₂ (q₀ := φ q₀) (by rw [hM i, hMi, Instr.mapStates_jzdec]) hj

private theorem run_of_embed {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r}
    (φ : Fin (m₁ + 1) → Fin (m₂ + 1)) (ψ : Fin m₁ → Fin m₂)
    (hφ : ∀ i : Fin m₁, φ i.castSucc = (ψ i).castSucc)
    (hM : ∀ i : Fin m₁, M₂ (ψ i) = (M₁ i).mapStates φ)
    {k : ℕ} {q : Fin (m₁ + 1)} {reg : Fin r → ℕ}
    (hne : ∀ t < k, (M₁.run t (q, reg)).1 ≠ Fin.last m₁) :
    M₂.run k (φ q, reg) = (φ (M₁.run k (q, reg)).1, (M₁.run k (q, reg)).2) := by
  induction k generalizing q reg with
  | zero => rw [run_zero, run_zero]
  | succ k ih =>
    have hsne : M₁.step (q, reg) ≠ none := by
      rw [ne_eq, step_eq_none_iff]; have h0 := hne 0 (Nat.zero_lt_succ k); rwa [run_zero] at h0
    obtain ⟨⟨q₁, reg₁⟩, hs⟩ := Option.ne_none_iff_exists'.1 hsne
    have hs' := step_of_embed φ ψ hφ hM hs
    rw [run_succ, stepOrStay_of_step hs', run_succ, stepOrStay_of_step hs]
    exact ih fun t ht ↦ by
      have h := hne (t + 1) (Nat.succ_lt_succ ht); rwa [run_succ, stepOrStay_of_step hs] at h

/-- State embedding of `Fin (m₁ + 1)` into `Fin (m₁ + m₂ + 1)`. -/
def embedLeft {m₁ : ℕ} (m₂ : ℕ) (q : Fin (m₁ + 1)) : Fin (m₁ + m₂ + 1) :=
  Fin.castLE (Nat.add_le_add_right (Nat.le_add_right m₁ m₂) 1) q

@[simp] theorem embedLeft_val {m₁ : ℕ} (m₂ : ℕ) (q : Fin (m₁ + 1)) : (embedLeft m₂ q).val = q.val :=
  (rfl)

@[simp] theorem embedLeft_zero (m₁ m₂ : ℕ) : embedLeft m₂ (0 : Fin (m₁ + 1)) = 0 := Fin.ext (rfl)

@[simp] theorem embedLeft_last (m₁ m₂ : ℕ) :
    embedLeft m₂ (Fin.last m₁) = Fin.natAdd m₁ (0 : Fin (m₂ + 1)) := Fin.ext (by simp)

@[simp] theorem embedLeft_castSucc {m₁ : ℕ} (m₂ : ℕ) (i : Fin m₁) :
    embedLeft m₂ i.castSucc = (Fin.castAdd m₂ i).castSucc := Fin.ext (rfl)

/-- Sequential composition `seqTotal M₁ M₂` with exposed instruction-level API. -/
def seqTotal {m₁ m₂ r : ℕ} (M₁ : Program m₁ r) (M₂ : Program m₂ r) : Program (m₁ + m₂) r :=
  Fin.addCases (fun i ↦ (M₁ i).mapStates (embedLeft m₂))
    (fun i ↦ (M₂ i).mapStates (Fin.natAdd m₁ : Fin (m₂ + 1) → Fin (m₁ + m₂ + 1)))

@[simp] theorem seqTotal_castAdd {m₁ m₂ r : ℕ} (M₁ : Program m₁ r) (M₂ : Program m₂ r)
    (i : Fin m₁) : seqTotal M₁ M₂ (Fin.castAdd m₂ i) = (M₁ i).mapStates (embedLeft m₂) := by
  simp [seqTotal]

@[simp] theorem seqTotal_natAdd {m₁ m₂ r : ℕ} (M₁ : Program m₁ r) (M₂ : Program m₂ r)
    (i : Fin m₂) : seqTotal M₁ M₂ (Fin.natAdd m₁ i) =
      (M₂ i).mapStates (Fin.natAdd m₁ : Fin (m₂ + 1) → Fin (m₁ + m₂ + 1)) := by simp [seqTotal]

theorem preservesReg_seqTotal {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r} {j : Fin r}
    (h₁ : PreservesReg M₁ j) (h₂ : PreservesReg M₂ j) : PreservesReg (seqTotal M₁ M₂) j := by
  rw [preservesReg_iff_instr_reg_ne] at h₁ h₂ ⊢
  exact Fin.addCases (fun i₁ ↦ by simpa using h₁ i₁) (fun i₂ ↦ by simpa using h₂ i₂)

theorem terminates_seqTotal {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r}
    {reg₀ reg₁ reg₂ : Fin r → ℕ}
    (h₁ : M₁.Terminates reg₀ reg₁) (h₂ : M₂.Terminates reg₁ reg₂) :
    (seqTotal M₁ M₂).Terminates reg₀ reg₂ := by
  obtain ⟨k₁, hk₁, hne₁⟩ := h₁.exists_minimal; obtain ⟨k₂, hk₂, hne₂⟩ := h₂.exists_minimal
  rw [terminates_iff]; refine ⟨k₁ + k₂, ?_⟩; rw [run_add]
  have hL := run_of_embed (M₁ := M₁) (M₂ := seqTotal M₁ M₂) (embedLeft m₂) (Fin.castAdd m₂)
    (embedLeft_castSucc m₂) (seqTotal_castAdd M₁ M₂) hne₁
  have hR := run_of_embed (M₁ := M₂) (M₂ := seqTotal M₁ M₂) (Fin.natAdd m₁) (Fin.natAdd m₁)
    (fun _ ↦ Fin.ext rfl) (seqTotal_natAdd M₁ M₂) hne₂
  rw [embedLeft_zero, hk₁, embedLeft_last] at hL; rw [hL, hR, hk₂]; exact Prod.ext (Fin.ext rfl) rfl

theorem terminatesFromAll_seqTotal {m₁ m₂ r : ℕ} {M₁ : Program m₁ r} {M₂ : Program m₂ r}
    (h₁ : TerminatesFromAll M₁) (h₂ : TerminatesFromAll M₂) :
    TerminatesFromAll (seqTotal M₁ M₂) := by
  have hright : ∀ (q₂ : Fin (m₂ + 1)) (reg : Fin r → ℕ),
      ∃ k : ℕ, ((seqTotal M₁ M₂).run k (Fin.natAdd m₁ q₂, reg)).1 = Fin.last (m₁ + m₂) := by
    intro q₂ reg; obtain ⟨k₂, hk₂, hne₂⟩ := h₂.exists_minimal (q₂, reg)
    have hrun := run_of_embed (M₁ := M₂) (M₂ := seqTotal M₁ M₂) (Fin.natAdd m₁) (Fin.natAdd m₁)
      (fun _ ↦ Fin.ext rfl) (seqTotal_natAdd M₁ M₂) hne₂
    exact ⟨k₂, by rw [hrun, hk₂]; exact Fin.ext rfl⟩
  rintro ⟨q, reg⟩; by_cases hlt : q.val < m₁
  · let q₁ : Fin (m₁ + 1) := ⟨q.val, by omega⟩; obtain ⟨k₁, hk₁, hne₁⟩ :=
      h₁.exists_minimal (q₁, reg)
    have hL := run_of_embed (M₁ := M₁) (M₂ := seqTotal M₁ M₂) (embedLeft m₂) (Fin.castAdd m₂)
      (embedLeft_castSucc m₂) (seqTotal_castAdd M₁ M₂) hne₁
    rw [show embedLeft m₂ q₁ = q from Fin.ext rfl, hk₁, embedLeft_last] at hL
    obtain ⟨k₂, hk₂⟩ := hright 0 (M₁.run k₁ (q₁, reg)).2
    exact ⟨k₁ + k₂, by rw [run_add, hL, hk₂]⟩
  · let q₂ : Fin (m₂ + 1) := ⟨q.val - m₁, by omega⟩
    rw [show q = Fin.natAdd m₁ q₂ from Fin.ext (by simp [q₂]; omega)]; exact hright q₂ reg

/-- State target map for `loopTotal`: sends `Fin.last m` to `0` and `i.castSucc` to
`i.succ.castSucc`. -/
def loopTarget {m : ℕ} (q : Fin (m + 1)) : Fin (m + 2) :=
    Fin.lastCases 0 (fun i ↦ i.succ.castSucc) q

@[simp] theorem loopTarget_last (m : ℕ) : loopTarget (Fin.last m) = 0 := by simp [loopTarget]

@[simp] theorem loopTarget_castSucc {m : ℕ} (i : Fin m) :
    loopTarget i.castSucc = i.succ.castSucc := by simp [loopTarget]

/-- While register `j` is nonzero, decrement `j` and execute `body`; otherwise halt. -/
def loopTotal {m r : ℕ} (j : Fin r) (body : Program m r) : Program (m + 1) r :=
  Fin.cases (.jzdec j (Fin.last (m + 1)) (loopTarget (0 : Fin (m + 1))))
    (fun i ↦ (body i).mapStates loopTarget)

@[simp] theorem loopTotal_zero {m r : ℕ} (j : Fin r) (body : Program m r) :
    loopTotal j body 0 = .jzdec j (Fin.last (m + 1)) (loopTarget (0 : Fin (m + 1))) := by
  simp [loopTotal]

@[simp] theorem loopTotal_succ {m r : ℕ} (j : Fin r) (body : Program m r) (i : Fin m) :
    loopTotal j body i.succ = (body i).mapStates loopTarget := by simp [loopTotal]

theorem preservesReg_loopTotal {m r : ℕ} {j k : Fin r} {body : Program m r}
    (hjk : j ≠ k) (hbody : PreservesReg body k) : PreservesReg (loopTotal j body) k := by
  rw [preservesReg_iff_instr_reg_ne] at hbody ⊢
  exact Fin.cases (by simpa using hjk) (fun i' ↦ by simpa using hbody i')

theorem terminates_loopTotal {m r : ℕ} {j : Fin r} {body : Program m r}
    {F : ℕ → Fin r → ℕ} {n : ℕ} (hval : ∀ d ≤ n, F d j = d)
    (hbody : ∀ d < n, body.Terminates (Function.update (F (d + 1)) j d) (F d)) :
    (loopTotal j body).Terminates (F n) (F 0) := by
  rw [terminates_iff]; induction n with
  | zero =>
    refine ⟨1, ?_⟩
    have hs := step_castSucc_jzdec_zero (loopTotal j body) (loopTotal_zero j body) (hval 0 le_rfl)
    change (loopTotal j body).run 1 ((0 : Fin (m + 1)).castSucc, F 0) = _
    rw [run_succ, stepOrStay_of_step hs, run_zero]
  | succ n ih =>
    obtain ⟨k₁, hk₁, hne₁⟩ := (hbody n (Nat.lt_succ_self n)).exists_minimal
    obtain ⟨k₂, hk₂⟩ := ih (fun d hd ↦ hval d (Nat.le_succ_of_le hd))
      (fun d hd ↦ hbody d (Nat.lt_succ_of_lt hd))
    refine ⟨1 + k₁ + k₂, ?_⟩
    have hs0 := step_castSucc_jzdec_pos (loopTotal j body) (loopTotal_zero j body)
      (hval (n + 1) le_rfl)
    have hbody_run := run_of_embed (M₁ := body) (M₂ := loopTotal j body)
      loopTarget Fin.succ loopTarget_castSucc (loopTotal_succ j body) hne₁
    have hiter : (loopTotal j body).run (1 + k₁) (0, F (n + 1)) = (0, F n) := by
      change (loopTotal j body).run (1 + k₁) ((0 : Fin (m + 1)).castSucc, F (n + 1)) = _
      rw [Nat.add_comm 1 k₁, run_succ, stepOrStay_of_step hs0, hbody_run, hk₁, loopTarget_last]
    rw [run_add, hiter, hk₂]

theorem terminatesFromAll_loopTotal {m r : ℕ} {j : Fin r} {body : Program m r}
    (hbody : TerminatesFromAll body) (hpres : PreservesReg body j) :
    TerminatesFromAll (loopTotal j body) := by
  have hfrom : ∀ (q : Fin (m + 1)) (reg : Fin r → ℕ), ∃ (k : ℕ) (reg' : Fin r → ℕ),
      (loopTotal j body).run k (loopTarget q, reg) = (0, reg') ∧ reg' j = reg j := by
    intro q reg; obtain ⟨k, hk, hne⟩ := hbody.exists_minimal (q, reg)
    have hrun := run_of_embed (M₁ := body) (M₂ := loopTotal j body)
      loopTarget Fin.succ loopTarget_castSucc (loopTotal_succ j body) hne
    exact ⟨k, (body.run k (q, reg)).2, by rw [hrun, hk, loopTarget_last], hpres.run_eq k (q, reg)⟩
  have hhdr : ∀ (n : ℕ) (reg : Fin r → ℕ), reg j = n →
      ∃ k : ℕ, ((loopTotal j body).run k (0, reg)).1 = Fin.last (m + 1) := by
    intro n; induction n with
    | zero =>
      intro reg hj; refine ⟨1, ?_⟩
      have hs := step_castSucc_jzdec_zero (loopTotal j body) (loopTotal_zero j body) hj
      change ((loopTotal j body).run 1 ((0 : Fin (m + 1)).castSucc, reg)).1 = _
      rw [run_succ, stepOrStay_of_step hs, run_zero]
    | succ n ih =>
      intro reg hj
      have hs := step_castSucc_jzdec_pos (loopTotal j body) (loopTotal_zero j body) hj
      obtain ⟨k₁, reg', hrun₁, hreg'⟩ := hfrom 0 (Function.update reg j n)
      obtain ⟨k₂, hk₂⟩ := ih reg' (by rwa [Function.update_self] at hreg')
      have hiter : (loopTotal j body).run (1 + k₁) (0, reg) = (0, reg') := by
        change (loopTotal j body).run (1 + k₁) ((0 : Fin (m + 1)).castSucc, reg) = _
        rw [Nat.add_comm 1 k₁, run_succ, stepOrStay_of_step hs, hrun₁]
      exact ⟨1 + k₁ + k₂, by rw [run_add, hiter, hk₂]⟩
  rintro ⟨q, reg⟩; refine Fin.lastCases ⟨0, by rw [run_zero]⟩ (fun i ↦ ?_) q
  refine Fin.cases (hhdr (reg j) reg rfl) (fun i' ↦ ?_) i
  obtain ⟨k₁, reg', hrun₁, _⟩ := hfrom i'.castSucc reg
  obtain ⟨k₂, hk₂⟩ := hhdr (reg' j) reg' rfl
  exact ⟨k₁ + k₂, by rw [run_add, ← loopTarget_castSucc i', hrun₁, hk₂]⟩

/-- Clear all `r` registers to `0` with exposed instruction-level API. -/
def clearAllTotal (r : ℕ) : Program r r := fun i ↦ .jzdec i i.succ i.castSucc

@[simp] theorem clearAllTotal_apply (r : ℕ) (i : Fin r) :
    clearAllTotal r i = .jzdec i i.succ i.castSucc := (rfl)

private theorem run_clearAllTotal_step {r : ℕ} (i : Fin r) (reg : Fin r → ℕ) :
    (clearAllTotal r).run (reg i + 1) (i.castSucc, reg) = (i.succ, Function.update reg i 0) := by
  generalize hn : reg i = n; induction n generalizing reg with
  | zero =>
    rw [Nat.zero_add, run_succ,
      stepOrStay_of_step (step_castSucc_jzdec_zero (clearAllTotal r) (clearAllTotal_apply r i) hn),
      run_zero, ← hn, Function.update_eq_self]
  | succ n ih =>
    rw [run_succ,
      stepOrStay_of_step (step_castSucc_jzdec_pos (clearAllTotal r) (clearAllTotal_apply r i) hn)]
    have hr := ih (Function.update reg i n) (Function.update_self i n reg)
    rwa [show Function.update (Function.update reg i n) i 0 = Function.update reg i 0 by
      ext k; by_cases hki : k = i <;> simp [hki]] at hr

private theorem exists_run_clearAllTotal {r : ℕ} :
    ∀ (d : ℕ) (hd : d ≤ r) (rg : Fin r → ℕ),
      ∃ k : ℕ, (clearAllTotal r).run k (⟨r - d, by omega⟩, rg) =
        (Fin.last r, fun j : Fin r ↦ if j.val < r - d then rg j else 0)
  | 0, _, rg =>
    ⟨0, by rw [run_zero]; exact Prod.ext (Fin.ext (by simp)) (funext fun j ↦ by simp [j.isLt])⟩
  | d + 1, hd, rg => by
    let i : Fin r := ⟨r - (d + 1), by omega⟩
    obtain ⟨k, hk⟩ := exists_run_clearAllTotal d (by omega) (Function.update rg i 0)
    refine ⟨rg i + 1 + k, ?_⟩
    rw [run_add, show (⟨r - (d + 1), by omega⟩ : Fin (r + 1)) = i.castSucc from Fin.ext rfl,
      run_clearAllTotal_step i rg,
      show i.succ = ⟨r - d, by omega⟩ from Fin.ext (by simp [i]; omega), hk]
    refine Prod.ext rfl (funext fun j ↦ ?_); dsimp only
    by_cases hji : j = i
    · subst hji; simp [i]
    · have hne : j.val ≠ r - (d + 1) := Fin.val_ne_of_ne hji
      split_ifs <;> first | omega | rw [Function.update_of_ne hji]

theorem terminates_clearAllTotal (r : ℕ) (reg : Fin r → ℕ) :
    (clearAllTotal r).Terminates reg (fun _ ↦ 0) := by
  rw [terminates_iff]; obtain ⟨k, hk⟩ := exists_run_clearAllTotal r le_rfl reg
  exact ⟨k, by simpa [show (⟨r - r, by omega⟩ : Fin (r + 1)) = 0 from Fin.ext (by simp)] using hk⟩

theorem terminatesFromAll_clearAllTotal (r : ℕ) : TerminatesFromAll (clearAllTotal r) := by
  rintro ⟨q, reg⟩; obtain ⟨k, hk⟩ := exists_run_clearAllTotal (r - q.val) (by omega) reg
  rw [show (⟨r - (r - q.val), by omega⟩ : Fin (r + 1)) = q from Fin.ext (by dsimp; omega)] at hk
  exact ⟨k, congrArg Prod.fst hk⟩

/-- Add register `src` into `dst` while clearing `src` to `0` (`src ≠ dst`). -/
def addMoveRegTotal {r : ℕ} (src dst : Fin r) : Program 2 r := loopTotal src (incReg dst)

theorem preservesReg_addMoveRegTotal {r : ℕ} {src dst k : Fin r} (hs : src ≠ k) (hd : dst ≠ k) :
    PreservesReg (addMoveRegTotal src dst) k := preservesReg_loopTotal hs (preservesReg_incReg hd)

theorem terminatesFromAll_addMoveRegTotal {r : ℕ} {src dst : Fin r} (hne : src ≠ dst) :
    TerminatesFromAll (addMoveRegTotal src dst) :=
  terminatesFromAll_loopTotal (terminatesFromAll_incReg dst) (preservesReg_incReg hne.symm)

theorem terminates_addMoveRegTotal {r : ℕ} {src dst : Fin r} (hne : src ≠ dst) (reg : Fin r → ℕ) :
    (addMoveRegTotal src dst).Terminates reg
      (Function.update (Function.update reg dst (reg dst + reg src)) src 0) := by
  let F : ℕ → Fin r → ℕ := fun d ↦
    Function.update (Function.update reg dst (reg dst + (reg src - d))) src d
  have h := terminates_loopTotal (j := src) (body := incReg dst) (F := F) (n := reg src)
    (fun d _ ↦ by simp [F]) (fun d hd ↦ by
      have hs := terminates_incReg dst (Function.update (F (d + 1)) src d)
      have hsub : reg src - (d + 1) + 1 = reg src - d := by omega
      rwa [show Function.update (Function.update (F (d + 1)) src d) dst
          (Function.update (F (d + 1)) src d dst + 1) = F d by
        ext k; rcases eq_or_ne k src with rfl | hks
        · simp [F, hne]
        · rcases eq_or_ne k dst with rfl | hkd
          · simp [F, hne.symm, Nat.add_assoc, hsub]
          · simp [F, hks, hkd]] at hs)
  rw [show F (reg src) = reg by
    ext k; rcases eq_or_ne k src with rfl | hks
    · simp [F]
    · rcases eq_or_ne k dst with rfl | hkd
      · simp [F, hne.symm]
      · simp [F, hks, hkd]] at h
  simpa [addMoveRegTotal, F] using h

/-- Move register `src` into `dst`, overwriting `dst` and clearing `src` (`src ≠ dst`). -/
def moveRegTotal {r : ℕ} (src dst : Fin r) : Program 3 r :=
  seqTotal (clearReg dst) (addMoveRegTotal src dst)

theorem preservesReg_moveRegTotal {r : ℕ} {src dst k : Fin r} (hs : src ≠ k) (hd : dst ≠ k) :
    PreservesReg (moveRegTotal src dst) k :=
  preservesReg_seqTotal (preservesReg_clearReg hd) (preservesReg_addMoveRegTotal hs hd)

theorem terminatesFromAll_moveRegTotal {r : ℕ} {src dst : Fin r} (hne : src ≠ dst) :
    TerminatesFromAll (moveRegTotal src dst) :=
  terminatesFromAll_seqTotal (terminatesFromAll_clearReg dst)
    (terminatesFromAll_addMoveRegTotal hne)

theorem terminates_moveRegTotal {r : ℕ} {src dst : Fin r} (hne : src ≠ dst) (reg : Fin r → ℕ) :
    (moveRegTotal src dst).Terminates reg
      (Function.update (Function.update reg dst (reg src)) src 0) := by
  have h2 := terminates_addMoveRegTotal hne (Function.update reg dst 0)
  rw [show Function.update (Function.update (Function.update reg dst 0) dst
        (Function.update reg dst 0 dst + Function.update reg dst 0 src)) src 0 =
      Function.update (Function.update reg dst (reg src)) src 0 by
    ext k; rcases eq_or_ne k src with rfl | hks
    · simp
    · rcases eq_or_ne k dst with rfl | hkd
      · simp [hne]
      · simp [hks, hkd]] at h2
  exact terminates_seqTotal (terminates_clearReg dst reg) h2

/-- Copy register `src` into `dst` using scratch `tmp` (pairwise distinct), leaving `tmp = 0`. -/
def copyRegTotal {r : ℕ} (src dst tmp : Fin r) : Program 7 r :=
  seqTotal (seqTotal (seqTotal (clearReg dst) (clearReg tmp))
      (loopTotal src (seqTotal (incReg dst) (incReg tmp)))) (addMoveRegTotal tmp src)

theorem terminatesFromAll_copyRegTotal {r : ℕ} {src dst tmp : Fin r}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (_hdt : dst ≠ tmp) :
    TerminatesFromAll (copyRegTotal src dst tmp) :=
  terminatesFromAll_seqTotal (terminatesFromAll_seqTotal
      (terminatesFromAll_seqTotal (terminatesFromAll_clearReg dst) (terminatesFromAll_clearReg tmp))
      (terminatesFromAll_loopTotal
        (terminatesFromAll_seqTotal (terminatesFromAll_incReg dst) (terminatesFromAll_incReg tmp))
        (preservesReg_seqTotal (preservesReg_incReg hsd.symm) (preservesReg_incReg hst.symm))))
    (terminatesFromAll_addMoveRegTotal hst.symm)

theorem terminates_copyRegTotal {r : ℕ} {src dst tmp : Fin r}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (reg : Fin r → ℕ) :
    (copyRegTotal src dst tmp).Terminates reg
      (Function.update (Function.update reg dst (reg src)) tmp 0) := by
  let reg₁ := Function.update (Function.update reg dst 0) tmp 0
  have hclear := terminates_seqTotal (terminates_clearReg dst reg)
    (terminates_clearReg tmp (Function.update reg dst 0))
  let F : ℕ → Fin r → ℕ := fun d ↦
    Function.update (Function.update (Function.update reg dst (reg src - d)) tmp (reg src - d))
      src d
  have hloop := terminates_loopTotal (j := src) (body := seqTotal (incReg dst) (incReg tmp))
    (F := F) (n := reg src) (fun d _ ↦ by simp [F]) (fun d hd ↦ by
      let base := Function.update (F (d + 1)) src d
      have hc := terminates_seqTotal (terminates_incReg dst base)
        (terminates_incReg tmp (Function.update base dst (base dst + 1)))
      have hsub : reg src - (d + 1) + 1 = reg src - d := by omega
      rwa [show Function.update (Function.update base dst (base dst + 1)) tmp
          (Function.update base dst (base dst + 1) tmp + 1) = F d by
        ext k; rcases eq_or_ne k src with rfl | hks
        · simp [base, F, hsd, hst]
        · rcases eq_or_ne k tmp with rfl | hkt
          · simp [base, F, hst.symm, hdt.symm, hsub]
          · rcases eq_or_ne k dst with rfl | hkd
            · simp [base, F, hsd.symm, hdt, hsub]
            · simp [base, F, hks, hkt, hkd]] at hc)
  rw [show F (reg src) = reg₁ by
    ext k; rcases eq_or_ne k src with rfl | hks
    · simp [F, reg₁, hsd, hst]
    · rcases eq_or_ne k tmp with rfl | hkt
      · simp [F, reg₁, hst.symm]
      · rcases eq_or_ne k dst with rfl | hkd
        · simp [F, reg₁, hsd.symm, hdt]
        · simp [F, reg₁, hks, hkt, hkd]] at hloop
  have hrestore := terminates_addMoveRegTotal hst.symm (F 0)
  rw [show Function.update (Function.update (F 0) src (F 0 src + F 0 tmp)) tmp 0 =
      Function.update (Function.update reg dst (reg src)) tmp 0 by
    ext k; rcases eq_or_ne k tmp with rfl | hkt
    · simp
    · rcases eq_or_ne k src with rfl | hks
      · simp [F, hkt, hst.symm, hsd]
      · rcases eq_or_ne k dst with rfl | hkd
        · simp [F, hsd.symm, hdt]
        · simp [F, hkt, hks, hkd]] at hrestore
  exact terminates_seqTotal (terminates_seqTotal hclear hloop) hrestore

/-! ### Conditional branching combinator -/

private def branchLeft {m₀ : ℕ} (m₁ : ℕ) (q : Fin (m₀ + 1)) : Fin (1 + m₀ + m₁ + 1) :=
  Fin.lastCases (Fin.last (1 + m₀ + m₁)) (fun i ↦ ⟨1 + i.val, by omega⟩) q

private def branchRight (m₀ : ℕ) {m₁ : ℕ} (q : Fin (m₁ + 1)) : Fin (1 + m₀ + m₁ + 1) :=
  Fin.lastCases (Fin.last (1 + m₀ + m₁)) (fun i ↦ ⟨1 + m₀ + i.val, by omega⟩) q

@[simp] private theorem branchLeft_castSucc {m₀ : ℕ} (m₁ : ℕ) (i : Fin m₀) :
    branchLeft m₁ i.castSucc = (⟨1 + i.val, by omega⟩ : Fin (1 + m₀ + m₁)).castSucc := by
  simp [branchLeft]

@[simp] private theorem branchRight_castSucc (m₀ : ℕ) {m₁ : ℕ} (i : Fin m₁) :
    branchRight m₀ i.castSucc = (⟨1 + m₀ + i.val, by omega⟩ : Fin (1 + m₀ + m₁)).castSucc := by
  simp [branchRight]

/-- Test register `j`: if `0`, execute `M₀`; if `k + 1`, write `k` and execute `M₁`. -/
def branchZero {m₀ m₁ r : ℕ} (j : Fin r) (M₀ : Program m₀ r) (M₁ : Program m₁ r) :
    Program (1 + m₀ + m₁) r := fun q ↦
  if h0 : q.val = 0 then
    .jzdec j (branchLeft m₁ (0 : Fin (m₀ + 1))) (branchRight m₀ (0 : Fin (m₁ + 1)))
  else if h1 : q.val < 1 + m₀ then (M₀ ⟨q.val - 1, by omega⟩).mapStates (branchLeft m₁)
  else (M₁ ⟨q.val - (1 + m₀), by omega⟩).mapStates (branchRight m₀)

private theorem branchZero_left_run {m₀ m₁ r : ℕ} {j : Fin r}
    (M₀ : Program m₀ r) (M₁ : Program m₁ r) {k : ℕ} {q : Fin (m₀ + 1)} {reg : Fin r → ℕ}
    (hne : ∀ t < k, (M₀.run t (q, reg)).1 ≠ Fin.last m₀) :
    (branchZero j M₀ M₁).run k (branchLeft m₁ q, reg) =
      (branchLeft m₁ (M₀.run k (q, reg)).1, (M₀.run k (q, reg)).2) :=
  run_of_embed (branchLeft m₁) (fun i : Fin m₀ ↦ ⟨1 + i.val, by omega⟩) (branchLeft_castSucc m₁)
    (fun i ↦ by simp only [branchZero, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte,
      show 1 + i.val < 1 + m₀ by omega, Nat.add_sub_cancel_left]) hne

private theorem branchZero_right_run {m₀ m₁ r : ℕ} {j : Fin r}
    (M₀ : Program m₀ r) (M₁ : Program m₁ r) {k : ℕ} {q : Fin (m₁ + 1)} {reg : Fin r → ℕ}
    (hne : ∀ t < k, (M₁.run t (q, reg)).1 ≠ Fin.last m₁) :
    (branchZero j M₀ M₁).run k (branchRight m₀ q, reg) =
      (branchRight m₀ (M₁.run k (q, reg)).1, (M₁.run k (q, reg)).2) :=
  run_of_embed (branchRight m₀) (fun i : Fin m₁ ↦ ⟨1 + m₀ + i.val, by omega⟩)
    (branchRight_castSucc m₀)
    (fun i ↦ by simp only [branchZero, show 1 + m₀ + i.val ≠ 0 by omega, ↓reduceDIte,
      show ¬ (1 + m₀ + i.val < 1 + m₀) by omega, Nat.add_sub_cancel_left]) hne

theorem terminates_branchZero_zero {m₀ m₁ r : ℕ} {j : Fin r}
    {M₀ : Program m₀ r} {M₁ : Program m₁ r} {reg reg' : Fin r → ℕ}
    (hj : reg j = 0) (h₀ : M₀.Terminates reg reg') : (branchZero j M₀ M₁).Terminates reg reg' := by
  obtain ⟨k, hk, hne⟩ := h₀.exists_minimal
  have h0 : branchZero j M₀ M₁ ⟨0, by omega⟩ =
      .jzdec j (branchLeft m₁ (0 : Fin (m₀ + 1))) (branchRight m₀ (0 : Fin (m₁ + 1))) := by
    simp [branchZero]
  rw [terminates_iff]; refine ⟨k + 1, ?_⟩
  change (branchZero j M₀ M₁).run (k + 1) ((⟨0, by omega⟩ : Fin (1 + m₀ + m₁)).castSucc, reg) = _
  rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_zero _ h0 hj),
    branchZero_left_run M₀ M₁ hne, hk]; simp [branchLeft]

theorem terminates_branchZero_pos {m₀ m₁ r : ℕ} {j : Fin r}
    {M₀ : Program m₀ r} {M₁ : Program m₁ r} {reg reg' : Fin r → ℕ} {d : ℕ}
    (hj : reg j = d + 1) (h₁ : M₁.Terminates (Function.update reg j d) reg') :
    (branchZero j M₀ M₁).Terminates reg reg' := by
  obtain ⟨k, hk, hne⟩ := h₁.exists_minimal
  have h0 : branchZero j M₀ M₁ ⟨0, by omega⟩ =
      .jzdec j (branchLeft m₁ (0 : Fin (m₀ + 1))) (branchRight m₀ (0 : Fin (m₁ + 1))) := by
    simp [branchZero]
  rw [terminates_iff]; refine ⟨k + 1, ?_⟩
  change (branchZero j M₀ M₁).run (k + 1) ((⟨0, by omega⟩ : Fin (1 + m₀ + m₁)).castSucc, reg) = _
  rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_pos _ h0 hj),
    branchZero_right_run M₀ M₁ hne, hk]; simp [branchRight]

theorem terminatesFromAll_branchZero {m₀ m₁ r : ℕ} (j : Fin r)
    {M₀ : Program m₀ r} {M₁ : Program m₁ r}
    (h₀ : TerminatesFromAll M₀) (h₁ : TerminatesFromAll M₁) :
    TerminatesFromAll (branchZero j M₀ M₁) := by
  have hL : ∀ (q : Fin (m₀ + 1)) (reg : Fin r → ℕ),
      ∃ k : ℕ, ((branchZero j M₀ M₁).run k (branchLeft m₁ q, reg)).1 = Fin.last (1 + m₀ + m₁) := by
    intro q reg; obtain ⟨k, hk, hne⟩ := h₀.exists_minimal (q, reg)
    exact ⟨k, by rw [branchZero_left_run M₀ M₁ hne, hk]; simp [branchLeft]⟩
  have hR : ∀ (q : Fin (m₁ + 1)) (reg : Fin r → ℕ),
      ∃ k : ℕ, ((branchZero j M₀ M₁).run k (branchRight m₀ q, reg)).1 = Fin.last (1 + m₀ + m₁) := by
    intro q reg; obtain ⟨k, hk, hne⟩ := h₁.exists_minimal (q, reg)
    exact ⟨k, by rw [branchZero_right_run M₀ M₁ hne, hk]; simp [branchRight]⟩
  rintro ⟨q, reg⟩; refine Fin.lastCases ⟨0, by rw [run_zero]⟩ (fun i ↦ ?_) q
  by_cases hi0 : i.val = 0
  · have hpos : 0 < 1 + m₀ + m₁ := by omega
    rw [show i = ⟨0, hpos⟩ from Fin.ext hi0]
    have hinst : branchZero j M₀ M₁ ⟨0, hpos⟩ =
        .jzdec j (branchLeft m₁ (0 : Fin (m₀ + 1))) (branchRight m₀ (0 : Fin (m₁ + 1))) := by
      simp [branchZero]
    cases hj : reg j with
    | zero =>
      obtain ⟨k, hk⟩ := hL 0 reg
      exact ⟨k + 1, by rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_zero _ hinst hj), hk]⟩
    | succ d =>
      obtain ⟨k, hk⟩ := hR 0 (Function.update reg j d)
      exact ⟨k + 1, by rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_pos _ hinst hj), hk]⟩
  · by_cases hi1 : i.val < 1 + m₀
    · let q₀ : Fin m₀ := ⟨i.val - 1, by omega⟩
      rw [show i.castSucc = branchLeft m₁ q₀.castSucc by
        rw [branchLeft_castSucc]; exact Fin.ext (by simp [q₀]; omega)]
      exact hL q₀.castSucc reg
    · let q₁ : Fin m₁ := ⟨i.val - (1 + m₀), by omega⟩
      rw [show i.castSucc = branchRight m₀ q₁.castSucc by
        rw [branchRight_castSucc]; exact Fin.ext (by simp [q₁]; omega)]
      exact hR q₁.castSucc reg

end Program

open Program

/-! ### Universally terminating compilation of `Nat.Primrec'` -/

private theorem exists_bound_fin {b : ℕ} (s : Fin b → ℕ) : ∃ S : ℕ, ∀ i : Fin b, s i ≤ S := by
  induction b with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨S, hS⟩ := ih fun i ↦ s i.castSucc
    exact ⟨max S (s (Fin.last b)), Fin.lastCases (Nat.le_max_right _ _)
      (fun i ↦ (hS i).trans (Nat.le_max_left _ _))⟩

private def compRegMapG {a b sgi S : ℕ} (i : Fin b) (hsg : sgi ≤ S) :
    Fin (a + sgi + 1) → Fin (a + (b + S) + 1) := fun j ↦
  ⟨if j.val < a then j.val else if j.val = a then a + 1 + i.val else a + 1 + b + (j.val - (a + 1)),
    by have := j.isLt; have := i.isLt; split_ifs <;> omega⟩

private theorem compRegMapG_inj {a b sgi S : ℕ} (i : Fin b) (hsg : sgi ≤ S) :
    Function.Injective (compRegMapG (a := a) i hsg) := fun j₁ j₂ h ↦ by
  have hv := congrArg Fin.val h; dsimp only [compRegMapG] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; have := i.isLt; split_ifs at hv <;> omega

private def compRegMapF {a b sf S : ℕ} (hsf : sf ≤ S) :
    Fin (b + sf + 1) → Fin (a + (b + S) + 1) := fun j ↦
  ⟨if j.val < b then a + 1 + j.val else if j.val = b then a else a + 1 + b + (j.val - (b + 1)),
    by have := j.isLt; split_ifs <;> omega⟩

private theorem compRegMapF_inj {a b sf S : ℕ} (hsf : sf ≤ S) :
    Function.Injective (compRegMapF (a := a) (b := b) hsf) := fun j₁ j₂ h ↦ by
  have hv := congrArg Fin.val h; dsimp only [compRegMapF] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; split_ifs at hv <;> omega

private theorem outputConfig_eq_update {n s : ℕ} (v : List.Vector ℕ n) (y : ℕ) :
    outputConfig s v y = Function.update (inputConfig s v) ⟨n, by omega⟩ y := by
  ext j; by_cases hlt : j.val < n
  · rw [outputConfig_lt v y j hlt,
      Function.update_of_ne (Fin.ne_of_val_ne (j := ⟨n, by omega⟩) (by dsimp; omega)),
      inputConfig_lt v j hlt]
  · by_cases heq : j.val = n
    · rw [show j = ⟨n, by omega⟩ from Fin.ext heq, outputConfig_out, Function.update_self]
    · rw [outputConfig_gt v y j (by omega),
        Function.update_of_ne (Fin.ne_of_val_ne (j :=
          ⟨n, by omega⟩) heq), inputConfig_ge v j (by omega)]

private theorem exists_total_computes_comp {a b : ℕ} {f : List.Vector ℕ b → ℕ}
    {g : Fin b → List.Vector ℕ a → ℕ}
    (hf : ∃ (mf sf : ℕ) (Mf : Program mf (b + sf + 1)), Mf.Computes f ∧ TerminatesFromAll Mf)
    (hg : ∀ i : Fin b,
      ∃ (mg sg : ℕ) (Mg : Program mg (a + sg + 1)), Mg.Computes (g i) ∧ TerminatesFromAll Mg) :
    ∃ (m s : ℕ) (M : Program m (a + s + 1)),
      (M.Computes fun v ↦ f (List.Vector.ofFn fun i ↦ g i v)) ∧ TerminatesFromAll M := by
  classical
  obtain ⟨mf, sf, Mf, hMf, hMf_tot⟩ := hf; choose mg sg Mg hMg using hg
  obtain ⟨Sg, hSg⟩ := exists_bound_fin sg
  let S := max Sg sf; let s := b + S; let R := a + s + 1
  let midCfg (k : ℕ) (v : List.Vector ℕ a) : Fin R → ℕ := fun j ↦
    if h₁ : j.val < a then v.get ⟨j.val, h₁⟩
    else if a + 1 ≤ j.val ∧ j.val < a + 1 + k then
      if h₃ : j.val - (a + 1) < b then g ⟨j.val - (a + 1), h₃⟩ v else 0
    else 0
  have hmid_zero (k : ℕ) (v : List.Vector ℕ a) (j : Fin R) (h1 : a ≤ j.val)
      (h2 : j.val = a ∨ a + 1 + k ≤ j.val) : midCfg k v j = 0 := by
    simp only [midCfg, Nat.not_lt.2 h1, ↓reduceDIte,
      show ¬ (a + 1 ≤ j.val ∧ j.val < a + 1 + k) by omega, ↓reduceIte]
  have hprefix : ∀ k (hk : k ≤ b), ∃ (mk : ℕ) (Mk : Program mk R),
      (∀ v : List.Vector ℕ a, Mk.Terminates (inputConfig s v) (midCfg k v)) ∧
      TerminatesFromAll Mk := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨0, Program.empty R, fun v ↦ ?_, Program.terminatesFromAll_empty R⟩
      rw [show midCfg 0 v = inputConfig s v by
        ext j; by_cases hj : j.val < a
        · simp [midCfg, hj]
        · rw [inputConfig_ge v j (Nat.not_lt.1 hj)]; exact hmid_zero 0 v j (by omega) (by omega)]
      exact Program.terminates_empty R (inputConfig s v)
    | succ k ih =>
      intro hk; obtain ⟨mk, Mk, hMk, hMk_tot⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin b := ⟨k, hk⟩; let hle : sg idx ≤ S := (hSg idx).trans (Nat.le_max_left _ _)
      refine ⟨mk + mg idx, Program.seqTotal Mk ((Mg idx).mapRegs (compRegMapG idx hle)), fun v ↦ ?_,
        Program.terminatesFromAll_seqTotal hMk_tot
          (Program.terminatesFromAll_mapRegs (compRegMapG_inj idx hle) (hMg idx).2)⟩
      have hstep := (hMg idx).1.terminates_mapRegs (compRegMapG_inj idx hle)
        (reg := midCfg k v) (v := v) (fun i ↦ by simp [compRegMapG, midCfg, i.isLt])
        (fun j hj ↦ hmid_zero k v _ (by dsimp only [compRegMapG]; split_ifs <;> omega)
          (by dsimp only [compRegMapG]; split_ifs <;> right <;> simp [idx] <;> omega))
      rw [show Function.update (midCfg k v) (compRegMapG idx hle ⟨a, by omega⟩) (g idx v) =
          midCfg (k + 1) v by
        ext j; rw [show compRegMapG idx hle ⟨a, by omega⟩ = ⟨a + 1 + k, by omega⟩ from
          Fin.ext (by simp [compRegMapG, idx])]
        by_cases hj : j.val = a + 1 + k
        · rw [show j = ⟨a + 1 + k, by omega⟩ from Fin.ext hj]
          simp [midCfg, idx, show ¬ (a + 1 + k < a) by omega, show k < b by omega]
        · rw [Function.update_of_ne (fun h ↦ hj (congrArg Fin.val h))]
          by_cases h1 : j.val < a
          · simp [midCfg, h1]
          · by_cases h2 : a + 1 ≤ j.val ∧ j.val < a + 1 + k
            · simp [midCfg, h1, h2, show a + 1 ≤ j.val ∧ j.val < a + 1 + (k + 1) by omega]
            · simp [midCfg, h1, h2, show ¬ (a + 1 ≤ j.val ∧ j.val < a + 1 + (k + 1)) by omega]]
        at hstep
      exact Program.terminates_seqTotal (hMk v) hstep
  obtain ⟨m1, M1, hM1, hM1_tot⟩ := hprefix b le_rfl
  let hsf : sf ≤ S := Nat.le_max_right _ _
  let ρclr : Fin b → Fin R := fun j ↦ ⟨a + 1 + j.val, by omega⟩
  have hρclr : Function.Injective ρclr := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp only [ρclr] at this; omega)
  refine ⟨m1 + mf + b, s,
    Program.seqTotal (Program.seqTotal M1 (Mf.mapRegs (compRegMapF hsf)))
      ((Program.clearAllTotal b).mapRegs ρclr),
    (Program.computes_iff _ _).2 fun v ↦ ?_,
    Program.terminatesFromAll_seqTotal (Program.terminatesFromAll_seqTotal hM1_tot
      (Program.terminatesFromAll_mapRegs (compRegMapF_inj (a := a) hsf) hMf_tot))
      (Program.terminatesFromAll_mapRegs hρclr (Program.terminatesFromAll_clearAllTotal b))⟩
  let gv : List.Vector ℕ b := List.Vector.ofFn fun i ↦ g i v
  have hphase2 := hMf.terminates_mapRegs (compRegMapF_inj (a := a) hsf) (reg := midCfg b v) (v :=
    gv)
    (fun i ↦ by simp [compRegMapF, i.isLt, midCfg, gv, show ¬ (a + 1 + i.val < a) by omega])
    (fun j hj ↦ hmid_zero b v _ (by dsimp only [compRegMapF]; split_ifs <;> omega)
      (by dsimp only [compRegMapF]; split_ifs <;> omega))
  rw [show compRegMapF (a := a) hsf ⟨b, by omega⟩ = ⟨a, by omega⟩ from
    Fin.ext (by simp [compRegMapF])] at hphase2
  let afterF := Function.update (midCfg b v) ⟨a, by omega⟩ (f gv)
  have hphase3 :
      ((Program.clearAllTotal b).mapRegs ρclr).Terminates afterF (outputConfig s v (f gv)) := by
    refine Program.terminates_mapRegs hρclr (Program.terminates_clearAllTotal b (afterF ∘ ρclr))
      (fun j ↦ outputConfig_gt v (f gv) (ρclr j) (by simp [ρclr]; omega)) (fun j hj ↦ ?_)
    by_cases hlt : j.val < a
    · rw [outputConfig_lt v (f gv) j hlt]
      simp [afterF, Fin.ne_of_val_ne (j := ⟨a, by omega⟩) (show j.val ≠ a by omega), midCfg, hlt]
    · by_cases heq : j.val = a
      · rw [show j = ⟨a, by omega⟩ from Fin.ext heq, outputConfig_out]; simp [afterF]
      · have hge_b : a + 1 + b ≤ j.val := by
          by_contra hltb; exact hj ⟨⟨j.val - (a +
              1), by omega⟩, Fin.ext (by simp only [ρclr]; omega)⟩
        rw [outputConfig_gt v (f gv) j (by omega)]
        simp only [afterF,
          Function.update_of_ne (Fin.ne_of_val_ne (j := ⟨a, by omega⟩) (show j.val ≠ a by omega))]
        exact (hmid_zero b v j (by omega) (Or.inr hge_b)).symm
  exact Program.terminates_seqTotal (Program.terminates_seqTotal (hM1 v) hphase2) hphase3

private def precRegMapF {n sf S : ℕ} (hsf : sf ≤ S) :
    Fin (n + sf + 1) → Fin (n + 1 + (3 + S) + 1) := fun j ↦
  ⟨if j.val < n then j.val + 1 else if j.val = n then n + 1 else n + 5 + (j.val - (n + 1)),
    by have := j.isLt; split_ifs <;> omega⟩

private theorem precRegMapF_inj {n sf S : ℕ} (hsf : sf ≤ S) :
    Function.Injective (precRegMapF (n := n) hsf) := fun j₁ j₂ h ↦ by
  have hv := congrArg Fin.val h; dsimp only [precRegMapF] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; split_ifs at hv <;> omega

private def precRegMapG {n sg S : ℕ} (hsg : sg ≤ S) :
    Fin (n + 2 + sg + 1) → Fin (n + 1 + (3 + S) + 1) := fun j ↦
  ⟨if j.val = 0 then n + 3 else if j.val = 1 then n + 1 else if j.val < n + 2 then j.val - 1
    else if j.val = n + 2 then n + 4 else n + 5 + (j.val - (n + 3)),
    by have := j.isLt; split_ifs <;> omega⟩

private theorem precRegMapG_inj {n sg S : ℕ} (hsg : sg ≤ S) :
    Function.Injective (precRegMapG (n := n) hsg) := fun j₁ j₂ h ↦ by
  have hv := congrArg Fin.val h; dsimp only [precRegMapG] at hv
  apply Fin.ext; have := j₁.isLt; have := j₂.isLt; split_ifs at hv <;> omega

private theorem precRegMapG_not_mem_rem {n sg S : ℕ} (hsg : sg ≤ S) :
    (⟨n + 2, by omega⟩ : Fin (n + 1 + (3 + S) + 1)) ∉ Set.range (precRegMapG (n := n) hsg) := by
  rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj; dsimp only [precRegMapG] at hv
  split_ifs at hv <;> omega

private theorem exists_total_computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : ∃ (mf sf : ℕ) (Mf : Program mf (n + sf + 1)), Mf.Computes f ∧ TerminatesFromAll Mf)
    (hg : ∃ (mg sg : ℕ) (Mg : Program mg (n + 2 + sg + 1)),
      Mg.Computes g ∧ TerminatesFromAll Mg) :
    ∃ (m s : ℕ) (M : Program m (n + 1 + s + 1)),
      (M.Computes fun v : List.Vector ℕ (n + 1) ↦
        v.head.rec (f v.tail) fun y IH ↦ g (y ::ᵥ IH ::ᵥ v.tail)) ∧
      TerminatesFromAll M := by
  obtain ⟨mf, sf, Mf, hMf, hMf_tot⟩ := hf; obtain ⟨mg, sg, Mg, hMg, hMg_tot⟩ := hg
  let S := max sf sg; let s := 3 + S; let R := n + 1 + s + 1
  let r0 : Fin R := ⟨0, by omega⟩; let rIH : Fin R := ⟨n + 1, by omega⟩
  let rRem : Fin R := ⟨n + 2, by omega⟩; let rY : Fin R := ⟨n + 3, by omega⟩
  let rTmp : Fin R := ⟨n + 4, by omega⟩
  let hsf : sf ≤ S := Nat.le_max_left sf sg; let hsg : sg ≤ S := Nat.le_max_right sf sg
  let body := Program.seqTotal (Program.seqTotal (Mg.mapRegs (precRegMapG (n := n) hsg))
    (Program.moveRegTotal rTmp rIH)) (Program.incReg rY)
  let prog := Program.seqTotal (Program.seqTotal (Program.seqTotal
      (Program.copyRegTotal r0 rRem rTmp)
      (Mf.mapRegs (precRegMapF (n := n) hsf)))
      (Program.loopTotal rRem body)) (Program.clearReg rY)
  have hbody_tot : TerminatesFromAll body := Program.terminatesFromAll_seqTotal
    (Program.terminatesFromAll_seqTotal
      (Program.terminatesFromAll_mapRegs (precRegMapG_inj (n := n) hsg) hMg_tot)
      (Program.terminatesFromAll_moveRegTotal (Fin.ne_of_val_ne (by simp [rTmp, rIH]))))
    (Program.terminatesFromAll_incReg rY)
  have hbody_pres : PreservesReg body rRem := Program.preservesReg_seqTotal
    (Program.preservesReg_seqTotal
      (Program.preservesReg_mapRegs_of_not_mem_range (precRegMapG_inj (n := n) hsg) Mg
        (precRegMapG_not_mem_rem (n := n) hsg))
      (Program.preservesReg_moveRegTotal (Fin.ne_of_val_ne (by simp [rTmp, rRem]))
        (Fin.ne_of_val_ne (by simp [rIH, rRem]))))
    (Program.preservesReg_incReg (Fin.ne_of_val_ne (by simp [rY, rRem])))
  have hprog_tot : TerminatesFromAll prog := Program.terminatesFromAll_seqTotal
    (Program.terminatesFromAll_seqTotal (Program.terminatesFromAll_seqTotal
        (Program.terminatesFromAll_copyRegTotal (Fin.ne_of_val_ne (by simp [r0, rRem]))
          (Fin.ne_of_val_ne (by simp [r0, rTmp])) (Fin.ne_of_val_ne (by simp [rRem, rTmp])))
        (Program.terminatesFromAll_mapRegs (precRegMapF_inj (n := n) hsf) hMf_tot))
      (Program.terminatesFromAll_loopTotal hbody_tot hbody_pres))
    (Program.terminatesFromAll_clearReg rY)
  refine ⟨_, s, prog, (Program.computes_iff _ _).2 fun v ↦ ?_, hprog_tot⟩
  let recVal : ℕ → ℕ := fun y ↦ y.rec (f v.tail) fun k ih ↦ g (k ::ᵥ ih ::ᵥ v.tail)
  let st (ih rem y tmp : ℕ) : Fin R → ℕ := fun j ↦
    if h : j.val < n + 1 then v.get ⟨j.val, h⟩ else if j.val = n + 1 then ih
    else if j.val = n + 2 then rem else if j.val = n + 3 then y else if j.val =
        n + 4 then tmp else 0
  have hst_ge (ih rem y tmp : ℕ) (k : Fin R) (hk : n + 5 ≤ k.val) : st ih rem y tmp k = 0 := by
    simp only [st]; split_ifs <;> first | rfl | omega
  have hst_ih (ih ih' rem y tmp : ℕ) :
      Function.update (st ih rem y tmp) rIH ih' = st ih' rem y tmp := by
    ext j; by_cases h : j.val = n + 1
    · rw [show j = rIH from Fin.ext h]; simp [st, rIH]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst_rem (ih rem rem' y tmp : ℕ) :
      Function.update (st ih rem y tmp) rRem rem' = st ih rem' y tmp := by
    ext j; by_cases h : j.val = n + 2
    · rw [show j = rRem from Fin.ext h]; simp [st, rRem]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst_y (ih rem y y' tmp : ℕ) : Function.update (st ih rem y tmp) rY y' =
    st ih rem y' tmp := by
    ext j; by_cases h : j.val = n + 3
    · rw [show j = rY from Fin.ext h]; simp [st, rY]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst_tmp (ih rem y tmp tmp' : ℕ) :
      Function.update (st ih rem y tmp) rTmp tmp' = st ih rem y tmp' := by
    ext j; by_cases h : j.val = n + 4
    · rw [show j = rTmp from Fin.ext h]; simp [st, rTmp]
    · rw [Function.update_of_ne (Fin.ne_of_val_ne h)]; simp [st, h]
  have hst0 : st 0 0 0 0 = inputConfig s v := by
    ext j; by_cases h : j.val < n + 1
    · rw [inputConfig_lt v j h]; simp [st, h]
    · rw [inputConfig_ge v j (Nat.not_lt.1 h)]; simp [st, h]
  have h1 : (Program.copyRegTotal r0 rRem rTmp).Terminates (inputConfig s v) (st 0 v.head 0 0) := by
    rw [← hst0]; have hc := Program.terminates_copyRegTotal (src := r0) (dst := rRem) (tmp := rTmp)
      (Fin.ne_of_val_ne (by simp [r0, rRem])) (Fin.ne_of_val_ne (by simp [r0, rTmp]))
      (Fin.ne_of_val_ne (by simp [rRem, rTmp])) (st 0 0 0 0)
    rwa [show st 0 0 0 0 r0 = v.head by simp [st, r0, List.Vector.get_zero], hst_rem, hst_tmp] at hc
  have h2 : (Mf.mapRegs (precRegMapF (n := n) hsf)).Terminates
      (st 0 v.head 0 0) (st (recVal 0) v.head 0 0) := by
    have hs := hMf.terminates_mapRegs (precRegMapF_inj (n := n) hsf) (reg := st 0 v.head 0 0)
      (v := v.tail)
      (fun i ↦ by
        have hlt : (precRegMapF (n := n) hsf ⟨i.val, by omega⟩).val < n + 1 := by
          dsimp only [precRegMapF]; simp [i.isLt]
        simp only [st, hlt, ↓reduceDIte]
        rw [show (⟨(precRegMapF (n :=
            n) hsf ⟨i.val, by omega⟩).val, hlt⟩ : Fin (n + 1)) = i.succ from
          Fin.ext (by simp [precRegMapF, i.isLt])]; exact (List.Vector.get_tail_succ v i).symm)
      (fun j hj ↦ by
        by_cases hjn : j.val = n
        · simp [precRegMapF, hjn, st]
        · exact hst_ge _ _ _ _ _ (by dsimp only [precRegMapF]; split_ifs <;> omega))
    rwa [show precRegMapF (n := n) hsf ⟨n, by omega⟩ = rIH from
      Fin.ext (by simp [precRegMapF, rIH]), hst_ih] at hs
  let F : ℕ → Fin R → ℕ := fun d ↦ st (recVal (v.head - d)) d (v.head - d) 0
  have h3 : (Program.loopTotal rRem body).Terminates (F v.head) (F 0) :=
    Program.terminates_loopTotal (F := F) (n := v.head) (fun d _ ↦ by simp [F, st, rRem])
      (fun d hd ↦ by
        let y := v.head - (d + 1); have hy_succ : v.head - d = y + 1 := by omega
        change body.Terminates (Function.update (st (recVal y) (d + 1) y 0) rRem d) (F d)
        rw [hst_rem]; let argVec : List.Vector ℕ (n + 2) := y ::ᵥ recVal y ::ᵥ v.tail
        have hG : (Mg.mapRegs (precRegMapG (n := n) hsg)).Terminates (st (recVal y) d y 0)
            (st (recVal y) d y (g argVec)) := by
          have hs := hMg.terminates_mapRegs (precRegMapG_inj (n := n) hsg)
            (reg := st (recVal y) d y 0) (v := argVec)
            (fun i ↦ by
              by_cases h0 : i.val = 0
              · rw [show i = 0 from Fin.ext h0]; simp [precRegMapG, st, argVec]
              · by_cases h1 : i.val = 1
                · rw [show i = Fin.succ (0 : Fin (n + 1)) from Fin.ext h1]
                  simp [precRegMapG, st, argVec]; rfl
                · have hk : i.val - 2 < n := by omega
                  have hlt : (precRegMapG (n := n) hsg ⟨i.val, by omega⟩).val < n + 1 := by
                    dsimp only [precRegMapG]; simp [h0, h1, i.isLt]; omega
                  simp only [st, hlt, ↓reduceDIte]
                  rw [show (⟨(precRegMapG (n := n) hsg ⟨i.val, by omega⟩).val, hlt⟩ : Fin (n + 1)) =
                      Fin.succ ⟨i.val - 2, hk⟩ from
                        Fin.ext (by simp [precRegMapG, h0, h1, i.isLt]; omega),
                    show argVec.get i = argVec.get (Fin.succ (Fin.succ ⟨i.val - 2, hk⟩)) from
                      congrArg argVec.get (Fin.ext (by simp; omega))]
                  simp only [argVec, List.Vector.get_cons_succ]
                  exact (List.Vector.get_tail_succ v ⟨i.val - 2, hk⟩).symm)
            (fun j hj ↦ by
              by_cases hj2 : j.val = n + 2
              · simp [precRegMapG, hj2, st, show n + 2 ≠ 1 by omega]
              · exact hst_ge _ _ _ _ _ (by dsimp only [precRegMapG]; split_ifs <;> omega))
          rwa [show precRegMapG (n := n) hsg ⟨n + 2, by omega⟩ = rTmp from
            Fin.ext (by simp [precRegMapG, rTmp, show n + 2 ≠ 1 by omega]), hst_tmp] at hs
        have hMove : (Program.moveRegTotal rTmp rIH).Terminates
            (st (recVal y) d y (g argVec)) (st (recVal (y + 1)) d y 0) := by
          have hm := Program.terminates_moveRegTotal (src := rTmp) (dst := rIH)
            (Fin.ne_of_val_ne (by simp [rTmp, rIH])) (st (recVal y) d y (g argVec))
          rwa [show st (recVal y) d y (g argVec) rTmp = g argVec by simp [st, rTmp],
            hst_ih, hst_tmp] at hm
        have hInc : (Program.incReg rY).Terminates (st (recVal (y + 1)) d y 0) (F d) := by
          have hi := Program.terminates_incReg rY (st (recVal (y + 1)) d y 0)
          rwa [show st (recVal (y + 1)) d y 0 rY = y by simp [st, rY], hst_y,
            show st (recVal (y + 1)) d (y + 1) 0 = F d by simp [F, hy_succ]] at hi
        exact Program.terminates_seqTotal (Program.terminates_seqTotal hG hMove) hInc)
  have h4 : (Program.clearReg rY).Terminates (F 0) (outputConfig s v (recVal v.head)) := by
    have hc := Program.terminates_clearReg rY (F 0)
    rwa [show Function.update (F 0) rY 0 = outputConfig s v (recVal v.head) by
      simp only [F, Nat.sub_zero]; rw [hst_y, outputConfig_eq_update, ← hst0, hst_ih]] at hc
  rw [show F v.head = st (recVal 0) v.head 0 0 by simp [F]] at h3
  exact Program.terminates_seqTotal
    (Program.terminates_seqTotal (Program.terminates_seqTotal h1 h2) h3) h4

/-- **Universally terminating primitive recursive compilation**: every `Nat.Primrec'` function
`f : List.Vector ℕ n → ℕ` is computed by a deterministic register machine that terminates from
every configuration. -/
theorem exists_total_computes_of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : Nat.Primrec' f) :
    ∃ (m s : ℕ) (M : Program m (n + s + 1)), M.Computes f ∧ TerminatesFromAll M := by
  induction hf with
  | zero =>
    refine ⟨0, 0, Program.empty 1, (Program.computes_iff _ _).2 fun v ↦ ?_,
      Program.terminatesFromAll_empty 1⟩
    rw [show outputConfig 0 v 0 = inputConfig 0 v by
      ext j; fin_cases j; rw [outputConfig_out, inputConfig_ge v _ le_rfl]]
    exact Program.terminates_empty 1 (inputConfig 0 v)
  | succ =>
    refine ⟨8, 1, Program.seqTotal (Program.copyRegTotal 0 1 2) (Program.incReg 1),
      (Program.computes_iff _ _).2 fun v ↦ ?_,
      Program.terminatesFromAll_seqTotal
        (Program.terminatesFromAll_copyRegTotal (by decide) (by decide) (by decide))
        (Program.terminatesFromAll_incReg 1)⟩
    let c := Function.update (Function.update (inputConfig 1 v) 1 (inputConfig 1 v 0)) 2 0
    have h1 := Program.terminates_copyRegTotal (r := 3) (src := 0) (dst := 1) (tmp := 2)
      (by decide) (by decide) (by decide) (inputConfig 1 v)
    have h2 := Program.terminates_incReg (r := 3) 1 c
    rw [show Function.update c 1 (c 1 + 1) = outputConfig 1 v (v.head + 1) by
      ext j; fin_cases j
      · have h0 : (⟨0, by omega⟩ : Fin (1 + 1 + 1)).val < 1 := by decide
        change Function.update c 1 (c 1 + 1) (0 : Fin (1 + 1 + 1)) =
          outputConfig 1 v (v.head + 1) ⟨0, by omega⟩
        rw [outputConfig_lt v _ ⟨0, by omega⟩ h0]
        simp only [c, Function.update_of_ne (by decide : (0 : Fin (1 + 1 + 1)) ≠ 1),
          Function.update_of_ne (by decide : (0 : Fin (1 + 1 + 1)) ≠ 2)]
        exact inputConfig_lt v ⟨0, by omega⟩ h0
      · have h0 : (0 : Fin (1 + 1 + 1)).val < 1 := by decide
        change Function.update c 1 (c 1 + 1) (1 : Fin (1 + 1 + 1)) =
          outputConfig 1 v (v.head + 1) ⟨1, by omega⟩
        rw [outputConfig_out]; dsimp only [c]
        rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin (1 + 1 + 1)) ≠ 2),
          Function.update_self, inputConfig_lt v (0 : Fin (1 + 1 + 1)) h0]
        exact congrArg (· + 1) (List.Vector.get_zero v)
      · have h2lt : 1 < (⟨2, by omega⟩ : Fin (1 + 1 + 1)).val := by decide
        change Function.update c 1 (c 1 + 1) (2 : Fin (1 + 1 + 1)) =
          outputConfig 1 v (v.head + 1) ⟨2, by omega⟩
        rw [outputConfig_gt v _ ⟨2, by omega⟩ h2lt]
        simp only [c, Function.update_of_ne (by decide : (2 : Fin (1 + 1 + 1)) ≠ 1),
          Function.update_self]] at h2
    exact Program.terminates_seqTotal h1 h2
  | @get n i =>
    let rSrc : Fin (n + 1 + 1) := ⟨i.val, by omega⟩; let rOut : Fin (n + 1 + 1) := ⟨n, by omega⟩
    let rTmp : Fin (n + 1 + 1) := ⟨n + 1, by omega⟩
    have h1 : rSrc ≠ rOut := Fin.ne_of_val_ne (by simp [rSrc, rOut]; omega)
    have h2 : rSrc ≠ rTmp := Fin.ne_of_val_ne (by simp [rSrc, rTmp]; omega)
    have h3 : rOut ≠ rTmp := Fin.ne_of_val_ne (by simp [rOut, rTmp])
    refine ⟨7, 1, Program.copyRegTotal rSrc rOut rTmp, (Program.computes_iff _ _).2 fun v ↦ ?_,
      Program.terminatesFromAll_copyRegTotal h1 h2 h3⟩
    have hcopy := Program.terminates_copyRegTotal (src := rSrc) (dst := rOut) (tmp := rTmp)
      h1 h2 h3 (inputConfig 1 v)
    rwa [show Function.update (Function.update (inputConfig 1 v) rOut (inputConfig 1 v rSrc))
        rTmp 0 = outputConfig 1 v (v.get i) by
      ext j; by_cases hjT : j = rTmp
      · subst hjT; simp [outputConfig_gt v (v.get i) rTmp (by simp [rTmp])]
      · by_cases hjO : j = rOut
        · subst hjO; rw [Function.update_of_ne hjT, Function.update_self, outputConfig_out,
            inputConfig_lt v rSrc (by simp [rSrc, i.isLt])]
        · rw [Function.update_of_ne hjT, Function.update_of_ne hjO, outputConfig_eq_update,
            Function.update_of_ne hjO]] at hcopy
  | comp _ _ _ ihf ihg => exact exists_total_computes_comp ihf ihg
  | prec _ _ ihf ihg => exact exists_total_computes_prec ihf ihg

/-! ### Total search loop and `ComputablePred` realization -/

section
open Program

private def clearTail (S : ℕ) : Program (S + 1) (2 + S + 1) :=
  (clearAllTotal (S + 1)).mapRegs fun j : Fin (S + 1) ↦ ⟨2 + j.val, by omega⟩

private theorem clearTail_inj (S : ℕ) :
    Function.Injective (fun j : Fin (S + 1) ↦ (⟨2 + j.val, by omega⟩ : Fin (2 + S + 1))) :=
  fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

private theorem terminates_clearTail (S : ℕ) (reg : Fin (2 + S + 1) → ℕ) :
    (clearTail S).Terminates reg
      (inputConfig S (reg ⟨0, by omega⟩ ::ᵥ reg ⟨1, by omega⟩ ::ᵥ List.Vector.nil)) := by
  refine terminates_mapRegs (clearTail_inj S) (terminates_clearAllTotal (S + 1) _)
    (fun j ↦ inputConfig_ge _ ⟨2 + j.val, by omega⟩ (by simp)) (fun j hj ↦ ?_)
  by_cases hj0 : j.val = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, inputConfig_lt _ _ (by simp)]; rfl
  · by_cases hj1 : j.val = 1
    · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, inputConfig_lt _ _ (by simp)]; rfl
    · exact (hj ⟨⟨j.val - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩).elim

private def searchNonzero {mb S : ℕ} (B : Program mb (2 + S + 1)) :
    Program (mb + 2) (2 + S + 1) :=
  Fin.addCases (fun i ↦ (B i).mapStates (embedLeft 2)) fun j : Fin 2 ↦
    match j with
    | ⟨0, _⟩ => .jzdec ⟨2, by omega⟩ ⟨mb + 1, by omega⟩ (Fin.last (mb + 2))
    | ⟨1, _⟩ => .inc ⟨1, by omega⟩ 0

private theorem searchNonzero_q0 {mb S : ℕ} (B : Program mb (2 + S + 1)) :
    searchNonzero B (Fin.natAdd mb ⟨0, by omega⟩) =
      .jzdec ⟨2, by omega⟩ ⟨mb + 1, by omega⟩ (Fin.last (mb + 2)) := by
  rw [searchNonzero, Fin.addCases_right]

private theorem searchNonzero_q1 {mb S : ℕ} (B : Program mb (2 + S + 1)) :
    searchNonzero B (Fin.natAdd mb ⟨1, by omega⟩) = .inc ⟨1, by omega⟩ 0 := by
  rw [searchNonzero, Fin.addCases_right]

private theorem run_searchNonzero_body {mb S : ℕ} {B : Program mb (2 + S + 1)}
    {k : ℕ} {q : Fin (mb + 1)} {reg : Fin (2 + S + 1) → ℕ}
    (hne : ∀ t < k, (B.run t (q, reg)).1 ≠ Fin.last mb) :
    (searchNonzero B).run k (embedLeft 2 q, reg) =
      (embedLeft 2 (B.run k (q, reg)).1, (B.run k (q, reg)).2) :=
  run_of_embed (embedLeft 2) (Fin.castAdd 2) (embedLeft_castSucc 2)
    (fun i ↦ by simp [searchNonzero]) hne

private theorem searchNonzero_from_zero {mb S : ℕ} {f : ℕ → ℕ → ℕ} {B : Program mb (2 + S + 1)}
    (hB : ∀ reg : Fin (2 + S + 1) → ℕ, B.Terminates reg (outputConfig S
      (reg ⟨0, by omega⟩ ::ᵥ reg ⟨1, by omega⟩ ::ᵥ List.Vector.nil)
      (f (reg ⟨0, by omega⟩) (reg ⟨1, by omega⟩))))
    (hfin : ∀ n : ℕ, ∃ w₀ : ℕ, ∀ w ≥ w₀, f n w ≠ 0) (reg : Fin (2 + S + 1) → ℕ) :
    ∃ (reg' : Fin (2 + S + 1) → ℕ) (w : ℕ), (searchNonzero B).Terminates reg reg' ∧
      reg' ⟨2, by omega⟩ + 1 = f (reg ⟨0, by omega⟩) w ∧ f (reg ⟨0, by omega⟩) w ≠ 0 := by
  obtain ⟨w₀, hw₀⟩ := hfin (reg ⟨0, by omega⟩)
  have hhalts : ∀ (r : Fin (2 + S + 1) → ℕ) {e : ℕ},
      f (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) = e + 1 →
      ∃ reg' : Fin (2 + S + 1) → ℕ, (searchNonzero B).Terminates r reg' ∧
        reg' ⟨2, by omega⟩ + 1 = f (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) := by
    intro r e hfe; let v := r ⟨0, by omega⟩ ::ᵥ r ⟨1, by omega⟩ ::ᵥ List.Vector.nil
    let out := outputConfig S v (e + 1)
    have hBr : B.Terminates r out := by have h := hB r; rwa [hfe] at h
    obtain ⟨k, hk, hne⟩ := hBr.exists_minimal
    have hL := run_searchNonzero_body (B := B) hne; rw [embedLeft_zero, hk, embedLeft_last] at hL
    have hs0 := step_castSucc_jzdec_pos (searchNonzero B) (searchNonzero_q0 B)
      (outputConfig_out v (e + 1))
    refine ⟨Function.update out ⟨2, by omega⟩ e, (terminates_iff _ _ _).2 ⟨k + 1, ?_⟩, ?_⟩
    · rw [run_add, hL, show (Fin.natAdd mb (0 : Fin 3), out) =
          ((Fin.natAdd mb ⟨0, by omega⟩).castSucc, out) from Prod.ext (Fin.ext rfl) rfl,
        run_succ, stepOrStay_of_step hs0, run_zero]
    · rw [Function.update_self, hfe]
  have haux : ∀ (d : ℕ) (r : Fin (2 + S + 1) → ℕ),
      r ⟨0, by omega⟩ = reg ⟨0, by omega⟩ → w₀ - r ⟨1, by omega⟩ ≤ d →
      ∃ (reg' : Fin (2 + S + 1) → ℕ) (w : ℕ), (searchNonzero B).Terminates r reg' ∧
        reg' ⟨2, by omega⟩ + 1 = f (reg ⟨0, by omega⟩) w ∧ f (reg ⟨0, by omega⟩) w ≠ 0 := by
    intro d; induction d with
    | zero =>
      intro r hr0 hd
      have hne : f (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) ≠ 0 := by rw [hr0]; exact hw₀ _ (by omega)
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hne; obtain ⟨reg', ht, h2⟩ := hhalts r he
      exact ⟨reg', r ⟨1, by omega⟩, ht, by rwa [hr0] at h2, by rwa [hr0] at hne⟩
    | succ d ih =>
      intro r hr0 hd; by_cases hne : f (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) ≠ 0
      · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hne; obtain ⟨reg', ht, h2⟩ := hhalts r he
        exact ⟨reg', r ⟨1, by omega⟩, ht, by rwa [hr0] at h2, by rwa [hr0] at hne⟩
      · have hf0 : f (r ⟨0, by omega⟩) (r ⟨1, by omega⟩) = 0 := not_not.1 hne
        have hwlt : r ⟨1, by omega⟩ < w₀ := by
          by_contra hge; exact hw₀ _ (Nat.not_lt.1 hge) (by rwa [← hr0])
        let v := r ⟨0, by omega⟩ ::ᵥ r ⟨1, by omega⟩ ::ᵥ List.Vector.nil
        let out := outputConfig S v 0
        have hBr : B.Terminates r out := by have h := hB r; rwa [hf0] at h
        obtain ⟨k, hk, hneB⟩ := hBr.exists_minimal
        have hL := run_searchNonzero_body (B := B) hneB
        rw [embedLeft_zero, hk, embedLeft_last] at hL
        have hs0 := step_castSucc_jzdec_zero (searchNonzero B) (searchNonzero_q0 B)
          (outputConfig_out v 0)
        have hs1 := step_castSucc_inc (searchNonzero B) (searchNonzero_q1 B) out
        let rNext := Function.update out ⟨1, by omega⟩ (out ⟨1, by omega⟩ + 1)
        have hout0 : out ⟨0, by omega⟩ = r ⟨0, by omega⟩ := by
          dsimp only [out]; rw [outputConfig_lt v 0 ⟨0, by omega⟩ (by simp)]; rfl
        have hout1 : out ⟨1, by omega⟩ = r ⟨1, by omega⟩ := by
          dsimp only [out]; rw [outputConfig_lt v 0 ⟨1, by omega⟩ (by simp)]; rfl
        have hrNext0 : rNext ⟨0, by omega⟩ = reg ⟨0, by omega⟩ := by
          dsimp only [rNext]; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp)), hout0, hr0]
        have hrNext1 : rNext ⟨1, by omega⟩ = r ⟨1, by omega⟩ + 1 := by simp [rNext, hout1]
        obtain ⟨reg', w, ht', h2, hfw⟩ := ih rNext hrNext0 (by omega)
        obtain ⟨k', hk'⟩ := (terminates_iff _ _ _).1 ht'
        have hstep0 : (searchNonzero B).run 1 ((Fin.natAdd mb ⟨0, by omega⟩).castSucc, out) =
            (⟨mb + 1, by omega⟩, out) := by rw [run_succ, stepOrStay_of_step hs0, run_zero]
        have hstep1 : (searchNonzero B).run 1 ((Fin.natAdd mb ⟨1, by omega⟩).castSucc, out) =
            (0, rNext) := by rw [run_succ, stepOrStay_of_step hs1, run_zero]
        refine ⟨reg', w, (terminates_iff _ _ _).2 ⟨k + 1 + 1 + k', ?_⟩, h2, hfw⟩
        rw [run_add (k₁ := k + 1 + 1), run_add (k₁ := k + 1), run_add (k₁ := k), hL,
          show (Fin.natAdd mb (0 : Fin 3), out) =
            ((Fin.natAdd mb ⟨0, by omega⟩).castSucc, out) from Prod.ext (Fin.ext rfl) rfl,
          hstep0, show (⟨mb + 1, by omega⟩, out) =
            ((Fin.natAdd mb ⟨1, by omega⟩).castSucc, out) from Prod.ext (Fin.ext rfl) rfl,
          hstep1, hk']
  exact haux (w₀ - reg ⟨1, by omega⟩) reg rfl le_rfl

private theorem terminatesFromAll_searchNonzero {mb S : ℕ} {f : ℕ → ℕ → ℕ}
    {B : Program mb (2 + S + 1)} (hB_tot : TerminatesFromAll B)
    (hB : ∀ reg : Fin (2 + S + 1) → ℕ, B.Terminates reg (outputConfig S
      (reg ⟨0, by omega⟩ ::ᵥ reg ⟨1, by omega⟩ ::ᵥ List.Vector.nil)
      (f (reg ⟨0, by omega⟩) (reg ⟨1, by omega⟩))))
    (hfin : ∀ n : ℕ, ∃ w₀ : ℕ, ∀ w ≥ w₀, f n w ≠ 0) : TerminatesFromAll (searchNonzero B) := by
  have hzero : ∀ reg : Fin (2 + S + 1) → ℕ,
      ∃ k : ℕ, ((searchNonzero B).run k (0, reg)).1 = Fin.last (mb + 2) := fun reg ↦ by
    obtain ⟨_, _, ht, _, _⟩ := searchNonzero_from_zero hB hfin reg
    obtain ⟨k, hk⟩ := (terminates_iff _ _ _).1 ht; exact ⟨k, congrArg Prod.fst hk⟩
  have hq1 : ∀ reg : Fin (2 + S + 1) → ℕ,
      ∃ k : ℕ, ((searchNonzero B).run k (⟨mb + 1, by omega⟩, reg)).1 = Fin.last (mb + 2) := by
    intro reg; have hs1 := step_castSucc_inc (searchNonzero B) (searchNonzero_q1 B) reg
    obtain ⟨k, hk⟩ := hzero (Function.update reg ⟨1, by omega⟩ (reg ⟨1, by omega⟩ + 1))
    exact ⟨k + 1, by
      rw [show (⟨mb + 1, by omega⟩ : Fin (mb + 2 + 1)) = (Fin.natAdd mb ⟨1, by omega⟩).castSucc
        from Fin.ext rfl, run_succ, stepOrStay_of_step hs1, hk]⟩
  have hq0 : ∀ reg : Fin (2 + S + 1) → ℕ,
      ∃ k : ℕ, ((searchNonzero B).run k (⟨mb, by omega⟩, reg)).1 = Fin.last (mb + 2) := by
    intro reg; cases hj : reg ⟨2, by omega⟩ with
    | zero =>
      have hs0 := step_castSucc_jzdec_zero (searchNonzero B) (searchNonzero_q0 B) hj
      obtain ⟨k, hk⟩ := hq1 reg
      exact ⟨k + 1, by
        rw [show (⟨mb, by omega⟩ : Fin (mb + 2 + 1)) = (Fin.natAdd mb ⟨0, by omega⟩).castSucc from
          Fin.ext rfl, run_succ, stepOrStay_of_step hs0, hk]⟩
    | succ d =>
      have hs0 := step_castSucc_jzdec_pos (searchNonzero B) (searchNonzero_q0 B) hj
      exact ⟨1, by
        rw [show (⟨mb, by omega⟩ : Fin (mb + 2 + 1)) = (Fin.natAdd mb ⟨0, by omega⟩).castSucc from
          Fin.ext rfl, run_succ, stepOrStay_of_step hs0, run_zero]⟩
  rintro ⟨q, reg⟩; by_cases hlt : q.val < mb
  · let qB : Fin (mb + 1) := ⟨q.val, by omega⟩; obtain ⟨k₁, hk₁, hne₁⟩ :=
    hB_tot.exists_minimal (qB, reg)
    have hL := run_searchNonzero_body (B := B) hne₁
    rw [show embedLeft 2 qB = q from Fin.ext rfl, hk₁] at hL
    obtain ⟨k₂, hk₂⟩ := hq0 (B.run k₁ (qB, reg)).2
    exact ⟨k₁ + k₂, by
      rw [run_add, hL, show embedLeft 2 (Fin.last mb) = ⟨mb, by omega⟩ from Fin.ext (by simp), hk₂]⟩
  · by_cases h0 : q.val = mb
    · rw [show q = ⟨mb, by omega⟩ from Fin.ext h0]; exact hq0 reg
    · by_cases h1 : q.val = mb + 1
      · rw [show q = ⟨mb + 1, by omega⟩ from Fin.ext h1]; exact hq1 reg
      · exact ⟨0, by rw [run_zero]; exact Fin.ext (by simp; omega)⟩

end

end PaperLib.RegisterMachine

namespace PaperLib

open _root_.RegisterMachine _root_.RegisterMachine.Program
  PaperLib.RegisterMachine PaperLib.RegisterMachine.Program in
/-- **Universally terminating register-machine characterization of computable predicates**:
every computable predicate `P : ℕ → Prop` is accepted at zero by a deterministic register machine
`M : RegisterMachine.Program m (r + 1)` that terminates from every configuration (and hence has a
computable full halting set `M.HaltsAtZero`). -/
theorem ComputablePred.exists_total_registerMachine {P : ℕ → Prop} (hP : ComputablePred P) :
    ∃ (m r : ℕ) (M : RegisterMachine.Program m (r + 1)),
      TerminatesFromAll M ∧
      ComputablePred M.HaltsAtZero ∧
      ∀ n : ℕ, P n ↔ M.HaltsAtZero (0, Fin.cons n (fun _ ↦ 0)) := by
  obtain ⟨g, hg, hPg⟩ := ComputablePred.computable_iff.1 hP
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hg
  have heval_eq : ∀ n : ℕ, c.eval n = Part.some (Encodable.encode (g n)) := fun n ↦ by
    have h := congrFun hc n; simpa [Encodable.encodek] using h
  let evalCW : ℕ → ℕ → Option ℕ := fun n w ↦ Nat.Partrec.Code.evaln w c n
  have hevalCW_prim : Primrec₂ evalCW :=
    Nat.Partrec.Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst)
  let fEval : ℕ → ℕ → ℕ := fun n w ↦
    if (evalCW n w).isSome then if evalCW n w = some (Encodable.encode true) then 1 else 2 else 0
  have hfEval_prim : Nat.Primrec' (fun v : List.Vector ℕ 2 ↦ fEval v.head v.tail.head) :=
    Nat.Primrec'.prim_iff₂.2
      (Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp hevalCW_prim) (Primrec.const true))
        (Primrec.ite (Primrec.eq.comp hevalCW_prim (Primrec.const (some (Encodable.encode true))))
          (Primrec.const 1) (Primrec.const 2)) (Primrec.const 0))
  obtain ⟨mf, sf, Mf, hMf, hMf_tot⟩ := exists_total_computes_of_primrec' hfEval_prim
  let R := 2 + sf + 1
  let B : Program ((sf + 1) + mf) R := seqTotal (clearTail sf) Mf
  let finalBranch : Program (1 + R + 1) R :=
    branchZero ⟨2, by omega⟩ (clearAllTotal R) (incReg ⟨0, by omega⟩)
  let M : Program (((sf + 1) + mf + 2) + (1 + R + 1)) R := seqTotal (searchNonzero B) finalBranch
  have hB_term : ∀ reg : Fin R → ℕ, B.Terminates reg (outputConfig sf
      (reg ⟨0, by omega⟩ ::ᵥ reg ⟨1, by omega⟩ ::ᵥ List.Vector.nil)
      (fEval (reg ⟨0, by omega⟩) (reg ⟨1, by omega⟩))) := fun reg ↦
    terminates_seqTotal (terminates_clearTail sf reg)
      ((Program.computes_iff _ _).1 hMf (reg ⟨0, by omega⟩ ::ᵥ reg ⟨1, by omega⟩ ::ᵥ .nil))
  have hfin : ∀ n : ℕ, ∃ w₀ : ℕ, ∀ w ≥ w₀, fEval n w ≠ 0 := fun n ↦ by
    have hmem : Encodable.encode (g n) ∈ c.eval n := by rw [heval_eq n]; exact Part.mem_some _
    obtain ⟨w₀, hw₀⟩ := Nat.Partrec.Code.evaln_complete.1 hmem
    refine ⟨w₀, fun w hw ↦ ?_⟩
    have hmw : evalCW n w = some (Encodable.encode (g n)) := Nat.Partrec.Code.evaln_mono hw hw₀
    dsimp only [fEval]; rw [hmw]; simp only [Option.isSome_some, ↓reduceIte]; split_ifs <;> decide
  have hM_tot : TerminatesFromAll M :=
    terminatesFromAll_seqTotal (terminatesFromAll_searchNonzero (terminatesFromAll_seqTotal
      (terminatesFromAll_mapRegs (clearTail_inj sf) (terminatesFromAll_clearAllTotal (sf + 1)))
      hMf_tot) hB_term hfin)
      (terminatesFromAll_branchZero ⟨2, by omega⟩ (terminatesFromAll_clearAllTotal R)
        (terminatesFromAll_incReg ⟨0, by omega⟩))
  refine ⟨_, 2 + sf, M, hM_tot, hM_tot.computablePred_haltsAtZero, fun n ↦ ?_⟩
  let reg₀ : Fin R → ℕ := Fin.cons n (fun _ : Fin (2 + sf) ↦ 0)
  obtain ⟨reg₁, w, h1, hreg₁2, hfw⟩ := searchNonzero_from_zero hB_term hfin reg₀
  have hreg₀0 : reg₀ ⟨0, by omega⟩ = n := rfl; rw [hreg₀0] at hreg₁2 hfw
  have heval_some : evalCW n w = some (Encodable.encode (g n)) := by
    cases h : evalCW n w with
    | none => simp [fEval, h] at hfw
    | some y =>
      have hy : y ∈ c.eval n := Nat.Partrec.Code.evaln_sound h
      rw [heval_eq n, Part.mem_some_iff] at hy; rw [hy]
  have hP_iff : P n ↔ g n = true := by rw [hPg]
  constructor
  · intro hn
    have hf1 : fEval n w = 1 := by simp [fEval, heval_some, hP_iff.1 hn]
    have h2 := terminates_branchZero_zero (M₁ := incReg ⟨0, by omega⟩)
      (by omega : reg₁ ⟨2, by omega⟩ = 0) (terminates_clearAllTotal R reg₁)
    exact (haltsAtZero_iff _ _).2 ((terminates_iff _ _ _).1 (terminates_seqTotal h1 h2))
  · intro hhalt; by_contra hn
    have hgf : g n = false := Bool.eq_false_iff.2 (fun h ↦ hn (hP_iff.2 h))
    have hf2 : fEval n w = 2 := by simp [fEval, heval_some, hgf]
    let reg₁' := Function.update reg₁ ⟨2, by omega⟩ 0
    let reg₂ := Function.update reg₁' ⟨0, by omega⟩ (reg₁' ⟨0, by omega⟩ + 1)
    have h2 : finalBranch.Terminates reg₁ reg₂ :=
      terminates_branchZero_pos (by omega : reg₁ ⟨2, by omega⟩ = 0 + 1)
        (terminates_incReg ⟨0, by omega⟩ reg₁')
    obtain ⟨k, hk⟩ := (terminates_iff _ _ _).1 (terminates_seqTotal h1 h2)
    rw [haltsAtZero_iff_of_run hk, haltsAtZero_last_iff] at hhalt
    have hcontra := congrFun hhalt ⟨0, by omega⟩; simp [reg₂] at hcontra

/-! ### Concrete universally terminating witness -/

end PaperLib

namespace PaperLib.RegisterMachine
open _root_.RegisterMachine _root_.RegisterMachine.Program Program

/-- Explicit 2-state, 1-register universally terminating machine accepting `{0}`. -/
def isZeroProg : Program 2 1 := ![.jzdec 0 (Fin.last 2) 1, .inc 0 (Fin.last 2)]

theorem isZeroProg_terminatesFromAll : TerminatesFromAll isZeroProg := by
  rintro ⟨q, reg⟩; refine Fin.lastCases ⟨0, by rw [run_zero]⟩ (fun i ↦ ?_) q
  fin_cases i
  · cases h0 : reg 0 with
    | zero =>
      refine ⟨1, ?_⟩; change (isZeroProg.run 1 ((0 : Fin 2).castSucc, reg)).1 = Fin.last 2
      rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_zero isZeroProg (i := 0) rfl h0),
        run_zero]
    | succ d =>
      refine ⟨2, ?_⟩; change (isZeroProg.run 2 ((0 : Fin 2).castSucc, reg)).1 = Fin.last 2
      rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_pos isZeroProg (i := 0) rfl h0)]
      change (isZeroProg.run 1 ((1 : Fin 2).castSucc, _)).1 = Fin.last 2
      rw [run_succ, stepOrStay_of_step (step_castSucc_inc isZeroProg (i := 1) rfl _), run_zero]
  · refine ⟨1, ?_⟩; change (isZeroProg.run 1 ((1 : Fin 2).castSucc, reg)).1 = Fin.last 2
    rw [run_succ, stepOrStay_of_step (step_castSucc_inc isZeroProg (i := 1) rfl reg), run_zero]

theorem isZeroProg_haltsAtZero_iff (n : ℕ) : isZeroProg.HaltsAtZero (0, ![n]) ↔ n = 0 := by
  cases n with
  | zero =>
    simp only [iff_true]; rw [haltsAtZero_iff]; refine ⟨1, ?_⟩
    change isZeroProg.run 1 ((0 : Fin 2).castSucc, ![0]) = _
    rw [run_succ, stepOrStay_of_step (step_castSucc_jzdec_zero isZeroProg (i := 0) rfl rfl),
      run_zero]; exact Prod.ext rfl (funext fun j ↦ by fin_cases j; rfl)
  | succ d =>
    have hs1 := step_castSucc_jzdec_pos isZeroProg (i := 0) rfl (reg := ![d + 1]) rfl
    have hs2 := step_castSucc_inc isZeroProg (i := 1) rfl (Function.update (![d + 1]) 0 d)
    have hrun : isZeroProg.run 2 (0, ![d + 1]) =
        (Fin.last 2, Function.update (Function.update (![d + 1]) 0 d) 0
          (Function.update (![d + 1]) 0 d 0 + 1)) := by
      change isZeroProg.run 2 ((0 : Fin 2).castSucc, ![d + 1]) = _
      rw [run_succ, stepOrStay_of_step hs1]
      change isZeroProg.run 1 ((1 : Fin 2).castSucc, _) = _
      rw [run_succ, stepOrStay_of_step hs2, run_zero]
    rw [haltsAtZero_iff_of_run hrun, haltsAtZero_last_iff]
    exact ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0, fun h ↦ by omega⟩

/-- Positive non-vacuity witness: `isZeroProg` accepts `0`. -/
theorem isZeroProg_haltsAtZero_zero : isZeroProg.HaltsAtZero (0, ![0]) :=
  (isZeroProg_haltsAtZero_iff 0).2 rfl

/-- Negative non-vacuity witness: `isZeroProg` rejects `1` while still terminating. -/
theorem isZeroProg_not_haltsAtZero_one : ¬ isZeroProg.HaltsAtZero (0, ![1]) := by
  simp [isZeroProg_haltsAtZero_iff]

end PaperLib.RegisterMachine
