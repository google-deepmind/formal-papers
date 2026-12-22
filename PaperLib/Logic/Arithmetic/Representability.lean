/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Computability.RE
public import PaperLib.Logic.Arithmetic.CodeEvaluation
public import PaperLib.Logic.Arithmetic.CodingPrimrec

import Mathlib.Tactic.Linarith

/-!
# Arithmetical Representability of Recursive and Recursively Enumerable Relations

This module proves Kleene normal form and positive `Σ₁`-representability of recursively enumerable
predicates on `ℕ` and `ℕ × ℕ` in arbitrary extensions `T ⊇ robinsonQ`, Rosser strong numeralwise
`Σ₁`-representability of computable predicates in `T ⊇ robinsonQ`, and functional representability
of computable functions `f : ℕ → ℕ` in `T ⊇ robinsonQ`.

## Main definitions

- `PaperLib.Logic.Arithmetic.RepresentsPred`, `PaperLib.Logic.Arithmetic.RepresentsPred2`:
  strong numeralwise representability of unary and binary predicates in `T`.
- `PaperLib.Logic.Arithmetic.FuncRepresents`: functional representability of `f : ℕ → ℕ` in `T`.

## Main results

- `PaperLib.Logic.Arithmetic.rePred_delta0_matrix`,
  `PaperLib.Logic.Arithmetic.rePred_sigma1_representable`,
  `PaperLib.Logic.Arithmetic.rePred2_sigma1_representable`: Kleene normal form and positive
  `Σ₁`-representability of `REPred` in every `T ⊇ robinsonQ`.
- `PaperLib.Logic.Arithmetic.derivable_of_succ_le_numeral`: bounded case elimination below a
  standard numeral in `T ⊇ robinsonQ`.
- `PaperLib.Logic.Arithmetic.computablePred_representable`,
  `PaperLib.Logic.Arithmetic.computablePred2_representable`: strong numeralwise `Σ₁`
  representability of every `ComputablePred` in every `T ⊇ robinsonQ` via Rosser's trick.
- `PaperLib.Logic.Arithmetic.computable_funcRepresentable`: functional representability of every
  `Computable` function `f : ℕ → ℕ` in every `T ⊇ robinsonQ`.

## References

- J. B. Rosser, "Extensions of some theorems of Gödel and Church," *Journal of Symbolic Logic*
  **1** (1936), 87–91, doi:10.2307/2269028.
- R. Kaye, *Models of Peano Arithmetic*, Oxford Logic Guides **15**, Clarendon Press, Oxford,
  1991, ISBN 978-0-19-853213-2.
- P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in Mathematical
  Logic, Springer-Verlag, Berlin, 1993, doi:10.1007/978-3-662-22156-3.

## Tags

representability, Rosser trick, Robinson arithmetic, computable predicates, computable functions
-/

public section

namespace PaperLib.Logic.Arithmetic

@[simp]
private lemma fin2_eval_one {α : Type*} (a : α) (f : Fin 1 → α) :
    Fin.cases a f (1 : Fin 2) = f 0 := rfl

@[simp]
private lemma fin3_eval_one {α : Type*} (a : α) (f : Fin 2 → α) :
    Fin.cases a f (1 : Fin 3) = f 0 := rfl

@[simp]
private lemma fin3_eval_two {α : Type*} (a : α) (f : Fin 2 → α) :
    Fin.cases a f (2 : Fin 3) = f 1 := rfl

@[simp]
private lemma fin4_eval_one {α : Type*} (a : α) (f : Fin 3 → α) :
    Fin.cases a f (1 : Fin 4) = f 0 := rfl

@[simp]
private lemma fin4_eval_two {α : Type*} (a : α) (f : Fin 3 → α) :
    Fin.cases a f (2 : Fin 4) = f 1 := rfl

@[simp]
private lemma fin4_eval_three {α : Type*} (a : α) (f : Fin 3 → α) :
    Fin.cases a f (3 : Fin 4) = f 2 := rfl

@[simp]
private lemma liftSubst_fin2_one {n : ℕ} (s : Fin 1 → ArithTerm n) :
    ArithTerm.liftSubst s (1 : Fin 2) = (s 0).weaken :=
  ArithTerm.liftSubst_succ s 0

@[simp]
private lemma liftSubst_fin3_one {n : ℕ} (s : Fin 2 → ArithTerm n) :
    ArithTerm.liftSubst s (1 : Fin 3) = (s 0).weaken :=
  ArithTerm.liftSubst_succ s 0

@[simp]
private lemma liftSubst_fin3_two {n : ℕ} (s : Fin 2 → ArithTerm n) :
    ArithTerm.liftSubst s (2 : Fin 3) = (s 1).weaken :=
  ArithTerm.liftSubst_succ s 1

/-! ### 1. `Σ₁`-Representability of `REPred` and Rosser Representability of `ComputablePred` -/

private lemma rePred_exists_code {p : ℕ → Prop} (hp : REPred p) :
    ∃ c : Nat.Partrec.Code, ∀ a : ℕ, p a ↔ (c.eval a).Dom := by
  have hpart : Nat.Partrec
      (fun a : ℕ ↦ (Part.assert (p a) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ)) :=
    Partrec.nat_iff.mp (hp.map (Computable.const 0).partrec)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  refine ⟨c, fun a ↦ ?_⟩
  simp [hc, Part.dom_iff_mem]

/-- Every `REPred` on `ℕ` admits a Kleene normal-form `Δ₀` matrix `δ(x, u)` (`ArithFormula 2`). -/
theorem rePred_delta0_matrix {p : ℕ → Prop} (hp : REPred p) :
    ∃ δ : ArithFormula 2, IsDelta0 δ ∧ ∀ a : ℕ, p a ↔ ∃ u : ℕ, (δ.inst2 a u).TrueInNat := by
  obtain ⟨c, hc⟩ := rePred_exists_code hp
  let δ : ArithFormula 2 :=
    .bEx (.var 1) (.bEx (.var 2) (
      let tw : ArithTerm 4 := .var 0
      let ty : ArithTerm 4 := .var 1
      let ta : ArithTerm 4 := .var 2
      let tu : ArithTerm 4 := .var 3
      (pairEqFormula ty tw tu).conj
        (codeEvalDelta0.subst
          (Fin.cases tw (Fin.cases ty (Fin.cases ta (fun _ ↦ .numeral c.encodeCode)))))))
  have hδ : IsDelta0 δ :=
    .bEx _ (.bEx _ ((isDelta0_pairEqFormula _ _ _).conj (isDelta0_codeEvalDelta0.subst _)))
  refine ⟨δ, hδ, fun a ↦ ?_⟩
  rw [hc a]
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw⟩ := (holds_exists_codeEvalDelta0 c a y).mpr hy
    refine ⟨Nat.pair y w, ?_⟩
    rw [ArithFormula.trueInNat_inst2]
    unfold δ
    rw [ArithFormula.holds_bEx]
    refine ⟨y, Nat.left_le_pair y w, ?_⟩
    rw [ArithFormula.holds_bEx]
    refine ⟨w, Nat.right_le_pair y w, ?_⟩
    rw [ArithFormula.holds_conj, holds_pairEqFormula, ArithFormula.holds_subst]
    refine ⟨rfl, ?_⟩
    convert hw using 1
    funext i
    refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.cases rfl (fun _ ↦ ?_) k) j) i
    simp
  · rintro ⟨u, hu⟩
    rw [ArithFormula.trueInNat_inst2] at hu
    unfold δ at hu
    rw [ArithFormula.holds_bEx] at hu
    obtain ⟨y, _, hu⟩ := hu
    rw [ArithFormula.holds_bEx] at hu
    obtain ⟨w, _, hu⟩ := hu
    rw [ArithFormula.holds_conj, holds_pairEqFormula, ArithFormula.holds_subst] at hu
    refine ⟨y, (holds_exists_codeEvalDelta0 c a y).mp ⟨w, ?_⟩⟩
    convert hu.2 using 1
    funext i
    refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.cases rfl (fun _ ↦ ?_) k) j) i
    simp

/-- Positive `Σ₁`-representability of every unary `REPred` on `ℕ` in every `T ⊇ robinsonQ`. -/
theorem rePred_sigma1_representable {p : ℕ → Prop} (hp : REPred p) :
    ∃ φ : ArithFormula 1, IsSigma1 φ ∧
      (∀ a : ℕ, (φ.inst1 a).TrueInNat ↔ p a) ∧
      ∀ {T : Set ArithSentence}, robinsonQ ⊆ T → ∀ a : ℕ, p a → Provable T (φ.inst1 a) := by
  obtain ⟨δ, hδ, hpδ⟩ := rePred_delta0_matrix hp
  let δ' : ArithFormula 2 := δ.subst (Fin.cases (.var 1) (fun _ ↦ .var 0))
  have hδ'_holds : ∀ a u : ℕ, δ'.Holds (Fin.cases u (fun _ ↦ a)) ↔ (δ.inst2 a u).TrueInNat := by
    intro a u
    rw [ArithFormula.trueInNat_inst2, ArithFormula.holds_subst]
    refine iff_of_eq (congrArg (fun e ↦ δ.Holds e) ?_)
    funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  let φ : ArithFormula 1 := δ'.ex
  have hφ_sig : IsSigma1 φ := .ex (.of_delta0 (hδ.subst _))
  have hφ_nat : ∀ a : ℕ, (φ.inst1 a).TrueInNat ↔ p a := by
    intro a
    rw [ArithFormula.trueInNat_inst1, ArithFormula.holds_ex, hpδ a]
    exact exists_congr fun u ↦ hδ'_holds a u
  refine ⟨φ, hφ_sig, hφ_nat, fun {T} hQ a ha ↦ ?_⟩
  have hholds : φ.Holds (fun _ ↦ a) := (ArithFormula.trueInNat_inst1 φ a).mp ((hφ_nat a).mpr ha)
  exact sigma1_complete hQ hφ_sig (fun _ ↦ a) hholds

/-- Positive `Σ₁`-representability of every binary `REPred` on `ℕ × ℕ` in every `T ⊇ robinsonQ`. -/
theorem rePred2_sigma1_representable {p : ℕ → ℕ → Prop} (hp : REPred (Function.uncurry p)) :
    ∃ φ : ArithFormula 2, IsSigma1 φ ∧
      (∀ a b : ℕ, (φ.inst2 a b).TrueInNat ↔ p a b) ∧
      ∀ {T : Set ArithSentence}, robinsonQ ⊆ T → ∀ a b : ℕ, p a b → Provable T (φ.inst2 a b) := by
  have hp_nat : REPred (fun z : ℕ ↦ p z.unpair.1 z.unpair.2) :=
    hp.comp Computable.unpair
  obtain ⟨ψ, hψ_sig, hψ_nat, _⟩ := rePred_sigma1_representable hp_nat
  let φ : ArithFormula 2 :=
    ((pairEqFormula (.var 1) (.var 2) (.var 0)).conj
      (ψ.subst (fun _ ↦ .var 0))).ex
  have hφ_sig : IsSigma1 φ :=
    .ex (.conj (.of_delta0 (isDelta0_pairEqFormula _ _ _)) (hψ_sig.subst _))
  have hφ_nat : ∀ a b : ℕ, (φ.inst2 a b).TrueInNat ↔ p a b := by
    intro a b
    rw [ArithFormula.trueInNat_inst2]
    dsimp only [φ]
    rw [ArithFormula.holds_ex]
    simp only [ArithFormula.holds_conj, holds_pairEqFormula, ArithFormula.holds_subst,
      ArithTerm.eval_var, Fin.cases_zero, fin3_eval_one, fin3_eval_two, fin2_eval_one]
    constructor
    · rintro ⟨z, rfl, hz⟩
      have h1 := (hψ_nat (Nat.pair a b)).mp ((ArithFormula.trueInNat_inst1 ψ _).mpr hz)
      simpa using h1
    · intro hab
      refine ⟨Nat.pair a b, rfl, ?_⟩
      exact (ArithFormula.trueInNat_inst1 ψ _).mp ((hψ_nat (Nat.pair a b)).mpr (by simpa using hab))
  refine ⟨φ, hφ_sig, hφ_nat, fun {T} hQ a b hab ↦ ?_⟩
  have hholds : φ.Holds (Fin.cases a (fun _ ↦ b)) :=
    (ArithFormula.trueInNat_inst2 φ a b).mp ((hφ_nat a b).mpr hab)
  have hsub : φ.inst2 a b = φ.substNumeral (Fin.cases a (fun _ ↦ b)) := by
    rw [ArithFormula.inst2_eq_subst, ArithFormula.substNumeral_eq_subst]
    congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hsub]
  exact sigma1_complete hQ hφ_sig _ hholds

/-- Strong numeralwise representability of a unary predicate `p : ℕ → Prop` in `T`. -/
@[expose]
def RepresentsPred (T : Set ArithSentence) (p : ℕ → Prop) (θ : ArithFormula 1) : Prop :=
  (∀ a : ℕ, (θ.inst1 a).TrueInNat ↔ p a) ∧
    (∀ a : ℕ, p a → Provable T (θ.inst1 a)) ∧
    (∀ a : ℕ, ¬p a → Provable T (θ.inst1 a).neg)

/-- Strong numeralwise representability of a binary predicate `p : ℕ → ℕ → Prop` in `T`. -/
@[expose]
def RepresentsPred2 (T : Set ArithSentence) (p : ℕ → ℕ → Prop) (θ : ArithFormula 2) : Prop :=
  (∀ a b : ℕ, (θ.inst2 a b).TrueInNat ↔ p a b) ∧
    (∀ a b : ℕ, p a b → Provable T (θ.inst2 a b)) ∧
    (∀ a b : ℕ, ¬p a b → Provable T (θ.inst2 a b).neg)

/-- In `T ⊇ robinsonQ`, `S(x) ≤ v̄₀` implies `φ(x)` whenever `T ⊢ φ(ī)` for all `i < v₀`. -/
theorem derivable_of_succ_le_numeral {T : Set ArithSentence} (hQ : robinsonQ ⊆ T)
    {n : ℕ} (Γ : List (ArithFormula n)) (v₀ : ℕ) (φ : ArithFormula (n + 1))
    (hcases : ∀ i < v₀, Derivable T Γ (φ.subst0 (.numeral i))) :
    Derivable T ((ArithFormula.le (.succ (.var 0)) (.numeral v₀)) :: Γ.map ArithFormula.weaken)
      φ := by
  induction v₀ with
  | zero =>
    let Δ := (ArithFormula.le (.succ (.var 0)) (.numeral 0)) :: Γ.map ArithFormula.weaken
    have hiff := derivable_qLeZero hQ Δ (.succ (.var 0))
    have hne := derivable_qSuccNeZero hQ Δ (.var 0)
    have heq : Derivable T Δ (.eq (.succ (.var 0)) .zero) :=
      .impElim (Derivable.iffElimLeft hiff) (.hyp List.mem_cons_self)
    exact .botElim φ (.impElim hne heq)
  | succ b ih =>
    let Δ := (ArithFormula.le (.succ (.var 0)) (.numeral (b + 1))) :: Γ.map ArithFormula.weaken
    have hiff := derivable_qLeSucc hQ Δ (.succ (.var 0)) (.numeral b)
    have hdisj := Derivable.impElim (Derivable.iffElimLeft hiff) (.hyp List.mem_cons_self)
    refine Derivable.disjElim hdisj ?_ ?_
    · have hih := ih fun i hi ↦ hcases i (Nat.lt_succ_of_lt hi)
      exact .weakenCtx hih fun ψ hψ ↦ by
        rcases List.mem_cons.mp hψ with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · have hinj := derivable_qSuccInj hQ
        ((ArithFormula.eq (.succ (.var 0)) (.succ (.numeral b))) :: Δ) (.var 0) (.numeral b)
      have heq_symm : Derivable T ((ArithFormula.eq (.succ (.var 0)) (.succ (.numeral b))) :: Δ)
          (.eq (.numeral b) (.var 0)) :=
        Derivable.eqSymm (.impElim hinj (.hyp List.mem_cons_self))
      have hφ_b : Derivable T ((ArithFormula.eq (.succ (.var 0)) (.succ (.numeral b))) :: Δ)
          (φ.subst0 (.numeral b)).weaken :=
        .weakenCtx (.weakenVar (hcases b (Nat.lt_succ_self b)))
          (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have hrew : (φ.subst0 (.numeral b)).weaken =
          (φ.subst (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 (.numeral b) := by
        rw [ArithFormula.subst0_eq_subst, ArithFormula.weaken_eq_subst, ArithFormula.subst_comp,
          ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
        congr 1; funext i
        refine Fin.cases ?_ (fun _ ↦ rfl) i
        simp
      have hrew2 : (φ.subst (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 (.var 0) = φ := by
        rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
        have hid :
            (fun i : Fin (n + 1) ↦
              (ArithTerm.liftSubst
                (fun j : Fin n ↦ (ArithTerm.var j.succ : ArithTerm (n + 1))) i).subst
                (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [hid, ArithFormula.subst_id]
      rw [← hrew2]
      exact .eqSubst _ (.numeral b) (.var 0) heq_symm (hrew ▸ hφ_b)

private lemma rePred_of_computablePred {p : ℕ → Prop} (hp : ComputablePred p) : REPred p :=
  hp.to_re

/-- **Rosser Strong Numeralwise Representability**: every unary `ComputablePred` on `ℕ` is strongly
represented by a `Σ₁` formula uniformly across all theories `T ⊇ robinsonQ`. -/
theorem computablePred_representable {p : ℕ → Prop} (hp : ComputablePred p) :
    ∃ θ : ArithFormula 1, IsSigma1 θ ∧
      ∀ {T : Set ArithSentence}, robinsonQ ⊆ T → RepresentsPred T p θ := by
  obtain ⟨δ₁_raw, hδ₁_raw, hp₁⟩ := rePred_delta0_matrix (rePred_of_computablePred hp)
  obtain ⟨δ₂_raw, hδ₂_raw, hp₂⟩ := rePred_delta0_matrix (rePred_of_computablePred hp.not)
  let δ₁ : ArithFormula 2 := δ₁_raw.subst (Fin.cases (.var 1) (fun _ ↦ .var 0))
  let δ₂ : ArithFormula 2 := δ₂_raw.subst (Fin.cases (.var 1) (fun _ ↦ .var 0))
  have hδ₁_d0 : IsDelta0 δ₁ := hδ₁_raw.subst _
  have hδ₂_d0 : IsDelta0 δ₂ := hδ₂_raw.subst _
  have hδ₁_iff : ∀ a u : ℕ, δ₁.Holds (Fin.cases u (fun _ ↦ a)) ↔ (δ₁_raw.inst2 a u).TrueInNat := by
    intro a u
    rw [ArithFormula.trueInNat_inst2, ArithFormula.holds_subst]
    refine iff_of_eq (congrArg (fun e ↦ δ₁_raw.Holds e) ?_)
    funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  have hδ₂_iff : ∀ a v : ℕ, δ₂.Holds (Fin.cases v (fun _ ↦ a)) ↔ (δ₂_raw.inst2 a v).TrueInNat := by
    intro a v
    rw [ArithFormula.trueInNat_inst2, ArithFormula.holds_subst]
    refine iff_of_eq (congrArg (fun e ↦ δ₂_raw.Holds e) ?_)
    funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  let δ₂_lift : ArithFormula 3 := δ₂.subst (Fin.cases (.var 0) (fun _ ↦ .var 2))
  let M : ArithFormula 2 := δ₁.conj (.bAll (.var 0) δ₂_lift.neg)
  have hM_d0 : IsDelta0 M := hδ₁_d0.conj (.bAll _ (hδ₂_d0.subst _).neg)
  let θ : ArithFormula 1 := M.ex
  have hθ_sig : IsSigma1 θ := .ex (.of_delta0 hM_d0)
  have hθ_nat : ∀ a : ℕ, (θ.inst1 a).TrueInNat ↔ p a := by
    intro a
    rw [ArithFormula.trueInNat_inst1]
    dsimp only [θ, M]
    rw [ArithFormula.holds_ex]
    constructor
    · rintro ⟨u, h⟩
      rw [ArithFormula.holds_conj] at h
      exact (hp₁ a).mpr ⟨u, (hδ₁_iff a u).mp h.1⟩
    · intro ha
      obtain ⟨u, hu⟩ := (hp₁ a).mp ha
      refine ⟨u, ?_⟩
      rw [ArithFormula.holds_conj, ArithFormula.holds_bAll]
      refine ⟨(hδ₁_iff a u).mpr hu, fun v _ ↦ ?_⟩
      rw [ArithFormula.holds_neg]
      intro hv
      dsimp only [δ₂_lift] at hv
      rw [ArithFormula.holds_subst] at hv
      have hfun_eq :
          (fun i : Fin 2 ↦
            ((Fin.cases (.var 0) (fun _ ↦ (.var 2 : ArithTerm 3)) : Fin 2 → ArithTerm 3) i).eval
              (Fin.cases v (Fin.cases u (fun _ ↦ a)))) =
            Fin.cases v (fun _ ↦ a) := by
        funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfun_eq] at hv
      exact ((hp₂ a).mpr ⟨v, (hδ₂_iff a v).mp hv⟩) ha
  refine ⟨θ, hθ_sig, fun {T} hQ ↦ ⟨hθ_nat, ?_, ?_⟩⟩
  · intro a ha
    have hholds : θ.Holds (fun _ ↦ a) := (ArithFormula.trueInNat_inst1 θ a).mp ((hθ_nat a).mpr ha)
    exact sigma1_complete hQ hθ_sig (fun _ ↦ a) hholds
  · intro a hna
    obtain ⟨v₀, hv₀_true⟩ := (hp₂ a).mp hna
    have hv₀_holds : δ₂.Holds (Fin.cases v₀ (fun _ ↦ a)) := (hδ₂_iff a v₀).mpr hv₀_true
    let Ma : ArithFormula 1 := M.subst (ArithTerm.liftSubst (fun _ ↦ .numeral a))
    have hθ_inst : θ.inst1 a = Ma.ex := by
      rw [ArithFormula.inst1_eq_subst, ArithFormula.subst_ex]
    rw [hθ_inst]
    refine .impIntro ?_
    refine Derivable.exElim (χ := .bot) (.hyp List.mem_cons_self) ?_
    let Δ : List (ArithFormula 1) := Ma :: [Ma.ex].map ArithFormula.weaken
    have hMa : Derivable T Δ Ma := .hyp List.mem_cons_self
    let δ₁a : ArithFormula 1 := δ₁.subst (ArithTerm.liftSubst (fun _ ↦ .numeral a))
    let δ₂a : ArithFormula 1 := δ₂.subst (ArithTerm.liftSubst (fun _ ↦ .numeral a))
    have hMa_eq : Ma = δ₁a.conj
        (.bAll (.var 0) (δ₂a.subst (Fin.cases (.var 0) (fun _ ↦ .var 1))).neg) := by
      have hδ₂_sub : δ₂_lift.subst
          (ArithTerm.liftSubst
            (ArithTerm.liftSubst (fun _ : Fin 1 ↦ (.numeral a : ArithTerm 0)))) =
          δ₂a.subst (Fin.cases (.var 0) (fun _ ↦ .var 1)) := by
        refine (ArithFormula.subst_comp _ _ δ₂).trans
          ((congrArg (fun σ ↦ δ₂.subst σ) ?_).trans (ArithFormula.subst_comp _ _ δ₂).symm)
        funext i
        refine Fin.cases rfl (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
        simp
      change δ₁a.conj (.bAll (.var 0) (δ₂_lift.subst
        (ArithTerm.liftSubst
          (ArithTerm.liftSubst (fun _ : Fin 1 ↦ (.numeral a : ArithTerm 0))))).neg) = _
      rw [hδ₂_sub]
    rw [hMa_eq] at hMa
    have hδ₁_hyp : Derivable T Δ δ₁a := Derivable.conjElimLeft hMa
    have hbAll_hyp : Derivable T Δ
        (.bAll (.var 0) (δ₂a.subst (Fin.cases (.var 0) (fun _ ↦ .var 1))).neg) :=
      Derivable.conjElimRight hMa
    have hdich := derivable_qDichotomy hQ Δ (.numeral v₀) (.var 0)
    refine Derivable.disjElim hdich ?_ ?_
    · have hbAll_w : Derivable T ((ArithFormula.le (.numeral v₀) (.var 0)) :: Δ)
          (.bAll (.var 0) (δ₂a.subst (Fin.cases (.var 0) (fun _ ↦ .var 1))).neg) :=
        .weakenCtx hbAll_hyp (fun _ hm ↦ List.mem_cons_of_mem _ hm)
      have helim := Derivable.allElim _ (.numeral v₀) hbAll_w
      have hrew_inst :
          (((ArithFormula.le (.var 0) ((ArithTerm.var 0 : ArithTerm 1).weaken)).imp
            (δ₂a.subst (Fin.cases (.var 0) (fun _ ↦ .var 1))).neg).subst0 (.numeral v₀)) =
          (ArithFormula.le (.numeral v₀) (.var 0)).imp
            (ArithFormula.ofSentence (δ₂a.subst0 (.numeral v₀)).neg) := by
        simp only [ArithFormula.subst0_eq_subst, ArithFormula.ofSentence_eq_subst,
          ArithFormula.subst_imp, ArithFormula.subst_neg, ArithFormula.subst_le,
          ArithFormula.subst_comp, ArithTerm.subst_var, ArithTerm.weaken_subst0, Fin.cases_zero]
        refine congrArg (ArithFormula.imp _) (congrArg ArithFormula.neg ?_)
        congr 1
        funext i
        refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
        simp
      rw [hrew_inst] at helim
      have hneg_δ₂ : Derivable T ((ArithFormula.le (.numeral v₀) (.var 0)) :: Δ)
          (ArithFormula.ofSentence (δ₂a.subst0 (.numeral v₀)).neg) :=
        .impElim helim (.hyp List.mem_cons_self)
      have hδ₂_eq : δ₂a.subst0 (.numeral v₀) = δ₂.substNumeral (Fin.cases v₀ (fun _ ↦ a)) := by
        dsimp only [δ₂a]
        rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp,
          ArithFormula.substNumeral_eq_subst]
        congr 1; funext i; refine Fin.cases rfl (fun _ ↦ ?_) i
        simp
      have hpos_δ₂ : Provable T (δ₂a.subst0 (.numeral v₀)) := by
        rw [hδ₂_eq]
        exact (delta0_complete hQ hδ₂_d0 _).1 hv₀_holds
      have hpos_lift := Derivable.ofSentence_provable hpos_δ₂
        ((ArithFormula.le (.numeral v₀) (.var 0)) :: Δ)
      rw [ArithFormula.ofSentence_eq_subst, ArithFormula.subst_neg,
        ← ArithFormula.ofSentence_eq_subst] at hneg_δ₂
      exact .impElim hneg_δ₂ hpos_lift
    · have hneg_cases : ∀ i < v₀, Derivable T ([] : List ArithSentence)
          (δ₁a.neg.subst0 (.numeral i)) := by
        intro i _
        have hnot_i : ¬δ₁.Holds (Fin.cases i (fun _ ↦ a)) := by
          intro hi_holds
          exact hna ((hp₁ a).mpr ⟨i, (hδ₁_iff a i).mp hi_holds⟩)
        have hδ₁_eq : δ₁a.neg.subst0 (.numeral i) =
            (δ₁.substNumeral (Fin.cases i (fun _ ↦ a))).neg := by
          simp only [δ₁a, ArithFormula.subst0_eq_subst, ArithFormula.subst_neg,
            ArithFormula.subst_comp, ArithFormula.substNumeral_eq_subst]
          congr 2; funext j; refine Fin.cases rfl (fun _ ↦ ?_) j
          simp
        rw [hδ₁_eq]
        exact (delta0_complete hQ hδ₁_d0 _).2 hnot_i
      have hsucc_le := derivable_of_succ_le_numeral hQ ([] : List ArithSentence) v₀ δ₁a.neg
        hneg_cases
      have hneg_δ₁ : Derivable T ((ArithFormula.le (.succ (.var 0)) (.numeral v₀)) :: Δ)
          δ₁a.neg :=
        .weakenCtx hsucc_le fun ψ hψ ↦ by
          rcases List.mem_cons.mp hψ with rfl | hm
          · exact List.mem_cons_self
          · nomatch hm
      exact .impElim hneg_δ₁ (.weakenCtx hδ₁_hyp (fun _ hm ↦ List.mem_cons_of_mem _ hm))

/-- **Rosser Strong Numeralwise Representability (Binary)**: every binary `ComputablePred` on
`ℕ × ℕ` is strongly represented by a `Σ₁` formula uniformly across all theories `T ⊇ robinsonQ`. -/
theorem computablePred2_representable {p : ℕ → ℕ →
    Prop} (hp : ComputablePred (Function.uncurry p)) :
    ∃ θ : ArithFormula 2, IsSigma1 θ ∧
      ∀ {T : Set ArithSentence}, robinsonQ ⊆ T → RepresentsPred2 T p θ := by
  have hp_nat : ComputablePred (fun z : ℕ ↦ p z.unpair.1 z.unpair.2) := by
    obtain ⟨d, hd⟩ := hp
    exact ⟨fun z ↦ d z.unpair, hd.comp Computable.unpair⟩
  obtain ⟨ψ, hψ_sig, hψ_rep⟩ := computablePred_representable hp_nat
  let θ : ArithFormula 2 :=
    ((pairEqFormula (.var 1) (.var 2) (.var 0)).conj (ψ.subst (fun _ ↦ .var 0))).ex
  have hθ_sig : IsSigma1 θ :=
    .ex (.conj (.of_delta0 (isDelta0_pairEqFormula _ _ _)) (hψ_sig.subst _))
  have hθ_nat : ∀ a b : ℕ, (θ.inst2 a b).TrueInNat ↔ p a b := by
    intro a b
    rw [ArithFormula.trueInNat_inst2]
    dsimp only [θ]
    rw [ArithFormula.holds_ex]
    simp only [ArithFormula.holds_conj, holds_pairEqFormula, ArithFormula.holds_subst,
      ArithTerm.eval_var, Fin.cases_zero, fin3_eval_one, fin3_eval_two, fin2_eval_one]
    have hrepQ := hψ_rep (Set.Subset.refl robinsonQ)
    constructor
    · rintro ⟨z, rfl, hz⟩
      have h1 := (hrepQ.1 (Nat.pair a b)).mp ((ArithFormula.trueInNat_inst1 ψ _).mpr hz)
      simpa using h1
    · intro hab
      exact ⟨Nat.pair a b, rfl, (ArithFormula.trueInNat_inst1 ψ _).mp
        ((hrepQ.1 (Nat.pair a b)).mpr (by simpa using hab))⟩
  refine ⟨θ, hθ_sig, fun {T} hQ ↦ ⟨hθ_nat, ?_, ?_⟩⟩
  · intro a b hab
    have hholds : θ.Holds (Fin.cases a (fun _ ↦ b)) :=
      (ArithFormula.trueInNat_inst2 θ a b).mp ((hθ_nat a b).mpr hab)
    have hsub : θ.inst2 a b = θ.substNumeral (Fin.cases a (fun _ ↦ b)) := by
      rw [ArithFormula.inst2_eq_subst, ArithFormula.substNumeral_eq_subst]
      congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hsub]
    exact sigma1_complete hQ hθ_sig _ hholds
  · intro a b hnab
    let z₀ := Nat.pair a b
    let body : ArithFormula 1 :=
      (pairEqFormula (.numeral a) (.numeral b) (.var 0)).conj ψ
    have hinst : θ.inst2 a b = body.ex := by
      let τ : Fin 3 → ArithTerm 1 :=
        ArithTerm.liftSubst
          (Fin.cases (.numeral a : ArithTerm 0) (fun _ : Fin 1 ↦ (.numeral b : ArithTerm 0)))
      have hpair_sub :
          (pairEqFormula (.var 1 : ArithTerm 3) (.var 2) (.var 0)).subst τ =
            pairEqFormula (.numeral a : ArithTerm 1) (.numeral b) (.var 0) := by
        simp [τ]
      have hψ_sub :
          (ψ.subst (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 3))).subst τ = ψ := by
        rw [ArithFormula.subst_comp]
        have h : (fun i : Fin 1 ↦ ((fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 3)) i).subst τ) =
            ArithTerm.var :=
          funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
        rw [h, ArithFormula.subst_id]
      change (((pairEqFormula (.var 1 : ArithTerm 3) (.var 2) (.var 0)).subst τ).conj
        ((ψ.subst (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 3))).subst τ)).ex = body.ex
      rw [hpair_sub, hψ_sub]
    rw [hinst]
    refine .impIntro ?_
    refine Derivable.exElim (χ := .bot) (.hyp List.mem_cons_self) ?_
    let Δ : List (ArithFormula 1) := body :: [body.ex].map ArithFormula.weaken
    have hbody : Derivable T Δ body := .hyp List.mem_cons_self
    have hpair_hyp : Derivable T Δ (pairEqFormula (.numeral a) (.numeral b) (.var 0)) :=
      Derivable.conjElimLeft hbody
    have hψ_hyp : Derivable T Δ ψ := Derivable.conjElimRight hbody
    have hneg_ψz₀ : Provable T (ψ.inst1 z₀).neg :=
      (hψ_rep hQ).2.2 z₀ (by simpa [z₀] using hnab)
    have hneg_lift : Derivable T Δ (ArithFormula.ofSentence (ψ.inst1 z₀)).neg := by
      have hl := Derivable.ofSentence_provable hneg_ψz₀ Δ
      rwa [ArithFormula.ofSentence_eq_subst, ArithFormula.subst_neg,
        ← ArithFormula.ofSentence_eq_subst] at hl
    have heq_z₀ : Derivable T Δ (.eq (.var 0) (.numeral z₀)) := by
      let arm₁ : ArithFormula 1 :=
        (ArithFormula.lt (.numeral a) (.numeral b)).conj
          (.eq (.add (.mul (.numeral b) (.numeral b)) (.numeral a)) (.var 0))
      let arm₂ : ArithFormula 1 :=
        (ArithFormula.le (.numeral b) (.numeral a)).conj
          (.eq (.add (.add (.mul (.numeral a) (.numeral a)) (.numeral a)) (.numeral b))
            (.var 0))
      let Δ₁ : List (ArithFormula 1) := arm₁ :: Δ
      let Δ₂ : List (ArithFormula 1) := arm₂ :: Δ
      refine Derivable.disjElim hpair_hyp ?_ ?_
      · by_cases hab : a < b
        · have hz₀_eq : z₀ = b * b + a := by simp [z₀, Nat.pair, hab]
          have h1 := Derivable.conjElimRight (.hyp List.mem_cons_self : Derivable T Δ₁ arm₁)
          have heval : Derivable T Δ₁
              (.eq (.add (.mul (.numeral b) (.numeral b)) (.numeral a)) (.numeral (b * b + a))) :=
            Derivable.eqTrans
              (Derivable.eqCongrAdd (derivable_numeral_mul hQ Δ₁ b b) (.eqRefl Δ₁ (.numeral a)))
              (derivable_numeral_add hQ Δ₁ (b * b) a)
          rw [hz₀_eq]
          exact Derivable.eqTrans (Derivable.eqSymm h1) heval
        · have hnlt : Derivable T Δ₁ ((ArithFormula.lt (.numeral a) (.numeral b)).neg) :=
            derivable_numeral_not_le hQ (a := a + 1) (b := b) (by omega) Δ₁
          have hlt := Derivable.conjElimLeft (.hyp List.mem_cons_self : Derivable T Δ₁ arm₁)
          exact .botElim _ (.impElim hnlt hlt)
      · by_cases hab : a < b
        · have hnle : Derivable T Δ₂ ((ArithFormula.le (.numeral b) (.numeral a)).neg) :=
            derivable_numeral_not_le hQ (a := b) (b := a) (by omega) Δ₂
          have hle := Derivable.conjElimLeft (.hyp List.mem_cons_self : Derivable T Δ₂ arm₂)
          exact .botElim _ (.impElim hnle hle)
        · have hz₀_eq : z₀ = a * a + a + b := by simp [z₀, Nat.pair, hab]
          have h1 := Derivable.conjElimRight (.hyp List.mem_cons_self : Derivable T Δ₂ arm₂)
          have heval1 : Derivable T Δ₂
              (.eq (.add (.mul (.numeral a) (.numeral a)) (.numeral a)) (.numeral (a * a + a))) :=
            Derivable.eqTrans
              (Derivable.eqCongrAdd (derivable_numeral_mul hQ Δ₂ a a) (.eqRefl Δ₂ (.numeral a)))
              (derivable_numeral_add hQ Δ₂ (a * a) a)
          have heval : Derivable T Δ₂
              (.eq (.add (.add (.mul (.numeral a) (.numeral a)) (.numeral a)) (.numeral b))
                (.numeral (a * a + a + b))) :=
            Derivable.eqTrans
              (Derivable.eqCongrAdd heval1 (.eqRefl Δ₂ (.numeral b)))
              (derivable_numeral_add hQ Δ₂ (a * a + a) b)
          rw [hz₀_eq]
          exact Derivable.eqTrans (Derivable.eqSymm h1) heval
    let ψ_lift : ArithFormula 2 := ψ.subst (fun _ ↦ .var 0)
    have hψ0 : ψ_lift.subst0 (.var 0) = ψ := by
      dsimp only [ψ_lift]
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
      have h : (fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 2).subst
          (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      rw [h, ArithFormula.subst_id]
    have hψz : ψ_lift.subst0 (.numeral z₀) = ArithFormula.ofSentence (ψ.inst1 z₀) := by
      dsimp only [ψ_lift]
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp, ArithFormula.ofSentence_eq_subst,
        ArithFormula.inst1_eq_subst, ArithFormula.subst_comp]
      congr 1; funext i; refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
      simp
    have hψ_at_z₀ : Derivable T Δ (ArithFormula.ofSentence (ψ.inst1 z₀)) :=
      hψz ▸ .eqSubst ψ_lift (.var 0) (.numeral z₀) heq_z₀ (hψ0.symm ▸ hψ_hyp)
    exact .impElim hneg_lift hψ_at_z₀

/-! ### 2. Functional Representability of Computable Functions in `T ⊇ Q` -/

/-- Functional representability of `f : ℕ → ℕ` in `T`: `Φ(x, y)` defines `y = f(x)` in `ℕ` and
`T ⊢ ∀ y, Φ(ā, y) ↔ y = f(a)̄` for every `a : ℕ`. -/
@[expose]
def FuncRepresents (T : Set ArithSentence) (f : ℕ → ℕ) (Φ : ArithFormula 2) : Prop :=
  (∀ a y : ℕ, (Φ.inst2 a y).TrueInNat ↔ y = f a) ∧
    ∀ a : ℕ, Provable T (.all ((Φ.instParam a).iff (.eq (.var 0) (.numeral (f a)))))

/-- Every `Computable` function `f : ℕ → ℕ` is functionally representable uniformly across all
theories `T ⊇ robinsonQ`. -/
theorem computable_funcRepresentable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ Φ : ArithFormula 2,
      ∀ {T : Set ArithSentence}, robinsonQ ⊆ T → FuncRepresents T f Φ := by
  have hle_pred : ComputablePred (Function.uncurry fun a y : ℕ ↦ f a ≤ y) := by
    obtain ⟨d, hd⟩ := Primrec.nat_le.computablePred
    exact ⟨fun q ↦ d (f q.1, q.2),
      hd.comp (Computable.pair (hf.comp Computable.fst) Computable.snd)⟩
  obtain ⟨ρ, _, hρ_rep⟩ := computablePred2_representable hle_pred
  let ρ_z : ArithFormula 3 := ρ.subst (Fin.cases (.var 1) (fun _ ↦ .var 0))
  let Φ : ArithFormula 2 :=
    ρ.conj (.bAll (.var 1) ((ArithFormula.le (.succ (.var 0)) (.var 2)).imp ρ_z.neg))
  have hΦ_nat : ∀ a y : ℕ, (Φ.inst2 a y).TrueInNat ↔ y = f a := by
    intro a y
    have hrepQ := hρ_rep (Set.Subset.refl robinsonQ)
    rw [ArithFormula.trueInNat_inst2]
    dsimp only [Φ]
    rw [ArithFormula.holds_conj, ArithFormula.holds_bAll]
    have hρ_ay : ρ.Holds (Fin.cases a (fun _ ↦ y)) ↔ f a ≤ y := by
      rw [← ArithFormula.trueInNat_inst2]
      exact hrepQ.1 a y
    rw [hρ_ay]
    simp only [ArithFormula.holds_imp, ArithFormula.holds_le, ArithFormula.holds_neg,
      ArithTerm.eval_succ, ArithTerm.eval_var, Fin.cases_zero, fin2_eval_one, fin3_eval_two]
    have hsub : ∀ z : ℕ,
        ρ_z.Holds (Fin.cases z (Fin.cases a (fun _ ↦ y))) ↔ f a ≤ z := by
      intro z
      dsimp only [ρ_z]
      rw [ArithFormula.holds_subst]
      have hf_eq :
          (fun i : Fin 2 ↦
            ((Fin.cases (.var 1) (fun _ ↦ (.var 0 : ArithTerm 3)) : Fin 2 → ArithTerm 3) i).eval
              (Fin.cases z (Fin.cases a (fun _ ↦ y)))) =
          Fin.cases a (fun _ ↦ z) := by
        funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hf_eq, ← ArithFormula.trueInNat_inst2]
      exact hrepQ.1 a z
    simp_rw [hsub]
    constructor
    · rintro ⟨hle, hmin⟩
      by_contra hne
      have hlt : f a < y := Nat.lt_of_le_of_ne hle (Ne.symm hne)
      exact hmin (f a) hle hlt le_rfl
    · rintro rfl
      exact ⟨le_rfl, fun z _ hlt hfz ↦ by omega⟩
  refine ⟨Φ, fun {T} hQ ↦ ⟨hΦ_nat, fun a ↦ ?_⟩⟩
  let b := f a
  let ρa : ArithFormula 1 := ρ.instParam a
  have hρa_inst : ∀ k : ℕ, ρa.subst0 (.numeral k) = ArithFormula.ofSentence (ρ.inst2 a k) := by
    intro k
    dsimp only [ρa]
    rw [ArithFormula.instParam_eq_subst, ArithFormula.subst0_eq_subst,
      ArithFormula.ofSentence_eq_subst, ArithFormula.inst2_eq_subst,
      ArithFormula.subst_comp, ArithFormula.subst_comp]
    congr 1; funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · refine Fin.cases ?_ (fun r ↦ Fin.elim0 r) j
      simp
  let inner : ArithFormula 2 :=
    (ArithFormula.le (.succ (.var 0)) (.var 1)).imp (ρa.subst (fun _ ↦ .var 0)).neg
  have hΦa_eq : Φ.instParam a = ρa.conj (.bAll (.var 0) inner) := by
    have hρ_sub : ρ_z.subst
        (ArithTerm.liftSubst
          (Fin.cases (.numeral a : ArithTerm 1) (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 1)))) =
        ρa.subst (fun _ ↦ .var 0) := by
      dsimp only [ρ_z, ρa]
      rw [ArithFormula.instParam_eq_subst, ArithFormula.subst_comp, ArithFormula.subst_comp]
      congr 1; funext i
      refine Fin.cases ?_ (fun j ↦ Fin.cases rfl (fun r ↦ Fin.elim0 r) j) i
      simp
    change ρa.conj (.bAll (.var 0)
      ((ArithFormula.le (.succ (.var 0)) (.var 1)).imp
        (ρ_z.subst (ArithTerm.liftSubst
          (Fin.cases (.numeral a : ArithTerm 1)
            (fun _ : Fin 1 ↦ (.var 0 : ArithTerm 1))))).neg)) = _
    rw [hρ_sub]
  rw [hΦa_eq]
  refine .allIntro (Derivable.iffIntro ?_ ?_)
  · let Δ : List (ArithFormula 1) := [ρa.conj (.bAll (.var 0) inner)]
    have hρ_y : Derivable T Δ ρa := Derivable.conjElimLeft (.hyp List.mem_cons_self)
    have hbAll_y : Derivable T Δ (.bAll (.var 0) inner) :=
      Derivable.conjElimRight (.hyp List.mem_cons_self)
    have hdich1 := derivable_qDichotomy hQ Δ (.var 0) (.numeral b)
    change Derivable T Δ (.eq (.var 0) (.numeral b))
    refine Derivable.disjElim hdich1 ?_ ?_
    · rcases hb_cases : b with _ | b'
      · have hiff := derivable_qLeZero hQ ((ArithFormula.le (.var 0) (.numeral 0)) :: Δ) (.var 0)
        exact .impElim (Derivable.iffElimLeft hiff) (.hyp List.mem_cons_self)
      · have hiff := derivable_qLeSucc hQ
          ((ArithFormula.le (.var 0) (.numeral (b' + 1))) :: Δ) (.var 0) (.numeral b')
        have hdisj := Derivable.impElim (Derivable.iffElimLeft hiff) (.hyp List.mem_cons_self)
        refine Derivable.disjElim hdisj ?_ ?_
        · have hneg_all : Derivable T ([] : List ArithSentence)
              (.bAll (.numeral b') ρa.neg) := by
            refine derivable_bAll_numeral hQ [] b' ρa.neg fun i hi ↦ ?_
            have hnot_i : ¬(f a ≤ i) := by omega
            have hneg_i := (hρ_rep hQ).2.2 a i hnot_i
            have heq : ρa.neg.subst0 (.numeral i) = (ρ.inst2 a i).neg := by
              have h1 := hρa_inst i
              rw [ArithFormula.ofSentence_zero] at h1
              rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_neg,
                ← ArithFormula.subst0_eq_subst, h1]
            rw [heq]
            exact hneg_i
          let Δ' := (ArithFormula.le (.var 0) (.numeral b')) ::
            (ArithFormula.le (.var 0) (.numeral (b' + 1))) :: Δ
          have hw : Derivable T Δ' ((ArithFormula.bAll (.numeral b') ρa.neg).weaken) :=
            .weakenCtx (.weakenVar hneg_all) (fun _ hm ↦ nomatch hm)
          rw [ArithFormula.weaken_eq_subst, ArithFormula.bAll_eq_all_imp, ArithFormula.subst_all]
            at hw
          have helim := Derivable.allElim _ (.var 0) hw
          have hrew :
              (((ArithFormula.le (.var 0) ((ArithTerm.numeral b' : ArithTerm 0).weaken)).imp
                ρa.neg).subst (ArithTerm.liftSubst (fun i ↦ .var i.succ))).subst0 (.var 0) =
              (ArithFormula.le (.var 0) (.numeral b')).imp ρa.neg := by
            rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
            have hid :
                (fun i : Fin 1 ↦
                  (ArithTerm.liftSubst
                    (fun j : Fin 0 ↦ (ArithTerm.var j.succ : ArithTerm 1)) i).subst
                    (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var :=
              funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
            rw [hid, ArithFormula.subst_id]
            simp
          rw [hrew] at helim
          have hneg_ρy := Derivable.impElim helim (.hyp List.mem_cons_self)
          exact .botElim _ (.impElim hneg_ρy
            (.weakenCtx hρ_y (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
        · exact .hyp List.mem_cons_self
    · let Δ₁ := (ArithFormula.le (.succ (.numeral b)) (.var 0)) :: Δ
      have hdich2 := derivable_qDichotomy hQ Δ₁ (.numeral b) (.var 0)
      refine Derivable.disjElim hdich2 ?_ ?_
      · let Δ₂ := (ArithFormula.le (.numeral b) (.var 0)) :: Δ₁
        have hbAll_w : Derivable T Δ₂ (.bAll (.var 0) inner) :=
          .weakenCtx hbAll_y (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
        have helim := Derivable.allElim _ (.numeral b) hbAll_w
        have hrew :
            (((ArithFormula.le (.var 0) ((ArithTerm.var 0 : ArithTerm 1).weaken)).imp inner).subst0
              (.numeral b)) =
            (ArithFormula.le (.numeral b) (.var 0)).imp
              ((ArithFormula.le (.succ (.numeral b)) (.var 0)).imp
                (ArithFormula.ofSentence (ρ.inst2 a b)).neg) := by
          dsimp only [inner, ρa]
          simp only [ArithFormula.instParam_eq_subst, ArithFormula.ofSentence_eq_subst,
            ArithFormula.inst2_eq_subst, ArithFormula.subst0_eq_subst, ArithFormula.subst_imp,
            ArithFormula.subst_le, ArithFormula.subst_neg, ArithFormula.subst_comp,
            ArithTerm.subst_succ, ArithTerm.subst_var, ArithTerm.weaken_subst0, Fin.cases_zero,
            fin2_eval_one]
          refine congrArg (ArithFormula.imp _) (congrArg (ArithFormula.imp _)
            (congrArg ArithFormula.neg ?_))
          congr 1
          funext i
          refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ Fin.elim0 r) j) i <;> simp
        rw [hrew] at helim
        have hneg_ρb := Derivable.impElim
          (.impElim helim (.hyp List.mem_cons_self))
          (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        have hpos_ρb : Provable T (ρ.inst2 a b) := (hρ_rep hQ).2.1 a b le_rfl
        have hneg_ρb' : Derivable T Δ₂ (ArithFormula.ofSentence (ρ.inst2 a b)).neg := hneg_ρb
        exact .botElim _ (.impElim hneg_ρb' (Derivable.ofSentence_provable hpos_ρb Δ₂))
      · let Δ₂ := (ArithFormula.le (.succ (.var 0)) (.numeral b)) :: Δ₁
        have hsucc_le := derivable_of_succ_le_numeral hQ ([] : List ArithSentence) b ρa.neg
          fun i hi ↦ by
            have hneg_i : Provable T (ρ.inst2 a i).neg := (hρ_rep hQ).2.2 a i (by omega)
            have h1 := hρa_inst i
            rw [ArithFormula.ofSentence_zero] at h1
            have heq : ρa.neg.subst0 (.numeral i) = (ρ.inst2 a i).neg := by
              rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_neg,
                ← ArithFormula.subst0_eq_subst, h1]
            rw [heq]
            exact hneg_i
        have hneg_ρy : Derivable T Δ₂ ρa.neg :=
          .weakenCtx hsucc_le fun ψ hψ ↦ by
            rcases List.mem_cons.mp hψ with rfl | hm
            · exact List.mem_cons_self
            · nomatch hm
        exact .botElim _ (.impElim hneg_ρy
          (.weakenCtx hρ_y (fun _ hm ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))))
  · let χ : ArithFormula 1 := ρa.conj (.bAll (.var 0) inner)
    have hχ_b : Provable T (χ.subst0 (.numeral b)) := by
      have hρ_b : Provable T (ρa.subst0 (.numeral b)) := by
        rw [hρa_inst b, ArithFormula.ofSentence_zero]
        exact (hρ_rep hQ).2.1 a b le_rfl
      let inner_b : ArithFormula 1 :=
        (ArithFormula.le (.succ (.var 0)) (.numeral b)).imp ρa.neg
      have hbAll_b : Provable T (.bAll (.numeral b) inner_b) := by
        refine derivable_bAll_numeral hQ [] b inner_b fun i hi ↦ ?_
        have hrew_i : inner_b.subst0 (.numeral i) =
            (ArithFormula.le (.numeral (i + 1)) (.numeral b)).imp (ρ.inst2 a i).neg := by
          have h1 := hρa_inst i
          rw [ArithFormula.ofSentence_zero] at h1
          dsimp only [inner_b]
          simp only [ArithFormula.subst0_eq_subst, ArithFormula.subst_imp, ArithFormula.subst_le,
            ArithFormula.subst_neg, ArithTerm.subst_succ, ArithTerm.subst_var,
            ArithTerm.subst_numeral, ArithTerm.numeral_succ, Fin.cases_zero]
          rw [← ArithFormula.subst0_eq_subst, h1]
        rw [hrew_i]
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · have hnle := derivable_numeral_not_le hQ (a := b + 1) (b := b) (by omega)
            ([] : List ArithSentence)
          exact .impIntro (.botElim _ (.impElim
            (.weakenCtx hnle (fun _ hm ↦ nomatch hm)) (.hyp List.mem_cons_self)))
        · have hneg_i := (hρ_rep hQ).2.2 a i (by omega)
          exact .impIntro (.weakenCtx hneg_i (fun _ hm ↦ nomatch hm))
      have hχ_split : χ.subst0 (.numeral b) =
          (ρa.subst0 (.numeral b)).conj (.bAll (.numeral b) inner_b) := by
        dsimp only [χ, inner, inner_b]
        simp only [ArithFormula.subst0_eq_subst, ArithFormula.subst_conj, ArithFormula.subst_bAll,
          ArithFormula.subst_imp, ArithFormula.subst_le, ArithFormula.subst_neg,
          ArithFormula.subst_comp, ArithTerm.liftSubst_zero, liftSubst_fin2_one,
          ArithTerm.weaken_numeral, ArithTerm.subst_succ, ArithTerm.subst_var, Fin.cases_zero]
        have hρ_id : ρa.subst (fun _ ↦ .var 0) = ρa := by
          have h : (fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 1)) = ArithTerm.var :=
            funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
          rw [h, ArithFormula.subst_id]
        rw [hρ_id]
      rw [hχ_split]
      exact Derivable.conjIntro hρ_b hbAll_b
    let χ_lift : ArithFormula 2 := χ.subst (fun _ ↦ .var 0)
    have h1 : χ_lift.subst0 (.numeral b) = ArithFormula.ofSentence (χ.subst0 (.numeral b)) := by
      dsimp only [χ_lift]
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp, ArithFormula.ofSentence_eq_subst,
        ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
      congr 1; funext i; refine Fin.cases ?_ (fun j ↦ Fin.elim0 j) i
      simp
    have h2 : χ_lift.subst0 (.var 0) = χ := by
      dsimp only [χ_lift]
      rw [ArithFormula.subst0_eq_subst, ArithFormula.subst_comp]
      have h : (fun _ : Fin 1 ↦ (ArithTerm.var 0 : ArithTerm 2).subst
          (Fin.cases (.var 0) ArithTerm.var)) = ArithTerm.var :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      rw [h, ArithFormula.subst_id]
    change Derivable T [.eq (.var 0) (.numeral b)] χ
    rw [← h2]
    exact .eqSubst χ_lift (.numeral b) (.var 0)
      (Derivable.eqSymm (.hyp List.mem_cons_self))
      (h1 ▸ Derivable.ofSentence_provable hχ_b [.eq (.var 0) (.numeral b)])

end PaperLib.Logic.Arithmetic
