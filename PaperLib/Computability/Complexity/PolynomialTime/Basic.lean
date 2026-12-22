module

public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Basic Polynomial-Time Multi-Stack Turing Machine Constructions

This module constructs explicit polynomial-time (linear-time) multi-stack Turing machines
(`Turing.FinTM2`) for constant functions, symbolwise `List.filterMap`, and Cartesian projections
under `Computability.encodeProdList`, together with internal statement-lifting and stack-transfer
primitives used for sequential machine splicing, and establishes polynomial-time computability of
identity, constant, and projection maps.

## Main declarations

- `Turing.constComputableInPolyTime`: linear-time two-stack machine computing any constant map
  over a finite input alphabet.
- `Turing.filterMapListComputableInPolyTime`: linear-time three-stack machine computing
  `List.filterMap p` between finite alphabets.
- `Turing.fstComputableInPolyTime`, `Turing.sndComputableInPolyTime`: linear-time machines
  computing Cartesian projections `Prod.fst` and `Prod.snd` under `Computability.encodeProdList`.
- `Computability.computableInPolyTime_id`, `Computability.computableInPolyTime_const`,
  `Computability.computableInPolyTime_fst`, `Computability.computableInPolyTime_snd`: closure of
  `Computability.ComputableInPolyTime` under identity, constants, and projections.

## References

* Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy*, arXiv:1408.2812 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace Turing

open Computability StateTransition

private noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

private lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

private def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

private lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev constΓ (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

private def constProg (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (constΓ αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => pushRevListStmt true (w₀.reverse : List (constΓ αΓ βΓ true)) .halt

private def constCfg (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (constΓ αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

/-- Every constant function `fun _ : α ↦ b₀` is computable in polynomial (linear) time on a
two-stack `FinTM2` machine over any finite input alphabet `αΓ`. -/
noncomputable def constComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := constΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := constProg αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some false) u [])) =
          some (constCfg αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some true) [] [])) =
          some (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, constProg, constCfg]
      rw [stepAux_pushRevListStmt, List.reverse_reverse]
      exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (constΓ αΓ βΓ) Bool false Bool false
        (constProg αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (constCfg αΓ βΓ (some false) L [])
        (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (exists_iterate_trans (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

/-- Explicit linear time polynomial `X + 2` of `Turing.constComputableInPolyTime`. -/
@[simp]
lemma constComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (constComputableInPolyTime ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

private def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

private def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

private lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

private def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

private lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

private abbrev filterMapΓ (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

private def filterMapProg (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch Option.isSome
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => transferStmt 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

private def filterMapCfg (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

/-- Every symbolwise `List.filterMap p` operation between finite alphabets `αΓ` and `βΓ` is
computable in linear ($2n + 2$) time on a three-stack `FinTM2` machine. -/
noncomputable def filterMapListComputableInPolyTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := filterMapΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := filterMapProg αΓ βΓ (sampleOpt βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := sampleOpt βΓ
    let prog := filterMapProg αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) L [] [])) =
          some (filterMapCfg αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := sampleOpt_isSome b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u [] [])) =
              some (filterMapCfg αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine exists_iterate_step ?_ ih
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u acc [])) =
              some (filterMapCfg αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine exists_iterate_step ?_ (ih acc)
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine exists_iterate_step ?_ (ih (b :: acc))
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (filterMapΓ αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : filterMapCfg αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt sampleOpt_isSome rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))) =
            filterMapCfg αΓ βΓ none [] [] (L.filterMap p) :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases exists_iterate_trans h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (filterMapΓ αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (filterMapΓ αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none prog (L : List (filterMapΓ αΓ βΓ 0))
        (L.filterMap p : List (filterMapΓ αΓ βΓ 2)) (2 * L.length + 2)
        (filterMapCfg αΓ βΓ (some false) L [] [])
        (filterMapCfg αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

/-- Explicit linear time polynomial `2 * X + 2` of
`Turing.filterMapListComputableInPolyTime`. -/
@[simp]
lemma filterMapListComputableInPolyTime_time (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (filterMapListComputableInPolyTime αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

/-- First Cartesian projection `Prod.fst : α × β → α` is computable in polynomial (linear) time
under `encodeProdList ea eb` over finite alphabets `αΓ` and `βΓ`. -/
noncomputable def fstComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

/-- Explicit linear time polynomial `2 * X + 2` of `Turing.fstComputableInPolyTime`. -/
@[simp]
lemma fstComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (fstComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

/-- Second Cartesian projection `Prod.snd : α × β → β` is computable in polynomial (linear) time
under `encodeProdList ea eb` over finite alphabets `αΓ` and `βΓ`. -/
noncomputable def sndComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

/-- Explicit linear time polynomial `2 * X + 2` of `Turing.sndComputableInPolyTime`. -/
@[simp]
lemma sndComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (sndComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

/-- The identity map is computable in polynomial time over any finite alphabet. -/
theorem computableInPolyTime_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

/-- Every constant map `fun _ : α ↦ b₀` is computable in polynomial time over any finite input
alphabet. -/
theorem computableInPolyTime_const {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨constComputableInPolyTime ea eb b₀⟩

/-- First Cartesian projection `Prod.fst` is computable in polynomial time under
`encodeProdList ea eb`. -/
theorem computableInPolyTime_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨fstComputableInPolyTime ea eb⟩

/-- Second Cartesian projection `Prod.snd` is computable in polynomial time under
`encodeProdList ea eb`. -/
theorem computableInPolyTime_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨sndComputableInPolyTime ea eb⟩

end Computability
