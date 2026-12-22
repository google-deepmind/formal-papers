module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Composition

import all PaperLib.Computability.Complexity.PolynomialTime.Basic

/-!
# Clocked Promise Extension of Polynomial-Time Multi-Stack Computations

This module proves that every polynomial-time algorithm defined on a promise subtype
`{x : α // Q x}` under the restricted encoding `ea ∘ Subtype.val` extends to a total
polynomial-time function on all of `α` agreeing with the original map on every input satisfying
`Q`. Given a `FinTM2` machine `M` computing `f : {x : α // Q x} → List Bool` within polynomial
time bound `M.time`, we precompute the unary step budget `(x, M.time.eval (ea x).length)` and feed
it to a linear-time clocked multi-stack simulator that decrements a unary fuel stack at each
simulated step of `M`, extracts the output stack if `M` halts before fuel exhaustion (or outputs
`[]` on timeout), and drains all internal stacks of `M` before halting cleanly.

## Main declarations

- `Computability.ComputableInPolyTime.exists_total_bool_list_of_subtype`: total `List Bool`-valued
  polynomial-time extension of any polynomial-time promise map on `{x : α // Q x}`.
- `Computability.ComputableInPolyTime.exists_total_bool_of_subtype`: total `Bool`-valued
  polynomial-time extension of any polynomial-time promise predicate on `{x : α // Q x}`.
- `Computability.exists_total_bool_list_pos_unary_witness`: concrete non-vacuity witness extending
  guarded unary quotient replication on `{n : ℕ // 0 < n}` to a total polynomial-time map on `ℕ`.

## References

* Amir Ali Ahmadi, Georgina Hall, *On Approximate Computation of Critical Points*,
  arXiv:2601.21917 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Turing

open Computability StateTransition

private def clockOut {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ) (k₁ : K) (outA : Γ k₁ → Bool) :
    ℕ → TM2.Cfg Γ Λ σ → List Bool
  | _, ⟨none, _, S⟩ => (S k₁).map outA
  | 0, ⟨some _, _, _⟩ => []
  | t + 1, ⟨some l, v, S⟩ => clockOut m k₁ outA t (TM2.stepAux (m l) v S)

private lemma clockOut_eq_of_iterate {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ) (k₁ : K) (outA : Γ k₁ → Bool)
    {s fuel : ℕ} {c c' : TM2.Cfg Γ Λ σ}
    (heval : (flip bind (TM2.step m))^[s] (some c) = some c')
    (hhalt : c'.l = none) (hs : s ≤ fuel) :
    clockOut m k₁ outA fuel c = (c'.stk k₁).map outA := by
  induction s generalizing fuel c with
  | zero =>
    obtain rfl : c = c' := Option.some.inj heval
    rcases c with ⟨_ | l, v, S⟩
    · cases fuel <;> rfl
    · cases hhalt
  | succ s ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at heval
      change (flip bind (TM2.step m))^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · obtain ⟨t, rfl⟩ : ∃ t, fuel = t + 1 := ⟨fuel - 1, by omega⟩
      have hstep : TM2.step m ⟨some l, v, S⟩ = some (TM2.stepAux (m l) v S) := rfl
      rw [iterate_bind_some_step _ s hstep] at heval
      exact ih (fuel := t) heval (by omega)

private abbrev ClockK (K : Type) := K ⊕ Fin 5

private abbrev ClockΛ (Λ : Type) (nK : ℕ) := Λ ⊕ (Fin 5 ⊕ Fin (nK + 1))

private abbrev clockΓ {K : Type} (Γ : K → Type) (αΓ : Type) : ClockK K → Type
  | .inl k => Γ k
  | .inr 0 => αΓ ⊕ Unit
  | .inr 1 => αΓ
  | .inr 2 => Unit
  | .inr 3 | .inr 4 => Bool

private abbrev ClockScratch (αΓ : Type) := Option ((αΓ ⊕ Unit) ⊕ Bool)

private def clockStk {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List (αΓ ⊕ Unit)) (xRev : List αΓ)
    (fuel : ℕ) (outRev out : List Bool) : ∀ k' : ClockK K, List (clockΓ Γ αΓ k')
  | .inl k => ms k
  | .inr 0 => u₀
  | .inr 1 => xRev
  | .inr 2 => List.replicate fuel ()
  | .inr 3 => outRev
  | .inr 4 => out

private def clockCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} {nK : ℕ}
    (l : Option (ClockΛ Λ nK)) (v : σ)
    (ms : ∀ k : K, List (Γ k)) (u₀ : List (αΓ ⊕ Unit)) (xRev : List αΓ)
    (fuel : ℕ) (outRev out : List Bool) :
    TM2.Cfg (clockΓ Γ αΓ) (ClockΛ Λ nK) (σ × ClockScratch αΓ) :=
  ⟨l, (v, none), clockStk ms u₀ xRev fuel outRev out⟩

private def clockProg {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k₀ k₁ : K) (main : Λ) (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (αΓ : Type) (inA : Γ k₀ ≃ αΓ) (outA : Γ k₁ → Bool) (aOpt : Option αΓ) (kl : List K) :
    ClockΛ Λ kl.length → TM2.Stmt (clockΓ Γ αΓ) (ClockΛ Λ kl.length) (σ × ClockScratch αΓ)
  | .inl l =>
    .pop (.inr 2) (fun s o ↦ (s.1, o.map fun u ↦ .inl (.inr u)))
      (.branch (fun s ↦ s.2.isSome)
        (.load (fun s ↦ (s.1, none))
          (liftStmt Sum.inl Sum.inl (some (.inr (.inl 2))) Prod.fst (fun s w ↦ (w, s.2)) (m l)))
        (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inr 0))))
  | .inr (.inl phase) =>
    let goCtrl (i : Fin 5) :
        TM2.Stmt (clockΓ Γ αΓ) (ClockΛ Λ kl.length) (σ × ClockScratch αΓ) :=
      .load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inl i))
    match phase with
    | 0 =>
      match aOpt with
      | none =>
        .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl))
          (.branch (fun s ↦ s.2.isSome) (.push (.inr 2) (fun _ ↦ ()) (goCtrl 0)) (goCtrl 1))
      | some d =>
        .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl))
          (.branch (fun s ↦ s.2.isSome)
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl _)) => true | _ => false)
              (.push (.inr 1)
                (fun s ↦ match s.2 with | some (.inl (.inl a)) => a | _ => d) (goCtrl 0))
              (.push (.inr 2) (fun _ ↦ ()) (goCtrl 0)))
            (goCtrl 1))
    | 1 =>
      match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d =>
        .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl a)))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inl k₀)
              (fun s ↦ inA.symm (match s.2 with | some (.inl (.inl a)) => a | _ => d))
              (goCtrl 1))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 2 =>
      .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inr (outA z)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 3) (fun s ↦ match s.2 with | some (.inr b) => b | _ => false) (goCtrl 2))
          (goCtrl 3))
    | 3 =>
      .pop (.inr 3) (fun _ o ↦ (v₀, o.map Sum.inr))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 4) (fun s ↦ match s.2 with | some (.inr b) => b | _ => false) (goCtrl 3))
          (goCtrl 4))
    | 4 =>
      .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inr u)))
        (.branch (fun s ↦ s.2.isSome)
          (goCtrl 4)
          (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inr 0))))
  | .inr (.inr j) =>
    if hj : j.val < kl.length then
      .pop (.inl kl[j.val]) (fun _ o ↦ (v₀, o.map fun _ ↦ .inr true))
        (.branch (fun s ↦ s.2.isSome)
          (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr (.inr j)))
          (.load (fun _ ↦ (v₀, none))
            (.goto fun _ ↦ .inr (.inr ⟨j.val + 1, Nat.succ_lt_succ hj⟩))))
    else
      .halt

section ClockHelpers

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ αΓ) (outA : Γ k₁ → Bool) (aOpt : Option αΓ) (kl : List K)

private lemma clockStepOne {p : ClockΛ Λ kl.length →
    TM2.Stmt (clockΓ Γ αΓ) (ClockΛ Λ kl.length) (σ × ClockScratch αΓ)}
    {a b : TM2.Cfg (clockΓ Γ αΓ) (ClockΛ Λ kl.length) (σ × ClockScratch αΓ)}
    (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, Nat.zero_le _, rfl⟩

private lemma clockProg_split (u₀ : List (αΓ ⊕ Unit)) (xr : List αΓ) (nr : ℕ)
    (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
        (some (clockCfg (some (.inr (.inl 0))) v₀ (fun _ ↦ []) u₀ xr nr [] [])) =
        some (clockCfg (some (.inr (.inl 1))) v₀ (fun _ ↦ []) []
          ((u₀.filterMap Sum.getLeft?).reverse ++ xr)
          (nr + (u₀.filter Sum.isRight).length) [] []) := by
  rcases ha : aOpt with _ | d
  · induction u₀ generalizing xr nr with
    | nil =>
      exact clockStepOne kl (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons ch cs ih =>
      rcases ch with a | ⟨⟩
      · have h := haOpt a; rw [ha] at h; cases h
      · rw [List.length_cons, Nat.add_right_comm]
        simp only [List.filterMap_cons_none Sum.getLeft?_inr,
          List.filter_cons_of_pos Sum.isRight_inr, List.length_cons]
        rw [show nr + ((cs.filter Sum.isRight).length + 1) =
          (nr + 1) + (cs.filter Sum.isRight).length by omega]
        refine exists_iterate_step ?_ (ih xr (nr + 1))
        exact congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> simp [clockProg, clockCfg, clockStk, TM2.stepAux,
              List.replicate_succ])
  · induction u₀ generalizing xr nr with
    | nil =>
      exact clockStepOne kl (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons ch cs ih =>
      rw [List.length_cons, Nat.add_right_comm]
      rcases ch with a | ⟨⟩
      · simp only [List.filterMap_cons_some Sum.getLeft?_inl, List.reverse_cons,
          List.append_assoc, List.singleton_append,
          List.filter_cons_of_neg (by simp : ¬Sum.isRight (Sum.inl a : αΓ ⊕ Unit))]
        refine exists_iterate_step ?_ (ih (a :: xr) nr)
        exact congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
      · simp only [List.filterMap_cons_none Sum.getLeft?_inr,
          List.filter_cons_of_pos Sum.isRight_inr, List.length_cons]
        rw [show nr + ((cs.filter Sum.isRight).length + 1) =
          (nr + 1) + (cs.filter Sum.isRight).length by omega]
        refine exists_iterate_step ?_ (ih xr (nr + 1))
        exact congrArg some (cfg_ext rfl rfl fun
          | .inl _ => rfl
          | .inr j => by fin_cases j <;> simp [clockProg, clockCfg, clockStk, TM2.stepAux,
              List.replicate_succ])

private lemma clockProg_pushIn (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr : List αΓ) (fuel : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
        (some (clockCfg (some (.inr (.inl 1))) v₀ (Function.update (fun _ ↦ []) k₀ acc)
          [] xr fuel [] [])) =
        some (clockCfg (some (.inl main)) v₀
          (Function.update (fun _ ↦ []) k₀ (xr.reverse.map inA.symm ++ acc))
          [] [] fuel [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil =>
      exact clockStepOne kl (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have h := haOpt a; rw [ha] at h; cases h
  · induction xr generalizing acc with
    | nil =>
      exact clockStepOne kl (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (inA.symm a :: acc))
      exact congrArg some (cfg_ext rfl rfl fun
        | .inl j => by
          by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [clockProg, clockCfg, clockStk, TM2.stepAux, *]
        | .inr j => by fin_cases j <;> rfl)

private lemma clockProg_popOut (v : σ) (S₀ : ∀ k, List (Γ k)) (u : List (Γ k₁))
    (t : ℕ) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
        (some (clockCfg (some (.inr (.inl 2))) v (Function.update S₀ k₁ u) [] [] t acc [])) =
        some (clockCfg (some (.inr (.inl 3))) v₀ (Function.update S₀ k₁ [])
          [] [] t (u.reverse.map outA ++ acc) []) := by
  let p := clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl
  induction u generalizing v acc with
  | nil =>
    refine clockStepOne kl ?_
    change some (TM2.stepAux (p (.inr (.inl 2))) (v, none) _) = _
    dsimp only [p, clockProg, clockCfg, clockStk, TM2.stepAux]
    rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [clockStk, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z zs ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine exists_iterate_step ?_ (ih v₀ (outA z :: acc))
    change some (TM2.stepAux (p (.inr (.inl 2))) (v, none) _) = _
    dsimp only [p, clockProg, clockCfg, clockStk, TM2.stepAux]
    rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [clockStk, *]
      | .inr j => by fin_cases j <;> rfl)

private lemma clockProg_revOut (S₀ : ∀ k, List (Γ k)) (t : ℕ) (u acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
        (some (clockCfg (some (.inr (.inl 3))) v₀ S₀ [] [] t u acc)) =
        some (clockCfg (some (.inr (.inl 4))) v₀ S₀ [] [] t [] (u.reverse ++ acc)) := by
  induction u generalizing acc with
  | nil =>
    exact clockStepOne kl (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b bs ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    refine exists_iterate_step ?_ (ih (b :: acc))
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)

private lemma clockProg_drainFuel (S₀ : ∀ k, List (Γ k)) (t : ℕ) (out : List Bool) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
        (some (clockCfg (some (.inr (.inl 4))) v₀ S₀ [] [] t [] out)) =
        some (clockCfg (some (.inr (.inr 0))) v₀ S₀ [] [] 0 [] out) := by
  induction t with
  | zero =>
    exact clockStepOne kl (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm]
    refine exists_iterate_step ?_ ih
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [clockProg, clockCfg, clockStk, TM2.stepAux,
          List.replicate_succ])

private lemma clockProg_sim {C : ℕ} (hC : ∀ l, (m l).pushBound ≤ C)
    (t : ℕ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) (B₀ : ℕ) (hB₀ : ∀ k, (S k).length ≤ B₀) :
    ∃ S_rem : ∀ k, List (Γ k),
      (∀ k, (S_rem k).length ≤ B₀ + t * C) ∧
      ∃ s ≤ 2 * B₀ + (2 * C + 2) * t + 4,
        (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
          (some (clockCfg (some (.inl l)) v S [] [] t [] [])) =
          some (clockCfg (some (.inr (.inr 0))) v₀ S_rem [] [] 0 []
            (clockOut m k₁ outA t ⟨some l, v, S⟩)) := by
  let p := clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl
  induction t generalizing l v S B₀ with
  | zero =>
    refine ⟨S, fun k ↦ by simpa using hB₀ k, 1, by omega, ?_⟩
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  | succ t ih =>
    have hstk_pop : Function.update (clockStk (αΓ := αΓ) S [] [] (t + 1) [] []) (.inr 2)
        (List.replicate t ()) = clockStk (αΓ := αΓ) S [] [] t [] [] :=
      funext fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl
    have hstep : TM2.step p (clockCfg (some (.inl l)) v S [] [] (t + 1) [] []) =
        some (liftCfg Sum.inl Sum.inl (some (.inr (.inl 2))) (fun w ↦ (w, none))
          (fun S' ↦ clockStk S' [] [] t [] []) (TM2.stepAux (m l) v S)) := by
      change some (TM2.stepAux (p (.inl l)) (v, none) _) = _
      dsimp only [p, clockProg, clockCfg, TM2.stepAux]
      change some (TM2.stepAux _ _ (Function.update (clockStk S [] [] (t + 1) [] []) (.inr 2)
        (List.replicate t ()))) = _
      rw [hstk_pop]
      rw [stepAux_liftStmt (Sum.inl : K → ClockK K) (Sum.inl : Λ → ClockΛ Λ kl.length)
        (some (.inr (.inl 2))) Prod.fst
        (fun s w ↦ (w, s.2)) (fun w ↦ (w, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun S' ↦ clockStk S' [] [] t [] []) (fun _ _ ↦ rfl)
        (fun S' k u ↦ funext fun
          | .inl j => by
            by_cases hj : j = k <;> [subst hj; skip] <;> simp [clockStk, *]
          | .inr j => by fin_cases j <;> rfl)]
    have hlen₁ : ∀ k, ((TM2.stepAux (m l) v S).stk k).length ≤ B₀ + C := fun k ↦
      (TM2.Stmt.length_stepAux_stk_le (m l) v S k).trans (Nat.add_le_add (hB₀ k) (hC l))
    rcases haux : TM2.stepAux (m l) v S with ⟨_ | l₁, v₁, S₁⟩
    · rw [haux] at hstep hlen₁
      dsimp only at hstep hlen₁
      have hself : S₁ = Function.update S₁ k₁ (S₁ k₁) := (Function.update_eq_self k₁ S₁).symm
      have hp2 := clockProg_popOut k₀ k₁ main v₀ m inA outA aOpt kl v₁ S₁ (S₁ k₁) t []
      rw [← hself, List.append_nil] at hp2
      have hp3 := clockProg_revOut k₀ k₁ main v₀ m inA outA aOpt kl
        (Function.update S₁ k₁ []) t ((S₁ k₁).reverse.map outA) []
      have hrev_eq : ((S₁ k₁).reverse.map outA).reverse ++ [] = (S₁ k₁).map outA := by
        simp [← List.map_reverse]
      have hrev_len : ((S₁ k₁).reverse.map outA).length = (S₁ k₁).length := by simp
      rw [hrev_eq, hrev_len] at hp3
      have hp4 := clockProg_drainFuel k₀ k₁ main v₀ m inA outA aOpt kl
        (Function.update S₁ k₁ []) t ((S₁ k₁).map outA)
      rcases exists_iterate_step hstep
        (exists_iterate_trans (exists_iterate_trans hp2 hp3) hp4) with ⟨s, hs, hev⟩
      refine ⟨Function.update S₁ k₁ [], fun k ↦ ?_, s, ?_, ?_⟩
      · by_cases hk : k = k₁
        · subst hk; simp
        · rw [Function.update_of_ne hk, Nat.succ_mul]
          have hk₁ := hlen₁ k
          omega
      · have hk₁ := hlen₁ k₁
        have hmul : t ≤ (2 * C + 2) * t := Nat.le_mul_of_pos_left t (by omega)
        rw [Nat.mul_succ]
        omega
      · simpa only [clockOut, haux] using hev
    · rw [haux] at hstep hlen₁
      dsimp only [liftCfg] at hstep hlen₁
      rcases ih l₁ v₁ S₁ (B₀ + C) hlen₁ with ⟨S_rem, hS_rem, s', hs', hev'⟩
      refine ⟨S_rem, fun k ↦ by have := hS_rem k; rw [Nat.succ_mul]; omega, s' + 1, ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [iterate_bind_some_step _ s' hstep]
        simp only [clockOut, haux]
        exact hev'

private def clearList (ks : List K) (S : ∀ k, List (Γ k)) (k : K) : List (Γ k) :=
  if k ∈ ks then [] else S k

private lemma clockProg_drainOne {j : Fin (kl.length + 1)} (hj : j.val < kl.length)
    (S₀ : ∀ k, List (Γ k)) (u : List (Γ kl[j.val])) (out : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
        (some (clockCfg (some (.inr (.inr j))) v₀
            (Function.update S₀ kl[j.val] u) [] [] 0 [] out)) =
        some (clockCfg (some (.inr (.inr ⟨j.val + 1, Nat.succ_lt_succ hj⟩))) v₀
          (Function.update S₀ kl[j.val] []) [] [] 0 [] out) := by
  let p := clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl
  induction u with
  | nil =>
    refine clockStepOne kl ?_
    change some (TM2.stepAux (p (.inr (.inr j))) (v₀, none) _) = _
    simp only [p, clockProg, hj, ↓reduceDIte, clockCfg, clockStk, TM2.stepAux,
      Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl i => by by_cases hi : i = kl[j.val] <;> [subst hi; skip] <;> simp [clockStk, *]
      | .inr i => by fin_cases i <;> rfl)
  | cons z zs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    refine exists_iterate_step ?_ ih
    change some (TM2.stepAux (p (.inr (.inr j))) (v₀, none) _) = _
    simp only [p, clockProg, hj, ↓reduceDIte, clockCfg, clockStk, TM2.stepAux,
      Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl i => by by_cases hi : i = kl[j.val] <;> [subst hi; skip] <;> simp [clockStk, *]
      | .inr i => by fin_cases i <;> rfl)

private lemma clockProg_drainAll (hkl : ∀ k : K, k ∈ kl) (S : ∀ k, List (Γ k))
    (B : ℕ) (hB : ∀ k, (S k).length ≤ B) (out : List Bool) :
    ∃ s ≤ kl.length * (B + 1) + 1,
      (flip bind (TM2.step (clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl)))^[s]
        (some (clockCfg (some (.inr (.inr 0))) v₀ S [] [] 0 [] out)) =
        some (clockCfg none v₀ (fun _ ↦ []) [] [] 0 [] out) := by
  let p := clockProg k₀ k₁ main v₀ m αΓ inA outA aOpt kl
  have hloop : ∀ (rem j : ℕ) (hj : j ≤ kl.length), j + rem = kl.length →
      ∃ s ≤ rem * (B + 1) + 1,
        (flip bind (TM2.step p))^[s]
          (some (clockCfg (some (.inr (.inr ⟨j, Nat.lt_succ_of_le hj⟩))) v₀
            (clearList (kl.take j) S) [] [] 0 [] out)) =
          some (clockCfg none v₀ (clearList kl S) [] [] 0 [] out) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj hsum
      obtain rfl : j = kl.length := by omega
      rw [Nat.zero_mul, Nat.zero_add, List.take_length]
      refine clockStepOne kl ?_
      change some (TM2.stepAux (p (.inr (.inr ⟨kl.length, _⟩))) (v₀, none) _) = _
      simp [p, clockProg, clockCfg]
    | succ rem ih =>
      intro j hj hsum
      have hj_lt : j < kl.length := by omega
      let cur := clearList (kl.take j) S
      have hcur_eq : cur = Function.update cur kl[j] (cur kl[j]) :=
        (Function.update_eq_self kl[j] cur).symm
      have hcur_len : (cur kl[j]).length ≤ B := by
        dsimp only [cur, clearList]; split_ifs <;> [simp; exact hB kl[j]]
      have htake : kl.take (j + 1) = kl.take j ++ [kl[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]; rfl
      have hnext : Function.update cur kl[j] [] = clearList (kl.take (j + 1)) S := by
        funext k
        by_cases hk : k = kl[j]
        · subst hk
          rw [Function.update_self]
          dsimp only [clearList]
          rw [htake]
          simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
        · rw [Function.update_of_ne hk]
          dsimp only [cur, clearList]
          rw [htake]
          simp only [List.mem_append, List.mem_singleton, hk, or_false]
      have hone := clockProg_drainOne k₀ k₁ main v₀ m inA outA aOpt kl
        (j := ⟨j, Nat.lt_succ_of_le hj⟩) hj_lt cur (cur kl[j]) out
      rw [← hcur_eq, hnext] at hone
      rcases exists_iterate_trans hone (ih (j + 1) (by omega) (by omega)) with ⟨s, hs, hev⟩
      refine ⟨s, hs.trans ?_, hev⟩
      rw [Nat.add_one_mul]; omega
  have h0 : clearList (kl.take 0) S = S := funext fun _ ↦ rfl
  have hend : clearList kl S = fun _ ↦ [] := funext fun k ↦ by simp [clearList, hkl k]
  have hfull := hloop kl.length 0 (Nat.zero_le _) (Nat.zero_add _)
  rw [h0, hend] at hfull
  exact hfull

end ClockHelpers

private noncomputable def clockCoreComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (tm : FinTM2)
    (inA : tm.Γ tm.k₀ ≃ αΓ) (outA : tm.Γ tm.k₁ ≃ Bool) :
    TM2ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ clockOut tm.m tm.k₁ outA p.2 (initList tm ((ea p.1).map inA.invFun))) := by
  let _ := tm.kDecidableEq; let _ := tm.kFin
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin
  let hex := Finite.exists_univ_list tm.K
  let kl : List tm.K := Classical.choose hex
  have hkl : ∀ k : tm.K, k ∈ kl := (Classical.choose_spec hex).2
  let C := tm.stepPushBound
  let A := kl.length * (C + 1) + 2 * C + 6
  let D := kl.length + 7
  let pTime : Polynomial ℕ := Polynomial.C A * Polynomial.X + Polynomial.C D
  let prog := clockProg tm.k₀ tm.k₁ tm.main tm.initialState tm.m αΓ inA outA (sampleOpt αΓ) kl
  let instΓ0 : Fintype (clockΓ tm.Γ αΓ (.inr 0)) := inferInstanceAs (Fintype (αΓ ⊕ Unit))
  refine
    { tm := { K := ClockK tm.K, k₀ := .inr 0, k₁ := .inr 4, Γ := clockΓ tm.Γ αΓ,
              Λ := ClockΛ tm.Λ kl.length, main := .inr (.inl 0),
              σ := tm.σ × ClockScratch αΓ, initialState := (tm.initialState, none),
              Γk₀Fin := instΓ0, m := prog }
      inputAlphabet := Equiv.refl (αΓ ⊕ Unit)
      outputAlphabet := Equiv.refl Bool
      time := pTime
      outputsFun := fun ⟨x, fuel⟩ ↦ ?_ }
  let L := ea x
  let W := encodeProdList ea unaryUnit (x, fuel)
  let inL : List (tm.Γ tm.k₀) := L.map inA.invFun
  let initM := initList tm inL
  let out := clockOut tm.m tm.k₁ outA fuel initM
  have hW_len : W.length = L.length + fuel := by simp [W, L]
  have hp0 := clockProg_split tm.k₀ tm.k₁ tm.main tm.initialState tm.m inA outA
    (sampleOpt αΓ) kl W [] 0 sampleOpt_isSome
  have hW_left : W.filterMap Sum.getLeft? = L := by
    simp [W, L, encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_right : (W.filter Sum.isRight).length = fuel := by
    simp [W, encodeProdList_apply, List.filter_append, List.filter_map, Function.comp_def]
  rw [hW_left, hW_right, List.append_nil, Nat.zero_add] at hp0
  let emptyM : ∀ k : tm.K, List (tm.Γ k) := fun _ ↦ []
  have hstk0 : emptyM = Function.update emptyM tm.k₀ [] :=
    (Function.update_eq_self tm.k₀ emptyM).symm
  change ∃ s ≤ W.length + 1, _ = some (clockCfg _ _ emptyM _ _ _ _ _) at hp0
  rw [hstk0] at hp0
  have hp1 := clockProg_pushIn tm.k₀ tm.k₁ tm.main tm.initialState tm.m inA outA
    (sampleOpt αΓ) kl sampleOpt_isSome L.reverse fuel []
  have hinL_eq : L.reverse.reverse.map inA.symm ++ [] = inL := by simp [inL]
  have hinit_stk : Function.update emptyM tm.k₀ inL = initM.stk :=
    funext fun k ↦ by
      dsimp only [emptyM, initM, initList]
      split_ifs with hk <;> [ (subst hk; simp); simp [hk] ]
  rw [List.length_reverse, hinL_eq, hinit_stk] at hp1
  have hB₀ : ∀ k, (initM.stk k).length ≤ L.length := fun k ↦
    (length_initList_stk_le tm inL k).trans (by simp [inL])
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step prog))^[s]
        (some (clockCfg (some (.inr (.inl 0))) tm.initialState (fun _ ↦ []) W [] 0 [] [])) =
        some (clockCfg none tm.initialState (fun _ ↦ []) [] [] 0 [] out) := by
    rcases clockProg_sim tm.k₀ tm.k₁ tm.main tm.initialState tm.m inA outA (sampleOpt αΓ) kl
      tm.pushBound_le_stepPushBound fuel tm.main tm.initialState initM.stk L.length hB₀ with
      ⟨S_rem, hS_rem, s_sim, hs_sim, hp2⟩
    have hinit_eq : (⟨some tm.main, tm.initialState, initM.stk⟩ : TM2.Cfg tm.Γ tm.Λ tm.σ) =
        initM := rfl
    rw [hinit_eq] at hp2
    have hp3 := clockProg_drainAll tm.k₀ tm.k₁ tm.main tm.initialState tm.m inA outA
      (sampleOpt αΓ) kl hkl S_rem (L.length + fuel * C) hS_rem out
    change s_sim ≤ 2 * L.length + (2 * C + 2) * fuel + 4 at hs_sim
    rcases exists_iterate_trans (exists_iterate_trans hp0 hp1)
      (exists_iterate_trans ⟨s_sim, hs_sim, hp2⟩ hp3) with ⟨s, hs, htot⟩
    refine ⟨s, hs.trans ?_, htot⟩
    have hW1 : L.length ≤ W.length := by omega
    have hW2 : fuel ≤ W.length := by omega
    have hsim1 : (2 * C + 2) * fuel ≤ (2 * C + 2) * W.length := Nat.mul_le_mul_left _ hW2
    have hBend : L.length + fuel * C ≤ (C + 1) * W.length := by
      rw [Nat.add_comm C 1, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hW1 (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left C hW2)
    have hdr : kl.length * (L.length + fuel * C + 1) ≤
        kl.length * (C + 1) * W.length + kl.length := by
      calc kl.length * (L.length + fuel * C + 1)
        _ ≤ kl.length * ((C + 1) * W.length + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hBend 1)
        _ = kl.length * (C + 1) * W.length + kl.length := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have hAW : A * W.length =
        kl.length * (C + 1) * W.length + (2 * C + 2) * W.length + 4 * W.length := by
      change (kl.length * (C + 1) + 2 * C + 6) * W.length = _
      rw [show kl.length * (C + 1) + 2 * C + 6 =
        (kl.length * (C + 1) + (2 * C + 2)) + 4 by omega, Nat.add_mul, Nat.add_mul]
    simp only [pTime, D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [hAW]
    omega
  have hmi : List.map (Equiv.refl (αΓ ⊕ Unit)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun out = out := List.map_id out
  dsimp only [id_eq]
  change TM2OutputsInTime _ (List.map _ W) (some (List.map _ out)) _
  rw [hmi, hmo]
  exact @outputsInTimeOfExists (ClockK tm.K) _ _ (.inr 0) (.inr 4) (clockΓ tm.Γ αΓ) instΓ0
    (ClockΛ tm.Λ kl.length) _ (.inr (.inl 0)) (tm.σ × ClockScratch αΓ) _
    (tm.initialState, none) prog W out (pTime.eval W.length)
    (clockCfg (some (.inr (.inl 0))) tm.initialState (fun _ ↦ []) W [] 0 [] [])
    (clockCfg none tm.initialState (fun _ ↦ []) [] [] 0 [] out)
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

open Turing

/-- Every polynomial-time `List Bool`-valued algorithm defined on a promise subtype
`{x : α // Q x}` under the restricted encoding `ea ∘ Subtype.val` extends to a total
polynomial-time computable function `F : α → List Bool` on all of `α` satisfying
`F x = f ⟨x, hx⟩` whenever `Q x` holds. -/
theorem ComputableInPolyTime.exists_total_bool_list_of_subtype
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {Q : α → Prop}
    {f : {x : α // Q x} → List Bool}
    (hf : ComputableInPolyTime (ea ∘ Subtype.val) (id : List Bool → List Bool) f) :
    ∃ F : α → List Bool,
      ComputableInPolyTime ea (id : List Bool → List Bool) F ∧
      ∀ (x : α) (hx : Q x), F x = f ⟨x, hx⟩ := by
  let _ := Fintype.ofFinite αΓ
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  let F : α → List Bool := fun x ↦
    clockOut M.tm.m M.tm.k₁ M.outputAlphabet (M.time.eval (ea x).length)
      (initList M.tm ((ea x).map M.inputAlphabet.invFun))
  have hprep : ComputableInPolyTime ea (encodeProdList ea unaryUnit)
      (fun x ↦ (x, M.time.eval (ea x).length)) :=
    (computableInPolyTime_id ea).prodMk (computableInPolyTime_evalPoly_unary ea M.time)
  have hcore : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ clockOut M.tm.m M.tm.k₁ M.outputAlphabet p.2
        (initList M.tm ((ea p.1).map M.inputAlphabet.invFun))) :=
    ⟨clockCoreComputableInPolyTime ea M.tm M.inputAlphabet M.outputAlphabet⟩
  refine ⟨F, hprep.comp hcore, fun x hx ↦ ?_⟩
  have hout := M.outputsFun ⟨x, hx⟩
  have heq := clockOut_eq_of_iterate M.tm.m M.tm.k₁ M.outputAlphabet
    hout.evals_in_steps rfl hout.steps_le_m
  dsimp only [F, Function.comp_apply, id_eq] at heq ⊢
  rw [heq]
  simp [haltList]

/-- Every polynomial-time `Bool`-valued algorithm defined on a promise subtype `{x : α // Q x}`
under the restricted encoding `ea ∘ Subtype.val` extends to a total polynomial-time computable
predicate `F : α → Bool` on all of `α` satisfying `F x = f ⟨x, hx⟩` whenever `Q x` holds. -/
theorem ComputableInPolyTime.exists_total_bool_of_subtype
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {Q : α → Prop}
    {f : {x : α // Q x} → Bool}
    (hf : ComputableInPolyTime (ea ∘ Subtype.val) encodeBool f) :
    ∃ F : α → Bool,
      ComputableInPolyTime ea encodeBool F ∧
      ∀ (x : α) (hx : Q x), F x = f ⟨x, hx⟩ := by
  rcases (hf.comp computableInPolyTime_list_encodeBool_to_list).exists_total_bool_list_of_subtype
    with ⟨F', hF'P, hF'eq⟩
  refine ⟨fun x ↦ (F' x).headD false, hF'P.comp computableInPolyTime_list_headD, fun x hx ↦ ?_⟩
  dsimp only
  rw [hF'eq x hx]
  rfl

/-- Concrete non-vacuity witness for `ComputableInPolyTime.exists_total_bool_list_of_subtype`: the
guarded unary quotient-replication map `n ↦ List.replicate (12 / n.1) true` on `{n : ℕ // 0 < n}`
extends to a total polynomial-time function `F : ℕ → List Bool` under `unaryUnit` agreeing with
`List.replicate (12 / n) true` for all `0 < n` (in particular at `n = 3` and `n = 4`). -/
theorem exists_total_bool_list_pos_unary_witness :
    ∃ F : ℕ → List Bool,
      ComputableInPolyTime unaryUnit (id : List Bool → List Bool) F ∧
      (∀ n : ℕ, 0 < n → F n = List.replicate (12 / n) true) ∧
      F 3 = [true, true, true, true] ∧
      F 4 = [true, true, true] := by
  let eaPos : {n : ℕ // 0 < n} → List Unit := unaryUnit ∘ Subtype.val
  have hval : ComputableInPolyTime eaPos unaryUnit Subtype.val :=
    (computableInPolyTime_id (id : List Unit → List Unit)).reencode fun _ ↦ rfl
  have hquot : ComputableInPolyTime eaPos unaryUnit (fun n : {n : ℕ // 0 < n} ↦ 12 / n.val) :=
    ((computableInPolyTime_const eaPos unaryUnit 12).prodMk hval).comp
      computableInPolyTime_div_unary
  have hf : ComputableInPolyTime eaPos (id : List Bool → List Bool)
      (fun n : {n : ℕ // 0 < n} ↦ List.replicate (12 / n.val) true) :=
    (hquot.prodMk (computableInPolyTime_const eaPos encodeBool true)).comp
      computableInPolyTime_list_replicate
  rcases hf.exists_total_bool_list_of_subtype with ⟨F, hFP, hFeq⟩
  exact ⟨F, hFP, fun n hn ↦ hFeq n hn, by simpa using hFeq 3 (by omega),
    by simpa using hFeq 4 (by omega)⟩

end Computability
