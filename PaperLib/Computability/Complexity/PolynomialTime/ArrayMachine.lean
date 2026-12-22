module

public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.Complexity.KarpReduction.Basic

/-!
# Finite-Alphabet Polynomial-Time Combinator Toolkit and Bounded Unary Iteration

Reusable combinators for `Computability.ComputableInPolyTime` and `Turing.TM2ComputableInPolyTime`
over strictly finite stack alphabets (`∀ k, Finite (tm.Γ k)`): cross-encoding $\mathrm{NP}$-hardness
transfer, unary arithmetic and comparisons, Boolean/conditional combinators, `List Bool` primitives,
and bounded unary iteration with polynomial state-size bounds.

## Main declarations

- **$\mathrm{NP}$-hardness transfer & `InP`/`InNP`**: `Computability.IsNPHard.of_manyOneReducible`,
  `IsNPHard.of_retract_manyOneReducible`, `IsNPHard.of_subset_manyOneReducible`,
  `InP.of_bool_computableInPolyTime`, `InNP.inter_inP`.
- **Combinators**: `ComputableInPolyTime.of_eq`, `.reencode`, `computableInPolyTime_filterMap`,
  `computableInPolyTime_map`, `.not`, `.and`, `.or`, `.beq_bool`, `.ite`.
- **Unary arithmetic**: `Computability.unaryUnit`, `computableInPolyTime_length`, `_add_unary`,
  `_mul_unary`, `_sub_unary`, `_succ_unary`, `_le_unary`, `_lt_unary`, `_eq_unary`,
  `_evalPoly_unary`, `_div_unary`, `_mod_unary`, `_isqrt_unary`.
- **`List Bool` primitives**: `computableInPolyTime_list_encodeBool_to_list`, `_append`, `_cons`,
  `_headD`, `_tail`, `_reverse`, `_replicate`, `_getD`, `_set`.
- **Bounded unary iteration**: `Computability.iterUnary`, `ComputableInPolyTime.iterate_unary`,
  `.exists_lt`, `.forall_lt`, `.count_lt`, `.build_bool_list`, `.build_flatMap_bool`.
- **Witnesses**: `computableInPolyTime_sq_unary`, `inP_isSquare_unary`,
  `exists_inP_isSquare_witness`.

## References

* Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy*, arXiv:1408.2812 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Unary encoding and bounded forward iteration definitions -/

/-- Canonical unary encoding of natural numbers as lists of `Unit` tokens of length `n`. -/
def unaryUnit (n : ℕ) : List Unit := List.replicate n ()

lemma unaryUnit_def (n : ℕ) : unaryUnit n = List.replicate n () := by rfl

@[simp, grind =] lemma length_unaryUnit (n : ℕ) : (unaryUnit n).length = n := by simp [unaryUnit]

@[simp, grind =] lemma unaryUnit_zero : unaryUnit 0 = [] := by rfl

@[simp, grind =] lemma unaryUnit_succ (n : ℕ) : unaryUnit (n + 1) = () :: unaryUnit n := by rfl

/-- Bounded forward unary iteration: starting from `init x`, repeatedly applies
`step ((x, k), s)` for `k = 0, 1, ..., n - 1`. -/
def iterUnary {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), iterUnary step init x k)

lemma iterUnary_def {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) (n : ℕ) :
    iterUnary step init x n =
      match n with | 0 => init x | k + 1 => step ((x, k), iterUnary step init x k) := by
  cases n <;> rfl

@[simp, grind =] lemma iterUnary_zero {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : iterUnary step init x 0 = init x := by rfl

@[simp, grind =] lemma iterUnary_succ {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    iterUnary step init x (k + 1) = step ((x, k), iterUnary step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

private lemma stepOne {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, Nat.zero_le _, rfl⟩

private lemma stepTrans {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  exists_iterate_step h ht

/-! ### Finite-alphabet `FinTM2` primitives: `select`, `headD`, `reverse`, `tail` -/

private abbrev selectΓ (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

private def pickBranch {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

private def selectProg (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (pickBranch s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (pickBranch s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => transferStmt 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

private def selectCfg (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

private noncomputable def selectListComputableInPolyTime (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (encodeProdList encodeBool (encodeProdList (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := selectΓ βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := selectProg βΓ (sampleOpt βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := sampleOpt βΓ; let prog := selectProg βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : encodeProdList encodeBool (encodeProdList id id) (b, (y₁, y₂)) = L := by
      simp [encodeProdList_apply, encodeBool, L, rest]
    have hstep0 : TM2.step prog (selectCfg βΓ (some 0) false L [] []) =
        some (selectCfg βΓ (some 1) b rest [] []) :=
      congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (pickBranch b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
        pickBranch, Function.comp_def]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 0) false L [] [])) =
          some (selectCfg βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := sampleOpt_isSome x
            rw [show sampleOpt βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) fl u [] [])) =
              some (selectCfg βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine stepOne ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [List.length_cons, Nat.add_right_comm]
            refine stepTrans (ih false) ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases exists_iterate_step hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) b u acc [])) =
              some (selectCfg βΓ (some 2) false []
                ((u.filterMap (pickBranch b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine stepOne ?_; change some (TM2.stepAux (prog 1) (b, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpx : pickBranch b x with _ | y
            · simp only [List.filterMap_cons_none hpx]; refine stepTrans (ih acc) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
                List.singleton_append]; refine stepTrans (ih (y :: acc)) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (selectΓ βΓ k) := fun _ ↦ []
        rw [show selectCfg βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt sampleOpt_isSome rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            selectCfg βΓ none false [] [] (if b then y₁ else y₂)
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases exists_iterate_step hstep0 (exists_iterate_trans h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact List.length_filterMap_le (pickBranch b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (selectΓ βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := List.map_id _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (selectΓ βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) prog L (if b then y₁ else y₂)
      (2 * L.length + 3) (selectCfg βΓ (some 0) false L [] [])
      (selectCfg βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

private noncomputable def mkBoolTM2 {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (prog : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step prog))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := prog }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C c
  outputsFun L := by
    have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (fun _ ↦ Bool) Λ main (Option Bool) none prog L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

private def headDBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

private noncomputable def headDBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  mkBoolTM2 false headDBoolProg 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step headDBoolProg))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step headDBoolProg (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases exists_iterate_step h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

private def revBoolProg : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => transferStmt false true id id id none () none (some false)

private noncomputable def reverseBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  mkBoolTM2 () revBoolProg 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := exists_iterate_transferStmt revBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [List.map_id, List.append_nil] at htr
    rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (Function.update (Function.update e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

private def revTailBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => transferStmt false true id id id none true none (some false)

private noncomputable def revTailBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  mkBoolTM2 false revTailBoolProg 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step revTailBoolProg ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := exists_iterate_transferStmt revTailBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [List.map_id, List.append_nil,
      show (Function.update (Function.update e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases exists_iterate_step h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

/-! ### Bounded unary iteration core machine (`FinTM2`, strictly finite alphabets) -/

private abbrev IterK (K : Type) := K ⊕ Fin 8

private abbrev IterΛ (Λ : Type) := Λ ⊕ Fin 11

private abbrev iterΓ {K : Type} (Γ : K → Type) (αΓ : Type) : IterK K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

private abbrev IterScratch (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

private def iterStk {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : IterK K, List (iterΓ Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

private def iterCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (IterΛ Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), iterStk ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

private def iterProg {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    IterΛ Λ → TM2.Stmt (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀))
  | .inl l => liftStmt Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
  | .inr l =>
    let go (i : Fin 11) := TM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

section IterHelpers
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (progM : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

private lemma iterProg_split (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (IterΛ Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hbo : ∀ b cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact stepOne (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact exists_iterate_step (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hbo b cs xr nr sr) (ih xr nr (b :: sr))

private lemma iterProg_push_state (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (iterCfg k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    exact stepTrans (ih (inA.symm (.inr b) :: acc)) (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
      | .inr j => by fin_cases j <;> rfl))

private lemma iterProg_dup_idx (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    exact stepTrans hrec (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

private lemma iterProg_rest_idx (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    exact stepTrans (ih (i + 1)) (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

private lemma iterProg_dup_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      exact stepTrans (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (cfg_ext rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

private lemma iterProg_rest_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (a :: xr)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

private lemma iterProg_collect_out (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine stepOne ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine stepTrans (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)

private lemma iterProg_cleanup (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (IterΛ Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, iterProg, iterCfg, iterStk, TM2.stepAux,
            List.replicate_succ]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (b :: acc)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases exists_iterate_trans (exists_iterate_trans (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

private lemma iterProg_prep_step (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hp2 := iterProg_push_state k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := iterProg_dup_idx k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := iterProg_rest_idx k₀ k₁ main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := iterProg_dup_x k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := iterProg_rest_x k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases exists_iterate_step hs1 (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
    (exists_iterate_trans hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end IterHelpers

private noncomputable def iterCoreComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ encodeProdList (encodeProdList ea Computability.unaryUnit)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ iterUnary step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let prog := iterProg k₀ k₁ main v₀ pm αΓ inA outA (sampleOpt αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  refine
    { tm := { K := IterK Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := iterΓ Mstep.tm.Γ αΓ,
              Λ := IterΛ Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := prog }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := encodeProdList (encodeProdList ea Computability.unaryUnit)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.length_unaryUnit]; omega
  have hS_mono : ∀ j ≤ B, (iterUnary step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.monotone_eval_nat (by change L.length ≤ W.length; omega))
  have hp0 := iterProg_split k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ) W [] 0 [] sampleOpt_isSome
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (iterUnary step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := iterUnary step init x k; let sk1 := iterUnary step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := iterProg_prep_step k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      sampleOpt_isSome L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, encodeProdList_apply, Computability.unaryUnit, List.map_append,
        List.map_map, Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (iterΓ Mstep.tm.Γ αΓ k') :=
      fun S ↦ iterStk S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show iterCfg k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, initM, initList, iterCfg, iterStk, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, iterate_liftStmt Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, iterStk]
            · rw [Function.update_of_ne (a := (Sum.inl j' : IterK Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, iterStk, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ iterΓ Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        prog (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        iterCfg k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, haltM, haltList, iterCfg, iterStk, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := iterProg_collect_out k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases exists_iterate_trans (exists_iterate_trans hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (encodeProdList (encodeProdList ea Computability.unaryUnit)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.monotone_eval_nat ?_
      simp only [length_encodeProdList, Computability.length_unaryUnit, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (iterUnary step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases exists_iterate_trans (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := iterProg_cleanup k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
    L.reverse B (iterUnary step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step prog))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B)) := by
    rcases exists_iterate_trans (exists_iterate_trans hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (iterUnary step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  let instΓ0 : Fintype (iterΓ Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun (iterUnary step init x B) =
      iterUnary step init x B := List.map_id _
  dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
  exact @outputsInTimeOfExists (IterK Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (iterΓ Mstep.tm.Γ αΓ) instΓ0 (IterΛ Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) prog
    W (iterUnary step init x B) (pTime.eval W.length)
    (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-! ### Extensionality, re-encoding, Boolean, and conditional combinators -/

/-- Extensionality for `ComputableInPolyTime`. -/
theorem ComputableInPolyTime.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : ComputableInPolyTime ea eb f) (h : ∀ x, f x = g x) :
    ComputableInPolyTime ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

/-- Re-encoding transfer: if `g : List αΓ → List βΓ` is computable in polynomial time under `id`
and satisfies `eb (f x) = g (ea x)`, then `f` is computable in polynomial time under `(ea, eb)`. -/
theorem ComputableInPolyTime.reencode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

/-- Every symbolwise `List.filterMap p` between finite alphabets is computable in poly time. -/
theorem computableInPolyTime_filterMap {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  exact ⟨Turing.filterMapListComputableInPolyTime αΓ βΓ p⟩

/-- Every symbolwise `List.map g` between finite alphabets is computable in polynomial time. -/
theorem computableInPolyTime_map {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
  (computableInPolyTime_filterMap (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

/-- Closure of `ComputableInPolyTime` under Boolean negation. -/
theorem ComputableInPolyTime.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.notComputableInPolyTime⟩

/-- Closure of `ComputableInPolyTime` under Boolean conjunction. -/
theorem ComputableInPolyTime.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.andComputableInPolyTime⟩

/-- Closure of `ComputableInPolyTime` under Boolean disjunction. -/
theorem ComputableInPolyTime.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.orComputableInPolyTime⟩

/-- Closure of `ComputableInPolyTime` under Boolean equality (`==`). -/
theorem ComputableInPolyTime.beq_bool {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x == g x) :=
  (hf.prodMk hg).comp ⟨Turing.binaryBoolComputableInPolyTime (fun a b ↦ a == b)⟩

/-- Closure of `ComputableInPolyTime` under Boolean-guarded conditionals
(`if c x then f x else g x`) into any finite target alphabet `βΓ`. -/
theorem ComputableInPolyTime.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : ComputableInPolyTime ea eb f)
    (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  rcases computableInPolyTime_iff.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.selectListComputableInPolyTime βΓ
  let Msel : Turing.TM2ComputableInPolyTime (encodeProdList encodeBool (encodeProdList eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact computableInPolyTime_iff.mpr ⟨Mp.comp Msel⟩

/-! ### Cross-encoding `IsNPHard` transfer and `InP`/`InNP` helpers -/

/-- Same-encoding upward transfer of `IsNPHard` along a polynomial-time many-one reduction. -/
theorem IsNPHard.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (hHard : IsNPHard ea L₁) (hRed : PolyTimeManyOneReducible ea ea L₁ L₂) : IsNPHard ea L₂ :=
  fun L' hL' ↦ (hHard L' hL').trans hRed

/-- Cross-encoding `IsNPHard` transfer along a polynomial-time retract pair `(embed, retract)` and
a polynomial-time many-one reduction `L₁ ≤_m^p L₂`. -/
theorem IsNPHard.of_retract_manyOneReducible
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hHard : IsNPHard ea L₁) (hRed : PolyTimeManyOneReducible ea eb L₁ L₂)
    (embed : β → α) (retract : α → β)
    (hembed : ComputableInPolyTime eb ea embed) (hretract : ComputableInPolyTime ea eb retract)
    (hinv : ∀ y, retract (embed y) = y) : IsNPHard eb L₂ := by
  intro L' hL'
  have hNP : InNP ea (retract ⁻¹' L') :=
    InNP.of_manyOneReducible ⟨retract, hretract, fun _ ↦ Iff.rfl⟩ hL'
  have hEmb : PolyTimeManyOneReducible eb ea L' (retract ⁻¹' L') :=
    ⟨embed, hembed, fun y ↦ by simp [hinv y]⟩
  exact hEmb.trans ((hHard (retract ⁻¹' L') hNP).trans hRed)

/-- Subtype-restricted `IsNPHard` transfer along a polynomial-time retraction `retract : α → S`. -/
theorem IsNPHard.of_subset_manyOneReducible
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : Set α} {L₁ : Set α} {L₂ : Set S}
    (hHard : IsNPHard ea L₁) (hRed : PolyTimeManyOneReducible ea (ea ∘ Subtype.val) L₁ L₂)
    (retract : α → S) (hretract : ComputableInPolyTime ea (ea ∘ Subtype.val) retract)
    (hinv : ∀ y : S, retract y.val = y) : IsNPHard (ea ∘ Subtype.val) L₂ :=
  hHard.of_retract_manyOneReducible hRed Subtype.val retract
    ((computableInPolyTime_id (id : List αΓ → List αΓ)).reencode fun _ ↦ rfl) hretract hinv

/-- Every polynomial-time computable Boolean predicate decides its truth set in `InP`. -/
theorem InP.of_bool_computableInPolyTime {α αΓ : Type} {ea : α → List αΓ}
    (d : α → Bool) (hd : ComputableInPolyTime ea encodeBool d) : InP ea {x : α | d x = true} :=
  ⟨d, fun _ ↦ Iff.rfl, hd⟩

/-- Intersecting a language in `InNP` with a language in `InP` remains in `InNP`. -/
theorem InNP.inter_inP {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InNP ea L₁) (h₂ : InP ea L₂) : InNP ea (L₁ ∩ L₂) := by
  rcases h₁ with ⟨q, V, hVP, hVL⟩; rcases h₂ with ⟨d, hdL, hdP⟩
  rcases computableInPolyTime_iff.mp hdP with ⟨Md⟩
  let _ := Md.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Md.inputAlphabet
  refine ⟨q, fun p ↦ V p && d p.1, hVP.and (pfst.comp hdP), fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, hVL x, hdL x, Bool.and_eq_true]
  exact ⟨fun ⟨⟨w, hw, hV⟩, hd⟩ ↦ ⟨w, hw, hV, hd⟩, fun ⟨w, hw, hV, hd⟩ ↦ ⟨⟨w, hw, hV⟩, hd⟩⟩

/-! ### Basic unary arithmetic, comparisons, and `List Bool` primitives -/

/-- Computing encoding length `x ↦ (ea x).length` in unary is polynomial-time computable. -/
theorem computableInPolyTime_length {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.lengthUnaryComputableInPolyTime ea⟩

/-- Unary addition `(a, b) ↦ a + b` is computable in polynomial time. -/
theorem computableInPolyTime_add_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 + p.2) :=
  ⟨Turing.addUnaryComputableInPolyTime⟩

/-- Unary multiplication `(a, b) ↦ a * b` is computable in polynomial time. -/
theorem computableInPolyTime_mul_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 * p.2) :=
  ⟨Turing.mulUnaryComputableInPolyTime⟩

/-- Unary successor `n ↦ n + 1` is computable in polynomial time. -/
theorem computableInPolyTime_succ_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.succ :=
  (((computableInPolyTime_id unaryUnit).prodMk (pconst 1)).comp
    computableInPolyTime_add_unary).of_eq fun _ ↦ rfl

/-- Evaluating any fixed polynomial `q` at the input length in unary is computable in poly time. -/
theorem computableInPolyTime_evalPoly_unary {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (q : Polynomial ℕ) : ComputableInPolyTime ea unaryUnit (fun x ↦ q.eval (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.evalPolyUnary ea q⟩

private lemma replicate_const (b : Bool) :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
  (computableInPolyTime_map (fun _ : Unit ↦ b)).reencode fun n ↦ by simp [unaryUnit]

/-- Unary less-or-equal comparison `(a, b) ↦ decide (a ≤ b)` is computable in polynomial time. -/
theorem computableInPolyTime_le_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((pfst.comp (replicate_const true)).prodMk psnd).comp
    ⟨Turing.unaryLeCompareComputableInPolyTime⟩).of_eq fun ⟨_, _⟩ ↦ by simp

/-- Unary strict less-than comparison `(a, b) ↦ decide (a < b)` is computable in polynomial time. -/
theorem computableInPolyTime_lt_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((pfst.comp computableInPolyTime_succ_unary).prodMk psnd).comp
    computableInPolyTime_le_unary).of_eq fun ⟨_, _⟩ ↦ rfl

/-- Unary equality test `(a, b) ↦ decide (a = b)` is computable in polynomial time. -/
theorem computableInPolyTime_eq_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_unary.and
    ((psnd.prodMk pfst).comp computableInPolyTime_le_unary)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

/-- Singleton embedding `b ↦ [b]` from `encodeBool` to `id : List Bool → List Bool`. -/
theorem computableInPolyTime_list_encodeBool_to_list :
    ComputableInPolyTime encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- List append `(L₁, L₂) ↦ L₁ ++ L₂` on `List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_list_append :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 ++ p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, Function.comp_def]

/-- List cons `(b, L) ↦ b :: L` on `Bool × List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_list_cons :
    ComputableInPolyTime (encodeProdList encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, encodeBool, Function.comp_def]

/-- Head-with-default `L ↦ L.headD false` on `List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_list_headD :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.headDBoolComputableInPolyTime⟩

/-- List reversal `List.reverse` on `List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_list_reverse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.reverseBoolComputableInPolyTime⟩

/-- List tail `List.tail` on `List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_list_tail :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.revTailBoolComputableInPolyTime⟩
  exact (hrt.comp computableInPolyTime_list_reverse).of_eq fun L ↦ by simp

/-- Replication `(n, b) ↦ List.replicate n b` is computable in polynomial time. -/
theorem computableInPolyTime_list_replicate :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBool) (id : List Bool → List Bool)
      (fun p ↦ List.replicate p.1 p.2) :=
  (ComputableInPolyTime.ite psnd (pfst.comp (replicate_const true))
    (pfst.comp (replicate_const false))).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl

/-! ### Bounded unary iteration theorem and high-level corollaries -/

/-- Bounded unary iteration combinator: if `bound`, `init`, and `step` are computable in polynomial
time and every intermediate state `iterUnary step init x j` (`j ≤ bound x`) has length bounded by
`S.eval (ea x).length` for `S : Polynomial ℕ`, then `iterUnary step init x (bound x)` is in FP. -/
theorem ComputableInPolyTime.iterate_unary {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary step init x (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  rcases computableInPolyTime_iff.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : ComputableInPolyTime ea ea' id := by
    rcases computableInPolyTime_iff.mp
      (((computableInPolyTime_id ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact computableInPolyTime_iff.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.iterCoreComputableInPolyTime bound init Mstep S hS⟩

/-- Bounded existential quantification over `0, ..., bound x - 1` is computable in poly time. -/
theorem ComputableInPolyTime.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, iterUnary step (fun _ ↦ [false]) x k =
      [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  have hiter := hbound.iterate_unary (pconst [false]) (step := step)
    (((psnd.comp computableInPolyTime_list_headD).or (pfst.comp hP)).comp
      computableInPolyTime_list_encodeBool_to_list)
    (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl

/-- Bounded universal quantification over `0, ..., bound x - 1` is computable in polynomial time. -/
theorem ComputableInPolyTime.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]

/-- Bounded counting `((List.range (bound x)).filter (fun i ↦ P (x, i))).length` in unary. -/
theorem ComputableInPolyTime.count_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (iterUnary step (fun _ ↦ []) x k).length =
      ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterUnary_succ]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst []) (step := step)
    (ComputableInPolyTime.ite (pfst.comp hP)
      (((pconst true).prodMk psnd).comp computableInPolyTime_list_cons) psnd) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [List.length_range]; exact hj.trans (by simpa [length_unaryUnit] using hB x))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

/-- Building a Boolean list `(List.range (bound x)).map (fun i ↦ f (x, i))` in poly time. -/
theorem ComputableInPolyTime.build_bool_list {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).map (fun i ↦ f (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ f p.1 :: p.2
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      ((List.range k).map (fun i ↦ f (x, i))).reverse := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst []) (step := step)
    (((pfst.comp hf).prodMk psnd).comp computableInPolyTime_list_cons) B fun x j hj ↦ by
    rw [hinv x j]; simp only [List.length_reverse, List.length_map, List.length_range]
    exact hj.trans (by simpa [length_unaryUnit] using hB x)
  exact (hiter.comp computableInPolyTime_list_reverse).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x), List.reverse_reverse]

/-- Building `(List.range (bound x)).flatMap (fun i ↦ f (x, i))` in polynomial time (chunk lengths
are automatically polynomially bounded by `hf.exists_output_length_poly`). -/
theorem ComputableInPolyTime.build_flatMap_bool {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ f (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ f p.1
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      (List.range k).flatMap (fun i ↦ f (x, i)) := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x →
      ((List.range j).flatMap (fun i ↦ f (x, i))).length ≤ j * C.eval (ea x).length := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
      have h1 := ih (by omega)
      have hbf := hBf (x, j); simp only [id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbi : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
      rw [Nat.add_one_mul]; omega
  exact (hbound.iterate_unary (pconst []) (step := step)
    ((psnd.prodMk (pfst.comp hf)).comp computableInPolyTime_list_append) (Bb * C) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_mul]
      exact (hlen x j hj).trans (Nat.mul_le_mul_right _
        (hj.trans (by simpa [length_unaryUnit] using hBb x)))).of_eq fun x ↦ hinv x (bound x)

/-! ### Derived `List Bool` (`getD`, `set`) and unary arithmetic (`sub`, `div`, `mod`, `isqrt`) -/

/-- Unary truncated subtraction `(a, b) ↦ a - b` is computable in polynomial time. -/
theorem computableInPolyTime_sub_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, iterUnary step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
  have hiter := psnd.iterate_unary (ea := enc) (init := init) (step := step)
    (pfst.comp (replicate_const true)) (psnd.comp computableInPolyTime_list_tail) Polynomial.X
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        length_encodeProdList, length_unaryUnit]; omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp

/-- Indexed read `(L, i) ↦ L.getD i false` on `List Bool × ℕ` is computable in polynomial time. -/
theorem computableInPolyTime_list_getD :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, iterUnary step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := psnd.iterate_unary (ea := enc) (step := step) pfst
    (psnd.comp computableInPolyTime_list_tail) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        length_encodeProdList, id_eq, length_unaryUnit]; omega
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L

/-- Indexed write `((L, i), b) ↦ L.set i b` on `(List Bool × ℕ) × Bool` is computable in poly
time. -/
theorem computableInPolyTime_list_set :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool)
      (id : List Bool → List Bool) (fun p ↦ p.1.1.set p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : (List Bool × ℕ) × Bool ↦ p.1.1.length) :=
    (pfst.comp pfst).comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hf : ComputableInPolyTime (encodeProdList enc0 unaryUnit) encodeBool
      (fun q : ((List Bool × ℕ) × Bool) × ℕ ↦
        if decide (q.2 = q.1.1.2) then q.1.2 else q.1.1.1.getD q.2 false) :=
    ComputableInPolyTime.ite
      ((psnd.prodMk ((pfst.comp pfst).comp psnd)).comp computableInPolyTime_eq_unary)
      (pfst.comp psnd)
      ((((pfst.comp pfst).comp pfst).prodMk psnd).comp computableInPolyTime_list_getD)
  refine (hbound.build_bool_list hf).of_eq fun ⟨⟨L, i⟩, b⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun j h _ ↦ ?_
  simp only [List.length_map, List.length_range] at h
  simp only [List.getElem_map, List.getElem_range, List.getElem_set]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, show i ≠ j from Ne.symm hji, List.getElem?_eq_getElem h]

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Unary integer division `(a, b) ↦ a / b` (with Lean's totalized `a / 0 = 0`) in poly time. -/
theorem computableInPolyTime_div_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 / p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have ha : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hb : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hpos : ComputableInPolyTime enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((pconst 0).prodMk hb).comp computableInPolyTime_lt_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((psnd.comp computableInPolyTime_succ_unary).prodMk hb).comp
      computableInPolyTime_mul_unary).prodMk ha).comp computableInPolyTime_le_unary
  refine (pfst.count_lt (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
        fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
    rw [hpred]; exact count_range_lt_eq a (a / b) (Nat.div_le_self a b)

/-- Unary integer remainder `(a, b) ↦ a % b` is computable in polynomial time. -/
theorem computableInPolyTime_mod_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 % p.2) :=
  ((pfst.prodMk ((psnd.prodMk computableInPolyTime_div_unary).comp
    computableInPolyTime_mul_unary)).comp computableInPolyTime_sub_unary).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega

/-- Unary integer square root `n ↦ Nat.sqrt n` is computable in polynomial time. -/
theorem computableInPolyTime_isqrt_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.sqrt := by
  let enc := encodeProdList unaryUnit unaryUnit
  have hi1 : ComputableInPolyTime enc unaryUnit (fun q : ℕ × ℕ ↦ q.2 + 1) :=
    psnd.comp computableInPolyTime_succ_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : ℕ × ℕ ↦ decide ((q.2 + 1) * (q.2 + 1) ≤ q.1)) :=
    (((hi1.prodMk hi1).comp computableInPolyTime_mul_unary).prodMk pfst).comp
      computableInPolyTime_le_unary
  refine ((computableInPolyTime_id unaryUnit).count_lt hle).of_eq fun n ↦ ?_
  have hpred : (fun i ↦ decide ((i + 1) * (i + 1) ≤ n)) = (fun i ↦ decide (i < Nat.sqrt n)) :=
    funext fun i ↦ by
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ by have := Nat.le_sqrt.mpr h; omega, fun h ↦ Nat.le_sqrt.mp (by omega)⟩
  dsimp only [id_eq]; rw [hpred]; exact count_range_lt_eq n (Nat.sqrt n) (Nat.sqrt_le_self n)

/-! ### Non-vacuity and base-case witnesses -/

/-- Base-case witness: squaring `n ↦ n * n` in unary is computable in polynomial time. -/
theorem computableInPolyTime_sq_unary :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ n * n) :=
  ((computableInPolyTime_id unaryUnit).prodMk (computableInPolyTime_id unaryUnit)).comp
    computableInPolyTime_mul_unary

/-- The set of perfect squares `{n : ℕ | ∃ k, k * k = n}` belongs to `InP unaryUnit`, verified
using `exists_lt`. -/
theorem inP_isSquare_unary : InP unaryUnit {n : ℕ | ∃ k, k * k = n} := by
  have hP := (((psnd.prodMk psnd).comp computableInPolyTime_mul_unary).prodMk pfst).comp
    computableInPolyTime_eq_unary
  refine ⟨fun n ↦ (List.range (n + 1)).any (fun i ↦ decide (i * i = n)), fun n ↦ ?_,
    computableInPolyTime_succ_unary.exists_lt hP⟩
  simp only [Set.mem_ofPred_eq, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by have := Nat.le_mul_self k; omega, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩

/-- Non-vacuity witness for `inP_isSquare_unary`: both a member (`4`) and a non-member (`3`)
exist in the decided language. -/
theorem exists_inP_isSquare_witness :
    ∃ a b : ℕ, a ∈ {n : ℕ | ∃ k, k * k = n} ∧ b ∉ {n : ℕ | ∃ k, k * k = n} :=
  ⟨4, 3, ⟨2, rfl⟩, fun ⟨k, hk⟩ ↦ match k with
    | 0 | 1 | 2 => by simp at hk
    | k + 3 => by
      have h : 3 * 3 ≤ (k + 3) * (k + 3) := Nat.mul_le_mul (by omega) (by omega); omega⟩

end Computability
