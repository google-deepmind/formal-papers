module

public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Deterministic and Nondeterministic Polynomial-Time Classes and Karp Reducibility

This module develops deterministic time-bounded decision classes (`Computability.InDTIME`),
deterministic and nondeterministic polynomial-time decision classes (`Computability.InP`,
`Computability.InNP`), polynomial-time many-one (Karp) reducibility
(`Computability.PolyTimeManyOneReducible`), $\mathrm{NP}$-hardness (`Computability.IsNPHard`), and
$\mathrm{NP}$-completeness (`Computability.IsNPComplete`) over finite-alphabet list encodings in
Mathlib's multi-stack Turing machine model (`Turing.FinTM2`), together with explicit Boolean and
witness-length polynomial-time combinators, Boolean and Karp closure laws, and the Cook--Karp
$\mathrm{P} = \mathrm{NP}$ collapse criterion.

## Main declarations

- `Computability.InDTIME`, `Computability.InP`, `Computability.InNP`,
  `Computability.PolyTimeManyOneReducible`, `Computability.IsNPHard`,
  `Computability.IsNPComplete`: time-bounded and polynomial-time decision classes, witness-verifier
  characterization of $\mathrm{NP}$, Karp reducibility, $\mathrm{NP}$-hardness, and
  $\mathrm{NP}$-completeness.
- `Turing.unaryBoolComputableInPolyTime`, `Turing.notComputableInPolyTime`,
  `Turing.binaryBoolComputableInPolyTime`, `Turing.andComputableInPolyTime`,
  `Turing.orComputableInPolyTime`, `Turing.witnessBoundComputableInPolyTime`: polynomial-time
  multi-stack Boolean combinators and unary polynomial witness-length comparators.
- `Computability.PolyTimeManyOneReducible.refl`, `Computability.PolyTimeManyOneReducible.trans`,
  `Computability.InP.empty`, `Computability.InP.univ`, `Computability.InP.compl`,
  `Computability.InP.union`, `Computability.InP.inter`, `Computability.InP.of_manyOneReducible`,
  `Computability.InP.inNP`, `Computability.InNP.of_manyOneReducible`,
  `Computability.IsNPComplete.inP_iff_eq`, `Computability.IsNPComplete.of_manyOneReducible`:
  Karp preorder laws, Boolean algebra closure of $\mathrm{P}$, $\mathrm{P} \subseteq \mathrm{NP}$,
  downward Karp closure of $\mathrm{P}$ and $\mathrm{NP}$, the Cook--Karp collapse criterion, and
  upward transfer of $\mathrm{NP}$-completeness.

## References

* Matteo Acclavio, Ross Horne, Lutz Straßburger, *An Analytic Propositional Proof System on
  Graphs*, arXiv:2012.01102 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

open Turing

/-- Deterministic time-$T$ decision class ($\mathrm{DTIME}_{e_\alpha}(T)$): a set `L : Set α` is
decided in time `T` if it admits a Boolean indicator computable in time `T`. -/
def InDTIME {α αΓ : Type} (ea : α → List αΓ) (T : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInTime ea encodeBool T d

/-- Definitional unfolding of `Computability.InDTIME`. -/
lemma inDTIME_def {α αΓ : Type} (ea : α → List αΓ) (T : ℕ → ℕ) (L : Set α) :
    InDTIME ea T L =
      (∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInTime ea encodeBool T d) := by rfl

/-- Equivalence characterization of `Computability.InDTIME`. -/
@[simp, grind =]
lemma inDTIME_iff {α αΓ : Type} {ea : α → List αΓ} {T : ℕ → ℕ} {L : Set α} :
    InDTIME ea T L ↔
      ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInTime ea encodeBool T d := Iff.rfl

/-- Monotone weakening of time bounds for `InDTIME`. -/
theorem InDTIME.mono {α αΓ : Type} {ea : α → List αΓ} {T₁ T₂ : ℕ → ℕ} {L : Set α}
    (h : InDTIME ea T₁ L) (hT : ∀ n, T₁ n ≤ T₂ n) : InDTIME ea T₂ L :=
  let ⟨d, hdL, hdT⟩ := h; ⟨d, hdL, hdT.mono hT⟩

/-- Deterministic polynomial-time decision class ($\mathrm{P}_{e_\alpha}$): `L : Set α` belongs to
$\mathrm{P}$ relative to `ea` if it admits a polynomial-time computable Boolean indicator. -/
def InP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolyTime ea encodeBool d

/-- Definitional unfolding of `Computability.InP`. -/
lemma inP_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    InP ea L =
      (∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolyTime ea encodeBool d) := by rfl

/-- Equivalence characterization of `Computability.InP`. -/
@[simp, grind =]
lemma inP_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InP ea L ↔
      ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolyTime ea encodeBool d := Iff.rfl

/-- `InP ea L` holds if and only if `L` belongs to `InDTIME ea (fun n ↦ p.eval n)` for some
polynomial `p : Polynomial ℕ`. -/
theorem inP_iff_exists_poly_inDTIME {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InP ea L ↔ ∃ p : Polynomial ℕ, InDTIME ea (fun n ↦ p.eval n) L :=
  ⟨fun ⟨d, hdL, hdP⟩ ↦ let ⟨p, hp⟩ := computableInPolyTime_iff_exists_poly.mp hdP; ⟨p, d, hdL, hp⟩,
   fun ⟨p, d, hdL, hdT⟩ ↦ ⟨d, hdL, computableInPolyTime_iff_exists_poly.mpr ⟨p, hdT⟩⟩⟩

/-- Nondeterministic polynomial-time decision class ($\mathrm{NP}_{e_\alpha}$): `L : Set α`
belongs to $\mathrm{NP}$ relative to `ea` if there exist a certificate-length polynomial
`q : Polynomial ℕ` and a polynomial-time verifier `V : α × List Bool → Bool` such that `x ∈ L`
holds if and only if `V (x, w) = true` for some binary witness `w` with
`w.length ≤ q.eval (ea x).length`. -/
def InNP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true

/-- Definitional unfolding of `Computability.InNP`. -/
lemma inNP_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    InNP ea L =
      (∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true) := by
  rfl

/-- Equivalence characterization of `Computability.InNP`. -/
@[simp, grind =]
lemma inNP_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InNP ea L ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true :=
  Iff.rfl

/-- Polynomial-time many-one (Karp) reducibility ($L_1 \le^p_m L_2$). -/
def PolyTimeManyOneReducible {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

/-- Definitional unfolding of `Computability.PolyTimeManyOneReducible`. -/
lemma polyTimeManyOneReducible_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) :
    PolyTimeManyOneReducible ea eb L₁ L₂ =
      (∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂) := by rfl

/-- Equivalence characterization of `Computability.PolyTimeManyOneReducible`. -/
@[simp, grind =]
lemma polyTimeManyOneReducible_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    PolyTimeManyOneReducible ea eb L₁ L₂ ↔
      ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

/-- $\mathrm{NP}$-hardness on an encoding `ea : α → List αΓ`: every `L' : Set α` in `InNP ea`
polynomial-time many-one reduces to `L`. -/
def IsNPHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InNP ea L' → PolyTimeManyOneReducible ea ea L' L

/-- Definitional unfolding of `Computability.IsNPHard`. -/
lemma isNPHard_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsNPHard ea L = (∀ L' : Set α, InNP ea L' → PolyTimeManyOneReducible ea ea L' L) := by rfl

/-- Equivalence characterization of `Computability.IsNPHard`. -/
@[simp, grind =]
lemma isNPHard_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsNPHard ea L ↔ ∀ L' : Set α, InNP ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{NP}$-completeness on an encoding `ea : α → List αΓ`: membership in `InNP ea`
together with `IsNPHard ea`. -/
def IsNPComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InNP ea L ∧ IsNPHard ea L

/-- Definitional unfolding of `Computability.IsNPComplete`. -/
lemma isNPComplete_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsNPComplete ea L = (InNP ea L ∧ IsNPHard ea L) := by rfl

/-- Equivalence characterization of `Computability.IsNPComplete`. -/
@[simp, grind =]
lemma isNPComplete_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsNPComplete ea L ↔ InNP ea L ∧ IsNPHard ea L := Iff.rfl

end Computability

namespace Turing

open Computability StateTransition

/-- Every unary Boolean operation `op : Bool → Bool` is computable in $1$ step on `FinTM2` under
`encodeBool`. -/
noncomputable def unaryBoolComputableInPolyTime (op : Bool → Bool) :
    TM2ComputableInPolyTime encodeBool encodeBool op where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ op (s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

/-- Boolean negation `Bool.not` is computable in polynomial ($O(1)$) time on `FinTM2`. -/
noncomputable def notComputableInPolyTime :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  unaryBoolComputableInPolyTime Bool.not

private abbrev binBoolΓ : Bool → Type | false => Bool ⊕ Bool | true => Bool

/-- Every binary Boolean operation `op : Bool → Bool → Bool` is computable in $1$ step on `FinTM2`
under `encodeProdList encodeBool encodeBool`. -/
noncomputable def binaryBoolComputableInPolyTime (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := binBoolΓ, Λ := Unit, main := (),
      σ := Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool), initialState := (none, none),
      m := fun () ↦ .pop false (fun _ o₁ ↦ (o₁, none))
        (.pop false (fun s o₂ ↦ (s.1, o₂))
          (.push true (fun s ↦
              op (match s.1 with | some (.inl b) => b | _ => false)
                 (match s.2 with | some (.inr b) => b | _ => false))
            (.load (fun _ ↦ (none, none)) .halt))) }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun ⟨b₁, b₂⟩ ↦
    { steps := 1
      evals_in_steps := congrArg some
        (cfg_ext rfl rfl fun k ↦ by
          simp only [encodeProdList_apply, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

/-- Boolean conjunction `Bool.and` is computable in polynomial ($O(1)$) time on `FinTM2`. -/
noncomputable def andComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  binaryBoolComputableInPolyTime Bool.and

/-- Boolean disjunction `Bool.or` is computable in polynomial ($O(1)$) time on `FinTM2`. -/
noncomputable def orComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  binaryBoolComputableInPolyTime Bool.or

private def unaryUnit (n : ℕ) : List Unit := List.replicate n ()

private noncomputable def lengthUnaryComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea unaryUnit (fun a ↦ (ea a).length) := by
  let M := filterMapListComputableInPolyTime αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = unaryUnit (ea a).length := by
    dsimp only [unaryUnit]
    induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

private noncomputable def addUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ p.1 + p.2) :=
  let M := lengthUnaryComputableInPolyTime (encodeProdList unaryUnit unaryUnit)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [unaryUnit] using M.outputsFun (m, n) }

private abbrev mulΓ : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

private def mulProg : Fin 5 → TM2.Stmt mulΓ (Fin 5) (Option (Unit ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 3 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 4 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)) (.load (fun _ ↦ none) .halt))

private def mulCfg (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg mulΓ (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩

private noncomputable def mulUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := mulΓ, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := mulProg }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := encodeProdList unaryUnit unaryUnit (m, n)
    let instΓ0 : Fintype (mulΓ 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
        (encodeProdList unaryUnit unaryUnit (m, n)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Unit).invFun (unaryUnit (m * n)) =
        unaryUnit (m * n) := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) u a b 0 0)) =
          some (mulCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 2) [] a b c out)) =
          some (mulCfg (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [Nat.add_right_comm]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 3) [] a b c out)) =
          some (mulCfg (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [Nat.add_right_comm]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 1) [] a b 0 out)) =
          some (mulCfg (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [Nat.zero_mul, Nat.add_zero]
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step mulProg (mulCfg (some 1) [] (a + 1) b 0 out) =
            some (mulCfg (some 2) [] a b 0 out) :=
          congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
        have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
        rcases exists_iterate_step hstep0 (exists_iterate_trans (exists_iterate_trans h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            Nat.add_one_mul a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 4) [] 0 b 0 out)) =
          some (mulCfg none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ (ih out)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, unaryUnit, List.filter_append, List.filter_replicate]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, unaryUnit, List.filter_append, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) L 0 0 0 0)) =
          some (mulCfg none [] 0 0 0 (m * n)) := by
      rcases exists_iterate_trans (exists_iterate_trans hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, unaryUnit]
      refine ⟨s, hs.trans ?_, hev⟩
      rw [hlen]
      have hmono : m * (2 * n + 3) ≤ (m + n) * (2 * (m + n) + 3) :=
        Nat.mul_le_mul (Nat.le_add_right m n) (by omega)
      have hexp1 : (m + n + 2) * (2 * (m + n) + 4) =
          (m + n + 2) * (2 * (m + n)) + (m + n + 2) * 4 := Nat.mul_add _ _ _
      have hexp2 : (m + n + 2) * (2 * (m + n)) =
          (m + n) * (2 * (m + n)) + 2 * (2 * (m + n)) := Nat.add_mul _ _ _
      have hexp3 : (m + n) * (2 * (m + n) + 3) =
          (m + n) * (2 * (m + n)) + (m + n) * 3 := Nat.mul_add _ _ _
      omega
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 5) _ _ 0 4 mulΓ instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none mulProg (L : List (mulΓ 0))
        (List.replicate (m * n) () : List (mulΓ 4))
        ((L.length + 2) * (2 * L.length + 4))
        (mulCfg (some 0) L 0 0 0 0) (mulCfg none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

private noncomputable def evalMonomialUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (c : ℕ) : ∀ n : ℕ,
      TM2ComputableInPolyTime ea unaryUnit (fun a ↦ c * (ea a).length ^ n)
  | 0 =>
    let h := constComputableInPolyTime ea unaryUnit c
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | n + 1 =>
    let h := evalMonomialUnary ea c n
    let hmul := (h.prodMk (lengthUnaryComputableInPolyTime ea)).comp mulUnaryComputableInPolyTime
    { tm := hmul.tm, inputAlphabet := hmul.inputAlphabet, outputAlphabet := hmul.outputAlphabet,
      time := hmul.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, pow_succ, ← mul_assoc] using hmul.outputsFun a }

private noncomputable def evalPartialPolyUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) : ∀ d : ℕ,
      TM2ComputableInPolyTime ea unaryUnit
        (fun a ↦ ∑ i ∈ Finset.range d, q.coeff i * (ea a).length ^ i)
  | 0 =>
    let h := constComputableInPolyTime ea unaryUnit 0
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | d + 1 =>
    let h₁ := evalPartialPolyUnary ea q d
    let h₂ := evalMonomialUnary ea (q.coeff d) d
    let hsum := (h₁.prodMk h₂).comp addUnaryComputableInPolyTime
    { tm := hsum.tm, inputAlphabet := hsum.inputAlphabet, outputAlphabet := hsum.outputAlphabet,
      time := hsum.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, Finset.sum_range_succ] using hsum.outputsFun a }

private noncomputable def evalPolyUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) :
    TM2ComputableInPolyTime ea unaryUnit (fun a ↦ q.eval (ea a).length) :=
  let h := evalPartialPolyUnary ea q (q.natDegree + 1)
  { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
    time := h.time,
    outputsFun := fun a ↦ by
      simpa [Polynomial.eval_eq_sum_range] using h.outputsFun a }

private abbrev cmpΓ : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

private def cmpProg : Fin 4 → TM2.Stmt cmpΓ (Fin 4) (Option (Bool ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | 3 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

private def cmpCfg (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg cmpΓ (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩

private noncomputable def unaryLeCompareComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := cmpΓ, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := cmpProg }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := encodeProdList (id : List Bool → List Bool) unaryUnit (w, B)
    let instΓ0 : Fintype (cmpΓ 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
        (encodeProdList (id : List Bool → List Bool) unaryUnit (w, B)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) u a b [])) =
          some (cmpCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with bit | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 2) [] 0 b [])) =
          some (cmpCfg none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 3) [] a 0 [])) =
          some (cmpCfg none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 1) [] a b [])) =
          some (cmpCfg none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
        refine exists_iterate_step ?_ (hclearT b)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) 0 []) =
              some (cmpCfg (some 3) [] a 0 []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) (b + 1) []) =
              some (cmpCfg (some 1) [] a b []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit, List.filter_append, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit, List.filter_append, h1, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) L 0 0 [])) =
          some (cmpCfg none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases exists_iterate_trans hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, unaryUnit]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 4) _ _ 0 3 cmpΓ instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none cmpProg (L : List (cmpΓ 0))
        ([decide (w.length ≤ B)] : List (cmpΓ 3))
        (2 * L.length + 3)
        (cmpCfg (some 0) L 0 0 []) (cmpCfg none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

/-- Checking `w.length ≤ q.eval (eb y).length` on `(y, w) : β × List Bool` is computable in
polynomial time under `encodeProdList eb id`. -/
noncomputable def witnessBoundComputableInPolyTime {β βΓ : Type} [Fintype βΓ]
    (eb : β → List βΓ) (q : Polynomial ℕ) :
    TM2ComputableInPolyTime (encodeProdList eb (id : List Bool → List Bool)) encodeBool
      (fun p ↦ decide (p.2.length ≤ q.eval (eb p.1).length)) :=
  let hfst := fstComputableInPolyTime eb (id : List Bool → List Bool)
  let hsnd := sndComputableInPolyTime eb (id : List Bool → List Bool)
  let hq := hfst.comp (evalPolyUnary eb q)
  (hsnd.prodMk hq).comp unaryLeCompareComputableInPolyTime

end Turing

namespace Computability

open Turing

/-- Reflexivity of polynomial-time many-one (Karp) reducibility over a finite alphabet. -/
theorem PolyTimeManyOneReducible.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    PolyTimeManyOneReducible ea ea L L :=
  ⟨id, computableInPolyTime_id ea, fun _ ↦ Iff.rfl⟩

/-- Transitivity of polynomial-time many-one (Karp) reducibility. -/
theorem PolyTimeManyOneReducible.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂₃ : PolyTimeManyOneReducible eb ec L₂ L₃) :
    PolyTimeManyOneReducible ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hfL⟩; rcases h₂₃ with ⟨g, hg, hgL⟩
  exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩

/-- The empty set belongs to `InP ea` over any finite alphabet `αΓ`. -/
theorem InP.empty {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : InP ea (∅ : Set α) :=
  ⟨fun _ ↦ false, fun _ ↦ by simp, computableInPolyTime_const ea encodeBool false⟩

/-- The universal set belongs to `InP ea` over any finite alphabet `αΓ`. -/
theorem InP.univ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : InP ea (Set.univ : Set α) :=
  ⟨fun _ ↦ true, fun _ ↦ by simp, computableInPolyTime_const ea encodeBool true⟩

/-- Closure of `InP` under set complement. -/
theorem InP.compl {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : InP ea Lᶜ := by
  rcases hL with ⟨d, hdL, hdP⟩
  rcases computableInPolyTime_iff.mp hdP with ⟨Md⟩
  refine ⟨Bool.not ∘ d, fun x ↦ ?_, computableInPolyTime_iff.mpr ⟨Md.comp notComputableInPolyTime⟩⟩
  simp [Set.mem_compl_iff, hdL x]

/-- Closure of `InP` under binary union. -/
theorem InP.union {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InP ea L₁) (h₂ : InP ea L₂) : InP ea (L₁ ∪ L₂) := by
  rcases h₁ with ⟨d₁, hd₁, hp₁⟩; rcases h₂ with ⟨d₂, hd₂, hp₂⟩
  rcases computableInPolyTime_iff.mp hp₁ with ⟨M₁⟩
  rcases computableInPolyTime_iff.mp hp₂ with ⟨M₂⟩
  refine ⟨fun x ↦ d₁ x || d₂ x, fun x ↦ ?_,
    computableInPolyTime_iff.mpr ⟨(M₁.prodMk M₂).comp orComputableInPolyTime⟩⟩
  simp [Set.mem_union, hd₁ x, hd₂ x]

/-- Closure of `InP` under binary intersection. -/
theorem InP.inter {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InP ea L₁) (h₂ : InP ea L₂) : InP ea (L₁ ∩ L₂) := by
  rcases h₁ with ⟨d₁, hd₁, hp₁⟩; rcases h₂ with ⟨d₂, hd₂, hp₂⟩
  rcases computableInPolyTime_iff.mp hp₁ with ⟨M₁⟩
  rcases computableInPolyTime_iff.mp hp₂ with ⟨M₂⟩
  refine ⟨fun x ↦ d₁ x && d₂ x, fun x ↦ ?_,
    computableInPolyTime_iff.mpr ⟨(M₁.prodMk M₂).comp andComputableInPolyTime⟩⟩
  simp [Set.mem_inter_iff, hd₁ x, hd₂ x]

/-- Downward closure of `InP` under polynomial-time many-one (Karp) reductions. -/
theorem InP.of_manyOneReducible {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InP eb L₂) : InP ea L₁ := by
  rcases hred with ⟨f, hf, hfL⟩; rcases h₂ with ⟨d, hdL, hdP⟩
  exact ⟨d ∘ f, fun x ↦ (hfL x).trans (hdL (f x)), hf.comp hdP⟩

/-- Every deterministic polynomial-time decision problem belongs to `InNP` ($\mathrm{P} \subseteq
\mathrm{NP}$). -/
theorem InP.inNP {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : InNP ea L := by
  rcases hL with ⟨d, hdL, hdP⟩
  rcases computableInPolyTime_iff.mp hdP with ⟨Md⟩
  let _ := Md.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Md.inputAlphabet
  refine ⟨0, d ∘ Prod.fst,
    computableInPolyTime_iff.mpr
      ⟨(fstComputableInPolyTime ea (id : List Bool → List Bool)).comp Md⟩,
    fun x ↦ ?_⟩
  rw [hdL x]
  exact ⟨fun hx ↦ ⟨[], by simp, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩

/-- Downward closure of `InNP` under polynomial-time many-one (Karp) reductions. -/
theorem InNP.of_manyOneReducible {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InNP eb L₂) : InNP ea L₁ := by
  rcases hred with ⟨f, hfP, hfL⟩
  rcases computableInPolyTime_iff.mp hfP with ⟨Mf⟩
  rcases h₂ with ⟨q, V, hVP, hVL⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let _ := Mf.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mf.inputAlphabet
  let _ := MV.tm.Γk₀Fin
  let _ : Fintype (βΓ ⊕ Bool) := Fintype.ofEquiv _ MV.inputAlphabet
  let _ : Fintype βΓ := Fintype.ofInjective (Sum.inl : βΓ → βΓ ⊕ Bool) Sum.inl_injective
  let mapFst : TM2ComputableInPolyTime
      (encodeProdList ea (id : List Bool → List Bool))
      (encodeProdList eb (id : List Bool → List Bool))
      (fun p ↦ (f p.1, p.2)) :=
    ((fstComputableInPolyTime ea (id : List Bool → List Bool)).comp Mf).prodMk
      (sndComputableInPolyTime ea (id : List Bool → List Bool))
  let Mchk := (witnessBoundComputableInPolyTime eb q).prodMk MV
  let MV₁ := mapFst.comp (Mchk.comp andComputableInPolyTime)
  refine ⟨q.comp Mf.outputBoundPoly,
    fun p ↦ decide (p.2.length ≤ q.eval (eb (f p.1)).length) && V (f p.1, p.2),
    computableInPolyTime_iff.mpr
      ⟨{ MV₁ with outputsFun := fun p ↦ by simpa [Function.comp_apply] using MV₁.outputsFun p }⟩,
    fun x ↦ ?_⟩
  rw [hfL x, hVL (f x)]
  refine ⟨fun ⟨w, hw, hV⟩ ↦ ⟨w, ?_, ?_⟩, fun ⟨w, _, hV₁⟩ ↦ ?_⟩
  · exact hw.trans ((q.monotone_eval_nat (Mf.length_output_le x)).trans
      (by rw [Polynomial.eval_comp]))
  · simp [hw, hV]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hV₁
    exact ⟨w, hV₁.1, hV₁.2⟩

/-- Cook–Karp collapse criterion: an `IsNPComplete` set `L` belongs to `InP ea` if and only if
`InP ea` and `InNP ea` coincide on all subsets of `α`. -/
theorem IsNPComplete.inP_iff_eq {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsNPComplete ea L) :
    InP ea L ↔ {S : Set α | InP ea S} = {S : Set α | InNP ea S} := by
  refine ⟨fun hLP ↦ Set.ext fun S ↦ ⟨fun hS ↦ hS.inNP, fun hS ↦ ?_⟩, fun hEq ↦ ?_⟩
  · exact InP.of_manyOneReducible (hL.2 S hS) hLP
  · have hmem : L ∈ {S : Set α | InNP ea S} := hL.1
    rwa [← hEq] at hmem

/-- Upward transfer of `IsNPComplete` along polynomial-time many-one reductions inside `InNP`. -/
theorem IsNPComplete.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsNPComplete ea L₁) (h₂ : InNP ea L₂) (hred : PolyTimeManyOneReducible ea ea L₁ L₂) :
    IsNPComplete ea L₂ :=
  ⟨h₂, fun L' hL' ↦ (h₁.2 L' hL').trans hred⟩

end Computability
