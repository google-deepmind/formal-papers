module

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.ParameterizedComplexity.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

import PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Framed Signed-List Combinators, `ComputableInFPTTime` Helpers, and FPT Unary Primitives

Builds on the canonical signed binary encodings `Computability.encodeBinaryInt` and
`Computability.encodeBinaryIntList` (`PaperLib.Computability.Complexity.BinaryArith.Basic`,
`BinaryArith.PolyTime`) and the canonical FPT complexity interface
`Computability.ComputableInFPTTime` and `Computability.InFPT`
(`PaperLib.Computability.ParameterizedComplexity.Basic`) under standard Lean axioms:

1. **Additional `encodeBinaryIntList` length bounds and polytime constructors**: proves
   `length_encodeBinaryIntList_le_sum`, `four_mul_length_le_length_encodeBinaryIntList`,
   `computableInPolyTime_singleton_binaryIntList`, and `computableInPolyTime_append_binaryIntList`.
2. **Computable parameter combinators on `ComputableInFPTTime` and `InFPT`**: proves
   `computable_natPow`, `ComputableInFPTTime.of_eq`, `ComputableInFPTTime.mono_param`,
   `ComputableInFPTTime.comp_polyTime`, `ComputableInFPTTime.of_polyTime_comp`, `InFPT.mono_param`,
   and `InFPT.of_polyTimeMap`.
3. **FPT binary-to-unary decoding and unary exponentiation**: proves
   `computableInFPTTime_unary_of_binaryNat`, `computableInFPTTime_pow_unary`, and
   `exists_delimitedList_witness`.

## Main declarations

- `Computability.length_encodeBinaryIntList_le_sum`,
  `Computability.four_mul_length_le_length_encodeBinaryIntList`,
  `Computability.computableInPolyTime_singleton_binaryIntList`,
  `Computability.computableInPolyTime_append_binaryIntList`.
- `Computability.computable_natPow`, `Computability.ComputableInFPTTime.of_eq`,
  `Computability.ComputableInFPTTime.mono_param`, `Computability.ComputableInFPTTime.comp_polyTime`,
  `Computability.ComputableInFPTTime.of_polyTime_comp`, `Computability.InFPT.mono_param`,
  `Computability.InFPT.of_polyTimeMap`.
- `Computability.computableInFPTTime_unary_of_binaryNat`,
  `Computability.computableInFPTTime_pow_unary`,
  `Computability.exists_delimitedList_witness`.

## Formalization notes

None.

## References

* Riley Brown, Istvan Miklos, *Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality*,
  arXiv:2606.08523 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

open Turing StateTransition

/-! ### Section 1: Additional `encodeBinaryIntList` Bounds and Polytime Constructors -/

section BinaryIntListExtras

private lemma length_doubleBits_aux (bs : List Bool) :
    (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

/-- Logarithmic upper bound on the encoded bit length of `encodeBinaryIntList zs`. -/
theorem length_encodeBinaryIntList_le_sum (zs : List ℤ) :
    (encodeBinaryIntList zs).length ≤
      (zs.map fun z ↦ 2 * (Nat.log 2 z.natAbs + 3)).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [encodeBinaryIntList_cons]
    simp only [List.length_append, List.length_cons, List.length_nil, length_doubleBits_aux,
      List.map_cons, List.sum_cons]
    have hz := length_encodeBinaryInt_le z
    omega

/-- Each integer token in `encodeBinaryIntList zs` contributes at least `4` bits. -/
theorem four_mul_length_le_length_encodeBinaryIntList (zs : List ℤ) :
    4 * zs.length ≤ (encodeBinaryIntList zs).length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [encodeBinaryIntList_cons]
    simp only [List.length_append, List.length_cons, List.length_nil, length_doubleBits_aux,
      length_encodeBinaryInt]
    omega

/-- Singleton formation `z ↦ [z]` is computable in polynomial time from
`Computability.encodeBinaryInt` to `Computability.encodeBinaryIntList`. -/
theorem computableInPolyTime_singleton_binaryIntList :
    ComputableInPolyTime encodeBinaryInt encodeBinaryIntList (fun z ↦ [z]) := by
  have hraw :
      ComputableInPolyTime encodeBinaryInt (id : List Bool → List Bool) encodeBinaryInt :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hcons := (hraw.prodMk
    (computableInPolyTime_const encodeBinaryInt encodeFramedBoolLists ([] : List (List Bool)))).comp
    computableInPolyTime_framedBoolLists_cons
  rcases computableInPolyTime_iff.mp hcons with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with
       outputsFun := fun z ↦ by
         have h := M.outputsFun z
         simpa only [Function.comp_apply, encodeBinaryIntList_def, List.map_cons, List.map_nil]
           using h }⟩

/-- List concatenation `(xs, ys) ↦ xs ++ ys` on `List ℤ` is computable in polynomial time under
`Computability.encodeBinaryIntList`. -/
theorem computableInPolyTime_append_binaryIntList :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList encodeBinaryIntList)
      encodeBinaryIntList (fun p ↦ p.1 ++ p.2) := by
  rcases computableInPolyTime_iff.mp computableInPolyTime_framedBoolLists_append with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun ⟨xs, ys⟩ ↦ ?_ }⟩
  have h := M.outputsFun (xs.map encodeBinaryInt, ys.map encodeBinaryInt)
  simpa only [encodeProdList_apply, List.map_append, encodeBinaryIntList_def] using h

end BinaryIntListExtras

/-! ### Section 2: Computable Power and `ComputableInFPTTime` / `InFPT` Combinators -/

section FPTCombinators

private lemma computable_add_fn {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n ↦ f n + g n) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_mul_fn {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun n ↦ f n * g n) :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma computable_max_pair : Computable (fun p : ℕ × ℕ ↦ max p.1 p.2) := by
  rw [show (fun p : ℕ × ℕ ↦ max p.1 p.2) = fun p ↦ p.1 + (p.2 - p.1) by funext ⟨a, b⟩; omega]
  exact Primrec.nat_add.to_comp.comp Computable.fst
    (Primrec.nat_sub.to_comp.comp Computable.snd Computable.fst)

private def prefixMaxAux (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (prefixMaxAux f n) (f (n + 1))

private lemma le_prefixMaxAux (f : ℕ → ℕ) {i k : ℕ} (hik : i ≤ k) : f i ≤ prefixMaxAux f k := by
  induction k with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hik; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · exact le_max_right _ _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)

private lemma computable_prefixMaxAux {f : ℕ → ℕ} (hf : Computable f) :
    Computable (prefixMaxAux f) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ max p.2 (f (p.1 + 1))) :=
    computable_max_pair.comp (Computable.pair (Computable.snd.comp Computable.snd)
      (hf.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))))
  refine (Computable.nat_rec Computable.id (Computable.const (f 0)) hstep).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x ↦ max x (f (n + 1))) ih

/-- Natural-number exponentiation `(a, b) ↦ a ^ b` is computable on `ℕ × ℕ`. -/
theorem computable_natPow : Computable (fun p : ℕ × ℕ ↦ p.1 ^ p.2) := by
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦ q.2 * p.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)
  have hrec :
      Computable (fun p : ℕ × ℕ ↦ Nat.rec (motive := fun _ ↦ ℕ) 1 (fun _ acc ↦ acc * p.1) p.2) :=
    Computable.nat_rec Computable.snd (Computable.const 1) hstep
  refine hrec.of_eq fun p ↦ ?_
  rcases p with ⟨a, b⟩
  induction b with
  | zero => rfl
  | succ b ih => rw [pow_succ, ← ih]

/-- Extensional equality congruence for `Computability.ComputableInFPTTime`. -/
theorem ComputableInFPTTime.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ : α → ℕ} {f g : α → β} (hf : ComputableInFPTTime ea eb κ f) (hfg : ∀ x, f x = g x) :
    ComputableInFPTTime ea eb κ g := by
  have h : f = g := funext hfg
  rwa [← h]

/-- Monotone parameter-bounding transfer for `Computability.ComputableInFPTTime`: if
`κ₁ a ≤ φ (κ₂ a)` for a computable `φ : ℕ → ℕ`, then `ComputableInFPTTime` transfers from `κ₁`
to `κ₂`. -/
theorem ComputableInFPTTime.mono_param {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ₁ κ₂ : α → ℕ} {f : α → β} (φ : ℕ → ℕ) (hφ : Computable φ)
    (hκ : ∀ a, κ₁ a ≤ φ (κ₂ a)) (hf : ComputableInFPTTime ea eb κ₁ f) :
    ComputableInFPTTime ea eb κ₂ f := by
  rcases computableInFPTTime_iff.mp hf with ⟨g, c, hg, ⟨M⟩⟩
  refine computableInFPTTime_iff.mpr
    ⟨fun k ↦ prefixMaxAux g (φ k), c, (computable_prefixMaxAux hg).comp hφ,
      ⟨M.mono fun a ↦ ?_⟩⟩
  exact Nat.mul_le_mul_right _ (le_prefixMaxAux g (hκ a))

/-- Post-composition of `ComputableInFPTTime` with a polynomial-time computable function. -/
theorem ComputableInFPTTime.comp_polyTime {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {κ : α → ℕ} {f : α → β} {g : β → γ}
    (hf : ComputableInFPTTime ea eb κ f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInFPTTime ea ec κ (g ∘ f) :=
  hf.comp (hg.computableInFPTTime (κ := fun _ ↦ 0))
    ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ Nat.zero_le _⟩

/-- Pre-composition of `ComputableInFPTTime` with a polynomial-time computable function respecting a
computable parameter bound `κ₂ (f x) ≤ φ (κ₁ x)`. -/
theorem ComputableInFPTTime.of_polyTime_comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {f : α → β} {g : β → γ}
    (φ : ℕ → ℕ) (hφ : Computable φ) (hκ : ∀ x, κ₂ (f x) ≤ φ (κ₁ x))
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInFPTTime eb ec κ₂ g) :
    ComputableInFPTTime ea ec κ₁ (g ∘ f) :=
  hf.computableInFPTTime.comp hg ⟨φ, hφ, hκ⟩

/-- Monotone parameter-bounding transfer for `Computability.InFPT`. -/
theorem InFPT.mono_param {α αΓ : Type} {ea : α → List αΓ} {κ₁ κ₂ : α → ℕ} {L : Set α}
    (φ : ℕ → ℕ) (hφ : Computable φ) (hκ : ∀ a, κ₁ a ≤ φ (κ₂ a))
    (hL : InFPT ea κ₁ L) : InFPT ea κ₂ L := by
  rcases inFPT_iff.mp hL with ⟨d, hdL, hd⟩
  exact inFPT_iff.mpr ⟨d, hdL, hd.mono_param φ hφ hκ⟩

/-- Downward transfer of `InFPT` along a parameter-bounded polynomial-time map. -/
theorem InFPT.of_polyTimeMap {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {L₁ : Set α} {L₂ : Set β}
    (φ : ℕ → ℕ) (hφ : Computable φ) {r : α → β}
    (hr : ComputableInPolyTime ea eb r) (hL : ∀ x, x ∈ L₁ ↔ r x ∈ L₂)
    (hκ : ∀ x, κ₂ (r x) ≤ φ (κ₁ x)) (h₂ : InFPT eb κ₂ L₂) : InFPT ea κ₁ L₁ :=
  h₂.of_fptReducible (FPTReducible.of_polyTime hr hφ hκ hL)

end FPTCombinators

/-! ### Section 3: FPT Binary-to-Unary Conversion, Unary Power, and Witness -/

section FPTUnaryMachines

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

private lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

private lemma stepOneOfEq {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    {p : Λ → TM2.Stmt Γ Λ σ} {a : TM2.Cfg Γ Λ σ} (b : TM2.Cfg Γ Λ σ)
    (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, Nat.zero_le _, rfl⟩

private lemma iterStepOfEq {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    {p : Λ → TM2.Stmt Γ Λ σ} {a : TM2.Cfg Γ Λ σ} (b : TM2.Cfg Γ Λ σ)
    {c : Option (TM2.Cfg Γ Λ σ)} {m : ℕ} (h : TM2.step p a = some b)
    (hrest : ∃ s ≤ m, (flip bind (TM2.step p))^[s] (some b) = c) :
    ∃ s ≤ m + 1, (flip bind (TM2.step p))^[s] (some a) = c :=
  exists_iterate_step h hrest

private abbrev binToUnaryΓ : Fin 4 → Type
  | 0 | 1 => Bool
  | 2 | 3 => Unit

private def binToUnaryProg : Fin 4 → TM2.Stmt binToUnaryΓ (Fin 4) (Bool × Bool)
  | 0 =>
    .pop 0 (fun _ o ↦ (o.getD false, o.isSome))
      (.branch Prod.snd
        (.push 1 Prod.fst (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 0)))
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ (o.getD false, o.isSome))
      (.branch Prod.snd
        (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 2))
        (.load (fun _ ↦ (false, false)) .halt))
  | 2 =>
    .pop 2 (fun s o ↦ (s.1, o.isSome))
      (.branch Prod.snd
        (.push 3 (fun _ ↦ ()) (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 2)))
        (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun s o ↦ (s.1, o.isSome))
      (.branch Prod.snd
        (.push 2 (fun _ ↦ ()) (.push 2 (fun _ ↦ ())
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 3))))
        (.branch Prod.fst
          (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 1)))
          (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 1))))

private def binToUnaryCfg (l : Option (Fin 4)) (v : Bool × Bool) (u₀ u₁ : List Bool)
    (n₂ n₃ : ℕ) : TM2.Cfg binToUnaryΓ (Fin 4) (Bool × Bool) :=
  ⟨l, v, fun | 0 => u₀ | 1 => u₁ | 2 => List.replicate n₂ () | 3 => List.replicate n₃ ()⟩

private def hornerUnary : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: r, acc => hornerUnary r ((if b then 1 else 0) + 2 * acc)

private lemma le_hornerUnary (r : List Bool) (acc : ℕ) : acc ≤ hornerUnary r acc := by
  induction r generalizing acc with
  | nil => exact le_rfl
  | cons b r ih =>
    refine (?_ : acc ≤ (if b then 1 else 0) + 2 * acc).trans (ih _)
    split_ifs <;> omega

private lemma hornerUnary_append (r₁ r₂ : List Bool) (acc : ℕ) :
    hornerUnary (r₁ ++ r₂) acc = hornerUnary r₂ (hornerUnary r₁ acc) := by
  induction r₁ generalizing acc with
  | nil => rfl
  | cons b r₁ ih => exact ih _

private noncomputable def binToUnaryComputable :
    TM2ComputableInParamTime encodeBinaryNat unaryUnit
      (fun n ↦ (2 * (2 * n + 4)) * ((encodeBinaryNat n).length + 1) ^ 1) id := by
  let tm : FinTM2 :=
    { K := Fin 4, k₀ := 0, k₁ := 2, Γ := binToUnaryΓ, Λ := Fin 4, main := 0,
      σ := Bool × Bool, initialState := (false, false),
      Γk₀Fin := inferInstanceAs (Fintype Bool), m := binToUnaryProg }
  have hrev : ∀ (u r : List Bool), ∃ s ≤ u.length + 1,
      (flip bind (TM2.step binToUnaryProg))^[s]
        (some (binToUnaryCfg (some 0) (false, false) u r 0 0)) =
        some (binToUnaryCfg (some 1) (false, false) [] (u.reverse ++ r) 0 0) := by
    intro u; induction u with
    | nil =>
      intro r
      exact stepOneOfEq (binToUnaryCfg (some 1) (false, false) [] r 0 0)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | cons b u ih =>
      intro r
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact iterStepOfEq (binToUnaryCfg (some 0) (false, false) u (b :: r) 0 0)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih (b :: r))
  have hmv23 : ∀ (b : Bool) (r : List Bool) (a t : ℕ), ∃ s ≤ a + 1,
      (flip bind (TM2.step binToUnaryProg))^[s]
        (some (binToUnaryCfg (some 2) (b, false) [] r a t)) =
        some (binToUnaryCfg (some 3) (b, false) [] r 0 (a + t)) := by
    intro b r a; induction a with
    | zero =>
      intro t; rw [Nat.zero_add, Nat.zero_add]
      exact stepOneOfEq (binToUnaryCfg (some 3) (b, false) [] r 0 t)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ a ih =>
      intro t; rw [Nat.add_right_comm, show a + 1 + t = a + (t + 1) by omega]
      exact iterStepOfEq (binToUnaryCfg (some 2) (b, false) [] r a (t + 1))
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih (t + 1))
  have hmv32 : ∀ (b : Bool) (r : List Bool) (t c : ℕ), ∃ s ≤ t + 1,
      (flip bind (TM2.step binToUnaryProg))^[s]
        (some (binToUnaryCfg (some 3) (b, false) [] r c t)) =
        some (binToUnaryCfg (some 1) (false, false) [] r
          (c + 2 * t + (if b then 1 else 0)) 0) := by
    intro b r t; induction t with
    | zero =>
      intro c; cases b
      · exact stepOneOfEq (binToUnaryCfg (some 1) (false, false) [] r (c + 2 * 0 + 0) 0)
          (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
      · exact stepOneOfEq (binToUnaryCfg (some 1) (false, false) [] r (c + 2 * 0 + 1) 0)
          (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ t ih =>
      intro c; rw [Nat.add_right_comm]
      have heq : (c + 2) + 2 * t + (if b then 1 else 0) =
          c + 2 * (t + 1) + (if b then 1 else 0) := by omega
      rcases iterStepOfEq (p := binToUnaryProg)
        (a := binToUnaryCfg (some 3) (b, false) [] r c (t + 1))
        (binToUnaryCfg (some 3) (b, false) [] r (c + 2) t)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih (c + 2))
        with ⟨s, hs, hev⟩
      rw [heq] at hev; exact ⟨s, hs, hev⟩
  have hloop : ∀ (r : List Bool) (acc : ℕ),
      ∃ s ≤ r.length * (2 * hornerUnary r acc + 3) + 1,
        (flip bind (TM2.step binToUnaryProg))^[s]
          (some (binToUnaryCfg (some 1) (false, false) [] r acc 0)) =
          some (binToUnaryCfg none (false, false) [] [] (hornerUnary r acc) 0) := by
    intro r; induction r with
    | nil =>
      intro acc; simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, hornerUnary]
      exact stepOneOfEq (binToUnaryCfg none (false, false) [] [] acc 0)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | cons b r ih =>
      intro acc
      have h2 := hmv23 b r acc 0; rw [Nat.add_zero] at h2
      have h3 := hmv32 b r acc 0; rw [Nat.zero_add, Nat.add_comm (2 * acc) _] at h3
      rcases iterStepOfEq (p := binToUnaryProg)
        (a := binToUnaryCfg (some 1) (false, false) [] (b :: r) acc 0)
        (binToUnaryCfg (some 2) (b, false) [] r acc 0)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
        (exists_iterate_trans h2
          (exists_iterate_trans h3 (ih ((if b then 1 else 0) + 2 * acc))))
        with ⟨s, hs, hev⟩
      have hacc_le : acc ≤ hornerUnary (b :: r) acc := le_hornerUnary (b :: r) acc
      refine ⟨s, hs.trans ?_, hev⟩
      simp only [List.length_cons, hornerUnary] at hacc_le ⊢; nlinarith
  have hhorner_bits : ∀ n : ℕ, hornerUnary (encodeBinaryNat n).reverse 0 = n := by
    have haux : ∀ bs : List Bool,
        hornerUnary bs.reverse 0 =
          List.foldr (fun b v ↦ (if b then 1 else 0) + 2 * v) 0 bs := by
      intro bs; induction bs with
      | nil => rfl
      | cons b bs ih =>
        rw [List.reverse_cons, hornerUnary_append, ih, List.foldr_cons, hornerUnary,
          hornerUnary]
    intro n; rw [haux]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hcons : encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
          rw [encodeBinaryNat_def, encodeBinaryNat_def]
          rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
          · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
              Nat.bit0_bits k (by omega)]; rfl
          · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
              Nat.bit1_bits k]; rfl
        rw [hcons, List.foldr_cons,
          ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
        by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega
  have hout : ∀ n : ℕ, TM2OutputsInTime tm ((encodeBinaryNat n).map (Equiv.refl Bool).invFun)
      (some ((unaryUnit n).map (Equiv.refl Unit).invFun))
      ((2 * (2 * n + 4)) * ((encodeBinaryNat n).length + 1) ^ 1) := by
    intro n
    set L := encodeBinaryNat n
    change TM2OutputsInTime tm (L.map id) (some ((unaryUnit n).map id))
      ((2 * (2 * n + 4)) * (L.length + 1) ^ 1)
    rw [List.map_id, List.map_id, unaryUnit_def]
    have htot : ∃ s ≤ (2 * (2 * n + 4)) * (L.length + 1) ^ 1,
        (flip bind (TM2.step binToUnaryProg))^[s]
          (some (binToUnaryCfg (some 0) (false, false) L [] 0 0)) =
          some (binToUnaryCfg none (false, false) [] [] n 0) := by
      have hr := hrev L []; rw [List.append_nil] at hr
      have hl := hloop L.reverse 0; rw [hhorner_bits n, List.length_reverse] at hl
      rcases exists_iterate_trans hr hl with ⟨s, hs, hev⟩
      exact ⟨s, hs.trans (by simp; nlinarith), hev⟩
    exact @outputsInTimeOfExists (Fin 4) _ _ 0 2 binToUnaryΓ (inferInstanceAs (Fintype Bool))
      (Fin 4) _ 0 (Bool × Bool) _ (false, false) binToUnaryProg L (List.replicate n ())
      ((2 * (2 * n + 4)) * (L.length + 1) ^ 1)
      (binToUnaryCfg (some 0) (false, false) L [] 0 0)
      (binToUnaryCfg none (false, false) [] [] n 0)
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim; rfl]⟩
      htot
  exact { tm := tm, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Unit,
          outputsFun := hout }

private abbrev powUnaryΓ : Fin 6 → Type
  | 0 => Unit ⊕ Unit
  | 1 | 2 | 3 | 4 | 5 => Unit

private def powUnaryProg : Fin 7 → TM2.Stmt powUnaryΓ (Fin 7) (Bool × Bool)
  | 0 =>
    .pop 0 (fun _ o ↦ (match o with | some (.inl _) => true | _ => false, o.isSome))
      (.branch Prod.snd
        (.branch Prod.fst
          (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 0)))
          (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 0))))
        (.push 5 (fun _ ↦ ()) (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 1))))
  | 1 =>
    .pop 1 (fun _ o ↦ (false, o.isSome))
      (.branch Prod.snd
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 2))
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 6)))
  | 2 =>
    .pop 5 (fun _ o ↦ (false, o.isSome))
      (.branch Prod.snd
        (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 3)))
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 5)))
  | 3 =>
    .pop 2 (fun _ o ↦ (false, o.isSome))
      (.branch Prod.snd
        (.push 4 (fun _ ↦ ()) (.push 3 (fun _ ↦ ())
          (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 3))))
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 4)))
  | 4 =>
    .pop 3 (fun _ o ↦ (false, o.isSome))
      (.branch Prod.snd
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 4)))
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 2)))
  | 5 =>
    .pop 4 (fun _ o ↦ (false, o.isSome))
      (.branch Prod.snd
        (.push 5 (fun _ ↦ ()) (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 5)))
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 1)))
  | 6 =>
    .pop 2 (fun _ o ↦ (false, o.isSome))
      (.branch Prod.snd
        (.load (fun _ ↦ (false, false)) (.goto fun _ ↦ 6))
        (.load (fun _ ↦ (false, false)) .halt))

private def powUnaryCfg (l : Option (Fin 7)) (u₀ : List (Unit ⊕ Unit))
    (n₁ n₂ n₃ n₄ n₅ : ℕ) : TM2.Cfg powUnaryΓ (Fin 7) (Bool × Bool) :=
  ⟨l, (false, false), fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ () | 5 => List.replicate n₅ ()⟩

private def powLoopBound (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => b + 2
  | m + 1, a => (a * (3 * b + 4) + 3) + powLoopBound b m (a * (b + 1))

private lemma powLoopBound_le (b m a : ℕ) :
    powLoopBound b m a ≤ (a + 1) * (4 * b + 6) ^ (m + 1) := by
  induction m generalizing a with
  | zero =>
    rw [powLoopBound, Nat.zero_add, pow_one]
    nlinarith
  | succ m ih =>
    simp only [powLoopBound]
    have hih := ih (a * (b + 1))
    have hpow1 : 1 ≤ (4 * b + 6) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    have hcoeff : a * (3 * b + 4) + 3 + (a * (b + 1) + 1) ≤ (a + 1) * (4 * b + 6) := by
      nlinarith
    have hmul :
        (a * (3 * b + 4) + 3) + (a * (b + 1) + 1) * (4 * b + 6) ^ (m + 1) ≤
          (a * (3 * b + 4) + 3 + (a * (b + 1) + 1)) * (4 * b + 6) ^ (m + 1) := by
      have h1 : a * (3 * b + 4) + 3 ≤ (a * (3 * b + 4) + 3) * (4 * b + 6) ^ (m + 1) :=
        Nat.le_mul_of_pos_right _ hpow1
      exact (Nat.add_le_add_right h1 _).trans_eq (Nat.add_mul _ _ _).symm
    calc (a * (3 * b + 4) + 3) + powLoopBound b m (a * (b + 1))
        ≤ (a * (3 * b + 4) + 3) + (a * (b + 1) + 1) * (4 * b + 6) ^ (m + 1) :=
          Nat.add_le_add_left hih _
      _ ≤ (a * (3 * b + 4) + 3 + (a * (b + 1) + 1)) * (4 * b + 6) ^ (m + 1) := hmul
      _ ≤ (a + 1) * (4 * b + 6) * (4 * b + 6) ^ (m + 1) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = (a + 1) * ((4 * b + 6) ^ (m + 1) * (4 * b + 6)) := by ring
      _ = (a + 1) * (4 * b + 6) ^ (m + 2) := by rw [← pow_succ]

private noncomputable def powUnaryComputable :
    TM2ComputableInParamTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ ((p.1 + p.2 + 1) + 2 * (4 * p.2 + 6) ^ (p.1 + 1)) *
        ((encodeProdList unaryUnit unaryUnit p).length + 1) ^ 0)
      (fun p ↦ (p.2 + 1) ^ p.1) := by
  let tm : FinTM2 :=
    { K := Fin 6, k₀ := 0, k₁ := 5, Γ := powUnaryΓ, Λ := Fin 7, main := 0,
      σ := Bool × Bool, initialState := (false, false),
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := powUnaryProg }
  have hsplitR : ∀ (b c₁ c₂ : ℕ), ∃ s ≤ b + 1,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 0) (List.replicate b (.inr ())) c₁ c₂ 0 0 0)) =
        some (powUnaryCfg (some 1) [] c₁ (b + c₂) 0 0 1) := by
    intro b; induction b with
    | zero =>
      intro c₁ c₂; rw [Nat.zero_add, Nat.zero_add]
      exact stepOneOfEq (powUnaryCfg (some 1) [] c₁ c₂ 0 0 1)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ b ih =>
      intro c₁ c₂; rw [Nat.add_right_comm, show b + 1 + c₂ = b + (c₂ + 1) by omega]
      exact iterStepOfEq (powUnaryCfg (some 0) (List.replicate b (.inr ())) c₁ (c₂ + 1) 0 0 0)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih c₁ (c₂ + 1))
  have hsplitL : ∀ (k b c₁ : ℕ), ∃ s ≤ k + b + 1,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 0)
          (List.replicate k (.inl ()) ++ List.replicate b (.inr ())) c₁ 0 0 0 0)) =
        some (powUnaryCfg (some 1) [] (k + c₁) b 0 0 1) := by
    intro k b; induction k with
    | zero => intro c₁; simpa using hsplitR b c₁ 0
    | succ k ih =>
      intro c₁
      rw [show k + 1 + b + 1 = (k + b + 1) + 1 by omega,
        show k + 1 + c₁ = k + (c₁ + 1) by omega, List.replicate_succ, List.cons_append]
      exact iterStepOfEq
        (powUnaryCfg (some 0)
          (List.replicate k (.inl ()) ++ List.replicate b (.inr ())) (c₁ + 1) 0 0 0 0)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih (c₁ + 1))
  have hcopyB : ∀ (m u t nx ac : ℕ), ∃ s ≤ u + 1,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 3) [] m u t nx ac)) =
        some (powUnaryCfg (some 4) [] m 0 (u + t) (u + nx) ac) := by
    intro m u; induction u with
    | zero =>
      intro t nx ac; simp only [Nat.zero_add]
      exact stepOneOfEq (powUnaryCfg (some 4) [] m 0 t nx ac)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ u ih =>
      intro t nx ac
      rw [Nat.add_right_comm, show u + 1 + t = u + (t + 1) by omega,
        show u + 1 + nx = u + (nx + 1) by omega]
      exact iterStepOfEq (powUnaryCfg (some 3) [] m u (t + 1) (nx + 1) ac)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih (t + 1) (nx + 1) ac)
  have hrestB : ∀ (m t c nx ac : ℕ), ∃ s ≤ t + 1,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 4) [] m c t nx ac)) =
        some (powUnaryCfg (some 2) [] m (t + c) 0 nx ac) := by
    intro m t; induction t with
    | zero =>
      intro c nx ac; simp only [Nat.zero_add]
      exact stepOneOfEq (powUnaryCfg (some 2) [] m c 0 nx ac)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ t ih =>
      intro c nx ac; rw [Nat.add_right_comm, show t + 1 + c = t + (c + 1) by omega]
      exact iterStepOfEq (powUnaryCfg (some 4) [] m (c + 1) t nx ac)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih (c + 1) nx ac)
  have hmulAcc : ∀ (m b a nx : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 2) [] m b 0 nx a)) =
        some (powUnaryCfg (some 5) [] m b 0 (a * (b + 1) + nx) 0) := by
    intro m b a; induction a with
    | zero =>
      intro nx; simp only [Nat.zero_mul, Nat.zero_add]
      exact stepOneOfEq (powUnaryCfg (some 5) [] m b 0 nx 0)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ a ih =>
      intro nx
      have h2 := hcopyB m b 0 (nx + 1) a; rw [Nat.add_zero] at h2
      have h3 := hrestB m b 0 (b + (nx + 1)) a; rw [Nat.add_zero] at h3
      rcases iterStepOfEq (p := powUnaryProg)
        (a := powUnaryCfg (some 2) [] m b 0 nx (a + 1))
        (powUnaryCfg (some 3) [] m b 0 (nx + 1) a)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
        (exists_iterate_trans h2 (exists_iterate_trans h3 (ih (b + (nx + 1)))))
        with ⟨s, hs, hev⟩
      have heq : a * (b + 1) + (b + (nx + 1)) = (a + 1) * (b + 1) + nx := by ring
      rw [heq] at hev; exact ⟨s, hs.trans (by ring_nf; omega), hev⟩
  have hmv45 : ∀ (m b nx ac : ℕ), ∃ s ≤ nx + 1,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 5) [] m b 0 nx ac)) =
        some (powUnaryCfg (some 1) [] m b 0 0 (nx + ac)) := by
    intro m b nx; induction nx with
    | zero =>
      intro ac; simp only [Nat.zero_add]
      exact stepOneOfEq (powUnaryCfg (some 1) [] m b 0 0 ac)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ nx ih =>
      intro ac; rw [Nat.add_right_comm, show nx + 1 + ac = nx + (ac + 1) by omega]
      exact iterStepOfEq (powUnaryCfg (some 5) [] m b 0 nx (ac + 1))
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih (ac + 1))
  have hdrainB : ∀ (u out : ℕ), ∃ s ≤ u + 1,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 6) [] 0 u 0 0 out)) =
        some (powUnaryCfg none [] 0 0 0 0 out) := by
    intro u; induction u with
    | zero =>
      intro out; rw [Nat.zero_add]
      exact stepOneOfEq (powUnaryCfg none [] 0 0 0 0 out)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
    | succ u ih =>
      intro out; rw [Nat.add_right_comm]
      exact iterStepOfEq (powUnaryCfg (some 6) [] 0 u 0 0 out)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (ih out)
  have houter : ∀ (b m a : ℕ), ∃ s ≤ powLoopBound b m a,
      (flip bind (TM2.step powUnaryProg))^[s]
        (some (powUnaryCfg (some 1) [] m b 0 0 a)) =
        some (powUnaryCfg none [] 0 0 0 0 (a * (b + 1) ^ m)) := by
    intro b m; induction m with
    | zero =>
      intro a; simp only [powLoopBound, pow_zero, mul_one]
      rcases iterStepOfEq (p := powUnaryProg) (a := powUnaryCfg (some 1) [] 0 b 0 0 a)
        (powUnaryCfg (some 6) [] 0 b 0 0 a)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)) (hdrainB b a)
        with ⟨s, hs, hev⟩
      exact ⟨s, hs.trans (by omega), hev⟩
    | succ m ih =>
      intro a
      have h2 := hmulAcc m b a 0; rw [Nat.add_zero] at h2
      have h3 := hmv45 m b (a * (b + 1)) 0; rw [Nat.add_zero] at h3
      rcases iterStepOfEq (p := powUnaryProg) (a := powUnaryCfg (some 1) [] (m + 1) b 0 0 a)
        (powUnaryCfg (some 2) [] m b 0 0 a)
        (congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl))
        (exists_iterate_trans h2 (exists_iterate_trans h3 (ih (a * (b + 1)))))
        with ⟨s, hs, hev⟩
      have heq : a * (b + 1) * (b + 1) ^ m = a * (b + 1) ^ (m + 1) := by rw [pow_succ']; ring
      rw [heq] at hev
      exact ⟨s, hs.trans (by simp only [powLoopBound]; nlinarith), hev⟩
  have hout : ∀ p : ℕ × ℕ, TM2OutputsInTime tm
      ((encodeProdList unaryUnit unaryUnit p).map (Equiv.refl (Unit ⊕ Unit)).invFun)
      (some ((unaryUnit ((p.2 + 1) ^ p.1)).map (Equiv.refl Unit).invFun))
      (((p.1 + p.2 + 1) + 2 * (4 * p.2 + 6) ^ (p.1 + 1)) *
        ((encodeProdList unaryUnit unaryUnit p).length + 1) ^ 0) := by
    rintro ⟨k, b⟩
    change TM2OutputsInTime tm ((encodeProdList unaryUnit unaryUnit (k, b)).map id)
      (some ((unaryUnit ((b + 1) ^ k)).map id))
      (((k + b + 1) + 2 * (4 * b + 6) ^ (k + 1)) *
        ((encodeProdList unaryUnit unaryUnit (k, b)).length + 1) ^ 0)
    rw [List.map_id, List.map_id, encodeProdList_apply, unaryUnit_def, unaryUnit_def,
      unaryUnit_def, List.map_replicate, List.map_replicate]
    have htot :
        ∃ s ≤ ((k + b + 1) + 2 * (4 * b + 6) ^ (k + 1)) *
          ((List.replicate k (Sum.inl ()) ++ List.replicate b (Sum.inr ())).length + 1) ^ 0,
        (flip bind (TM2.step powUnaryProg))^[s]
          (some (powUnaryCfg (some 0)
            (List.replicate k (Sum.inl ()) ++ List.replicate b (Sum.inr ())) 0 0 0 0 0)) =
          some (powUnaryCfg none [] 0 0 0 0 ((b + 1) ^ k)) := by
      have hs0 := hsplitL k b 0; rw [Nat.add_zero] at hs0
      have hs1 := houter b k 1; rw [Nat.one_mul] at hs1
      rcases exists_iterate_trans hs0 hs1 with ⟨s, hs, hev⟩
      have hpl := powLoopBound_le b k 1
      simp only [pow_zero, mul_one]
      exact ⟨s, by omega, hev⟩
    exact @outputsInTimeOfExists (Fin 6) _ _ 0 5 powUnaryΓ
      (inferInstanceAs (Fintype (Unit ⊕ Unit))) (Fin 7) _ 0 (Bool × Bool) _ (false, false)
      powUnaryProg (List.replicate k (.inl ()) ++ List.replicate b (.inr ()))
      (List.replicate ((b + 1) ^ k) ()) _
      (powUnaryCfg (some 0)
        (List.replicate k (.inl ()) ++ List.replicate b (.inr ())) 0 0 0 0 0)
      (powUnaryCfg none [] 0 0 0 0 ((b + 1) ^ k))
      ⟨rfl, rfl, rfl,
        fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl; rfl]⟩
      ⟨rfl, rfl, rfl,
        fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
      htot
  exact { tm := tm, inputAlphabet := Equiv.refl (Unit ⊕ Unit),
          outputAlphabet := Equiv.refl Unit,
          outputsFun := hout }

/-- Binary-to-unary natural-number decoding `id : ℕ → ℕ` from `Computability.encodeBinaryNat` to
`Computability.unaryUnit` is computable in fixed-parameter tractable (`ComputableInFPTTime`) time
parameterized by `n`. -/
theorem computableInFPTTime_unary_of_binaryNat :
    ComputableInFPTTime encodeBinaryNat unaryUnit id id := by
  refine computableInFPTTime_iff.mpr ⟨fun n ↦ 2 * (2 * n + 4), 1, ?_, ⟨binToUnaryComputable⟩⟩
  exact computable_mul_fn (Computable.const 2)
    (computable_add_fn (computable_mul_fn (Computable.const 2) Computable.id) (Computable.const 4))

/-- Unary exponentiation `(k, b) ↦ (b + 1) ^ k` is computable in fixed-parameter tractable
(`ComputableInFPTTime`) time from `encodeProdList unaryUnit unaryUnit` to `unaryUnit` parameterized
by `Nat.pair p.1 p.2`. -/
theorem computableInFPTTime_pow_unary :
    ComputableInFPTTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ Nat.pair p.1 p.2)
      (fun p ↦ (p.2 + 1) ^ p.1) := by
  let g : ℕ → ℕ := fun z ↦
    ((Nat.unpair z).1 + (Nat.unpair z).2 + 1) + 2 * (4 * (Nat.unpair z).2 + 6) ^
      ((Nat.unpair z).1 + 1)
  have hu1 : Computable (fun z ↦ (Nat.unpair z).1) :=
    Computable.fst.comp Primrec.unpair.to_comp
  have hu2 : Computable (fun z ↦ (Nat.unpair z).2) :=
    Computable.snd.comp Primrec.unpair.to_comp
  have hg : Computable g :=
    computable_add_fn
      (computable_add_fn (computable_add_fn hu1 hu2) (Computable.const 1))
      (computable_mul_fn (Computable.const 2)
        (computable_natPow.comp
          (Computable.pair
            (computable_add_fn (computable_mul_fn (Computable.const 4) hu2) (Computable.const 6))
            (computable_add_fn hu1 (Computable.const 1)))))
  refine computableInFPTTime_iff.mpr ⟨g, 0, hg, ⟨powUnaryComputable.mono fun p ↦ ?_⟩⟩
  simp [g, Nat.unpair_pair]

/-- Concrete non-vacuity witness bundling signed list indexing
`([-7, 0, 12] : List ℤ).getD 0 0 = -7` with polynomial-time signed list concatenation, FPT
binary-to-unary decoding, and FPT unary exponentiation. -/
theorem exists_delimitedList_witness :
    ([-7, 0, 12] : List ℤ).getD 0 0 = -7 ∧
      ComputableInPolyTime (encodeProdList encodeBinaryIntList encodeBinaryIntList)
        encodeBinaryIntList (fun p ↦ p.1 ++ p.2) ∧
      ComputableInFPTTime encodeBinaryNat unaryUnit id id ∧
      ComputableInFPTTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ Nat.pair p.1 p.2)
        (fun p ↦ (p.2 + 1) ^ p.1) :=
  ⟨rfl, computableInPolyTime_append_binaryIntList, computableInFPTTime_unary_of_binaryNat,
    computableInFPTTime_pow_unary⟩

end FPTUnaryMachines

end Computability
