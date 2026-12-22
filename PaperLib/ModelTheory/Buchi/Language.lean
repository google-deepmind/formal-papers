module

public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.FinCases

/-!
# Büchi Arithmetic Language, Power-Valuation Function, and Non-Isolation Persistence

This module develops `Nat.powVal`, the algebraic first-order language `FirstOrder.Language.buchi`
of Büchi arithmetic $(0, S, +, V_p)$, syntactic length and quantifier-count measures, standard
base-$p$ structures `buchiStructureNat` and theories `buchiTheory`, semantics-preserving translation
from `Language.presburger`, and general first-order non-isolation persistence.

## Main declarations

- `Nat.powVal`, `Nat.powVal_def`, `Nat.powVal_zero`, `Nat.powVal_one`, `Nat.powVal_mul_left`,
  `Nat.powVal_eq_one_of_not_dvd`, `Nat.powVal_mul_add_of_lt`, `Nat.powVal_pos`, `Nat.powVal_dvd`,
  `Nat.powVal_eq_pow_iff`, `Nat.powVal_eq_self_iff`, `Nat.pow_dvd_iff_le_powVal`, `Nat.powVal_pow`,
  `Nat.powVal_eq_pow_multiplicity`.
- `FirstOrder.buchiFunc`, `FirstOrder.Language.buchi`, `FirstOrder.Language.buchi_def`,
  `FirstOrder.Language.instIsAlgebraicBuchi`, `FirstOrder.Language.buchiSymbolsEquiv`,
  `FirstOrder.Language.instFintypeBuchiSymbols`, `FirstOrder.Language.card_buchi`,
  `FirstOrder.Language.instCountableBuchiRelations`.
- `FirstOrder.Buchi.zeroTerm`, `FirstOrder.Buchi.succTerm`, `FirstOrder.Buchi.oneTerm`,
  `FirstOrder.Buchi.addTerm`, `FirstOrder.Buchi.vpTerm`, `FirstOrder.Buchi.termLength`,
  `FirstOrder.Buchi.formulaLength`, `FirstOrder.Language.BoundedFormula.numAll`,
  `FirstOrder.Buchi.leFormula`, `FirstOrder.Buchi.realize_leFormula`.
- `FirstOrder.Buchi.buchiZero`, `FirstOrder.Buchi.buchiSucc`, `FirstOrder.Buchi.buchiAdd`,
  `FirstOrder.Buchi.buchiVp`, `FirstOrder.Buchi.buchiStructureNat`, `FirstOrder.Buchi.buchiTheory`,
  `FirstOrder.Buchi.presburgerToBuchiTerm`, `FirstOrder.Buchi.presburgerToBuchiFormula`,
  `FirstOrder.Buchi.realize_presburgerToBuchiFormula`.
- `FirstOrder.Language.Theory.IsIsolatedType`, `FirstOrder.Language.Theory.isIsolatedType_def`,
  `FirstOrder.Language.Theory.isIsolatedType_iff`,
  `FirstOrder.Language.Theory.not_isIsolatedType_insert`.

## References

* Konstantin Kovalyov, *Axiomatization of Büchi arithmetic*, arXiv:2411.03043 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Power-Valuation Function `Nat.powVal` -/

namespace Nat

/-- For `p ≥ 2` and `n > 0`, `powVal p n` is the largest power of `p` dividing `n`; by
totalization, `powVal p 0 = 0`, and when `p < 2` and `n > 0` it returns `1`. -/
def powVal (p n : ℕ) : ℕ :=
  if 2 ≤ p ∧ 0 < n ∧ p ∣ n then p * powVal p (n / p)
  else if n = 0 then 0 else 1
termination_by n
decreasing_by rename_i h; exact Nat.div_lt_self h.2.1 (lt_of_lt_of_le (by decide) h.1)

/-- Definitional unfolding of `Nat.powVal`. -/
theorem powVal_def (p n : ℕ) :
    powVal p n = if 2 ≤ p ∧ 0 < n ∧ p ∣ n then p * powVal p (n / p)
      else if n = 0 then 0 else 1 := by rw [powVal]

@[simp, grind =] theorem powVal_zero (p : ℕ) : powVal p 0 = 0 := by rw [powVal_def]; simp

@[simp, grind =] theorem powVal_one (p : ℕ) : powVal p 1 = 1 := by
  rw [powVal_def, ite_eq_right (fun h ↦ absurd (Nat.dvd_one.mp h.2.2) (by omega))]; rfl

/-- Multiplying by `p ≥ 2` scales `Nat.powVal p` by `p`. -/
@[simp, grind =] theorem powVal_mul_left {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    powVal p (p * n) = p * powVal p n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hp0 : 0 < p := lt_of_lt_of_le (by decide) hp
    rw [powVal_def, ite_eq_left ⟨hp, Nat.mul_pos hp0 (Nat.pos_of_ne_zero hn),
      dvd_mul_right p n⟩, Nat.mul_div_cancel_left n hp0]

/-- When `p` does not divide `n`, `Nat.powVal p n = 1`. -/
theorem powVal_eq_one_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : powVal p n = 1 := by
  have hn : n ≠ 0 := fun h0 ↦ h (h0 ▸ dvd_zero p)
  rw [powVal_def, ite_eq_right (fun hc ↦ h hc.2.2), ite_eq_right hn]

/-- Adding a nonzero remainder `0 < i < p` to a multiple of `p ≥ 2` yields `Nat.powVal p = 1`. -/
theorem powVal_mul_add_of_lt {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {i : ℕ} (hi₀ : 0 < i) (hip : i < p) :
    powVal p (p * n + i) = 1 :=
  powVal_eq_one_of_not_dvd <| (Nat.not_dvd_iff_lt_mul_succ (p * n + i)
    (lt_of_lt_of_le (by decide) hp)).mpr ⟨n, Nat.lt_add_of_pos_right hi₀,
      by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left hip _⟩

/-- `Nat.powVal p n` is strictly positive whenever `0 < n`. -/
theorem powVal_pos (p : ℕ) {n : ℕ} (hn : 0 < n) : 0 < powVal p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [powVal_def]
    split_ifs with hcond h0
    · have hlt : n / p < n := Nat.div_lt_self hn (lt_of_lt_of_le (by decide) hcond.1)
      have hdiv_pos : 0 < n / p := by
        obtain ⟨k, hk⟩ := hcond.2.2
        have hk0 : 0 < k := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp only [Nat.mul_zero] at hk; omega
          · exact Nat.pos_of_ne_zero hk0
        rw [hk, Nat.mul_div_cancel_left k (lt_of_lt_of_le (by decide) hcond.1)]; exact hk0
      exact Nat.mul_pos (lt_of_lt_of_le (by decide) hcond.1) (ih (n / p) hlt hdiv_pos)
    · exact absurd h0 hn.ne'
    · exact Nat.zero_lt_one

/-- `Nat.powVal p n` divides `n` for all `p` and `n`. -/
theorem powVal_dvd (p n : ℕ) : powVal p n ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [powVal_def]
    split_ifs with hcond h0
    · have hlt : n / p < n := Nat.div_lt_self hcond.2.1 (lt_of_lt_of_le (by decide) hcond.1)
      calc
        p * powVal p (n / p) ∣ p * (n / p) := Nat.mul_dvd_mul_left p (ih (n / p) hlt)
        _ = n := Nat.mul_div_cancel' hcond.2.2
    · simp [h0]
    · exact one_dvd n

/-- For `p ≥ 2`, `Nat.powVal p (p ^ k) = p ^ k`. -/
theorem powVal_pow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : powVal p (p ^ k) = p ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ', powVal_mul_left hp, ih]

/-- For `p ≥ 2` and `0 < n`, `Nat.powVal p n = p ^ multiplicity p n`. -/
theorem powVal_eq_pow_multiplicity {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    powVal p n = p ^ multiplicity p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
    by_cases hdvd : p ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      have hm : 0 < m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hn
        · exact Nat.pos_of_ne_zero hm0
      have hm_lt : m < p * m := calc
        m = 1 * m := (Nat.one_mul m).symm
        _ < p * m := Nat.mul_lt_mul_of_pos_right hp1 hm
      rw [powVal_mul_left hp, ih m hm_lt hm, multiplicity_base_mul hp1 hm.ne', pow_succ']
    · rw [multiplicity_eq_zero_of_not_dvd hdvd, pow_zero]; exact powVal_eq_one_of_not_dvd hdvd

/-- For `p ≥ 2`, `Nat.powVal p n = p ^ k` if and only if `p ^ k ∣ n` and `¬ p ^ (k + 1) ∣ n`. -/
theorem powVal_eq_pow_iff {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    powVal p n = p ^ k ↔ p ^ k ∣ n ∧ ¬ p ^ (k + 1) ∣ n := by
  have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  rcases eq_or_ne n 0 with rfl | hn
  · simp [(Nat.pow_pos (Nat.zero_lt_of_lt hp1)).ne'.symm]
  · rw [powVal_eq_pow_multiplicity hp (Nat.pos_of_ne_zero hn), Nat.pow_right_inj hp1,
      pow_dvd_iff_le_multiplicity hp1.ne' hn, pow_dvd_iff_le_multiplicity hp1.ne' hn]; omega

/-- For `p ≥ 2` and `0 < n`, `Nat.powVal p n = n` if and only if `n` is a power of `p`. -/
theorem powVal_eq_self_iff {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    powVal p n = n ↔ ∃ k : ℕ, n = p ^ k :=
  ⟨fun h ↦ ⟨multiplicity p n, by rw [← powVal_eq_pow_multiplicity hp hn, h]⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ powVal_pow hp k⟩

/-- For `p ≥ 2` and `0 < n`, `p ^ k ∣ n` if and only if `p ^ k ≤ Nat.powVal p n`. -/
theorem pow_dvd_iff_le_powVal {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) (k : ℕ) :
    p ^ k ∣ n ↔ p ^ k ≤ powVal p n := by
  have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  rw [powVal_eq_pow_multiplicity hp hn, pow_dvd_iff_le_multiplicity hp1.ne' hn.ne',
    Nat.pow_le_pow_iff_right hp1]

/-- Concrete witness: `powVal 4 8 = 4` (for non-prime base `4`). -/
theorem powVal_four_eight : powVal 4 8 = 4 := by
  rw [show (8 : ℕ) = 4 * 2 by decide, powVal_mul_left (by decide),
    powVal_eq_one_of_not_dvd (by decide), Nat.mul_one]

/-- Concrete witness: `powVal 2 12 = 4`. -/
theorem powVal_two_twelve : powVal 2 12 = 4 := by
  rw [show (12 : ℕ) = 2 * (2 * 3) by decide, powVal_mul_left (by decide),
    powVal_mul_left (by decide), powVal_eq_one_of_not_dvd (by decide)]

/-- Concrete witness: `powVal 3 10 = 1`. -/
theorem powVal_three_ten : powVal 3 10 = 1 :=
  powVal_mul_add_of_lt (p := 3) (by decide) 3 (i := 1) (by decide) (by decide)

/-- Negative witness: `8` is not fixed by `Nat.powVal 4` (`powVal 4 8 ≠ 8`). -/
theorem powVal_four_eight_ne_eight : powVal 4 8 ≠ 8 := by rw [powVal_four_eight]; decide

end Nat

/-! ### 2. First-Order Language of Büchi Arithmetic `Language.buchi` -/

namespace FirstOrder

/-- Function symbols of Büchi arithmetic: `0`, unary successor `S`, binary addition `+`, and
unary $p$-power valuation `V_p`. -/
inductive buchiFunc : ℕ → Type
  /-- The nullary constant symbol `0`. -/ | zero : buchiFunc 0
  /-- The unary successor symbol `S`. -/ | succ : buchiFunc 1
  /-- The binary addition symbol `+`. -/ | add : buchiFunc 2
  /-- The unary $p$-power valuation symbol `V_p`. -/ | vp : buchiFunc 1
  deriving DecidableEq

namespace Language

/-- The algebraic first-order language of Büchi arithmetic $(0, S, +, V_p)$. -/
def buchi : Language := { Functions := buchiFunc, Relations := fun _ ↦ Empty }

/-- Definitional equation unfolding `Language.buchi`. -/
theorem buchi_def :
    Language.buchi = { Functions := buchiFunc, Relations := fun _ ↦ Empty } := rfl

/-- `Language.buchi` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicBuchi : Language.buchi.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Explicit bijection between `Language.buchi.Symbols` and `Fin 4`. -/
def buchiSymbolsEquiv : Language.buchi.Symbols ≃ Fin 4 where
  toFun
    | .inl ⟨0, .zero⟩ => 0 | .inl ⟨1, .succ⟩ => 1
    | .inl ⟨2, .add⟩ => 2 | .inl ⟨1, .vp⟩ => 3 | .inr ⟨_, r⟩ => r.elim
  invFun
    | 0 => .inl ⟨0, buchiFunc.zero⟩ | 1 => .inl ⟨1, buchiFunc.succ⟩
    | 2 => .inl ⟨2, buchiFunc.add⟩ | 3 => .inl ⟨1, buchiFunc.vp⟩
  left_inv
    | .inl ⟨0, .zero⟩ => rfl | .inl ⟨1, .succ⟩ => rfl
    | .inl ⟨2, .add⟩ => rfl | .inl ⟨1, .vp⟩ => rfl | .inr ⟨_, r⟩ => r.elim
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

@[simp, grind =] theorem buchiSymbolsEquiv_apply_inl {n : ℕ} (f : buchiFunc n) :
    buchiSymbolsEquiv (.inl ⟨n, f⟩) =
      match n, f with | 0, .zero => 0 | 1, .succ => 1 | 2, .add => 2 | 1, .vp => 3 := by
  cases f <;> rfl

/-- Finite enumeration of `Language.buchi.Symbols`. -/
instance instFintypeBuchiSymbols : Fintype Language.buchi.Symbols :=
  Fintype.ofEquiv (Fin 4) buchiSymbolsEquiv.symm

/-- The symbol cardinality of `Language.buchi` is `4`. -/
@[simp, grind =] theorem card_buchi : Language.buchi.card = 4 := by
  have h := Fintype.card_congr buchiSymbolsEquiv; rw [Language.card, Cardinal.mk_fintype, h]; rfl

/-- `Σ l, Language.buchi.Relations l` is countable (in fact empty). -/
instance instCountableBuchiRelations : Countable (Σ l, Language.buchi.Relations l) :=
  Function.Injective.countable
    (f := (Sum.inr : (Σ l, Language.buchi.Relations l) → Language.buchi.Symbols)) Sum.inr_injective

namespace BoundedFormula

/-- Number of universal quantifier constructors `all` appearing in a bounded formula over an
arbitrary language `L`. -/
def numAll {L : Language} {α : Type*} : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0 | _, .equal _ _ => 0 | _, .rel _ _ => 0
  | _, .imp φ ψ => numAll φ + numAll ψ | _, .all φ => 1 + numAll φ

section NumAllLemmas
variable {L : Language} {α : Type*} {n : ℕ}
@[simp, grind =] theorem numAll_falsum : (.falsum : L.BoundedFormula α n).numAll = 0 := rfl

@[simp, grind =] theorem numAll_bot : (⊥ : L.BoundedFormula α n).numAll = 0 := rfl

@[simp, grind =] theorem numAll_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁ =' t₂).numAll = 0 := rfl

@[simp, grind =] theorem numAll_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) : (BoundedFormula.rel R ts).numAll = 0 := rfl

@[simp, grind =] theorem numAll_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).numAll = φ.numAll + ψ.numAll := rfl

@[simp, grind =] theorem numAll_all (φ : L.BoundedFormula α (n + 1)) :
    (∀' φ).numAll = 1 + φ.numAll := rfl

@[simp, grind =] theorem numAll_not (φ : L.BoundedFormula α n) :
    (∼φ).numAll = φ.numAll := Nat.add_zero φ.numAll

@[simp, grind =] theorem numAll_top : (⊤ : L.BoundedFormula α n).numAll = 0 := rfl

@[simp, grind =] theorem numAll_inf (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).numAll = φ.numAll + ψ.numAll := by
  change ((φ.imp ψ.not).not).numAll = φ.numAll + ψ.numAll; simp

@[simp, grind =] theorem numAll_sup (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).numAll = φ.numAll + ψ.numAll := by
  change (φ.not.imp ψ).numAll = φ.numAll + ψ.numAll; simp

@[simp, grind =] theorem numAll_ex (φ : L.BoundedFormula α (n + 1)) :
    (∃' φ).numAll = 1 + φ.numAll := by
  change (φ.not.all.not).numAll = 1 + φ.numAll; simp
end NumAllLemmas

private lemma numAll_castLE {L : Language} {α : Type*} {k l : ℕ} (h : k ≤ l)
    (φ : L.BoundedFormula α k) : (φ.castLE h).numAll = φ.numAll := by
  induction φ generalizing l with
  | falsum => rfl | equal => rfl | rel => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | all _ ih => simp [ih]

/-- `numAll` is preserved by `BoundedFormula.relabel`. -/
@[simp, grind =] theorem numAll_relabel {L : Language} {α β : Type*} {m n : ℕ}
    (g : α → β ⊕ Fin m) (φ : L.BoundedFormula α n) : (φ.relabel g).numAll = φ.numAll := by
  induction φ with
  | falsum => rfl | equal => rfl | rel => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change (φ₁.relabel g).numAll + (φ₂.relabel g).numAll = φ₁.numAll + φ₂.numAll; rw [ih₁, ih₂]
  | all φ ih =>
    change 1 + ((φ.relabel g).castLE _).numAll = 1 + φ.numAll; rw [numAll_castLE, ih]

/-- `numAll` is preserved by `LHom.onBoundedFormula`. -/
@[simp, grind =] theorem numAll_onBoundedFormula {L L' : Language} (g : L →ᴸ L') {α : Type*}
    {n : ℕ} (φ : L.BoundedFormula α n) : (g.onBoundedFormula φ).numAll = φ.numAll := by
  induction φ with
  | falsum => rfl | equal => rfl | rel => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂] | all _ ih => simp [ih]

end BoundedFormula

end Language

/-! ### 3. Büchi Terms, Length Measures, Structures, and Theories -/

namespace Buchi

open Language Structure BoundedFormula

/-- `buchiFunc.zero` typed in `Language.buchi.Functions 0`. -/
abbrev zeroFunc : Language.buchi.Functions 0 := buchiFunc.zero

/-- `buchiFunc.succ` typed in `Language.buchi.Functions 1`. -/
abbrev succFunc : Language.buchi.Functions 1 := buchiFunc.succ

/-- `buchiFunc.add` typed in `Language.buchi.Functions 2`. -/
abbrev addFunc : Language.buchi.Functions 2 := buchiFunc.add

/-- `buchiFunc.vp` typed in `Language.buchi.Functions 1`. -/
abbrev vpFunc : Language.buchi.Functions 1 := buchiFunc.vp

section TermAlgebra

variable {α β : Type*}

/-- The constant zero term `0` in `Language.buchi.Term α`. -/
def zeroTerm : Language.buchi.Term α := Constants.term zeroFunc

theorem zeroTerm_def : (zeroTerm : Language.buchi.Term α) = Constants.term zeroFunc := rfl

/-- The unary successor term `S(t)` in `Language.buchi.Term α`. -/
def succTerm (t : Language.buchi.Term α) : Language.buchi.Term α := succFunc.apply₁ t

theorem succTerm_def (t : Language.buchi.Term α) : succTerm t = succFunc.apply₁ t := rfl

/-- The unit term `S(0)` in `Language.buchi.Term α`. -/
def oneTerm : Language.buchi.Term α := succTerm zeroTerm

theorem oneTerm_def : (oneTerm : Language.buchi.Term α) = succTerm zeroTerm := rfl

/-- The binary sum term `t₁ + t₂` in `Language.buchi.Term α`. -/
def addTerm (t₁ t₂ : Language.buchi.Term α) : Language.buchi.Term α := addFunc.apply₂ t₁ t₂

theorem addTerm_def (t₁ t₂ : Language.buchi.Term α) : addTerm t₁ t₂ = addFunc.apply₂ t₁ t₂ := rfl

/-- The unary valuation term `V_p(t)` in `Language.buchi.Term α`. -/
def vpTerm (t : Language.buchi.Term α) : Language.buchi.Term α := vpFunc.apply₁ t

theorem vpTerm_def (t : Language.buchi.Term α) : vpTerm t = vpFunc.apply₁ t := rfl

/-- Canonical `Zero` instance on `Language.buchi.Term α` given by `zeroTerm`. -/
instance instZeroTerm : Zero (Language.buchi.Term α) := ⟨zeroTerm⟩

theorem zero_def : (0 : Language.buchi.Term α) = zeroTerm := rfl

@[simp, grind =] theorem zeroTerm_eq_zero : (zeroTerm : Language.buchi.Term α) = 0 := rfl

/-- Canonical `One` instance on `Language.buchi.Term α` given by `oneTerm = succTerm 0`. -/
instance instOneTerm : One (Language.buchi.Term α) := ⟨oneTerm⟩

theorem one_def : (1 : Language.buchi.Term α) = oneTerm := rfl

@[simp, grind =] theorem oneTerm_eq_one : (oneTerm : Language.buchi.Term α) = 1 := rfl

/-- Canonical `Add` instance on `Language.buchi.Term α` given by `addTerm`. -/
instance instAddTerm : Add (Language.buchi.Term α) := ⟨addTerm⟩

theorem add_def (t₁ t₂ : Language.buchi.Term α) : t₁ + t₂ = addTerm t₁ t₂ := rfl

@[simp, grind =] theorem addTerm_eq_add (t₁ t₂ : Language.buchi.Term α) :
    addTerm t₁ t₂ = t₁ + t₂ := rfl

/-- Unary natural-number numeral cast `Nat.unaryCast` on `Language.buchi.Term α`. -/
instance instNatCastTerm : NatCast (Language.buchi.Term α) := ⟨Nat.unaryCast⟩

theorem natCast_def (n : ℕ) : (n : Language.buchi.Term α) = Nat.unaryCast n := rfl

@[simp, norm_cast, grind =] theorem natCast_zero : ((0 : ℕ) : Language.buchi.Term α) = 0 := rfl

@[simp, norm_cast, grind =] theorem natCast_succ (n : ℕ) :
    ((n + 1 : ℕ) : Language.buchi.Term α) = (n : Language.buchi.Term α) + 1 := rfl

/-- Iterated addition `n • t` on `Language.buchi.Term α` via `nsmulRec`. -/
instance instSMulNatTerm : SMul ℕ (Language.buchi.Term α) := ⟨nsmulRec⟩

theorem nsmul_def (n : ℕ) (t : Language.buchi.Term α) : n • t = nsmulRec n t := rfl

@[simp, grind =] theorem zero_nsmul (t : Language.buchi.Term α) : (0 : ℕ) • t = 0 := rfl

@[simp, grind =] theorem succ_nsmul (n : ℕ) (t : Language.buchi.Term α) :
    (n + 1) • t = n • t + t := rfl

@[simp, grind =] theorem relabel_zero (g : α → β) :
    (0 : Language.buchi.Term α).relabel g = 0 := by
  change Term.func zeroFunc _ = Term.func zeroFunc default; exact congr rfl (Subsingleton.elim _ _)

@[simp, grind =] theorem relabel_succTerm (g : α → β) (t : Language.buchi.Term α) :
    (succTerm t).relabel g = succTerm (t.relabel g) := by
  change Term.func succFunc _ = Term.func succFunc ![t.relabel g]
  exact congr rfl (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem relabel_one (g : α → β) :
    (1 : Language.buchi.Term α).relabel g = 1 := by
  change (succTerm (0 : Language.buchi.Term α)).relabel g = succTerm 0
  rw [relabel_succTerm, relabel_zero]

@[simp, grind =] theorem relabel_add (g : α → β) (t₁ t₂ : Language.buchi.Term α) :
    (t₁ + t₂).relabel g = t₁.relabel g + t₂.relabel g := by
  change Term.func addFunc _ = Term.func addFunc ![t₁.relabel g, t₂.relabel g]
  exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem relabel_vpTerm (g : α → β) (t : Language.buchi.Term α) :
    (vpTerm t).relabel g = vpTerm (t.relabel g) := by
  change Term.func vpFunc _ = Term.func vpFunc ![t.relabel g]
  exact congr rfl (funext fun i ↦ by fin_cases i; rfl)

end TermAlgebra

section LengthMeasures

variable {α β : Type*}

/-- Syntactic AST size of a `Language.buchi.Term α`. -/
def termLength : Language.buchi.Term α → ℕ
  | .var _ => 1 | .func .zero _ => 1
  | .func .succ ts => 1 + termLength (ts 0) | .func .vp ts => 1 + termLength (ts 0)
  | .func .add ts => 1 + termLength (ts 0) + termLength (ts 1)

@[simp, grind =] theorem termLength_var (a : α) :
    termLength (.var a : Language.buchi.Term α) = 1 := rfl

@[simp, grind =] theorem termLength_func_zero (ts : Fin 0 → Language.buchi.Term α) :
    termLength (.func .zero ts) = 1 := rfl

@[simp, grind =] theorem termLength_func_succ (ts : Fin 1 → Language.buchi.Term α) :
    termLength (.func .succ ts) = 1 + termLength (ts 0) := rfl

@[simp, grind =] theorem termLength_func_vp (ts : Fin 1 → Language.buchi.Term α) :
    termLength (.func .vp ts) = 1 + termLength (ts 0) := rfl

@[simp, grind =] theorem termLength_func_add (ts : Fin 2 → Language.buchi.Term α) :
    termLength (.func .add ts) = 1 + termLength (ts 0) + termLength (ts 1) := rfl

@[simp, grind =] theorem termLength_zero : termLength (0 : Language.buchi.Term α) = 1 := rfl

@[simp, grind =] theorem termLength_succTerm (t : Language.buchi.Term α) :
    termLength (succTerm t) = 1 + termLength t := rfl

@[simp, grind =] theorem termLength_one : termLength (1 : Language.buchi.Term α) = 2 := rfl

@[simp, grind =] theorem termLength_vpTerm (t : Language.buchi.Term α) :
    termLength (vpTerm t) = 1 + termLength t := rfl

@[simp, grind =] theorem termLength_add (t₁ t₂ : Language.buchi.Term α) :
    termLength (t₁ + t₂) = 1 + termLength t₁ + termLength t₂ := rfl

/-- Every Büchi term has length at least `1`. -/
theorem one_le_termLength (t : Language.buchi.Term α) : 1 ≤ termLength t := by
  cases t with | var _ => exact le_rfl | func f ts => cases f <;> dsimp [termLength] <;> omega

@[simp, grind =] theorem termLength_relabel (g : α → β) (t : Language.buchi.Term α) :
    termLength (t.relabel g) = termLength t := by
  induction t with | var => rfl | func f ts ih => cases f <;> simp [ih]

/-- Syntactic AST size of a `Language.buchi.BoundedFormula α n`. -/
def formulaLength : ∀ {n : ℕ}, Language.buchi.BoundedFormula α n → ℕ
  | _, .falsum => 1 | _, .equal t₁ t₂ => 1 + termLength t₁ + termLength t₂
  | _, .rel r _ => r.elim | _, .imp φ ψ => 1 + formulaLength φ + formulaLength ψ
  | _, .all φ => 1 + formulaLength φ

section FormulaLengthLemmas
variable {n : ℕ}
@[simp, grind =] theorem formulaLength_falsum :
    formulaLength (.falsum : Language.buchi.BoundedFormula α n) = 1 := rfl

@[simp, grind =] theorem formulaLength_bot :
    formulaLength (⊥ : Language.buchi.BoundedFormula α n) = 1 := rfl

@[simp, grind =] theorem formulaLength_equal (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    formulaLength (t₁ =' t₂) = 1 + termLength t₁ + termLength t₂ := rfl

@[simp, grind =] theorem formulaLength_imp (φ ψ : Language.buchi.BoundedFormula α n) :
    formulaLength (φ.imp ψ) = 1 + formulaLength φ + formulaLength ψ := rfl

@[simp, grind =] theorem formulaLength_all (φ : Language.buchi.BoundedFormula α (n + 1)) :
    formulaLength (∀' φ) = 1 + formulaLength φ := rfl

@[simp, grind =] theorem formulaLength_not (φ : Language.buchi.BoundedFormula α n) :
    formulaLength (∼φ) = 2 + formulaLength φ := by
  change formulaLength (φ.imp .falsum) = 2 + formulaLength φ
  simp only [formulaLength_imp, formulaLength_falsum]; omega

@[simp, grind =] theorem formulaLength_top :
    formulaLength (⊤ : Language.buchi.BoundedFormula α n) = 3 := rfl

@[simp, grind =] theorem formulaLength_inf (φ ψ : Language.buchi.BoundedFormula α n) :
    formulaLength (φ ⊓ ψ) = 5 + formulaLength φ + formulaLength ψ := by
  change formulaLength ((φ.imp ψ.not).not) = 5 + formulaLength φ + formulaLength ψ
  simp only [formulaLength_not, formulaLength_imp]; omega

@[simp, grind =] theorem formulaLength_sup (φ ψ : Language.buchi.BoundedFormula α n) :
    formulaLength (φ ⊔ ψ) = 3 + formulaLength φ + formulaLength ψ := by
  change formulaLength (φ.not.imp ψ) = 3 + formulaLength φ + formulaLength ψ
  simp only [formulaLength_imp, formulaLength_not]; omega

@[simp, grind =] theorem formulaLength_ex (φ : Language.buchi.BoundedFormula α (n + 1)) :
    formulaLength (∃' φ) = 5 + formulaLength φ := by
  change formulaLength (φ.not.all.not) = 5 + formulaLength φ
  simp only [formulaLength_not, formulaLength_all]; omega

/-- Every Büchi bounded formula has length at least `1`. -/
theorem one_le_formulaLength (φ : Language.buchi.BoundedFormula α n) : 1 ≤ formulaLength φ := by
  cases φ with
  | falsum => exact le_rfl | rel r _ => exact r.elim | _ => dsimp [formulaLength]; omega

/-- Order-defining Büchi formula `∃ z, t₁ + z = t₂` representing `t₁ ≤ t₂`. -/
def leFormula (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) : Language.buchi.BoundedFormula α n :=
  ∃' ((t₁.relabel (Sum.map id Fin.castSucc) + &(Fin.last n)) ='
    t₂.relabel (Sum.map id Fin.castSucc))

theorem leFormula_def (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    leFormula t₁ t₂ = ∃' ((t₁.relabel (Sum.map id Fin.castSucc) + &(Fin.last n)) ='
      t₂.relabel (Sum.map id Fin.castSucc)) := rfl

@[simp, grind =] theorem numAll_leFormula (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂).numAll = 1 := rfl
end FormulaLengthLemmas

end LengthMeasures

section StructureOps

variable (M : Type*) [Language.buchi.Structure M]

/-- Interpretation of the constant symbol `0` in a `Language.buchi.Structure M`. -/
def buchiZero : M := funMap zeroFunc ![]

theorem buchiZero_def : buchiZero M = funMap zeroFunc ![] := rfl

/-- Interpretation of the unary successor symbol `S` in a `Language.buchi.Structure M`. -/
def buchiSucc (x : M) : M := funMap succFunc ![x]

theorem buchiSucc_def (x : M) : buchiSucc M x = funMap succFunc ![x] := rfl

/-- Interpretation of the binary addition symbol `+` in a `Language.buchi.Structure M`. -/
def buchiAdd (x y : M) : M := funMap addFunc ![x, y]

theorem buchiAdd_def (x y : M) : buchiAdd M x y = funMap addFunc ![x, y] := rfl

/-- Interpretation of the unary valuation symbol `V_p` in a `Language.buchi.Structure M`. -/
def buchiVp (x : M) : M := funMap vpFunc ![x]

theorem buchiVp_def (x : M) : buchiVp M x = funMap vpFunc ![x] := rfl

variable {M}

@[simp, grind =] theorem funMap_zero (x : Fin 0 → M) : funMap zeroFunc x = buchiZero M :=
  congr rfl (Subsingleton.elim x ![])

@[simp, grind =] theorem funMap_succ (x : Fin 1 → M) : funMap succFunc x = buchiSucc M (x 0) :=
  congr rfl (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem funMap_add (x : Fin 2 → M) :
    funMap addFunc x = buchiAdd M (x 0) (x 1) :=
  congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =] theorem funMap_vp (x : Fin 1 → M) : funMap vpFunc x = buchiVp M (x 0) :=
  congr rfl (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem realize_zero {α : Type*} (v : α → M) :
    Term.realize v (0 : Language.buchi.Term α) = buchiZero M := by
  change Term.realize v (Constants.term zeroFunc) = buchiZero M
  rw [Constants.term, Term.realize_func, funMap_zero]

@[simp, grind =] theorem realize_succTerm {α : Type*} (v : α → M) (t : Language.buchi.Term α) :
    Term.realize v (succTerm t) = buchiSucc M (Term.realize v t) := by
  rw [succTerm, Term.realize_functions_apply₁, funMap_succ, Matrix.cons_val_zero]

@[simp, grind =] theorem realize_one {α : Type*} (v : α → M) :
    Term.realize v (1 : Language.buchi.Term α) = buchiSucc M (buchiZero M) := by
  change Term.realize v (succTerm zeroTerm) = buchiSucc M (buchiZero M); simp

@[simp, grind =] theorem realize_add {α : Type*} (v : α → M) (t₁ t₂ : Language.buchi.Term α) :
    Term.realize v (t₁ + t₂) = buchiAdd M (Term.realize v t₁) (Term.realize v t₂) := by
  change Term.realize v (addTerm t₁ t₂) = _; rw [addTerm, Term.realize_functions_apply₂, funMap_add]
  rfl

@[simp, grind =] theorem realize_vpTerm {α : Type*} (v : α → M) (t : Language.buchi.Term α) :
    Term.realize v (vpTerm t) = buchiVp M (Term.realize v t) := by
  rw [vpTerm, Term.realize_functions_apply₁, funMap_vp, Matrix.cons_val_zero]

/-- Realization of `leFormula t₁ t₂` in any `Language.buchi.Structure M`. -/
theorem realize_leFormula {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M)
    (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂).Realize v xs ↔
      ∃ z : M, buchiAdd M (t₁.realize (Sum.elim v xs)) z = t₂.realize (Sum.elim v xs) := by
  rw [leFormula, realize_ex]
  refine exists_congr fun z ↦ ?_
  have hrel (t : Language.buchi.Term (α ⊕ Fin n)) :
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs z)) =
        t.realize (Sum.elim v xs) := by
    rw [Term.realize_relabel]; congr 1; ext x; cases x <;> simp
  simp [realize_bdEqual, hrel]

end StructureOps

section StandardNatModel

/-- Standard base-`p` Büchi structure `(ℕ, 0, (· + 1), (· + ·), Nat.powVal p)` on `ℕ`.
This is intentionally not registered as a global instance because it depends on `p`. -/
@[instance_reducible]
def buchiStructureNat (p : ℕ) : Language.buchi.Structure ℕ where
  funMap
    | .zero, _ => 0 | .succ, x => x 0 + 1 | .add, x => x 0 + x 1 | .vp, x => Nat.powVal p (x 0)

@[simp] theorem buchiZero_buchiStructureNat (p : ℕ) :
    @buchiZero ℕ (buchiStructureNat p) = 0 := rfl

@[simp] theorem buchiSucc_buchiStructureNat (p x : ℕ) :
    @buchiSucc ℕ (buchiStructureNat p) x = x + 1 := rfl

@[simp] theorem buchiAdd_buchiStructureNat (p x y : ℕ) :
    @buchiAdd ℕ (buchiStructureNat p) x y = x + y := rfl

@[simp] theorem buchiVp_buchiStructureNat (p x : ℕ) :
    @buchiVp ℕ (buchiStructureNat p) x = Nat.powVal p x := rfl

@[simp] theorem realize_natCast_buchiStructureNat {α : Type*} (p : ℕ) (v : α → ℕ) (n : ℕ) :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) α v (n : Language.buchi.Term α) = n := by
  induction n with
  | zero => exact rfl
  | succ n ih => rw [natCast_succ, @realize_add ℕ (buchiStructureNat p) _ v, ih]; rfl

@[simp] theorem realize_ofNat_buchiStructureNat {α : Type*} (p : ℕ) (v : α → ℕ)
    (n : ℕ) [n.AtLeastTwo] :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) α v
      (ofNat(n) : Language.buchi.Term α) = ofNat(n) :=
  realize_natCast_buchiStructureNat p v n

@[simp] theorem realize_nsmul_buchiStructureNat {α : Type*} (p : ℕ) (v : α → ℕ)
    (n : ℕ) (t : Language.buchi.Term α) :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) α v (n • t) =
      n * @Term.realize Language.buchi ℕ (buchiStructureNat p) α v t := by
  induction n with
  | zero => rw [zero_nsmul, @realize_zero ℕ (buchiStructureNat p)]; simp
  | succ n ih =>
    rw [succ_nsmul, @realize_add ℕ (buchiStructureNat p), ih, buchiAdd_buchiStructureNat,
      Nat.add_one_mul]

@[simp] theorem realize_leFormula_buchiStructureNat {α : Type*} {n : ℕ} (p : ℕ)
    (v : α → ℕ) (xs : Fin n → ℕ) (t₁ t₂ : Language.buchi.Term (α ⊕ Fin n)) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) α n
        (leFormula t₁ t₂) v xs ↔
      @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t₁ ≤
        @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim v xs) t₂ := by
  rw [@realize_leFormula ℕ (buchiStructureNat p), le_iff_exists_add]
  exact exists_congr fun z ↦ eq_comm

/-- The complete first-order theory of base-`p` Büchi arithmetic `(ℕ, 0, S, +, V_p)`. -/
def buchiTheory (p : ℕ) : Language.buchi.Theory :=
  @Language.completeTheory Language.buchi ℕ (buchiStructureNat p)

/-- Definitional equation unfolding `buchiTheory p`. -/
theorem buchiTheory_def (p : ℕ) :
    buchiTheory p = @Language.completeTheory Language.buchi ℕ (buchiStructureNat p) := rfl

@[simp, grind =] theorem mem_buchiTheory_iff (p : ℕ) (φ : Language.buchi.Sentence) :
    φ ∈ buchiTheory p ↔ @Sentence.Realize Language.buchi ℕ (buchiStructureNat p) φ := Iff.rfl

/-- `buchiTheory p` is a complete first-order theory for every `p`. -/
theorem buchiTheory_isComplete (p : ℕ) : (buchiTheory p).IsComplete :=
  @Language.completeTheory.isComplete Language.buchi ℕ (buchiStructureNat p) inferInstance

/-- `ℕ` with `buchiStructureNat p` is a model of `buchiTheory p`. -/
theorem models_buchiTheory_nat (p : ℕ) :
    @Theory.Model Language.buchi ℕ (buchiStructureNat p) (buchiTheory p) :=
  @Language.model_completeTheory Language.buchi ℕ (buchiStructureNat p)

/-- Concrete positive witness: `V_4(4 + 4) = 4` holds in `buchiTheory 4`. -/
theorem mem_buchiTheory_four_vp_eight :
    ((vpTerm ((4 : Language.buchi.Term _) + 4) =' 4) : Language.buchi.Sentence) ∈
      buchiTheory 4 := by
  rw [mem_buchiTheory_iff]; simp [Sentence.Realize, Formula.Realize, Nat.powVal_four_eight]

/-- Concrete negative witness: `V_4(4 + 4) = 8` does not belong to `buchiTheory 4`. -/
theorem not_mem_buchiTheory_four_vp_eight_eq_eight :
    ((vpTerm ((4 : Language.buchi.Term _) + 4) =' 8) : Language.buchi.Sentence) ∉
      buchiTheory 4 := by
  rw [mem_buchiTheory_iff]; simp [Sentence.Realize, Formula.Realize, Nat.powVal_four_eight]

end StandardNatModel

section PresburgerTranslation

variable {α β : Type*}

/-- Translates a Presburger term `(0, 1, +)` into a Büchi term by `0 ↦ 0`, `1 ↦ S(0)`,
and `+ ↦ +`. -/
def presburgerToBuchiTerm : Language.presburger.Term α → Language.buchi.Term α
  | .var a => .var a | .func .zero _ => 0 | .func .one _ => succTerm 0
  | .func .add ts => presburgerToBuchiTerm (ts 0) + presburgerToBuchiTerm (ts 1)

@[simp, grind =] theorem presburgerToBuchiTerm_var (a : α) :
    presburgerToBuchiTerm (.var a : Language.presburger.Term α) = .var a := rfl

@[simp, grind =] theorem presburgerToBuchiTerm_zero :
    presburgerToBuchiTerm (0 : Language.presburger.Term α) = 0 := rfl

@[simp, grind =] theorem presburgerToBuchiTerm_one :
    presburgerToBuchiTerm (1 : Language.presburger.Term α) = 1 := rfl

@[simp, grind =] theorem presburgerToBuchiTerm_add (t₁ t₂ : Language.presburger.Term α) :
    presburgerToBuchiTerm (t₁ + t₂) = presburgerToBuchiTerm t₁ + presburgerToBuchiTerm t₂ := rfl

@[simp, grind =] theorem presburgerToBuchiTerm_natCast (n : ℕ) :
    presburgerToBuchiTerm (n : Language.presburger.Term α) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Language.presburger.natCast_succ, presburgerToBuchiTerm_add, ih,
      presburgerToBuchiTerm_one, natCast_succ]

@[simp, grind =] theorem presburgerToBuchiTerm_nsmul (n : ℕ) (t : Language.presburger.Term α) :
    presburgerToBuchiTerm (n • t) = n • presburgerToBuchiTerm t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Language.presburger.succ_nsmul, presburgerToBuchiTerm_add, ih, succ_nsmul]

@[simp, grind =] theorem presburgerToBuchiTerm_relabel (g : α → β)
    (t : Language.presburger.Term α) :
    presburgerToBuchiTerm (t.relabel g) = (presburgerToBuchiTerm t).relabel g := by
  induction t with | var => rfl | func f ts ih => cases f <;> simp [presburgerToBuchiTerm, ih]

/-- Translates a Presburger bounded formula into a Büchi bounded formula by mapping terms along
`presburgerToBuchiTerm`. -/
def presburgerToBuchiFormula :
    ∀ {n : ℕ}, Language.presburger.BoundedFormula α n → Language.buchi.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (presburgerToBuchiTerm t₁) =' (presburgerToBuchiTerm t₂)
  | _, .rel r _ => r.elim
  | _, .imp φ ψ => (presburgerToBuchiFormula φ).imp (presburgerToBuchiFormula ψ)
  | _, .all φ => (presburgerToBuchiFormula φ).all

section FormulaTransLemmas
variable {n : ℕ}
@[simp, grind =] theorem presburgerToBuchiFormula_falsum :
    presburgerToBuchiFormula (.falsum : Language.presburger.BoundedFormula α n) = .falsum := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_bot :
    presburgerToBuchiFormula (⊥ : Language.presburger.BoundedFormula α n) = ⊥ := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_equal
    (t₁ t₂ : Language.presburger.Term (α ⊕ Fin n)) :
    presburgerToBuchiFormula (t₁ =' t₂) =
      (presburgerToBuchiTerm t₁) =' (presburgerToBuchiTerm t₂) := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_imp
    (φ ψ : Language.presburger.BoundedFormula α n) :
    presburgerToBuchiFormula (φ.imp ψ) =
      (presburgerToBuchiFormula φ).imp (presburgerToBuchiFormula ψ) := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_all
    (φ : Language.presburger.BoundedFormula α (n + 1)) :
    presburgerToBuchiFormula (∀' φ) = ∀' (presburgerToBuchiFormula φ) := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_not (φ : Language.presburger.BoundedFormula α n) :
    presburgerToBuchiFormula (∼φ) = ∼(presburgerToBuchiFormula φ) := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_top :
    presburgerToBuchiFormula (⊤ : Language.presburger.BoundedFormula α n) = ⊤ := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_inf
    (φ ψ : Language.presburger.BoundedFormula α n) :
    presburgerToBuchiFormula (φ ⊓ ψ) = presburgerToBuchiFormula φ ⊓ presburgerToBuchiFormula ψ :=
  rfl

@[simp, grind =] theorem presburgerToBuchiFormula_sup
    (φ ψ : Language.presburger.BoundedFormula α n) :
    presburgerToBuchiFormula (φ ⊔ ψ) = presburgerToBuchiFormula φ ⊔ presburgerToBuchiFormula ψ :=
  rfl

@[simp, grind =] theorem presburgerToBuchiFormula_ex
    (φ : Language.presburger.BoundedFormula α (n + 1)) :
    presburgerToBuchiFormula (∃' φ) = ∃' (presburgerToBuchiFormula φ) := rfl

@[simp, grind =] theorem presburgerToBuchiFormula_alls
    (φ : Language.presburger.BoundedFormula α n) :
    presburgerToBuchiFormula φ.alls = (presburgerToBuchiFormula φ).alls := by
  induction n with | zero => rfl | succ n ih => exact ih (∀' φ)

@[simp, grind =] theorem presburgerToBuchiFormula_exs
    (φ : Language.presburger.BoundedFormula α n) :
    presburgerToBuchiFormula φ.exs = (presburgerToBuchiFormula φ).exs := by
  induction n with | zero => rfl | succ n ih => exact ih (∃' φ)
end FormulaTransLemmas

/-- `presburgerToBuchiTerm` preserves term realization whenever `Language.presburger.Structure M`
matches `(buchiZero M, buchiSucc M (buchiZero M), buchiAdd M)` in a `Language.buchi.Structure M`. -/
theorem realize_presburgerToBuchiTerm {M : Type*} [Language.buchi.Structure M]
    [Language.Structure Language.presburger M]
    (hzero : funMap (L := Language.presburger) presburgerFunc.zero ![] = buchiZero M)
    (hone : funMap (L := Language.presburger) presburgerFunc.one ![] = buchiSucc M (buchiZero M))
    (hadd : ∀ x y : M,
      funMap (L := Language.presburger) presburgerFunc.add ![x, y] = buchiAdd M x y)
    (v : α → M) (t : Language.presburger.Term α) :
    (presburgerToBuchiTerm t).realize v = t.realize v := by
  induction t with
  | var => rfl
  | func f ts ih =>
    cases f with
    | zero =>
      simp only [presburgerToBuchiTerm, realize_zero]
      rw [← hzero]; exact congr rfl (Subsingleton.elim ![] _)
    | one =>
      simp only [presburgerToBuchiTerm, realize_succTerm, realize_zero]
      rw [← hone]; exact congr rfl (Subsingleton.elim ![] _)
    | add =>
      simp only [presburgerToBuchiTerm, realize_add, ih]
      rw [← hadd]; exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

/-- `presburgerToBuchiFormula` preserves formula realization whenever
`Language.presburger.Structure M` matches `(buchiZero M, buchiSucc M (buchiZero M), buchiAdd M)`
in a `Language.buchi.Structure M`. -/
theorem realize_presburgerToBuchiFormula {M : Type*} {n : ℕ} [Language.buchi.Structure M]
    [Language.Structure Language.presburger M]
    (hzero : funMap (L := Language.presburger) presburgerFunc.zero ![] = buchiZero M)
    (hone : funMap (L := Language.presburger) presburgerFunc.one ![] = buchiSucc M (buchiZero M))
    (hadd : ∀ x y : M,
      funMap (L := Language.presburger) presburgerFunc.add ![x, y] = buchiAdd M x y)
    (φ : Language.presburger.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (presburgerToBuchiFormula φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal =>
    simp [presburgerToBuchiFormula, BoundedFormula.Realize,
      realize_presburgerToBuchiTerm hzero hone hadd]
  | rel r _ => exact r.elim
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp [ih]

/-- Over `ℕ`, `presburgerToBuchiFormula` preserves realization between the standard Presburger
structure and `buchiStructureNat p`. -/
theorem realize_presburgerToBuchiFormula_nat {n : ℕ} (p : ℕ)
    (φ : Language.presburger.BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) α n
        (presburgerToBuchiFormula φ) v xs ↔
      φ.Realize v xs :=
  @realize_presburgerToBuchiFormula α ℕ n (buchiStructureNat p) inferInstance
    rfl rfl (fun _ _ ↦ rfl) φ v xs

end PresburgerTranslation

end Buchi

/-! ### 4. General Non-Isolation Persistence (`Theory.IsIsolatedType`) -/

namespace Language.Theory

section NonIsolation

variable {L : Language}

/-- A partial `n`-type `p : Set (L.BoundedFormula Empty n)` is *isolated* over a theory `T` if
some formula `φ : L.BoundedFormula Empty n` is consistent with `T` and `T`-entails every formula
in `p` from `φ`. -/
def IsIsolatedType (T : L.Theory) {n : ℕ} (p : Set (L.BoundedFormula Empty n)) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p, T ⊨ᵇ (φ.imp ψ).alls

/-- Definitional equation unfolding `Theory.IsIsolatedType`. -/
theorem isIsolatedType_def (T : L.Theory) {n : ℕ} (p : Set (L.BoundedFormula Empty n)) :
    T.IsIsolatedType p =
      (∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p, T ⊨ᵇ (φ.imp ψ).alls) := rfl

/-- Characterization of `Theory.IsIsolatedType`. -/
@[grind =] theorem isIsolatedType_iff {T : L.Theory} {n : ℕ}
    {p : Set (L.BoundedFormula Empty n)} :
    T.IsIsolatedType p ↔
      ∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p, T ⊨ᵇ (φ.imp ψ).alls := Iff.rfl

private lemma realize_relabel_emptyElim_sentence {M : Type*} [L.Structure M]
    {n : ℕ} (ψ : L.Sentence) (v : Empty → M) (xs : Fin n → M) :
    (BoundedFormula.relabel (Empty.elim : Empty → Empty ⊕ Fin n) ψ).Realize v xs ↔ M ⊨ ψ := by
  rw [BoundedFormula.realize_relabel]
  have hv : (Sum.elim v (xs ∘ Fin.castAdd 0) ∘ (Empty.elim : Empty → Empty ⊕ Fin n)) =
      (default : Empty → M) := Subsingleton.elim _ _
  have hxs : (xs ∘ Fin.natAdd n : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [hv, hxs]; rfl

/-- **Non-isolation persistence**: if a partial `n`-type `p` is not isolated over `T`, then it
remains non-isolated over `insert ψ T` for any sentence `ψ : L.Sentence`. -/
theorem not_isIsolatedType_insert {T : L.Theory} {n : ℕ}
    {p : Set (L.BoundedFormula Empty n)} (ψ : L.Sentence) (hp : ¬ T.IsIsolatedType p) :
    ¬ (insert ψ T).IsIsolatedType p := by
  rintro ⟨φ, hsat, hent⟩
  apply hp
  let ψ' : L.BoundedFormula Empty n :=
    BoundedFormula.relabel (Empty.elim : Empty → Empty ⊕ Fin n) ψ
  refine ⟨φ ⊓ ψ', ?_, ?_⟩
  · obtain ⟨M⟩ := hsat
    have hM := model_insert_iff.mp M.is_model
    have hM_ins := model_insert_iff.mp hM.2
    have hMT : M ⊨ T := hM_ins.2
    have hMψ : M ⊨ ψ := hM_ins.1
    have hex0 := hM.1
    rw [Sentence.Realize, BoundedFormula.realize_exs] at hex0
    obtain ⟨xs, hxs⟩ := hex0
    have hex : M ⊨ (φ ⊓ ψ').exs := by
      rw [Sentence.Realize, BoundedFormula.realize_exs]
      exact ⟨xs, BoundedFormula.realize_inf.mpr
        ⟨hxs, (realize_relabel_emptyElim_sentence ψ _ xs).mpr hMψ⟩⟩
    have hmodel : M ⊨ insert (φ ⊓ ψ').exs T := model_insert_iff.mpr ⟨hex, hMT⟩
    exact Model.isSatisfiable M
  · intro θ hθ
    rw [models_sentence_iff]
    intro M
    have hMT : M ⊨ T := M.is_model
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf]
    rintro ⟨hφ, hψ'⟩
    have hMψ : M ⊨ ψ := (realize_relabel_emptyElim_sentence ψ _ xs).mp hψ'
    have hMins : M ⊨ insert ψ T := model_insert_iff.mpr ⟨hMψ, hMT⟩
    have hent_M : M ⊨ (φ.imp θ).alls := (hent θ hθ).realize_sentence M
    have hent_xs := (BoundedFormula.realize_alls (M := M)).mp hent_M xs
    exact (BoundedFormula.realize_imp.mp hent_xs) hφ

end NonIsolation

section Witnesses

/-- Positive witness: over `Language.empty` and `Language.empty.completeTheory (Fin 2)`, the
complete `2`-type of `![(0 : Fin 2), 0]` is isolated (by `&0 =' &1`). -/
theorem isIsolatedType_empty_fin_two :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    (Language.empty.completeTheory (Fin 2)).IsIsolatedType
      {ψ : Language.empty.BoundedFormula Empty 2 |
        ψ.Realize Empty.elim ![(0 : Fin 2), 0]} := by
  dsimp only
  let instFin2 : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let T := Language.empty.completeTheory (Fin 2)
  let eq01 : Language.empty.BoundedFormula Empty 2 :=
    (Term.var (Sum.inr 0)) =' (Term.var (Sum.inr 1))
  refine ⟨eq01, ?_, fun ψ hψ ↦ ?_⟩
  · have hex : Fin 2 ⊨ eq01.exs := by
      rw [Sentence.Realize, BoundedFormula.realize_exs]; exact ⟨![(0 : Fin 2), 0], rfl⟩
    have hmodel : Fin 2 ⊨ insert eq01.exs T :=
      model_insert_iff.mpr ⟨hex, Language.model_completeTheory⟩
    exact Model.isSatisfiable (Fin 2)
  · rw [models_sentence_iff]; intro M
    have hFin2 : Fin 2 ⊨ (eq01.imp ψ).alls := by
      rw [Sentence.Realize, BoundedFormula.realize_alls]; intro xs hxs
      have h01 : xs 0 = xs 1 := by simpa [eq01] using hxs
      let e : Fin 2 ≃[Language.empty] Fin 2 :=
        { toEquiv := _root_.Equiv.swap (0 : Fin 2) (xs 0)
          map_fun' := fun {_} f ↦ f.elim, map_rel' := fun {_} r ↦ r.elim }
      have he := (StrongHomClass.realize_boundedFormula e ψ
        (v := Empty.elim) (xs := ![(0 : Fin 2), 0])).mpr hψ
      have hv : e ∘ (Empty.elim : Empty → Fin 2) = Empty.elim := Subsingleton.elim _ _
      have hvec : e ∘ ![(0 : Fin 2), 0] = xs := funext fun i ↦ by
        fin_cases i
        · exact Equiv.swap_apply_left (0 : Fin 2) (xs 0)
        · exact (Equiv.swap_apply_left (0 : Fin 2) (xs 0)).trans h01
      rw [hv, hvec] at he; convert he
    exact M.is_model.realize_of_mem _ hFin2

private def constIdxNat : (Language.empty[[ℕ]]).BoundedFormula Empty 1 → ℕ
  | .imp (.equal _ (.func (l := 0) (Sum.inr k) _)) .falsum => k | _ => 0

/-- Negative witness: over `Language.empty[[ℕ]]` and the complete theory of `ℕ` (interpreting each
constant `k : ℕ` by `k`), the partial `1`-type omitting every standard constant `{∼(&0 =' k) | k}`
is finitely satisfiable yet not isolated. -/
theorem not_isIsolatedType_empty_withConstants_nat :
    let _ : Language.empty.Structure ℕ := Language.emptyStructure
    let _ : (constantsOn ℕ).Structure ℕ := constantsOn.structure id
    let L₀ := Language.empty[[ℕ]]
    let T := L₀.completeTheory ℕ
    let p : Set (L₀.BoundedFormula Empty 1) :=
      Set.range fun k : ℕ ↦ ∼((&0 : L₀.Term (Empty ⊕ Fin 1)) =' Constants.term (Sum.inr k))
    (∀ s : Finset (L₀.BoundedFormula Empty 1), (s : Set _) ⊆ p →
      (insert (s.toList.foldr (· ⊓ ·) ⊤).exs T).IsSatisfiable) ∧ ¬ T.IsIsolatedType p := by
  dsimp only
  let instEmpty : Language.empty.Structure ℕ := Language.emptyStructure
  let instConst : (constantsOn ℕ).Structure ℕ := constantsOn.structure id
  let L₀ := Language.empty[[ℕ]]; let T := L₀.completeTheory ℕ
  let p : Set (L₀.BoundedFormula Empty 1) :=
    Set.range fun k : ℕ ↦ ∼((&0 : L₀.Term (Empty ⊕ Fin 1)) =' Constants.term (Sum.inr k))
  refine ⟨fun s hs ↦ ?_, fun hiso ↦ ?_⟩
  · let m : ℕ := s.sup constIdxNat + 1
    have hm : ∀ θ ∈ s, θ.Realize Empty.elim ![m] := by
      intro θ hθ; obtain ⟨k, rfl⟩ := hs hθ
      have hk_eq : constIdxNat
          (∼((&0 : L₀.Term (Empty ⊕ Fin 1)) =' Constants.term (Sum.inr k))) = k := rfl
      have hle : k ≤ s.sup constIdxNat := hk_eq ▸ Finset.le_sup (f := constIdxNat) hθ
      change m ≠ k; omega
    have hex : ℕ ⊨ (s.toList.foldr (· ⊓ ·) ⊤).exs := by
      rw [Sentence.Realize, BoundedFormula.realize_exs]
      refine ⟨![m], (BoundedFormula.realize_foldr_inf _ _ _).mpr fun θ hθ ↦ ?_⟩
      convert hm θ (Finset.mem_toList.mp hθ)
    have hmodel : ℕ ⊨ insert (s.toList.foldr (· ⊓ ·) ⊤).exs T :=
      model_insert_iff.mpr ⟨hex, Language.model_completeTheory⟩
    exact Model.isSatisfiable ℕ
  · obtain ⟨φ, hsat, hent⟩ := hiso; obtain ⟨M⟩ := hsat
    have hM := model_insert_iff.mp M.is_model; have hMT : M ⊨ T := hM.2
    have hNat_ex : ℕ ⊨ φ.exs := (realize_iff_of_model_completeTheory ℕ M φ.exs).mp hM.1
    rw [Sentence.Realize, BoundedFormula.realize_exs] at hNat_ex
    obtain ⟨xs, hxs⟩ := hNat_ex; let x : ℕ := xs 0
    have hent_nat : ℕ ⊨ (φ.imp ∼((&0 : L₀.Term (Empty ⊕ Fin 1)) ='
        Constants.term (Sum.inr x))).alls := (hent _ ⟨x, rfl⟩).realize_sentence ℕ
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hent_nat
    have hnot := hent_nat xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
      at hnot
    exact hnot hxs rfl

/-- Negative witness in Büchi arithmetic: for every `p`, the nonstandard `1`-type omitting all
numerals `{∼(&0 =' k) | k : ℕ}` is not isolated over `Buchi.buchiTheory p`. -/
theorem not_isIsolatedType_buchiTheory (p : ℕ) :
    ¬ (Buchi.buchiTheory p).IsIsolatedType
      (Set.range fun k : ℕ ↦
        ∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) =' (k : Language.buchi.Term _))) := by
  rintro ⟨φ, hsat, hent⟩; obtain ⟨M⟩ := hsat
  have hM := model_insert_iff.mp M.is_model
  let instNat := Buchi.buchiStructureNat p
  have hMT : M ⊨ Language.buchi.completeTheory ℕ := hM.2
  have hNat_ex : @Sentence.Realize Language.buchi ℕ instNat φ.exs :=
    (@realize_iff_of_model_completeTheory Language.buchi ℕ M instNat _ _ φ.exs).mp hM.1
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hNat_ex
  obtain ⟨xs, hxs⟩ := hNat_ex; let x : ℕ := xs 0
  have hent_nat : @Sentence.Realize Language.buchi ℕ instNat
      (φ.imp ∼((&0 : Language.buchi.Term (Empty ⊕ Fin 1)) ='
        (x : Language.buchi.Term _))).alls :=
    @ModelsBoundedFormula.realize_sentence Language.buchi (Buchi.buchiTheory p) _
      (hent _ ⟨x, rfl⟩) ℕ instNat (Buchi.models_buchiTheory_nat p) inferInstance
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hent_nat
  have hnot := hent_nat xs
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
    at hnot
  exact hnot hxs (by simp [x])

end Witnesses

end Language.Theory

end FirstOrder
