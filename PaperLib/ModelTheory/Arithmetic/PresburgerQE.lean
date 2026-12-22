module

public import PaperLib.ModelTheory.Arithmetic.PresburgerTheory
public import Mathlib.ModelTheory.Satisfiability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Cooper Quantifier Elimination and Completeness for Ordered Presburger Arithmetic

This module formalizes Cooper-style quantifier elimination for `FirstOrder.OrderedPresburger`'s
first-order theory `orderedPresburgerTheory` ($\mathsf{Pr}_{\le}$) in the signature `(0, 1, +, ≤)`,
decidability of $\mathsf{Pr}_{\le}$-sentences in every compatible model, canonical algebraic and
order extraction from abstract models, completeness `orderedPresburgerTheory_isComplete`, and
concrete semantic entailment witnesses.

## Main declarations

- `FirstOrder.OrderedPresburger.LinExpr`, `FirstOrder.OrderedPresburger.LinExpr.eval`,
  `FirstOrder.OrderedPresburger.LinExpr.splitLast`,
  `FirstOrder.OrderedPresburger.LinExpr.substLast`, `FirstOrder.OrderedPresburger.LinExpr.ofTerm`:
  linear expressions, evaluation, and term compilation.
- `FirstOrder.OrderedPresburger.PresAtom`, `FirstOrder.OrderedPresburger.PresQF`,
  `FirstOrder.OrderedPresburger.PresQF.toNNF`, `FirstOrder.OrderedPresburger.PresQF.toDNF`:
  inequality and congruence atoms, quantifier-free formulas, NNF, and DNF.
- `FirstOrder.OrderedPresburger.elimExConjunction`, `FirstOrder.OrderedPresburger.elimExQF`,
  `FirstOrder.OrderedPresburger.qeBoundedFormula`, `FirstOrder.OrderedPresburger.evalPresQF0`:
  Cooper lower-bound existential elimination and closed sentence evaluation.
- `FirstOrder.OrderedPresburger.compatibleOrderedPresburgerOfStructure`,
  `FirstOrder.OrderedPresburger.linearOrderOfOrderedPresburger`,
  `FirstOrder.OrderedPresburger.addCommMonoidWithOneOfOrderedPresburger`,
  `FirstOrder.OrderedPresburger.orderedPresburgerTheory_isComplete`: abstract model extraction and
  completeness of `orderedPresburgerTheory`.

## References

* Łukasz Kamiński, *Definable sets in Skolem arithmetic*, arXiv:2510.02062 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.OrderedPresburger

open Language Structure BoundedFormula

/-! ### 1. Linear Expressions, Presburger Atoms, and Model Arithmetic Laws -/

private lemma nsmul_cast_eq {M : Type*} [AddMonoidWithOne M] (c m : ℕ) :
    c • (m : M) = ((c * m : ℕ) : M) := by
  rw [← nsmul_one m, ← mul_nsmul, mul_comm, nsmul_one]

/-- A linear expression `c + ∑ i, coeff i • xᵢ` over `n` variables with natural coefficients. -/
@[ext]
structure LinExpr (n : ℕ) where
  /-- Constant natural-number term. -/
  const : ℕ
  /-- Variable coefficients indexed by `Fin n`. -/
  coeff : Fin n → ℕ

namespace LinExpr

/-- Evaluation of a linear expression `e : LinExpr n` in any `AddCommMonoidWithOne M`. -/
def eval {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] (e : LinExpr n) (xs : Fin n → M) : M :=
  (e.const : M) + ∑ i : Fin n, e.coeff i • xs i

/-- Definitional equation unfolding `LinExpr.eval`. -/
theorem eval_def {n : ℕ} {M : Type*} [AddCommMonoidWithOne M]
    (e : LinExpr n) (xs : Fin n → M) :
    e.eval xs = (e.const : M) + ∑ i : Fin n, e.coeff i • xs i := rfl

/-- The identically zero linear expression. -/
def zero {n : ℕ} : LinExpr n := ⟨0, fun _ ↦ 0⟩
/-- Constant linear expression representing the natural numeral `c`. -/
def constExpr {n : ℕ} (c : ℕ) : LinExpr n := ⟨c, fun _ ↦ 0⟩
/-- Variable linear expression representing the `i`-th coordinate `xᵢ`. -/
def var {n : ℕ} (i : Fin n) : LinExpr n := ⟨0, fun j ↦ if j = i then 1 else 0⟩
/-- Sum of two linear expressions. -/
def add {n : ℕ} (e₁ e₂ : LinExpr n) : LinExpr n :=
  ⟨e₁.const + e₂.const, fun i ↦ e₁.coeff i + e₂.coeff i⟩
/-- Natural-number scalar multiple of a linear expression. -/
def smul {n : ℕ} (c : ℕ) (e : LinExpr n) : LinExpr n :=
  ⟨c * e.const, fun i ↦ c * e.coeff i⟩
/-- Splits `e : LinExpr (n + 1)` into `(rest, lastCoeff)` where `e = rest + lastCoeff • xₙ`. -/
def splitLast {n : ℕ} (e : LinExpr (n + 1)) : LinExpr n × ℕ :=
  (⟨e.const, fun i ↦ e.coeff i.castSucc⟩, e.coeff (Fin.last n))
/-- Substitutes `t : LinExpr n` for the last variable `Fin.last n` in `e : LinExpr (n + 1)`. -/
def substLast {n : ℕ} (e : LinExpr (n + 1)) (t : LinExpr n) : LinExpr n :=
  e.splitLast.1.add (t.smul e.splitLast.2)

/-- Definitional equation unfolding `LinExpr.zero`. -/
theorem zero_def {n : ℕ} : (zero : LinExpr n) = ⟨0, fun _ ↦ 0⟩ := rfl
/-- Definitional equation unfolding `LinExpr.constExpr`. -/
theorem constExpr_def {n : ℕ} (c : ℕ) : (constExpr c : LinExpr n) = ⟨c, fun _ ↦ 0⟩ := rfl
/-- Definitional equation unfolding `LinExpr.var`. -/
theorem var_def {n : ℕ} (i : Fin n) :
    (var i : LinExpr n) = ⟨0, fun j ↦ if j = i then 1 else 0⟩ := rfl
/-- Definitional equation unfolding `LinExpr.add`. -/
theorem add_def {n : ℕ} (e₁ e₂ : LinExpr n) :
    e₁.add e₂ = ⟨e₁.const + e₂.const, fun i ↦ e₁.coeff i + e₂.coeff i⟩ := rfl
/-- Definitional equation unfolding `LinExpr.smul`. -/
theorem smul_def {n : ℕ} (c : ℕ) (e : LinExpr n) :
    e.smul c = ⟨c * e.const, fun i ↦ c * e.coeff i⟩ := rfl
/-- Definitional equation unfolding `LinExpr.splitLast`. -/
theorem splitLast_def {n : ℕ} (e : LinExpr (n + 1)) :
    e.splitLast = (⟨e.const, fun i ↦ e.coeff i.castSucc⟩, e.coeff (Fin.last n)) := rfl
/-- Definitional equation unfolding `LinExpr.substLast`. -/
theorem substLast_def {n : ℕ} (e : LinExpr (n + 1)) (t : LinExpr n) :
    e.substLast t = e.splitLast.1.add (t.smul e.splitLast.2) := rfl

section EvalLemmas

variable {n : ℕ} {M : Type*} [AddCommMonoidWithOne M]

/-- Evaluation of `LinExpr.zero` equals `0`. -/
@[simp, grind =] theorem eval_zero (xs : Fin n → M) : (zero : LinExpr n).eval xs = 0 := by
  simp [eval, zero]
/-- Evaluation of `LinExpr.constExpr c` equals `(c : M)`. -/
@[simp, grind =] theorem eval_constExpr (c : ℕ) (xs : Fin n → M) :
    (constExpr c : LinExpr n).eval xs = (c : M) := by
  simp [eval, constExpr]
/-- Evaluation of `LinExpr.var i` equals `xs i`. -/
@[simp, grind =] theorem eval_var (i : Fin n) (xs : Fin n → M) :
    (var i : LinExpr n).eval xs = xs i := by
  simp [eval, var]
/-- Evaluation of `e₁.add e₂` equals `e₁.eval xs + e₂.eval xs`. -/
@[simp, grind =] theorem eval_add (e₁ e₂ : LinExpr n) (xs : Fin n → M) :
    (e₁.add e₂).eval xs = e₁.eval xs + e₂.eval xs := by
  simp only [eval, add, Nat.cast_add, add_nsmul, Finset.sum_add_distrib]
  ac_rfl
/-- Evaluation of `e.smul c` equals `c • e.eval xs`. -/
@[simp, grind =] theorem eval_smul (c : ℕ) (e : LinExpr n) (xs : Fin n → M) :
    (e.smul c).eval xs = c • e.eval xs := by
  simp only [eval, smul, smul_add, Finset.smul_sum, nsmul_cast_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm c (e.coeff i), mul_nsmul]
/-- Splitting `e : LinExpr (n + 1)` evaluates `e` on `Fin.snoc xs z` as
`(e.splitLast.1).eval xs + e.splitLast.2 • z`. -/
theorem eval_snoc_eq_splitLast (e : LinExpr (n + 1)) (xs : Fin n → M) (z : M) :
    e.eval (Fin.snoc xs z) = e.splitLast.1.eval xs + e.splitLast.2 • z := by
  simp only [eval, splitLast, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  exact (add_assoc _ _ _).symm
/-- Evaluation of `e.substLast t` equals `e.eval (Fin.snoc xs (t.eval xs))`. -/
@[simp, grind =] theorem eval_substLast (e : LinExpr (n + 1)) (t : LinExpr n) (xs : Fin n → M) :
    (e.substLast t).eval xs = e.eval (Fin.snoc xs (t.eval xs)) := by
  rw [substLast, eval_add, eval_smul, eval_snoc_eq_splitLast]
/-- Over zero variables (`n = 0`), `e.eval xs` simplifies to `(e.const : M)`. -/
@[simp, grind =] theorem eval_fin_zero (e : LinExpr 0) (xs : Fin 0 → M) :
    e.eval xs = (e.const : M) := by
  simp [eval]

end EvalLemmas

/-- Compiles a `Language.orderedPresburger` term in `Fin n` bound variables into `LinExpr n`. -/
def ofTerm {n : ℕ} : Language.orderedPresburger.Term (Empty ⊕ Fin n) → LinExpr n
  | .var (Sum.inl e) => isEmptyElim e
  | .var (Sum.inr i) => .var i
  | .func (l := l) f ts =>
    match l, f with
    | 0, Sum.inl .zero => .zero
    | 0, Sum.inl .one => .constExpr 1
    | 2, Sum.inl .add => (ofTerm (ts 0)).add (ofTerm (ts 1))
    | _, Sum.inr e => isEmptyElim e

/-- Realization of `t : Language.orderedPresburger.Term (Empty ⊕ Fin n)` agrees with
`(LinExpr.ofTerm t).eval` in every compatible `AddCommMonoidWithOne` structure. -/
theorem eval_ofTerm {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LE M]
    [CompatibleOrderedPresburger M] (t : Language.orderedPresburger.Term (Empty ⊕ Fin n))
    (v : Empty → M) (xs : Fin n → M) :
    (ofTerm t).eval xs = t.realize (Sum.elim v xs) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact isEmptyElim e
    · simp [ofTerm]
  | func f ts ih =>
    rcases f with f | e
    · cases f with
      | zero =>
        change LinExpr.zero.eval xs = _
        rw [eval_zero]
        exact (CompatibleOrderedPresburger.funMap_zero (M := M)
          (fun i ↦ Term.realize (Sum.elim v xs) (ts i))).symm
      | one =>
        change (LinExpr.constExpr 1).eval xs = _
        rw [eval_constExpr, Nat.cast_one]
        exact (CompatibleOrderedPresburger.funMap_one (M := M)
          (fun i ↦ Term.realize (Sum.elim v xs) (ts i))).symm
      | add =>
        change ((ofTerm (ts 0)).add (ofTerm (ts 1))).eval xs = _
        rw [eval_add, ih 0, ih 1]
        exact (CompatibleOrderedPresburger.funMap_add (M := M)
          (fun i ↦ Term.realize (Sum.elim v xs) (ts i))).symm
    · exact isEmptyElim e

end LinExpr

/-- Atomic formulas of ordered Presburger arithmetic: linear inequalities and modular congruences
modulo `modPred + 1`. -/
inductive PresAtom (n : ℕ) : Type
  /-- Inequality atom `lhs ≤ rhs`. -/
  | le (lhs rhs : LinExpr n) : PresAtom n
  /-- Modular congruence atom `lhs ≡ rhs [MOD modPred + 1]`. -/
  | congr (modPred : ℕ) (lhs rhs : LinExpr n) : PresAtom n

namespace PresAtom

/-- Semantic realization of a `PresAtom n` in a compatible model of `orderedPresburgerTheory`. -/
def Realize {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (a : PresAtom n) (xs : Fin n → M) : Prop :=
  match a with
  | .le lhs rhs => lhs.eval xs ≤ rhs.eval xs
  | .congr modPred lhs rhs =>
      modAddMonoidHom (modPred + 1) (lhs.eval xs) =
        modAddMonoidHom (modPred + 1) (rhs.eval xs)

/-- Realization of an inequality atom `.le lhs rhs`. -/
@[simp, grind =] theorem realize_le {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (lhs rhs : LinExpr n) (xs : Fin n → M) :
    (PresAtom.le lhs rhs).Realize xs ↔ lhs.eval xs ≤ rhs.eval xs := Iff.rfl

/-- Realization of a congruence atom `.congr modPred lhs rhs`. -/
@[simp, grind =] theorem realize_congr {n : ℕ} {M : Type*} [AddCommMonoidWithOne M]
    [LinearOrder M] [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (modPred : ℕ) (lhs rhs : LinExpr n) (xs : Fin n → M) :
    (PresAtom.congr modPred lhs rhs).Realize xs ↔
      modAddMonoidHom (modPred + 1) (lhs.eval xs) =
        modAddMonoidHom (modPred + 1) (rhs.eval xs) := Iff.rfl

end PresAtom

section ModelLaws

variable {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
  [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]

/-- Weak left additive monotonicity `x ≤ y → z + x ≤ z + y` in a compatible model. -/
theorem add_le_add_left_of_models {x y : M} (h : x ≤ y) (z : M) : z + x ≤ z + y := by
  simpa only [add_comm z] using add_le_add_right_of_models h z

/-- Right additive order cancellation `x + z ≤ y + z ↔ x ≤ y` in a compatible model. -/
@[scoped simp, scoped grind =] theorem add_le_add_right_iff_of_models {x y z : M} :
    x + z ≤ y + z ↔ x ≤ y := by
  refine ⟨fun h ↦ le_of_not_gt fun hyx ↦ ?_, fun h ↦ add_le_add_right_of_models h z⟩
  exact not_le_of_gt (add_lt_add_right_of_models hyx z) h

/-- Left additive order cancellation `z + x ≤ z + y ↔ x ≤ y` in a compatible model. -/
@[scoped simp, scoped grind =] theorem add_le_add_left_iff_of_models {x y z : M} :
    z + x ≤ z + y ↔ x ≤ y := by
  simpa only [add_comm z] using (add_le_add_right_iff_of_models (x := x) (y := y) (z := z))

/-- Weak `ℕ`-scalar monotonicity `x ≤ y → c • x ≤ c • y` in a compatible model. -/
theorem nsmul_le_nsmul_of_models (c : ℕ) {x y : M} (h : x ≤ y) : c • x ≤ c • y := by
  obtain ⟨u, rfl⟩ := le_iff_exists_add_of_models.mp h
  rw [smul_add]
  exact le_iff_exists_add_of_models.mpr ⟨c • u, rfl⟩

/-- Strict `ℕ`-scalar monotonicity for positive scalars `c > 0` in a compatible model. -/
theorem nsmul_lt_nsmul_of_models {c : ℕ} (hc : 0 < c) {x y : M} (h : x < y) :
    c • x < c • y := by
  cases c with
  | zero => exact (Nat.lt_irrefl 0 hc).elim
  | succ k =>
    rw [add_nsmul, one_nsmul, add_nsmul, one_nsmul]
    exact lt_of_le_of_lt (add_le_add_right_of_models (nsmul_le_nsmul_of_models k h.le) x)
      (add_lt_add_left_of_models h (k • y))

/-- Order reflection and preservation for positive `ℕ`-scalar multiplication in a model of
`orderedPresburgerTheory`. -/
theorem nsmul_le_nsmul_iff_of_models {c : ℕ} (hc : 0 < c) {x y : M} :
    c • x ≤ c • y ↔ x ≤ y := by
  refine ⟨fun h ↦ le_of_not_gt fun hyx ↦ ?_, fun h ↦ nsmul_le_nsmul_of_models c h⟩
  exact not_le_of_gt (nsmul_lt_nsmul_of_models hc hyx) h

/-- Scaling law for modular residue homomorphisms in any compatible model of
`orderedPresburgerTheory`, proved via `divMod_spec`. -/
theorem modAddMonoidHom_nsmul_eq_iff (d m : ℕ) [NeZero d] [NeZero m] (x y : M) :
    modAddMonoidHom m x = modAddMonoidHom m y ↔
      modAddMonoidHom (d * m) (d • x) = modAddMonoidHom (d * m) (d • y) := by
  have hcast : ∀ z : M, modAddMonoidHom (d * m) (d • z) =
      ((d * (remainder m z).val : ℕ) : ZMod (d * m)) := fun z ↦ by
    have hz := divMod_spec m z
    have hmul : d • z = (d * m) • quotient m z + ((d * (remainder m z).val : ℕ) : M) := by
      calc
        d • z = d • (m • quotient m z + ((remainder m z).val : M)) := congrArg (d • ·) hz
        _ = d • (m • quotient m z) + d • ((remainder m z).val : M) := smul_add _ _ _
        _ = (d * m) • quotient m z + ((d * (remainder m z).val : ℕ) : M) := by
          rw [← mul_nsmul, mul_comm m d, nsmul_cast_eq]
    rw [hmul, modAddMonoidHom_add]
    have h0 : modAddMonoidHom (d * m) ((d * m) • quotient m z) = 0 :=
      (modAddMonoidHom_eq_zero_iff (M := M) (d * m)).mpr ⟨quotient m z, rfl⟩
    rw [h0, zero_add, modAddMonoidHom_natCast]
  rw [hcast x, hcast y, modAddMonoidHom_apply, modAddMonoidHom_apply]
  have hxlt : (remainder m x).val < m := (remainder m x).isLt
  have hylt : (remainder m y).val < m := (remainder m y).isLt
  have hdpos : 0 < d := NeZero.pos d
  have hdxlt : d * (remainder m x).val < d * m := Nat.mul_lt_mul_of_pos_left hxlt hdpos
  have hdylt : d * (remainder m y).val < d * m := Nat.mul_lt_mul_of_pos_left hylt hdpos
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hval
    rw [hval]
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdxlt, Nat.mod_eq_of_lt hdylt] at hval
    rw [Nat.mul_left_cancel hdpos hval]

/-- Right cancellation for modular congruences in `M ⊨ orderedPresburgerTheory`. -/
theorem modAddMonoidHom_add_right_cancel_iff (d : ℕ) [NeZero d] (x y z : M) :
    modAddMonoidHom d (x + z) = modAddMonoidHom d (y + z) ↔
      modAddMonoidHom d x = modAddMonoidHom d y := by
  rw [modAddMonoidHom_add, modAddMonoidHom_add, add_right_cancel_iff]

/-- Multiples of multiples of `d` vanish under `modAddMonoidHom d`. -/
theorem modAddMonoidHom_dvd_nsmul_eq_zero {d k : ℕ} [NeZero d] (hd : d ∣ k) (q : M) :
    modAddMonoidHom d (k • q) = 0 := by
  obtain ⟨t, rfl⟩ := hd
  rw [mul_comm d t, mul_nsmul]
  exact (modAddMonoidHom_eq_zero_iff (M := M) d).mpr ⟨t • q, rfl⟩

/-- Negation law for `≤` in any compatible model of `orderedPresburgerTheory`. -/
theorem not_le_iff_add_one_le_of_models {x y : M} : ¬(x ≤ y) ↔ y + 1 ≤ x :=
  not_le.trans lt_iff_add_one_le_of_models

/-- Negation law for equality in `ZMod (m + 1)` expressed via positive nonzero offsets. -/
theorem zmod_ne_iff_exists_fin (m : ℕ) (a b : ZMod (m + 1)) :
    a ≠ b ↔ ∃ r : Fin (m + 1), r.val ≠ 0 ∧ a = b + (r.val : ZMod (m + 1)) := by
  constructor
  · intro hne
    refine ⟨⟨(a - b).val, ZMod.val_lt (a - b)⟩, ?_, ?_⟩
    · intro h0
      apply hne
      have h0' : (a - b).val = 0 := h0
      have hsub : a - b = 0 := by rw [← ZMod.natCast_zmod_val (a - b), h0', Nat.cast_zero]
      exact sub_eq_zero.mp hsub
    · rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · rintro ⟨r, hr0, rfl⟩ heq
    have h0 : (r.val : ZMod (m + 1)) = 0 := by
      simpa using (congrArg (· - b) heq)
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hr0 (Nat.eq_zero_of_dvd_of_lt h0 r.isLt)

/-- Negation of a modular congruence atom expressed as a finite existential over nonzero
remainders. -/
theorem not_realize_congr_iff {n : ℕ} (m : ℕ) (lhs rhs : LinExpr n) (xs : Fin n → M) :
    ¬ (PresAtom.congr m lhs rhs).Realize xs ↔
      ∃ r : Fin (m + 1), r.val ≠ 0 ∧
        (PresAtom.congr m lhs (rhs.add (LinExpr.constExpr r.val))).Realize xs := by
  simp only [PresAtom.realize_congr, LinExpr.eval_add, LinExpr.eval_constExpr,
    modAddMonoidHom_add, modAddMonoidHom_natCast]
  exact zmod_ne_iff_exists_fin m _ _

end ModelLaws

/-! ### 2. Quantifier-Free Presburger Formulas, NNF, and DNF -/

/-- Quantifier-free ordered Presburger formulas over `n` variables. -/
inductive PresQF (n : ℕ) : Type
  /-- Falsum (`⊥`). -/
  | falsum : PresQF n
  /-- Atomic inequality or congruence. -/
  | atom (a : PresAtom n) : PresQF n
  /-- Boolean negation. -/
  | not (φ : PresQF n) : PresQF n
  /-- Boolean conjunction. -/
  | and (φ ψ : PresQF n) : PresQF n
  /-- Boolean disjunction. -/
  | or (φ ψ : PresQF n) : PresQF n

namespace PresQF

/-- Semantic realization of a quantifier-free formula `φ : PresQF n` in a compatible model of
`orderedPresburgerTheory`. -/
def Realize {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (φ : PresQF n) (xs : Fin n → M) : Prop :=
  match φ with
  | .falsum => False
  | .atom a => a.Realize xs
  | .not ψ => ¬ ψ.Realize xs
  | .and ψ₁ ψ₂ => ψ₁.Realize xs ∧ ψ₂.Realize xs
  | .or ψ₁ ψ₂ => ψ₁.Realize xs ∨ ψ₂.Realize xs

/-- Tautological atom `0 ≤ 0` serving as negation-free truth `⊤`. -/
def verum {n : ℕ} : PresQF n := .atom (.le .zero .zero)
/-- Finite disjunction of a list of quantifier-free formulas. -/
def disj {n : ℕ} (fs : List (PresQF n)) : PresQF n := fs.foldr .or .falsum
/-- Finite conjunction of a list of quantifier-free formulas. -/
def conj {n : ℕ} (fs : List (PresQF n)) : PresQF n := fs.foldr .and verum

/-- Definitional equation unfolding `PresQF.verum`. -/
theorem verum_def {n : ℕ} : (verum : PresQF n) = .atom (.le .zero .zero) := rfl
/-- Definitional equation unfolding `PresQF.disj`. -/
theorem disj_def {n : ℕ} (fs : List (PresQF n)) : disj fs = fs.foldr .or .falsum := rfl
/-- Definitional equation unfolding `PresQF.conj`. -/
theorem conj_def {n : ℕ} (fs : List (PresQF n)) : conj fs = fs.foldr .and verum := rfl

section RealizeConnectives

variable {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
  [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]

@[simp, grind =] theorem realize_falsum (xs : Fin n → M) :
    (PresQF.falsum : PresQF n).Realize xs ↔ False := Iff.rfl
@[simp, grind =] theorem realize_atom (a : PresAtom n) (xs : Fin n → M) :
    (PresQF.atom a).Realize xs ↔ a.Realize xs := Iff.rfl
@[simp, grind =] theorem realize_not (φ : PresQF n) (xs : Fin n → M) :
    φ.not.Realize xs ↔ ¬ φ.Realize xs := Iff.rfl
@[simp, grind =] theorem realize_and (φ ψ : PresQF n) (xs : Fin n → M) :
    (φ.and ψ).Realize xs ↔ φ.Realize xs ∧ ψ.Realize xs := Iff.rfl
@[simp, grind =] theorem realize_or (φ ψ : PresQF n) (xs : Fin n → M) :
    (φ.or ψ).Realize xs ↔ φ.Realize xs ∨ ψ.Realize xs := Iff.rfl
@[simp, grind =] theorem realize_verum (xs : Fin n → M) :
    (verum : PresQF n).Realize xs ↔ True := by simp [verum]
@[simp, grind =] theorem realize_disj (fs : List (PresQF n)) (xs : Fin n → M) :
    (disj fs).Realize xs ↔ ∃ φ ∈ fs, φ.Realize xs := by
  induction fs with
  | nil => simp [disj]
  | cons f fs ih => simp only [disj, List.foldr_cons, realize_or] at ih ⊢; simp [ih]
@[simp, grind =] theorem realize_conj (fs : List (PresQF n)) (xs : Fin n → M) :
    (conj fs).Realize xs ↔ ∀ φ ∈ fs, φ.Realize xs := by
  induction fs with
  | nil => simp [conj]
  | cons f fs ih => simp only [conj, List.foldr_cons, realize_and] at ih ⊢; simp [ih]

end RealizeConnectives

/-- Polarity-indexed conversion to negation-free normal form (`toNNFPol`). -/
def toNNFPol {n : ℕ} (pos : Bool) : PresQF n → PresQF n
  | .falsum => if pos then .falsum else verum
  | .atom (.le lhs rhs) =>
      if pos then .atom (.le lhs rhs) else .atom (.le (rhs.add (.constExpr 1)) lhs)
  | .atom (.congr m lhs rhs) =>
      if pos then .atom (.congr m lhs rhs)
      else disj (((List.finRange (m + 1)).filter fun r ↦ r.val != 0).map fun r ↦
        .atom (.congr m lhs (rhs.add (.constExpr r.val))))
  | .not φ => toNNFPol (!pos) φ
  | .and φ ψ =>
      if pos then (toNNFPol true φ).and (toNNFPol true ψ)
      else (toNNFPol false φ).or (toNNFPol false ψ)
  | .or φ ψ =>
      if pos then (toNNFPol true φ).or (toNNFPol true ψ)
      else (toNNFPol false φ).and (toNNFPol false ψ)

/-- Negation normal form pushing all negations into positive inequalities and disjunctions of
positive congruences. -/
def toNNF {n : ℕ} (φ : PresQF n) : PresQF n := toNNFPol true φ

/-- Definitional equation unfolding `PresQF.toNNF`. -/
theorem toNNF_def {n : ℕ} (φ : PresQF n) : toNNF φ = toNNFPol true φ := rfl

/-- Syntactic predicate asserting that `φ : PresQF n` contains no `.not` constructors. -/
def IsNegFree {n : ℕ} : PresQF n → Prop
  | .falsum => True
  | .atom _ => True
  | .not _ => False
  | .and φ ψ => IsNegFree φ ∧ IsNegFree ψ
  | .or φ ψ => IsNegFree φ ∧ IsNegFree ψ

private lemma isNegFree_disj {n : ℕ} {fs : List (PresQF n)}
    (hfs : ∀ f ∈ fs, IsNegFree f) : IsNegFree (disj fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    simp only [disj, List.foldr_cons]
    exact ⟨hfs f List.mem_cons_self, ih fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)⟩

/-- `toNNFPol pos φ` always produces a negation-free formula. -/
theorem isNegFree_toNNFPol {n : ℕ} (pos : Bool) (φ : PresQF n) :
    IsNegFree (toNNFPol pos φ) := by
  induction φ generalizing pos with
  | falsum => cases pos <;> simp [toNNFPol, IsNegFree, verum]
  | atom a =>
    cases a with
    | le _ _ => cases pos <;> simp [toNNFPol, IsNegFree]
    | congr m lhs rhs =>
      cases pos
      · refine isNegFree_disj ?_
        simp only [List.mem_map, forall_exists_index, and_imp]
        rintro _ _ _ rfl
        trivial
      · simp [toNNFPol, IsNegFree]
  | not φ ih => exact ih (!pos)
  | and _ _ ih₁ ih₂ => cases pos <;> exact ⟨ih₁ _, ih₂ _⟩
  | or _ _ ih₁ ih₂ => cases pos <;> exact ⟨ih₁ _, ih₂ _⟩

/-- `toNNF φ` is always negation-free. -/
theorem isNegFree_toNNF {n : ℕ} (φ : PresQF n) : IsNegFree (toNNF φ) :=
  isNegFree_toNNFPol true φ

/-- Semantic equivalence of `toNNFPol` in every compatible model of `orderedPresburgerTheory`. -/
theorem realize_toNNFPol {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (pos : Bool) (φ : PresQF n) (xs : Fin n → M) :
    (toNNFPol pos φ).Realize xs ↔ (if pos then φ.Realize xs else ¬ φ.Realize xs) := by
  induction φ generalizing pos with
  | falsum => cases pos <;> simp [toNNFPol]
  | atom a =>
    cases a with
    | le lhs rhs =>
      cases pos
      · simp only [toNNFPol, Bool.false_eq_true, ↓reduceIte, realize_atom,
          PresAtom.realize_le, LinExpr.eval_add, LinExpr.eval_constExpr, Nat.cast_one]
        exact (not_le_iff_add_one_le_of_models (M := M)).symm
      · simp [toNNFPol]
    | congr m lhs rhs =>
      cases pos
      · simp only [toNNFPol, Bool.false_eq_true, ↓reduceIte, realize_disj, List.mem_map,
          List.mem_filter, List.mem_finRange, bne_iff_ne, ne_eq, true_and]
        rw [realize_atom, not_realize_congr_iff (M := M)]
        constructor
        · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩; exact ⟨r, hr, h⟩
        · rintro ⟨r, hr, h⟩; exact ⟨_, ⟨r, hr, rfl⟩, h⟩
      · simp [toNNFPol]
  | not φ ih =>
    cases pos <;> simp [toNNFPol, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · simp only [toNNFPol, Bool.false_eq_true, ↓reduceIte, realize_or, ih₁ false, ih₂ false,
        realize_and]
      tauto
    · simp [toNNFPol, ih₁ true, ih₂ true]
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · simp [toNNFPol, ih₁ false, ih₂ false, not_or]
    · simp [toNNFPol, ih₁ true, ih₂ true]

/-- Semantic equivalence of `toNNF φ`. -/
@[simp, grind =] theorem realize_toNNF {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (φ : PresQF n) (xs : Fin n → M) :
    (toNNF φ).Realize xs ↔ φ.Realize xs := by
  simpa [toNNF] using realize_toNNFPol true φ xs

/-- Conjunction of two disjunctive normal forms by distributing `∧` over `∨`. -/
def dnfAnd {n : ℕ} (d₁ d₂ : List (List (PresAtom n))) : List (List (PresAtom n)) :=
  d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ c₁ ++ c₂

/-- Recursive disjunctive normal form of a negation-free formula. -/
def dnfOfNNF {n : ℕ} : PresQF n → List (List (PresAtom n))
  | .falsum => []
  | .atom a => [ [a] ]
  | .not _ => []
  | .and φ ψ => dnfAnd (dnfOfNNF φ) (dnfOfNNF ψ)
  | .or φ ψ => dnfOfNNF φ ++ dnfOfNNF ψ

/-- Disjunctive normal form `toDNF φ` obtained via `toNNF` and distributing conjunction over
disjunction. -/
def toDNF {n : ℕ} (φ : PresQF n) : List (List (PresAtom n)) := dnfOfNNF (toNNF φ)

/-- Definitional equation unfolding `PresQF.toDNF`. -/
theorem toDNF_def {n : ℕ} (φ : PresQF n) : toDNF φ = dnfOfNNF (toNNF φ) := rfl

/-- Realization of a DNF list of atom conjunctions. -/
def dnfRealize {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (ds : List (List (PresAtom n))) (xs : Fin n → M) : Prop :=
  ∃ c ∈ ds, ∀ a ∈ c, a.Realize xs

section DNFRealize

variable {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
  [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]

@[simp, grind =] theorem realize_dnfAnd (d₁ d₂ : List (List (PresAtom n))) (xs : Fin n → M) :
    dnfRealize (dnfAnd d₁ d₂) xs ↔ dnfRealize d₁ xs ∧ dnfRealize d₂ xs := by
  simp only [dnfRealize, dnfAnd, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hc⟩
    exact ⟨⟨c₁, hc₁, fun a ha ↦ hc a (List.mem_append_left _ ha)⟩,
      ⟨c₂, hc₂, fun a ha ↦ hc a (List.mem_append_right _ ha)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha ↦ ?_⟩
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact h₁ a ha₁
    · exact h₂ a ha₂

/-- Semantic equivalence of `dnfOfNNF` on any negation-free formula. -/
theorem realize_dnfOfNNF_of_isNegFree {φ : PresQF n} (hφ : IsNegFree φ) (xs : Fin n → M) :
    dnfRealize (dnfOfNNF φ) xs ↔ φ.Realize xs := by
  induction φ with
  | falsum => simp [dnfRealize, dnfOfNNF]
  | atom a => simp [dnfRealize, dnfOfNNF]
  | not _ => cases hφ
  | and _ _ ih₁ ih₂ =>
    simp only [dnfOfNNF, realize_dnfAnd, ih₁ hφ.1, ih₂ hφ.2, realize_and]
  | or _ _ ih₁ ih₂ =>
    simp only [dnfOfNNF, dnfRealize, List.mem_append, realize_or, ← ih₁ hφ.1, ← ih₂ hφ.2]
    constructor
    · rintro ⟨c, hc | hc, h⟩
      · exact Or.inl ⟨c, hc, h⟩
      · exact Or.inr ⟨c, hc, h⟩
    · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
      · exact ⟨c, Or.inl hc, h⟩
      · exact ⟨c, Or.inr hc, h⟩

/-- Semantic equivalence of `toDNF φ` in every compatible model of `orderedPresburgerTheory`. -/
@[simp, grind =] theorem realize_toDNF (φ : PresQF n) (xs : Fin n → M) :
    dnfRealize (toDNF φ) xs ↔ φ.Realize xs :=
  (realize_dnfOfNNF_of_isNegFree (isNegFree_toNNF φ) xs).trans (realize_toNNF φ xs)

end DNFRealize

end PresQF

/-! ### 3. Cooper's Lower-Bound Quantifier Elimination -/

/-- Partition of a conjunction of `(n + 1)`-variable atoms into variable-free atoms, lower bounds
`L ≤ R + k • x`, upper bounds `U + k • x ≤ V`, and congruences `A + a • x ≡ B + b • x [MOD p + 1]`.
-/
structure SplitConj (n : ℕ) where
  /-- Atoms with equal last-variable coefficients already cancelled. -/
  consts : List (PresAtom n)
  /-- Lower bounds `(L, R, k)` meaning `L ≤ R + k • x` (`0 < k`). -/
  lowers : List (LinExpr n × LinExpr n × ℕ)
  /-- Upper bounds `(U, V, k)` meaning `U + k • x ≤ V` (`0 < k`). -/
  uppers : List (LinExpr n × LinExpr n × ℕ)
  /-- Congruences `(p, A, a, B, b)` meaning `A + a • x ≡ B + b • x [MOD p + 1]`. -/
  congrs : List (ℕ × LinExpr n × ℕ × LinExpr n × ℕ)

/-- Splits a list of `(n + 1)`-variable atoms along `Fin.last n`. -/
def splitAtoms {n : ℕ} : List (PresAtom (n + 1)) → SplitConj n
  | [] => ⟨[], [], [], []⟩
  | a :: rest =>
    let s := splitAtoms rest
    match a with
    | .le lhs rhs =>
      let (L, c₁) := lhs.splitLast
      let (R, c₂) := rhs.splitLast
      if c₁ < c₂ then ⟨s.consts, (L, R, c₂ - c₁) :: s.lowers, s.uppers, s.congrs⟩
      else if c₂ < c₁ then ⟨s.consts, s.lowers, (L, R, c₁ - c₂) :: s.uppers, s.congrs⟩
      else ⟨.le L R :: s.consts, s.lowers, s.uppers, s.congrs⟩
    | .congr p lhs rhs =>
      let (A, c₁) := lhs.splitLast
      let (B, c₂) := rhs.splitLast
      ⟨s.consts, s.lowers, s.uppers, (p, A, c₁, B, c₂) :: s.congrs⟩

/-- Semantic satisfaction of a `SplitConj n` at last-variable value `x : M`. -/
def SplitConj.Realize {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (s : SplitConj n) (xs : Fin n → M) (x : M) : Prop :=
  (∀ c ∈ s.consts, c.Realize xs) ∧
  (∀ b ∈ s.lowers, b.1.eval xs ≤ b.2.1.eval xs + b.2.2 • x) ∧
  (∀ b ∈ s.uppers, b.1.eval xs + b.2.2 • x ≤ b.2.1.eval xs) ∧
  (∀ c ∈ s.congrs, modAddMonoidHom (c.1 + 1) (c.2.1.eval xs + c.2.2.1 • x) =
    modAddMonoidHom (c.1 + 1) (c.2.2.2.1.eval xs + c.2.2.2.2 • x))

/-- All coefficient bounds produced by `splitAtoms` have strictly positive `k`. -/
theorem splitAtoms_pos_coeff {n : ℕ} (atoms : List (PresAtom (n + 1))) :
    (∀ b ∈ (splitAtoms atoms).lowers, 0 < b.2.2) ∧
    (∀ b ∈ (splitAtoms atoms).uppers, 0 < b.2.2) := by
  induction atoms with
  | nil => simp [splitAtoms]
  | cons a rest ih =>
    rcases ih with ⟨ihl, ihu⟩
    cases a with
    | le lhs rhs =>
      simp only [splitAtoms]
      split_ifs with h₁ h₂
      · refine ⟨?_, ihu⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Nat.sub_pos_of_lt h₁
        · exact ihl b hb'
      · refine ⟨ihl, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Nat.sub_pos_of_lt h₂
        · exact ihu b hb'
      · exact ⟨ihl, ihu⟩
    | congr p lhs rhs => exact ⟨ihl, ihu⟩

/-- `splitAtoms` preserves exact semantics at every `x : M`. -/
theorem realize_splitAtoms {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (atoms : List (PresAtom (n + 1))) (xs : Fin n → M) (x : M) :
    (∀ a ∈ atoms, a.Realize (Fin.snoc xs x)) ↔ (splitAtoms atoms).Realize xs x := by
  induction atoms with
  | nil => simp [splitAtoms, SplitConj.Realize]
  | cons a rest ih =>
    rw [List.forall_mem_cons, ih]
    cases a with
    | le lhs rhs =>
      have hhead : (PresAtom.le lhs rhs).Realize (Fin.snoc xs x) ↔
          lhs.splitLast.1.eval xs + lhs.splitLast.2 • x ≤
            rhs.splitLast.1.eval xs + rhs.splitLast.2 • x := by
        simp only [PresAtom.realize_le, LinExpr.eval_snoc_eq_splitLast]
      simp only [splitAtoms, SplitConj.Realize]
      split_ifs with h₁ h₂
      · have hc₂ : rhs.splitLast.2 = lhs.splitLast.2 + (rhs.splitLast.2 - lhs.splitLast.2) :=
          (Nat.add_sub_of_le h₁.le).symm
        have hstep : (PresAtom.le lhs rhs).Realize (Fin.snoc xs x) ↔
            lhs.splitLast.1.eval xs ≤
              rhs.splitLast.1.eval xs + (rhs.splitLast.2 - lhs.splitLast.2) • x := by
          rw [hhead]
          conv_lhs => rhs; rw [hc₂, add_nsmul]
          rw [add_left_comm (rhs.splitLast.1.eval xs),
            add_comm (lhs.splitLast.2 • x) (rhs.splitLast.1.eval xs +
              (rhs.splitLast.2 - lhs.splitLast.2) • x)]
          exact add_le_add_right_iff_of_models (M := M)
        rw [hstep, List.forall_mem_cons]
        tauto
      · have hc₁ : lhs.splitLast.2 = rhs.splitLast.2 + (lhs.splitLast.2 - rhs.splitLast.2) :=
          (Nat.add_sub_of_le h₂.le).symm
        have hstep : (PresAtom.le lhs rhs).Realize (Fin.snoc xs x) ↔
            lhs.splitLast.1.eval xs + (lhs.splitLast.2 - rhs.splitLast.2) • x ≤
              rhs.splitLast.1.eval xs := by
          rw [hhead]
          conv_lhs => lhs; rw [hc₁, add_nsmul]
          rw [add_comm (rhs.splitLast.2 • x), ← add_assoc]
          exact add_le_add_right_iff_of_models (M := M)
        rw [hstep, List.forall_mem_cons]
        tauto
      · have heq : lhs.splitLast.2 = rhs.splitLast.2 := le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
        have hstep : (PresAtom.le lhs rhs).Realize (Fin.snoc xs x) ↔
            (PresAtom.le lhs.splitLast.1 rhs.splitLast.1).Realize xs := by
          rw [hhead, heq, add_le_add_right_iff_of_models (M := M), PresAtom.realize_le]
        rw [hstep, List.forall_mem_cons]
        tauto
    | congr p lhs rhs =>
      have hhead : (PresAtom.congr p lhs rhs).Realize (Fin.snoc xs x) ↔
          modAddMonoidHom (p + 1) (lhs.splitLast.1.eval xs + lhs.splitLast.2 • x) =
            modAddMonoidHom (p + 1) (rhs.splitLast.1.eval xs + rhs.splitLast.2 • x) := by
        simp only [PresAtom.realize_congr, LinExpr.eval_snoc_eq_splitLast]
      simp only [splitAtoms, SplitConj.Realize]
      rw [hhead, List.forall_mem_cons]
      tauto

private lemma list_prod_pos_of_forall_pos :
    ∀ {l : List ℕ}, (∀ k ∈ l, 0 < k) → 0 < l.prod
  | [], _ => Nat.zero_lt_one
  | k :: _, h =>
    Nat.mul_pos (h k List.mem_cons_self)
      (list_prod_pos_of_forall_pos fun m hm ↦ h m (List.mem_cons_of_mem k hm))

/-- Normalized Cooper bounds in a single variable `z`: lower bounds `L ≤ R + z`, upper bounds
`U + z ≤ V`, and congruences `C + a • z ≡ D' + b • z [MOD p + 1]`. -/
structure CooperBounds (n : ℕ) where
  /-- Normalized lower bounds `(L, R)` meaning `L ≤ R + z`. -/
  lowers : List (LinExpr n × LinExpr n)
  /-- Normalized upper bounds `(U, V)` meaning `U + z ≤ V`. -/
  uppers : List (LinExpr n × LinExpr n)
  /-- Congruences `(p, C, a, D', b)` meaning `C + a • z ≡ D' + b • z [MOD p + 1]`. -/
  congrs : List (ℕ × LinExpr n × ℕ × LinExpr n × ℕ)

/-- Semantic satisfaction of a `CooperBounds n` at `z : M`. -/
def CooperBounds.Realize {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (sys : CooperBounds n) (xs : Fin n → M) (z : M) : Prop :=
  (∀ b ∈ sys.lowers, b.1.eval xs ≤ b.2.eval xs + z) ∧
  (∀ b ∈ sys.uppers, b.1.eval xs + z ≤ b.2.eval xs) ∧
  (∀ c ∈ sys.congrs, modAddMonoidHom (c.1 + 1) (c.2.1.eval xs + c.2.2.1 • z) =
    modAddMonoidHom (c.1 + 1) (c.2.2.2.1.eval xs + c.2.2.2.2 • z))

/-- Common scaling multiplier `D ≥ 1` for a split conjunction. -/
def SplitConj.scaleFactor {n : ℕ} (s : SplitConj n) : ℕ :=
  (s.lowers.map (·.2.2) ++ s.uppers.map (·.2.2)).prod

/-- Normalizes a `SplitConj n` into `CooperBounds n` by substituting `z = D • x` and adding
`z ≡ 0 [MOD D]`. -/
def SplitConj.toCooperBounds {n : ℕ} (s : SplitConj n) : CooperBounds n :=
  let D := s.scaleFactor
  { lowers := s.lowers.map fun (L, R, k) ↦ (L.smul (D / k), R.smul (D / k))
    uppers := s.uppers.map fun (U, V, k) ↦ (U.smul (D / k), V.smul (D / k))
    congrs := (D - 1, .zero, 1, .zero, 0) ::
      s.congrs.map fun (p, A, a, B, b) ↦ (D * (p + 1) - 1, A.smul D, a, B.smul D, b) }

private lemma modAddMonoidHom_pred_succ_nsmul_iff {M : Type*} [AddCommMonoidWithOne M]
    [LinearOrder M] [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    {d : ℕ} (hd : 0 < d) (p : ℕ) (x y : M) :
    modAddMonoidHom (p + 1) x = modAddMonoidHom (p + 1) y ↔
      modAddMonoidHom (d * (p + 1) - 1 + 1) (d • x) =
        modAddMonoidHom (d * (p + 1) - 1 + 1) (d • y) := by
  have _ : NeZero d := ⟨hd.ne'⟩
  have hdp : d * (p + 1) - 1 + 1 = d * (p + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos hd (Nat.succ_pos p))
  have heq : ∀ {a b : ℕ} [NeZero a] [NeZero b] (hab : a = b) (u v : M),
      modAddMonoidHom a u = modAddMonoidHom a v ↔ modAddMonoidHom b u = modAddMonoidHom b v := by
    rintro a b _ _ rfl u v; rfl
  rw [heq hdp (d • x) (d • y)]
  exact modAddMonoidHom_nsmul_eq_iff d (p + 1) x y

private lemma modAddMonoidHom_pred_succ_eq_zero_iff {M : Type*} [AddCommMonoidWithOne M]
    [LinearOrder M] [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    {d : ℕ} (hd : 0 < d) (x : M) :
    modAddMonoidHom (d - 1 + 1) x = modAddMonoidHom (d - 1 + 1) (0 : M) ↔
      ∃ q : M, x = d • q := by
  have _ : NeZero d := ⟨hd.ne'⟩
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ k => rw [Nat.succ_sub_one, modAddMonoidHom_zero, modAddMonoidHom_eq_zero_iff]

/-- Exact equisatisfiability between `SplitConj n` (ignoring `consts`) in `x` and `toCooperBounds`
in `z = D • x`. -/
theorem exists_splitConj_iff_exists_cooperBounds {n : ℕ} {M : Type*} [AddCommMonoidWithOne M]
    [LinearOrder M] [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (s : SplitConj n)
    (hlpos : ∀ b ∈ s.lowers, 0 < b.2.2) (hupos : ∀ b ∈ s.uppers, 0 < b.2.2)
    (xs : Fin n → M) :
    (∃ x : M,
      (∀ b ∈ s.lowers, b.1.eval xs ≤ b.2.1.eval xs + b.2.2 • x) ∧
      (∀ b ∈ s.uppers, b.1.eval xs + b.2.2 • x ≤ b.2.1.eval xs) ∧
      (∀ c ∈ s.congrs, modAddMonoidHom (c.1 + 1) (c.2.1.eval xs + c.2.2.1 • x) =
        modAddMonoidHom (c.1 + 1) (c.2.2.2.1.eval xs + c.2.2.2.2 • x))) ↔
      ∃ z : M, s.toCooperBounds.Realize xs z := by
  set D := s.scaleFactor
  have hDpos : 0 < D := by
    refine list_prod_pos_of_forall_pos ?_
    simp only [List.mem_append, List.mem_map]
    rintro k (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact hlpos b hb
    · exact hupos b hb
  have hD_dvd_l : ∀ b ∈ s.lowers, b.2.2 ∣ D := fun b hb ↦
    List.dvd_prod (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
  have hD_dvd_u : ∀ b ∈ s.uppers, b.2.2 ∣ D := fun b hb ↦
    List.dvd_prod (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
  have hquot_pos : ∀ {k : ℕ}, 0 < k → k ∣ D → 0 < D / k := fun hk hdvd ↦ by
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp [hq] at hDpos
      · exact hqp
    rwa [hq, Nat.mul_div_cancel_left q hk]
  have hquot_mul : ∀ {k : ℕ}, k ∣ D → k * (D / k) = D := fun hdvd ↦ Nat.mul_div_cancel' hdvd
  have hlower_eq : ∀ {L R : LinExpr n} {k : ℕ} (hk : 0 < k) (hdvd : k ∣ D) (x : M),
      L.eval xs ≤ R.eval xs + k • x ↔
        (L.smul (D / k)).eval xs ≤ (R.smul (D / k)).eval xs + D • x := fun hk hdvd x ↦ by
    rw [← nsmul_le_nsmul_iff_of_models (hquot_pos hk hdvd), smul_add, ← LinExpr.eval_smul,
      ← LinExpr.eval_smul, ← mul_nsmul, hquot_mul hdvd]
  have hupper_eq : ∀ {U V : LinExpr n} {k : ℕ} (hk : 0 < k) (hdvd : k ∣ D) (x : M),
      U.eval xs + k • x ≤ V.eval xs ↔
        (U.smul (D / k)).eval xs + D • x ≤ (V.smul (D / k)).eval xs := fun hk hdvd x ↦ by
    rw [← nsmul_le_nsmul_iff_of_models (hquot_pos hk hdvd), smul_add, ← LinExpr.eval_smul,
      ← LinExpr.eval_smul, ← mul_nsmul, hquot_mul hdvd]
  have hcongr_eq : ∀ (p : ℕ) (A : LinExpr n) (a : ℕ) (B : LinExpr n) (b : ℕ) (x : M),
      modAddMonoidHom (p + 1) (A.eval xs + a • x) =
        modAddMonoidHom (p + 1) (B.eval xs + b • x) ↔
        modAddMonoidHom (D * (p + 1) - 1 + 1) ((A.smul D).eval xs + a • (D • x)) =
          modAddMonoidHom (D * (p + 1) - 1 + 1) ((B.smul D).eval xs + b • (D • x)) := by
    intro p A a B b x
    have hmul : ∀ k : ℕ, D • (k • x) = k • (D • x) := fun k ↦ by
      rw [← mul_nsmul, ← mul_nsmul, mul_comm]
    rw [modAddMonoidHom_pred_succ_nsmul_iff hDpos p, smul_add, smul_add, ← LinExpr.eval_smul,
      ← LinExpr.eval_smul, hmul a, hmul b]
  have hdivz : ∀ z : M,
      modAddMonoidHom (D - 1 + 1) (LinExpr.zero.eval xs + 1 • z) =
        modAddMonoidHom (D - 1 + 1) (LinExpr.zero.eval xs + 0 • z) ↔ ∃ x : M, z = D • x := by
    intro z
    simp only [LinExpr.eval_zero, zero_add, one_nsmul, _root_.zero_nsmul]
    exact modAddMonoidHom_pred_succ_eq_zero_iff (M := M) hDpos z
  constructor
  · rintro ⟨x, hL, hU, hC⟩
    refine ⟨D • x, ?_, ?_, ?_⟩
    · simp only [SplitConj.toCooperBounds, List.mem_map, forall_exists_index, and_imp]
      rintro _ ⟨L, R, k⟩ hb rfl
      exact (hlower_eq (hlpos _ hb) (hD_dvd_l _ hb) x).mp (hL _ hb)
    · simp only [SplitConj.toCooperBounds, List.mem_map, forall_exists_index, and_imp]
      rintro _ ⟨U, V, k⟩ hb rfl
      exact (hupper_eq (hupos _ hb) (hD_dvd_u _ hb) x).mp (hU _ hb)
    · simp only [SplitConj.toCooperBounds, List.mem_cons, List.mem_map]
      rintro c (rfl | ⟨⟨p, A, a, B, b⟩, hc, rfl⟩)
      · exact (hdivz (D • x)).mpr ⟨x, rfl⟩
      · exact (hcongr_eq p A a B b x).mp (hC _ hc)
  · rintro ⟨z, hL, hU, hC⟩
    have hz0 : modAddMonoidHom (D - 1 + 1) (LinExpr.zero.eval xs + 1 • z) =
        modAddMonoidHom (D - 1 + 1) (LinExpr.zero.eval xs + 0 • z) :=
      hC _ List.mem_cons_self
    obtain ⟨x, rfl⟩ := (hdivz z).mp hz0
    refine ⟨x, ?_, ?_, ?_⟩
    · intro b hb
      rcases b with ⟨L, R, k⟩
      exact (hlower_eq (hlpos _ hb) (hD_dvd_l _ hb) x).mpr
        (hL _ (List.mem_map.mpr ⟨(L, R, k), hb, rfl⟩))
    · intro b hb
      rcases b with ⟨U, V, k⟩
      exact (hupper_eq (hupos _ hb) (hD_dvd_u _ hb) x).mpr
        (hU _ (List.mem_map.mpr ⟨(U, V, k), hb, rfl⟩))
    · intro c hc
      rcases c with ⟨p, A, a, B, b⟩
      exact (hcongr_eq p A a B b x).mpr
        (hC _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(p, A, a, B, b), hc, rfl⟩)))

/-- Constant-remainder test branch `z := r` for `CooperBounds n`. -/
def CooperBounds.substConst {n : ℕ} (sys : CooperBounds n) (r : ℕ) : PresQF n :=
  PresQF.conj
    ((sys.lowers.map fun (L, R) ↦ .atom (.le L (R.add (.constExpr r)))) ++
     (sys.uppers.map fun (U, V) ↦ .atom (.le (U.add (.constExpr r)) V)) ++
     (sys.congrs.map fun (p, C, a, D', b) ↦
       .atom (.congr p (C.add (.constExpr (a * r))) (D'.add (.constExpr (b * r))))))

/-- Lower-bound test branch `R_i + z = L_i + r` (with `R_i + 1 ≤ L_i`) for `CooperBounds n`. -/
def CooperBounds.substLower {n : ℕ} (sys : CooperBounds n) (Lᵢ Rᵢ : LinExpr n) (r : ℕ) :
    PresQF n :=
  (PresQF.atom (.le (Rᵢ.add (.constExpr 1)) Lᵢ)).and
    (PresQF.conj
      ((sys.lowers.map fun (L, R) ↦
        .atom (.le (L.add Rᵢ) (R.add (Lᵢ.add (.constExpr r))))) ++
       (sys.uppers.map fun (U, V) ↦
        .atom (.le (U.add (Lᵢ.add (.constExpr r))) (V.add Rᵢ))) ++
       (sys.congrs.map fun (p, C, a, D', b) ↦
        .atom (.congr p
          (C.add (((Lᵢ.add (.constExpr r)).smul a).add (Rᵢ.smul b)))
          (D'.add (((Lᵢ.add (.constExpr r)).smul b).add (Rᵢ.smul a)))))))

/-- Full Cooper disjunction eliminating `z` from `sys : CooperBounds n`. -/
def CooperBounds.elimDisj {n : ℕ} (sys : CooperBounds n) : PresQF n :=
  let M_mod := (sys.congrs.map (·.1 + 1)).prod
  PresQF.or
    (PresQF.disj ((List.finRange M_mod).map fun r ↦ sys.substConst r.val))
    (PresQF.disj (sys.lowers.flatMap fun (Lᵢ, Rᵢ) ↦
      (List.finRange M_mod).map fun r ↦ sys.substLower Lᵢ Rᵢ r.val))

private lemma realize_substConst {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (sys : CooperBounds n) (r : ℕ) (xs : Fin n → M) :
    (sys.substConst r).Realize xs ↔ sys.Realize xs (r : M) := by
  simp only [CooperBounds.substConst, PresQF.realize_conj, List.mem_append, List.mem_map,
    CooperBounds.Realize]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨L, R⟩ hb
      have h1 := h _ (Or.inl (Or.inl ⟨(L, R), hb, rfl⟩))
      simpa using h1
    · rintro ⟨U, V⟩ hb
      have h1 := h _ (Or.inl (Or.inr ⟨(U, V), hb, rfl⟩))
      simpa using h1
    · rintro ⟨p, C, a, D', b⟩ hc
      have h1 := h _ (Or.inr ⟨(p, C, a, D', b), hc, rfl⟩)
      simp only [PresQF.realize_atom, PresAtom.realize_congr, LinExpr.eval_add,
        LinExpr.eval_constExpr] at h1
      rwa [nsmul_cast_eq a r, nsmul_cast_eq b r]
  · rintro ⟨hL, hU, hC⟩ φ ((⟨⟨L, R⟩, hb, rfl⟩ | ⟨⟨U, V⟩, hb, rfl⟩) |
      ⟨⟨p, C, a, D', b⟩, hc, rfl⟩)
    · simpa using hL (L, R) hb
    · simpa using hU (U, V) hb
    · have h1 := hC (p, C, a, D', b) hc
      simp only [PresQF.realize_atom, PresAtom.realize_congr, LinExpr.eval_add,
        LinExpr.eval_constExpr]
      rwa [← nsmul_cast_eq a r, ← nsmul_cast_eq b r]

private lemma realize_substLower_of_eq {n : ℕ} {M : Type*} [AddCommMonoidWithOne M]
    [LinearOrder M] [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (sys : CooperBounds n) (Lᵢ Rᵢ : LinExpr n) (r : ℕ) (xs : Fin n → M) (z : M)
    (hz : Rᵢ.eval xs + z = Lᵢ.eval xs + (r : M)) :
    (PresQF.conj
      ((sys.lowers.map fun (L, R) ↦
        .atom (.le (L.add Rᵢ) (R.add (Lᵢ.add (.constExpr r))))) ++
       (sys.uppers.map fun (U, V) ↦
        .atom (.le (U.add (Lᵢ.add (.constExpr r))) (V.add Rᵢ))) ++
       (sys.congrs.map fun (p, C, a, D', b) ↦
        .atom (.congr p
          (C.add (((Lᵢ.add (.constExpr r)).smul a).add (Rᵢ.smul b)))
          (D'.add (((Lᵢ.add (.constExpr r)).smul b).add (Rᵢ.smul a))))))).Realize xs ↔
      sys.Realize xs z := by
  have hl_eq : ∀ L R : LinExpr n,
      L.eval xs + Rᵢ.eval xs ≤ R.eval xs + (Lᵢ.eval xs + (r : M)) ↔
        L.eval xs ≤ R.eval xs + z := fun L R ↦ by
    rw [← hz, add_left_comm (R.eval xs), add_comm (Rᵢ.eval xs) (R.eval xs + z)]
    exact add_le_add_right_iff_of_models (M := M)
  have hu_eq : ∀ U V : LinExpr n,
      U.eval xs + (Lᵢ.eval xs + (r : M)) ≤ V.eval xs + Rᵢ.eval xs ↔
        U.eval xs + z ≤ V.eval xs := fun U V ↦ by
    rw [← hz, add_comm (Rᵢ.eval xs) z, ← add_assoc]
    exact add_le_add_right_iff_of_models (M := M)
  have hc_eq : ∀ (p : ℕ) (C : LinExpr n) (a : ℕ) (D' : LinExpr n) (b : ℕ),
      modAddMonoidHom (p + 1)
        (C.eval xs + (a • (Lᵢ.eval xs + (r : M)) + b • Rᵢ.eval xs)) =
        modAddMonoidHom (p + 1)
          (D'.eval xs + (b • (Lᵢ.eval xs + (r : M)) + a • Rᵢ.eval xs)) ↔
      modAddMonoidHom (p + 1) (C.eval xs + a • z) =
        modAddMonoidHom (p + 1) (D'.eval xs + b • z) := fun p C a D' b ↦ by
    have hL : C.eval xs + (a • (Lᵢ.eval xs + (r : M)) + b • Rᵢ.eval xs) =
        (C.eval xs + a • z) + (a + b) • Rᵢ.eval xs := by
      rw [← hz, smul_add, add_nsmul]
      rw [add_assoc (a • Rᵢ.eval xs), add_left_comm (a • Rᵢ.eval xs), ← add_assoc (C.eval xs)]
    have hR : D'.eval xs + (b • (Lᵢ.eval xs + (r : M)) + a • Rᵢ.eval xs) =
        (D'.eval xs + b • z) + (a + b) • Rᵢ.eval xs := by
      rw [← hz, smul_add, add_nsmul]
      rw [add_assoc (b • Rᵢ.eval xs), add_left_comm (b • Rᵢ.eval xs),
        add_comm (b • Rᵢ.eval xs) (a • Rᵢ.eval xs), ← add_assoc (D'.eval xs)]
    rw [hL, hR, modAddMonoidHom_add_right_cancel_iff]
  simp only [PresQF.realize_conj, List.mem_append, List.mem_map, CooperBounds.Realize]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨L, R⟩ hb
      have h1 := h _ (Or.inl (Or.inl ⟨(L, R), hb, rfl⟩))
      simp only [PresQF.realize_atom, PresAtom.realize_le, LinExpr.eval_add,
        LinExpr.eval_constExpr] at h1
      exact (hl_eq L R).mp h1
    · rintro ⟨U, V⟩ hb
      have h1 := h _ (Or.inl (Or.inr ⟨(U, V), hb, rfl⟩))
      simp only [PresQF.realize_atom, PresAtom.realize_le, LinExpr.eval_add,
        LinExpr.eval_constExpr] at h1
      exact (hu_eq U V).mp h1
    · rintro ⟨p, C, a, D', b⟩ hc
      have h1 := h _ (Or.inr ⟨(p, C, a, D', b), hc, rfl⟩)
      simp only [PresQF.realize_atom, PresAtom.realize_congr, LinExpr.eval_add,
        LinExpr.eval_smul, LinExpr.eval_constExpr] at h1
      exact (hc_eq p C a D' b).mp h1
  · rintro ⟨hL, hU, hC⟩ φ ((⟨⟨L, R⟩, hb, rfl⟩ | ⟨⟨U, V⟩, hb, rfl⟩) |
      ⟨⟨p, C, a, D', b⟩, hc, rfl⟩)
    · simp only [PresQF.realize_atom, PresAtom.realize_le, LinExpr.eval_add,
        LinExpr.eval_constExpr]
      exact (hl_eq L R).mpr (hL (L, R) hb)
    · simp only [PresQF.realize_atom, PresAtom.realize_le, LinExpr.eval_add,
        LinExpr.eval_constExpr]
      exact (hu_eq U V).mpr (hU (U, V) hb)
    · simp only [PresQF.realize_atom, PresAtom.realize_congr, LinExpr.eval_add,
        LinExpr.eval_smul, LinExpr.eval_constExpr]
      exact (hc_eq p C a D' b).mpr (hC (p, C, a, D', b) hc)

private def maxBySnd {α M : Type*} [LinearOrder M] : α × M → List (α × M) → α × M
  | acc, [] => acc
  | acc, hd :: tl => if acc.2 ≤ hd.2 then maxBySnd hd tl else maxBySnd acc tl

private lemma maxBySnd_mem {α M : Type*} [LinearOrder M] (acc : α × M) (l : List (α × M)) :
    maxBySnd acc l ∈ acc :: l := by
  induction l generalizing acc with
  | nil => simp [maxBySnd]
  | cons hd tl ih =>
    simp only [maxBySnd]
    split_ifs
    · exact List.mem_cons_of_mem acc (ih hd)
    · rcases List.mem_cons.mp (ih acc) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem acc (List.mem_cons_of_mem hd h)

private lemma le_maxBySnd {α M : Type*} [LinearOrder M] (acc : α × M) (l : List (α × M)) :
    ∀ p ∈ acc :: l, p.2 ≤ (maxBySnd acc l).2 := by
  induction l generalizing acc with
  | nil =>
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]; rfl
  | cons hd tl ih =>
    intro p hp
    simp only [maxBySnd]
    split_ifs with hle
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact hle.trans (ih hd hd List.mem_cons_self)
      · exact ih hd p hmem
    · have hgt : hd.2 ≤ acc.2 := (not_le.mp hle).le
      rcases List.mem_cons.mp hp with hpa | hmem
      · rw [hpa]; exact ih acc acc List.mem_cons_self
      · rcases List.mem_cons.mp hmem with hphd | hmem'
        · rw [hphd]; exact hgt.trans (ih acc acc List.mem_cons_self)
        · exact ih acc p (List.mem_cons_of_mem acc hmem')

private noncomputable def diffOfAddOneLe {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory] {x y : M}
    (h : x + 1 ≤ y) : M :=
  Classical.choose (le_iff_exists_add_of_models.mp (lt_iff_add_one_le_of_models.mpr h).le)

private lemma add_diffOfAddOneLe {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory] {x y : M}
    (h : x + 1 ≤ y) : x + diffOfAddOneLe h = y :=
  Classical.choose_spec (le_iff_exists_add_of_models.mp (lt_iff_add_one_le_of_models.mpr h).le)

/-- Exact equivalence of Cooper's elimination `sys.elimDisj` in any compatible model of
`orderedPresburgerTheory`. -/
theorem realize_cooperBounds_elimDisj {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (sys : CooperBounds n) (xs : Fin n → M) :
    sys.elimDisj.Realize xs ↔ ∃ z : M, sys.Realize xs z := by
  classical
  set M_mod := (sys.congrs.map (·.1 + 1)).prod
  have hMpos : 0 < M_mod := by
    refine list_prod_pos_of_forall_pos ?_
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ _ _ rfl
    exact Nat.succ_pos _
  have _ : NeZero M_mod := ⟨hMpos.ne'⟩
  constructor
  · simp only [CooperBounds.elimDisj, PresQF.realize_or, PresQF.realize_disj, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap]
    rintro (⟨_, ⟨r, rfl⟩, hr⟩ | ⟨_, ⟨⟨Lᵢ, Rᵢ⟩, _, ⟨r, rfl⟩⟩, hr⟩)
    · exact ⟨(r.val : M), (realize_substConst sys r.val xs).mp hr⟩
    · simp only [CooperBounds.substLower, PresQF.realize_and, PresQF.realize_atom,
        PresAtom.realize_le, LinExpr.eval_add, LinExpr.eval_constExpr, Nat.cast_one] at hr
      have hle : Rᵢ.eval xs ≤ Lᵢ.eval xs :=
        (lt_iff_add_one_le_of_models.mpr hr.1).le
      obtain ⟨b, hb⟩ := le_iff_exists_add_of_models.mp hle
      refine ⟨b + (r.val : M), (realize_substLower_of_eq sys Lᵢ Rᵢ r.val xs (b + r.val) ?_).mp hr.2⟩
      rw [← add_assoc, hb]
  · rintro ⟨z, hzL, hzU, hzC⟩
    let mkCand : (LinExpr n × LinExpr n) →
        Option (Option (LinExpr n × LinExpr n) × M) := fun (L, R) ↦
      if h : R.eval xs + 1 ≤ L.eval xs then some (some (L, R), diffOfAddOneLe h) else none
    let extras : List (Option (LinExpr n × LinExpr n) × M) := sys.lowers.filterMap mkCand
    have hextras : ∀ p ∈ extras, p.2 ≤ z ∧
        (p.1 = none → p.2 = 0) ∧
        (∀ Lᵢ Rᵢ, p.1 = some (Lᵢ, Rᵢ) → (Lᵢ, Rᵢ) ∈ sys.lowers ∧
          Rᵢ.eval xs + 1 ≤ Lᵢ.eval xs ∧ Rᵢ.eval xs + p.2 = Lᵢ.eval xs) := by
      intro p hp
      simp only [extras, List.mem_filterMap, mkCand] at hp
      rcases hp with ⟨⟨L, R⟩, hmem, hp'⟩
      split_ifs at hp' with hstrict
      · cases hp'
        have hspec := add_diffOfAddOneLe hstrict
        have hbz : diffOfAddOneLe hstrict ≤ z := by
          rw [← add_le_add_left_iff_of_models (z := R.eval xs), hspec]
          exact hzL (L, R) hmem
        refine ⟨hbz, fun hnone ↦ by simp at hnone, ?_⟩
        rintro L' R' hsome
        cases hsome
        exact ⟨hmem, hstrict, hspec⟩
    have hbase : ((none : Option (LinExpr n × LinExpr n)), (0 : M)).2 ≤ z ∧
        ((none : Option (LinExpr n × LinExpr n)) = none → (0 : M) = 0) ∧
        (∀ Lᵢ Rᵢ, (none : Option (LinExpr n × LinExpr n)) = some (Lᵢ, Rᵢ) →
          (Lᵢ, Rᵢ) ∈ sys.lowers ∧ Rᵢ.eval xs + 1 ≤ Lᵢ.eval xs ∧ Rᵢ.eval xs + 0 = Lᵢ.eval xs) :=
      ⟨zero_le_of_models z, fun _ ↦ rfl, fun _ _ h ↦ by cases h⟩
    let best := maxBySnd (none, (0 : M)) extras
    have hbest_mem : best ∈ (none, (0 : M)) :: extras := maxBySnd_mem (none, (0 : M)) extras
    have hbest_prop : best.2 ≤ z ∧ (best.1 = none → best.2 = 0) ∧
        (∀ Lᵢ Rᵢ, best.1 = some (Lᵢ, Rᵢ) → (Lᵢ, Rᵢ) ∈ sys.lowers ∧
          Rᵢ.eval xs + 1 ≤ Lᵢ.eval xs ∧ Rᵢ.eval xs + best.2 = Lᵢ.eval xs) := by
      rcases List.mem_cons.mp hbest_mem with h | h
      · rw [h]; exact hbase
      · exact hextras best h
    obtain ⟨d, hd⟩ := le_iff_exists_add_of_models.mp hbest_prop.1
    have hdiv := divMod_spec M_mod d
    set q := quotient M_mod d
    set r := remainder M_mod d
    set z' := best.2 + (r.val : M)
    have hz_eq : z = z' + M_mod • q := by
      rw [← hd, hdiv]
      change best.2 + (M_mod • q + (r.val : M)) = (best.2 + (r.val : M)) + M_mod • q
      ac_rfl
    have hz'le : z' ≤ z := le_iff_exists_add_of_models.mpr ⟨M_mod • q, hz_eq.symm⟩
    have hz'sys : sys.Realize xs z' := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨L, R⟩ hLR
        by_cases hle : L.eval xs ≤ R.eval xs
        · exact hle.trans (le_iff_exists_add_of_models.mpr ⟨z', rfl⟩)
        · have hstrict : R.eval xs + 1 ≤ L.eval xs := not_le_iff_add_one_le_of_models.mp hle
          set b := diffOfAddOneLe hstrict
          have hspec : R.eval xs + b = L.eval xs := add_diffOfAddOneLe hstrict
          have hcand : (some (L, R), b) ∈ (none, (0 : M)) :: extras := by
            refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(L, R), hLR, ?_⟩)
            simp [mkCand, hstrict, b]
          have hble : b ≤ best.2 := le_maxBySnd (none, (0 : M)) extras (some (L, R), b) hcand
          have hbz' : b ≤ z' := hble.trans (le_iff_exists_add_of_models.mpr ⟨(r.val : M), rfl⟩)
          calc
            L.eval xs = R.eval xs + b := hspec.symm
            _ ≤ R.eval xs + z' := add_le_add_left_of_models hbz' (R.eval xs)
      · rintro ⟨U, V⟩ hUV
        exact (add_le_add_left_of_models hz'le (U.eval xs)).trans (hzU (U, V) hUV)
      · rintro ⟨p, C, a, D', b⟩ hc
        have hdvd : p + 1 ∣ M_mod := List.dvd_prod (List.mem_map.mpr ⟨(p, C, a, D', b), hc, rfl⟩)
        have hcong : ∀ (E : LinExpr n) (k : ℕ),
            modAddMonoidHom (p + 1) (E.eval xs + k • z) =
              modAddMonoidHom (p + 1) (E.eval xs + k • z') := fun E k ↦ by
          rw [hz_eq, smul_add, ← add_assoc, modAddMonoidHom_add, modAddMonoidHom_add,
            ← mul_nsmul, modAddMonoidHom_dvd_nsmul_eq_zero (dvd_mul_of_dvd_left hdvd k), add_zero]
        rw [← hcong C a, ← hcong D' b]
        exact hzC (p, C, a, D', b) hc
    simp only [CooperBounds.elimDisj, PresQF.realize_or, PresQF.realize_disj, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap]
    cases htag : best.1 with
    | none =>
      left
      have hb0 : best.2 = 0 := hbest_prop.2.1 htag
      have hz'r : z' = (r.val : M) := by simp [z', hb0]
      refine ⟨_, ⟨r, rfl⟩, (realize_substConst sys r.val xs).mpr ?_⟩
      rwa [← hz'r]
    | some p =>
      right
      obtain ⟨hmem, hstrict, hspec⟩ := hbest_prop.2.2 p.1 p.2 htag
      refine ⟨_, ⟨p, hmem, r, rfl⟩, ?_⟩
      simp only [CooperBounds.substLower, PresQF.realize_and, PresQF.realize_atom,
        PresAtom.realize_le, LinExpr.eval_add, LinExpr.eval_constExpr, Nat.cast_one]
      refine ⟨hstrict, (realize_substLower_of_eq sys p.1 p.2 r.val xs z' ?_).mpr hz'sys⟩
      change p.2.eval xs + (best.2 + (r.val : M)) = p.1.eval xs + (r.val : M)
      rw [← add_assoc, hspec]

/-- Cooper's existential elimination on a single conjunction `atoms : List (PresAtom (n + 1))`. -/
def elimExConjunction {n : ℕ} (atoms : List (PresAtom (n + 1))) : PresQF n :=
  let s := splitAtoms atoms
  (PresQF.conj (s.consts.map .atom)).and s.toCooperBounds.elimDisj

/-- Semantic correctness of `elimExConjunction` in every compatible model of
`orderedPresburgerTheory`. -/
theorem realize_elimExConjunction {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (atoms : List (PresAtom (n + 1))) (xs : Fin n → M) :
    (elimExConjunction atoms).Realize xs ↔ ∃ x : M, ∀ a ∈ atoms, a.Realize (Fin.snoc xs x) := by
  simp only [elimExConjunction, PresQF.realize_and, PresQF.realize_conj, List.mem_map,
    realize_cooperBounds_elimDisj]
  have hpos := splitAtoms_pos_coeff atoms
  have hnorm := exists_splitConj_iff_exists_cooperBounds (splitAtoms atoms) hpos.1 hpos.2 xs
  constructor
  · rintro ⟨hC, hz⟩
    obtain ⟨x, hx⟩ := hnorm.mpr hz
    refine ⟨x, fun a ha ↦ (realize_splitAtoms atoms xs x).mpr ?_ a ha⟩
    exact ⟨fun c hc ↦ by simpa using hC _ ⟨c, hc, rfl⟩, hx⟩
  · rintro ⟨x, hx⟩
    have hs := (realize_splitAtoms atoms xs x).mp hx
    refine ⟨?_, hnorm.mp ⟨x, hs.2⟩⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hs.1 c hc

/-- Existential quantifier elimination for `PresQF (n + 1)` via DNF and `elimExConjunction`. -/
def elimExQF {n : ℕ} (φ : PresQF (n + 1)) : PresQF n :=
  PresQF.disj ((PresQF.toDNF φ).map elimExConjunction)

/-- Semantic correctness of `elimExQF` in every compatible model of `orderedPresburgerTheory`. -/
theorem realize_elimExQF {n : ℕ} {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (φ : PresQF (n + 1)) (xs : Fin n → M) :
    (elimExQF φ).Realize xs ↔ ∃ x : M, φ.Realize (Fin.snoc xs x) := by
  simp only [elimExQF, PresQF.realize_disj, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    obtain ⟨x, hx⟩ := (realize_elimExConjunction c xs).mp h
    exact ⟨x, (PresQF.realize_toDNF φ (Fin.snoc xs x)).mp ⟨c, hc, hx⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hcx⟩ := (PresQF.realize_toDNF φ (Fin.snoc xs x)).mpr hx
    exact ⟨_, ⟨c, hc, rfl⟩, (realize_elimExConjunction c xs).mpr ⟨x, hcx⟩⟩

/-! ### 4. Bounded-Formula Quantifier Elimination and Closed Evaluation -/

/-- Cooper-style quantifier elimination on `Language.orderedPresburger` bounded formulas. -/
def qeBoundedFormula : ∀ {n : ℕ}, Language.orderedPresburger.BoundedFormula Empty n → PresQF n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      let e₁ := LinExpr.ofTerm t₁
      let e₂ := LinExpr.ofTerm t₂
      (PresQF.atom (.le e₁ e₂)).and (PresQF.atom (.le e₂ e₁))
  | _, @BoundedFormula.rel _ _ _ l R ts =>
      match l, R with
      | _, Sum.inl e => isEmptyElim e
      | 2, Sum.inr .le => .atom (.le (LinExpr.ofTerm (ts 0)) (LinExpr.ofTerm (ts 1)))
  | _, .imp φ₁ φ₂ => (qeBoundedFormula φ₁).not.or (qeBoundedFormula φ₂)
  | _, .all φ => (elimExQF (qeBoundedFormula φ).not).not

/-- Definitional equation for `qeBoundedFormula` on `⊥`. -/
@[simp, grind =] theorem qeBoundedFormula_falsum {n : ℕ} :
    qeBoundedFormula (BoundedFormula.falsum :
      Language.orderedPresburger.BoundedFormula Empty n) = .falsum := rfl
/-- Definitional equation for `qeBoundedFormula` on term equality. -/
@[simp, grind =] theorem qeBoundedFormula_equal {n : ℕ}
    (t₁ t₂ : Language.orderedPresburger.Term (Empty ⊕ Fin n)) :
    qeBoundedFormula (.equal t₁ t₂) =
      (PresQF.atom (.le (LinExpr.ofTerm t₁) (LinExpr.ofTerm t₂))).and
        (PresQF.atom (.le (LinExpr.ofTerm t₂) (LinExpr.ofTerm t₁))) := rfl
/-- Definitional equation for `qeBoundedFormula` on implication. -/
@[simp, grind =] theorem qeBoundedFormula_imp {n : ℕ}
    (φ₁ φ₂ : Language.orderedPresburger.BoundedFormula Empty n) :
    qeBoundedFormula (φ₁.imp φ₂) = (qeBoundedFormula φ₁).not.or (qeBoundedFormula φ₂) := rfl
/-- Definitional equation for `qeBoundedFormula` on universal quantification. -/
@[simp, grind =] theorem qeBoundedFormula_all {n : ℕ}
    (φ : Language.orderedPresburger.BoundedFormula Empty (n + 1)) :
    qeBoundedFormula φ.all = (elimExQF (qeBoundedFormula φ).not).not := rfl

/-- Semantic correctness of `qeBoundedFormula` in every compatible model of
`orderedPresburgerTheory`. -/
theorem realize_qeBoundedFormula {M : Type*} [AddCommMonoidWithOne M] [LinearOrder M]
    [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory] :
    ∀ {n : ℕ} (φ : Language.orderedPresburger.BoundedFormula Empty n)
      (v : Empty → M) (xs : Fin n → M),
      (qeBoundedFormula φ).Realize xs ↔ φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [qeBoundedFormula_equal, PresQF.realize_and, PresQF.realize_atom,
      PresAtom.realize_le]
    rw [LinExpr.eval_ofTerm _ v, LinExpr.eval_ofTerm _ v]
    exact (@le_antisymm_iff M _ _ _).symm
  | _, @BoundedFormula.rel _ _ _ l R ts, v, xs => by
    rcases R with e | r
    · exact isEmptyElim e
    · cases r
      simp only [qeBoundedFormula, PresQF.realize_atom, PresAtom.realize_le]
      rw [LinExpr.eval_ofTerm _ v, LinExpr.eval_ofTerm _ v]
      change Term.realize (Sum.elim v xs) (ts 0) ≤ Term.realize (Sum.elim v xs) (ts 1) ↔
        RelMap (leSymb : Language.orderedPresburger.Relations 2)
          fun i ↦ Term.realize (Sum.elim v xs) (ts i)
      exact (CompatibleOrderedPresburger.relMap_le
        (fun i ↦ (ts i).realize (Sum.elim v xs))).symm
  | _, .imp φ₁ φ₂, v, xs => by
    simp only [qeBoundedFormula_imp, PresQF.realize_or, PresQF.realize_not,
      BoundedFormula.realize_imp, realize_qeBoundedFormula φ₁ v xs,
      realize_qeBoundedFormula φ₂ v xs, imp_iff_not_or]
  | _, .all φ, v, xs => by
    simp only [qeBoundedFormula_all, PresQF.realize_not, realize_elimExQF,
      BoundedFormula.realize_all]
    constructor
    · intro h x
      exact (realize_qeBoundedFormula φ v (Fin.snoc xs x)).mp (by
        by_contra hx; exact h ⟨x, hx⟩)
    · rintro h ⟨x, hx⟩
      exact hx ((realize_qeBoundedFormula φ v (Fin.snoc xs x)).mpr (h x))

/-- Boolean decision procedure on closed `PresAtom 0` atoms. -/
def evalPresAtom0 : PresAtom 0 → Bool
  | .le lhs rhs => decide (lhs.const ≤ rhs.const)
  | .congr modPred lhs rhs => decide (lhs.const % (modPred + 1) = rhs.const % (modPred + 1))

/-- Boolean decision procedure on closed `PresQF 0` quantifier-free formulas. -/
def evalPresQF0 : PresQF 0 → Bool
  | .falsum => false
  | .atom a => evalPresAtom0 a
  | .not φ => !(evalPresQF0 φ)
  | .and φ ψ => evalPresQF0 φ && evalPresQF0 ψ
  | .or φ ψ => evalPresQF0 φ || evalPresQF0 ψ

/-- Semantic soundness and completeness of `evalPresAtom0` in every compatible model of
`orderedPresburgerTheory`. -/
theorem realize_presAtom0_iff_evalPresAtom0_eq_true {M : Type*} [AddCommMonoidWithOne M]
    [LinearOrder M] [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (a : PresAtom 0) (xs : Fin 0 → M) :
    a.Realize xs ↔ evalPresAtom0 a = true := by
  cases a with
  | le lhs rhs =>
    simp only [PresAtom.realize_le, LinExpr.eval_fin_zero, evalPresAtom0, decide_eq_true_eq]
    exact natCast_le_iff
  | congr modPred lhs rhs =>
    simp only [PresAtom.realize_congr, LinExpr.eval_fin_zero, evalPresAtom0, decide_eq_true_eq,
      modAddMonoidHom_natCast]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      simpa only [ZMod.val_natCast] using hv
    · intro h
      rw [← ZMod.natCast_mod lhs.const, ← ZMod.natCast_mod rhs.const, h]

/-- Semantic soundness and completeness of `evalPresQF0` in every compatible model of
`orderedPresburgerTheory`. -/
theorem realize_presQF0_iff_evalPresQF0_eq_true {M : Type*} [AddCommMonoidWithOne M]
    [LinearOrder M] [CompatibleOrderedPresburger M] [M ⊨ orderedPresburgerTheory]
    (φ : PresQF 0) (xs : Fin 0 → M) :
    φ.Realize xs ↔ evalPresQF0 φ = true := by
  induction φ with
  | falsum => simp [evalPresQF0]
  | atom a => exact realize_presAtom0_iff_evalPresAtom0_eq_true a xs
  | not φ ih => simp [evalPresQF0, ih]
  | and φ ψ ih₁ ih₂ => simp [evalPresQF0, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [evalPresQF0, ih₁, ih₂]

/-! ### 5. Abstract Model Extraction, Completeness, and Concrete Witnesses -/

/-- Every model of `orderedPresburgerTheory` models `Language.orderedPresburger.linearOrderTheory`.
-/
instance instModelsLinearOrderTheoryOfOrderedPresburger (M : Type*)
    [Language.orderedPresburger.Structure M] [h : M ⊨ orderedPresburgerTheory] :
    M ⊨ Language.orderedPresburger.linearOrderTheory :=
  h.mono (Set.subset_union_left.trans Set.subset_union_left)

section AbstractExtractors

variable (M : Type*) [Language.orderedPresburger.Structure M]

/-- Extracts `Zero M` from an abstract `Language.orderedPresburger.Structure M`. -/
@[instance_reducible] def zeroOfStructure : Zero M := ⟨funMap zeroFunc ![]⟩
/-- Extracts `One M` from an abstract `Language.orderedPresburger.Structure M`. -/
@[instance_reducible] def oneOfStructure : One M := ⟨funMap oneFunc ![]⟩
/-- Extracts `Add M` from an abstract `Language.orderedPresburger.Structure M`. -/
@[instance_reducible] def addOfStructure : Add M := ⟨fun x y ↦ funMap addFunc ![x, y]⟩
/-- Extracts `LE M` from an abstract `Language.orderedPresburger.Structure M`. -/
@[instance_reducible] def leOfStructure : LE M :=
  Language.leOfStructure Language.orderedPresburger M

attribute [local instance] zeroOfStructure oneOfStructure addOfStructure leOfStructure in
/-- Equips an abstract `Language.orderedPresburger.Structure M` with
`CompatibleOrderedPresburger M` relative to its extracted `(0, 1, +, ≤)` operations. -/
@[instance_reducible]
def compatibleOrderedPresburgerOfStructure : CompatibleOrderedPresburger M where
  funMap_zero := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_one := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_add := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
  relMap_le := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl

/-- Canonical `LinearOrder` extracted on an abstract `Language.orderedPresburger.Structure`
modelling `orderedPresburgerTheory`. -/
@[instance_reducible]
noncomputable def linearOrderOfOrderedPresburger [M ⊨ orderedPresburgerTheory] : LinearOrder M :=
  let _ : DecidableRel (fun a b : M ↦
    RelMap (leSymb : Language.orderedPresburger.Relations 2) ![a, b]) :=
    Classical.decRel _
  Language.orderedPresburger.linearOrderOfModels M

/-- Canonical `AddCommMonoidWithOne` extracted on an abstract `Language.orderedPresburger.Structure`
modelling `orderedPresburgerTheory`. -/
@[instance_reducible]
def addCommMonoidWithOneOfOrderedPresburger [M ⊨ orderedPresburgerTheory] :
    AddCommMonoidWithOne M :=
  let _ := zeroOfStructure M
  let _ := oneOfStructure M
  let _ := addOfStructure M
  let _ := leOfStructure M
  let _ := compatibleOrderedPresburgerOfStructure M
  addCommMonoidWithOneOfModels M

end AbstractExtractors

/-- Every sentence `φ` of `Language.orderedPresburger` is entailed by `orderedPresburgerTheory`
if and only if `evalPresQF0 (qeBoundedFormula φ) = true`. -/
theorem models_sentence_iff_evalPresQF0 (φ : Language.orderedPresburger.Sentence) :
    orderedPresburgerTheory ⊨ᵇ φ ↔ evalPresQF0 (qeBoundedFormula φ) = true := by
  constructor
  · intro h
    have hnat : ℕ ⊨ φ := h.realize_sentence ℕ
    simp only [Sentence.Realize, Formula.Realize] at hnat
    rw [← realize_qeBoundedFormula (M := ℕ), realize_presQF0_iff_evalPresQF0_eq_true] at hnat
    exact hnat
  · intro h M v xs
    let _ := addCommMonoidWithOneOfOrderedPresburger M
    let _ := linearOrderOfOrderedPresburger M
    let _ := compatibleOrderedPresburgerOfStructure M
    rw [← realize_qeBoundedFormula (M := M), realize_presQF0_iff_evalPresQF0_eq_true]
    exact h

/-- **Completeness of Ordered Presburger Arithmetic**: `orderedPresburgerTheory` (`Pr_≤`) is a
complete first-order theory. -/
theorem orderedPresburgerTheory_isComplete : orderedPresburgerTheory.IsComplete := by
  refine ⟨Theory.Model.isSatisfiable ℕ, fun φ ↦ ?_⟩
  cases h : evalPresQF0 (qeBoundedFormula φ)
  · right
    rw [models_sentence_iff_evalPresQF0]
    change !(evalPresQF0 (qeBoundedFormula φ)) || false = true
    simp [h]
  · exact Or.inl ((models_sentence_iff_evalPresQF0 φ).mpr h)

/-- Concrete entailment witness: `orderedPresburgerTheory` entails parity `∀ x, ∃ q, x = 2 • q ∨
x = 2 • q + 1`. -/
theorem parity_models_orderedPresburgerTheory :
    orderedPresburgerTheory ⊨ᵇ
      ((∀' ∃' ((&0 =' (2 • &1)) ⊔ (&0 =' (2 • &1 + 1)))) :
        Language.orderedPresburger.Sentence) := by
  rw [Theory.models_sentence_iff]
  intro M
  let _ := addCommMonoidWithOneOfOrderedPresburger M
  let _ := linearOrderOfOrderedPresburger M
  let _ := compatibleOrderedPresburgerOfStructure M
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_add, realize_one, realize_nsmul]
  intro x
  refine ⟨quotient 2 x, ?_⟩
  have hspec := divMod_spec 2 x
  have hrem : (remainder 2 x).val = 0 ∨ (remainder 2 x).val = 1 := by
    have hlt := (remainder 2 x).isLt
    omega
  rcases hrem with h0 | h1
  · left; simpa [Fin.snoc, h0] using hspec
  · right; simpa [Fin.snoc, h1] using hspec

/-- Concrete entailment witness: `orderedPresburgerTheory` entails `¬ ∃ x, x + x = 1`. -/
theorem not_exists_double_eq_one_models_orderedPresburgerTheory :
    orderedPresburgerTheory ⊨ᵇ
      ((∼(∃' ((&0 + &0) =' 1))) : Language.orderedPresburger.Sentence) := by
  rw [Theory.models_sentence_iff]
  intro M
  let _ := addCommMonoidWithOneOfOrderedPresburger M
  let _ := linearOrderOfOrderedPresburger M
  let _ := compatibleOrderedPresburgerOfStructure M
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_add, realize_one]
  rintro ⟨x, hx⟩
  have hx' : x + x = (1 : M) := by simpa [Fin.snoc] using hx
  have h0 : modAddMonoidHom 2 (x + x) = modAddMonoidHom 2 (1 : M) := congrArg _ hx'
  rw [← two_nsmul, modAddMonoidHom_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    modAddMonoidHom_one] at h0
  exact zero_ne_one h0

end FirstOrder.OrderedPresburger
