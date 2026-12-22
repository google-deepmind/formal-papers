module

public import PaperLib.Computability.Complexity.Valiant.SignedMatrix
public import PaperLib.Computability.Complexity.Valiant.TrackGadget
public import PaperLib.Computability.Complexity.Valiant.XorGadget

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Valiant's Signed Permanent Construction for 3-SAT

Establishes Valiant's exact scaling identity
`(valiantSignedMat Φ).permanent = (2 : ℤ) ^ (3 * Φ.clauses.length) * (Nat.card ... : ℤ)` for the
explicit signed matrix `Computability.valiantSignedMat Φ` constructed in
`PaperLib.Computability.Complexity.Valiant.SignedMatrix`, under standard Lean axioms.

## Main declarations

- **Exact signed permanent scaling**: `Computability.valiantSignedMat_permanent`.
-/

public section

namespace Computability

/-! ### Section 1: Inductive Elimination of the `3 * m` XOR Coupling Gadgets -/

private def varStepWeight (Φ : ThreeSATInstance) (k : ℕ)
    (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) : ℤ :=
  if h2 : i.val % 2 = 0 ∧ i.val + 1 < 2 * (3 * Φ.clauses.length) + 1 then
    let ℓ := i.val / 2
    have hℓ : ℓ < 3 * Φ.clauses.length := by omega
    if valiantLitVar Φ ℓ = v.val ∧ valiantLitPol Φ ℓ != b then
      if k ≤ ℓ ∧ ch ⟨ℓ, hℓ⟩ = true then 1 else 0
    else 1
  else 1

private def varLoopWeight (Φ : ThreeSATInstance) (k : ℕ)
    (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) : ℤ :=
  if h2 : i.val < 2 * (3 * Φ.clauses.length) then
    let ℓ := i.val / 2
    have hℓ : ℓ < 3 * Φ.clauses.length := by omega
    if valiantLitVar Φ ℓ = v.val ∧ valiantLitPol Φ ℓ != b then
      if ℓ < k ∨ ch ⟨ℓ, hℓ⟩ = false then 1 else 0
    else 1
  else 1

private def clauseActive (k m : ℕ) (ch : Fin (3 * m) → Bool) (j : Fin m) (r : Fin 3) : Bool :=
  let ℓ := 3 * j.val + r.val
  if hℓ : ℓ < 3 * m then decide (ℓ < k) || ch ⟨ℓ, hℓ⟩ else true

private def baseMat (Φ : ThreeSATInstance) (k : ℕ)
    (ch : Fin (3 * Φ.clauses.length) → Bool) :
    Matrix ((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
        (Fin Φ.clauses.length × Fin 3))
      ((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
        (Fin Φ.clauses.length × Fin 3)) ℤ :=
  Matrix.of fun x y ↦ match x, y with
  | .inl (v₁, t₁), .inl (v₂, t₂) =>
      if v₁ = v₂ then
        valiantTrackMat (2 * (3 * Φ.clauses.length))
          (varStepWeight Φ k ch v₁) (varLoopWeight Φ k ch v₁) t₁ t₂
      else 0
  | .inr (j₁, r₁), .inr (j₂, r₂) =>
      if j₁ = j₂ then
        valiantClauseCollapsed ℤ
          (clauseActive k Φ.clauses.length ch j₁ 0)
          (clauseActive k Φ.clauses.length ch j₁ 1)
          (clauseActive k Φ.clauses.length ch j₁ 2) r₁ r₂
      else 0
  | _, _ => 0

private def litInNode (Φ : ThreeSATInstance) {ℓ : ℕ} (hℓ : ℓ < 3 * Φ.clauses.length) :
    (Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
      (Fin Φ.clauses.length × Fin 3) :=
  Sum.inl (⟨valiantLitVar Φ ℓ, valiantLitVar_lt Φ hℓ⟩,
    trackVertex (!valiantLitPol Φ ℓ) ⟨2 * ℓ, by omega⟩)

private def litOutNode (Φ : ThreeSATInstance) {ℓ : ℕ} (hℓ : ℓ < 3 * Φ.clauses.length) :
    (Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
      (Fin Φ.clauses.length × Fin 3) :=
  Sum.inl (⟨valiantLitVar Φ ℓ, valiantLitVar_lt Φ hℓ⟩,
    trackVertex (!valiantLitPol Φ ℓ) ⟨2 * ℓ + 1, by omega⟩)

private def litClauseNode (Φ : ThreeSATInstance) {ℓ : ℕ} (hℓ : ℓ < 3 * Φ.clauses.length) :
    (Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
      (Fin Φ.clauses.length × Fin 3) :=
  Sum.inr (⟨ℓ / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨ℓ % 3, Nat.mod_lt _ (by omega)⟩)

private def partialMat (Φ : ThreeSATInstance) (k : ℕ) (hk : k ≤ 3 * Φ.clauses.length)
    (ch : Fin (3 * Φ.clauses.length) → Bool) :
    Matrix (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
          (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin k × Fin 4))
      (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
          (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin k × Fin 4)) ℤ :=
  Matrix.of fun x y ↦ match x, y with
  | .inl b₁, .inl b₂ => baseMat Φ k ch b₁ b₂
  | .inl b₁, .inr (ℓ, p) =>
      if (b₁ = litClauseNode Φ (by omega : ℓ.val < 3 * Φ.clauses.length) ∧ p = 0) ∨
          (b₁ = litInNode Φ (by omega : ℓ.val < 3 * Φ.clauses.length) ∧ p = 2) then 1
      else 0
  | .inr (ℓ, p), .inl b₂ =>
      if (p = 1 ∧ b₂ = litClauseNode Φ (by omega : ℓ.val < 3 * Φ.clauses.length)) ∨
          (p = 3 ∧ b₂ = litOutNode Φ (by omega : ℓ.val < 3 * Φ.clauses.length)) then 1
      else 0
  | .inr (ℓ₁, p₁), .inr (ℓ₂, p₂) =>
      if ℓ₁ = ℓ₂ then valiantXorMatrix ℤ p₁ p₂ else 0

private lemma litNode_disjoint_of_ne (Φ : ThreeSATInstance) {ℓ₁ ℓ₂ : ℕ}
    (h1 : ℓ₁ < 3 * Φ.clauses.length) (h2 : ℓ₂ < 3 * Φ.clauses.length) (hne : ℓ₁ ≠ ℓ₂) :
    litInNode Φ h1 ≠ litInNode Φ h2 ∧ litOutNode Φ h1 ≠ litOutNode Φ h2 ∧
      litInNode Φ h1 ≠ litOutNode Φ h2 ∧ litClauseNode Φ h1 ≠ litClauseNode Φ h2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp only [litInNode, Sum.inl.injEq, Prod.mk.injEq] at h
    cases h1 : valiantLitPol Φ ℓ₁ <;> cases h2 : valiantLitPol Φ ℓ₂ <;>
      simp [h1, h2, trackVertex_true, trackVertex_false, Fin.ext_iff] at h <;> omega
  · intro h; simp only [litOutNode, Sum.inl.injEq, Prod.mk.injEq] at h
    cases h1 : valiantLitPol Φ ℓ₁ <;> cases h2 : valiantLitPol Φ ℓ₂ <;>
      simp [h1, h2, trackVertex_true, trackVertex_false, Fin.ext_iff] at h <;> omega
  · intro h; simp only [litInNode, litOutNode, Sum.inl.injEq, Prod.mk.injEq] at h
    cases h1 : valiantLitPol Φ ℓ₁ <;> cases h2 : valiantLitPol Φ ℓ₂ <;>
      simp [h1, h2, trackVertex_true, trackVertex_false, Fin.ext_iff] at h <;> omega
  · intro h; simp only [litClauseNode, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    have := Nat.div_add_mod ℓ₁ 3; have := Nat.div_add_mod ℓ₂ 3; omega

private def splitXorEquiv (α : Type*) (k : ℕ) :
    (α ⊕ (Fin (k + 1) × Fin 4)) ≃ (α ⊕ (Fin k × Fin 4)) ⊕ Fin 4 where
  toFun
    | .inl a => .inl (.inl a)
    | .inr (ℓ, p) => if h : ℓ.val < k then .inl (.inr (⟨ℓ.val, h⟩, p)) else .inr p
  invFun
    | .inl (.inl a) => .inl a
    | .inl (.inr (ℓ, p)) => .inr (⟨ℓ.val, by omega⟩, p)
    | .inr p => .inr (⟨k, Nat.lt_succ_self k⟩, p)
  left_inv x := by
    rcases x with a | ⟨⟨i, hi⟩, p⟩
    · rfl
    · dsimp only
      by_cases h : i < k
      · rw [dite_eq_left h]
      · rw [dite_eq_right h, show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨i, hi⟩ from
          Fin.ext (show k = i by omega)]
  right_inv x := by
    rcases x with (a | ⟨⟨i, hi⟩, p⟩) | p
    · rfl
    · simp [hi]
    · simp

private lemma update_varStepWeight_false (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) :
    varStepWeight Φ (k + 1) ch v b i =
      varStepWeight Φ k (Function.update ch ⟨k, hk⟩ false) v b i := by
  dsimp only [varStepWeight]
  by_cases h2 : i.val % 2 = 0 ∧ i.val + 1 < 2 * (3 * Φ.clauses.length) + 1
  · rw [dite_eq_left h2, dite_eq_left h2]
    by_cases hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != b
    · rw [ite_eq_left hvl, ite_eq_left hvl]
      have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
      by_cases hdiv : i.val / 2 = k
      · simp [hdiv]
      · have hfne : (⟨i.val / 2, hℓ⟩ : Fin (3 * Φ.clauses.length)) ≠ ⟨k, hk⟩ :=
          fun h ↦ hdiv (congrArg Fin.val h)
        have hiff : k + 1 ≤ i.val / 2 ↔ k ≤ i.val / 2 := by omega
        simp [hiff, hfne]
    · rw [ite_eq_right hvl, ite_eq_right hvl]
  · rw [dite_eq_right h2, dite_eq_right h2]

private lemma update_varLoopWeight_false (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) :
    varLoopWeight Φ (k + 1) ch v b i =
      varLoopWeight Φ k (Function.update ch ⟨k, hk⟩ false) v b i := by
  dsimp only [varLoopWeight]
  by_cases h2 : i.val < 2 * (3 * Φ.clauses.length)
  · rw [dite_eq_left h2, dite_eq_left h2]
    by_cases hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != b
    · rw [ite_eq_left hvl, ite_eq_left hvl]
      have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
      by_cases hdiv : i.val / 2 = k
      · simp [hdiv]
      · have hfne : (⟨i.val / 2, hℓ⟩ : Fin (3 * Φ.clauses.length)) ≠ ⟨k, hk⟩ :=
          fun h ↦ hdiv (congrArg Fin.val h)
        have hiff : i.val / 2 < k + 1 ↔ i.val / 2 < k := by omega
        simp [hiff, hfne]
    · rw [ite_eq_right hvl, ite_eq_right hvl]
  · rw [dite_eq_right h2, dite_eq_right h2]

private lemma clauseActive_false_eq (k m : ℕ) (hk : k < 3 * m) (ch : Fin (3 * m) → Bool)
    (j : Fin m) (r : Fin 3) :
    clauseActive k m (Function.update ch ⟨k, hk⟩ false) j r =
      (if j = ⟨k / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
          r = ⟨k % 3, Nat.mod_lt _ (by omega)⟩
        then false else clauseActive (k + 1) m ch j r) := by
  dsimp only [clauseActive]
  have hdm := Nat.div_add_mod k 3
  by_cases hkr : j = ⟨k / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
      r = ⟨k % 3, Nat.mod_lt _ (by omega)⟩
  · rw [ite_eq_left hkr]
    have hjv : j.val = k / 3 := congrArg Fin.val hkr.1
    have hrv : r.val = k % 3 := congrArg Fin.val hkr.2
    have hℓ : 3 * j.val + r.val = k := by omega
    rw [dite_eq_left (by omega)]
    simp [hℓ]
  · rw [ite_eq_right hkr]
    by_cases hℓ : 3 * j.val + r.val < 3 * m
    · rw [dite_eq_left hℓ, dite_eq_left hℓ]
      have hjr := j.isLt; have hrr := r.isLt
      have hne : 3 * j.val + r.val ≠ k := fun h ↦
        hkr ⟨Fin.ext (show j.val = k / 3 by omega),
             Fin.ext (show r.val = k % 3 by omega)⟩
      have hfne : (⟨3 * j.val + r.val, hℓ⟩ : Fin (3 * m)) ≠ ⟨k, hk⟩ :=
        fun h ↦ hne (congrArg Fin.val h)
      have hdec : decide (3 * j.val + r.val < k) = decide (3 * j.val + r.val < k + 1) := by
        simp only [decide_eq_decide]; omega
      simp [hfne, hdec]
    · rw [dite_eq_right hℓ, dite_eq_right hℓ]

private lemma clauseCollapsed_isolate (b₀ b₁ b₂ : Bool) (r₀ r₁ r₂ : Fin 3) :
    (if r₁ = r₀ ∧ r₂ = r₀ then 1
      else if r₁ = r₀ ∨ r₂ = r₀ then 0
      else valiantClauseCollapsed ℤ b₀ b₁ b₂ r₁ r₂) =
    valiantClauseCollapsed ℤ (if r₀ = 0 then false else b₀)
      (if r₀ = 1 then false else b₁) (if r₀ = 2 then false else b₂) r₁ r₂ := by
  fin_cases r₀ <;> fin_cases r₁ <;> fin_cases r₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

private lemma baseMat_elim_false (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length)
    (ch : Fin (3 * Φ.clauses.length) → Bool)
    (x y : (Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
      (Fin Φ.clauses.length × Fin 3)) :
    (if x = litClauseNode Φ hk ∧ y = litClauseNode Φ hk then 1
      else if x = litClauseNode Φ hk ∨ y = litClauseNode Φ hk then 0
      else baseMat Φ (k + 1) ch x y) =
      baseMat Φ k (Function.update ch ⟨k, hk⟩ false) x y := by
  rcases x with ⟨v₁, t₁⟩ | ⟨j₁, r₁⟩ <;> rcases y with ⟨v₂, t₂⟩ | ⟨j₂, r₂⟩
  · simp only [litClauseNode, Sum.inl_ne_inr, false_and, or_self, ↓reduceIte, baseMat,
      Matrix.of_apply]
    by_cases hv : v₁ = v₂
    · rw [ite_eq_left hv, ite_eq_left hv]
      congr 1
      · funext b i; exact update_varStepWeight_false Φ k hk ch v₁ b i
      · funext b i; exact update_varLoopWeight_false Φ k hk ch v₁ b i
    · rw [ite_eq_right hv, ite_eq_right hv]
  · simp [litClauseNode, baseMat]
  · simp [litClauseNode, baseMat]
  · simp only [litClauseNode, Sum.inr.injEq, Prod.mk.injEq, baseMat, Matrix.of_apply]
    have hact := fun j r ↦ clauseActive_false_eq k Φ.clauses.length hk ch j r
    by_cases hj12 : j₁ = j₂
    · subst hj12
      rw [ite_eq_left rfl]
      by_cases hj0 : j₁ = ⟨k / 3, Nat.div_lt_of_lt_mul (by omega)⟩
      · simp only [hj0, true_and, hact]
        rw [clauseCollapsed_isolate _ _ _ ⟨k % 3, Nat.mod_lt _ (by omega)⟩ r₁ r₂]
        congr 1 <;> simp [eq_comm]
      · simp [hj0, hact]
    · have h1 : ¬ ((j₁ = ⟨k / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
          r₁ = ⟨k % 3, Nat.mod_lt _ (by omega)⟩) ∧
          (j₂ = ⟨k / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
          r₂ = ⟨k % 3, Nat.mod_lt _ (by omega)⟩)) :=
        fun h ↦ hj12 (h.1.1.trans h.2.1.symm)
      rw [ite_eq_right h1, ite_eq_right hj12, ite_eq_right hj12]
      split_ifs <;> rfl

private lemma update_varStepWeight_true (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) :
    varStepWeight Φ k (Function.update ch ⟨k, hk⟩ true) v b i =
      if v.val = valiantLitVar Φ k ∧ b = !valiantLitPol Φ k ∧ i.val = 2 * k then 1
      else varStepWeight Φ (k + 1) ch v b i := by
  dsimp only [varStepWeight]
  by_cases hhit : v.val = valiantLitVar Φ k ∧ b = !valiantLitPol Φ k ∧ i.val = 2 * k
  · rcases hhit with ⟨hv, hb, hi⟩
    have h2 : i.val % 2 = 0 ∧ i.val + 1 < 2 * (3 * Φ.clauses.length) + 1 := by omega
    have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
    have hkeq : (⟨i.val / 2, hℓ⟩ : Fin (3 * Φ.clauses.length)) = ⟨k, hk⟩ :=
      Fin.ext (show i.val / 2 = k by omega)
    have hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != b := by
      rw [show i.val / 2 = k by omega, hv, hb]; cases valiantLitPol Φ k <;> simp
    rw [ite_eq_left ⟨hv, hb, hi⟩, dite_eq_left h2, ite_eq_left hvl]
    simp [hkeq, show k ≤ i.val / 2 by omega]
  · rw [ite_eq_right hhit]
    by_cases h2 : i.val % 2 = 0 ∧ i.val + 1 < 2 * (3 * Φ.clauses.length) + 1
    · rw [dite_eq_left h2, dite_eq_left h2]
      by_cases hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != b
      · rw [ite_eq_left hvl, ite_eq_left hvl]
        have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
        by_cases hdiv : i.val / 2 = k
        · exfalso; apply hhit
          refine ⟨hvl.1.symm.trans (congrArg (valiantLitVar Φ) hdiv), ?_, by omega⟩
          cases hpol : valiantLitPol Φ k <;>
            simp [hdiv, hpol] at hvl <;> simp [hvl.2]
        · have hfne : (⟨i.val / 2, hℓ⟩ : Fin (3 * Φ.clauses.length)) ≠ ⟨k, hk⟩ :=
            fun h ↦ hdiv (congrArg Fin.val h)
          have hiff : k ≤ i.val / 2 ↔ k + 1 ≤ i.val / 2 := by omega
          simp [hiff, hfne]
      · rw [ite_eq_right hvl, ite_eq_right hvl]
    · rw [dite_eq_right h2, dite_eq_right h2]

private lemma update_varLoopWeight_true (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) :
    varLoopWeight Φ k (Function.update ch ⟨k, hk⟩ true) v b i =
      if v.val = valiantLitVar Φ k ∧ b = !valiantLitPol Φ k ∧
          (i.val = 2 * k ∨ i.val = 2 * k + 1) then 0
      else varLoopWeight Φ (k + 1) ch v b i := by
  dsimp only [varLoopWeight]
  by_cases hhit : v.val = valiantLitVar Φ k ∧ b = !valiantLitPol Φ k ∧
      (i.val = 2 * k ∨ i.val = 2 * k + 1)
  · rcases hhit with ⟨hv, hb, hi⟩
    have h2 : i.val < 2 * (3 * Φ.clauses.length) := by omega
    have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
    have hkeq : (⟨i.val / 2, hℓ⟩ : Fin (3 * Φ.clauses.length)) = ⟨k, hk⟩ :=
      Fin.ext (show i.val / 2 = k by omega)
    have hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != b := by
      rw [show i.val / 2 = k by omega, hv, hb]; cases valiantLitPol Φ k <;> simp
    rw [ite_eq_left ⟨hv, hb, hi⟩, dite_eq_left h2, ite_eq_left hvl]
    simp [hkeq, show ¬ (i.val / 2 < k) by omega]
  · rw [ite_eq_right hhit]
    by_cases h2 : i.val < 2 * (3 * Φ.clauses.length)
    · rw [dite_eq_left h2, dite_eq_left h2]
      by_cases hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != b
      · rw [ite_eq_left hvl, ite_eq_left hvl]
        have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
        by_cases hdiv : i.val / 2 = k
        · exfalso; apply hhit
          refine ⟨hvl.1.symm.trans (congrArg (valiantLitVar Φ) hdiv), ?_, by omega⟩
          cases hpol : valiantLitPol Φ k <;>
            simp [hdiv, hpol] at hvl <;> simp [hvl.2]
        · have hfne : (⟨i.val / 2, hℓ⟩ : Fin (3 * Φ.clauses.length)) ≠ ⟨k, hk⟩ :=
            fun h ↦ hdiv (congrArg Fin.val h)
          have hiff : i.val / 2 < k ↔ i.val / 2 < k + 1 := by omega
          simp [hiff, hfne]
      · rw [ite_eq_right hvl, ite_eq_right hvl]
    · rw [dite_eq_right h2, dite_eq_right h2]

private lemma clauseActive_true_eq (k m : ℕ) (hk : k < 3 * m) (ch : Fin (3 * m) → Bool)
    (j : Fin m) (r : Fin 3) :
    clauseActive k m (Function.update ch ⟨k, hk⟩ true) j r =
      clauseActive (k + 1) m ch j r := by
  dsimp only [clauseActive]
  by_cases hℓ : 3 * j.val + r.val < 3 * m
  · rw [dite_eq_left hℓ, dite_eq_left hℓ, Function.update_apply]
    by_cases heq : 3 * j.val + r.val = k
    · have hfeq : (⟨3 * j.val + r.val, hℓ⟩ : Fin (3 * m)) = ⟨k, hk⟩ := Fin.ext heq
      rw [ite_eq_left hfeq]; simp [heq]
    · have hfne : (⟨3 * j.val + r.val, hℓ⟩ : Fin (3 * m)) ≠ ⟨k, hk⟩ :=
        fun h ↦ heq (congrArg Fin.val h)
      rw [ite_eq_right hfne]
      have hdec : decide (3 * j.val + r.val < k) = decide (3 * j.val + r.val < k + 1) := by
        simp only [decide_eq_decide]; omega
      rw [hdec]
  · rw [dite_eq_right hℓ, dite_eq_right hℓ]

private lemma trackMat_elim_true_aux (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    (t₁ t₂ : TrackVertex (2 * (3 * Φ.clauses.length))) :
    (if t₁ = trackVertex (!valiantLitPol Φ k) ⟨2 * k, by omega⟩ ∧
          t₂ = trackVertex (!valiantLitPol Φ k) ⟨2 * k + 1, by omega⟩ then 1
      else if t₁ = trackVertex (!valiantLitPol Φ k) ⟨2 * k, by omega⟩ ∨
          t₂ = trackVertex (!valiantLitPol Φ k) ⟨2 * k + 1, by omega⟩ then 0
      else valiantTrackMat (2 * (3 * Φ.clauses.length))
        (varStepWeight Φ (k + 1) ch ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩)
        (varLoopWeight Φ (k + 1) ch ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩) t₁ t₂) =
    valiantTrackMat (2 * (3 * Φ.clauses.length))
      (varStepWeight Φ k (Function.update ch ⟨k, hk⟩ true)
        ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩)
      (varLoopWeight Φ k (Function.update ch ⟨k, hk⟩ true)
        ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩) t₁ t₂ := by
  have hust := update_varStepWeight_true Φ k hk ch ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩
  have hult := update_varLoopWeight_true Φ k hk ch ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩
  cases hpol : valiantLitPol Φ k
  · rcases t₁ with ⟨⟩ | (j₁ | j₁) <;> rcases t₂ with ⟨⟩ | (j₂ | j₂) <;>
      simp only [hpol, Bool.not_false, trackVertex_true, valiantTrackMat_apply,
        Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
        false_and, true_and, and_false, or_false, false_or, ↓reduceIte, hust, hult, Fin.ext_iff]
    · by_cases h2 : j₂.val = 2 * k + 1 <;> simp [h2]
    · by_cases h1 : j₁.val = 2 * k <;> simp [h1]; omega
    · by_cases h1 : j₁.val = 2 * k <;> by_cases h2 : j₂.val = 2 * k + 1 <;>
        by_cases hij : j₁.val = j₂.val <;> by_cases hsucc : j₁.val + 1 = j₂.val <;>
        simp [h1, h2, hij, hsucc] <;> omega
    · simp
    · simp
    · simp
  · rcases t₁ with ⟨⟩ | (j₁ | j₁) <;> rcases t₂ with ⟨⟩ | (j₂ | j₂) <;>
      simp only [hpol, Bool.not_true, trackVertex_false, valiantTrackMat_apply,
        Sum.inr.injEq, Sum.inl_ne_inr,
        false_and, true_and, and_false, or_false, false_or, ↓reduceIte, hust, hult, Fin.ext_iff]
    · by_cases h2 : j₂.val = 2 * k + 1 <;> simp [h2]
    · simp
    · simp
    · by_cases h1 : j₁.val = 2 * k <;> simp [h1]; omega
    · simp
    · by_cases h1 : j₁.val = 2 * k <;> by_cases h2 : j₂.val = 2 * k + 1 <;>
        by_cases hij : j₁.val = j₂.val <;> by_cases hsucc : j₁.val + 1 = j₂.val <;>
        simp [h1, h2, hij, hsucc] <;> omega

private lemma baseMat_elim_true (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    (x y : (Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
      (Fin Φ.clauses.length × Fin 3)) :
    (if x = litInNode Φ hk ∧ y = litOutNode Φ hk then 1
      else if x = litInNode Φ hk ∨ y = litOutNode Φ hk then 0
      else baseMat Φ (k + 1) ch x y) =
      baseMat Φ k (Function.update ch ⟨k, hk⟩ true) x y := by
  rcases x with ⟨v₁, t₁⟩ | ⟨j₁, r₁⟩ <;> rcases y with ⟨v₂, t₂⟩ | ⟨j₂, r₂⟩
  · by_cases hv : v₁ = ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩ ∧
        v₂ = ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩
    · rcases hv with ⟨rfl, rfl⟩
      simp only [litInNode, litOutNode, baseMat, Matrix.of_apply, ↓reduceIte,
        Sum.inl.injEq, Prod.mk.injEq, true_and]
      exact trackMat_elim_true_aux Φ k hk ch t₁ t₂
    · have hnot : ¬ (Sum.inl (v₁, t₁) = litInNode Φ hk ∧ Sum.inl (v₂, t₂) = litOutNode Φ hk) :=
        fun h ↦ hv ⟨congrArg Prod.fst (Sum.inl.inj h.1), congrArg Prod.fst (Sum.inl.inj h.2)⟩
      rw [ite_eq_right hnot]
      by_cases hv12 : v₁ = v₂
      · subst hv12
        have hnev : v₁ ≠ ⟨valiantLitVar Φ k, valiantLitVar_lt Φ hk⟩ := fun h ↦ hv ⟨h, h⟩
        have hor : ¬ (Sum.inl (v₁, t₁) = litInNode Φ hk ∨ Sum.inl (v₁, t₂) = litOutNode Φ hk) := by
          rintro (h | h) <;> exact hnev (congrArg Prod.fst (Sum.inl.inj h))
        rw [ite_eq_right hor]
        simp only [baseMat, Matrix.of_apply, ↓reduceIte]
        have hne_val : v₁.val ≠ valiantLitVar Φ k := fun h ↦ hnev (Fin.ext h)
        congr 1
        · funext b i; rw [update_varStepWeight_true]; simp [hne_val]
        · funext b i; rw [update_varLoopWeight_true]; simp [hne_val]
      · split_ifs <;> simp [baseMat, hv12]
  · simp [litInNode, litOutNode, baseMat]
  · simp [litInNode, litOutNode, baseMat]
  · simp [litInNode, litOutNode, baseMat, clauseActive_true_eq]

private lemma partialMat_elim_step (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k < 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    [DecidableEq (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
        (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin (k + 1) × Fin 4))]
    [DecidableEq (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
        (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin k × Fin 4))] :
    (partialMat Φ (k + 1) (by omega) ch).permanent =
      2 * (partialMat Φ k (by omega) (Function.update ch ⟨k, hk⟩ false)).permanent +
      2 * (partialMat Φ k (by omega) (Function.update ch ⟨k, hk⟩ true)).permanent := by
  let B := (Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
    (Fin Φ.clauses.length × Fin 3)
  let M := (partialMat Φ (k + 1) (by omega) ch).reindex (splitXorEquiv B k) (splitXorEquiv B k)
  have hm : (partialMat Φ (k + 1) (by omega) ch).permanent = M.permanent :=
    (permanent_reindex (splitXorEquiv B k) _).symm
  rw [hm]
  let u₁ : B ⊕ (Fin k × Fin 4) := Sum.inl (litClauseNode Φ hk)
  let u₂ : B ⊕ (Fin k × Fin 4) := Sum.inl (litInNode Φ hk)
  let w₂ : B ⊕ (Fin k × Fin 4) := Sum.inl (litOutNode Φ hk)
  have h_elim := permanent_elimXorGadget M u₁ u₁ u₂ w₂
    (by ext r c; simp [M, Matrix.submatrix_apply, splitXorEquiv, partialMat])
    (by
      intro x j
      rcases x with b | ⟨ℓ, p⟩
      · simp [M, splitXorEquiv, partialMat, u₁, u₂]
      · simp [M, splitXorEquiv, partialMat, u₁, u₂,
          show (⟨ℓ.val, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ from
            fun h ↦ by have : ℓ.val = k := congrArg Fin.val h; omega])
    (by
      intro i y
      rcases y with b | ⟨ℓ, p⟩
      · simp [M, splitXorEquiv, partialMat, u₁, w₂]
      · simp [M, splitXorEquiv, partialMat, u₁, w₂,
          show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨ℓ.val, by omega⟩ from
            fun h ↦ by have : k = ℓ.val := congrArg Fin.val h; omega])
  have hM1 : (Matrix.of fun x y : B ⊕ (Fin k × Fin 4) ↦
        if x = u₁ ∧ y = u₁ then 1 else if x = u₁ ∨ y = u₁ then 0 else M (.inl x) (.inl y)) =
      partialMat Φ k (by omega) (Function.update ch ⟨k, hk⟩ false) := by
    ext x y
    rcases x with b₁ | ⟨ℓ₁, p₁⟩ <;> rcases y with b₂ | ⟨ℓ₂, p₂⟩
    · simpa [M, splitXorEquiv, partialMat, u₁] using baseMat_elim_false Φ k hk ch b₁ b₂
    · simp only [M, splitXorEquiv, partialMat, Matrix.of_apply, u₁]
      have hne : k ≠ ℓ₂.val := by omega
      have hc := (litNode_disjoint_of_ne Φ hk (show ℓ₂.val < 3 * Φ.clauses.length by omega)
        hne).2.2.2
      by_cases h1 : b₁ = litClauseNode Φ hk
      · subst h1
        have hni : litClauseNode Φ hk ≠ litInNode Φ (by omega : ℓ₂.val < 3 * Φ.clauses.length) :=
          by simp [litClauseNode, litInNode]
        simp [hc, hni]
      · simp [h1]
    · simp only [M, splitXorEquiv, partialMat, Matrix.of_apply, u₁]
      have hne : k ≠ ℓ₁.val := by omega
      have hc := (litNode_disjoint_of_ne Φ hk (show ℓ₁.val < 3 * Φ.clauses.length by omega)
        hne).2.2.2
      by_cases h2 : b₂ = litClauseNode Φ hk
      · subst h2
        have hno : litClauseNode Φ hk ≠ litOutNode Φ (by omega : ℓ₁.val < 3 * Φ.clauses.length) :=
          by simp [litClauseNode, litOutNode]
        simp [hc, hno]
      · simp [h2]
    · dsimp only [M, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, splitXorEquiv,
        Equiv.coe_fn_symm_mk, partialMat, Matrix.of_apply]
      simp [Fin.ext_iff]
  have hM2 : (Matrix.of fun x y : B ⊕ (Fin k × Fin 4) ↦
        if x = u₂ ∧ y = w₂ then 1 else if x = u₂ ∨ y = w₂ then 0 else M (.inl x) (.inl y)) =
      partialMat Φ k (by omega) (Function.update ch ⟨k, hk⟩ true) := by
    ext x y
    rcases x with b₁ | ⟨ℓ₁, p₁⟩ <;> rcases y with b₂ | ⟨ℓ₂, p₂⟩
    · simpa [M, splitXorEquiv, partialMat, u₂, w₂] using baseMat_elim_true Φ k hk ch b₁ b₂
    · simp only [M, splitXorEquiv, partialMat, Matrix.of_apply, u₂, w₂]
      have hne : k ≠ ℓ₂.val := by omega
      have hd := (litNode_disjoint_of_ne Φ hk (show ℓ₂.val < 3 * Φ.clauses.length by omega) hne).1
      by_cases h1 : b₁ = litInNode Φ hk
      · subst h1
        have hnc : litInNode Φ hk ≠ litClauseNode Φ (by omega : ℓ₂.val < 3 * Φ.clauses.length) :=
          by simp [litInNode, litClauseNode]
        simp [hd, hnc]
      · simp [h1]
    · simp only [M, splitXorEquiv, partialMat, Matrix.of_apply, u₂, w₂]
      have hne : k ≠ ℓ₁.val := by omega
      have hd := (litNode_disjoint_of_ne Φ hk (show ℓ₁.val < 3 * Φ.clauses.length by omega)
        hne).2.1
      by_cases h2 : b₂ = litOutNode Φ hk
      · subst h2
        have hnc : litOutNode Φ hk ≠ litClauseNode Φ (by omega : ℓ₁.val < 3 * Φ.clauses.length) :=
          by simp [litOutNode, litClauseNode]
        simp [hd, hnc]
      · simp [h2]
    · dsimp only [M, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, splitXorEquiv,
        Equiv.coe_fn_symm_mk, partialMat, Matrix.of_apply]
      simp [Fin.ext_iff]
  rw [h_elim, hM1, hM2]

/-! ### Section 2: Block Factorization and Exact `#3SAT` Permanent Scaling -/

private lemma partialMat_elim_all (Φ : ThreeSATInstance) (k : ℕ)
    (hk : k ≤ 3 * Φ.clauses.length) (ch : Fin (3 * Φ.clauses.length) → Bool)
    [dec : DecidableEq (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
        (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin k × Fin 4))] :
    (partialMat Φ k hk ch).permanent =
      (2 : ℤ) ^ k * ∑ tail : Fin k → Bool,
        (baseMat Φ 0 (fun ℓ ↦ if h : ℓ.val < k then tail ⟨ℓ.val, h⟩ else ch ℓ)).permanent := by
  revert hk ch dec
  induction k with
  | zero =>
    intro hk ch dec
    let e0 : (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
          (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin 0 × Fin 4)) ≃
        ((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
          (Fin Φ.clauses.length × Fin 3)) :=
      { toFun := fun x ↦ match x with | .inl b => b | .inr ⟨i, _⟩ => Fin.elim0 i
        invFun := Sum.inl
        left_inv := fun x ↦ match x with | .inl _ => rfl | .inr ⟨i, _⟩ => Fin.elim0 i
        right_inv := fun _ ↦ rfl }
    have hperm : (partialMat Φ 0 hk ch).permanent = (baseMat Φ 0 ch).permanent := by
      rw [← permanent_reindex e0 (partialMat Φ 0 hk ch)]
      congr 1
    rw [hperm, pow_zero, one_mul, Fintype.sum_unique]
    congr 2
  | succ k ih =>
    intro hk ch dec
    have : DecidableEq (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
        (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin k × Fin 4)) := Classical.decEq _
    rw [partialMat_elim_step Φ k hk ch, ih (by omega), ih (by omega)]
    let eBool : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun f ↦ (f ⟨k, Nat.lt_succ_self k⟩, fun i ↦ f ⟨i.val, by omega⟩)
        invFun := fun p i ↦ if h : i.val < k then p.2 ⟨i.val, h⟩ else p.1
        left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
          dsimp only
          by_cases h : i < k
          · rw [dite_eq_left h]
          · rw [dite_eq_right h, show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨i, hi⟩ from
              Fin.ext (show k = i by omega)]
        right_inv := fun ⟨b, t⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
    have h_bool : ∀ b : Bool,
        (∑ tail : Fin k → Bool,
          (baseMat Φ 0 (fun ℓ ↦ if h : ℓ.val < k + 1 then
            eBool.symm (b, tail) ⟨ℓ.val, h⟩ else ch ℓ)).permanent) =
        ∑ tail : Fin k → Bool, (baseMat Φ 0 (fun ℓ ↦ if h : ℓ.val < k then tail ⟨ℓ.val, h⟩
          else Function.update ch ⟨k, hk⟩ b ℓ)).permanent := fun b ↦ by
      refine Finset.sum_congr rfl fun tail _ ↦ ?_
      congr 2; funext ℓ
      simp only [eBool, Equiv.coe_fn_symm_mk, Function.update_apply]
      by_cases h1 : ℓ.val < k
      · have h2 : ℓ.val < k + 1 := by omega
        rw [dite_eq_left h2, dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1]
        by_cases h2 : ℓ.val < k + 1
        · have heq : ℓ = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [dite_eq_left h2, dite_eq_right h1, ite_eq_left heq]
        · have hne : ℓ ≠ ⟨k, hk⟩ := fun h ↦ h2 (by rw [h]; exact Nat.lt_succ_self k)
          rw [dite_eq_right h2, ite_eq_right hne]
    rw [← Equiv.sum_comp eBool.symm, Fintype.sum_prod_type, Fintype.sum_bool,
      h_bool true, h_bool false, pow_succ']
    ring

private lemma varBlock_permanent (Φ : ThreeSATInstance)
    (ch : Fin (3 * Φ.clauses.length) → Bool) (v : Fin Φ.numVars) :
    (valiantTrackMat (2 * (3 * Φ.clauses.length)) (varStepWeight Φ 0 ch v)
        (varLoopWeight Φ 0 ch v)).permanent =
      ∑ t : Bool, if ∀ ℓ : Fin (3 * Φ.clauses.length), valiantLitVar Φ ℓ.val = v.val →
          ch ℓ = (t != valiantLitPol Φ ℓ.val) then (1 : ℤ) else 0 := by
  rw [valiantTrackMat_permanent, Fintype.sum_bool]
  have hbranch : ∀ t : Bool,
      (∏ i : Fin (2 * (3 * Φ.clauses.length) + 1),
          if _ : i.val + 1 < 2 * (3 * Φ.clauses.length) + 1 then
            varStepWeight Φ 0 ch v t i else 1) *
        (∏ i : Fin (2 * (3 * Φ.clauses.length) + 1), varLoopWeight Φ 0 ch v (!t) i) =
      if ∀ ℓ : Fin (3 * Φ.clauses.length), valiantLitVar Φ ℓ.val = v.val →
          ch ℓ = (t != valiantLitPol Φ ℓ.val) then 1 else 0 := fun t ↦ by
    by_cases hall : ∀ ℓ : Fin (3 * Φ.clauses.length), valiantLitVar Φ ℓ.val = v.val →
        ch ℓ = (t != valiantLitPol Φ ℓ.val)
    · rw [ite_eq_left hall]
      have p1 : (∏ i : Fin (2 * (3 * Φ.clauses.length) + 1),
          if _ : i.val + 1 < 2 * (3 * Φ.clauses.length) + 1 then
            varStepWeight Φ 0 ch v t i else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        by_cases hlt : i.val + 1 < 2 * (3 * Φ.clauses.length) + 1
        · rw [dite_eq_left hlt]
          dsimp only [varStepWeight]
          by_cases h2 : i.val % 2 = 0 ∧ i.val + 1 < 2 * (3 * Φ.clauses.length) + 1
          · rw [dite_eq_left h2]
            by_cases hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != t
            · rw [ite_eq_left hvl]
              have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
              have hc := hall ⟨i.val / 2, hℓ⟩ hvl.1
              have hch : ch ⟨i.val / 2, hℓ⟩ = true := by
                rw [hc]
                have h2 := hvl.2
                revert h2
                cases t <;> cases valiantLitPol Φ (i.val / 2) <;> decide
              simp [hch]
            · rw [ite_eq_right hvl]
          · rw [dite_eq_right h2]
        · rw [dite_eq_right hlt]
      have p2 : (∏ i : Fin (2 * (3 * Φ.clauses.length) + 1),
          varLoopWeight Φ 0 ch v (!t) i) = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        dsimp only [varLoopWeight]
        by_cases h2 : i.val < 2 * (3 * Φ.clauses.length)
        · rw [dite_eq_left h2]
          by_cases hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != !t
          · rw [ite_eq_left hvl]
            have hℓ : i.val / 2 < 3 * Φ.clauses.length := by omega
            have hc := hall ⟨i.val / 2, hℓ⟩ hvl.1
            have hch : ch ⟨i.val / 2, hℓ⟩ = false := by
              rw [hc]
              have h2 := hvl.2
              revert h2
              cases t <;> cases valiantLitPol Φ (i.val / 2) <;> decide
            simp [hch]
          · rw [ite_eq_right hvl]
        · rw [dite_eq_right h2]
      rw [p1, p2, mul_one]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨⟨ℓ, hℓ⟩, hv, hc⟩
      by_cases hpol : valiantLitPol Φ ℓ = !t
      · let i₀ : Fin (2 * (3 * Φ.clauses.length) + 1) := ⟨2 * ℓ, by omega⟩
        have h0 : (if _ : i₀.val + 1 < 2 * (3 * Φ.clauses.length) + 1 then
              varStepWeight Φ 0 ch v t i₀ else 1) = 0 := by
          rw [dite_eq_left (by dsimp only [i₀]; omega)]
          dsimp only [varStepWeight, i₀]
          have h2 : (2 * ℓ) % 2 = 0 ∧ 2 * ℓ + 1 < 2 * (3 * Φ.clauses.length) + 1 := by omega
          have hdiv : (2 * ℓ) / 2 = ℓ := by omega
          have hvl : valiantLitVar Φ ((2 * ℓ) / 2) = v.val ∧
              valiantLitPol Φ ((2 * ℓ) / 2) != t := by
            rw [hdiv, hv, hpol]; cases t <;> simp
          rw [dite_eq_left h2, ite_eq_left hvl, ite_eq_right]
          rintro ⟨_, hch⟩
          have hfin : (⟨(2 * ℓ) / 2, by omega⟩ : Fin (3 * Φ.clauses.length)) = ⟨ℓ, hℓ⟩ :=
            Fin.ext hdiv
          rw [hfin] at hch
          cases ht : t <;> cases hp : valiantLitPol Φ ℓ <;> simp [ht, hp, hch] at hpol hc
        have p0 : (∏ i : Fin (2 * (3 * Φ.clauses.length) + 1),
            if _ : i.val + 1 < 2 * (3 * Φ.clauses.length) + 1 then
              varStepWeight Φ 0 ch v t i else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) h0
        rw [p0, zero_mul]
      · have hpol' : valiantLitPol Φ ℓ = t := by
          cases ht : t <;> cases hp : valiantLitPol Φ ℓ <;> simp [ht, hp] at hpol ⊢
        have h0 : varLoopWeight Φ 0 ch v (!t) ⟨2 * ℓ, by omega⟩ = 0 := by
          dsimp only [varLoopWeight]
          have h2 : 2 * ℓ < 2 * (3 * Φ.clauses.length) := by omega
          have hdiv : (2 * ℓ) / 2 = ℓ := by omega
          have hvl : valiantLitVar Φ ((2 * ℓ) / 2) = v.val ∧
              valiantLitPol Φ ((2 * ℓ) / 2) != !t := by
            rw [hdiv, hv, hpol']; cases t <;> simp
          rw [dite_eq_left h2, ite_eq_left hvl, ite_eq_right]
          rintro (hlt | hch)
          · omega
          · have hfin : (⟨(2 * ℓ) / 2, by omega⟩ : Fin (3 * Φ.clauses.length)) = ⟨ℓ, hℓ⟩ :=
              Fin.ext hdiv
            rw [hfin] at hch
            cases ht : t <;> cases hp : valiantLitPol Φ ℓ <;> simp [ht, hp, hch] at hpol' hc
        have p0 := Finset.prod_eq_zero
          (i := (⟨2 * ℓ, by omega⟩ : Fin (2 * (3 * Φ.clauses.length) + 1)))
          (Finset.mem_univ _) h0
        rw [p0, mul_zero]
  simpa only [Bool.not_true, Bool.not_false] using congrArg₂ (· + ·) (hbranch true) (hbranch false)

private lemma baseMat_zero_permanent (Φ : ThreeSATInstance)
    (ch : Fin (3 * Φ.clauses.length) → Bool) :
    (baseMat Φ 0 ch).permanent =
      (∏ v : Fin Φ.numVars, ∑ t : Bool, if ∀ ℓ : Fin (3 * Φ.clauses.length),
          valiantLitVar Φ ℓ.val = v.val → ch ℓ = (t != valiantLitPol Φ ℓ.val) then (1 : ℤ) else 0) *
      ∏ j : Fin Φ.clauses.length,
        if clauseActive 0 Φ.clauses.length ch j 0 &&
            clauseActive 0 Φ.clauses.length ch j 1 &&
            clauseActive 0 Φ.clauses.length ch j 2 then (0 : ℤ) else 1 := by
  classical
  rw [permanent_blockDiag (baseMat Φ 0 ch) (fun a b ↦ by rfl)]
  congr 1
  · have hvar : (baseMat Φ 0 ch).submatrix Sum.inl Sum.inl =
        Matrix.of fun p₁ p₂ : Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length)) ↦
          if p₁.1 = p₂.1 then
            valiantTrackMat (2 * (3 * Φ.clauses.length))
              (varStepWeight Φ 0 ch p₁.1) (varLoopWeight Φ 0 ch p₁.1) p₁.2 p₂.2
          else 0 := rfl
    rw [hvar, permanent_finBlockDiag _ fun i j _ _ hij ↦ by simp [hij]]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    trans (valiantTrackMat (2 * (3 * Φ.clauses.length))
      (varStepWeight Φ 0 ch v) (varLoopWeight Φ 0 ch v)).permanent
    · congr 1; ext x y; simp
    · exact varBlock_permanent Φ ch v
  · have hcl : (baseMat Φ 0 ch).submatrix Sum.inr Sum.inr =
        Matrix.of fun p₁ p₂ : Fin Φ.clauses.length × Fin 3 ↦
          if p₁.1 = p₂.1 then
            valiantClauseCollapsed ℤ
              (clauseActive 0 Φ.clauses.length ch p₁.1 0)
              (clauseActive 0 Φ.clauses.length ch p₁.1 1)
              (clauseActive 0 Φ.clauses.length ch p₁.1 2) p₁.2 p₂.2
          else 0 := rfl
    rw [hcl, permanent_finBlockDiag _ fun i j _ _ hij ↦ by simp [hij]]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    trans (valiantClauseCollapsed ℤ
      (clauseActive 0 Φ.clauses.length ch j 0)
      (clauseActive 0 Φ.clauses.length ch j 1)
      (clauseActive 0 Φ.clauses.length ch j 2)).permanent
    · congr 1; ext x y; simp
    · exact valiantClauseCollapsed_permanent _ _ _

private lemma mul_add_div_eq {q r d : ℕ} (hr : r < d) : (q * d + r) / d = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

private lemma mul_add_mod_eq {q r d : ℕ} (hr : r < d) : (q * d + r) % d = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private def varTrackOff (m : ℕ) : TrackVertex (2 * (3 * m)) → ℕ
  | .inl () => 0
  | .inr (.inl i) => 1 + i.val
  | .inr (.inr i) => 1 + (2 * (3 * m) + 1) + i.val

private lemma varTrackOff_inl (m : ℕ) : varTrackOff m (.inl ()) = 0 := rfl

private lemma varTrackOff_inr_inl (m : ℕ) (i : Fin (2 * (3 * m) + 1)) :
    varTrackOff m (.inr (.inl i)) = 1 + i.val := rfl

private lemma varTrackOff_inr_inr (m : ℕ) (i : Fin (2 * (3 * m) + 1)) :
    varTrackOff m (.inr (.inr i)) = 1 + (2 * (3 * m) + 1) + i.val := rfl

private lemma varTrackOff_lt (m : ℕ) (t : TrackVertex (2 * (3 * m))) :
    varTrackOff m t < 3 + 12 * m := by
  rcases t with ⟨⟩ | (i | i) <;> simp [varTrackOff] <;> omega

private lemma varTrackOff_eq_lit (m : ℕ) (t : TrackVertex (2 * (3 * m)))
    (pol : Bool) (idx : Fin (2 * (3 * m) + 1)) :
    varTrackOff m t = 1 + (if pol then 2 * (3 * m) + 1 else 0) + idx.val ↔
      t = trackVertex (!pol) idx := by
  rcases t with ⟨⟩ | (i | i) <;> cases pol <;>
    simp [varTrackOff, trackVertex_true, trackVertex_false, Fin.ext_iff] <;> omega

private def fullToNat (n m : ℕ) :
    (((Fin n × TrackVertex (2 * (3 * m))) ⊕ (Fin m × Fin 3)) ⊕ (Fin (3 * m) × Fin 4)) →
      Fin (n * (3 + 12 * m) + 15 * m)
  | .inl (.inl (v, t)) =>
      ⟨v.val * (3 + 12 * m) + varTrackOff m t,
        by have := varTrackOff_lt m t; nlinarith [v.isLt]⟩
  | .inl (.inr (j, r)) =>
      ⟨n * (3 + 12 * m) + (j.val * 3 + r.val), by nlinarith [j.isLt, r.isLt]⟩
  | .inr (ℓ, p) =>
      ⟨n * (3 + 12 * m) + 3 * m + (ℓ.val * 4 + p.val), by nlinarith [ℓ.isLt, p.isLt]⟩

private lemma fullToNat_var_div (n m : ℕ) (v : Fin n) (t : TrackVertex (2 * (3 * m))) :
    (fullToNat n m (.inl (.inl (v, t)))).val / (3 + 12 * m) = v.val :=
  mul_add_div_eq (varTrackOff_lt m t)

private lemma fullToNat_var_mod (n m : ℕ) (v : Fin n) (t : TrackVertex (2 * (3 * m))) :
    (fullToNat n m (.inl (.inl (v, t)))).val % (3 + 12 * m) = varTrackOff m t :=
  mul_add_mod_eq (varTrackOff_lt m t)

private lemma fullToNat_var_lt (n m : ℕ) (v : Fin n) (t : TrackVertex (2 * (3 * m))) :
    (fullToNat n m (.inl (.inl (v, t)))).val < n * (3 + 12 * m) := by
  have := varTrackOff_lt m t; dsimp only [fullToNat]; nlinarith [v.isLt]

private lemma fullToNat_clause_range (n m : ℕ) (j : Fin m) (r : Fin 3) :
    n * (3 + 12 * m) ≤ (fullToNat n m (.inl (.inr (j, r)))).val ∧
      (fullToNat n m (.inl (.inr (j, r)))).val < n * (3 + 12 * m) + 3 * m := by
  dsimp only [fullToNat]; constructor <;> nlinarith [j.isLt, r.isLt]

private lemma fullToNat_xor_ge (n m : ℕ) (ℓ : Fin (3 * m)) (p : Fin 4) :
    n * (3 + 12 * m) + 3 * m ≤ (fullToNat n m (.inr (ℓ, p))).val := by
  dsimp only [fullToNat]; omega

private def natToFull (n m : ℕ) (x : Fin (n * (3 + 12 * m) + 15 * m)) :
    ((Fin n × TrackVertex (2 * (3 * m))) ⊕ (Fin m × Fin 3)) ⊕ (Fin (3 * m) × Fin 4) :=
  if hx : x.val < n * (3 + 12 * m) then
    let v : Fin n := ⟨x.val / (3 + 12 * m), Nat.div_lt_of_lt_mul (Nat.mul_comm n (3 + 12 * m) ▸ hx)⟩
    let o := x.val % (3 + 12 * m)
    if _ : o = 0 then .inl (.inl (v, .inl ()))
    else if _ : o < 1 + (2 * (3 * m) + 1) then .inl (.inl (v, .inr (.inl ⟨o - 1, by omega⟩)))
    else .inl (.inl (v, .inr (.inr ⟨o - (1 + (2 * (3 * m) + 1)),
      by have := Nat.mod_lt x.val (by omega : 0 < 3 + 12 * m); omega⟩)))
  else if _ : x.val < n * (3 + 12 * m) + 3 * m then
    let d := x.val - n * (3 + 12 * m)
    .inl (.inr (⟨d / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨d % 3, Nat.mod_lt _ (by omega)⟩))
  else
    let d := x.val - (n * (3 + 12 * m) + 3 * m)
    .inr (⟨d / 4, Nat.div_lt_of_lt_mul (by have := x.isLt; omega)⟩,
      ⟨d % 4, Nat.mod_lt _ (by omega)⟩)

private def fullEquiv (n m : ℕ) :
    (((Fin n × TrackVertex (2 * (3 * m))) ⊕ (Fin m × Fin 3)) ⊕ (Fin (3 * m) × Fin 4)) ≃
      Fin (n * (3 + 12 * m) + 15 * m) where
  toFun := fullToNat n m
  invFun := natToFull n m
  left_inv x := by
    rcases x with (⟨v, ⟨⟩ | (i | i)⟩ | ⟨j, r⟩) | ⟨ℓ, p⟩
    · dsimp only [natToFull]
      rw [dite_eq_left (fullToNat_var_lt n m v (.inl ()))]
      simp only [fullToNat_var_div, fullToNat_var_mod]
      rfl
    · dsimp only [natToFull]
      rw [dite_eq_left (fullToNat_var_lt n m v (.inr (.inl i)))]
      simp only [fullToNat_var_div, fullToNat_var_mod, varTrackOff_inr_inl]
      have hi := i.isLt
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      simp
    · dsimp only [natToFull]
      rw [dite_eq_left (fullToNat_var_lt n m v (.inr (.inr i)))]
      simp only [fullToNat_var_div, fullToNat_var_mod, varTrackOff_inr_inr]
      have hi := i.isLt
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp
    · have hcr := fullToNat_clause_range n m j r
      dsimp only [natToFull]
      rw [dite_eq_right (by omega), dite_eq_left hcr.2]
      have hd : (fullToNat n m (.inl (.inr (j, r)))).val - n * (3 + 12 * m) =
          j.val * 3 + r.val := by
        dsimp only [fullToNat]; omega
      refine congrArg Sum.inl (congrArg Sum.inr (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
      · simp [hd, mul_add_div_eq r.isLt]
      · simp [hd, mul_add_mod_eq r.isLt]
    · have hxg := fullToNat_xor_ge n m ℓ p
      dsimp only [natToFull]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hd : (fullToNat n m (.inr (ℓ, p))).val - (n * (3 + 12 * m) + 3 * m) =
          ℓ.val * 4 + p.val := by
        dsimp only [fullToNat]; omega
      refine congrArg Sum.inr (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · simp [hd, mul_add_div_eq p.isLt]
      · simp [hd, mul_add_mod_eq p.isLt]
  right_inv x := by
    ext
    dsimp only [natToFull, fullToNat]
    by_cases h1 : x.val < n * (3 + 12 * m)
    · rw [dite_eq_left h1]
      have hdm := Nat.div_add_mod' x.val (3 + 12 * m)
      by_cases h2 : x.val % (3 + 12 * m) = 0
      · rw [dite_eq_left h2]; dsimp only [varTrackOff]; omega
      · rw [dite_eq_right h2]
        by_cases h3 : x.val % (3 + 12 * m) < 1 + (2 * (3 * m) + 1)
        · rw [dite_eq_left h3]; dsimp only [varTrackOff]; omega
        · rw [dite_eq_right h3]; dsimp only [varTrackOff]; omega
    · rw [dite_eq_right h1]
      by_cases h2 : x.val < n * (3 + 12 * m) + 3 * m
      · rw [dite_eq_left h2]
        have hdm := Nat.div_add_mod (x.val - n * (3 + 12 * m)) 3
        dsimp only; omega
      · rw [dite_eq_right h2]
        have hdm := Nat.div_add_mod (x.val - (n * (3 + 12 * m) + 3 * m)) 4
        dsimp only; omega

private lemma varLoopWeight_top_eq_one (Φ : ThreeSATInstance)
    (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) :
    varLoopWeight Φ (3 * Φ.clauses.length) ch v b i = 1 := by
  dsimp only [varLoopWeight]
  split_ifs with h2 hvl hlt <;> first | rfl | omega

private lemma varStepWeight_top_eq (Φ : ThreeSATInstance)
    (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v : Fin Φ.numVars) (b : Bool) (i : Fin (2 * (3 * Φ.clauses.length) + 1)) :
    varStepWeight Φ (3 * Φ.clauses.length) ch v b i =
      if !(decide (i.val + 1 < 2 * (3 * Φ.clauses.length) + 1) &&
          decide (i.val % 2 = 0) && decide (valiantLitVar Φ (i.val / 2) = v.val) &&
          (valiantLitPol Φ (i.val / 2) != b)) then 1 else 0 := by
  dsimp only [varStepWeight]
  by_cases h2 : i.val % 2 = 0 ∧ i.val + 1 < 2 * (3 * Φ.clauses.length) + 1
  · rw [dite_eq_left h2]
    by_cases hvl : valiantLitVar Φ (i.val / 2) = v.val ∧ valiantLitPol Φ (i.val / 2) != b
    · rw [ite_eq_left hvl, ite_eq_right (fun h ↦ by omega)]
      simp [h2.1, h2.2, hvl.1, hvl.2]
    · rw [ite_eq_right hvl]
      have hcond : (decide (i.val + 1 < 2 * (3 * Φ.clauses.length) + 1) && decide (i.val % 2 = 0) &&
          decide (valiantLitVar Φ (i.val / 2) = v.val) &&
          (valiantLitPol Φ (i.val / 2) != b)) = false := by
        cases hb1 : valiantLitPol Φ (i.val / 2) != b <;>
          by_cases hlv : valiantLitVar Φ (i.val / 2) = v.val <;> simp_all
      simp only [hcond]
      simp
  · rw [dite_eq_right h2]
    by_cases hlt : i.val + 1 < 2 * (3 * Φ.clauses.length) + 1
    · have hm : i.val % 2 ≠ 0 := fun h ↦ h2 ⟨h, hlt⟩
      simp [hm]
    · simp [hlt]

private lemma valiantSignedPos_var_var (Φ : ThreeSATInstance)
    (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v₁ v₂ : Fin Φ.numVars) (t₁ t₂ : TrackVertex (2 * (3 * Φ.clauses.length))) :
    valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₁, t₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₂, t₂)))).val =
      decide (baseMat Φ (3 * Φ.clauses.length) ch (.inl (v₁, t₁)) (.inl (v₂, t₂)) = 1) := by
  have h1 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₁ t₁
  have h2 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₂ t₂
  rw [valiantSignedPos_def]
  dsimp only
  rw [ite_eq_right (by
      have := (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₁, t₁)))).isLt
      have := (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₂, t₂)))).isLt
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
        not_or, not_le]
      constructor <;> omega),
    ite_eq_left h1, ite_eq_left h2,
    fullToNat_var_div, fullToNat_var_mod, fullToNat_var_div, fullToNat_var_mod]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [decide_true, Bool.true_and, baseMat, Matrix.of_apply, ↓reduceIte,
      valiantTrackMat_apply, varLoopWeight_top_eq_one]
    have hstep := fun b i ↦ varStepWeight_top_eq Φ ch v₁ b i
    rcases t₁ with ⟨⟩ | (i₁ | i₁) <;> rcases t₂ with ⟨⟩ | (i₂ | i₂)
    · rw [varTrackOff_inl]; simp
    · rw [varTrackOff_inl, varTrackOff_inr_inl]
      have hi2 := i₂.isLt
      by_cases h : i₂.val = 0 <;> simp [h]; omega
    · rw [varTrackOff_inl, varTrackOff_inr_inr]
      have hi2 := i₂.isLt
      by_cases h : i₂.val = 0 <;> simp [h]; omega
    · rw [varTrackOff_inr_inl, varTrackOff_inl]
      have hi1 := i₁.isLt
      rw [ite_eq_right (by omega)]
      simp only [show 1 + i₁.val < 1 + (2 * (3 * Φ.clauses.length) + 1) by omega, decide_true,
        show 1 + i₁.val - 1 = i₁.val by omega]
      by_cases h : i₁.val + 1 = 2 * (3 * Φ.clauses.length) + 1
      · simp [h]
      · have hlt : i₁.val + 1 < 2 * (3 * Φ.clauses.length) + 1 := by omega
        have hne0 : 0 ≠ 1 + i₁.val := by omega
        have hne1 : i₁.val ≠ 2 * (3 * Φ.clauses.length) := by omega
        simp [hlt, hne0, hne1]
    · rw [varTrackOff_inr_inl, varTrackOff_inr_inl]
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      rw [ite_eq_right (by omega)]
      simp only [show 1 + i₁.val < 1 + (2 * (3 * Φ.clauses.length) + 1) by omega, decide_true,
        show 1 + i₁.val - 1 = i₁.val by omega, Fin.ext_iff]
      by_cases hieq : i₁.val = i₂.val
      · simp [hieq]
      · have hne : 1 + i₂.val ≠ 1 + i₁.val := by omega
        simp only [hieq, ↓reduceIte, hne, decide_false, Bool.false_or]
        by_cases hL : i₁.val + 1 < 2 * (3 * Φ.clauses.length) + 1
        · rw [ite_eq_left hL]
          by_cases hsucc : i₁.val + 1 = i₂.val
          · rw [ite_eq_left hsucc, hstep]
            simp only [show 1 + i₂.val = 1 + i₁.val + 1 by omega, hL, decide_true, Bool.true_and]
            cases hbm : decide (i₁.val % 2 = 0) && decide (valiantLitVar Φ (i₁.val / 2) = v₁.val) &&
                (valiantLitPol Φ (i₁.val / 2) != true) <;> simp
          · rw [ite_eq_right hsucc]
            simp [show 1 + i₂.val ≠ 1 + i₁.val + 1 by omega]
        · rw [ite_eq_right hL]
          simp [show i₁.val + 1 ≠ i₂.val by omega]
    · rw [varTrackOff_inr_inl, varTrackOff_inr_inr]
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      rw [ite_eq_right (by omega)]
      simp only [show 1 + i₁.val < 1 + (2 * (3 * Φ.clauses.length) + 1) by omega, decide_true,
        show 1 + i₁.val - 1 = i₁.val by omega]
      by_cases hL : i₁.val + 1 < 2 * (3 * Φ.clauses.length) + 1 <;> simp [hL] <;> omega
    · rw [varTrackOff_inr_inr, varTrackOff_inl]
      have hi1 := i₁.isLt
      rw [ite_eq_right (by omega)]
      simp only [show ¬ (1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val <
            1 + (2 * (3 * Φ.clauses.length) + 1)) by omega, decide_false,
        show 1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val -
          (1 + (2 * (3 * Φ.clauses.length) + 1)) = i₁.val by omega]
      by_cases h : i₁.val + 1 = 2 * (3 * Φ.clauses.length) + 1
      · simp [h]
      · have hlt : i₁.val + 1 < 2 * (3 * Φ.clauses.length) + 1 := by omega
        have hne0 : 0 ≠ 1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val := by omega
        have hne1 : i₁.val ≠ 2 * (3 * Φ.clauses.length) := by omega
        simp [hlt, hne0, hne1]
    · rw [varTrackOff_inr_inr, varTrackOff_inr_inl]
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      rw [ite_eq_right (by omega)]
      simp only [show ¬ (1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val <
            1 + (2 * (3 * Φ.clauses.length) + 1)) by omega, decide_false,
        show 1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val -
          (1 + (2 * (3 * Φ.clauses.length) + 1)) = i₁.val by omega]
      by_cases hL : i₁.val + 1 < 2 * (3 * Φ.clauses.length) + 1 <;> simp [hL] <;> omega
    · rw [varTrackOff_inr_inr, varTrackOff_inr_inr]
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      rw [ite_eq_right (by omega)]
      simp only [show ¬ (1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val <
            1 + (2 * (3 * Φ.clauses.length) + 1)) by omega, decide_false,
        show 1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val -
          (1 + (2 * (3 * Φ.clauses.length) + 1)) = i₁.val by omega, Fin.ext_iff]
      by_cases hieq : i₁.val = i₂.val
      · simp [hieq]
      · have hne : 1 + (2 * (3 * Φ.clauses.length) + 1) + i₂.val ≠
            1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val := by omega
        simp only [hieq, ↓reduceIte, hne, decide_false, Bool.false_or]
        by_cases hL : i₁.val + 1 < 2 * (3 * Φ.clauses.length) + 1
        · rw [ite_eq_left hL]
          by_cases hsucc : i₁.val + 1 = i₂.val
          · rw [ite_eq_left hsucc, hstep]
            simp only [show 1 + (2 * (3 * Φ.clauses.length) + 1) + i₂.val =
                1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val + 1 by omega,
              hL, decide_true, Bool.true_and]
            cases hbm : decide (i₁.val % 2 = 0) && decide (valiantLitVar Φ (i₁.val / 2) = v₁.val) &&
                (valiantLitPol Φ (i₁.val / 2) != false) <;> simp
          · rw [ite_eq_right hsucc]
            simp [show 1 + (2 * (3 * Φ.clauses.length) + 1) + i₂.val ≠
              1 + (2 * (3 * Φ.clauses.length) + 1) + i₁.val + 1 by omega]
        · rw [ite_eq_right hL]
          simp [show i₁.val + 1 ≠ i₂.val by omega]
  · have hvn : v₁.val ≠ v₂.val := Fin.val_ne_of_ne hv
    simp [hv, hvn, baseMat]

private lemma baseMat_var_entry_01 (Φ : ThreeSATInstance)
    (ch : Fin (3 * Φ.clauses.length) → Bool)
    (v₁ v₂ : Fin Φ.numVars) (t₁ t₂ : TrackVertex (2 * (3 * Φ.clauses.length))) :
    baseMat Φ (3 * Φ.clauses.length) ch (.inl (v₁, t₁)) (.inl (v₂, t₂)) = 1 ∨
      baseMat Φ (3 * Φ.clauses.length) ch (.inl (v₁, t₁)) (.inl (v₂, t₂)) = 0 := by
  simp only [baseMat, Matrix.of_apply]
  by_cases hv : v₁ = v₂
  · rw [ite_eq_left hv]
    have hstep : ∀ b i, varStepWeight Φ (3 * Φ.clauses.length) ch v₁ b i = 1 ∨
        varStepWeight Φ (3 * Φ.clauses.length) ch v₁ b i = 0 := fun b i ↦ by
      rw [varStepWeight_top_eq]; split_ifs <;> simp
    rcases t₁ with ⟨⟩ | (i₁ | i₁) <;> rcases t₂ with ⟨⟩ | (i₂ | i₂) <;>
      simp only [valiantTrackMat_apply, varLoopWeight_top_eq_one] <;>
      try (solve | simp | split_ifs <;> simp)
    · split_ifs
      · left; rfl
      · exact hstep true i₁
      · right; rfl
    · split_ifs
      · left; rfl
      · exact hstep false i₁
      · right; rfl
  · rw [ite_eq_right hv]; right; rfl

private lemma partialMat_top_reindex (Φ : ThreeSATInstance)
    (ch : Fin (3 * Φ.clauses.length) → Bool) :
    (valiantSignedMat Φ).reindex (fullEquiv Φ.numVars Φ.clauses.length).symm
        (fullEquiv Φ.numVars Φ.clauses.length).symm =
      partialMat Φ (3 * Φ.clauses.length) (le_refl _) ch := by
  ext x y
  dsimp only [Matrix.reindex_apply, Equiv.symm_symm, fullEquiv]
  change valiantSignedMat Φ
      ⟨(fullToNat Φ.numVars Φ.clauses.length x).val,
        by rw [valiantSignedDim_def]; exact (fullToNat Φ.numVars Φ.clauses.length x).isLt⟩
      ⟨(fullToNat Φ.numVars Φ.clauses.length y).val,
        by rw [valiantSignedDim_def]; exact (fullToNat Φ.numVars Φ.clauses.length y).isLt⟩ =
    partialMat Φ (3 * Φ.clauses.length) (le_refl _) ch x y
  rw [valiantSignedMat_apply]
  have hf_lt : ∀ z, (fullToNat Φ.numVars Φ.clauses.length z).val <
      Φ.numVars * (3 + 12 * Φ.clauses.length) +
        3 * Φ.clauses.length + 12 * Φ.clauses.length := fun z ↦ by
    have := (fullToNat Φ.numVars Φ.clauses.length z).isLt; omega
  have hnotoob : ∀ z₁ z₂,
      ¬ ((!(decide ((fullToNat Φ.numVars Φ.clauses.length z₁).val <
          Φ.numVars * (3 + 12 * Φ.clauses.length) +
            3 * Φ.clauses.length + 12 * Φ.clauses.length) &&
          decide ((fullToNat Φ.numVars Φ.clauses.length z₂).val <
          Φ.numVars * (3 + 12 * Φ.clauses.length) +
            3 * Φ.clauses.length + 12 * Φ.clauses.length))) = true) := fun z₁ z₂ h ↦ by
    have h1 := hf_lt z₁; have h2 := hf_lt z₂
    simp [h1, h2] at h
  rcases x with (⟨v₁, t₁⟩ | ⟨j₁, r₁⟩) | ⟨ℓ₁, p₁⟩ <;>
    rcases y with (⟨v₂, t₂⟩ | ⟨j₂, r₂⟩) | ⟨ℓ₂, p₂⟩
  · have h1 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₁ t₁
    have h2 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₂ t₂
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₁, t₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₂, t₂)))).val = false := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    rw [hneg, valiantSignedPos_var_var Φ ch v₁ v₂ t₁ t₂]
    simp only [partialMat, Matrix.of_apply]
    rcases baseMat_var_entry_01 Φ ch v₁ v₂ t₁ t₂ with h | h <;> simp [h]
  · have h1 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₁ t₁
    have h2 := fullToNat_clause_range Φ.numVars Φ.clauses.length j₂ r₂
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₁, t₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val = false := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_left h1, ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₁, t₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val = false := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    rw [hpos, hneg]; rfl
  · have h1 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₁ t₁
    have h2 := fullToNat_xor_ge Φ.numVars Φ.clauses.length ℓ₂ p₂
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₁, t₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val = false := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    have hdc : (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val -
        (Φ.numVars * (3 + 12 * Φ.clauses.length) + 3 * Φ.clauses.length) =
        ℓ₂.val * 4 + p₂.val := by dsimp only [fullToNat]; omega
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₁, t₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val =
        decide (p₂.val = 2 ∧ v₁.val = valiantLitVar Φ ℓ₂.val ∧
          varTrackOff Φ.clauses.length t₁ =
            1 + (if valiantLitPol Φ ℓ₂.val then 2 * (3 * Φ.clauses.length) + 1 else 0) +
              2 * ℓ₂.val) := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h2,
        fullToNat_var_div, fullToNat_var_mod, hdc, mul_add_div_eq p₂.isLt, mul_add_mod_eq p₂.isLt]
      simp [Bool.and_assoc]
    rw [hpos, hneg]
    simp only [partialMat, Matrix.of_apply, litClauseNode, litInNode]
    by_cases hp : p₂ = 2
    · subst hp
      simp only [Fin.val_two, true_and, Sum.inl.injEq, Prod.mk.injEq, Sum.inl_ne_inr,
        false_and, false_or, decide_eq_true_eq]
      have hvt := varTrackOff_eq_lit Φ.clauses.length t₁ (valiantLitPol Φ ℓ₂.val)
        ⟨2 * ℓ₂.val, by omega⟩
      have heq : (v₁ = ⟨valiantLitVar Φ ℓ₂.val, valiantLitVar_lt Φ ℓ₂.isLt⟩ ∧
          t₁ = trackVertex (!valiantLitPol Φ ℓ₂.val) ⟨2 * ℓ₂.val, by omega⟩) ↔
          v₁.val = valiantLitVar Φ ℓ₂.val ∧
            t₁ = trackVertex (!valiantLitPol Φ ℓ₂.val) ⟨2 * ℓ₂.val, by omega⟩ := by
        simp [Fin.ext_iff]
      dsimp only at hvt; simp [hvt, heq]
    · have hp2 : p₂.val ≠ 2 := fun h ↦ hp (Fin.ext h)
      simp [hp, hp2]
  · have h1 := fullToNat_clause_range Φ.numVars Φ.clauses.length j₁ r₁
    have h2 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₂ t₂
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₂, t₂)))).val = false := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by omega), ite_eq_left h1.2,
        ite_eq_right (by simp; omega), ite_eq_right (by omega)]
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₂, t₂)))).val = false := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    rw [hpos, hneg]; rfl
  · have h1 := fullToNat_clause_range Φ.numVars Φ.clauses.length j₁ r₁
    have h2 := fullToNat_clause_range Φ.numVars Φ.clauses.length j₂ r₂
    have hdr : (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val -
        Φ.numVars * (3 + 12 * Φ.clauses.length) = j₁.val * 3 + r₁.val := by
      dsimp only [fullToNat]; omega
    have hdc : (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val -
        Φ.numVars * (3 + 12 * Φ.clauses.length) = j₂.val * 3 + r₂.val := by
      dsimp only [fullToNat]; omega
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val =
        (decide (j₁.val = j₂.val) &&
          ((decide (r₁.val = 0) && (decide (r₂.val = 0) || decide (r₂.val = 2))) ||
            (decide (r₁.val = 1) && (decide (r₂.val = 0) || decide (r₂.val = 1))) ||
            (decide (r₁.val = 2) && decide (r₂.val = 2)))) := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by omega), ite_eq_left h1.2,
        ite_eq_left (by simp [h2]), hdr, hdc, mul_add_div_eq r₁.isLt, mul_add_mod_eq r₁.isLt,
        mul_add_div_eq r₂.isLt, mul_add_mod_eq r₂.isLt]
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val =
        (decide (j₁.val = j₂.val) && decide (r₁.val = 2) && decide (r₂.val = 1)) := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_left (by simp [h1, h2]), hdr, hdc,
        mul_add_div_eq r₁.isLt, mul_add_mod_eq r₁.isLt,
        mul_add_div_eq r₂.isLt, mul_add_mod_eq r₂.isLt]
    rw [hpos, hneg]
    simp only [partialMat, baseMat, Matrix.of_apply]
    have hact : ∀ j r, clauseActive (3 * Φ.clauses.length) Φ.clauses.length ch j r = true :=
        fun j r ↦ by
      dsimp only [clauseActive]
      by_cases h : 3 * j.val + r.val < 3 * Φ.clauses.length
      · rw [dite_eq_left h]; simp [h]
      · rw [dite_eq_right h]
    simp only [hact, valiantClauseCollapsed_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [decide_true, Bool.true_and, ↓reduceIte]
      fin_cases r₁ <;> fin_cases r₂ <;> decide
    · have hjv : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hj
      simp [hj, hjv]
  · have h1 := fullToNat_clause_range Φ.numVars Φ.clauses.length j₁ r₁
    have h2 := fullToNat_xor_ge Φ.numVars Φ.clauses.length ℓ₂ p₂
    have hdr : (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val -
        Φ.numVars * (3 + 12 * Φ.clauses.length) = 3 * j₁.val + r₁.val := by
      dsimp only [fullToNat]; omega
    have hdc : (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val -
        (Φ.numVars * (3 + 12 * Φ.clauses.length) + 3 * Φ.clauses.length) =
        ℓ₂.val * 4 + p₂.val := by dsimp only [fullToNat]; omega
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val =
        (decide (p₂.val = 0) && decide (3 * j₁.val + r₁.val = ℓ₂.val)) := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by omega), ite_eq_left h1.2,
        ite_eq_right (by simp; omega), ite_eq_left h2, hdr, hdc,
        mul_add_div_eq p₂.isLt, mul_add_mod_eq p₂.isLt]
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₁, r₁)))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val = false := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    rw [hpos, hneg]
    simp only [partialMat, Matrix.of_apply, litClauseNode, litInNode]
    by_cases hp : p₂ = 0
    · subst hp
      have heq : j₁ = ⟨ℓ₂.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
          r₁ = ⟨ℓ₂.val % 3, Nat.mod_lt _ (by omega)⟩ ↔ 3 * j₁.val + r₁.val = ℓ₂.val := by
        simp only [Fin.ext_iff]
        have := Nat.div_add_mod ℓ₂.val 3
        constructor <;> intro h <;> omega
      simp [heq]
    · have hp0 : p₂.val ≠ 0 := Fin.val_ne_of_ne hp
      simp [hp, hp0]
  · have h1 := fullToNat_xor_ge Φ.numVars Φ.clauses.length ℓ₁ p₁
    have h2 := fullToNat_var_lt Φ.numVars Φ.clauses.length v₂ t₂
    have hdr : (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val -
        (Φ.numVars * (3 + 12 * Φ.clauses.length) + 3 * Φ.clauses.length) =
        ℓ₁.val * 4 + p₁.val := by dsimp only [fullToNat]; omega
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₂, t₂)))).val =
        decide (p₁.val = 3 ∧ v₂.val = valiantLitVar Φ ℓ₁.val ∧
          varTrackOff Φ.clauses.length t₂ =
            1 + (if valiantLitPol Φ ℓ₁.val then 2 * (3 * Φ.clauses.length) + 1 else 0) +
              (2 * ℓ₁.val + 1)) := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h2, fullToNat_var_div, fullToNat_var_mod, hdr,
        mul_add_div_eq p₁.isLt, mul_add_mod_eq p₁.isLt]
      simp [Bool.and_assoc]
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inl (v₂, t₂)))).val = false := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    rw [hpos, hneg]
    simp only [partialMat, Matrix.of_apply, litClauseNode, litOutNode]
    by_cases hp : p₁ = 3
    · subst hp
      have h3v : (3 : Fin 4).val = 3 := rfl
      have h31 : ¬ ((3 : Fin 4) = 1) := by decide
      simp only [h3v, h31, false_and, false_or, true_and, Sum.inl.injEq, Prod.mk.injEq,
        decide_eq_true_eq]
      have hvt := varTrackOff_eq_lit Φ.clauses.length t₂ (valiantLitPol Φ ℓ₁.val)
        ⟨2 * ℓ₁.val + 1, by omega⟩
      have heq : (v₂ = ⟨valiantLitVar Φ ℓ₁.val, valiantLitVar_lt Φ ℓ₁.isLt⟩ ∧
          t₂ = trackVertex (!valiantLitPol Φ ℓ₁.val) ⟨2 * ℓ₁.val + 1, by omega⟩) ↔
          v₂.val = valiantLitVar Φ ℓ₁.val ∧
            t₂ = trackVertex (!valiantLitPol Φ ℓ₁.val) ⟨2 * ℓ₁.val + 1, by omega⟩ := by
        simp [Fin.ext_iff]
      dsimp only at hvt; simp [hvt, heq]
    · have hp3 : p₁.val ≠ 3 := fun h ↦ hp (Fin.ext h)
      simp [hp, hp3]
  · have h1 := fullToNat_xor_ge Φ.numVars Φ.clauses.length ℓ₁ p₁
    have h2 := fullToNat_clause_range Φ.numVars Φ.clauses.length j₂ r₂
    have hdr : (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val -
        (Φ.numVars * (3 + 12 * Φ.clauses.length) + 3 * Φ.clauses.length) =
        ℓ₁.val * 4 + p₁.val := by dsimp only [fullToNat]; omega
    have hdc : (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val -
        Φ.numVars * (3 + 12 * Φ.clauses.length) = 3 * j₂.val + r₂.val := by
      dsimp only [fullToNat]; omega
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val =
        (decide (p₁.val = 1) && decide (3 * j₂.val + r₂.val = ℓ₁.val)) := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left h2.2, hdr, hdc,
        mul_add_div_eq p₁.isLt, mul_add_mod_eq p₁.isLt]
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inl (.inr (j₂, r₂)))).val = false := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    rw [hpos, hneg]
    simp only [partialMat, Matrix.of_apply, litClauseNode, litOutNode]
    by_cases hp : p₁ = 1
    · subst hp
      have heq : (j₂ = ⟨ℓ₁.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩ ∧
          r₂ = ⟨ℓ₁.val % 3, Nat.mod_lt _ (by omega)⟩) ↔ 3 * j₂.val + r₂.val = ℓ₁.val := by
        simp only [Fin.ext_iff]
        have := Nat.div_add_mod ℓ₁.val 3
        constructor <;> intro h <;> omega
      simp [heq]
    · have hp1 : p₁.val ≠ 1 := Fin.val_ne_of_ne hp
      simp [hp, hp1]
  · have h1 := fullToNat_xor_ge Φ.numVars Φ.clauses.length ℓ₁ p₁
    have h2 := fullToNat_xor_ge Φ.numVars Φ.clauses.length ℓ₂ p₂
    have hdr : (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val -
        (Φ.numVars * (3 + 12 * Φ.clauses.length) + 3 * Φ.clauses.length) =
        ℓ₁.val * 4 + p₁.val := by dsimp only [fullToNat]; omega
    have hdc : (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val -
        (Φ.numVars * (3 + 12 * Φ.clauses.length) + 3 * Φ.clauses.length) =
        ℓ₂.val * 4 + p₂.val := by dsimp only [fullToNat]; omega
    have hpos : valiantSignedPos Φ
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val =
        (decide (ℓ₁.val = ℓ₂.val) &&
          ((decide (p₁.val = 0) && decide (p₂.val = 0)) ||
            (decide (p₁.val = 2) && decide (p₂.val = 2)) ||
            (decide (p₂.val = 1) && decide (p₁.val ≠ 3)) ||
            (decide (p₂.val = 3) && decide (p₁.val ≠ 0)))) := by
      rw [valiantSignedPos_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), hdr, hdc,
        mul_add_div_eq p₁.isLt, mul_add_mod_eq p₁.isLt,
        mul_add_div_eq p₂.isLt, mul_add_mod_eq p₂.isLt]
    have hneg : valiantSignedNeg Φ.numVars Φ.clauses.length
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₁, p₁))).val
        (fullToNat Φ.numVars Φ.clauses.length (.inr (ℓ₂, p₂))).val =
        (decide (ℓ₁.val = ℓ₂.val) &&
          ((decide (p₁.val = 0) && decide (p₂.val = 3)) ||
            (decide (p₁.val = 3) && decide (p₂.val = 1)))) := by
      rw [valiantSignedNeg_def]; dsimp only
      rw [ite_eq_right (hnotoob _ _), ite_eq_right (by simp; omega), ite_eq_left (by simp [h1, h2]),
        hdr, hdc, mul_add_div_eq p₁.isLt, mul_add_mod_eq p₁.isLt,
        mul_add_div_eq p₂.isLt, mul_add_mod_eq p₂.isLt]
    rw [hpos, hneg]
    simp only [partialMat, Matrix.of_apply]
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ
      simp only [decide_true, Bool.true_and, ↓reduceIte]
      fin_cases p₁ <;> fin_cases p₂ <;> decide
    · have hℓv : ℓ₁.val ≠ ℓ₂.val := Fin.val_ne_of_ne hℓ
      simp [hℓ, hℓv]

/-- Valiant's exact scaling identity: the integer permanent of `valiantSignedMat Φ` equals
`2 ^ (3 * Φ.clauses.length)` times the number of satisfying truth assignments of `Φ`. -/
theorem valiantSignedMat_permanent (Φ : ThreeSATInstance) :
    (valiantSignedMat Φ).permanent =
      (2 : ℤ) ^ (3 * Φ.clauses.length) *
        (Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ} : ℤ) := by
  have : DecidableEq (((Fin Φ.numVars × TrackVertex (2 * (3 * Φ.clauses.length))) ⊕
      (Fin Φ.clauses.length × Fin 3)) ⊕ (Fin (3 * Φ.clauses.length) × Fin 4)) :=
    Classical.decEq _
  let ch0 : Fin (3 * Φ.clauses.length) → Bool := fun _ ↦ false
  have hre : (valiantSignedMat Φ).permanent =
      ((valiantSignedMat Φ).reindex (fullEquiv Φ.numVars Φ.clauses.length).symm
        (fullEquiv Φ.numVars Φ.clauses.length).symm).permanent :=
    (permanent_reindex (fullEquiv Φ.numVars Φ.clauses.length).symm
      (valiantSignedMat Φ)).symm
  rw [hre, partialMat_top_reindex Φ ch0,
    partialMat_elim_all Φ (3 * Φ.clauses.length) (le_refl _) ch0]
  congr 1
  have hsum : (∑ ch : Fin (3 * Φ.clauses.length) → Bool,
      (baseMat Φ 0 (fun ℓ ↦ if h : ℓ.val < 3 * Φ.clauses.length then ch ⟨ℓ.val, h⟩
        else ch0 ℓ)).permanent) =
      ∑ ch : Fin (3 * Φ.clauses.length) → Bool,
        (∏ v : Fin Φ.numVars, ∑ t : Bool, if ∀ ℓ : Fin (3 * Φ.clauses.length),
            valiantLitVar Φ ℓ.val = v.val →
              ch ℓ = (t != valiantLitPol Φ ℓ.val) then (1 : ℤ) else 0) *
        ∏ j : Fin Φ.clauses.length,
          if clauseActive 0 Φ.clauses.length ch j 0 &&
              clauseActive 0 Φ.clauses.length ch j 1 &&
              clauseActive 0 Φ.clauses.length ch j 2 then (0 : ℤ) else 1 := by
    refine Finset.sum_congr rfl fun ch _ ↦ ?_
    have hcheq : (fun ℓ : Fin (3 * Φ.clauses.length) ↦
        if h : ℓ.val < 3 * Φ.clauses.length then ch ⟨ℓ.val, h⟩ else ch0 ℓ) = ch := by
      ext ℓ; simp [ℓ.isLt]
    rw [hcheq, baseMat_zero_permanent]
  rw [hsum]
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsat : ∀ τ : Fin Φ.numVars → Bool,
      (∑ ch : Fin (3 * Φ.clauses.length) → Bool,
        (∏ v : Fin Φ.numVars, if ∀ ℓ : Fin (3 * Φ.clauses.length),
            valiantLitVar Φ ℓ.val = v.val →
              ch ℓ = (τ v != valiantLitPol Φ ℓ.val) then (1 : ℤ) else 0) *
        ∏ j : Fin Φ.clauses.length,
          if clauseActive 0 Φ.clauses.length ch j 0 &&
              clauseActive 0 Φ.clauses.length ch j 1 &&
              clauseActive 0 Φ.clauses.length ch j 2 then (0 : ℤ) else 1) =
      if ∀ c ∈ Φ.clauses, c.Satisfies τ then (1 : ℤ) else 0 := fun τ ↦ by
    let chτ : Fin (3 * Φ.clauses.length) → Bool := fun ℓ ↦
      τ ⟨valiantLitVar Φ ℓ.val, valiantLitVar_lt Φ ℓ.isLt⟩ != valiantLitPol Φ ℓ.val
    rw [Finset.sum_eq_single chτ (fun ch _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · have hp1 : (∏ v : Fin Φ.numVars, if ∀ ℓ : Fin (3 * Φ.clauses.length),
          valiantLitVar Φ ℓ.val = v.val →
            chτ ℓ = (τ v != valiantLitPol Φ ℓ.val) then (1 : ℤ) else 0) = 1 :=
        Finset.prod_eq_one fun v _ ↦ ite_eq_left fun ℓ hlv ↦ by
          dsimp only [chτ]; congr 2; exact Fin.ext hlv
      have hp2 : (∏ j : Fin Φ.clauses.length,
          if clauseActive 0 Φ.clauses.length chτ j 0 &&
              clauseActive 0 Φ.clauses.length chτ j 1 &&
              clauseActive 0 Φ.clauses.length chτ j 2 then (0 : ℤ) else 1) =
          if ∀ c ∈ Φ.clauses, c.Satisfies τ then (1 : ℤ) else 0 := by
        have hcl_eq : ∀ j : Fin Φ.clauses.length,
            (if clauseActive 0 Φ.clauses.length chτ j 0 &&
                clauseActive 0 Φ.clauses.length chτ j 1 &&
                clauseActive 0 Φ.clauses.length chτ j 2 then (0 : ℤ) else 1) =
            if (Φ.clauses[j]'j.isLt).Satisfies τ then 1 else 0 := fun j ↦ by
          have hlit_act (r : Fin 3) :
              clauseActive 0 Φ.clauses.length chτ j r =
                !(decide (τ ⟨valiantLitVar Φ (3 * j.val + r.val), valiantLitVar_lt Φ (by omega)⟩ =
                  valiantLitPol Φ (3 * j.val + r.val))) := by
            dsimp only [clauseActive, chτ]
            rw [dite_eq_left (by omega)]
            simp only [Nat.not_lt_zero, decide_false, Bool.false_or]
            cases τ ⟨valiantLitVar Φ (3 * j.val + r.val), valiantLitVar_lt Φ (by omega)⟩ <;>
              cases valiantLitPol Φ (3 * j.val + r.val) <;> decide
          let cl := Φ.clauses[j]'j.isLt
          have h0 : clauseActive 0 Φ.clauses.length chτ j 0 = !(decide (τ cl.1.1 = cl.1.2)) := by
            have hv : valiantLitVar Φ (3 * j.val + (0 : Fin 3).val) = cl.1.1.val := by
              rw [valiantLitVar_def]
              simp [cl, show (3 * j.val) / 3 = j.val by omega, show (3 * j.val) % 3 = 0 by omega]
            have hp : valiantLitPol Φ (3 * j.val + (0 : Fin 3).val) = cl.1.2 := by
              rw [valiantLitPol_def]
              simp [cl, show (3 * j.val) / 3 = j.val by omega, show (3 * j.val) % 3 = 0 by omega]
            rw [hlit_act 0, show (⟨valiantLitVar Φ (3 * j.val + (0 : Fin 3).val),
              valiantLitVar_lt Φ (by omega)⟩ : Fin Φ.numVars) = cl.1.1 from Fin.ext hv, hp]
          have h1 : clauseActive 0 Φ.clauses.length chτ j 1 =
              !(decide (τ cl.2.1.1 = cl.2.1.2)) := by
            have hv : valiantLitVar Φ (3 * j.val + (1 : Fin 3).val) = cl.2.1.1.val := by
              rw [valiantLitVar_def]
              simp [cl, show (3 * j.val + 1) / 3 = j.val by omega,
                show (3 * j.val + 1) % 3 = 1 by omega]
            have hp : valiantLitPol Φ (3 * j.val + (1 : Fin 3).val) = cl.2.1.2 := by
              rw [valiantLitPol_def]
              simp [cl, show (3 * j.val + 1) / 3 = j.val by omega,
                show (3 * j.val + 1) % 3 = 1 by omega]
            rw [hlit_act 1, show (⟨valiantLitVar Φ (3 * j.val + (1 : Fin 3).val),
              valiantLitVar_lt Φ (by omega)⟩ : Fin Φ.numVars) = cl.2.1.1 from Fin.ext hv, hp]
          have h2 : clauseActive 0 Φ.clauses.length chτ j 2 =
              !(decide (τ cl.2.2.1 = cl.2.2.2)) := by
            have hv : valiantLitVar Φ (3 * j.val + (2 : Fin 3).val) = cl.2.2.1.val := by
              rw [valiantLitVar_def]
              simp [cl, show (3 * j.val + 2) / 3 = j.val by omega,
                show (3 * j.val + 2) % 3 = 2 by omega]
            have hp : valiantLitPol Φ (3 * j.val + (2 : Fin 3).val) = cl.2.2.2 := by
              rw [valiantLitPol_def]
              simp [cl, show (3 * j.val + 2) / 3 = j.val by omega,
                show (3 * j.val + 2) % 3 = 2 by omega]
            rw [hlit_act 2, show (⟨valiantLitVar Φ (3 * j.val + (2 : Fin 3).val),
              valiantLitVar_lt Φ (by omega)⟩ : Fin Φ.numVars) = cl.2.2.1 from Fin.ext hv, hp]
          change _ = if cl.Satisfies τ then 1 else 0
          rw [h0, h1, h2]
          by_cases h1' : τ cl.1.1 = cl.1.2 <;>
            by_cases h2' : τ cl.2.1.1 = cl.2.1.2 <;>
            by_cases h3' : τ cl.2.2.1 = cl.2.2.2 <;>
            simp [ThreeSATClause.satisfies_iff, h1', h2', h3']
        simp_rw [hcl_eq]
        by_cases hall : ∀ c ∈ Φ.clauses, c.Satisfies τ
        · rw [ite_eq_left hall]
          exact Finset.prod_eq_one fun j _ ↦ ite_eq_left (hall _ (List.getElem_mem j.isLt))
        · rw [ite_eq_right hall]
          push Not at hall
          rcases hall with ⟨c, hc, hns⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hj⟩) (ite_eq_right hns)
      rw [hp1, one_mul, hp2]
    · have hex : ∃ ℓ : Fin (3 * Φ.clauses.length), ch ℓ ≠ chτ ℓ := by
        by_contra hall; apply hne; ext ℓ; by_contra h'; exact hall ⟨ℓ, h'⟩
      obtain ⟨ℓ, hℓ⟩ := hex
      let v : Fin Φ.numVars := ⟨valiantLitVar Φ ℓ.val, valiantLitVar_lt Φ ℓ.isLt⟩
      have hv0 : (if ∀ ℓ' : Fin (3 * Φ.clauses.length),
          valiantLitVar Φ ℓ'.val = v.val →
            ch ℓ' = (τ v != valiantLitPol Φ ℓ'.val) then (1 : ℤ) else 0) = 0 := by
        rw [ite_eq_right]
        intro hall
        exact hℓ (hall ℓ rfl)
      rw [Finset.prod_eq_zero (Finset.mem_univ v) hv0, zero_mul]
  simp_rw [hsat, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp

end Computability
