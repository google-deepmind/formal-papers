module

public import PaperLib.ModelTheory.Decidability.PositiveExistential
public import PaperLib.NumberTheory.Diophantine.DPRM
public import PaperLib.NumberTheory.Diophantine.LinearDivSystem

import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-Existential Undecidability and Linear Divisibility Reductions

This module proves integral-domain disjunction elimination for positive-existential ring formulas
together with the Matiyasevich–Robinson–Davis–Putnam undecidability reductions for
`Language.ring.posExistTheory`, `Language.ring.completeTheory`, `Language.addDvd.posExistTheory`,
`Language.addDvd.completeTheory`, `FirstOrder.AddDvd.linearDivTheory`, and
`FirstOrder.AddDvd.LinearDivSystem.IsSolvable`, proved under standard Lean axioms:

1. **Integral-domain disjunction elimination**:
   `FirstOrder.Ring.exists_mvPolynomial_conj_of_empty_posExistDefinable` and
   `FirstOrder.AddDvd.ConjDefinable.of_ring_posExistDefinable`.
2. **DPRM reductions for positive-existential and complete theories**:
   `FirstOrder.Ring.not_computablePred_posExistTheory_ring`,
   `FirstOrder.Ring.isUndecidable_completeTheory_ring`,
   `FirstOrder.AddDvd.not_computablePred_posExistTheory_addDvd`,
   `FirstOrder.AddDvd.isUndecidable_completeTheory_addDvd`,
   `FirstOrder.AddDvd.not_computablePred_posExistTheory_addDvd_of_sq`, and
   `FirstOrder.AddDvd.isUndecidable_completeTheory_addDvd_of_sq`.
3. **Linear equation–divisibility undecidability reductions**:
   `FirstOrder.AddDvd.LinearDivSystem.not_computablePred_isSolvable`,
   `FirstOrder.AddDvd.LinearDivSystem.not_computablePred_isSolvable_of_sq`,
   `FirstOrder.AddDvd.LinearDivSystem.not_computablePred_isSolvable_of_conjDefinable`,
   `FirstOrder.AddDvd.not_computablePred_linearDivTheory`,
   `FirstOrder.AddDvd.not_computablePred_linearDivTheory_of_sq`, and
   `FirstOrder.AddDvd.not_computablePred_linearDivTheory_of_conjDefinable`.

## Main declarations

- `FirstOrder.Ring.exists_mvPolynomial_conj_of_empty_posExistDefinable`,
  `FirstOrder.AddDvd.ConjDefinable.of_ring_posExistDefinable`.
- `FirstOrder.Ring.not_computablePred_posExistTheory_ring`,
  `FirstOrder.Ring.isUndecidable_completeTheory_ring`,
  `FirstOrder.AddDvd.not_computablePred_posExistTheory_addDvd`,
  `FirstOrder.AddDvd.isUndecidable_completeTheory_addDvd`,
  `FirstOrder.AddDvd.not_computablePred_posExistTheory_addDvd_of_sq`,
  `FirstOrder.AddDvd.isUndecidable_completeTheory_addDvd_of_sq`.
- `FirstOrder.AddDvd.LinearDivSystem.not_computablePred_isSolvable`,
  `FirstOrder.AddDvd.LinearDivSystem.not_computablePred_isSolvable_of_sq`,
  `FirstOrder.AddDvd.LinearDivSystem.not_computablePred_isSolvable_of_conjDefinable`,
  `FirstOrder.AddDvd.not_computablePred_linearDivTheory`,
  `FirstOrder.AddDvd.not_computablePred_linearDivTheory_of_sq`,
  `FirstOrder.AddDvd.not_computablePred_linearDivTheory_of_conjDefinable`.

## References

* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

open FirstOrder FirstOrder.Language

/-! ### 1. Integral-Domain Disjunction Elimination -/

namespace FirstOrder.Ring

open Language Structure BoundedFormula

private lemma eval₂_ringTerm_eq {R σ : Type*} [_root_.CommRing R] [CompatibleRing R]
    (t : Language.ring.Term σ) :
    ∃ P : MvPolynomial σ ℤ, ∀ v : σ → R,
      t.realize v = MvPolynomial.eval₂ (Int.castRingHom R) v P := by
  induction t with
  | var s => exact ⟨MvPolynomial.X s, fun v ↦ by simp⟩
  | func f ts ih =>
    cases f with
    | zero =>
      exact ⟨0, fun v ↦ by
        have hr : (Term.func (L := Language.ring) ringFunc.zero ts).realize v = 0 :=
          CompatibleRing.funMap_zero _
        rw [hr]; simp⟩
    | one =>
      exact ⟨1, fun v ↦ by
        have hr : (Term.func (L := Language.ring) ringFunc.one ts).realize v = 1 :=
          CompatibleRing.funMap_one _
        rw [hr]; simp⟩
    | neg =>
      obtain ⟨P, hP⟩ := ih 0
      exact ⟨-P, fun v ↦ by
        have hr : (Term.func (L := Language.ring) ringFunc.neg ts).realize v =
            -((ts 0).realize v) := CompatibleRing.funMap_neg _
        rw [hr, hP v]; simp⟩
    | add =>
      obtain ⟨P₁, h₁⟩ := ih 0
      obtain ⟨P₂, h₂⟩ := ih 1
      exact ⟨P₁ + P₂, fun v ↦ by
        have hr : (Term.func (L := Language.ring) ringFunc.add ts).realize v =
            (ts 0).realize v + (ts 1).realize v := CompatibleRing.funMap_add _
        rw [hr, h₁ v, h₂ v]; simp⟩
    | mul =>
      obtain ⟨P₁, h₁⟩ := ih 0
      obtain ⟨P₂, h₂⟩ := ih 1
      exact ⟨P₁ * P₂, fun v ↦ by
        have hr : (Term.func (L := Language.ring) ringFunc.mul ts).realize v =
            (ts 0).realize v * (ts 1).realize v := CompatibleRing.funMap_mul _
        rw [hr, h₁ v, h₂ v]; simp⟩

private lemma eval₂_rename_sumMap {R α : Type*} [_root_.CommRing R] {k m₁ m₂ : ℕ}
    (f : Fin m₁ → Fin m₂) (v : α → R) (xs : Fin k → R) (w : Fin m₂ → R)
    (P : MvPolynomial (α ⊕ Fin k ⊕ Fin m₁) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim v (Sum.elim xs w))
      (MvPolynomial.rename (Sum.map id (Sum.map id f)) P) =
    MvPolynomial.eval₂ (Int.castRingHom R)
      (Sum.elim v (Sum.elim xs (fun j ↦ w (f j)))) P := by
  rw [MvPolynomial.eval₂_rename]
  congr 1; ext s; rcases s with a | (i | j) <;> rfl

private lemma exists_mvPolynomial_conj_of_posExistBounded {R α : Type*} [_root_.CommRing R]
    [IsDomain R] [CompatibleRing R] :
    ∀ {n : ℕ} {φ : Language.ring.BoundedFormula α n}, φ.IsPositiveExistential →
      ∃ (m : ℕ) (Ps : List (MvPolynomial (α ⊕ Fin n ⊕ Fin m) ℤ)),
        ∀ (v : α → R) (xs : Fin n → R),
          φ.Realize v xs ↔
            ∃ w : Fin m → R, ∀ P ∈ Ps,
              MvPolynomial.eval₂ (Int.castRingHom R)
                (Sum.elim v (Sum.elim xs w)) P = 0
  | n, φ, hφ => by
    induction hφ with
    | @bot k =>
      refine ⟨0, [1], fun v xs ↦ ?_⟩
      simp
    | @top k =>
      refine ⟨0, [], fun v xs ↦ ?_⟩
      simp
    | @of_isAtomic k ψ ha =>
      cases ha with
      | equal t₁ t₂ =>
        obtain ⟨P₁, h₁⟩ := eval₂_ringTerm_eq (R := R) t₁
        obtain ⟨P₂, h₂⟩ := eval₂_ringTerm_eq (R := R) t₂
        let inc : α ⊕ Fin k → α ⊕ Fin k ⊕ Fin 0 := Sum.elim Sum.inl (fun i ↦ Sum.inr (Sum.inl i))
        refine ⟨0, [MvPolynomial.rename inc (P₁ - P₂)], fun v xs ↦ ?_⟩
        simp only [BoundedFormula.realize_bdEqual, List.mem_singleton, forall_eq,
          MvPolynomial.eval₂_rename]
        have hcomp : ∀ w : Fin 0 → R,
            (Sum.elim v (Sum.elim xs w) ∘ inc) = Sum.elim v xs := by
          intro w; ext s; cases s <;> rfl
        constructor
        · intro h
          refine ⟨Fin.elim0, ?_⟩
          rw [hcomp, MvPolynomial.eval₂_sub, ← h₁, ← h₂, h, sub_self]
        · rintro ⟨w, hw⟩
          rw [hcomp, MvPolynomial.eval₂_sub, ← h₁, ← h₂, sub_eq_zero] at hw
          exact hw
      | rel r _ => exact r.elim
    | @inf k φ₁ φ₂ _ _ ih₁ ih₂ =>
      obtain ⟨m₁, Ps₁, h₁⟩ := ih₁
      obtain ⟨m₂, Ps₂, h₂⟩ := ih₂
      let inc₁ := Sum.map (id : α → α)
        (Sum.map (id : Fin k → Fin k) (Fin.castAdd m₂ : Fin m₁ → Fin (m₁ + m₂)))
      let inc₂ := Sum.map (id : α → α)
        (Sum.map (id : Fin k → Fin k) (Fin.natAdd m₁ : Fin m₂ → Fin (m₁ + m₂)))
      refine ⟨m₁ + m₂, Ps₁.map (MvPolynomial.rename inc₁) ++ Ps₂.map (MvPolynomial.rename inc₂),
        fun v xs ↦ ?_⟩
      rw [BoundedFormula.realize_inf, h₁ v xs, h₂ v xs]
      constructor
      · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
        refine ⟨Fin.append w₁ w₂, fun P hP ↦ ?_⟩
        rcases List.mem_append.mp hP with hP₁ | hP₂
        · obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP₁
          rw [eval₂_rename_sumMap]
          have hap : (fun j ↦ Fin.append w₁ w₂ (Fin.castAdd m₂ j)) = w₁ :=
            funext fun j ↦ Fin.append_left w₁ w₂ j
          rw [hap]; exact hw₁ P₀ hP₀
        · obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP₂
          rw [eval₂_rename_sumMap]
          have hap : (fun j ↦ Fin.append w₁ w₂ (Fin.natAdd m₁ j)) = w₂ :=
            funext fun j ↦ Fin.append_right w₁ w₂ j
          rw [hap]; exact hw₂ P₀ hP₀
      · rintro ⟨w, hw⟩
        refine ⟨⟨fun j ↦ w (Fin.castAdd m₂ j), fun P hP ↦ ?_⟩,
          ⟨fun j ↦ w (Fin.natAdd m₁ j), fun P hP ↦ ?_⟩⟩
        · rw [← eval₂_rename_sumMap (Fin.castAdd m₂) v xs w P]
          exact hw _ (List.mem_append_left _ (List.mem_map_of_mem hP))
        · rw [← eval₂_rename_sumMap (Fin.natAdd m₁) v xs w P]
          exact hw _ (List.mem_append_right _ (List.mem_map_of_mem hP))
    | @sup k φ₁ φ₂ _ _ ih₁ ih₂ =>
      obtain ⟨m₁, Ps₁, h₁⟩ := ih₁
      obtain ⟨m₂, Ps₂, h₂⟩ := ih₂
      let inc₁ := Sum.map (id : α → α)
        (Sum.map (id : Fin k → Fin k) (Fin.castAdd m₂ : Fin m₁ → Fin (m₁ + m₂)))
      let inc₂ := Sum.map (id : α → α)
        (Sum.map (id : Fin k → Fin k) (Fin.natAdd m₁ : Fin m₂ → Fin (m₁ + m₂)))
      let prods : List (MvPolynomial (α ⊕ Fin k ⊕ Fin (m₁ + m₂)) ℤ) :=
        Ps₁.flatMap fun P₁ ↦ Ps₂.map fun P₂ ↦
          MvPolynomial.rename inc₁ P₁ * MvPolynomial.rename inc₂ P₂
      refine ⟨m₁ + m₂, prods, fun v xs ↦ ?_⟩
      rw [BoundedFormula.realize_sup, h₁ v xs, h₂ v xs]
      constructor
      · rintro (⟨w₁, hw₁⟩ | ⟨w₂, hw₂⟩)
        · refine ⟨Fin.append w₁ 0, fun Q hQ ↦ ?_⟩
          simp only [prods, List.mem_flatMap, List.mem_map] at hQ
          obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := hQ
          rw [MvPolynomial.eval₂_mul, eval₂_rename_sumMap]
          have hap : (fun j ↦ Fin.append w₁ (0 : Fin m₂ → R) (Fin.castAdd m₂ j)) = w₁ :=
            funext fun j ↦ Fin.append_left w₁ 0 j
          rw [hap, hw₁ P₁ hP₁, zero_mul]
        · refine ⟨Fin.append 0 w₂, fun Q hQ ↦ ?_⟩
          simp only [prods, List.mem_flatMap, List.mem_map] at hQ
          obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := hQ
          rw [MvPolynomial.eval₂_mul, eval₂_rename_sumMap (Fin.natAdd m₁)]
          have hap : (fun j ↦ Fin.append (0 : Fin m₁ → R) w₂ (Fin.natAdd m₁ j)) = w₂ :=
            funext fun j ↦ Fin.append_right 0 w₂ j
          rw [hap, hw₂ P₂ hP₂, mul_zero]
      · rintro ⟨w, hw⟩
        by_cases hall₁ : ∀ P₁ ∈ Ps₁, MvPolynomial.eval₂ (Int.castRingHom R)
            (Sum.elim v (Sum.elim xs (fun j ↦ w (Fin.castAdd m₂ j)))) P₁ = 0
        · exact Or.inl ⟨fun j ↦ w (Fin.castAdd m₂ j), hall₁⟩
        · push Not at hall₁
          obtain ⟨P₁, hP₁, hne₁⟩ := hall₁
          refine Or.inr ⟨fun j ↦ w (Fin.natAdd m₁ j), fun P₂ hP₂ ↦ ?_⟩
          have hzero := hw (MvPolynomial.rename inc₁ P₁ * MvPolynomial.rename inc₂ P₂)
            (List.mem_flatMap.mpr ⟨P₁, hP₁, List.mem_map.mpr ⟨P₂, hP₂, rfl⟩⟩)
          rw [MvPolynomial.eval₂_mul, eval₂_rename_sumMap, eval₂_rename_sumMap] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left hne₁
    | @ex k ψ _ ih =>
      obtain ⟨m, Ps, h⟩ := ih
      let swap : α ⊕ Fin (k + 1) ⊕ Fin m → α ⊕ Fin k ⊕ Fin (m + 1) :=
        fun s ↦ match s with
          | .inl a => .inl a
          | .inr (.inl i) =>
            Fin.lastCases (.inr (.inr 0)) (fun i' ↦ .inr (.inl i')) i
          | .inr (.inr j) => .inr (.inr j.succ)
      refine ⟨m + 1, Ps.map (MvPolynomial.rename swap), fun v xs ↦ ?_⟩
      rw [BoundedFormula.realize_ex]
      have hfn : ∀ (x : R) (w : Fin m → R),
          (Sum.elim v (Sum.elim xs (Fin.cons x w)) ∘ swap) =
            Sum.elim v (Sum.elim (Fin.snoc xs x) w) := by
        intro x w
        ext s
        rcases s with a | (i | j)
        · rfl
        · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [swap, Fin.lastCases_last, Fin.snoc_last]
          · simp [swap, Fin.lastCases_castSucc, Fin.snoc_castSucc]
        · simp [swap]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨w, hw⟩ := (h v (Fin.snoc xs x)).1 hx
        refine ⟨Fin.cons x w, fun Q hQ ↦ ?_⟩
        rw [List.mem_map] at hQ
        obtain ⟨P, hP, rfl⟩ := hQ
        rw [MvPolynomial.eval₂_rename, hfn]
        exact hw P hP
      · rintro ⟨w, hw⟩
        have hcons : (Fin.cons (w 0) (fun j ↦ w j.succ) : Fin (m + 1) → R) = w := by
          ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
        refine ⟨w 0, (h v (Fin.snoc xs (w 0))).2 ⟨fun j ↦ w j.succ, fun P hP ↦ ?_⟩⟩
        have h0 := hw (MvPolynomial.rename swap P) (List.mem_map_of_mem hP)
        rw [MvPolynomial.eval₂_rename] at h0
        have hfn' := hfn (w 0) (fun j ↦ w j.succ)
        rw [hcons] at hfn'
        rwa [← hfn']

/-- **Integral-domain disjunction elimination for `Language.ring`**: over any integral domain
`R`, every parameter-free positive-existentially definable set `S : Set (α → R)` is cut out by a
single existential conjunction of `ℤ`-polynomial equations `P = 0`. -/
theorem exists_mvPolynomial_conj_of_empty_posExistDefinable {R α : Type*} [_root_.CommRing R]
    [IsDomain R] [CompatibleRing R] {S : Set (α → R)}
    (hS : (∅ : Set R).PosExistDefinable Language.ring S) :
    ∃ (m : ℕ) (Ps : List (MvPolynomial (α ⊕ Fin m) ℤ)),
      ∀ v : α → R, v ∈ S ↔ ∃ w : Fin m → R, ∀ P ∈ Ps,
        MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim v w) P = 0 := by
  rw [Set.empty_posExistDefinable_iff] at hS
  obtain ⟨φ, hφ, rfl⟩ := hS
  obtain ⟨m, Ps, h⟩ := exists_mvPolynomial_conj_of_posExistBounded (R := R) hφ
  let collapse : α ⊕ Fin 0 ⊕ Fin m → α ⊕ Fin m :=
    Sum.elim Sum.inl (Sum.elim Fin.elim0 Sum.inr)
  refine ⟨m, Ps.map (MvPolynomial.rename collapse), fun v ↦ ?_⟩
  change BoundedFormula.Realize φ v default ↔ _
  rw [show (default : Fin 0 → R) = Fin.elim0 from Subsingleton.elim _ _, h v Fin.elim0]
  have hfn : ∀ w : Fin m → R,
      (Sum.elim v w ∘ collapse) = Sum.elim v (Sum.elim Fin.elim0 w) := fun w ↦ by
    ext s
    rcases s with a | (i | j)
    · rfl
    · exact i.elim0
    · rfl
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, fun Q hQ ↦ ?_⟩
    rw [List.mem_map] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    rw [MvPolynomial.eval₂_rename, hfn]
    exact hw P hP
  · rintro ⟨w, hw⟩
    refine ⟨w, fun P hP ↦ ?_⟩
    have h0 := hw (MvPolynomial.rename collapse P) (List.mem_map_of_mem hP)
    rwa [MvPolynomial.eval₂_rename, hfn] at h0

end FirstOrder.Ring

namespace FirstOrder.AddDvd

/-- If `R` is an integral domain and multiplication is conjunctively linear-divisibility definable
over `R`, then every parameter-free positive-existentially definable set in `(R, Language.ring)`
is conjunctively linear-divisibility definable over `R`. -/
theorem ConjDefinable.of_ring_posExistDefinable {R : Type*} [CommRing R] [IsDomain R]
    [Ring.CompatibleRing R]
    (hmul : ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1})
    {p : ℕ} {S : Set (Fin p → R)}
    (hS : (∅ : Set R).PosExistDefinable Language.ring S) :
    ConjDefinable S := by
  obtain ⟨m, Ps, hPs⟩ := FirstOrder.Ring.exists_mvPolynomial_conj_of_empty_posExistDefinable hS
  exact (ConjDefinable.of_mvPolynomial_list hmul Ps).congr (Set.ext fun v ↦ (hPs v).symm)

end FirstOrder.AddDvd

/-! ### 2. Positive-Existential Ring and Addition–Divisibility Undecidability -/

namespace FirstOrder.Ring

open Language Structure BoundedFormula

private noncomputable def ringTermPow {σ : Type*} (t : Language.ring.Term σ) : ℕ →
    Language.ring.Term σ
  | 0 => 1
  | k + 1 => ringTermPow t k * t

private lemma realize_ringTermPow {R σ : Type*} [_root_.CommRing R] [CompatibleRing R]
    (t : Language.ring.Term σ) (k : ℕ) (v : σ → R) :
    (ringTermPow t k).realize v = (t.realize v) ^ k := by
  induction k with
  | zero =>
    change (1 : Language.ring.Term σ).realize v = (t.realize v) ^ 0
    rw [FirstOrder.Ring.realize_one, pow_zero]
  | succ k ih =>
    change (ringTermPow t k * t).realize v = (t.realize v) ^ (k + 1)
    rw [FirstOrder.Ring.realize_mul, ih, pow_succ]

private noncomputable def ringTermProd {σ α : Type*} (l : List α)
    (f : α → Language.ring.Term σ) : Language.ring.Term σ :=
  l.foldr (fun a acc ↦ f a * acc) 1

private lemma realize_ringTermProd {R σ α : Type*} [_root_.CommRing R] [CompatibleRing R]
    (l : List α) (f : α → Language.ring.Term σ) (v : σ → R) :
    (ringTermProd l f).realize v = (l.map fun a ↦ (f a).realize v).prod := by
  induction l with
  | nil =>
    change (1 : Language.ring.Term σ).realize v = 1
    exact FirstOrder.Ring.realize_one v
  | cons a l ih =>
    change (f a * ringTermProd l f).realize v =
      (f a).realize v * (l.map fun a ↦ (f a).realize v).prod
    rw [FirstOrder.Ring.realize_mul, ih]

private noncomputable def ringTermSum {σ α : Type*} (l : List α)
    (f : α → Language.ring.Term σ) : Language.ring.Term σ :=
  l.foldr (fun a acc ↦ f a + acc) 0

private lemma realize_ringTermSum {R σ α : Type*} [_root_.CommRing R] [CompatibleRing R]
    (l : List α) (f : α → Language.ring.Term σ) (v : σ → R) :
    (ringTermSum l f).realize v = (l.map fun a ↦ (f a).realize v).sum := by
  induction l with
  | nil =>
    change (0 : Language.ring.Term σ).realize v = 0
    exact FirstOrder.Ring.realize_zero v
  | cons a l ih =>
    change (f a + ringTermSum l f).realize v =
      (f a).realize v + (l.map fun a ↦ (f a).realize v).sum
    rw [FirstOrder.Ring.realize_add, ih]

private noncomputable def ringTermOfMvPolynomial {σ : Type*}
    (P : MvPolynomial σ ℤ) : Language.ring.Term σ :=
  let _ := Classical.propDecidable
  ringTermSum P.support.toList fun e ↦
    FirstOrder.Ring.intRingTerm (P.coeff e) *
      ringTermProd e.support.toList fun s ↦ ringTermPow (Term.var s) (e s)

private lemma realize_ringTermOfMvPolynomial {R σ : Type*} [_root_.CommRing R] [CompatibleRing R]
    (P : MvPolynomial σ ℤ) (v : σ → R) :
    (ringTermOfMvPolynomial P).realize v = MvPolynomial.eval₂ (Int.castRingHom R) v P := by
  classical
  have hterm : ∀ e : σ →₀ ℕ,
      (ringTermProd e.support.toList fun s ↦ ringTermPow (Term.var s) (e s)).realize v =
        e.prod fun s k ↦ (v s) ^ k := fun e ↦ by
    rw [realize_ringTermProd]
    have hmap : (e.support.toList.map fun s ↦ (ringTermPow (Term.var s) (e s)).realize v) =
        e.support.toList.map fun s ↦ (v s) ^ (e s) :=
      List.map_congr_left fun s _ ↦ by rw [realize_ringTermPow, Term.realize_var]
    rw [hmap, ← Multiset.prod_coe]
    change ((e.support.toList : Multiset σ).map fun s ↦ (v s) ^ (e s)).prod = _
    rw [Finset.coe_toList]; rfl
  have hsum : (ringTermOfMvPolynomial P).realize v =
      ∑ e ∈ P.support, ((P.coeff e : ℤ) : R) * (e.prod fun s k ↦ (v s) ^ k) := by
    change (ringTermSum P.support.toList fun e ↦
      FirstOrder.Ring.intRingTerm (P.coeff e) *
        ringTermProd e.support.toList fun s ↦ ringTermPow (Term.var s) (e s)).realize v = _
    rw [realize_ringTermSum]
    have hmap : (P.support.toList.map fun e ↦
          (FirstOrder.Ring.intRingTerm (P.coeff e) *
            ringTermProd e.support.toList fun s ↦
              ringTermPow (Term.var s) (e s)).realize v) =
        P.support.toList.map fun e ↦ ((P.coeff e : ℤ) : R) * (e.prod fun s k ↦ (v s) ^ k) :=
      List.map_congr_left fun e _ ↦ by
        rw [FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_intRingTerm, hterm]
    rw [hmap, ← Multiset.sum_coe]
    change ((P.support.toList : Multiset (σ →₀ ℕ)).map
        fun e ↦ ((P.coeff e : ℤ) : R) * (e.prod fun s k ↦ (v s) ^ k)).sum = _
    rw [Finset.coe_toList]; rfl
  rw [hsum, MvPolynomial.eval₂_eq]; rfl

private noncomputable def mvPolynomialParamEvalSentence {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (zFormula : Language.ring.Formula (Fin 1)) (e : ℕ) :
    Language.ring.Sentence :=
  let intGuards : Language.ring.BoundedFormula Empty (m + 1) :=
    BoundedFormula.iInf fun i : Fin (m + 1) ↦
      BoundedFormula.relabel (fun _ ↦ (.inr i : Empty ⊕ Fin (m + 1))) zFormula
  let t : Language.ring.Term (Empty ⊕ Fin (m + 1)) :=
    (ringTermOfMvPolynomial P).subst fun s ↦ match s with
      | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
      | .inr j => Term.var (.inr j.succ)
  (intGuards ⊓ Term.bdEqual t 0).exs

private lemma isPositiveExistential_mvPolynomialParamEvalSentence {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) {zFormula : Language.ring.Formula (Fin 1)}
    (hz : zFormula.IsPositiveExistential) (e : ℕ) :
    (mvPolynomialParamEvalSentence P zFormula e).IsPositiveExistential := by
  have hguard : (BoundedFormula.iInf fun i : Fin (m + 1) ↦
      BoundedFormula.relabel (fun _ ↦ (.inr i : Empty ⊕ Fin (m + 1)))
        zFormula).IsPositiveExistential :=
    BoundedFormula.IsPositiveExistential.iInf fun i ↦
      hz.relabel (fun _ ↦ (.inr i : Empty ⊕ Fin (m + 1)))
  exact (hguard.inf (BoundedFormula.IsAtomic.equal _ _).isPositiveExistential).exs

private lemma realize_mvPolynomialParamEvalSentence_iff {R : Type*} [_root_.CommRing R]
    [CompatibleRing R] {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    {zFormula : Language.ring.Formula (Fin 1)}
    (hz : ∀ r : R, r ∈ Set.range (Int.cast : ℤ → R) ↔ zFormula.Realize ![r])
    (hinj : Function.Injective (Int.cast : ℤ → R)) (e : ℕ) :
    R ⊨ mvPolynomialParamEvalSentence P zFormula e ↔
      ∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim ![(e : ℤ)] y) P = 0 := by
  dsimp only [mvPolynomialParamEvalSentence, Sentence.Realize]
  rw [BoundedFormula.realize_exs,
    show (default : Empty → R) = Empty.elim from Subsingleton.elim _ _]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf]
  have hrel : ∀ (x : Fin (m + 1) → R) (i : Fin (m + 1)),
      (BoundedFormula.relabel (fun _ ↦ (.inr i : Empty ⊕ Fin (m + 1))) zFormula).Realize
        Empty.elim x ↔ zFormula.Realize ![x i] := fun x i ↦ by
    rw [BoundedFormula.realize_relabel]
    have h1 : (Sum.elim Empty.elim (x ∘ Fin.castAdd 0) ∘
        fun _ : Fin 1 ↦ (.inr i : Empty ⊕ Fin (m + 1))) = ![x i] := by
      ext j; fin_cases j; rfl
    have h2 : (x ∘ Fin.natAdd (m + 1) : Fin 0 → R) = default := Subsingleton.elim _ _
    change BoundedFormula.Realize zFormula _ (x ∘ Fin.natAdd (m + 1)) ↔
      BoundedFormula.Realize zFormula ![x i] default
    rw [h1, h2]
  have hev_cast : ∀ (y : Fin m → ℤ),
      MvPolynomial.eval₂ (Int.castRingHom R) (Int.cast ∘ Sum.elim ![(e : ℤ)] y) P =
        (Int.castRingHom R) (MvPolynomial.eval (Sum.elim ![(e : ℤ)] y) P) := fun y ↦ by
    have h := (MvPolynomial.eval₂_comp_left (Int.castRingHom R) (RingHom.id ℤ)
      (Sum.elim ![(e : ℤ)] y) P).symm
    rw [RingHom.comp_id] at h
    exact h
  constructor
  · rintro ⟨x, hxZ, hxP⟩
    rw [BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero, Term.realize_subst] at hxP
    have hxZ' : ∀ i : Fin (m + 1), x i ∈ Set.range (Int.cast : ℤ → R) := fun i ↦ by
      rw [hz (x i), ← hrel x i]; exact hxZ i
    choose y hy using fun j : Fin m ↦ hxZ' j.succ
    refine ⟨y, hinj ?_⟩
    rw [Int.cast_zero, ← hxP, realize_ringTermOfMvPolynomial]
    have hfun : (fun s : Fin 1 ⊕ Fin m ↦
        (match s with
          | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
          | .inr j => Term.var (.inr j.succ : Empty ⊕ Fin (m + 1))).realize
          (Sum.elim Empty.elim x)) =
        Int.cast ∘ Sum.elim ![(e : ℤ)] y := by
      ext s; rcases s with i | j <;> [ (fin_cases i; simp); simp [hy j] ]
    rw [hfun, hev_cast]; rfl
  · rintro ⟨y, hy⟩
    let x : Fin (m + 1) → R := Fin.cons 0 (fun j ↦ (y j : R))
    refine ⟨x, fun i ↦ (hrel x i).mpr ((hz (x i)).1
      (Fin.cases (motive := fun k ↦ x k ∈ Set.range (Int.cast : ℤ → R))
        ⟨0, Int.cast_zero⟩ (fun j ↦ ⟨y j, rfl⟩) i)), ?_⟩
    rw [BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero, Term.realize_subst,
      realize_ringTermOfMvPolynomial]
    have hfun : (fun s : Fin 1 ⊕ Fin m ↦
        (match s with
          | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
          | .inr j => Term.var (.inr j.succ : Empty ⊕ Fin (m + 1))).realize
          (Sum.elim Empty.elim x)) =
        Int.cast ∘ Sum.elim ![(e : ℤ)] y := by
      ext s; rcases s with i | j <;> [ (fin_cases i; simp); simp [x] ]
    rw [hfun, hev_cast, hy, map_zero]

private lemma computable_encodeSentence_subst_ring {m : ℕ} (t : Language.ring.Term (Fin 1 ⊕ Fin m))
    (zFormula : Language.ring.Formula (Fin 1)) :
    Computable fun e : ℕ ↦ encodeSentence (L := Language.ring)
      (let intGuards : Language.ring.BoundedFormula Empty (m + 1) :=
        BoundedFormula.iInf fun i : Fin (m + 1) ↦
          BoundedFormula.relabel (fun _ ↦ (.inr i : Empty ⊕ Fin (m + 1))) zFormula
       let t' : Language.ring.Term (Empty ⊕ Fin (m + 1)) := t.subst fun s ↦ match s with
         | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
         | .inr j => Term.var (.inr j.succ)
       (intGuards ⊓ Term.bdEqual t' 0).exs) := by
  have hint : Primrec fun e : ℕ ↦
      encodeTerm (L := Language.ring) (α := Empty ⊕ Fin (m + 1))
        (FirstOrder.Ring.intRingTerm (e : ℤ)) := by
    have hadd : ∀ a b : Language.ring.Term (Empty ⊕ Fin (m + 1)),
        encodeTerm (L := Language.ring) (a + b) =
          funcCode 2 (ComputableLanguage.encodeFunc (L := Language.ring) ringFunc.add)
            (Encodable.encode [encodeTerm a, encodeTerm b]) := fun a b ↦ rfl
    have hnat : Primrec fun e : ℕ ↦
        encodeTerm (L := Language.ring) (α := Empty ⊕ Fin (m + 1))
          (Nat.rec (motive := fun _ ↦ Language.ring.Term (Empty ⊕ Fin (m + 1)))
            0 (fun _ t ↦ t + 1) e) := by
      have hstep : Primrec₂ fun (_ : ℕ) (acc : ℕ) ↦
          funcCode 2 (ComputableLanguage.encodeFunc (L := Language.ring) ringFunc.add)
            (Encodable.encode [acc,
              encodeTerm (L := Language.ring) (α := Empty ⊕ Fin (m + 1)) 1]) :=
        (primrec_funcCode.comp
          (Primrec.pair
            (Primrec.const (2, ComputableLanguage.encodeFunc (L := Language.ring) ringFunc.add))
            (Primrec.encode.comp
              (Primrec.list_cons.comp Primrec.snd
                (Primrec.const
                  [encodeTerm (L := Language.ring) (α := Empty ⊕ Fin (m + 1)) 1]))))).to₂
      refine (Primrec.nat_rec₁ (encodeTerm (L := Language.ring) (α := Empty ⊕ Fin (m + 1)) 0)
        hstep).of_eq fun e ↦ ?_
      induction e with
      | zero => rfl
      | succ e ih => dsimp only; rw [hadd _ 1, ih]
    refine hnat.of_eq fun e ↦ ?_
    change encodeTerm (L := Language.ring) (α := Empty ⊕ Fin (m + 1)) _ =
      encodeTerm (L := Language.ring) (α := Empty ⊕ Fin (m + 1))
        (FirstOrder.Ring.intRingTerm (Int.ofNat e))
    rw [FirstOrder.Ring.intRingTerm_def]
  have hterm : Primrec fun e : ℕ ↦ encodeTerm (L := Language.ring)
      (t.subst fun s ↦ match s with
        | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
        | .inr j => Term.var (.inr j.succ : Empty ⊕ Fin (m + 1))) := by
    induction t with
    | var s =>
      rcases s with _ | j
      · exact hint
      · exact Primrec.const _
    | @func l f ts ih =>
      have hl : Primrec fun e : ℕ ↦
          List.ofFn fun i : Fin l ↦
            encodeTerm (L := Language.ring) ((ts i).subst fun s ↦ match s with
              | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
              | .inr j => Term.var (.inr j.succ : Empty ⊕ Fin (m + 1))) := by
        clear f
        induction l with
        | zero => exact Primrec.const []
        | succ l ihl =>
          exact (Primrec.list_cons.comp (ih 0)
            (ihl (fun i ↦ ts i.succ) (fun i ↦ ih i.succ))).of_eq fun e ↦ by
              simp [List.ofFn_succ]
      exact (primrec_funcCode.comp
        (Primrec.pair
          (Primrec.const (l, ComputableLanguage.encodeFunc (L := Language.ring) f))
          (Primrec.encode.comp hl))).of_eq fun e ↦ by
          change encodeTerm (L := Language.ring)
            (Term.func f fun i ↦ (ts i).subst _) = _
          rw [encodeTerm_func]; rfl
  let intGuards : Language.ring.BoundedFormula Empty (m + 1) :=
    BoundedFormula.iInf fun i : Fin (m + 1) ↦
      BoundedFormula.relabel (fun _ ↦ (.inr i : Empty ⊕ Fin (m + 1))) zFormula
  have hbody : Primrec fun e : ℕ ↦ encodeBoundedFormula (L := Language.ring)
      (intGuards ⊓ Term.bdEqual (t.subst fun s ↦ match s with
        | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
        | .inr j => Term.var (.inr j.succ : Empty ⊕ Fin (m + 1))) 0) :=
    primrec₂_andCode.comp
      (Primrec.const (encodeBoundedFormula intGuards))
      (primrec₂_equalCode.comp hterm (Primrec.const (encodeTerm (L := Language.ring) 0)))
  have hiter_gen : ∀ (F : ℕ → ℕ), Primrec F → ∀ k : ℕ, Primrec fun e : ℕ ↦ (exCode^[k]) (F e) := by
    intro F hF k
    induction k with
    | zero => exact hF
    | succ k ihk => exact (primrec_exCode.comp ihk).of_eq fun e ↦
        (Function.iterate_succ_apply' exCode k _).symm
  have hsent : Primrec fun e : ℕ ↦ encodeSentence (L := Language.ring)
      ((intGuards ⊓ Term.bdEqual (t.subst fun s ↦ match s with
        | .inl _ => FirstOrder.Ring.intRingTerm (e : ℤ)
        | .inr j => Term.var (.inr j.succ : Empty ⊕ Fin (m + 1))) 0).exs) := by
    refine (hiter_gen _ hbody (m + 1)).of_eq fun e ↦ ?_
    have hexs : ∀ {k : ℕ} (φ : Language.ring.BoundedFormula Empty k),
        encodeSentence (L := Language.ring) φ.exs =
          (exCode^[k]) (encodeBoundedFormula φ) := by
      intro k φ
      induction k with
      | zero => rfl
      | succ k ihk =>
        change encodeSentence (φ.ex).exs = _
        rw [ihk φ.ex, encodeBoundedFormula_ex, Function.iterate_succ_apply]
    exact (hexs _).symm
  exact hsent.to_comp

/-- If `Set.range (Int.cast : ℤ → R)` is parameter-free positive-existentially definable in
`(R, Language.ring)` and `CharZero R`, then `theoryCodes Language.ring
(Language.ring.posExistTheory R)` is not computable (`¬ ComputablePred`). -/
theorem not_computablePred_posExistTheory_ring (R : Type*) [_root_.CommRing R] [CompatibleRing R]
    [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R))) :
    ¬ ComputablePred (theoryCodes Language.ring (Language.ring.posExistTheory R)) := by
  intro hcomp
  obtain ⟨zFormula, hzpe, hzReal⟩ := Set.empty_posExistDefinable₁_iff.mp hZ
  obtain ⟨m, P, hP_undec⟩ := MvPolynomial.not_computablePred_exists_eval_int_eq_zero
  refine hP_undec (ComputablePred.computable_of_manyOneReducible
    ⟨fun e : ℕ ↦ encodeSentence (L := Language.ring)
        (mvPolynomialParamEvalSentence P zFormula e),
      computable_encodeSentence_subst_ring (ringTermOfMvPolynomial P) zFormula, fun e ↦ ?_⟩
    hcomp)
  rw [theoryCodes_encodeSentence_iff, Language.mem_posExistTheory_iff]
  refine ⟨fun h ↦ ⟨isPositiveExistential_mvPolynomialParamEvalSentence P hzpe e,
      (realize_mvPolynomialParamEvalSentence_iff P hzReal Int.cast_injective e).mpr h⟩,
    fun ⟨_, hsat⟩ ↦
      (realize_mvPolynomialParamEvalSentence_iff P hzReal Int.cast_injective e).mp hsat⟩

/-- Corollary: under the hypotheses of `not_computablePred_posExistTheory_ring`, the complete ring
theory `Language.ring.completeTheory R` is undecidable. -/
theorem isUndecidable_completeTheory_ring (R : Type*) [_root_.CommRing R] [CompatibleRing R]
    [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R))) :
    (Language.ring.completeTheory R).IsUndecidable :=
  Theory.isUndecidable_completeTheory_of_not_computablePred_posExistTheory
    Language.ring R (not_computablePred_posExistTheory_ring R hZ)

end FirstOrder.Ring

namespace FirstOrder.AddDvd

open Language Structure BoundedFormula

private lemma posExistDefinable_diophSet {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    (∅ : Set R).PosExistDefinable₁ Language.ring
      {r : R | ∃ y : Fin m → R, (∀ j, y j ∈ Set.range (Int.cast : ℤ → R)) ∧
        MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim ![r] y) P = 0} := by
  have hzReal : (∅ : Set R).PosExistDefinable Language.ring
      {v : Fin 1 → R | v 0 ∈ Set.range (Int.cast : ℤ → R)} := hZ
  let pGuard (j : Fin m) : Fin 1 → Fin (1 + m) := ![Fin.natAdd 1 j]
  have hguards : (∅ : Set R).PosExistDefinable Language.ring
      {u : Fin (1 + m) → R | ∀ j : Fin m, u (Fin.natAdd 1 j) ∈ Set.range (Int.cast : ℤ → R)} := by
    refine (Set.posExistDefinable_biInter_finset (s := Finset.univ)
      (f := fun j : Fin m ↦ {u : Fin (1 + m) → R | u (Fin.natAdd 1 j) ∈ Set.range Int.cast})
      fun j ↦ (hzReal.preimage_comp (pGuard j)).congr (by ext u; simp [pGuard])).congr ?_
    ext u; simp
  let P' : MvPolynomial (Fin (1 + m) ⊕ Fin 0) ℤ :=
    MvPolynomial.rename (Sum.inl ∘ finSumFinEquiv) P
  have heq : (∅ : Set R).PosExistDefinable Language.ring
      {u : Fin (1 + m) → R | MvPolynomial.eval₂ (Int.castRingHom R)
        (Sum.elim ![u (Fin.castAdd m 0)] (fun j ↦ u (Fin.natAdd 1 j))) P = 0} := by
    let φ : Language.ring.Formula (Fin (1 + m)) :=
      Term.bdEqual (FirstOrder.Ring.ringTermOfMvPolynomial P') 0
    refine Set.empty_posExistDefinable_iff.mpr
      ⟨φ, (BoundedFormula.IsAtomic.equal _ _).isPositiveExistential, ?_⟩
    ext u
    have heval : MvPolynomial.eval₂ (Int.castRingHom R)
        (Sum.elim ![u (Fin.castAdd m 0)] (fun j ↦ u (Fin.natAdd 1 j))) P =
        MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim u default) P' := by
      dsimp only [P']
      rw [MvPolynomial.eval₂_rename]
      refine congr_arg₂ (MvPolynomial.eval₂ (Int.castRingHom R)) (funext fun s ↦ ?_) rfl
      rcases s with i | j <;> [ (fin_cases i; rfl); rfl ]
    change (MvPolynomial.eval₂ _ _ P = 0) ↔ u ∈ Set.ofPred φ.Realize
    rw [heval]
    dsimp only [φ, Set.mem_ofPred_eq, Formula.Realize]
    rw [BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero,
      FirstOrder.Ring.realize_ringTermOfMvPolynomial]
  let eqv : Fin 1 ⊕ Fin m ≃ Fin (1 + m) := finSumFinEquiv
  have heqv : (∅ : Set R).PosExistDefinable Language.ring
      {w : Fin 1 ⊕ Fin m → R |
        (∀ j : Fin m, w (.inr j) ∈ Set.range (Int.cast : ℤ → R)) ∧
        MvPolynomial.eval₂ (Int.castRingHom R)
          (Sum.elim ![w (.inl 0)] (fun j ↦ w (.inr j))) P = 0} :=
    ((hguards.inter heq).preimage_comp eqv.symm).congr (by
      ext w
      have h0 : eqv.symm (Fin.castAdd m 0) = .inl 0 := eqv.symm_apply_apply (.inl 0)
      have hj : ∀ j : Fin m, eqv.symm (Fin.natAdd 1 j) = .inr j :=
        fun j ↦ eqv.symm_apply_apply (.inr j)
      change ((∀ j : Fin m, (w ∘ eqv.symm) (Fin.natAdd 1 j) ∈ Set.range (Int.cast : ℤ → R)) ∧
          MvPolynomial.eval₂ (Int.castRingHom R)
            (Sum.elim ![(w ∘ eqv.symm) (Fin.castAdd m 0)]
              (fun j ↦ (w ∘ eqv.symm) (Fin.natAdd 1 j))) P = 0) ↔ _
      simp only [Function.comp_apply, h0, hj]; rfl)
  refine heqv.exists_of_finite.congr ?_
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]

private lemma mem_diophSet_natCast_iff {R : Type*} [CommRing R] [CharZero R]
    {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (e : ℕ) :
    (∃ y : Fin m → R, (∀ j, y j ∈ Set.range (Int.cast : ℤ → R)) ∧
      MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim ![(e : R)] y) P = 0) ↔
    ∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim ![(e : ℤ)] y) P = 0 := by
  have hev : ∀ z : Fin m → ℤ,
      MvPolynomial.eval₂ (Int.castRingHom R) (Int.cast ∘ Sum.elim ![(e : ℤ)] z) P =
        ((MvPolynomial.eval (Sum.elim ![(e : ℤ)] z) P : ℤ) : R) := fun z ↦ by
    have h := (MvPolynomial.eval₂_comp_left (Int.castRingHom R) (RingHom.id ℤ)
      (Sum.elim ![(e : ℤ)] z) P).symm
    rw [RingHom.comp_id] at h
    exact h
  constructor
  · rintro ⟨y, hyZ, hyP⟩
    choose z hz using hyZ
    refine ⟨z, Int.cast_injective (α := R) ?_⟩
    rw [Int.cast_zero, ← hyP]
    have hfun : Sum.elim ![(e : R)] y = Int.cast ∘ Sum.elim ![(e : ℤ)] z := by
      ext s; rcases s with i | j <;> [ (fin_cases i; simp); simp [hz j] ]
    rw [hfun, hev]
  · rintro ⟨z, hz⟩
    refine ⟨fun j ↦ (z j : R), fun j ↦ ⟨z j, rfl⟩, ?_⟩
    have hfun : Sum.elim ![(e : R)] (fun j ↦ (z j : R)) = Int.cast ∘ Sum.elim ![(e : ℤ)] z := by
      ext s; rcases s with i | j <;> [ (fin_cases i; simp); rfl ]
    rw [hfun, hev, hz, Int.cast_zero]

private def substNatAddDvdSentence (ψ : Language.addDvd.Formula (Fin 1)) (e : ℕ) :
    Language.addDvd.Sentence :=
  (Term.bdEqual (Term.var (.inr 0 : Empty ⊕ Fin 1)) (natAddDvdTerm e) ⊓
    BoundedFormula.relabel (fun _ ↦ (.inr 0 : Empty ⊕ Fin 1)) ψ).ex

private lemma isPositiveExistential_substNatAddDvdSentence
    {ψ : Language.addDvd.Formula (Fin 1)} (hψ : ψ.IsPositiveExistential) (e : ℕ) :
    (substNatAddDvdSentence ψ e).IsPositiveExistential :=
  ((BoundedFormula.IsAtomic.equal _ _).isPositiveExistential.inf
    (hψ.relabel (fun _ ↦ (.inr 0 : Empty ⊕ Fin 1)))).ex

private lemma realize_substNatAddDvdSentence_iff {R : Type*} [Ring R]
    (ψ : Language.addDvd.Formula (Fin 1)) (e : ℕ) :
    R ⊨ substNatAddDvdSentence ψ e ↔ ψ.Realize ![(e : R)] := by
  dsimp only [substNatAddDvdSentence, Sentence.Realize, Formula.Realize]
  rw [BoundedFormula.realize_ex,
    show (default : Empty → R) = Empty.elim from Subsingleton.elim _ _]
  simp only [BoundedFormula.realize_inf]
  have hrel : ∀ x : R,
      (BoundedFormula.relabel (fun _ ↦ (.inr 0 : Empty ⊕ Fin 1)) ψ).Realize
        Empty.elim (Fin.snoc default x) ↔ BoundedFormula.Realize ψ ![x] default := fun x ↦ by
    rw [BoundedFormula.realize_relabel]
    have h1 : (Sum.elim Empty.elim ((Fin.snoc (default : Fin 0 → R) x) ∘ Fin.castAdd 0) ∘
        fun _ : Fin 1 ↦ (.inr 0 : Empty ⊕ Fin 1)) = ![x] := by
      ext i; fin_cases i; rfl
    have h2 : ((Fin.snoc (default : Fin 0 → R) x) ∘ Fin.natAdd 1 : Fin 0 → R) = default :=
      Subsingleton.elim _ _
    change BoundedFormula.Realize ψ _ ((Fin.snoc (default : Fin 0 → R) x) ∘ Fin.natAdd 1) ↔
      BoundedFormula.Realize ψ ![x] default
    rw [h1, h2]
  constructor
  · rintro ⟨x, hEq, hψ⟩
    rw [BoundedFormula.realize_bdEqual, Term.realize_var, realize_natAddDvdTerm,
      Sum.elim_inr] at hEq
    rw [show (0 : Fin 1) = Fin.last 0 from rfl] at hEq
    rw [Fin.snoc_last (α := fun _ ↦ R)] at hEq
    subst hEq; exact (hrel _).mp hψ
  · intro hψ
    refine ⟨(e : R), ?_, (hrel (e : R)).mpr hψ⟩
    rw [BoundedFormula.realize_bdEqual, Term.realize_var, realize_natAddDvdTerm]; rfl

private lemma computable_encodeSentence_substNatAddDvd (ψ : Language.addDvd.Formula (Fin 1)) :
    Computable fun e : ℕ ↦ encodeSentence (L := Language.addDvd) (substNatAddDvdSentence ψ e) := by
  have hadd : ∀ a b : Language.addDvd.Term (Empty ⊕ Fin 1),
      encodeTerm (L := Language.addDvd) (a + b) =
        funcCode 2 (ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add)
          (Encodable.encode [encodeTerm a, encodeTerm b]) := fun a b ↦ rfl
  have hnat : Primrec fun e : ℕ ↦
      encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin 1) (natAddDvdTerm e) := by
    have hstep : Primrec₂ fun (_ : ℕ) (acc : ℕ) ↦
        funcCode 2 (ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add)
          (Encodable.encode [acc,
            encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin 1) 1]) :=
      (primrec_funcCode.comp
        (Primrec.pair
          (Primrec.const (2, ComputableLanguage.encodeFunc (L := Language.addDvd) AddDvdFunc.add))
          (Primrec.encode.comp
            (Primrec.list_cons.comp Primrec.snd
              (Primrec.const
                [encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin 1) 1]))))).to₂
    refine (Primrec.nat_rec₁ (encodeTerm (L := Language.addDvd) (α := Empty ⊕ Fin 1) 0)
      hstep).of_eq fun e ↦ ?_
    induction e with
    | zero => rfl
    | succ e ih => dsimp only; rw [natAddDvdTerm_succ, hadd _ 1, ih]
  have heq : Primrec fun e : ℕ ↦
      encodeBoundedFormula (L := Language.addDvd)
        (Term.bdEqual (Term.var (.inr 0 : Empty ⊕ Fin 1)) (natAddDvdTerm e)) :=
    (primrec₂_equalCode.comp
      (Primrec.const (encodeTerm (L := Language.addDvd) (Term.var (.inr 0 : Empty ⊕ Fin 1))))
      hnat).of_eq fun e ↦ (encodeBoundedFormula_bdEqual _ _).symm
  have hsent : Primrec fun e : ℕ ↦
      encodeSentence (L := Language.addDvd) (substNatAddDvdSentence ψ e) :=
    (primrec_exCode.comp
      (primrec₂_andCode.comp heq
        (Primrec.const (encodeBoundedFormula
          (BoundedFormula.relabel (fun _ ↦ (.inr 0 : Empty ⊕ Fin 1)) ψ))))).of_eq
      fun e ↦ by
        rw [← encodeBoundedFormula_inf, ← encodeBoundedFormula_ex]
        rfl
  exact hsent.to_comp

/-- If `Set.range (Int.cast : ℤ → R)` is parameter-free positive-existentially definable in
`(R, Language.ring)` and multiplication is parameter-free positive-existentially definable in
`(R, Language.addDvd)` over a characteristic-zero commutative ring `R`, then
`theoryCodes Language.addDvd (Language.addDvd.posExistTheory R)` is not computable. -/
theorem not_computablePred_posExistTheory_addDvd (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    ¬ ComputablePred (theoryCodes Language.addDvd (Language.addDvd.posExistTheory R)) := by
  intro hcomp
  obtain ⟨m, P, hP_undec⟩ := MvPolynomial.not_computablePred_exists_eval_int_eq_zero
  have hS_ring := posExistDefinable_diophSet (R := R) hZ P
  have hS_addDvd : (∅ : Set R).PosExistDefinable₁ Language.addDvd
      {r : R | ∃ y : Fin m → R, (∀ j, y j ∈ Set.range (Int.cast : ℤ → R)) ∧
        MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim ![r] y) P = 0} :=
    posExistDefinable₁_addDvd_of_ring hmul hS_ring
  obtain ⟨ψ, hψ_pe, hψ_set⟩ := Set.empty_posExistDefinable₁_iff.mp hS_addDvd
  refine hP_undec (ComputablePred.computable_of_manyOneReducible
    ⟨fun e ↦ encodeSentence (L := Language.addDvd) (substNatAddDvdSentence ψ e),
      computable_encodeSentence_substNatAddDvd ψ, fun e ↦ ?_⟩
    hcomp)
  rw [theoryCodes_encodeSentence_iff, Language.mem_posExistTheory_iff]
  have hreal : ψ.Realize ![(e : R)] ↔
      ∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim ![(e : ℤ)] y) P = 0 := by
    rw [← hψ_set (e : R)]
    exact mem_diophSet_natCast_iff P e
  refine ⟨fun h ↦ ⟨isPositiveExistential_substNatAddDvdSentence hψ_pe e,
      (realize_substNatAddDvdSentence_iff ψ e).mpr (hreal.mpr h)⟩,
    fun ⟨_, hsat⟩ ↦ hreal.mp ((realize_substNatAddDvdSentence_iff ψ e).mp hsat)⟩

/-- Corollary: under the hypotheses of `not_computablePred_posExistTheory_addDvd`, the complete
theory `Language.addDvd.completeTheory R` is undecidable. -/
theorem isUndecidable_completeTheory_addDvd (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    (Language.addDvd.completeTheory R).IsUndecidable :=
  Theory.isUndecidable_completeTheory_of_not_computablePred_posExistTheory
    Language.addDvd R (not_computablePred_posExistTheory_addDvd R hZ hmul)

/-- Squaring variant of `not_computablePred_posExistTheory_addDvd` for `[IsAddTorsionFree R]`
commutative rings. -/
theorem not_computablePred_posExistTheory_addDvd_of_sq (R : Type*) [CommRing R]
    [Ring.CompatibleRing R] [CharZero R] [IsAddTorsionFree R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hsq : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2}) :
    ¬ ComputablePred (theoryCodes Language.addDvd (Language.addDvd.posExistTheory R)) :=
  not_computablePred_posExistTheory_addDvd R hZ
    (empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree hsq)

/-- Squaring variant of `isUndecidable_completeTheory_addDvd` for `[IsAddTorsionFree R]`
commutative rings. -/
theorem isUndecidable_completeTheory_addDvd_of_sq (R : Type*) [CommRing R]
    [Ring.CompatibleRing R] [CharZero R] [IsAddTorsionFree R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hsq : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2}) :
    (Language.addDvd.completeTheory R).IsUndecidable :=
  isUndecidable_completeTheory_addDvd R hZ
    (empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree hsq)

section AffineDivDNF

private def addCoeff {n : ℕ} (a b : (Fin n → ℤ) × ℤ) : (Fin n → ℤ) × ℤ :=
  (a.1 + b.1, a.2 + b.2)

private def affineOfAddDvdTerm {n : ℕ} :
    Language.addDvd.Term (Empty ⊕ Fin n) → (Fin n → ℤ) × ℤ
  | .var (.inl e) => e.elim
  | .var (.inr j) => (Pi.single j 1, 0)
  | .func .zero _ => (0, 0)
  | .func .one _ => (0, 1)
  | .func .add ts => addCoeff (affineOfAddDvdTerm (ts 0)) (affineOfAddDvdTerm (ts 1))

private lemma realize_affineOfAddDvdTerm {R : Type*} [Ring R] {n : ℕ}
    (t : Language.addDvd.Term (Empty ⊕ Fin n)) (x : Fin n → R) :
    t.realize (Sum.elim Empty.elim x) =
      ∑ j : Fin n, (affineOfAddDvdTerm t).1 j • x j + ((affineOfAddDvdTerm t).2 : R) := by
  induction t with
  | var s =>
    rcases s with e | j
    · exact e.elim
    · simp only [affineOfAddDvdTerm, Term.realize_var, Sum.elim_inr, Int.cast_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
  | func f ts ih =>
    cases f with
    | zero =>
      change (0 : R) = _
      simp [affineOfAddDvdTerm]
    | one =>
      change (1 : R) = _
      simp [affineOfAddDvdTerm]
    | add =>
      change (ts 0).realize (Sum.elim Empty.elim x) + (ts 1).realize (Sum.elim Empty.elim x) = _
      simp only [affineOfAddDvdTerm, addCoeff, ih 0, ih 1, Pi.add_apply, add_zsmul,
        Finset.sum_add_distrib, Int.cast_add]
      abel

private structure AffineDivTemplate (n : ℕ) where
  extraVars : ℕ
  eqs : List ((Fin (n + extraVars) → ℤ) × ℤ)
  dvds : List (((Fin (n + extraVars) → ℤ) × ℤ) × ((Fin (n + extraVars) → ℤ) × ℤ))

private def AffineDivTemplate.IsSolvableAt {n : ℕ} (T : AffineDivTemplate n)
    (R : Type*) [Ring R] (v : Fin n → R) : Prop :=
  ∃ w : Fin T.extraVars → R,
    let x := Fin.append v w
    (∀ eq ∈ T.eqs, ∑ j, eq.1 j • x j + (eq.2 : R) = 0) ∧
    (∀ d ∈ T.dvds,
      (∑ j, d.1.1 j • x j + (d.1.2 : R)) ∣ (∑ j, d.2.1 j • x j + (d.2.2 : R)))

private def liftL {n k₁ k₂ : ℕ} (f : Fin (n + k₁) → ℤ) : Fin (n + (k₁ + k₂)) → ℤ :=
  fun j ↦
    if h : j.val < n then f (Fin.castAdd k₁ ⟨j.val, h⟩)
    else if h1 : j.val < n + k₁ then f (Fin.natAdd n ⟨j.val - n, by omega⟩)
    else 0

private def liftR {n k₁ k₂ : ℕ} (f : Fin (n + k₂) → ℤ) : Fin (n + (k₁ + k₂)) → ℤ :=
  fun j ↦
    if h : j.val < n then f (Fin.castAdd k₂ ⟨j.val, h⟩)
    else if h1 : j.val < n + k₁ then 0
    else f (Fin.natAdd n ⟨j.val - (n + k₁), by omega⟩)

private lemma sum_liftL {R : Type*} [Ring R] {n k₁ k₂ : ℕ}
    (f : Fin (n + k₁) → ℤ) (v : Fin n → R) (w₁ : Fin k₁ → R) (w₂ : Fin k₂ → R) :
    ∑ j : Fin (n + (k₁ + k₂)), liftL f j • Fin.append v (Fin.append w₁ w₂) j =
      ∑ j : Fin (n + k₁), f j • Fin.append v w₁ j := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  have hL : (∑ j : Fin n, liftL (k₂ := k₂) f (Fin.castAdd (k₁ + k₂) j) •
      Fin.append v (Fin.append w₁ w₂) (Fin.castAdd (k₁ + k₂) j)) =
      ∑ j : Fin n, f (Fin.castAdd k₁ j) • Fin.append v w₁ (Fin.castAdd k₁ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [liftL, j.isLt, Fin.append_left]
  have hR1 : (∑ j : Fin k₁, liftL (k₂ := k₂) f (Fin.natAdd n (Fin.castAdd k₂ j)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ j))) =
      ∑ j : Fin k₁, f (Fin.natAdd n j) • Fin.append v w₁ (Fin.natAdd n j) := by
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    simp only [liftL, Fin.val_natAdd, Fin.val_castAdd, Fin.append_right, Fin.append_left]
    split_ifs with h1 h2
    · omega
    · have hsub : (⟨n + j - n, by omega⟩ : Fin k₁) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
      rw [hsub]
    · omega
  have hR2 : (∑ j : Fin k₂, liftL (k₂ := k₂) f (Fin.natAdd n (Fin.natAdd k₁ j)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ j))) = 0 := by
    refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
    have hn1 : ¬ n + (k₁ + j) < n := by omega
    have hn2 : ¬ n + (k₁ + j) < n + k₁ := by omega
    simp [liftL, hn1, hn2]
  rw [hL, hR1, hR2, add_zero]

private lemma sum_liftR {R : Type*} [Ring R] {n k₁ k₂ : ℕ}
    (f : Fin (n + k₂) → ℤ) (v : Fin n → R) (w₁ : Fin k₁ → R) (w₂ : Fin k₂ → R) :
    ∑ j : Fin (n + (k₁ + k₂)), liftR f j • Fin.append v (Fin.append w₁ w₂) j =
      ∑ j : Fin (n + k₂), f j • Fin.append v w₂ j := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  have hL : (∑ j : Fin n, liftR (k₁ := k₁) f (Fin.castAdd (k₁ + k₂) j) •
      Fin.append v (Fin.append w₁ w₂) (Fin.castAdd (k₁ + k₂) j)) =
      ∑ j : Fin n, f (Fin.castAdd k₂ j) • Fin.append v w₂ (Fin.castAdd k₂ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [liftR, j.isLt, Fin.append_left]
  have hR1 : (∑ j : Fin k₁, liftR (k₁ := k₁) f (Fin.natAdd n (Fin.castAdd k₂ j)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.castAdd k₂ j))) = 0 := by
    refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
    have hn1 : ¬ n + j < n := by omega
    have hn2 : n + j < n + k₁ := by omega
    simp [liftR, hn1, hn2]
  have hR2 : (∑ j : Fin k₂, liftR (k₁ := k₁) f (Fin.natAdd n (Fin.natAdd k₁ j)) •
      Fin.append v (Fin.append w₁ w₂) (Fin.natAdd n (Fin.natAdd k₁ j))) =
      ∑ j : Fin k₂, f (Fin.natAdd n j) • Fin.append v w₂ (Fin.natAdd n j) := by
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    simp only [liftR, Fin.val_natAdd, Fin.append_right]
    split_ifs with h1 h2
    · omega
    · omega
    · have hsub : (⟨n + (k₁ + j) - (n + k₁), by omega⟩ : Fin k₂) = ⟨j, hj⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub]
  rw [hL, hR1, hR2, zero_add]

private def AffineDivTemplate.and {n : ℕ} (T₁ T₂ : AffineDivTemplate n) :
    AffineDivTemplate n where
  extraVars := T₁.extraVars + T₂.extraVars
  eqs :=
    (T₁.eqs.map fun eq ↦ (liftL eq.1, eq.2)) ++
    (T₂.eqs.map fun eq ↦ (liftR eq.1, eq.2))
  dvds :=
    (T₁.dvds.map fun d ↦ ((liftL d.1.1, d.1.2), (liftL d.2.1, d.2.2))) ++
    (T₂.dvds.map fun d ↦ ((liftR d.1.1, d.1.2), (liftR d.2.1, d.2.2)))

private lemma AffineDivTemplate.isSolvableAt_and {n : ℕ} (T₁ T₂ : AffineDivTemplate n)
    (R : Type*) [Ring R] (v : Fin n → R) :
    (T₁.and T₂).IsSolvableAt R v ↔ T₁.IsSolvableAt R v ∧ T₂.IsSolvableAt R v := by
  dsimp only [AffineDivTemplate.IsSolvableAt, AffineDivTemplate.and]
  constructor
  · rintro ⟨w, heqs, hdvds⟩
    let w₁ : Fin T₁.extraVars → R := fun j ↦ w (Fin.castAdd T₂.extraVars j)
    let w₂ : Fin T₂.extraVars → R := fun j ↦ w (Fin.natAdd T₁.extraVars j)
    have hw : w = Fin.append w₁ w₂ := by
      ext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp [w₁, w₂]
    rw [hw] at heqs hdvds
    refine ⟨⟨w₁, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩, ⟨w₂, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩⟩
    · have h0 := heqs (liftL eq.1, eq.2)
        (List.mem_append_left _ (List.mem_map_of_mem heq))
      dsimp only at h0; rwa [sum_liftL] at h0
    · have h0 := hdvds ((liftL d.1.1, d.1.2), (liftL d.2.1, d.2.2))
        (List.mem_append_left _ (List.mem_map_of_mem hd))
      dsimp only at h0; rwa [sum_liftL, sum_liftL] at h0
    · have h0 := heqs (liftR eq.1, eq.2)
        (List.mem_append_right _ (List.mem_map_of_mem heq))
      dsimp only at h0; rwa [sum_liftR] at h0
    · have h0 := hdvds ((liftR d.1.1, d.1.2), (liftR d.2.1, d.2.2))
        (List.mem_append_right _ (List.mem_map_of_mem hd))
      dsimp only at h0; rwa [sum_liftR, sum_liftR] at h0
  · rintro ⟨⟨w₁, heq1, hdvd1⟩, ⟨w₂, heq2, hdvd2⟩⟩
    refine ⟨Fin.append w₁ w₂, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩
    · rw [List.mem_append, List.mem_map, List.mem_map] at heq
      rcases heq with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · dsimp only; rw [sum_liftL]; exact heq1 e he
      · dsimp only; rw [sum_liftR]; exact heq2 e he
    · rw [List.mem_append, List.mem_map, List.mem_map] at hd
      rcases hd with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · dsimp only; rw [sum_liftL, sum_liftL]; exact hdvd1 p hp
      · dsimp only; rw [sum_liftR, sum_liftR]; exact hdvd2 p hp

private def finAddOneEquiv (n k : ℕ) : Fin (n + 1 + k) ≃ Fin (n + (k + 1)) :=
  finCongr (by omega)

private def AffineDivTemplate.ex {n : ℕ} (T : AffineDivTemplate (n + 1)) :
    AffineDivTemplate n where
  extraVars := T.extraVars + 1
  eqs := T.eqs.map fun eq ↦ (fun j ↦ eq.1 ((finAddOneEquiv n T.extraVars).symm j), eq.2)
  dvds := T.dvds.map fun d ↦
    ((fun j ↦ d.1.1 ((finAddOneEquiv n T.extraVars).symm j), d.1.2),
     (fun j ↦ d.2.1 ((finAddOneEquiv n T.extraVars).symm j), d.2.2))

private lemma AffineDivTemplate.isSolvableAt_ex {n : ℕ} (T : AffineDivTemplate (n + 1))
    (R : Type*) [Ring R] (v : Fin n → R) :
    T.ex.IsSolvableAt R v ↔ ∃ x : R, T.IsSolvableAt R (Fin.snoc v x) := by
  dsimp only [AffineDivTemplate.IsSolvableAt, AffineDivTemplate.ex]
  let e := finAddOneEquiv n T.extraVars
  have hsum : ∀ (f : Fin (n + 1 + T.extraVars) → ℤ) (w : Fin (T.extraVars + 1) → R),
      ∑ j : Fin (n + (T.extraVars + 1)), f (e.symm j) • Fin.append v w j =
        ∑ i : Fin (n + 1 + T.extraVars), f i • Fin.append v w (e i) := by
    intro f w
    refine Equiv.sum_comp e.symm (fun i : Fin (n + 1 + T.extraVars) ↦
      f i • Fin.append v w (e i)) |>.trans ?_
    simp
  have hvec : ∀ (x : R) (w : Fin T.extraVars → R) (i : Fin (n + 1 + T.extraVars)),
      Fin.append v (Fin.cons x w : Fin (T.extraVars + 1) → R) (e i) =
        Fin.append (Fin.snoc v x) w i := by
    intro x w i
    rcases i with ⟨i, hi⟩
    by_cases h1 : i < n
    · have ha : e ⟨i, hi⟩ = Fin.castAdd (T.extraVars + 1) ⟨i, h1⟩ := by ext; rfl
      have hb : (⟨i, hi⟩ : Fin (n + 1 + T.extraVars)) =
          Fin.castAdd T.extraVars (Fin.castSucc ⟨i, h1⟩) := by ext; rfl
      rw [ha, Fin.append_left, hb, Fin.append_left, Fin.snoc_castSucc]
    · by_cases h2 : i = n
      · subst h2
        have ha : e ⟨i, hi⟩ = Fin.natAdd i (0 : Fin (T.extraVars + 1)) := by
          ext; change i = i + 0; omega
        have hb : (⟨i, hi⟩ : Fin (i + 1 + T.extraVars)) =
            Fin.castAdd T.extraVars (Fin.last i) := by ext; simp
        rw [ha, Fin.append_right, hb, Fin.append_left, Fin.snoc_last]; rfl
      · have hj : i - (n + 1) < T.extraVars := by omega
        have hjn : (i - (n + 1)) + 1 < T.extraVars + 1 := by omega
        have ha : e ⟨i, hi⟩ = Fin.natAdd n ⟨(i - (n + 1)) + 1, hjn⟩ := by
          ext; change i = n + ((i - (n + 1)) + 1); omega
        have hb : (⟨i, hi⟩ : Fin (n + 1 + T.extraVars)) =
            Fin.natAdd (n + 1) ⟨i - (n + 1), hj⟩ := by ext; simp; omega
        rw [ha, Fin.append_right, hb, Fin.append_right]; rfl
  constructor
  · rintro ⟨w, heqs, hdvds⟩
    let x : R := w 0
    let w' : Fin T.extraVars → R := fun j ↦ w j.succ
    have hcons : (Fin.cons x w' : Fin (T.extraVars + 1) → R) = w := by
      ext j; refine Fin.cases rfl (fun k ↦ rfl) j
    refine ⟨x, w', fun eq heq ↦ ?_, fun d hd ↦ ?_⟩
    · have h0 := heqs (fun j ↦ eq.1 (e.symm j), eq.2) (List.mem_map_of_mem heq)
      dsimp only at h0
      rw [hsum, ← hcons] at h0
      simpa [hvec x w'] using h0
    · have h0 := hdvds ((fun j ↦ d.1.1 (e.symm j), d.1.2),
          (fun j ↦ d.2.1 (e.symm j), d.2.2)) (List.mem_map_of_mem hd)
      dsimp only at h0
      rw [hsum, hsum, ← hcons] at h0
      simpa [hvec x w'] using h0
  · rintro ⟨x, w', heqs, hdvds⟩
    refine ⟨(Fin.cons x w' : Fin (T.extraVars + 1) → R), fun eq heq ↦ ?_, fun d hd ↦ ?_⟩
    · rw [List.mem_map] at heq
      obtain ⟨eq₀, heq₀, rfl⟩ := heq
      dsimp only; rw [hsum]
      simpa [hvec x w'] using heqs eq₀ heq₀
    · rw [List.mem_map] at hd
      obtain ⟨d₀, hd₀, rfl⟩ := hd
      dsimp only; rw [hsum, hsum]
      simpa [hvec x w'] using hdvds d₀ hd₀

private def dnfTemplates :
    ∀ {n : ℕ}, Language.addDvd.BoundedFormula Empty n → List (AffineDivTemplate n)
  | _, .falsum => []
  | _, .equal t₁ t₂ =>
    let a := affineOfAddDvdTerm t₁
    let b := affineOfAddDvdTerm t₂
    [⟨0, [(a.1 - b.1, a.2 - b.2)], []⟩]
  | _, .rel AddDvdRel.dvd ts =>
    let a := affineOfAddDvdTerm (ts 0)
    let b := affineOfAddDvdTerm (ts 1)
    [⟨0, [], [(a, b)]⟩]
  | _, .imp a b =>
    match a with
    | .falsum =>
      match b with
      | .falsum => [⟨0, [], []⟩]
      | _ => []
    | .imp φ₁ r =>
      match r with
      | .falsum => dnfTemplates φ₁ ++ dnfTemplates b
      | .imp φ₂ .falsum =>
        match b with
        | .falsum => (dnfTemplates φ₁).flatMap fun T₁ ↦ (dnfTemplates φ₂).map fun T₂ ↦ T₁.and T₂
        | _ => []
      | _ => []
    | .all (.imp φ .falsum) =>
      match b with
      | .falsum => (dnfTemplates φ).map AffineDivTemplate.ex
      | _ => []
    | _ => []
  | _, .all _ => []

private lemma dnfTemplates_top {n : ℕ} :
    dnfTemplates (⊤ : Language.addDvd.BoundedFormula Empty n) = [⟨0, [], []⟩] := rfl

private lemma dnfTemplates_inf {n : ℕ} (φ₁ φ₂ : Language.addDvd.BoundedFormula Empty n) :
    dnfTemplates (φ₁ ⊓ φ₂) =
      (dnfTemplates φ₁).flatMap fun T₁ ↦ (dnfTemplates φ₂).map fun T₂ ↦ T₁.and T₂ := rfl

private lemma dnfTemplates_sup {n : ℕ} (φ₁ φ₂ : Language.addDvd.BoundedFormula Empty n) :
    dnfTemplates (φ₁ ⊔ φ₂) = dnfTemplates φ₁ ++ dnfTemplates φ₂ := rfl

private lemma dnfTemplates_ex {n : ℕ} (φ : Language.addDvd.BoundedFormula Empty (n + 1)) :
    dnfTemplates φ.ex = (dnfTemplates φ).map AffineDivTemplate.ex := rfl

private lemma sum_append_fin_zero {R : Type*} [Ring R] {n : ℕ} (f : Fin (n + 0) → ℤ)
    (v : Fin n → R) (w : Fin 0 → R) :
    (∑ j : Fin (n + 0), f j • Fin.append v w j) = ∑ j : Fin n, f j • v j := by
  have hap : Fin.append v w = v := by
    ext i; change Fin.append v w (Fin.castAdd 0 i) = v i; rw [Fin.append_left]
  rw [hap]; rfl

private lemma realize_iff_exists_mem_dnfTemplates {R : Type*} [Ring R] :
    ∀ {n : ℕ} {φ : Language.addDvd.BoundedFormula Empty n},
      φ.IsPositiveExistential → ∀ v : Fin n → R,
        φ.Realize Empty.elim v ↔ ∃ T ∈ dnfTemplates φ, T.IsSolvableAt R v := by
  intro n φ hφ
  induction hφ with
  | bot => intro v; simp [dnfTemplates]
  | top =>
    intro v
    rw [BoundedFormula.realize_top, dnfTemplates_top]
    exact ⟨fun _ ↦ ⟨⟨0, [], []⟩, by simp, ⟨Fin.elim0, by simp, by simp⟩⟩, fun _ ↦ trivial⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      intro v
      rw [show dnfTemplates (t₁ =' t₂) =
          [⟨0, [((affineOfAddDvdTerm t₁).1 - (affineOfAddDvdTerm t₂).1,
            (affineOfAddDvdTerm t₁).2 - (affineOfAddDvdTerm t₂).2)], []⟩] from rfl,
        BoundedFormula.realize_bdEqual]
      simp only [List.mem_singleton, exists_eq_left, AffineDivTemplate.IsSolvableAt]
      have hsub : t₁.realize (Sum.elim Empty.elim v) - t₂.realize (Sum.elim Empty.elim v) =
          ∑ j, ((affineOfAddDvdTerm t₁).1 - (affineOfAddDvdTerm t₂).1) j • v j +
            (((affineOfAddDvdTerm t₁).2 - (affineOfAddDvdTerm t₂).2 : ℤ) : R) := by
        rw [realize_affineOfAddDvdTerm, realize_affineOfAddDvdTerm]
        have hlin : (∑ j, ((affineOfAddDvdTerm t₁).1 - (affineOfAddDvdTerm t₂).1) j • v j) =
            (∑ j, (affineOfAddDvdTerm t₁).1 j • v j) -
              ∑ j, (affineOfAddDvdTerm t₂).1 j • v j := by
          simp_rw [Pi.sub_apply, sub_zsmul]
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
        rw [hlin, Int.cast_sub]; abel
      constructor
      · intro h
        refine ⟨Fin.elim0, fun eq heq ↦ ?_, fun _ hmem ↦ (List.not_mem_nil hmem).elim⟩
        obtain rfl := heq
        dsimp only; rw [sum_append_fin_zero, ← hsub, h, sub_self]
      · rintro ⟨w, heqs, _⟩
        have hw := heqs _ rfl
        dsimp only at hw; rw [sum_append_fin_zero, ← hsub, sub_eq_zero] at hw; exact hw
    | rel r ts =>
      cases r
      intro v
      rw [show dnfTemplates (Relations.boundedFormula AddDvdRel.dvd ts) =
          [⟨0, [], [(affineOfAddDvdTerm (ts 0), affineOfAddDvdTerm (ts 1))]⟩] from rfl]
      simp only [List.mem_singleton, exists_eq_left, AffineDivTemplate.IsSolvableAt]
      change (ts 0).realize (Sum.elim Empty.elim v) ∣ (ts 1).realize (Sum.elim Empty.elim v) ↔ _
      constructor
      · intro hdvd
        refine ⟨Fin.elim0, fun _ hmem ↦ (List.not_mem_nil hmem).elim, fun d hd ↦ ?_⟩
        obtain rfl := hd
        dsimp only; rw [sum_append_fin_zero, sum_append_fin_zero,
          ← realize_affineOfAddDvdTerm, ← realize_affineOfAddDvdTerm]; exact hdvd
      · rintro ⟨w, _, hdvds⟩
        have hw := hdvds _ rfl
        dsimp only at hw; rw [sum_append_fin_zero, sum_append_fin_zero,
          ← realize_affineOfAddDvdTerm, ← realize_affineOfAddDvdTerm] at hw; exact hw
  | @inf k ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    intro v
    rw [BoundedFormula.realize_inf, dnfTemplates_inf, ih₁ v, ih₂ v]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨T₁, hT₁, hS₁⟩, ⟨T₂, hT₂, hS₂⟩⟩
      exact ⟨T₁.and T₂, ⟨T₁, hT₁, T₂, hT₂, rfl⟩,
        (AffineDivTemplate.isSolvableAt_and T₁ T₂ R v).2 ⟨hS₁, hS₂⟩⟩
    · rintro ⟨_, ⟨T₁, hT₁, T₂, hT₂, rfl⟩, hS⟩
      obtain ⟨hS₁, hS₂⟩ := (AffineDivTemplate.isSolvableAt_and T₁ T₂ R v).1 hS
      exact ⟨⟨T₁, hT₁, hS₁⟩, ⟨T₂, hT₂, hS₂⟩⟩
  | @sup k ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    intro v
    rw [BoundedFormula.realize_sup, dnfTemplates_sup, ih₁ v, ih₂ v]
    constructor
    · rintro (⟨T, hT, hS⟩ | ⟨T, hT, hS⟩)
      · exact ⟨T, List.mem_append_left _ hT, hS⟩
      · exact ⟨T, List.mem_append_right _ hT, hS⟩
    · rintro ⟨T, hT, hS⟩
      rcases List.mem_append.mp hT with hT₁ | hT₂
      · exact Or.inl ⟨T, hT₁, hS⟩
      · exact Or.inr ⟨T, hT₂, hS⟩
  | @ex k ψ _ ih =>
    intro v
    rw [BoundedFormula.realize_ex, dnfTemplates_ex]
    simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨T, hT, hS⟩ := (ih (Fin.snoc v x)).1 hx
      exact ⟨T.ex, ⟨T, hT, rfl⟩, (AffineDivTemplate.isSolvableAt_ex T R v).2 ⟨x, hS⟩⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, hS⟩
      obtain ⟨x, hx⟩ := (AffineDivTemplate.isSolvableAt_ex T R v).1 hS
      exact ⟨x, (ih (Fin.snoc v x)).2 ⟨T, hT, hx⟩⟩

private def AffineDivTemplate.toLinearDivSystem (T : AffineDivTemplate 1) : LinearDivSystem :=
  (T.eqs.map (fun eq ↦ (List.ofFn eq.1, eq.2)),
    T.dvds.map (fun d ↦ ((List.ofFn d.1.1, d.1.2), (List.ofFn d.2.1, d.2.2))))

private lemma AffineDivTemplate.isSolvable_fixFirstVarNat_iff (T : AffineDivTemplate 1)
    {R : Type*} [Ring R] (e : ℕ) :
    (T.toLinearDivSystem.fixFirstVarNat e).IsSolvable R ↔ T.IsSolvableAt R ![(e : R)] := by
  rw [LinearDivSystem.isSolvable_fixFirstVarNat_iff]
  dsimp only [AffineDivTemplate.toLinearDivSystem, AffineDivTemplate.IsSolvableAt]
  have hsum : ∀ (f : Fin (1 + T.extraVars) → ℤ) (x : ℕ → R),
      (∑ i : Fin (List.ofFn f).length, (List.ofFn f)[i] • x i.val) =
        ∑ j : Fin (1 + T.extraVars), f j • x j.val := fun f x ↦ by
    let q : Fin (1 + T.extraVars) ≃ Fin (List.ofFn f).length := finCongr List.length_ofFn.symm
    refine (Equiv.sum_comp q (fun i : Fin (List.ofFn f).length ↦
      (List.ofFn f)[i] • x i.val)).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hj : (List.ofFn f)[(q j).val] = f j := by simp [q]
    change (List.ofFn f)[(q j).val] • x (q j).val = f j • x j.val
    rw [hj]; rfl
  constructor
  · rintro ⟨x, hx0, heqs, hdvds⟩
    let w : Fin T.extraVars → R := fun k ↦ x (1 + k.val)
    have hxj : ∀ j : Fin (1 + T.extraVars), x j.val = Fin.append ![(e : R)] w j := fun j ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
      · fin_cases i
        change x 0 = Fin.append ![(e : R)] w (Fin.castAdd T.extraVars 0)
        rw [Fin.append_left, hx0]; rfl
      · change x (1 + k.val) = Fin.append ![(e : R)] w (Fin.natAdd 1 k)
        rw [Fin.append_right]
    refine ⟨w, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩
    · have h0 := heqs (List.ofFn eq.1, eq.2) (List.mem_map_of_mem heq)
      dsimp only at h0; rw [hsum] at h0; simpa [hxj] using h0
    · have h0 := hdvds ((List.ofFn d.1.1, d.1.2), (List.ofFn d.2.1, d.2.2))
        (List.mem_map_of_mem hd)
      dsimp only at h0; rw [hsum, hsum] at h0; simpa [hxj] using h0
  · rintro ⟨w, heqs, hdvds⟩
    let x : ℕ → R := fun i ↦
      if hi : i < 1 + T.extraVars then Fin.append ![(e : R)] w ⟨i, hi⟩ else 0
    have hxj : ∀ j : Fin (1 + T.extraVars), x j.val = Fin.append ![(e : R)] w j := fun j ↦ by
      dsimp only [x]; split_ifs with hlt <;> [rfl; exact absurd j.isLt hlt]
    have hx0 : x 0 = (e : R) := by
      have h0 : (⟨0, by omega⟩ : Fin (1 + T.extraVars)) = Fin.castAdd T.extraVars 0 := by
        ext; rfl
      simpa [h0, Fin.append_left] using hxj (Fin.castAdd T.extraVars 0)
    refine ⟨x, hx0, fun eq heq ↦ ?_, fun d hd ↦ ?_⟩
    · obtain ⟨eq₀, heq₀, rfl⟩ := List.mem_map.mp heq
      dsimp only; rw [hsum]; simpa [hxj] using heqs eq₀ heq₀
    · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
      dsimp only; rw [hsum, hsum]; simpa [hxj] using hdvds d₀ hd₀

end AffineDivDNF

private lemma computablePred_exists_mem_fixFirstVarNat {R : Type*} [Ring R]
    (h_one : ∀ sys : LinearDivSystem,
      ComputablePred fun e : ℕ ↦ (sys.fixFirstVarNat e).IsSolvable R)
    (l : List (AffineDivTemplate 1)) :
    ComputablePred fun e : ℕ ↦ ∃ T ∈ l, (T.toLinearDivSystem.fixFirstVarNat e).IsSolvable R := by
  induction l with
  | nil =>
    exact ComputablePred.computable_iff.mpr
      ⟨fun _ ↦ false, Computable.const false, funext fun e ↦ propext (by simp)⟩
  | cons T l ih =>
    obtain ⟨fT, hfT, hpT⟩ := ComputablePred.computable_iff.mp (h_one T.toLinearDivSystem)
    obtain ⟨fL, hfL, hpL⟩ := ComputablePred.computable_iff.mp ih
    refine ComputablePred.computable_iff.mpr
      ⟨fun e ↦ cond (fT e) true (fL e), hfT.cond (Computable.const true) hfL,
        funext fun e ↦ propext ?_⟩
    have hT' : (T.toLinearDivSystem.fixFirstVarNat e).IsSolvable R = (fT e : Prop) :=
      congrFun hpT e
    have hL' : (∃ T' ∈ l, (T'.toLinearDivSystem.fixFirstVarNat e).IsSolvable R) = (fL e : Prop) :=
      congrFun hpL e
    simp only [List.mem_cons, exists_eq_or_imp, hT', hL']
    cases fT e <;> simp

private lemma false_of_posExist_fixFirstVarNat {R : Type*} [CommRing R] [Ring.CompatibleRing R]
    [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1})
    (h_one : ∀ sys : LinearDivSystem,
      ComputablePred fun e : ℕ ↦ (sys.fixFirstVarNat e).IsSolvable R) : False := by
  obtain ⟨m, P, hP_undec⟩ := MvPolynomial.not_computablePred_exists_eval_int_eq_zero
  have hS_ring := posExistDefinable_diophSet (R := R) hZ P
  have hS_addDvd : (∅ : Set R).PosExistDefinable₁ Language.addDvd
      {r : R | ∃ y : Fin m → R, (∀ j, y j ∈ Set.range (Int.cast : ℤ → R)) ∧
        MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim ![r] y) P = 0} :=
    posExistDefinable₁_addDvd_of_ring hmul hS_ring
  obtain ⟨ψ, hψ_pe, hψ_set⟩ := Set.empty_posExistDefinable₁_iff.mp hS_addDvd
  let ψ' : Language.addDvd.BoundedFormula Empty 1 :=
    BoundedFormula.relabel (fun _ ↦ (.inr 0 : Empty ⊕ Fin 1)) ψ
  have hψ'_pe : ψ'.IsPositiveExistential := hψ_pe.relabel _
  have hψ'_real : ∀ e : ℕ, ψ'.Realize Empty.elim ![(e : R)] ↔ ψ.Realize ![(e : R)] := fun e ↦ by
    dsimp only [ψ']
    rw [BoundedFormula.realize_relabel]
    have h1 : (Sum.elim Empty.elim ((![(e : R)] : Fin 1 → R) ∘ Fin.castAdd 0) ∘
        fun _ : Fin 1 ↦ (.inr 0 : Empty ⊕ Fin 1)) = ![(e : R)] := by
      ext i; fin_cases i; rfl
    have h2 : ((![(e : R)] : Fin 1 → R) ∘ Fin.natAdd 1 : Fin 0 → R) = default :=
      Subsingleton.elim _ _
    change BoundedFormula.Realize ψ _ ((![(e : R)] : Fin 1 → R) ∘ Fin.natAdd 1) ↔
      BoundedFormula.Realize ψ ![(e : R)] default
    rw [h1, h2]
  let L : List (AffineDivTemplate 1) := dnfTemplates ψ'
  refine hP_undec ((computablePred_exists_mem_fixFirstVarNat h_one L).of_eq fun e ↦ ?_)
  have hmem : ψ'.Realize Empty.elim ![(e : R)] ↔
      ∃ y : Fin m → ℤ, MvPolynomial.eval (Sum.elim ![(e : ℤ)] y) P = 0 := by
    rw [hψ'_real e, ← hψ_set (e : R)]; exact mem_diophSet_natCast_iff P e
  rw [← hmem]
  have hd := realize_iff_exists_mem_dnfTemplates (R := R) hψ'_pe ![(e : R)]
  refine (exists_congr fun T ↦ and_congr_right fun _ ↦
    T.isSolvable_fixFirstVarNat_iff e).trans hd.symm

private lemma false_of_conjDefinable_fixFirstVarNat {R : Type*} [CommRing R] [IsDomain R]
    [Ring.CompatibleRing R] [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1})
    (h_one : ∀ sys : LinearDivSystem,
      ComputablePred fun e : ℕ ↦ (sys.fixFirstVarNat e).IsSolvable R) : False := by
  obtain ⟨m, P, hP_undec⟩ := MvPolynomial.not_computablePred_exists_eval_int_eq_zero
  have hS_ring := posExistDefinable_diophSet (R := R) hZ P
  obtain ⟨k, eqs, dvds, hconj⟩ := ConjDefinable.of_ring_posExistDefinable hmul hS_ring
  let T : AffineDivTemplate 1 := ⟨k, eqs, dvds⟩
  refine hP_undec ((h_one T.toLinearDivSystem).of_eq fun e ↦ ?_)
  rw [T.isSolvable_fixFirstVarNat_iff e]
  have h0 : (∃ y : Fin m → R, (∀ j : Fin m, y j ∈ Set.range (Int.cast : ℤ → R)) ∧
      MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim ![(e : R)] y) P = 0) ↔
      T.IsSolvableAt R ![(e : R)] := hconj ![(e : R)]
  rw [← mem_diophSet_natCast_iff (R := R) P e]
  exact h0.symm

namespace LinearDivSystem

/-- **Undecidability of pure-conjunctive linear equation–divisibility systems (multiplication
hypothesis)**: if `ℤ` is parameter-free positive-existentially definable in `(R, Language.ring)` and
multiplication is parameter-free positive-existentially definable in `(R, Language.addDvd)`, then
solvability of `LinearDivSystem`s over `R` is undecidable (`¬ ComputablePred`). -/
theorem not_computablePred_isSolvable (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    ¬ ComputablePred (LinearDivSystem.IsSolvable R) := fun hcomp ↦
  false_of_posExist_fixFirstVarNat hZ hmul fun sys ↦
    ComputablePred.computable_of_manyOneReducible
      ⟨fun e ↦ sys.fixFirstVarNat e, (LinearDivSystem.primrec_fixFirstVarNat sys).to_comp,
        fun _ ↦ Iff.rfl⟩ hcomp

/-- **Undecidability of pure-conjunctive linear equation–divisibility systems (squaring
hypothesis)**: for `[IsAddTorsionFree R]` commutative rings, positive-existential definability of
`ℤ` in `Language.ring` and of squaring in `Language.addDvd` implies undecidability of
`LinearDivSystem.IsSolvable R`. -/
theorem not_computablePred_isSolvable_of_sq (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [CharZero R] [IsAddTorsionFree R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hsq : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2}) :
    ¬ ComputablePred (LinearDivSystem.IsSolvable R) :=
  not_computablePred_isSolvable R hZ
    (empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree hsq)

/-- Conjunctive-definability formulation of `not_computablePred_isSolvable`. -/
theorem not_computablePred_isSolvable_of_conjDefinable (R : Type*) [CommRing R] [IsDomain R]
    [Ring.CompatibleRing R] [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    ¬ ComputablePred (LinearDivSystem.IsSolvable R) := fun hcomp ↦
  false_of_conjDefinable_fixFirstVarNat hZ hmul fun sys ↦
    ComputablePred.computable_of_manyOneReducible
      ⟨fun e ↦ sys.fixFirstVarNat e, (LinearDivSystem.primrec_fixFirstVarNat sys).to_comp,
        fun _ ↦ Iff.rfl⟩ hcomp

end LinearDivSystem

/-- **Undecidability of compiled linear equation–divisibility sentences (`linearDivTheory`,
multiplication hypothesis)**: under the hypotheses of `not_computablePred_isSolvable`,
the Gödel code set `theoryCodes Language.addDvd (linearDivTheory R)` is not computable. -/
theorem not_computablePred_linearDivTheory (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : (∅ : Set R).PosExistDefinable₃ Language.addDvd
      {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    ¬ ComputablePred (theoryCodes Language.addDvd (linearDivTheory R)) := fun hcomp ↦
  false_of_posExist_fixFirstVarNat hZ hmul fun sys ↦
    ComputablePred.computable_of_manyOneReducible
      ⟨fun e ↦ encodeSentence (L := Language.addDvd)
          (LinearDivSystem.toAddDvdSentence (sys.fixFirstVarNat e)),
        (LinearDivSystem.primrec_encodeSentence_toAddDvdSentence_fixFirstVarNat sys).to_comp,
        fun _e ↦ ((theoryCodes_encodeSentence_iff (linearDivTheory R) _).trans
          (toAddDvdSentence_mem_linearDivTheory_iff R _)).symm⟩ hcomp

/-- Squaring variant of `not_computablePred_linearDivTheory` for `[IsAddTorsionFree R]`
commutative rings. -/
theorem not_computablePred_linearDivTheory_of_sq (R : Type*) [CommRing R] [Ring.CompatibleRing R]
    [CharZero R] [IsAddTorsionFree R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hsq : (∅ : Set R).PosExistDefinable₂ Language.addDvd {p : R × R | p.2 = p.1 ^ 2}) :
    ¬ ComputablePred (theoryCodes Language.addDvd (linearDivTheory R)) :=
  not_computablePred_linearDivTheory R hZ
    (empty_posExistDefinable₃_mul_of_sq_of_isAddTorsionFree hsq)

/-- Conjunctive-definability formulation of `not_computablePred_linearDivTheory`. -/
theorem not_computablePred_linearDivTheory_of_conjDefinable (R : Type*) [CommRing R] [IsDomain R]
    [Ring.CompatibleRing R] [CharZero R]
    (hZ : (∅ : Set R).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → R)))
    (hmul : ConjDefinable₃ {t : R × R × R | t.2.2 = t.1 * t.2.1}) :
    ¬ ComputablePred (theoryCodes Language.addDvd (linearDivTheory R)) := fun hcomp ↦
  false_of_conjDefinable_fixFirstVarNat hZ hmul fun sys ↦
    ComputablePred.computable_of_manyOneReducible
      ⟨fun e ↦ encodeSentence (L := Language.addDvd)
          (LinearDivSystem.toAddDvdSentence (sys.fixFirstVarNat e)),
        (LinearDivSystem.primrec_encodeSentence_toAddDvdSentence_fixFirstVarNat sys).to_comp,
        fun _e ↦ ((theoryCodes_encodeSentence_iff (linearDivTheory R) _).trans
          (toAddDvdSentence_mem_linearDivTheory_iff R _)).symm⟩ hcomp

end FirstOrder.AddDvd

end
