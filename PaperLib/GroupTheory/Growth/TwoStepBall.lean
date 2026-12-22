module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.Growth.TwoStepModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuous Piecewise-Ray Balls and Discrete-Continuous Sandwich in Step-$\le 2$ Models

This module defines the continuous piecewise-ray ball `contBall` in a symmetric 2-step Lie model
`TwoStepLaw a b`, proves bounded-piece realization (at most $k(b+1)$ pieces) by linear-algebraic
pivoting and compactness of `contBall`, and establishes the constant-width discrete-continuous
sandwich via exact step-2 central commutator block insertion.

## Main declarations

* `PaperLib.GroupTheory.Growth.evalCont`, `PaperLib.GroupTheory.Growth.contCost`,
  `PaperLib.GroupTheory.Growth.contBall`: continuous piecewise-ray evaluation, cost, and ball.
* `PaperLib.GroupTheory.Growth.isCompact_contBall`: compactness of `contBall`.
* `PaperLib.GroupTheory.Growth.mem_contBall_of_mem_wordBall`: discrete ball lies in continuous ball.
* `PaperLib.GroupTheory.Growth.exists_wordBall_of_contBall`: constant-width reverse sandwich.

## References

- M. Stoll, *On the asymptotics of the growth of 2-step nilpotent groups*,
  J. London Math. Soc. (2) 58(1) (1998), 38–48.
- E. Breuillard and E. Le Donne, *On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry*, Proc. Natl. Acad. Sci. USA 110(48) (2013), 19220–19226.
-/

public section

open scoped BigOperators Pointwise commutatorElement

namespace PaperLib.GroupTheory.Growth

section ContinuousBall

/-! ### Part A: Continuous Piecewise-Ray Balls and Bounded-Piece Realization -/

/-- Evaluation of a piecewise-ray list `[(i_1, t_1), ..., (i_m, t_m)]` in `TwoStepLaw a b`. -/
@[expose] noncomputable def evalCont {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ))
    (l : List (Fin k × ℝ)) : (Fin a → ℝ) × (Fin b → ℝ) :=
  L.listProd (l.map fun p ↦ (p.2 • e p.1, p.2 • z p.1))

/-- Total parameter cost `∑ t_j` of a piecewise-ray list. -/
@[expose] def contCost {k : ℕ} (l : List (Fin k × ℝ)) : ℝ :=
  (l.map Prod.snd).sum

/-- Continuous piecewise-ray ball of radius `R` in `TwoStepLaw a b`. -/
@[expose] def contBall {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ)) (R : ℝ) :
    Set ((Fin a → ℝ) × (Fin b → ℝ)) :=
  {x | ∃ l : List (Fin k × ℝ), (∀ p ∈ l, 0 ≤ p.2) ∧ contCost l ≤ R ∧ evalCont L e z l = x}

/-- Definitional equation for `contCost`. -/
theorem contCost_def {k : ℕ} (l : List (Fin k × ℝ)) :
    contCost l = (l.map Prod.snd).sum := rfl

/-- Cost of the empty piecewise-ray list is `0`. -/
@[simp] theorem contCost_nil {k : ℕ} : contCost ([] : List (Fin k × ℝ)) = 0 := rfl

/-- Cost of a cons piecewise-ray list. -/
@[simp] theorem contCost_cons {k : ℕ} (p : Fin k × ℝ) (l : List (Fin k × ℝ)) :
    contCost (p :: l) = p.2 + contCost l := rfl

@[simp] theorem evalCont_nil {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ)) :
    evalCont L e z [] = (0, 0) := rfl

@[simp] theorem evalCont_cons {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ))
    (p : Fin k × ℝ) (l : List (Fin k × ℝ)) :
    evalCont L e z (p :: l) = L.mul (p.2 • e p.1, p.2 • z p.1) (evalCont L e z l) := rfl

@[simp] theorem evalCont_append {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ))
    (l₁ l₂ : List (Fin k × ℝ)) :
    evalCont L e z (l₁ ++ l₂) = L.mul (evalCont L e z l₁) (evalCont L e z l₂) := by
  simp [evalCont, List.map_append, L.listProd_append]

@[simp] theorem contCost_append {k : ℕ} (l₁ l₂ : List (Fin k × ℝ)) :
    contCost (l₁ ++ l₂) = contCost l₁ + contCost l₂ := by
  simp [contCost, List.map_append, List.sum_append]

theorem evalCont_fst {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ))
    (l : List (Fin k × ℝ)) :
    (evalCont L e z l).1 = ∑ p : Fin l.length, (l.get p).2 • e (l.get p).1 := by
  induction l with
  | nil => simp [evalCont_nil]
  | cons x xs ih =>
    rw [evalCont_cons, TwoStepLaw.mul_def, ih]
    simp [Fin.sum_univ_succ]

theorem evalCont_snd {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ))
    (l : List (Fin k × ℝ)) :
    (evalCont L e z l).2 =
      (∑ p : Fin l.length, (l.get p).2 • z (l.get p).1) +
        (1 / 2 : ℝ) • ∑ p : Fin l.length, ∑ q : Fin l.length,
          if p < q then ((l.get p).2 * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
          else 0 := by
  induction l with
  | nil => simp [evalCont_nil]
  | cons x xs ih =>
    rw [evalCont_cons, TwoStepLaw.mul_def, ih, evalCont_fst]
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem]
    have h0 : ∀ q : Fin xs.length, (0 : Fin (xs.length + 1)) < q.succ := fun q ↦ Fin.succ_pos q
    have hnot0 : ∀ p : Fin xs.length, ¬ p.succ < (0 : Fin (xs.length + 1)) := fun p ↦ by simp
    simp only [lt_irrefl, ↓reduceIte, h0, hnot0, Fin.succ_lt_succ_iff, zero_add,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    have hω : L.ω (x.2 • e x.1) (∑ q : Fin xs.length, xs[q.val].2 • e xs[q.val].1) =
        ∑ q : Fin xs.length, (x.2 * xs[q.val].2) • L.ω (e x.1) (e xs[q.val].1) := by
      simp only [map_sum, map_smul, LinearMap.smul_apply, smul_smul]
      refine Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]
    rw [hω, smul_add]
    abel

theorem contCost_eq_sum {k : ℕ} (l : List (Fin k × ℝ)) :
    contCost l = ∑ p : Fin l.length, (l.get p).2 := by
  induction l with
  | nil => simp [contCost]
  | cons x xs ih =>
    simp only [contCost, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [Fin.sum_univ_succ]

private lemma length_filter_lt_of_exists {α : Type*} (p : α → Bool) :
    ∀ l : List α, (∃ x ∈ l, p x = false) → (l.filter p).length < l.length
  | [], ⟨_, hx, _⟩ => (List.not_mem_nil hx).elim
  | x :: xs, ⟨y, hy, hpy⟩ => by
    rcases List.mem_cons.mp hy with rfl | hys
    · simp only [List.filter_cons, hpy, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le p xs)
    · have ih := length_filter_lt_of_exists p xs ⟨y, hys, hpy⟩
      cases hpx : p x
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons]
        omega

private lemma filter_ne_zero_evalCont {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ))
    (l : List (Fin k × ℝ)) :
    evalCont L e z (l.filter fun p ↦ decide (p.2 ≠ 0)) = evalCont L e z l ∧
      contCost (l.filter fun p ↦ decide (p.2 ≠ 0)) = contCost l := by
  induction l with
  | nil => simp [evalCont_nil, contCost]
  | cons x xs ih =>
    by_cases hx : x.2 = 0
    · refine ⟨?_, ?_⟩
      · simp only [List.filter_cons, hx, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, ih.1, evalCont_cons, zero_smul, L.zero_mul]
      · simp only [List.filter_cons, hx, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, contCost, List.map_cons, List.sum_cons, zero_add]
        exact ih.2
    · refine ⟨?_, ?_⟩
      · simp only [List.filter_cons, hx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          evalCont_cons, ih.1]
      · simp only [List.filter_cons, hx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          contCost, List.map_cons, List.sum_cons]
        rw [show (List.map Prod.snd (List.filter (fun p : Fin k × ℝ ↦ decide (p.2 ≠ 0)) xs)).sum =
            (List.map Prod.snd xs).sum from ih.2]

/-- **Bounded-piece realization**: every element of `contBall L e z R` is represented by a list
of length at most `k * (b + 1)` with nonnegative weights summing to at most `R`. -/
theorem exists_bounded_pieces {a b k : ℕ} (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ))
    (l : List (Fin k × ℝ)) (hnn : ∀ p ∈ l, 0 ≤ p.2) :
    ∃ l' : List (Fin k × ℝ), l'.length ≤ k * (b + 1) ∧
      (∀ p ∈ l', 0 ≤ p.2) ∧ contCost l' = contCost l ∧ evalCont L e z l' = evalCont L e z l := by
  classical
  suffices h : ∀ n : ℕ, ∀ l : List (Fin k × ℝ), l.length = n → (∀ p ∈ l, 0 ≤ p.2) →
      ∃ l' : List (Fin k × ℝ), l'.length ≤ k * (b + 1) ∧
        (∀ p ∈ l', 0 ≤ p.2) ∧ contCost l' = contCost l ∧ evalCont L e z l' = evalCont L e z l from
    h l.length l rfl hnn
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hnn
    by_cases hsmall : l.length ≤ k * (b + 1)
    · exact ⟨l, hsmall, hnn, rfl, rfl⟩
    · by_cases hzero : ∃ p ∈ l, p.2 = 0
      · let l₁ := l.filter fun p ↦ decide (p.2 ≠ 0)
        have hlt : l₁.length < n := by
          rw [← hlen]
          exact length_filter_lt_of_exists _ l (by
            obtain ⟨p, hp, hp0⟩ := hzero; exact ⟨p, hp, by simp [hp0]⟩)
        have hnn₁ : ∀ p ∈ l₁, 0 ≤ p.2 := fun p hp ↦ hnn p (List.mem_of_mem_filter hp)
        have hfilt := filter_ne_zero_evalCont L e z l
        obtain ⟨l', hl'len, hl'nn, hl'cost, hl'eval⟩ := ih l₁.length hlt l₁ rfl hnn₁
        exact ⟨l', hl'len, hl'nn, hl'cost.trans hfilt.2, hl'eval.trans hfilt.1⟩
      · push Not at hzero
        have hpos : ∀ p : Fin l.length, 0 < (l.get p).2 := fun p ↦
          lt_of_le_of_ne (hnn _ (List.get_mem l p)) (Ne.symm (hzero _ (List.get_mem l p)))
        -- Pigeonhole: some generator c : Fin k occurs at least b + 2 times in l
        have hcard_gt : k * (b + 1) < (Finset.univ : Finset (Fin l.length)).card := by
          simpa using lt_of_not_ge hsmall
        have hsum_fib : ∑ c : Fin k,
            ((Finset.univ : Finset (Fin l.length)).filter fun p ↦ (l.get p).1 = c).card =
            (Finset.univ : Finset (Fin l.length)).card := by
          simpa using (Finset.card_eq_sum_card_fiberwise
            (f := fun p : Fin l.length ↦ (l.get p).1)
            (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
        have hex_c : ∃ c : Fin k, b + 1 <
            ((Finset.univ : Finset (Fin l.length)).filter fun p ↦ (l.get p).1 = c).card := by
          by_contra! hall
          have hle : ∑ c : Fin k,
              ((Finset.univ : Finset (Fin l.length)).filter fun p ↦ (l.get p).1 = c).card ≤
              k * (b + 1) := by
            calc _ ≤ ∑ _c : Fin k, (b + 1) := Finset.sum_le_sum fun c _ ↦ hall c
              _ = k * (b + 1) := by simp
          omega
        obtain ⟨c, hc_gt⟩ := hex_c
        set J : Finset (Fin l.length) := Finset.univ.filter fun p ↦ (l.get p).1 = c
        -- Define the linear map F : (J → ℝ) →ₗ[ℝ] (ℝ × (Fin b → ℝ)) capturing the linear variation
        -- of (contCost, evalCont.2) when perturbing positions in J.
        let coeff (p : Fin l.length) : Fin b → ℝ :=
          z c + (1 / 2 : ℝ) •
            ((∑ q : Fin l.length, if p < q then (l.get q).2 • L.ω (e c) (e (l.get q).1) else 0) -
             (∑ q : Fin l.length, if q < p then (l.get q).2 • L.ω (e c) (e (l.get q).1) else 0))
        let F : (J → ℝ) →ₗ[ℝ] (ℝ × (Fin b → ℝ)) :=
          { toFun := fun v ↦ (∑ p : J, v p, ∑ p : J, v p • coeff p.val)
            map_add' := fun u v ↦ by
              apply Prod.ext
              · simp [Finset.sum_add_distrib]
              · simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun r v ↦ by
              apply Prod.ext
              · simp [Finset.mul_sum]
              · simp [smul_smul, Finset.smul_sum] }
        have hker_ne : LinearMap.ker F ≠ ⊥ := by
          intro hbot
          have hinj : Function.Injective F := LinearMap.ker_eq_bot.mp hbot
          have hle : Module.finrank ℝ (J → ℝ) ≤ Module.finrank ℝ (ℝ × (Fin b → ℝ)) :=
            LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Module.finrank_prod,
            Module.finrank_self, Module.finrank_fin_fun] at hle
          omega
        obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hv_sum0 : ∑ p : J, v p = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hv_ker)
        have hv_z0 : ∑ p : J, v p • coeff p.val = 0 :=
            congrArg Prod.snd (LinearMap.mem_ker.mp hv_ker)
        -- Since ∑ v_p = 0 and v ≠ 0, some v_p < 0
        have hex_neg : ∃ p : J, v p < 0 := by
          by_contra! hall
          have hv0 : ∀ p : J, v p = 0 := fun p ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hall q).mp hv_sum0 p (Finset.mem_univ p)
          exact hv_ne (funext hv0)
        let negJ : Finset J := Finset.univ.filter fun p : J ↦ v p < 0
        have hnegJ_ne : negJ.Nonempty := by
          obtain ⟨p, hp⟩ := hex_neg; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
        obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
          negJ.exists_min_image (fun p : J ↦ -(l.get p.val).2 / v p) hnegJ_ne
        have hvp₀_neg : v p₀ < 0 := (Finset.mem_filter.mp hp₀_mem).2
        let α : ℝ := -(l.get p₀.val).2 / v p₀
        have hα_pos : 0 < α := div_pos_of_neg_of_neg (neg_lt_zero.mpr (hpos p₀.val)) hvp₀_neg
        let vExt (p : Fin l.length) : ℝ := if h : p ∈ J then v ⟨p, h⟩ else 0
        have hvExt_sum0 : ∑ p : Fin l.length, vExt p = 0 := by
          have : ∑ p : Fin l.length, vExt p = ∑ p ∈ J, vExt p := by
            symm; exact Finset.sum_subset (Finset.subset_univ J) fun p _ hp ↦ by simp [vExt, hp]
          rw [this, ← Finset.sum_coe_sort J]
          simpa [vExt] using hv_sum0
        let l₂ : List (Fin k × ℝ) := List.ofFn fun p : Fin l.length ↦
          ((l.get p).1, (l.get p).2 + α * vExt p)
        have hl₂_len : l₂.length = l.length := by simp [l₂]
        have hl₂_get (p : Fin l₂.length) :
            l₂.get p = ((l.get (p.cast hl₂_len)).1,
              (l.get (p.cast hl₂_len)).2 + α * vExt (p.cast hl₂_len)) := by
          simp [l₂, Fin.cast]
        have hl₂_nn : ∀ p ∈ l₂, 0 ≤ p.2 := by
          intro x hx
          obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
          dsimp only
          by_cases hpJ : p ∈ J
          · simp only [vExt, hpJ, ↓reduceDIte]
            by_cases hvn : v ⟨p, hpJ⟩ < 0
            · have hmin : α ≤ -(l.get p).2 / v ⟨p, hpJ⟩ :=
                hp₀_min ⟨p, hpJ⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvn⟩)
              have hmul := mul_le_mul_of_nonpos_right hmin hvn.le
              rw [div_mul_cancel₀ _ hvn.ne] at hmul
              linarith
            · push Not at hvn
              have : 0 ≤ α * v ⟨p, hpJ⟩ := mul_nonneg hα_pos.le hvn
              linarith [hpos p]
          · simp only [vExt, hpJ, ↓reduceDIte, mul_zero, add_zero]
            exact (hpos p).le
        have hl₂_zero : ∃ x ∈ l₂, x.2 = 0 := by
          refine ⟨((l.get p₀.val).1, (l.get p₀.val).2 + α * vExt p₀.val),
            List.mem_ofFn.mpr ⟨p₀.val, rfl⟩, ?_⟩
          simp only [vExt, p₀.property, ↓reduceDIte, α]
          rw [div_mul_cancel₀ _ hvp₀_neg.ne]
          ring
        have hl₂_cost : contCost l₂ = contCost l := by
          rw [contCost_eq_sum, contCost_eq_sum]
          have hreind : ∑ p : Fin l₂.length, (l₂.get p).2 =
              ∑ p : Fin l.length, ((l.get p).2 + α * vExt p) :=
            Fintype.sum_equiv (finCongr hl₂_len) _ _ fun p ↦ by rw [hl₂_get p]; rfl
          rw [hreind, Finset.sum_add_distrib, ← Finset.mul_sum, hvExt_sum0, mul_zero, add_zero]
        have hl₂_eval : evalCont L e z l₂ = evalCont L e z l := by
          apply Prod.ext
          · rw [evalCont_fst, evalCont_fst]
            have hreind : ∑ p : Fin l₂.length, (l₂.get p).2 • e (l₂.get p).1 =
                ∑ p : Fin l.length, ((l.get p).2 + α * vExt p) • e (l.get p).1 :=
              Fintype.sum_equiv (finCongr hl₂_len) _ _ fun p ↦ by rw [hl₂_get p]; rfl
            rw [hreind]
            simp_rw [add_smul, Finset.sum_add_distrib]
            have hextra : ∑ p : Fin l.length, (α * vExt p) • e (l.get p).1 = 0 := by
              have h1 : ∀ p : Fin l.length, (α * vExt p) • e (l.get p).1 = (α * vExt p) • e c := by
                intro p
                by_cases hpJ : p ∈ J
                · have hpc : (l.get p).1 = c := (Finset.mem_filter.mp hpJ).2
                  rw [hpc]
                · simp [vExt, hpJ]
              simp_rw [h1, ← Finset.sum_smul, ← Finset.mul_sum, hvExt_sum0, mul_zero, zero_smul]
            rw [hextra, add_zero]
          · rw [evalCont_snd, evalCont_snd]
            have hreind1 : ∑ p : Fin l₂.length, (l₂.get p).2 • z (l₂.get p).1 =
                ∑ p : Fin l.length, ((l.get p).2 + α * vExt p) • z (l.get p).1 :=
              Fintype.sum_equiv (finCongr hl₂_len) _ _ fun p ↦ by rw [hl₂_get p]; rfl
            have hreind2 : ∑ p : Fin l₂.length, ∑ q : Fin l₂.length,
                  (if p < q then
                    ((l₂.get p).2 * (l₂.get q).2) • L.ω (e (l₂.get p).1) (e (l₂.get q).1)
                   else 0) =
                ∑ p : Fin l.length, ∑ q : Fin l.length,
                  if p < q then
                    (((l.get p).2 + α * vExt p) * ((l.get q).2 + α * vExt q)) •
                      L.ω (e (l.get p).1) (e (l.get q).1)
                  else 0 :=
              Fintype.sum_equiv (finCongr hl₂_len) _ _ fun p ↦
                Fintype.sum_equiv (finCongr hl₂_len) _ _ fun q ↦ by
                  by_cases hlt : p < q
                  · have hlt' : finCongr hl₂_len p < finCongr hl₂_len q := hlt
                    simp only [hlt, hlt', ↓reduceIte, hl₂_get p, hl₂_get q]; rfl
                  · have hlt' : ¬ finCongr hl₂_len p < finCongr hl₂_len q := hlt
                    simp only [hlt, hlt', ↓reduceIte]
            rw [hreind1, hreind2]
            -- Key cancellation: for p, q ∈ J, ω(e (l.get p).1, e (l.get q).1) = ω(e c, e c) = 0,
            -- so the α^2 term vanishes identically!
            have hquad (p q : Fin l.length) :
                (α * vExt p * (α * vExt q)) • L.ω (e (l.get p).1) (e (l.get q).1) = 0 := by
              by_cases hpJ : p ∈ J
              · by_cases hqJ : q ∈ J
                · have hpc : (l.get p).1 = c := (Finset.mem_filter.mp hpJ).2
                  have hqc : (l.get q).1 = c := (Finset.mem_filter.mp hqJ).2
                  rw [hpc, hqc, L.skew, smul_zero]
                · simp [vExt, hqJ]
              · simp [vExt, hpJ]
            have hlin_term (p q : Fin l.length) :
                (((l.get p).2 + α * vExt p) * ((l.get q).2 + α * vExt q)) •
                    L.ω (e (l.get p).1) (e (l.get q).1) =
                  ((l.get p).2 * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1) +
                    (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1) +
                    ((l.get p).2 * (α * vExt q)) • L.ω (e (l.get p).1) (e (l.get q).1) := by
              have hsplit : ((l.get p).2 + α * vExt p) * ((l.get q).2 + α * vExt q) =
                  (l.get p).2 * (l.get q).2 + α * vExt p * (l.get q).2 +
                    (l.get p).2 * (α * vExt q) + α * vExt p * (α * vExt q) := by ring
              rw [hsplit, add_smul, add_smul, add_smul, hquad p q, add_zero]
            have hsum_split :
                (∑ p : Fin l.length, ∑ q : Fin l.length,
                  if p < q then
                    (((l.get p).2 + α * vExt p) * ((l.get q).2 + α * vExt q)) •
                      L.ω (e (l.get p).1) (e (l.get q).1)
                  else 0) =
                (∑ p : Fin l.length, ∑ q : Fin l.length,
                  if p < q then ((l.get p).2 * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                  else 0) +
                (∑ p : Fin l.length, ∑ q : Fin l.length,
                  if p < q then (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                  else 0) +
                (∑ p : Fin l.length, ∑ q : Fin l.length,
                  if p < q then ((l.get p).2 * (α * vExt q)) • L.ω (e (l.get p).1) (e (l.get q).1)
                  else 0) := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
              split_ifs
              · exact hlin_term p q
              · simp
            rw [hsum_split]
            simp_rw [add_smul, Finset.sum_add_distrib, smul_add]
            -- Show the α-linear perturbation equals α • (∑ p : J, v p • coeff p.1) = 0
            have hswap :
                (∑ p : Fin l.length, ∑ q : Fin l.length,
                  if p < q then ((l.get p).2 * (α * vExt q)) • L.ω (e (l.get p).1) (e (l.get q).1)
                  else 0) =
                -(∑ p : Fin l.length, ∑ q : Fin l.length,
                  if q < p then (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                  else 0) := by
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              split_ifs
              · rw [L.skew_symm (e (l.get q).1) (e (l.get p).1), smul_neg,
                  show (l.get q).2 * (α * vExt p) = α * vExt p * (l.get q).2 by ring, neg_neg]
              · simp
            have hlin_zero :
                (∑ p : Fin l.length, (α * vExt p) • z (l.get p).1) +
                  (1 / 2 : ℝ) • ((∑ p : Fin l.length, ∑ q : Fin l.length,
                    if p < q then (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                    else 0) +
                  (∑ p : Fin l.length, ∑ q : Fin l.length,
                    if p < q then ((l.get p).2 * (α * vExt q)) • L.ω (e (l.get p).1) (e (l.get q).1)
                    else 0)) = 0 := by
              rw [hswap, ← sub_eq_add_neg]
              have hcombine :
                  (∑ p : Fin l.length, (α * vExt p) • z (l.get p).1) +
                    (1 / 2 : ℝ) • ((∑ p : Fin l.length, ∑ q : Fin l.length,
                      if p < q then (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                      else 0) -
                    (∑ p : Fin l.length, ∑ q : Fin l.length,
                      if q < p then (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                      else 0)) =
                  α • ∑ p : Fin l.length, vExt p • coeff p := by
                rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
                  ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                by_cases hpJ : p ∈ J
                · have hpc : (l.get p).1 = c := (Finset.mem_filter.mp hpJ).2
                  ext β
                  simp only [coeff, hpc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                    Finset.sum_apply, apply_ite (fun f : Fin b → ℝ ↦ f β), Pi.zero_apply,
                    mul_add, mul_sub, Finset.mul_sum]
                  have hs1 : ∑ q : Fin l.length,
                      1 / 2 * (if p < q then α * vExt p * (l.get q).2 *
                        L.ω (e c) (e (l.get q).1) β else 0) =
                      ∑ q : Fin l.length,
                      α * (vExt p * (1 / 2 * (if p < q then (l.get q).2 *
                        L.ω (e c) (e (l.get q).1) β else 0))) :=
                    Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
                  have hs2 : ∑ q : Fin l.length,
                      1 / 2 * (if q < p then α * vExt p * (l.get q).2 *
                        L.ω (e c) (e (l.get q).1) β else 0) =
                      ∑ q : Fin l.length,
                      α * (vExt p * (1 / 2 * (if q < p then (l.get q).2 *
                        L.ω (e c) (e (l.get q).1) β else 0))) :=
                    Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
                  rw [hs1, hs2]; ring
                · simp only [vExt, hpJ, ↓reduceDIte, mul_zero, zero_mul, zero_smul, ite_self,
                    Finset.sum_const_zero, sub_self, smul_zero, add_zero]
              rw [hcombine]
              have hsumJ : ∑ p : Fin l.length, vExt p • coeff p = ∑ p : J, v p • coeff p.val := by
                have : ∑ p : Fin l.length, vExt p • coeff p = ∑ p ∈ J, vExt p • coeff p := by
                  symm; exact Finset.sum_subset (Finset.subset_univ J) fun p _ hp ↦ by
                    simp [vExt, hp]
                rw [this, ← Finset.sum_coe_sort J]
                simp [vExt]
              rw [hsumJ, hv_z0, smul_zero]
            have hrearr :
                (∑ p : Fin l.length, (l.get p).2 • z (l.get p).1) +
                  (∑ p : Fin l.length, (α * vExt p) • z (l.get p).1) +
                  (((1 / 2 : ℝ) • ∑ p : Fin l.length, ∑ q : Fin l.length,
                    (if p < q then ((l.get p).2 * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                     else 0) +
                   (1 / 2 : ℝ) • ∑ p : Fin l.length, ∑ q : Fin l.length,
                    (if p < q then (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                     else 0)) +
                    (1 / 2 : ℝ) • ∑ p : Fin l.length, ∑ q : Fin l.length,
                    (if p < q then
                      ((l.get p).2 * (α * vExt q)) • L.ω (e (l.get p).1) (e (l.get q).1)
                     else 0)) =
                (∑ p : Fin l.length, (l.get p).2 • z (l.get p).1) +
                  (1 / 2 : ℝ) • ∑ p : Fin l.length, ∑ q : Fin l.length,
                    (if p < q then ((l.get p).2 * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                     else 0) +
                  ((∑ p : Fin l.length, (α * vExt p) • z (l.get p).1) +
                    (1 / 2 : ℝ) • ((∑ p : Fin l.length, ∑ q : Fin l.length,
                      if p < q then (α * vExt p * (l.get q).2) • L.ω (e (l.get p).1) (e (l.get q).1)
                      else 0) +
                    (∑ p : Fin l.length, ∑ q : Fin l.length,
                      if p < q then
                        ((l.get p).2 * (α * vExt q)) • L.ω (e (l.get p).1) (e (l.get q).1)
                      else 0))) := by
              rw [smul_add]; abel
            rw [hrearr, hlin_zero, add_zero]
        -- Now filter out the newly created zero entry to strictly decrease length
        let l₃ := l₂.filter fun p ↦ decide (p.2 ≠ 0)
        have hl₃_lt : l₃.length < n := by
          rw [← hlen, ← hl₂_len]
          exact length_filter_lt_of_exists _ l₂ (by
            obtain ⟨x, hx, hx0⟩ := hl₂_zero; exact ⟨x, hx, by simp [hx0]⟩)
        have hl₃_nn : ∀ p ∈ l₃, 0 ≤ p.2 := fun p hp ↦ hl₂_nn p (List.mem_of_mem_filter hp)
        have hfilt := filter_ne_zero_evalCont L e z l₂
        obtain ⟨l', hl'len, hl'nn, hl'cost, hl'eval⟩ := ih l₃.length hl₃_lt l₃ rfl hl₃_nn
        exact ⟨l', hl'len, hl'nn, hl'cost.trans (hfilt.2.trans hl₂_cost),
          hl'eval.trans (hfilt.1.trans hl₂_eval)⟩

private lemma continuous_finset_sum' {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Compactness (and hence measurability) of `contBall L e z R` when `0 < k`. -/
theorem isCompact_contBall {a b k : ℕ} (hk : 0 < k) (L : TwoStepLaw a b)
    (e : Fin k → (Fin a → ℝ)) (z : Fin k → (Fin b → ℝ)) (R : ℝ) :
    IsCompact (contBall L e z R) := by
  let N₀ : ℕ := k * (b + 1)
  let i₀ : Fin k := ⟨0, hk⟩
  let S_simp : Set (Fin N₀ → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ ∑ j : Fin N₀, t j ≤ R}
  have hS_compact : IsCompact S_simp := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin N₀ ↦ Set.Icc (0 : ℝ) R) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hS_eq : S_simp = (⋂ j : Fin N₀, {t : Fin N₀ → ℝ | 0 ≤ t j}) ∩
        {t : Fin N₀ → ℝ | ∑ j : Fin N₀, t j ≤ R} := by
      ext t; simp [S_simp]
    have hclosed : IsClosed S_simp := by
      rw [hS_eq]
      exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_finset_sum' Finset.univ (fun j (t : Fin N₀ → ℝ) ↦ t j)
          fun j _ ↦ continuous_apply j) continuous_const)
    refine hbox.of_isClosed_subset hclosed fun t ht j _ ↦ ?_
    refine ⟨ht.1 j, ?_⟩
    have hle : t j ≤ ∑ j' : Fin N₀, t j' :=
      Finset.single_le_sum (fun j' _ ↦ ht.1 j') (Finset.mem_univ j)
    exact hle.trans ht.2
  let evalOf (I : Fin N₀ → Fin k) (t : Fin N₀ → ℝ) : (Fin a → ℝ) × (Fin b → ℝ) :=
    evalCont L e z (List.ofFn fun j : Fin N₀ ↦ (I j, t j))
  have hcont (I : Fin N₀ → Fin k) : Continuous (evalOf I) := by
    have h1 : Continuous fun t : Fin N₀ → ℝ ↦ (evalOf I t).1 := by
      have heq : (fun t : Fin N₀ → ℝ ↦ (evalOf I t).1) =
          fun t ↦ ∑ j : Fin N₀, t j • e (I j) := by
        ext t i
        simp only [evalOf, evalCont_fst]
        have hlen : (List.ofFn fun j : Fin N₀ ↦ (I j, t j)).length = N₀ := by simp
        have hreind := Fintype.sum_equiv (finCongr hlen)
          (fun p : Fin (List.ofFn fun j : Fin N₀ ↦ (I j, t j)).length ↦
            ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get p).2 •
              e ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get p).1)
          (fun j : Fin N₀ ↦ t j • e (I j))
          (fun p ↦ by simp [Fin.cast])
        rw [hreind]
      rw [heq]
      exact continuous_finset_sum' _ _ fun j _ ↦ (continuous_apply j).smul continuous_const
    have h2 : Continuous fun t : Fin N₀ → ℝ ↦ (evalOf I t).2 := by
      have heq : (fun t : Fin N₀ → ℝ ↦ (evalOf I t).2) =
          fun t ↦ (∑ j : Fin N₀, t j • z (I j)) +
            (1 / 2 : ℝ) • ∑ p : Fin N₀, ∑ q : Fin N₀,
              if p < q then (t p * t q) • L.ω (e (I p)) (e (I q)) else 0 := by
        ext t j
        simp only [evalOf, evalCont_snd]
        have hlen : (List.ofFn fun j : Fin N₀ ↦ (I j, t j)).length = N₀ := by simp
        have hr1 := Fintype.sum_equiv (finCongr hlen)
          (fun p ↦ ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get p).2 •
            z ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get p).1)
          (fun p : Fin N₀ ↦ t p • z (I p)) (fun p ↦ by simp [Fin.cast])
        have hr2 := Fintype.sum_equiv (finCongr hlen)
          (fun p ↦ ∑ q, if p < q then
            (((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get p).2 *
              ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get q).2) •
              L.ω (e ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get p).1)
                (e ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get q).1) else 0)
          (fun p : Fin N₀ ↦ ∑ q : Fin N₀,
            if p < q then (t p * t q) • L.ω (e (I p)) (e (I q)) else 0)
          (fun p ↦ Fintype.sum_equiv (finCongr hlen) _ _ fun q ↦ by
            have hlt : p < q ↔ finCongr hlen p < finCongr hlen q := Iff.rfl
            simp only [hlt, List.get_eq_getElem, List.getElem_ofFn, finCongr_apply, Fin.cast])
        rw [hr1, hr2]
      rw [heq]
      refine (continuous_finset_sum' _ _ fun j _ ↦
        (continuous_apply j).smul continuous_const).add ?_
      refine Continuous.const_smul
        (continuous_finset_sum' (ι := Fin N₀) (α := Fin N₀ → ℝ) (M := Fin b → ℝ)
          Finset.univ _ fun p _ ↦
        continuous_finset_sum' (ι := Fin N₀) (α := Fin N₀ → ℝ) (M := Fin b → ℝ)
          Finset.univ _ fun q _ ↦ ?_) (1 / 2 : ℝ)
      by_cases hpq : p < q
      · simp only [hpq, ↓reduceIte]
        exact ((continuous_apply p).mul (continuous_apply q)).smul continuous_const
      · simp only [hpq, ↓reduceIte]; exact continuous_const
    exact h1.prodMk h2
  have heq_union : contBall L e z R = ⋃ I : Fin N₀ → Fin k, evalOf I '' S_simp := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨l, hnn, hcost, rfl⟩
      obtain ⟨l', hl'len, hl'nn, hl'cost, hl'eval⟩ := exists_bounded_pieces L e z l hnn
      let I : Fin N₀ → Fin k := fun j ↦ if h : j.val < l'.length then (l'[j.val]'h).1 else i₀
      let t : Fin N₀ → ℝ := fun j ↦ if h : j.val < l'.length then (l'[j.val]'h).2 else 0
      refine ⟨I, t, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
      · dsimp only [t]; split_ifs with h
        · exact hl'nn _ (List.getElem_mem h)
        · exact le_rfl
      · have hsum : ∑ j : Fin N₀, t j = contCost l' := by
          rw [contCost_eq_sum]
          have hsub : ∑ j : Fin N₀, t j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N₀ ↦ j.val < l'.length), t j := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
              have hnot : ¬ j.val < l'.length := by simpa using hj
              simp [t, hnot]
          rw [hsub]
          refine Finset.sum_bij
            (fun (j : Fin N₀) (hj : j ∈ Finset.univ.filter fun j : Fin N₀ ↦ j.val < l'.length) ↦
              (⟨j.val, by simpa using hj⟩ : Fin l'.length))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin l'.length → ℕ) h))
            (fun p _ ↦ ⟨⟨p.val, p.isLt.trans_le hl'len⟩, by simp [p.isLt], Fin.ext rfl⟩)
            (fun j hj ↦ by
              have hj' : j.val < l'.length := by simpa using hj
              simp [t, hj'])
        rw [hsum, hl'cost]; exact hcost
      · have hpad : List.ofFn (fun j : Fin N₀ ↦ (I j, t j)) =
            l' ++ List.replicate (N₀ - l'.length) (i₀, (0 : ℝ)) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            rw [List.getElem_ofFn]
            by_cases hlt : idx < l'.length
            · rw [List.getElem_append_left hlt]; simp [I, t, hlt]
            · rw [List.getElem_append_right (not_lt.mp hlt), List.getElem_replicate]
              simp [I, t, hlt]
        have hrep_eval : ∀ m : ℕ, evalCont L e z (List.replicate m (i₀, (0 : ℝ))) = (0, 0) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => simp [List.replicate_succ, evalCont_cons, ih, L.zero_mul]
        dsimp only [evalOf]
        rw [hpad, evalCont_append, hrep_eval, L.mul_zero, hl'eval]
    · rintro ⟨I, t, ⟨ht_nn, ht_sum⟩, rfl⟩
      refine ⟨List.ofFn fun j : Fin N₀ ↦ (I j, t j), ?_, ?_, rfl⟩
      · intro p hp; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp; exact ht_nn j
      · rw [contCost_eq_sum]
        have hlen : (List.ofFn fun j : Fin N₀ ↦ (I j, t j)).length = N₀ := by simp
        have hreind := Fintype.sum_equiv (finCongr hlen)
          (fun p ↦ ((List.ofFn fun j : Fin N₀ ↦ (I j, t j)).get p).2) t
          (fun p ↦ by simp [Fin.cast])
        rw [hreind]; exact ht_sum
  rw [heq_union]
  exact isCompact_iUnion fun I ↦ hS_compact.image (hcont I)

end ContinuousBall

section Sandwich

/-! ### Part B: Block Insertion and Constant-Width Discrete-Continuous Sandwich -/

/-- Exact step-2 commutator block insertion: given `v ∈ symmUnitFinset S`, `m : ℕ`, and a
sorted list `L` of pairs `(u, r)` with `u ∈ symmUnitFinset S` and `r ≤ m`, there is a word
`w ∈ wordBall S (m + 2 * L.length)` evaluating to `v ^ m * ∏ (u, r) ∈ L, ⁅u, v⁆ ^ (m - r)`. -/
private lemma exists_block_insert_word {G : Type*} [Group G] [DecidableEq G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) {S : Finset G}
    {v : G} (hv : v ∈ Group.symmUnitFinset S) :
    ∀ (L : List (G × ℕ)) (m : ℕ), L.Pairwise (fun a b ↦ a.2 ≤ b.2) →
      (∀ x ∈ L, x.1 ∈ Group.symmUnitFinset S ∧ x.2 ≤ m) →
      ∃ w ∈ Group.wordBall S (m + 2 * L.length),
        w = v ^ m * (L.map fun x ↦ ⁅x.1, v⁆ ^ (m - x.2)).prod := by
  have hpow_ball : ∀ (g : G), g ∈ Group.symmUnitFinset S → ∀ k : ℕ, g ^ k ∈ Group.wordBall S k := by
    intro g hg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Group.wordBall_add, Group.wordBall_one]
      exact Finset.mul_mem_mul ih hg
  have hinv_symm : ∀ g ∈ Group.symmUnitFinset S, g⁻¹ ∈ Group.symmUnitFinset S := by
    intro g hg
    rw [Group.mem_symmUnitFinset_iff] at hg ⊢
    rcases hg with h | h | rfl
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inl h
    · exact Or.inr (Or.inr inv_one)
  suffices hmain : ∀ (n : ℕ) (L : List (G × ℕ)), L.length = n →
      ∀ (m : ℕ), L.Pairwise (fun a b ↦ a.2 ≤ b.2) →
      (∀ x ∈ L, x.1 ∈ Group.symmUnitFinset S ∧ x.2 ≤ m) →
      ∃ w ∈ Group.wordBall S (m + 2 * L.length),
        w = v ^ m * (L.map fun x ↦ ⁅x.1, v⁆ ^ (m - x.2)).prod from
    fun L ↦ hmain L.length L rfl
  intro n
  induction n with
  | zero =>
    intro L hL m _ _
    cases L with
    | nil => exact ⟨v ^ m, by simpa using hpow_ball v hv m, by simp⟩
    | cons _ _ => simp at hL
  | succ n ih =>
    intro L hL m hpw hmem
    cases L with
    | nil => simp at hL
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hL
      rw [List.pairwise_cons] at hpw
      obtain ⟨hx_le, hxs_pw⟩ := hpw
      have hx_mem : x.1 ∈ Group.symmUnitFinset S := (hmem x List.mem_cons_self).1
      have hx_m : x.2 ≤ m := (hmem x List.mem_cons_self).2
      let xs' := xs.map fun y ↦ (y.1, y.2 - x.2)
      have hxs'_len : xs'.length = n := by simp [xs', hL]
      have hxs'_pw : xs'.Pairwise (fun a b ↦ a.2 ≤ b.2) :=
        List.pairwise_map.mpr (hxs_pw.imp fun h ↦ Nat.sub_le_sub_right h x.2)
      have hxs'_mem : ∀ y ∈ xs', y.1 ∈ Group.symmUnitFinset S ∧ y.2 ≤ m - x.2 := by
        intro y hy
        obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
        have hy₀_m := hmem y₀ (List.mem_cons_of_mem x hy₀)
        exact ⟨hy₀_m.1, Nat.sub_le_sub_right hy₀_m.2 x.2⟩
      obtain ⟨w', hw'_ball, hw'_eq⟩ := ih xs' hxs'_len (m - x.2) hxs'_pw hxs'_mem
      refine ⟨v ^ x.2 * x.1 * w' * x.1⁻¹, ?_, ?_⟩
      · have hlen : x.2 + 1 + (m - x.2 + 2 * xs'.length) + 1 = m + 2 * (x :: xs).length := by
          simp only [xs', List.length_map, List.length_cons]; omega
        rw [← hlen]
        have h1 : v ^ x.2 * x.1 ∈ Group.wordBall S (x.2 + 1) := by
          rw [Group.wordBall_add, Group.wordBall_one]
          exact Finset.mul_mem_mul (hpow_ball v hv x.2) hx_mem
        have h2' : (v ^ x.2 * x.1) * w' ∈
            Group.wordBall S (x.2 + 1 + (m - x.2 + 2 * xs'.length)) := by
          rw [Group.wordBall_add]
          exact Finset.mul_mem_mul h1 hw'_ball
        rw [Group.wordBall_add, Group.wordBall_one]
        exact Finset.mul_mem_mul h2' (hinv_symm x.1 hx_mem)
      · set Z := (xs'.map fun y ↦ ⁅y.1, v⁆ ^ (m - x.2 - y.2)).prod
        have hZ_eq : Z = (xs.map fun y ↦ ⁅y.1, v⁆ ^ (m - y.2)).prod := by
          dsimp only [Z, xs']
          rw [List.map_map]
          congr 1; refine List.map_congr_left fun y hy ↦ ?_
          have hxy : x.2 ≤ y.2 := hx_le y hy
          have hym : y.2 ≤ m := (hmem y (List.mem_cons_of_mem x hy)).2
          dsimp only [Function.comp_def]
          rw [show m - x.2 - (y.2 - x.2) = m - y.2 by omega]
        have hZ_center : Z ∈ Subgroup.center G :=
          Subgroup.list_prod_mem _ fun g hg ↦ by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hg
            exact Subgroup.pow_mem _ (commutator_mem_center_of_step2 h2 y.1 v) _
        have hZ_comm : Commute Z x.1⁻¹ := (Subgroup.mem_center_iff.mp hZ_center _).symm
        have hcomm_zpow : x.1 * v ^ (m - x.2) = v ^ (m - x.2) * x.1 * ⁅x.1, v⁆ ^ (m - x.2) := by
          have h := zpow_mul_zpow_of_step2 h2 x.1 v 1 ((m - x.2 : ℕ) : ℤ)
          simpa only [zpow_one, one_mul, zpow_natCast] using h
        have hc_comm : Commute (⁅x.1, v⁆ ^ (m - x.2)) x.1⁻¹ :=
          (Subgroup.mem_center_iff.mp
            (Subgroup.pow_mem _ (commutator_mem_center_of_step2 h2 x.1 v) _) _).symm
        rw [hw'_eq, List.map_cons, List.prod_cons, ← hZ_eq]
        calc v ^ x.2 * x.1 * (v ^ (m - x.2) * Z) * x.1⁻¹
            = v ^ x.2 * (x.1 * v ^ (m - x.2)) * (Z * x.1⁻¹) := by group
          _ = v ^ x.2 * (v ^ (m - x.2) * x.1 * ⁅x.1, v⁆ ^ (m - x.2)) * (x.1⁻¹ * Z) := by
              rw [hcomm_zpow, hZ_comm.eq]
          _ = (v ^ x.2 * v ^ (m - x.2)) * x.1 * (⁅x.1, v⁆ ^ (m - x.2) * x.1⁻¹) * Z := by group
          _ = v ^ (x.2 + (m - x.2)) * x.1 * (x.1⁻¹ * ⁅x.1, v⁆ ^ (m - x.2)) * Z := by
              rw [← pow_add, hc_comm.eq]
          _ = v ^ m * (⁅x.1, v⁆ ^ (m - x.2) * Z) := by
              rw [Nat.add_sub_of_le hx_m]; group

private lemma twoStepEmbedding_map_pow {G : Type*} [Group G] (E : TwoStepEmbedding G)
    (g : G) (m : ℕ) :
    E.Φ (g ^ m) = ((m : ℝ) • (E.Φ g).1, (m : ℝ) • (E.Φ g).2) := by
  induction m with
  | zero => simp [E.map_one]
  | succ m ih =>
    rw [pow_succ, E.map_mul, ih]
    simp only [TwoStepLaw.mul_def, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    refine Prod.ext rfl ?_
    have hω : E.law.ω ((m : ℝ) • (E.Φ g).1) (E.Φ g).1 = 0 := by
      rw [map_smul, LinearMap.smul_apply, E.law.skew, smul_zero]
    rw [hω, smul_zero, add_zero]

private lemma twoStepEmbedding_map_comm {G : Type*} [Group G] (E : TwoStepEmbedding G)
    (g h : G) :
    E.Φ ⁅g, h⁆ = (0, E.law.ω (E.Φ g).1 (E.Φ h).1) := by
  rw [commutatorElement_def, E.map_mul, E.map_mul, E.map_mul, E.map_inv, E.map_inv]
  exact E.law.comm_eq (E.Φ g) (E.Φ h)

/-- Every element of the discrete word ball `wordBall S n` maps into the continuous ball of
radius `n`. -/
theorem mem_contBall_of_mem_wordBall {G : Type*} [Group G] [DecidableEq G]
    (E : TwoStepEmbedding G) {S : Finset G} {k : ℕ}
    (τ : Fin k ≃ Group.symmUnitFinset S) {n : ℕ} {g : G} (hg : g ∈ Group.wordBall S n) :
    E.Φ g ∈ contBall E.law (fun i ↦ (E.Φ (τ i).val).1) (fun i ↦ (E.Φ (τ i).val).2) (n : ℝ) := by
  induction n generalizing g with
  | zero =>
    rw [Group.wordBall_zero, Finset.mem_singleton] at hg
    subst hg
    exact ⟨[], by simp, by simp [contCost], by simp [evalCont_nil, E.map_one]⟩
  | succ n ih =>
    rw [Group.wordBall_add, Group.wordBall_one] at hg
    obtain ⟨g', hg', s, hs, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨l, hl_nn, hl_cost, hl_eval⟩ := ih hg'
    let idx : Fin k := τ.symm ⟨s, hs⟩
    refine ⟨l ++ [(idx, (1 : ℝ))], ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp' | hp'
      · exact hl_nn p hp'
      · simp only [List.mem_singleton] at hp'; subst hp'; exact zero_le_one
    · rw [contCost_append, Nat.cast_add, Nat.cast_one]
      have h1 : contCost [(idx, (1 : ℝ))] = 1 := by simp [contCost]
      linarith
    · rw [evalCont_append, hl_eval, E.map_mul]
      congr 1
      have hτ : (τ idx).val = s := by simp [idx]
      simp [evalCont_cons, evalCont_nil, E.law.mul_zero, hτ]

private lemma prod_wordBall_of_forall {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    (L : List (G × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ Group.wordBall S p.2) :
    (L.map Prod.fst).prod ∈ Group.wordBall S (L.map Prod.snd).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Group.wordBall_add]
    exact Finset.mul_mem_mul (hL p List.mem_cons_self)
      (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq))

private lemma exists_wordBall_of_mem_closure {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) {u : G} (hu : u ∈ Subgroup.closure (S : Set G)) :
    ∃ m : ℕ, u ∈ Group.wordBall S m := by
  have hinv_symm : ∀ g ∈ Group.symmUnitFinset S, g⁻¹ ∈ Group.symmUnitFinset S := by
    intro g hg
    rw [Group.mem_symmUnitFinset_iff] at hg ⊢
    rcases hg with h | h | rfl
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inl h
    · exact Or.inr (Or.inr inv_one)
  have hinv_ball : ∀ m : ℕ, ∀ g ∈ Group.wordBall S m, g⁻¹ ∈ Group.wordBall S m := by
    intro m; induction m with
    | zero => intro g hg; rw [Group.wordBall_zero, Finset.mem_singleton] at hg; subst hg; simp
    | succ m ih =>
      intro g hg
      rw [Group.wordBall_add, Group.wordBall_one] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hg
      rw [mul_inv_rev, show m + 1 = 1 + m by omega, Group.wordBall_add, Group.wordBall_one]
      exact Finset.mul_mem_mul (hinv_symm b hb) (ih a ha)
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ m : ℕ, x ∈ Group.wordBall S m)
    ?_ ?_ ?_ ?_ hu
  · intro x hx
    exact ⟨1, by rw [Group.wordBall_one, Group.mem_symmUnitFinset_iff]; exact Or.inl hx⟩
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩
    exact ⟨m₁ + m₂, by rw [Group.wordBall_add]; exact Finset.mul_mem_mul h₁ h₂⟩
  · rintro x _ ⟨m, hm⟩
    exact ⟨m, hinv_ball m x hm⟩

/-- **Constant-width reverse sandwich**: there exists `C_sand : ℕ` such that every `g ∈ G` whose
embedding lies in `contBall E.law e z n` belongs to `wordBall S (n + C_sand)`. -/
theorem exists_wordBall_of_contBall {G : Type*} [Group G] [DecidableEq G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥)
    (E : TwoStepEmbedding G) {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {k : ℕ} (τ : Fin k ≃ Group.symmUnitFinset S) :
    ∃ C_sand : ℕ, ∀ (n : ℕ) (g : G),
      E.Φ g ∈ contBall E.law (fun i ↦ (E.Φ (τ i).val).1) (fun i ↦ (E.Φ (τ i).val).2) (n : ℝ) →
      g ∈ Group.wordBall S (n + C_sand) := by
  let gGen : Fin k → G := fun i ↦ (τ i).val
  let e : Fin k → (Fin E.a → ℝ) := fun i ↦ (E.Φ (gGen i)).1
  let z : Fin k → (Fin E.b → ℝ) := fun i ↦ (E.Φ (gGen i)).2
  let N₀ : ℕ := k * (E.b + 1)
  let M_e : ℝ := ∑ i : Fin k, ∑ α : Fin E.a, |e i α|
  let M_z : ℝ := ∑ i : Fin k, ∑ β : Fin E.b, |z i β|
  let M_ω : ℝ := ∑ i : Fin k, ∑ j : Fin k, ∑ β : Fin E.b, |E.law.ω (e i) (e j) β|
  have hMe : ∀ i α, |e i α| ≤ M_e := fun i α ↦
    (Finset.single_le_sum (f := fun α' ↦ |e i α'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ α' : Fin E.a, |e i' α'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hMz : ∀ i β, |z i β| ≤ M_z := fun i β ↦
    (Finset.single_le_sum (f := fun β' ↦ |z i β'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ β)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ β' : Fin E.b, |z i' β'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hMω : ∀ i j β, |E.law.ω (e i) (e j) β| ≤ M_ω := fun i j β ↦
    (Finset.single_le_sum (f := fun β' ↦ |E.law.ω (e i) (e j) β'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ β)).trans <|
      (Finset.single_le_sum (f := fun j' ↦ ∑ β' : Fin E.b, |E.law.ω (e i) (e j') β'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun i' ↦ ∑ j' : Fin k, ∑ β' : Fin E.b, |E.law.ω (e i') (e j') β'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i))
  let R₁ : ℝ := (N₀ : ℝ) * M_e
  let R₂ : ℝ := (N₀ : ℝ) * M_z + (3 / 2 : ℝ) * (N₀ : ℝ) ^ 2 * M_ω
  have hfin := E.finite_box R₁ R₂
  have hbox_word : ∃ K_box : ℕ, ∀ u : G,
      (∀ α, |(E.Φ u).1 α| ≤ R₁) → (∀ β, |(E.Φ u).2 β| ≤ R₂) → u ∈ Group.wordBall S K_box := by
    have hball_exists : ∀ u : G, ∃ m : ℕ, u ∈ Group.wordBall S m := fun u ↦
      exists_wordBall_of_mem_closure S (hS ▸ Subgroup.mem_top u)
    let F : Finset G := hfin.toFinset
    refine ⟨F.sup (fun u ↦ (hball_exists u).choose), fun u hu1 hu2 ↦ ?_⟩
    have huF : u ∈ F := hfin.mem_toFinset.mpr ⟨hu1, hu2⟩
    exact Group.wordBall_mono (Finset.le_sup (f := fun v ↦ (hball_exists v).choose) huF)
      (hball_exists u).choose_spec
  obtain ⟨K_box, hK_box⟩ := hbox_word
  refine ⟨2 * N₀ ^ 2 + K_box, fun n g hg ↦ ?_⟩
  obtain ⟨l₀, hl₀_nn, hl₀_cost, hl₀_eval⟩ := hg
  obtain ⟨l, hl_len, hl_nn, hl_cost, hl_eval⟩ :=
    exists_bounded_pieces E.law e z l₀ hl₀_nn
  have hl_cost' : contCost l ≤ (n : ℝ) := hl_cost.le.trans hl₀_cost
  have hl_eval' : evalCont E.law e z l = E.Φ g := hl_eval.trans hl₀_eval
  set L : ℕ := l.length
  let idx : Fin L → Fin k := fun r ↦ (l.get r).1
  let t : Fin L → ℝ := fun r ↦ (l.get r).2
  have ht_nn : ∀ r : Fin L, 0 ≤ t r := fun r ↦ hl_nn (l.get r) (List.get_mem l r)
  let m : Fin L → ℕ := fun r ↦ ⌊t r⌋₊
  let f : Fin L → ℝ := fun r ↦ t r - (m r : ℝ)
  have hf_nn : ∀ r : Fin L, 0 ≤ f r := fun r ↦ sub_nonneg.mpr (Nat.floor_le (ht_nn r))
  have hf_lt : ∀ r : Fin L, f r < 1 := fun r ↦ sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (t r))
  have ht_eq : ∀ r : Fin L, t r = (m r : ℝ) + f r := fun r ↦ by simp [f]
  have hm_sum : ∑ r : Fin L, m r ≤ n := by
    have hreal : ((∑ r : Fin L, m r : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      calc ∑ r : Fin L, (m r : ℝ)
          ≤ ∑ r : Fin L, t r := Finset.sum_le_sum fun r _ ↦ Nat.floor_le (ht_nn r)
        _ = contCost l := (contCost_eq_sum l).symm
        _ ≤ (n : ℝ) := hl_cost'
    exact_mod_cast hreal
  let K : Fin L → Fin L → ℕ := fun r s ↦ ⌊f r * (m s : ℝ)⌋₊
  have hK_le : ∀ r s : Fin L, K r s ≤ m s := fun r s ↦ by
    refine Nat.floor_le_of_le ?_
    have h1 : f r * (m s : ℝ) ≤ 1 * (m s : ℝ) :=
      mul_le_mul_of_nonneg_right (hf_lt r).le (Nat.cast_nonneg _)
    simpa using h1
  have hK_err : ∀ r s : Fin L, |f r * (m s : ℝ) - (K r s : ℝ)| ≤ 1 := fun r s ↦ by
    have hnn : 0 ≤ f r * (m s : ℝ) := mul_nonneg (hf_nn r) (Nat.cast_nonneg _)
    have h1 : 0 ≤ f r * (m s : ℝ) - (K r s : ℝ) := sub_nonneg.mpr (Nat.floor_le hnn)
    have h2 : f r * (m s : ℝ) - (K r s : ℝ) < 1 :=
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
    rw [abs_of_nonneg h1]; exact h2.le
  -- For each block `s : Fin L`, build a word `w s` realizing `gGen (idx s) ^ (m s)` times
  -- the central commutators `⁅gGen (idx r), gGen (idx s)⁆ ^ (K r s)` for `r < s`.
  have hblock : ∀ s : Fin L, ∃ w ∈ Group.wordBall S (m s + 2 * L),
      w = gGen (idx s) ^ m s *
        ((List.finRange L).filter (fun r ↦ r < s) |>.map
          fun r ↦ ⁅gGen (idx r), gGen (idx s)⁆ ^ K r s).prod := by
    intro s
    let raw : List (G × ℕ) :=
      ((List.finRange L).filter (fun r ↦ r < s)).map fun r ↦ (gGen (idx r), m s - K r s)
    let sorted : List (G × ℕ) := raw.mergeSort (fun a b ↦ decide (a.2 ≤ b.2))
    have hperm : sorted.Perm raw := List.mergeSort_perm raw _
    have hpw : sorted.Pairwise (fun a b ↦ a.2 ≤ b.2) := by
      have hp := List.pairwise_mergeSort (le := fun (a b : G × ℕ) ↦ decide (a.2 ≤ b.2))
        (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
        (fun a b ↦ by
          rcases le_total a.2 b.2 with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h))) raw
      exact hp.imp fun h ↦ of_decide_eq_true h
    have hmem_s : ∀ x ∈ sorted, x.1 ∈ Group.symmUnitFinset S ∧ x.2 ≤ m s := by
      intro x hx
      have hx' : x ∈ raw := hperm.subset hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx'
      exact ⟨(τ (idx r)).property, Nat.sub_le _ _⟩
    obtain ⟨w, hw_ball, hw_eq⟩ :=
        exists_block_insert_word h2 (τ (idx s)).property sorted (m s) hpw hmem_s
    have hlen_le : sorted.length ≤ L := by
      rw [hperm.length_eq]
      calc raw.length = ((List.finRange L).filter fun r ↦ r < s).length := List.length_map _
        _ ≤ (List.finRange L).length := List.length_filter_le _ _
        _ = L := List.length_finRange
    refine ⟨w, Group.wordBall_mono (by omega) hw_ball, ?_⟩
    rw [hw_eq]
    congr 1
    have hcomm_prod :
        ∀ (l₁ l₂ : List (G × ℕ)), l₁.Perm l₂ →
          (l₁.map fun x ↦ ⁅x.1, gGen (idx s)⁆ ^ (m s - x.2)).prod =
          (l₂.map fun x ↦ ⁅x.1, gGen (idx s)⁆ ^ (m s - x.2)).prod := by
      intro l₁ l₂ hp
      induction hp with
      | nil => rfl
      | cons a _ ih => simp only [List.map_cons, List.prod_cons, ih]
      | swap a b l' =>
        simp only [List.map_cons, List.prod_cons]
        have hca : ⁅a.1, gGen (idx s)⁆ ^ (m s - a.2) ∈ Subgroup.center G :=
          Subgroup.pow_mem _ (commutator_mem_center_of_step2 h2 a.1 (gGen (idx s))) _
        have hcomm : Commute (⁅b.1, gGen (idx s)⁆ ^ (m s - b.2))
            (⁅a.1, gGen (idx s)⁆ ^ (m s - a.2)) :=
          Subgroup.mem_center_iff.mp hca _
        rw [← mul_assoc, ← mul_assoc, hcomm.eq]
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    rw [hcomm_prod sorted raw hperm]
    dsimp only [raw]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [Nat.sub_sub_self (hK_le r s)]
  choose w hw_ball hw_eq using hblock
  let W : G := ((List.finRange L).map w).prod
  have hW_ball : W ∈ Group.wordBall S (n + 2 * N₀ ^ 2) := by
    have h1 := prod_wordBall_of_forall ((List.finRange L).map fun s ↦ (w s, m s + 2 * L))
      (fun p hp ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
        exact hw_ball s)
    have hmap1 : (((List.finRange L).map fun s ↦ (w s, m s + 2 * L)).map Prod.fst) =
        (List.finRange L).map w := by simp [List.map_map, Function.comp_def]
    have hsum_le : (((List.finRange L).map fun s ↦ (w s, m s + 2 * L)).map Prod.snd).sum ≤
        n + 2 * N₀ ^ 2 := by
      rw [List.map_map]
      have heq : ((List.finRange L).map (Prod.snd ∘ fun s ↦ (w s, m s + 2 * L))).sum =
          ∑ s : Fin L, (m s + 2 * L) := by
        rw [← Fin.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [heq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have hL2 : L * (2 * L) ≤ 2 * N₀ ^ 2 := by
        have h1' : L * L ≤ N₀ * N₀ := Nat.mul_le_mul hl_len hl_len
        nlinarith [sq N₀]
      omega
    rw [hmap1] at h1
    exact Group.wordBall_mono hsum_le h1
  -- Compute `E.Φ W` by splitting into the base powers `h` and the central commutators.
  let h : G := ((List.finRange L).map fun s ↦ gGen (idx s) ^ m s).prod
  let Cprod : G := ((List.finRange L).flatMap fun s ↦
    ((List.finRange L).filter fun r ↦ r < s).map fun r ↦
      ⁅gGen (idx r), gGen (idx s)⁆ ^ K r s).prod
  have hW_eq : W = h * Cprod := by
    have hsplit : ∀ (ls : List (Fin L)),
        (ls.map w).prod = (ls.map fun s ↦ gGen (idx s) ^ m s).prod *
          (ls.flatMap fun s ↦ ((List.finRange L).filter fun r ↦ r < s).map fun r ↦
            ⁅gGen (idx r), gGen (idx s)⁆ ^ K r s).prod := by
      intro ls
      induction ls with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.prod_append]
        rw [hw_eq s, ih]
        set Zs := (((List.finRange L).filter fun r ↦ r < s).map fun r ↦
          ⁅gGen (idx r), gGen (idx s)⁆ ^ K r s).prod
        have hZs_center : Zs ∈ Subgroup.center G :=
          Subgroup.list_prod_mem _ fun x hx ↦ by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
            exact Subgroup.pow_mem _ (commutator_mem_center_of_step2 h2 _ _) _
        have hcomm : Commute Zs (ss.map fun s' ↦ gGen (idx s') ^ m s').prod :=
          (Subgroup.mem_center_iff.mp hZs_center _).symm
        calc gGen (idx s) ^ m s * Zs *
              ((ss.map fun s' ↦ gGen (idx s') ^ m s').prod *
                (ss.flatMap fun s' ↦ ((List.finRange L).filter fun r ↦ r < s').map fun r ↦
                  ⁅gGen (idx r), gGen (idx s')⁆ ^ K r s').prod)
            = gGen (idx s) ^ m s * (Zs * (ss.map fun s' ↦ gGen (idx s') ^ m s').prod) *
                (ss.flatMap fun s' ↦ ((List.finRange L).filter fun r ↦ r < s').map fun r ↦
                  ⁅gGen (idx r), gGen (idx s')⁆ ^ K r s').prod := by group
          _ = gGen (idx s) ^ m s * ((ss.map fun s' ↦ gGen (idx s') ^ m s').prod * Zs) *
                (ss.flatMap fun s' ↦ ((List.finRange L).filter fun r ↦ r < s').map fun r ↦
                  ⁅gGen (idx r), gGen (idx s')⁆ ^ K r s').prod := by rw [hcomm.eq]
          _ = gGen (idx s) ^ m s * (ss.map fun s' ↦ gGen (idx s') ^ m s').prod *
                (Zs * (ss.flatMap fun s' ↦ ((List.finRange L).filter fun r ↦ r < s').map fun r ↦
                  ⁅gGen (idx r), gGen (idx s')⁆ ^ K r s').prod) := by group
    exact hsplit (List.finRange L)
  have hΦ_list : ∀ ls : List G, E.Φ ls.prod = E.law.listProd (ls.map E.Φ) := by
    intro ls; induction ls with
    | nil => exact E.map_one
    | cons x xs ih => simp [E.map_mul, TwoStepLaw.listProd_cons, ih]
  have hΦ_h : E.Φ h = evalCont E.law e z ((List.finRange L).map fun r ↦ (idx r, (m r : ℝ))) := by
    dsimp only [h, evalCont]
    rw [hΦ_list, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    exact twoStepEmbedding_map_pow E (gGen (idx r)) (m r)
  have hΦ_Cprod : E.Φ Cprod =
      (0, ∑ s : Fin L, ∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r < s),
        (K r s : ℝ) • E.law.ω (e (idx r)) (e (idx s))) := by
    have hlist_central : ∀ (ls : List (Fin E.b → ℝ)),
        E.law.listProd (ls.map fun v ↦ ((0 : Fin E.a → ℝ), v)) = (0, ls.sum) := by
      intro ls; induction ls with
      | nil => rfl
      | cons v vs ih => simp [TwoStepLaw.listProd_cons, ih, E.law.central_mul]
    dsimp only [Cprod]
    rw [hΦ_list, List.map_flatMap]
    have hmap_eq : (List.finRange L).flatMap (fun s ↦
        (((List.finRange L).filter fun r ↦ r < s).map fun r ↦
          ⁅gGen (idx r), gGen (idx s)⁆ ^ K r s).map E.Φ) =
        ((List.finRange L).flatMap fun s ↦
          ((List.finRange L).filter fun r ↦ r < s).map fun r ↦
            (K r s : ℝ) • E.law.ω (e (idx r)) (e (idx s))).map fun v ↦ (0, v) := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun s _ ↦ ?_
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun r _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [twoStepEmbedding_map_pow, twoStepEmbedding_map_comm, smul_zero]
    rw [hmap_eq, hlist_central]
    congr 1
    have hsum_flat : ∀ (ls : List (Fin L)) (F : Fin L → List (Fin E.b → ℝ)),
        (ls.flatMap F).sum = (ls.map fun s ↦ (F s).sum).sum := by
      intro ls F; induction ls with
      | nil => simp
      | cons s ss ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [hsum_flat]
    have houter : ((List.finRange L).map fun s ↦
          (((List.finRange L).filter fun r ↦ r < s).map fun r ↦
            (K r s : ℝ) • E.law.ω (e (idx r)) (e (idx s))).sum).sum =
        ∑ s : Fin L, (((List.finRange L).filter fun r ↦ r < s).map fun r ↦
          (K r s : ℝ) • E.law.ω (e (idx r)) (e (idx s))).sum := by
      rw [← Fin.sum_ofFn]
      congr 1; refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [houter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hnodup : ((List.finRange L).filter fun r ↦ r < s).Nodup :=
      (List.nodup_finRange L).filter _
    rw [← List.sum_toFinset _ hnodup]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp
  -- Now bound both coordinates of `u = W⁻¹ * g`!
  let u : G := W⁻¹ * g
  have hΦ_u : E.Φ u = E.law.mul (E.law.inv (E.Φ W)) (E.Φ g) := by
    rw [E.map_mul, E.map_inv]
  have hΦ_W : E.Φ W = E.law.mul (E.Φ h) (E.Φ Cprod) := by rw [hW_eq, E.map_mul]
  let lh : List (Fin k × ℝ) := (List.finRange L).map fun r ↦ (idx r, (m r : ℝ))
  have hlh_len : lh.length = L := by simp [lh]
  have hlh_get (p : Fin lh.length) :
      lh.get p = (idx (p.cast hlh_len), (m (p.cast hlh_len) : ℝ)) := by
    simp [lh, Fin.cast]
  have hΦ_h1 : (E.Φ h).1 = ∑ r : Fin L, (m r : ℝ) • e (idx r) := by
    rw [hΦ_h, evalCont_fst]
    refine Fintype.sum_equiv (finCongr hlh_len) _ _ fun p ↦ ?_
    rw [hlh_get p]; rfl
  have hΦ_g1 : (E.Φ g).1 = ∑ r : Fin L, t r • e (idx r) := by
    rw [← hl_eval', evalCont_fst]
  have hΦ_h2 : (E.Φ h).2 =
      (∑ r : Fin L, (m r : ℝ) • z (idx r)) +
        (1 / 2 : ℝ) • ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          ((m r : ℝ) * (m s : ℝ)) • E.law.ω (e (idx r)) (e (idx s)) := by
    rw [hΦ_h, evalCont_snd]
    congr 1
    · refine Fintype.sum_equiv (finCongr hlh_len) _ _ fun p ↦ ?_
      rw [hlh_get p]; rfl
    · congr 1
      refine Fintype.sum_equiv (finCongr hlh_len) _ _ fun p ↦ ?_
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv (finCongr hlh_len) _ _ fun q ↦ ?_
      by_cases hlt : p < q
      · have hlt' : finCongr hlh_len p < finCongr hlh_len q := hlt
        simp only [hlt, hlt', ↓reduceIte]
        simp [List.get_eq_getElem, Fin.cast]
      · have hlt' : ¬ finCongr hlh_len p < finCongr hlh_len q := hlt
        simp only [hlt, hlt', ↓reduceIte]
  have hΦ_g2 : (E.Φ g).2 =
      (∑ r : Fin L, t r • z (idx r)) +
        (1 / 2 : ℝ) • ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          (t r * t s) • E.law.ω (e (idx r)) (e (idx s)) := by
    rw [← hl_eval', evalCont_snd]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_filter _ _).symm
  have hu1_eq : (E.Φ u).1 = ∑ r : Fin L, f r • e (idx r) := by
    rw [hΦ_u, hΦ_W, hΦ_Cprod, E.law.mul_central, TwoStepLaw.inv_def, TwoStepLaw.mul_def]
    simp only [hΦ_h1, hΦ_g1]
    ext α
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ht_eq r]; ring
  have hu1_bd : ∀ α : Fin E.a, |(E.Φ u).1 α| ≤ R₁ := by
    intro α
    rw [hu1_eq, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : Fin L, |(f r • e (idx r)) α|
        ≤ ∑ _ : Fin L, M_e := Finset.sum_le_sum fun r _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hf_nn r)]
          calc f r * |e (idx r) α| ≤ 1 * M_e :=
                mul_le_mul (hf_lt r).le (hMe (idx r) α) (abs_nonneg _) zero_le_one
            _ = M_e := one_mul M_e
      _ = (L : ℝ) * M_e := by simp
      _ ≤ (N₀ : ℝ) * M_e :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl_len)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  -- Compute `(E.Φ u).2` explicitly via the bilinear cancellation identity.
  have hω_cross : E.law.ω (E.Φ h).1 (E.Φ g).1 =
      ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
        ((m r : ℝ) * t s - (m s : ℝ) * t r) • E.law.ω (e (idx r)) (e (idx s)) := by
    rw [hΦ_h1, hΦ_g1]
    rw [map_sum E.law.ω, LinearMap.sum_apply]
    have h1 : ∀ r : Fin L, E.law.ω ((m r : ℝ) • e (idx r)) (∑ s : Fin L, t s • e (idx s)) =
        ∑ s : Fin L, ((m r : ℝ) * t s) • E.law.ω (e (idx r)) (e (idx s)) := fun r ↦ by
      rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_smul]
    simp_rw [h1]
    have hsplit : ∀ r : Fin L,
        ∑ s : Fin L, ((m r : ℝ) * t s) • E.law.ω (e (idx r)) (e (idx s)) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          ((m r : ℝ) * t s) • E.law.ω (e (idx r)) (e (idx s))) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ s < r),
          ((m r : ℝ) * t s) • E.law.ω (e (idx r)) (e (idx s))) := fun r ↦ by
      have hdisj : Disjoint (Finset.univ.filter fun s : Fin L ↦ r < s)
          (Finset.univ.filter fun s : Fin L ↦ s < r) := by
        rw [Finset.disjoint_filter]; intro s _ h1' h2'; exact lt_asymm h1' h2'
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hs
      have hrs : r = s := le_antisymm hs.2 hs.1
      subst hrs; rw [E.law.skew, smul_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ s < r),
          ((m r : ℝ) * t s) • E.law.ω (e (idx r)) (e (idx s))) =
        ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          (-((m s : ℝ) * t r)) • E.law.ω (e (idx r)) (e (idx s)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hlt : r < s
      · simp [hlt, E.law.skew_symm (e (idx s)) (e (idx r))]
      · simp [hlt]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← add_smul]; ring_nf
  have hK_swap :
      (∑ s : Fin L, ∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r < s),
        (K r s : ℝ) • E.law.ω (e (idx r)) (e (idx s))) =
      ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
        (K r s : ℝ) • E.law.ω (e (idx r)) (e (idx s)) := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  have hu2_eq : (E.Φ u).2 =
      (∑ r : Fin L, f r • z (idx r)) +
        (∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          (f r * (m s : ℝ) - (K r s : ℝ)) • E.law.ω (e (idx r)) (e (idx s))) +
        (1 / 2 : ℝ) • ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          (f r * f s) • E.law.ω (e (idx r)) (e (idx s)) := by
    rw [hΦ_u, hΦ_W, hΦ_Cprod, E.law.mul_central, TwoStepLaw.inv_def, TwoStepLaw.mul_def]
    simp only [map_neg, LinearMap.neg_apply, smul_neg, hΦ_h2, hΦ_g2, hω_cross, hK_swap]
    ext β
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (-(∑ r : Fin L, (m r : ℝ) * z (idx r) β)) + ∑ r : Fin L, t r * z (idx r) β =
        ∑ r : Fin L, f r * z (idx r) β := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [ht_eq r]; ring
    have hquad :
        (-(1 / 2 * ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
            (m r : ℝ) * (m s : ℝ) * E.law.ω (e (idx r)) (e (idx s)) β) -
          (∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
            (K r s : ℝ) * E.law.ω (e (idx r)) (e (idx s)) β)) +
        (1 / 2 * ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
            t r * t s * E.law.ω (e (idx r)) (e (idx s)) β) -
        (1 / 2 * ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
            ((m r : ℝ) * t s - (m s : ℝ) * t r) * E.law.ω (e (idx r)) (e (idx s)) β) =
        (∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
            (f r * (m s : ℝ) - (K r s : ℝ)) * E.law.ω (e (idx r)) (e (idx s)) β) +
        1 / 2 * ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
            f r * f s * E.law.ω (e (idx r)) (e (idx s)) β := by
      simp_rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ht_eq r, ht_eq s]; ring
    linarith
  have hu2_bd : ∀ β : Fin E.b, |(E.Φ u).2 β| ≤ R₂ := by
    intro β
    rw [hu2_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hMω_nn : 0 ≤ M_ω :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hMz_nn : 0 ≤ M_z :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : |∑ r : Fin L, f r * z (idx r) β| ≤ (N₀ : ℝ) * M_z := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin L, |f r * z (idx r) β|
          ≤ ∑ _ : Fin L, M_z := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul, abs_of_nonneg (hf_nn r)]
            calc f r * |z (idx r) β| ≤ 1 * M_z :=
                  mul_le_mul (hf_lt r).le (hMz (idx r) β) (abs_nonneg _) zero_le_one
              _ = M_z := one_mul M_z
        _ = (L : ℝ) * M_z := by simp
        _ ≤ (N₀ : ℝ) * M_z := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl_len) hMz_nn
    have h2' : |∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          (f r * (m s : ℝ) - (K r s : ℝ)) * E.law.ω (e (idx r)) (e (idx s)) β| ≤
        (N₀ : ℝ) ^ 2 * M_ω := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
              |(f r * (m s : ℝ) - (K r s : ℝ)) * E.law.ω (e (idx r)) (e (idx s)) β|
          ≤ ∑ _ : Fin L, ∑ _ : Fin L, M_ω := Finset.sum_le_sum fun r _ ↦
            (Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul]
              calc |f r * (m s : ℝ) - (K r s : ℝ)| * |E.law.ω (e (idx r)) (e (idx s)) β|
                  ≤ 1 * M_ω := mul_le_mul (hK_err r s) (hMω (idx r) (idx s) β)
                    (abs_nonneg _) zero_le_one
                _ = M_ω := one_mul M_ω).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ hMω_nn)
        _ = (L : ℝ) ^ 2 * M_ω := by simp [sq, mul_assoc]
        _ ≤ (N₀ : ℝ) ^ 2 * M_ω := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl_len) 2) hMω_nn
    have h3 : |1 / 2 * ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
          f r * f s * E.law.ω (e (idx r)) (e (idx s)) β| ≤
        (1 / 2 : ℝ) * (N₀ : ℝ) ^ 2 * M_ω := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin L, ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ r < s),
              |f r * f s * E.law.ω (e (idx r)) (e (idx s)) β|
          ≤ ∑ _ : Fin L, ∑ _ : Fin L, M_ω := Finset.sum_le_sum fun r _ ↦
            (Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (hf_nn r), abs_of_nonneg (hf_nn s)]
              have hff : f r * f s ≤ 1 := by
                calc f r * f s ≤ 1 * 1 := mul_le_mul (hf_lt r).le (hf_lt s).le (hf_nn s) zero_le_one
                  _ = 1 := one_mul 1
              calc f r * f s * |E.law.ω (e (idx r)) (e (idx s)) β|
                  ≤ 1 * M_ω := mul_le_mul hff (hMω (idx r) (idx s) β) (abs_nonneg _) zero_le_one
                _ = M_ω := one_mul M_ω).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ hMω_nn)
        _ = (L : ℝ) ^ 2 * M_ω := by simp [sq, mul_assoc]
        _ ≤ (N₀ : ℝ) ^ 2 * M_ω := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl_len) 2) hMω_nn
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    dsimp only [R₂]; linarith
  have hu_ball : u ∈ Group.wordBall S K_box := hK_box u hu1_bd hu2_bd
  have hg_eq : g = W * u := by simp [u]
  rw [hg_eq, show n + (2 * N₀ ^ 2 + K_box) = (n + 2 * N₀ ^ 2) + K_box by omega,
    Group.wordBall_add]
  exact Finset.mul_mem_mul hW_ball hu_ball

end Sandwich


end PaperLib.GroupTheory.Growth
