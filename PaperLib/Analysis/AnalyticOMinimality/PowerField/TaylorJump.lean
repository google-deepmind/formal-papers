module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.HadamardPoly
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.FiberCut
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# `y`-Taylor Polynomials, Ideal Matrices, and the Hilbert-Jump Contradiction

This module bridges the pure polynomial bound in `HadamardPoly` with `PowerVar` polynomials on
`closedPowerBox n m`, proving that a constant-rank stratum of the truncated `y`-Taylor ideal
matrix cannot support a Lipschitz section meeting the closure of a nonsingular-in-`y` piece.

Main results:
- `Real.pderivY_comm`, `Real.iterPderivY`, `Real.dirDerivY`: commuting iterated `y`-partial
  derivatives and directional derivatives on `MvPolynomial (PowerVar n m s) ℝ`.
- `Real.taylorPolyYSingle`, `Real.taylorPolyY`, `Real.idealMatrixPoly`: formal degree-`≤ N`
  `y`-Taylor polynomials and their polynomial ideal multiplication matrix.
- `Real.taylor_remainder_evalPowerPolyVec`: uniform 1D Taylor remainder bound along `y`-segments
  inside `closedPowerBox n m`.
- `Real.not_const_rank_idealMatrix_at_closure`: the Hilbert-jump contradiction ruling out a
  Lipschitz section on a constant-rank ideal-matrix stratum meeting `closure M`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

/-! ### 1. Commuting `y`-Partial Derivatives and Directional Derivatives -/

lemma pderivY_C {n m s : ℕ} (exps : Fin s → ℝ) (j : Fin m) (c : ℝ) :
    pderivY (n := n) exps j (MvPolynomial.C c) = 0 := by
  simp [pderivY_def]

lemma pderivY_add {n m s : ℕ} (exps : Fin s → ℝ) (j : Fin m)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j (P + Q) = pderivY exps j P + pderivY exps j Q := by
  simp only [pderivY_def, map_add, mul_add, Finset.sum_add_distrib]
  ring

lemma pderivY_mul {n m s : ℕ} (exps : Fin s → ℝ) (j : Fin m)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j (P * Q) = pderivY exps j P * Q + P * pderivY exps j Q := by
  simp only [pderivY_def, Derivation.leibniz, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ x : Fin s, MvPolynomial.C (exps x) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, x)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
        (Q * MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, x)))) P) =
      ∑ x : Fin s, MvPolynomial.C (exps x) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, x)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
        MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, x)))) P * Q :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ x : Fin s, MvPolynomial.C (exps x) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, x)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
        (P * MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, x)))) Q) =
      ∑ x : Fin s, P * (MvPolynomial.C (exps x) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, x)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
        MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, x)))) Q) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2]
  ring

lemma pderivY_C_mul {n m s : ℕ} (exps : Fin s → ℝ) (j : Fin m) (c : ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j (MvPolynomial.C c * P) = MvPolynomial.C c * pderivY exps j P := by
  rw [pderivY_mul, pderivY_C, zero_mul, zero_add]

lemma pderivY_sum {n m s : ℕ} {ι : Type*} (exps : Fin s → ℝ) (j : Fin m)
    (t : Finset ι) (f : ι → MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j (∑ i ∈ t, f i) = ∑ i ∈ t, pderivY exps j (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [pderivY_def]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pderivY_add, ih]

lemma pderivY_X_of_ne {n m s : ℕ} (exps : Fin s → ℝ) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    pderivY (n := n) exps j₁ (MvPolynomial.X (Sum.inr (Sum.inl j₂))) = 0 ∧
    pderivY (n := n) exps j₁ (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j₂)))) = 0 ∧
    ∀ l : Fin s, pderivY (n := n) exps j₁
      (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j₂, l))))) = 0 := by
  refine ⟨?_, ?_, fun l ↦ ?_⟩
  · simp [pderivY_def, MvPolynomial.pderiv_X, hne]
  · simp [pderivY_def, MvPolynomial.pderiv_X, hne]
  · simp [pderivY_def, MvPolynomial.pderiv_X, hne]

/-- Formal `y`-partial derivatives commute on `MvPolynomial (PowerVar n m s) ℝ`. -/
lemma pderivY_comm {n m s : ℕ} (exps : Fin s → ℝ) (j₁ j₂ : Fin m)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j₁ (pderivY exps j₂ P) = pderivY exps j₂ (pderivY exps j₁ P) := by
  by_cases heq : j₁ = j₂
  · subst heq; rfl
  · induction P using MvPolynomial.induction_on with
    | C c => simp [pderivY_def]
    | add p q ihp ihq => simp only [pderivY_add, ihp, ihq]
    | mul_X p v ihp =>
      have hX : pderivY (n := n) exps j₁ (pderivY exps j₂ (MvPolynomial.X v)) =
          pderivY exps j₂ (pderivY exps j₁ (MvPolynomial.X v)) := by
        have hv : ∀ (k₁ k₂ : Fin m), k₁ ≠ k₂ →
            pderivY (n := n) exps k₁ (pderivY exps k₂ (MvPolynomial.X v)) = 0 := by
          intro k₁ k₂ hne
          rcases v with i | j | j | ⟨j, l⟩
          · simp [pderivY_def]
          · by_cases hjk : j = k₂
            · subst hjk
              have hval : pderivY (n := n) exps j (MvPolynomial.X (Sum.inr (Sum.inl j))) = 1 := by
                simp [pderivY_def, MvPolynomial.pderiv_X]
              rw [hval]
              have h1 : (1 : MvPolynomial (PowerVar n m s) ℝ) = MvPolynomial.C 1 := rfl
              rw [h1, pderivY_C]
            · rw [(pderivY_X_of_ne exps (Ne.symm hjk)).1]; simp [pderivY_def]
          · by_cases hjk : j = k₂
            · subst hjk
              have hval : pderivY (n := n) exps j
                  (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) =
                  MvPolynomial.C (-1) *
                    (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) ^ 2) := by
                simp [pderivY_def, MvPolynomial.pderiv_X]
              rw [hval, pderivY_C_mul, sq, pderivY_mul, (pderivY_X_of_ne exps hne).2.1]
              ring
            · rw [(pderivY_X_of_ne exps (Ne.symm hjk)).2.1]; simp [pderivY_def]
          · by_cases hjk : j = k₂
            · subst hjk
              have hval : pderivY (n := n) exps j
                  (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l))))) =
                  MvPolynomial.C (exps l) *
                    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
                    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) := by
                rw [pderivY_def]
                simp [MvPolynomial.pderiv_X, Pi.single_apply]
              rw [hval, mul_assoc, pderivY_C_mul, pderivY_mul,
                (pderivY_X_of_ne exps hne).2.2 l, (pderivY_X_of_ne exps hne).2.1]
              ring
            · rw [(pderivY_X_of_ne exps (Ne.symm hjk)).2.2 l]; simp [pderivY_def]
        rw [hv j₁ j₂ heq, hv j₂ j₁ (Ne.symm heq)]
      simp only [pderivY_mul, pderivY_add, ihp, hX]
      ring

lemma pderivY_iterate_comm {n m s : ℕ} (exps : Fin s → ℝ) (j₁ j₂ : Fin m) (k : ℕ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j₁ ((pderivY exps j₂)^[k] P) = (pderivY exps j₂)^[k] (pderivY exps j₁ P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderivY_comm, ih]

/-- Iterated formal `y`-partial derivative `D_y^α P` for a multi-index `α : Fin m → ℕ`. -/
noncomputable def iterPderivY {n m s : ℕ} (exps : Fin s → ℝ) (α : Fin m → ℕ)
    (P : MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  (List.finRange m).foldr (fun j Q ↦ (pderivY exps j)^[α j] Q) P

lemma iterPderivY_def {n m s : ℕ} (exps : Fin s → ℝ) (α : Fin m → ℕ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    iterPderivY exps α P = (List.finRange m).foldr (fun j Q ↦ (pderivY exps j)^[α j] Q) P := rfl

@[simp] lemma iterPderivY_zero {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    iterPderivY exps (fun _ ↦ 0) P = P := by
  simp [iterPderivY_def]

lemma foldr_pderivY_update_of_notMem {n m s : ℕ} (exps : Fin s → ℝ) (α : Fin m → ℕ)
    (j : Fin m) (l : List (Fin m)) (hj : j ∉ l) (P : MvPolynomial (PowerVar n m s) ℝ) :
    l.foldr (fun i Q ↦ (pderivY exps i)^[Function.update α j (α j + 1) i] Q) P =
      l.foldr (fun i Q ↦ (pderivY exps i)^[α i] Q) P := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at hj
    simp only [List.foldr_cons, Function.update_of_ne (Ne.symm hj.1), ih hj.2]

lemma foldr_pderivY_comm {n m s : ℕ} (exps : Fin s → ℝ) (α : Fin m → ℕ) (j : Fin m)
    (l : List (Fin m)) (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j (l.foldr (fun i Q ↦ (pderivY exps i)^[α i] Q) P) =
      l.foldr (fun i Q ↦ (pderivY exps i)^[α i] Q) (pderivY exps j P) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, pderivY_iterate_comm, ih]

lemma iterPderivY_update_succ {n m s : ℕ} (exps : Fin s → ℝ) (α : Fin m → ℕ) (j : Fin m)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    iterPderivY exps (Function.update α j (α j + 1)) P =
      pderivY exps j (iterPderivY exps α P) := by
  rw [iterPderivY_def, iterPderivY_def]
  have haux : ∀ (l : List (Fin m)), l.Nodup → j ∈ l →
      l.foldr (fun i Q ↦ (pderivY exps i)^[Function.update α j (α j + 1) i] Q) P =
        pderivY exps j (l.foldr (fun i Q ↦ (pderivY exps i)^[α i] Q) P) := by
    intro l hnd hj
    induction l with
    | nil => cases hj
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hj with rfl | hjt
      · rw [Function.update_self, Function.iterate_succ_apply',
          foldr_pderivY_update_of_notMem exps α j t hnd.1]
      · have hne : a ≠ j := fun h ↦ hnd.1 (h ▸ hjt)
        rw [Function.update_of_ne hne, ih hnd.2 hjt, pderivY_iterate_comm]
  exact haux (List.finRange m) (List.nodup_finRange m) (List.mem_finRange j)

lemma iterPderivY_pderivY_comm {n m s : ℕ} (exps : Fin s → ℝ) (α : Fin m → ℕ) (j : Fin m)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j (iterPderivY exps α P) = iterPderivY exps α (pderivY exps j P) :=
  foldr_pderivY_comm exps α j (List.finRange m) P

/-- Formal directional derivative along a `y`-vector `u : Fin m → ℝ`. -/
noncomputable def dirDerivY {n m s : ℕ} (exps : Fin s → ℝ) (u : Fin m → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  ∑ j : Fin m, MvPolynomial.C (u j) * pderivY exps j P

lemma dirDerivY_def {n m s : ℕ} (exps : Fin s → ℝ) (u : Fin m → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    dirDerivY exps u P = ∑ j : Fin m, MvPolynomial.C (u j) * pderivY exps j P := rfl

lemma dirDerivY_add {n m s : ℕ} (exps : Fin s → ℝ) (u : Fin m → ℝ)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    dirDerivY exps u (P + Q) = dirDerivY exps u P + dirDerivY exps u Q := by
  simp only [dirDerivY_def, pderivY_add, mul_add, Finset.sum_add_distrib]

lemma dirDerivY_C_mul {n m s : ℕ} (exps : Fin s → ℝ) (u : Fin m → ℝ) (c : ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    dirDerivY exps u (MvPolynomial.C c * P) = MvPolynomial.C c * dirDerivY exps u P := by
  simp only [dirDerivY_def, pderivY_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma dirDerivY_sum {n m s : ℕ} {ι : Type*} (exps : Fin s → ℝ) (u : Fin m → ℝ)
    (t : Finset ι) (f : ι → MvPolynomial (PowerVar n m s) ℝ) :
    dirDerivY exps u (∑ i ∈ t, f i) = ∑ i ∈ t, dirDerivY exps u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [dirDerivY_def, pderivY_def]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dirDerivY_add, ih]

lemma hasDerivAt_evalPowerPolyVec_line {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (x : Fin n → ℝ) (y₀ u : Fin m → ℝ) {t : ℝ}
    (hpos : Fin.append x (y₀ + t • u) ∈ posYDomain n m) :
    HasDerivAt (fun τ : ℝ ↦ evalPowerPolyVec exps P (Fin.append x (y₀ + τ • u)))
      (evalPowerPolyVec exps (dirDerivY exps u P) (Fin.append x (y₀ + t • u))) t := by
  let γ : ℝ → Fin (n + m) → ℝ := fun τ ↦ Fin.append x (y₀ + τ • u)
  let v : Fin (n + m) → ℝ := Fin.append (0 : Fin n → ℝ) u
  have hγ : HasDerivAt γ v t := by
    rw [hasDerivAt_pi]
    intro r
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · simpa only [γ, v, Fin.append_left, Pi.zero_apply] using hasDerivAt_const t (x i)
    · have h1 : HasDerivAt (fun τ : ℝ ↦ y₀ j + τ * u j) (0 + 1 * u j) t :=
        (hasDerivAt_const t (y₀ j)).add ((hasDerivAt_id t).mul_const (u j))
      simpa only [γ, v, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        zero_add, one_mul] using h1
  have hf := (hasFDerivAt_evalPowerPolyVec exps P hpos).comp_hasDerivAt t hγ
  change HasDerivAt (evalPowerPolyVec exps P ∘ γ) _ t
  convert hf using 1
  rw [dirDerivY_def, evalPowerPolyVec_sum]
  rw [Fin.sum_univ_add, add_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, v,
    Fin.append_left, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Fin.append_right,
    pderivPower_natAdd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalPowerPolyVec_mul, evalPowerPolyVec_C, mul_comm]

/-- Multinomial expansion of `(dirDerivY exps u)^[k] P / k!`. -/
lemma iterate_dirDerivY_eq_sum {n m s : ℕ} (exps : Fin s → ℝ) (u : Fin m → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (k : ℕ) :
    MvPolynomial.C ((k.factorial : ℝ)⁻¹) * ((dirDerivY exps u)^[k] P) =
      ∑ α : DegIdx m k,
        if ∑ j : Fin m, (α.val j : ℕ) = k then
          MvPolynomial.C ((∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
              ∏ j : Fin m, u j ^ (α.val j : ℕ)) *
            iterPderivY exps (fun j ↦ (α.val j : ℕ)) P
        else 0 := by
  classical
  induction k with
  | zero =>
    let α₀ : DegIdx m 0 := ⟨fun _ ↦ ⟨0, Nat.zero_lt_one⟩, by simp⟩
    rw [Finset.sum_eq_single α₀]
    · simp [α₀]
    · intro α _ hne
      exfalso; apply hne
      ext j
      exact Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp (α.val j).isLt).le
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ k ih =>
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : ((k + 1).factorial : ℝ)⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    rw [hfac, map_mul, mul_assoc, Function.iterate_succ_apply',
      ← dirDerivY_C_mul, ih, dirDerivY_sum]
    have hstep_term : ∀ α : DegIdx m k,
        dirDerivY exps u (if ∑ j : Fin m, (α.val j : ℕ) = k then
            MvPolynomial.C ((∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
                ∏ j : Fin m, u j ^ (α.val j : ℕ)) *
              iterPderivY exps (fun j ↦ (α.val j : ℕ)) P
          else 0) =
        ∑ i : Fin m,
          if ∑ j : Fin m, (α.val j : ℕ) = k then
            MvPolynomial.C (u i * (∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
                ∏ j : Fin m, u j ^ (α.val j : ℕ)) *
              iterPderivY exps (Function.update (fun j ↦ (α.val j : ℕ)) i ((α.val i : ℕ) + 1)) P
          else 0 := by
      intro α
      split_ifs with hα
      · rw [dirDerivY_C_mul, dirDerivY_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iterPderivY_update_succ, ← mul_assoc, ← map_mul]
        congr 2; ring
      · simp [dirDerivY_def, pderivY_def]
    simp_rw [hstep_term]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hreidx : ∀ (i : Fin m),
        ∑ α : DegIdx m k,
            (if ∑ j : Fin m, (α.val j : ℕ) = k then
              MvPolynomial.C (u i * (∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
                  ∏ j : Fin m, u j ^ (α.val j : ℕ)) *
                iterPderivY exps (Function.update (fun j ↦ (α.val j : ℕ)) i ((α.val i : ℕ) + 1)) P
            else 0) =
        ∑ β : DegIdx m (k + 1),
          if ∑ j : Fin m, (β.val j : ℕ) = k + 1 then
            MvPolynomial.C (((β.val i : ℕ) : ℝ) *
                (∏ j : Fin m, ((β.val j : ℕ).factorial : ℝ))⁻¹ *
                ∏ j : Fin m, u j ^ (β.val j : ℕ)) *
              iterPderivY exps (fun j ↦ (β.val j : ℕ)) P
          else 0 := by
      intro i
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hsub_zero : ∑ β ∈ Finset.univ.filter (fun β : DegIdx m (k + 1) ↦
            ∑ j : Fin m, (β.val j : ℕ) = k + 1),
            MvPolynomial.C (((β.val i : ℕ) : ℝ) *
                (∏ j : Fin m, ((β.val j : ℕ).factorial : ℝ))⁻¹ *
                ∏ j : Fin m, u j ^ (β.val j : ℕ)) *
              iterPderivY exps (fun j ↦ (β.val j : ℕ)) P =
          ∑ β ∈ Finset.univ.filter (fun β : DegIdx m (k + 1) ↦
            ∑ j : Fin m, (β.val j : ℕ) = k + 1 ∧ 0 < (β.val i : ℕ)),
            MvPolynomial.C (((β.val i : ℕ) : ℝ) *
                (∏ j : Fin m, ((β.val j : ℕ).factorial : ℝ))⁻¹ *
                ∏ j : Fin m, u j ^ (β.val j : ℕ)) *
              iterPderivY exps (fun j ↦ (β.val j : ℕ)) P := by
        symm
        refine Finset.sum_subset (fun β hβ ↦ ?_) (fun β hβ hnot ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢; exact hβ.1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt,
            Nat.le_zero] at hβ hnot
          have hi0 : (β.val i : ℕ) = 0 := hnot hβ
          simp [hi0]
      rw [hsub_zero]
      refine Finset.sum_bij
        (fun (α : DegIdx m k) hα ↦
          ⟨fun j ↦ if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
            else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩, by
            have hsum_eq : ∑ j : Fin m, (if j = i then (α.val i : ℕ) + 1 else (α.val j : ℕ)) =
                (∑ j : Fin m, (α.val j : ℕ)) + 1 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase Finset.univ (fun j ↦ (α.val j : ℕ)) (Finset.mem_univ i)]
              simp only [↓reduceIte]
              have hrest : ∑ j ∈ Finset.univ.erase i,
                  (if j = i then (α.val i : ℕ) + 1 else (α.val j : ℕ)) =
                  ∑ j ∈ Finset.univ.erase i, (α.val j : ℕ) :=
                Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
              rw [hrest]; omega
            have hsum' : ∑ j : Fin m,
                ((if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
                  else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k + 2)) : ℕ) =
                (∑ j : Fin m, (α.val j : ℕ)) + 1 := by
              convert hsum_eq using 2 with j
              split_ifs <;> rfl
            rw [hsum']
            exact Nat.succ_le_succ α.property⟩)
        ?_ ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        refine ⟨?_, by simp⟩
        have hsum_eq : ∑ j : Fin m,
            ((if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
              else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k + 2)) : ℕ) =
            (∑ j : Fin m, (α.val j : ℕ)) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j ↦ (α.val j : ℕ)) (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : ∑ j ∈ Finset.univ.erase i,
              ((if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
                else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k + 2)) : ℕ) =
              ∑ j ∈ Finset.univ.erase i, (α.val j : ℕ) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          rw [hrest]; omega
        rw [hsum_eq, hα]
      · intro α₁ _ α₂ _ hEq
        ext j
        have hj := congrArg (fun γ : DegIdx m (k + 1) ↦ (γ.val j : ℕ)) hEq
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte] at hj; omega
        · simp only [hji, ↓reduceIte] at hj; exact hj
      · intro β hβ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
        have hlt_j : ∀ j : Fin m, (if j = i then (β.val i : ℕ) - 1 else (β.val j : ℕ)) < k + 1 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]; have := (β.val j).isLt; omega
          · simp only [hji, ↓reduceIte]
            have hle : (β.val j : ℕ) + (β.val i : ℕ) ≤ ∑ r : Fin m, (β.val r : ℕ) := by
              have hpair : ({j, i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun r : Fin m ↦ (β.val r : ℕ)) hpair (fun _ _ _ ↦ Nat.zero_le _)
              rwa [Finset.sum_pair hji] at hsum_pair
            omega
        have hsum_α : ∑ j : Fin m, (if j = i then (β.val i : ℕ) - 1 else (β.val j : ℕ)) = k := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hβ_sum := hβ.1
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (β.val j : ℕ)) (Finset.mem_univ i)]
            at hβ_sum
          simp only [↓reduceIte]
          have hrest : ∑ j ∈ Finset.univ.erase i,
              (if j = i then (β.val i : ℕ) - 1 else (β.val j : ℕ)) =
              ∑ j ∈ Finset.univ.erase i, (β.val j : ℕ) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          rw [hrest]; omega
        let α : DegIdx m k :=
            ⟨fun j ↦ ⟨if j = i then (β.val i : ℕ) - 1 else (β.val j : ℕ), hlt_j j⟩,
          by simpa only using hsum_α.le⟩
        refine ⟨α, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsum_α, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, α]; omega
        · simp only [hji, ↓reduceIte, α]
      · intro α _
        have hfn : Function.update (fun j : Fin m ↦ (α.val j : ℕ)) i ((α.val i : ℕ) + 1) =
            fun j ↦ ((if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
              else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k + 2)) : ℕ) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hfn]
        congr 2
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((α.val j : ℕ).factorial : ℝ))
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦
            ((((if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
              else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k +
                  2)) : ℕ).factorial) : ℝ))
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ u j ^ (α.val j : ℕ)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ u j ^ ((if j = i then
            ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
            else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k + 2)) : ℕ))
              (Finset.mem_univ i)]
        have hrest_fac : ∏ j ∈ Finset.univ.erase i,
            ((((if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
              else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k +
                  2)) : ℕ).factorial) : ℝ) =
            ∏ j ∈ Finset.univ.erase i, ((α.val j : ℕ).factorial : ℝ) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        have hrest_pow : ∏ j ∈ Finset.univ.erase i,
            u j ^ ((if j = i then ⟨(α.val i : ℕ) + 1, Nat.succ_lt_succ (α.val i).isLt⟩
              else ⟨(α.val j : ℕ), Nat.lt_succ_of_lt (α.val j).isLt⟩ : Fin (k + 2)) : ℕ) =
            ∏ j ∈ Finset.univ.erase i, u j ^ (α.val j : ℕ) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        simp only [↓reduceIte, hrest_fac, hrest_pow, Nat.factorial_succ, Nat.cast_mul, pow_succ',
          mul_inv]
        have hsucc_ne : (((α.val i : ℕ) + 1 : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hsucc_ne]
    simp_rw [hreidx]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : ∑ j : Fin m, (β.val j : ℕ) = k + 1
    · simp only [hβ, ↓reduceIte]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← mul_assoc, ← map_mul]
      congr 2
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hsum_cast : (∑ i : Fin m, ((β.val i : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hβ]
      rw [hsum_cast]
      field_simp [hk_ne]
    · simp [hβ]

/-! ### 2. Formal `y`-Taylor Polynomials and Polynomial Ideal Matrix -/

/-- Degree-`≤ N` `y`-Taylor polynomial of a single `PowerVar` polynomial `f` at point `z`. -/
noncomputable def taylorPolyYSingle {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) : MvPolynomial (Fin m) ℝ :=
  ∑ α : DegIdx m N,
    MvPolynomial.monomial (degIdxToFinsupp α)
      ((∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
        evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) f) z)

lemma taylorPolyYSingle_def {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    taylorPolyYSingle exps N f z =
      ∑ α : DegIdx m N,
        MvPolynomial.monomial (degIdxToFinsupp α)
          ((∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
            evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) f) z) := rfl

lemma coeff_taylorPolyYSingle {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) (α : DegIdx m N) :
    (taylorPolyYSingle exps N f z).coeff (degIdxToFinsupp α) =
      (∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
        evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) f) z := by
  classical
  rw [taylorPolyYSingle_def, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single α]
  · simp [MvPolynomial.coeff_monomial]
  · intro γ _ hne
    have hne' : degIdxToFinsupp γ ≠ degIdxToFinsupp α :=
      fun h ↦ hne (degIdxToFinsupp_injective h)
    simp [MvPolynomial.coeff_monomial, hne'.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma truncPoly_taylorPolyYSingle {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    truncPoly N (taylorPolyYSingle exps N f z) = taylorPolyYSingle exps N f z := by
  rw [truncPoly_def]
  conv_rhs => rw [taylorPolyYSingle_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coeff_taylorPolyYSingle]

lemma eval_taylorPolyYSingle_eq_dirDeriv_sum {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) (u : Fin m → ℝ) :
    MvPolynomial.eval u (taylorPolyYSingle exps N f z) =
      ∑ k ∈ Finset.range (N + 1),
        evalPowerPolyVec exps ((dirDerivY exps u)^[k] f) z / (k.factorial : ℝ) := by
  classical
  have hterm : ∀ k ∈ Finset.range (N + 1),
      evalPowerPolyVec exps ((dirDerivY exps u)^[k] f) z / (k.factorial : ℝ) =
        ∑ α : DegIdx m N,
          if ∑ j : Fin m, (α.val j : ℕ) = k then
            (∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
              evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) f) z *
              ∏ j : Fin m, u j ^ (α.val j : ℕ)
          else 0 := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hid := congrArg (fun Q ↦ evalPowerPolyVec exps Q z) (iterate_dirDerivY_eq_sum exps u f k)
    rw [evalPowerPolyVec_mul, evalPowerPolyVec_C, evalPowerPolyVec_sum] at hid
    rw [div_eq_inv_mul, hid]
    simp_rw [apply_ite (fun Q ↦ evalPowerPolyVec exps Q z), evalPowerPolyVec_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (α : DegIdx m k) _ ↦ ⟨fun j ↦ ⟨(α.val j : ℕ), Nat.lt_succ_of_le (Nat.le_trans
        (Nat.lt_succ_iff.mp (α.val j).isLt) hkN)⟩, α.property.trans hkN⟩)
      ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      exact hα
    · intro α₁ _ α₂ _ hEq
      ext j
      exact congrArg (fun γ : DegIdx m N ↦ (γ.val j : ℕ)) hEq
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      have hlt : ∀ j : Fin m, (β.val j : ℕ) < k + 1 := fun j ↦
        Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hβ.le)
      refine ⟨⟨fun j ↦ ⟨(β.val j : ℕ), hlt j⟩, hβ.le⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hβ, ?_⟩
      ext j; rfl
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      simp only [evalPowerPolyVec_mul, evalPowerPolyVec_C]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, taylorPolyYSingle_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single (∑ j : Fin m, (α.val j : ℕ))]
  · simp only [↓reduceIte, MvPolynomial.eval_monomial, Finsupp.prod]
    congr 1
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
    have h0 : degIdxToFinsupp α j = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [h0]
  · intro k _ hne; simp [Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le α.property)))

lemma pderiv_taylorPolyYSingle {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) (i : Fin m) :
    MvPolynomial.pderiv i (taylorPolyYSingle exps (N + 1) f z) =
      taylorPolyYSingle exps N (pderivY exps i f) z := by
  classical
  ext γ
  rw [taylorPolyYSingle_def, map_sum, MvPolynomial.coeff_sum]
  by_cases hγ : ∑ j : Fin m, γ j ≤ N
  · obtain ⟨β, rfl⟩ := exists_degIdxToFinsupp_of_sum_le hγ
    rw [coeff_taylorPolyYSingle]
    let α₀ : DegIdx m (N + 1) :=
      ⟨fun j ↦ if j = i then ⟨(β.val i : ℕ) + 1, Nat.succ_lt_succ (β.val i).isLt⟩
        else ⟨(β.val j : ℕ), Nat.lt_succ_of_lt (β.val j).isLt⟩, by
        have hsum : ∑ j : Fin m,
            ((if j = i then ⟨(β.val i : ℕ) + 1, Nat.succ_lt_succ (β.val i).isLt⟩
              else ⟨(β.val j : ℕ), Nat.lt_succ_of_lt (β.val j).isLt⟩ : Fin (N + 2)) : ℕ) =
            (∑ j : Fin m, (β.val j : ℕ)) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j ↦ (β.val j : ℕ)) (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : ∑ j ∈ Finset.univ.erase i,
              ((if j = i then ⟨(β.val i : ℕ) + 1, Nat.succ_lt_succ (β.val i).isLt⟩
                else ⟨(β.val j : ℕ), Nat.lt_succ_of_lt (β.val j).isLt⟩ : Fin (N + 2)) : ℕ) =
              ∑ j ∈ Finset.univ.erase i, (β.val j : ℕ) :=
            Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
          rw [hrest]; omega
        rw [hsum]; exact Nat.succ_le_succ β.property⟩
    have hsub₀ : degIdxToFinsupp α₀ - Finsupp.single i 1 = degIdxToFinsupp β := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [α₀]
      · simp [α₀, hji, Finsupp.single_eq_of_ne hji]
    rw [Finset.sum_eq_single α₀]
    · rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, hsub₀]
      simp only [↓reduceIte, degIdxToFinsupp_apply]
      have hfn : (fun j : Fin m ↦ (α₀.val j : ℕ)) =
          Function.update (fun j : Fin m ↦ (β.val j : ℕ)) i ((β.val i : ℕ) + 1) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [α₀]
        · simp [α₀, hji]
      rw [hfn, iterPderivY_update_succ, iterPderivY_pderivY_comm]
      have hfac_eq : (∏ j : Fin m, ((α₀.val j : ℕ).factorial : ℝ)) =
          (((β.val i : ℕ) + 1 : ℕ) : ℝ) * ∏ j : Fin m, ((β.val j : ℕ).factorial : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((β.val j : ℕ).factorial : ℝ))
            (Finset.mem_univ i)]
        have hrest : ∏ j ∈ Finset.univ.erase i, ((α₀.val j : ℕ).factorial : ℝ) =
            ∏ j ∈ Finset.univ.erase i, ((β.val j : ℕ).factorial : ℝ) :=
          Finset.prod_congr rfl fun j hj ↦ by simp [α₀, (Finset.mem_erase.mp hj).1]
        simp only [α₀, ↓reduceIte, hrest, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
      have hval_i : (α₀.val i : ℕ) = (β.val i : ℕ) + 1 := by simp [α₀]
      rw [hfac_eq, hval_i, mul_inv]
      have hne0 : (((β.val i : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hne0]
    · intro α _ hne
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
      by_cases hzero : degIdxToFinsupp α i = 0
      · simp [hzero]
      · have hdiff : degIdxToFinsupp α - Finsupp.single i 1 ≠ degIdxToFinsupp β := by
          intro heq
          apply hne
          ext j
          have hj := congrArg (fun g : Fin m →₀ ℕ ↦ g j) heq
          by_cases hji : j = i
          · subst hji
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
              degIdxToFinsupp_apply] at hj hzero
            simp only [α₀, ↓reduceIte]; omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, Nat.sub_zero,
              degIdxToFinsupp_apply] at hj
            simp only [α₀, hji, ↓reduceIte]; exact hj
        simp [hdiff.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hrhs : (taylorPolyYSingle exps N (pderivY exps i f) z).coeff γ = 0 := by
      rw [← truncPoly_taylorPolyYSingle, coeff_truncPoly]
      simp [hγ]
    rw [hrhs]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
    by_cases hzero : degIdxToFinsupp α i = 0
    · simp [hzero]
    · have hdiff : degIdxToFinsupp α - Finsupp.single i 1 ≠ γ := by
        intro heq
        apply hγ
        rw [← heq]
        have hsum_sub : ∑ j : Fin m, (degIdxToFinsupp α - Finsupp.single i (1 : ℕ)) j + 1 =
            ∑ j : Fin m, degIdxToFinsupp α j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j ↦ degIdxToFinsupp α j) (Finset.mem_univ i)]
          have hrest : ∑ j ∈ Finset.univ.erase i,
                (degIdxToFinsupp α - Finsupp.single i (1 : ℕ)) j =
              ∑ j ∈ Finset.univ.erase i, degIdxToFinsupp α j :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]
          rw [hrest]
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        have hα := sum_degIdxToFinsupp_le α
        omega
      simp [hdiff.symm]

/-- Vector of degree-`≤ N` `y`-Taylor polynomials for an `m`-tuple `h`. -/
noncomputable def taylorPolyY {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    Fin m → MvPolynomial (Fin m) ℝ :=
  fun a ↦ taylorPolyYSingle exps N (h a) z

lemma taylorPolyY_def {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    taylorPolyY exps N h z = fun a ↦ taylorPolyYSingle exps N (h a) z := rfl

/-- Polynomial version of the degree-`≤ N` `y`-Taylor ideal matrix: entries are `PowerVar`
polynomials whose evaluation at `z` equals `idealMatrix N (taylorPolyY exps N h z)`. -/
noncomputable def idealMatrixPoly {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) :
    Matrix (DegIdx m N) (DegIdx m N × Fin m) (MvPolynomial (PowerVar n m s) ℝ) :=
  Matrix.of fun α col ↦
    if ∀ j : Fin m, (col.1.val j : ℕ) ≤ (α.val j : ℕ) then
      MvPolynomial.C
          ((∏ j : Fin m, (((α.val j : ℕ) - (col.1.val j : ℕ)).factorial : ℝ))⁻¹) *
        iterPderivY exps (fun j ↦ (α.val j : ℕ) - (col.1.val j : ℕ)) (h col.2)
    else 0

lemma idealMatrixPoly_def {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) :
    idealMatrixPoly exps N h = Matrix.of fun α col ↦
      if ∀ j : Fin m, (col.1.val j : ℕ) ≤ (α.val j : ℕ) then
        MvPolynomial.C
            ((∏ j : Fin m, (((α.val j : ℕ) - (col.1.val j : ℕ)).factorial : ℝ))⁻¹) *
          iterPderivY exps (fun j ↦ (α.val j : ℕ) - (col.1.val j : ℕ)) (h col.2)
      else 0 := rfl

lemma evalPowerPolyVec_idealMatrixPoly {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ)
    (α : DegIdx m N) (col : DegIdx m N × Fin m) :
    evalPowerPolyVec exps (idealMatrixPoly exps N h α col) z =
      idealMatrix N (taylorPolyY exps N h z) α col := by
  rcases col with ⟨γ, a⟩
  rw [idealMatrixPoly_def, Matrix.of_apply, idealMatrix_apply_eq]
  split_ifs with hle
  · have hdeg : ∑ j : Fin m, ((α.val j : ℕ) - (γ.val j : ℕ)) ≤ N :=
      (Finset.sum_le_sum fun j _ ↦ Nat.sub_le _ _).trans α.property
    have hlt : ∀ j : Fin m, (α.val j : ℕ) - (γ.val j : ℕ) < N + 1 := fun j ↦
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (α.val j).isLt
    let δ : DegIdx m N := ⟨fun j ↦ ⟨(α.val j : ℕ) - (γ.val j : ℕ), hlt j⟩, hdeg⟩
    have hδ : degIdxToFinsupp δ = degIdxToFinsupp α - degIdxToFinsupp γ := by
      ext j; simp [δ]
    rw [← hδ, taylorPolyY_def, coeff_taylorPolyYSingle, evalPowerPolyVec_mul, evalPowerPolyVec_C]
  · simp

/-- `r × r` minor polynomial of `idealMatrixPoly exps N h`. -/
noncomputable def idealMinorPoly {n m s r : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ)
    (rowEmb : Fin r → DegIdx m N) (colEmb : Fin r → DegIdx m N × Fin m) :
    MvPolynomial (PowerVar n m s) ℝ :=
  ((idealMatrixPoly exps N h).submatrix rowEmb colEmb).det

lemma idealMinorPoly_def {n m s r : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ)
    (rowEmb : Fin r → DegIdx m N) (colEmb : Fin r → DegIdx m N × Fin m) :
    idealMinorPoly exps N h rowEmb colEmb =
      ((idealMatrixPoly exps N h).submatrix rowEmb colEmb).det := rfl

lemma evalPowerPolyVec_idealMinorPoly {n m s r : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ)
    (rowEmb : Fin r → DegIdx m N) (colEmb : Fin r → DegIdx m N × Fin m)
    (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (idealMinorPoly exps N h rowEmb colEmb) z =
      ((idealMatrix N (taylorPolyY exps N h z)).submatrix rowEmb colEmb).det := by
  rw [idealMinorPoly_def, evalPowerPolyVec_det]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.submatrix_apply]
  exact evalPowerPolyVec_idealMatrixPoly exps N h z (rowEmb a) (colEmb b)

/-- List of all `k × k` minor polynomials of `idealMatrixPoly exps N h`. -/
noncomputable def allIdealMinorPolys {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ) :
    List (MvPolynomial (PowerVar n m s) ℝ) :=
  let e := (Fintype.equivFin ((Fin k → DegIdx m N) × (Fin k → DegIdx m N × Fin m))).symm
  (List.finRange _).map fun idx ↦ idealMinorPoly exps N h (e idx).1 (e idx).2

lemma allIdealMinorPolys_def {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ) :
    allIdealMinorPolys exps N h k =
      let e := (Fintype.equivFin ((Fin k → DegIdx m N) × (Fin k → DegIdx m N × Fin m))).symm
      (List.finRange _).map fun idx ↦ idealMinorPoly exps N h (e idx).1 (e idx).2 := rfl

lemma mem_allIdealMinorPolys_iff {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ)
    (p : MvPolynomial (PowerVar n m s) ℝ) :
    p ∈ allIdealMinorPolys exps N h k ↔
      ∃ (rowEmb : Fin k → DegIdx m N) (colEmb : Fin k → DegIdx m N × Fin m),
        p = idealMinorPoly exps N h rowEmb colEmb := by
  rw [allIdealMinorPolys_def, List.mem_map]
  let e := (Fintype.equivFin ((Fin k → DegIdx m N) × (Fin k → DegIdx m N × Fin m))).symm
  constructor
  · rintro ⟨idx, _, rfl⟩; exact ⟨(e idx).1, (e idx).2, rfl⟩
  · rintro ⟨rowEmb, colEmb, rfl⟩
    refine ⟨e.symm (rowEmb, colEmb), List.mem_finRange _, ?_⟩
    change idealMinorPoly exps N h (e (e.symm (rowEmb, colEmb))).1
      (e (e.symm (rowEmb, colEmb))).2 = _
    rw [Equiv.apply_symm_apply]

/-! ### 3. Uniform `y`-Taylor Remainder Bound -/

/-- Uniform `y`-Taylor remainder bound on `closedPowerBox n m`: for any `PowerVar` polynomial `f`
and degree `N`, there is a constant `C ≥ 0` such that for all `x ∈ [-1, 1]^n` and
`y₀, y ∈ [1/2, 2]^m`,
`|f(x, y) - eval (y - y₀) (taylorPolyYSingle exps N f (x, y₀))| ≤ C ‖y - y₀‖^{N+1}`. -/
theorem taylor_remainder_evalPowerPolyVec {n m s : ℕ} (exps : Fin s → ℝ) (N : ℕ)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Fin n → ℝ) (y₀ y : Fin m → ℝ),
        Fin.append x y₀ ∈ closedPowerBox n m →
        Fin.append x y ∈ closedPowerBox n m →
        |evalPowerPolyVec exps f (Fin.append x y) -
            MvPolynomial.eval (y - y₀) (taylorPolyYSingle exps N f (Fin.append x y₀))| ≤
          C * ‖y - y₀‖ ^ (N + 1) := by
  classical
  have hK_cpt : IsCompact (closedPowerBox n m) := isCompact_closedPowerBox n m
  have hK_sub : closedPowerBox n m ⊆ posYDomain n m := closedPowerBox_subset_posYDomain n m
  have hbdd_idx : ∀ α : DegIdx m (N + 1), ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ closedPowerBox n m,
        |evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) f) z| ≤ B := fun α ↦ by
    have hcont : ContinuousOn (fun z ↦
        |evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) f) z|)
        (closedPowerBox n m) :=
      continuous_abs.comp_continuousOn ((continuousOn_evalPowerPolyVec exps _).mono hK_sub)
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hcont
    refine ⟨max B 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have h1 := hB z hz
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans (le_max_left _ _)
  let B_max : ℝ := ∑ α : DegIdx m (N + 1), (hbdd_idx α).choose
  have hB_max0 : 0 ≤ B_max := Finset.sum_nonneg fun α _ ↦ (hbdd_idx α).choose_spec.1
  have hB_le : ∀ α : DegIdx m (N + 1), ∀ z ∈ closedPowerBox n m,
      |evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) f) z| ≤ B_max := by
    intro α z hz
    exact ((hbdd_idx α).choose_spec.2 z hz).trans
      (Finset.single_le_sum (fun γ _ ↦ (hbdd_idx γ).choose_spec.1) (Finset.mem_univ α))
  let C : ℝ := (Fintype.card (DegIdx m (N + 1)) : ℝ) * B_max
  refine ⟨C, by positivity, ?_⟩
  intro x y₀ y hz₀ hz
  let u : Fin m → ℝ := y - y₀
  have hseg_box : ∀ t ∈ Icc (0 : ℝ) 1, Fin.append x (y₀ + t • u) ∈ closedPowerBox n m := by
    intro t ht
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [Fin.append_left] using hz₀.1 i
    · simp only [Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, Pi.sub_apply]
      have h0 := hz₀.2 j
      have h1 := hz.2 j
      simp only [Fin.append_right] at h0 h1
      constructor <;> nlinarith [ht.1, ht.2, h0.1, h0.2, h1.1, h1.2]
  let g : ℕ → ℝ → ℝ := fun k t ↦
    evalPowerPolyVec exps ((dirDerivY exps u)^[k] f) (Fin.append x (y₀ + t • u))
  have hg_deriv : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) t) t := by
    intro k t ht
    dsimp only [g]
    rw [Function.iterate_succ_apply']
    exact hasDerivAt_evalPowerPolyVec_line exps _ x y₀ u (hK_sub (hseg_box t ht))
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |g (N + 1) t| ≤ ((N + 1).factorial : ℝ) * C * ‖u‖ ^ (N + 1) := by
    intro t ht
    have hid := congrArg (fun Q ↦ evalPowerPolyVec exps Q (Fin.append x (y₀ + t • u)))
      (iterate_dirDerivY_eq_sum exps u f (N + 1))
    rw [evalPowerPolyVec_mul, evalPowerPolyVec_C, evalPowerPolyVec_sum] at hid
    have hfac_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hgn : g (N + 1) t = ((N + 1).factorial : ℝ) *
        ∑ α : DegIdx m (N + 1),
          evalPowerPolyVec exps (if ∑ j : Fin m, (α.val j : ℕ) = N + 1 then
            MvPolynomial.C ((∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
                ∏ j : Fin m, u j ^ (α.val j : ℕ)) *
              iterPderivY exps (fun j ↦ (α.val j : ℕ)) f
          else 0) (Fin.append x (y₀ + t • u)) := by
      dsimp only [g]
      have hmul := congrArg (((N + 1).factorial : ℝ) * ·) hid
      rw [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at hmul
      exact hmul
    rw [hgn, abs_mul, abs_of_pos hfac_pos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ α : DegIdx m (N + 1), |evalPowerPolyVec exps _ _|
        ≤ ∑ _α : DegIdx m (N + 1), B_max * ‖u‖ ^ (N + 1) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          split_ifs with hα
          · rw [evalPowerPolyVec_mul, evalPowerPolyVec_C, abs_mul, abs_mul, abs_inv]
            have hfac_ge : (1 : ℝ) ≤ |∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ)| := by
              rw [abs_of_pos (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))]
              have h1 : (1 : ℝ) = ∏ _j : Fin m, (1 : ℝ) := by simp
              rw [h1]
              exact Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
                exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
            have hinv_le : (|∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ)|)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ hfac_ge
            have hpow_le : |∏ j : Fin m, u j ^ (α.val j : ℕ)| ≤ ‖u‖ ^ (N + 1) := by
              rw [Finset.abs_prod]
              calc ∏ j : Fin m, |u j ^ (α.val j : ℕ)|
                  = ∏ j : Fin m, |u j| ^ (α.val j : ℕ) :=
                    Finset.prod_congr rfl fun j _ ↦ abs_pow _ _
                _ ≤ ∏ j : Fin m, ‖u‖ ^ (α.val j : ℕ) :=
                    Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (abs_nonneg _) _) fun j _ ↦
                      pow_le_pow_left₀ (abs_nonneg _)
                        (Real.norm_eq_abs (u j) ▸ norm_le_pi_norm u j) _
                _ = ‖u‖ ^ (∑ j : Fin m, (α.val j : ℕ)) := by rw [Finset.prod_pow_eq_pow_sum]
                _ = ‖u‖ ^ (N + 1) := by rw [hα]
            have hder_le := hB_le α _ (hseg_box t ht)
            have hprod1 : (|∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ)|)⁻¹ *
                |∏ j : Fin m, u j ^ (α.val j : ℕ)| ≤ ‖u‖ ^ (N + 1) := by
              calc _ ≤ 1 * ‖u‖ ^ (N + 1) := mul_le_mul hinv_le hpow_le (abs_nonneg _) zero_le_one
                _ = ‖u‖ ^ (N + 1) := one_mul _
            calc _ ≤ ‖u‖ ^ (N + 1) * B_max :=
                  mul_le_mul hprod1 hder_le (abs_nonneg _) (pow_nonneg (norm_nonneg u) _)
              _ = B_max * ‖u‖ ^ (N + 1) := mul_comm _ _
          · simp only [evalPowerPolyVec_zero, abs_zero]
            exact mul_nonneg hB_max0 (pow_nonneg (norm_nonneg u) _)
      _ = C * ‖u‖ ^ (N + 1) := by simp [C, mul_assoc]
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hg_derivWithin : ∀ k : ℕ, EqOn (derivWithin (g k) (Icc (0 : ℝ) 1)) (g (k + 1)) (Icc 0 1) :=
    fun k t ht ↦ (hg_deriv k t ht).hasDerivWithinAt.derivWithin (hU t ht)
  have hg_iter : ∀ k : ℕ, EqOn (iteratedDerivWithin k (g 0) (Icc (0 : ℝ) 1)) (g k) (Icc 0 1) := by
    intro k
    induction k with
    | zero => intro t _; simp [iteratedDerivWithin_zero]
    | succ k ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih ht)]
      exact hg_derivWithin k ht
  have hg_contDiff : ∀ (n k : ℕ), ContDiffOn ℝ n (g k) (Icc (0 : ℝ) 1) := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht ↦ (hg_deriv k t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      intro k
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hU]
      exact ⟨fun t ht ↦ (hg_deriv k t ht).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, (ih (k + 1)).congr (hg_derivWithin k)⟩
  have h1 := TauCeti.norm_sub_taylorWithinEval_Icc_le (n := N)
    (hf := by simpa only [Nat.cast_add, Nat.cast_one] using hg_contDiff (N + 1) 0)
    (hx := ⟨zero_le_one, le_rfl⟩)
    (hC := fun t ht ↦ by rw [hg_iter (N + 1) ht, Real.norm_eq_abs]; exact hg_bound t ht)
  have hfac_ne : (((N + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hleft : g 0 1 = evalPowerPolyVec exps f (Fin.append x y) := by
    simp only [g, Function.iterate_zero, id_eq, one_smul, u, add_sub_cancel]
  have hsum_eq : taylorWithinEval (g 0) N (Icc (0 : ℝ) 1) 0 1 =
      MvPolynomial.eval u (taylorPolyYSingle exps N f (Fin.append x y₀)) := by
    rw [taylor_within_apply, eval_taylorPolyYSingle_eq_dirDeriv_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hg_iter k ⟨le_rfl, zero_le_one⟩]
    simp [g, div_eq_inv_mul]
  rw [Real.norm_eq_abs, hleft, hsum_eq, sub_zero, one_pow, mul_one] at h1
  rwa [mul_assoc, mul_div_cancel_left₀ _ hfac_ne] at h1

/-! ### 4. The Hilbert-Jump Contradiction at Closure Points -/

/-- **Hilbert-Jump Contradiction**: if `M ⊆ powerBox n m` (`m > 0`) vanishes under `h` and has
ball-supremum `y`-Jacobian growth `≥ c · r^{K₀}` at `z₀ ∈ closure M`, then NO Lipschitz section
`ψ : B(x₀, ε) → [1/2, 2]^m` through `z₀` can simultaneously satisfy `h(x, ψ(x)) = 0`, keep
`idealMatrix (K₀ + 1) (taylorPolyY ...)` at constant rank `r₀` with a fixed minor bounded below
by `δ₀ > 0`, and stay disjoint from `M` near `z₀`. -/
theorem not_const_rank_idealMatrix_at_closure {n m s K₀ r₀ : ℕ} (hm : 0 < m)
    (exps : Fin s → ℝ) (h : Fin m → MvPolynomial (PowerVar n m s) ℝ)
    (rowEmb : Fin r₀ → DegIdx m (K₀ + 1)) (colEmb : Fin r₀ → DegIdx m (K₀ + 1) × Fin m)
    {M : Set (Fin (n + m) → ℝ)} (hM_box : M ⊆ powerBox n m)
    (hM_zero : ∀ z ∈ M, ∀ a : Fin m, evalPowerPolyVec exps (h a) z = 0)
    {z₀ : Fin (n + m) → ℝ} (_hz₀_box : z₀ ∈ closedPowerBox n m)
    {c : ℝ} (hc : 0 < c)
    (hgrowth : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ z ∈ M, dist z z₀ ≤ r ∧ c * r ^ K₀ ≤ |evalPowerPolyVec exps (yJacDetPoly exps h) z|)
    {ψ : (Fin n → ℝ) → (Fin m → ℝ)} {ε L δ₀ : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hδ₀ : 0 < δ₀)
    (hψ_box : ∀ x : Fin n → ℝ, dist x (xCoord z₀) < ε →
      Fin.append x (ψ x) ∈ closedPowerBox n m)
    (hψ_lip : ∀ x : Fin n → ℝ, dist x (xCoord z₀) < ε →
      dist (ψ x) (yCoord z₀) ≤ L * dist x (xCoord z₀))
    (hψ_det : ∀ x : Fin n → ℝ, dist x (xCoord z₀) < ε →
      δ₀ ≤ |((idealMatrix (K₀ + 1) (taylorPolyY exps (K₀ + 1) h (Fin.append x (ψ x)))).submatrix
        rowEmb colEmb).det|)
    (hψ_minors : ∀ x : Fin n → ℝ, dist x (xCoord z₀) < ε →
      ∀ (row : DegIdx m (K₀ + 1)) (col : DegIdx m (K₀ + 1) × Fin m),
        ((idealMatrix (K₀ + 1) (taylorPolyY exps (K₀ + 1) h (Fin.append x (ψ x)))).submatrix
          (Fin.snoc rowEmb row) (Fin.snoc colEmb col)).det = 0)
    (hψ_disj : ∀ z ∈ M, dist z z₀ < ε → yCoord z ≠ ψ (xCoord z)) :
    False := by
  classical
  let N : ℕ := K₀ + 1
  have hK_cpt : IsCompact (closedPowerBox n m) := isCompact_closedPowerBox n m
  have hK_sub : closedPowerBox n m ⊆ posYDomain n m := closedPowerBox_subset_posYDomain n m
  -- 1. Uniform `coeffL1` bound `B_P` for `taylorPolyY exps N h z a` on `closedPowerBox n m`
  have hBP_a : ∀ a : Fin m, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ closedPowerBox n m, coeffL1 (taylorPolyY exps N h z a) ≤ B := fun a ↦ by
    have hα : ∀ α : DegIdx m N, ∃ Bα : ℝ, 0 ≤ Bα ∧
        ∀ z ∈ closedPowerBox n m,
          |((∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
            evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) (h a)) z)| ≤ Bα := by
      intro α
      have hcont : ContinuousOn (fun z ↦
          |((∏ j : Fin m, ((α.val j : ℕ).factorial : ℝ))⁻¹ *
            evalPowerPolyVec exps (iterPderivY exps (fun j ↦ (α.val j : ℕ)) (h a)) z)|)
          (closedPowerBox n m) :=
        continuous_abs.comp_continuousOn
          (continuousOn_const.mul ((continuousOn_evalPowerPolyVec exps _).mono hK_sub))
      obtain ⟨Bα, hBα⟩ := hK_cpt.exists_bound_of_continuousOn hcont
      refine ⟨max Bα 0, le_max_right _ _, fun z hz ↦ ?_⟩
      have h1 := hBα z hz
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left _ _)
    refine ⟨∑ α : DegIdx m N, (hα α).choose,
      Finset.sum_nonneg fun α _ ↦ (hα α).choose_spec.1, fun z hz ↦ ?_⟩
    simp only [taylorPolyY_def, taylorPolyYSingle_def]
    refine (coeffL1_sum _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [coeffL1_monomial]
    exact (hα α).choose_spec.2 z hz
  let B_P : ℝ := ∑ a : Fin m, (hBP_a a).choose
  have hBP0 : 0 ≤ B_P := Finset.sum_nonneg fun a _ ↦ (hBP_a a).choose_spec.1
  have hBP : ∀ z ∈ closedPowerBox n m, ∀ a : Fin m, coeffL1 (taylorPolyY exps N h z a) ≤ B_P :=
    fun z hz a ↦ ((hBP_a a).choose_spec.2 z hz).trans
      (Finset.single_le_sum (fun b _ ↦ (hBP_a b).choose_spec.1) (Finset.mem_univ a))
  -- 2. Uniform Taylor remainder bound `C_P` for `h a` at order `N`
  have hCP_a : ∀ a : Fin m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Fin n → ℝ) (y₀ y : Fin m → ℝ),
        Fin.append x y₀ ∈ closedPowerBox n m →
        Fin.append x y ∈ closedPowerBox n m →
        |evalPowerPolyVec exps (h a) (Fin.append x y) -
            MvPolynomial.eval (y - y₀) (taylorPolyYSingle exps N (h a) (Fin.append x y₀))| ≤
          C * ‖y - y₀‖ ^ (N + 1) := fun a ↦ taylor_remainder_evalPowerPolyVec exps N (h a)
  let C_P : ℝ := ∑ a : Fin m, (hCP_a a).choose
  have hCP0 : 0 ≤ C_P := Finset.sum_nonneg fun a _ ↦ (hCP_a a).choose_spec.1
  -- 3. Uniform Taylor remainder bound `C_J` for `pderivY j (h a)` at order `K₀`
  have hCJ_aj : ∀ p : Fin m × Fin m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Fin n → ℝ) (y₀ y : Fin m → ℝ),
        Fin.append x y₀ ∈ closedPowerBox n m →
        Fin.append x y ∈ closedPowerBox n m →
        |evalPowerPolyVec exps (pderivY exps p.2 (h p.1)) (Fin.append x y) -
            MvPolynomial.eval (y - y₀)
              (taylorPolyYSingle exps K₀ (pderivY exps p.2 (h p.1)) (Fin.append x y₀))| ≤
          C * ‖y - y₀‖ ^ (K₀ + 1) :=
    fun p ↦ taylor_remainder_evalPowerPolyVec exps K₀ (pderivY exps p.2 (h p.1))
  let C_J : ℝ := ∑ p : Fin m × Fin m, (hCJ_aj p).choose
  have hCJ0 : 0 ≤ C_J := Finset.sum_nonneg fun p _ ↦ (hCJ_aj p).choose_spec.1
  -- 4. Uniform bound `M_J` on entries of both `y`-Jacobians
  have hMJ_aj : ∀ p : Fin m × Fin m, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ closedPowerBox n m,
        |evalPowerPolyVec exps (pderivY exps p.2 (h p.1)) z| ≤ B := fun p ↦ by
    have hcont : ContinuousOn (fun z ↦ |evalPowerPolyVec exps (pderivY exps p.2 (h p.1)) z|)
        (closedPowerBox n m) :=
      continuous_abs.comp_continuousOn ((continuousOn_evalPowerPolyVec exps _).mono hK_sub)
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn hcont
    refine ⟨max B 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have h1 := hB z hz; rw [Real.norm_eq_abs, abs_abs] at h1; exact h1.trans (le_max_left _ _)
  let M_J : ℝ := (∑ p : Fin m × Fin m, (hMJ_aj p).choose) + C_J
  have hMJ0 : 0 ≤ M_J := by
    have hsum : 0 ≤ ∑ p : Fin m × Fin m, (hMJ_aj p).choose :=
      Finset.sum_nonneg fun p _ ↦ (hMJ_aj p).choose_spec.1
    linarith
  -- 5. Pure polynomial bound from `HadamardPoly.hadamard_cramer_det_bound`
  obtain ⟨B_tot, hBtot0, hBtot⟩ :=
    hadamard_cramer_det_bound hm N r₀ rowEmb colEmb hBP0 hCP0 hδ₀
  let C_det : ℝ := (m.factorial : ℝ) * (m : ℝ) * M_J ^ (m - 1) * C_J
  have hCdet0 : 0 ≤ C_det := by positivity
  let K_final : ℝ := (B_tot + C_det) * (1 + L) ^ N
  have hKfinal0 : 0 ≤ K_final := by positivity
  -- 6. Choose a sufficiently small radius `r > 0`
  let r_cap : ℝ := min (min (ε / 2) ((1 + L)⁻¹)) (c / (2 * (K_final + 1)))
  have hr_cap_pos : 0 < r_cap := by
    refine lt_min (lt_min (by linarith) (inv_pos.mpr (by linarith))) ?_
    exact div_pos hc (by positivity)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < r_cap :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr_cap_pos)
  have hpos_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, (0 : ℝ) < r := self_mem_nhdsWithin
  obtain ⟨r, ⟨z, hzM, hdist_r, hdet_lb⟩, hr_pos, hr_lt⟩ :=
    (hgrowth.and (hpos_ev.and hsmall)).exists
  have hr_lt_eps : r < ε :=
    lt_of_lt_of_le (lt_of_lt_of_le hr_lt (min_le_left _ _))
      ((min_le_left _ _).trans (by linarith))
  have hr_lt_inv : r < (1 + L)⁻¹ :=
    lt_of_lt_of_le (lt_of_lt_of_le hr_lt (min_le_left _ _)) (min_le_right _ _)
  have hr_lt_c : r < c / (2 * (K_final + 1)) :=
    lt_of_lt_of_le hr_lt (min_le_right _ _)
  -- 7. Set up `x, y, y₀', u` at `z ∈ M`
  let x : Fin n → ℝ := xCoord z
  let y : Fin m → ℝ := yCoord z
  let y₀' : Fin m → ℝ := ψ x
  let u : Fin m → ℝ := y - y₀'
  have hz_eq : Fin.append x y = z := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [x, xCoord_def]
    · simp [y, yCoord_def]
  have hx_dist : dist x (xCoord z₀) ≤ r := by
    rw [dist_pi_le_iff hr_pos.le]
    intro i
    have hi := (dist_pi_le_iff hr_pos.le).mp hdist_r (Fin.castAdd m i)
    simpa only [x, xCoord_def] using hi
  have hy_dist : dist y (yCoord z₀) ≤ r := by
    rw [dist_pi_le_iff hr_pos.le]
    intro j
    have hj := (dist_pi_le_iff hr_pos.le).mp hdist_r (Fin.natAdd n j)
    simpa only [y, yCoord_def] using hj
  have hx_eps : dist x (xCoord z₀) < ε := lt_of_le_of_lt hx_dist hr_lt_eps
  have hz_box : Fin.append x y ∈ closedPowerBox n m := by
    rw [hz_eq]
    exact powerBox_subset_closedPowerBox n m (hM_box hzM)
  have hz'_box : Fin.append x y₀' ∈ closedPowerBox n m := hψ_box x hx_eps
  have hu_le : ‖u‖ ≤ (1 + L) * r := by
    change dist y y₀' ≤ (1 + L) * r
    calc dist y y₀' ≤ dist y (yCoord z₀) + dist (yCoord z₀) y₀' := dist_triangle _ _ _
      _ = dist y (yCoord z₀) + dist y₀' (yCoord z₀) := by rw [dist_comm (yCoord z₀) y₀']
      _ ≤ r + L * dist x (xCoord z₀) := add_le_add hy_dist (hψ_lip x hx_eps)
      _ ≤ r + L * r := add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_dist hL)
      _ = (1 + L) * r := by ring
  have hu1 : ‖u‖ ≤ 1 := by
    have h1 : (1 + L) * r ≤ (1 + L) * (1 + L)⁻¹ :=
      mul_le_mul_of_nonneg_left hr_lt_inv.le (by linarith)
    rw [mul_inv_cancel₀ (by linarith : (1 + L : ℝ) ≠ 0)] at h1
    exact hu_le.trans h1
  have hu0 : u ≠ 0 := by
    intro h0
    have hy_eq : y = y₀' := sub_eq_zero.mp h0
    exact hψ_disj z hzM (lt_of_le_of_lt hdist_r hr_lt_eps) hy_eq
  -- 8. Apply `hadamard_cramer_det_bound` to `P := taylorPolyY exps N h (Fin.append x y₀')`
  let P : Fin m → MvPolynomial (Fin m) ℝ := taylorPolyY exps N h (Fin.append x y₀')
  have hPu : ∀ a : Fin m, |MvPolynomial.eval u (P a)| ≤ C_P * ‖u‖ ^ (N + 1) := fun a ↦ by
    have hrem := (hCP_a a).choose_spec.2 x y₀' y hz'_box hz_box
    rw [hz_eq, hM_zero z hzM a, zero_sub, abs_neg] at hrem
    have hle : (hCP_a a).choose ≤ C_P :=
      Finset.single_le_sum (fun b _ ↦ (hCP_a b).choose_spec.1) (Finset.mem_univ a)
    exact hrem.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg u) _))
  have hJP_bound : |(Matrix.of fun a j : Fin m ↦
      MvPolynomial.eval u (MvPolynomial.pderiv j (P a))).det| ≤ B_tot * ‖u‖ ^ N :=
    hBtot P u (fun a ↦ truncPoly_taylorPolyYSingle exps N (h a) _)
      (hBP _ hz'_box) hu0 hu1 hPu (hψ_det x hx_eps) (hψ_minors x hx_eps)
  -- 9. Perturb from `J_P(u)` to `J_y(h)(z)`
  let A : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun a j ↦ evalPowerPolyVec exps (pderivY exps j (h a)) z
  let B : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun a j ↦ MvPolynomial.eval u (MvPolynomial.pderiv j (P a))
  have hAB_diff : ∀ a j : Fin m, |A a j - B a j| ≤ C_J * ‖u‖ ^ N := fun a j ↦ by
    have hp := (hCJ_aj (a, j)).choose_spec.2 x y₀' y hz'_box hz_box
    rw [hz_eq] at hp
    have hpderiv : MvPolynomial.pderiv j (P a) =
        taylorPolyYSingle exps K₀ (pderivY exps j (h a)) (Fin.append x y₀') :=
      pderiv_taylorPolyYSingle exps K₀ (h a) (Fin.append x y₀') j
    have hle : (hCJ_aj (a, j)).choose ≤ C_J :=
      Finset.single_le_sum (fun q _ ↦ (hCJ_aj q).choose_spec.1) (Finset.mem_univ (a, j))
    simpa only [A, B, Matrix.of_apply, hpderiv, u, N] using
      hp.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg u) _))
  have hA_le : ∀ a j : Fin m, |A a j| ≤ M_J := fun a j ↦ by
    have h1 := (hMJ_aj (a, j)).choose_spec.2 z (hz_eq ▸ hz_box)
    have h2 : (hMJ_aj (a, j)).choose ≤ ∑ p : Fin m × Fin m, (hMJ_aj p).choose :=
      Finset.single_le_sum (fun q _ ↦ (hMJ_aj q).choose_spec.1) (Finset.mem_univ (a, j))
    dsimp only [A, Matrix.of_apply, M_J]; linarith
  have hB_le : ∀ a j : Fin m, |B a j| ≤ M_J := fun a j ↦ by
    have h1 := (hMJ_aj (a, j)).choose_spec.2 z (hz_eq ▸ hz_box)
    have h2 : (hMJ_aj (a, j)).choose ≤ ∑ p : Fin m × Fin m, (hMJ_aj p).choose :=
      Finset.single_le_sum (fun q _ ↦ (hMJ_aj q).choose_spec.1) (Finset.mem_univ (a, j))
    have h3 : |A a j - B a j| ≤ C_J :=
      (hAB_diff a j).trans (mul_le_of_le_one_right hCJ0 (pow_le_one₀ (norm_nonneg u) hu1))
    have h4 : |B a j| ≤ |A a j| + |A a j - B a j| := by
      calc |B a j| = |A a j - (A a j - B a j)| := by ring_nf
        _ ≤ |A a j| + |A a j - B a j| := abs_sub _ _
    dsimp only [A, Matrix.of_apply, M_J] at h1 h3 h4 ⊢
    linarith
  have hdet_pert : |A.det - B.det| ≤ C_det * ‖u‖ ^ N := by
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ σ : Equiv.Perm (Fin m),
        |Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i -
          Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i| ≤
          M_J ^ (m - 1) * (m * (C_J * ‖u‖ ^ N)) := fun σ ↦ by
      rw [← smul_sub, ← Real.norm_eq_abs, norm_units_zsmul]
      refine (TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub Finset.univ
        (fun i _ ↦ by simpa only [Real.norm_eq_abs] using hA_le (σ i) i)
        (fun i _ ↦ by simpa only [Real.norm_eq_abs] using hB_le (σ i) i)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hMJ0 _)
      calc ∑ i : Fin m, ‖A (σ i) i - B (σ i) i‖
          ≤ ∑ _i : Fin m, C_J * ‖u‖ ^ N :=
            Finset.sum_le_sum fun i _ ↦ by simpa only [Real.norm_eq_abs] using hAB_diff (σ i) i
        _ = m * (C_J * ‖u‖ ^ N) := by simp
    refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, C_det]
    ring
  have hAdet_eq : evalPowerPolyVec exps (yJacDetPoly exps h) z = A.det := by
    rw [yJacDetPoly_def, yJacMinorPoly_def, evalPowerPolyVec_det]
    congr 1; ext a j; simp [A]
  -- 10. Combine lower and upper bounds for contradiction
  have hAdet_le : |A.det| ≤ K_final * r ^ N := by
    calc |A.det| = |B.det + (A.det - B.det)| := by ring_nf
      _ ≤ |B.det| + |A.det - B.det| := abs_add_le _ _
      _ ≤ B_tot * ‖u‖ ^ N + C_det * ‖u‖ ^ N := add_le_add hJP_bound hdet_pert
      _ = (B_tot + C_det) * ‖u‖ ^ N := by ring
      _ ≤ (B_tot + C_det) * ((1 + L) * r) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu_le N) (by positivity)
      _ = K_final * r ^ N := by rw [mul_pow]; dsimp only [K_final]; ring
  rw [hAdet_eq] at hdet_lb
  have hcomb : c * r ^ K₀ ≤ (K_final * r) * r ^ K₀ := by
    calc c * r ^ K₀ ≤ |A.det| := hdet_lb
      _ ≤ K_final * r ^ (K₀ + 1) := hAdet_le
      _ = (K_final * r) * r ^ K₀ := by rw [pow_succ]; ring
  have hc_le : c ≤ K_final * r := le_of_mul_le_mul_right hcomb (pow_pos hr_pos K₀)
  have hK_lt : K_final * r < c / 2 := by
    calc K_final * r ≤ (K_final + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      _ < (K_final + 1) * (c / (2 * (K_final + 1))) :=
          mul_lt_mul_of_pos_left hr_lt_c (by linarith)
      _ = c / 2 := by field_simp [show (K_final + 1 : ℝ) ≠ 0 by linarith]
  linarith

end Real
