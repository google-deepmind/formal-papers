/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Markov Chains Driven by a Uniform Random Seed

A finite Markov chain is *seed-driven* when one step from state $x$ moves to $F(x, \theta)$ for a
seed $\theta$ drawn uniformly from a finite type $\Theta$. Running two copies of the chain with
the same seed gives the *grand coupling*. This file proves the coupling inequality for that
coupling and a mixing-time bound from a bounded integer distance that does not increase in
expectation and moves with probability at least $\alpha$ off the diagonal.

## Main definitions

- `ProbabilityTheory.seedMatrix`: transition matrix of the seed-driven chain.
- `ProbabilityTheory.seedPair`: the grand coupling, a seed-driven chain on pairs of states.

## Main results

- `ProbabilityTheory.isStochasticMatrix_seedMatrix`: row-stochasticity.
- `ProbabilityTheory.isPrimitive_of_connected`: a nonnegative matrix with positive diagonal that is
  positive along the edges of a connected graph is primitive.
- `ProbabilityTheory.sum_pow_seedPair_mul_fst`, `ProbabilityTheory.sum_pow_seedPair_mul_snd`:
  the two marginals of the coupled chain are copies of the original chain.
- `ProbabilityTheory.tvDistVec_pow_seedMatrix_le`: the coupling inequality.
- `ProbabilityTheory.mul_offDiagMass_le_of_seed_drift`: if a distance $\Phi \le D$ does not
  increase in expectation and changes with probability at least $\alpha$ on distinct pairs,
  then $\alpha \, t \, \Pr(X_t \ne Y_t) \le D^2$.
- `ProbabilityTheory.mixingTime_seedMatrix_le_of_drift`: the resulting mixing-time bound
  $t_{\mathrm{mix}}(1/4) \le \lceil 4 D^2 / \alpha \rceil + 1$.
- `ProbabilityTheory.maxTvDist_seedMatrix_le_of_contraction`: if the grand coupling shrinks a
  distance $\Phi \le D$ by the factor $\rho$ in expectation, then $d(t) \le D \rho^t$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators Matrix
open Finset

namespace ProbabilityTheory

/-! ### 1. Seed-driven transition matrices -/

section SeedMatrix

variable {S Θ : Type*} [Fintype Θ]

/-- Transition matrix of the chain that moves from $x$ to $F(x, \theta)$ with $\theta$ uniform on
the finite type $\Theta$. -/
@[expose] noncomputable def seedMatrix [DecidableEq S] (F : S → Θ → S) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ ((univ.filter fun θ ↦ F x θ = y).card : ℝ) / Fintype.card Θ

/-- Entrywise evaluation of `ProbabilityTheory.seedMatrix`. -/
lemma seedMatrix_apply [DecidableEq S] (F : S → Θ → S) (x y : S) :
    seedMatrix F x y = ((univ.filter fun θ ↦ F x θ = y).card : ℝ) / Fintype.card Θ := rfl

/-- Entries of `ProbabilityTheory.seedMatrix` are nonnegative. -/
lemma seedMatrix_nonneg [DecidableEq S] (F : S → Θ → S) (x y : S) : 0 ≤ seedMatrix F x y := by
  rw [seedMatrix_apply]
  positivity

/-- Entries of every power of `ProbabilityTheory.seedMatrix` are nonnegative. -/
lemma pow_seedMatrix_nonneg [Fintype S] [DecidableEq S] (F : S → Θ → S) (t : ℕ) (x y : S) :
    0 ≤ (seedMatrix F ^ t) x y := by
  induction t generalizing y with
  | zero => rw [pow_zero, Matrix.one_apply]; positivity
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun z _ ↦ mul_nonneg (ih z) (seedMatrix_nonneg F z y)

/-- Applying a row of `ProbabilityTheory.seedMatrix` to a function averages the function over
the next states $F(x, \theta)$. -/
theorem sum_seedMatrix_mul [Fintype S] [DecidableEq S] (F : S → Θ → S) (x : S) (f : S → ℝ) :
    ∑ y, seedMatrix F x y * f y = (∑ θ, f (F x θ)) / Fintype.card Θ := by
  simp only [seedMatrix_apply, div_mul_eq_mul_div, ← sum_div]
  congr 1
  have h : ∀ θ, f (F x θ) = ∑ y, if F x θ = y then f y else 0 := fun θ ↦ by
    rw [sum_ite_eq]; simp
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- `ProbabilityTheory.seedMatrix` is row-stochastic for a nonempty seed type. -/
theorem isStochasticMatrix_seedMatrix [Fintype S] [DecidableEq S] [Nonempty Θ] (F : S → Θ → S) :
    IsStochasticMatrix (seedMatrix F) := by
  refine ⟨seedMatrix_nonneg F, fun x ↦ ?_⟩
  have h := sum_seedMatrix_mul F x fun _ ↦ 1
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [h, div_self]
  exact_mod_cast Fintype.card_ne_zero

/-- A seed-driven chain is symmetric when each move $x \to y \ne x$ made by seed $\theta$ is
undone by the seed $\iota(x, \theta)$ from $y$, and $\iota$ inverts itself along such moves. -/
theorem isSymm_seedMatrix [DecidableEq S] (F : S → Θ → S) (ι : S → Θ → Θ)
    (hback : ∀ x θ, F x θ ≠ x → F (F x θ) (ι x θ) = x)
    (hinv : ∀ x θ, F x θ ≠ x → ι (F x θ) (ι x θ) = θ) :
    (seedMatrix F).IsSymm := by
  ext y x
  rw [Matrix.transpose_apply, seedMatrix_apply, seedMatrix_apply]
  rcases eq_or_ne x y with rfl | hne
  · rfl
  congr 2
  refine card_bij (fun θ _ ↦ ι x θ) ?_ ?_ ?_
  · intro θ hθ
    have hθ' : F x θ = y := (mem_filter.mp hθ).right
    have hmove : F x θ ≠ x := hθ' ▸ hne.symm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← hθ']
    exact hback x θ hmove
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    have h₁ : F x θ₁ = y := (mem_filter.mp hθ₁).right
    have h₂ : F x θ₂ = y := (mem_filter.mp hθ₂).right
    have e₁ := hinv x θ₁ (h₁ ▸ hne.symm)
    have e₂ := hinv x θ₂ (h₂ ▸ hne.symm)
    rw [h₁] at e₁
    rw [h₂] at e₂
    rw [← e₁, ← e₂, heq]
  · intro θ hθ
    have hθ' : F y θ = x := (mem_filter.mp hθ).right
    have hmove : F y θ ≠ y := hθ' ▸ hne
    refine ⟨ι y θ, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← hθ']
      exact hback y θ hmove
    · have e := hinv y θ hmove
      rwa [hθ'] at e

end SeedMatrix

/-! ### 2. The grand coupling and its marginals -/

/-- The grand coupling: both coordinates move with the same seed. -/
@[expose] def seedPair {S Θ : Type*} (F : S → Θ → S) (z : S × S) (θ : Θ) : S × S :=
  (F z.fst θ, F z.snd θ)

/-- Definitional unfolding of `ProbabilityTheory.seedPair`. -/
@[simp]
lemma seedPair_apply {S Θ : Type*} (F : S → Θ → S) (z : S × S) (θ : Θ) :
    seedPair F z θ = (F z.fst θ, F z.snd θ) := rfl

section GrandCoupling

variable {S Θ : Type*} [Fintype S] [DecidableEq S] [Fintype Θ]

/-- If $g$ intertwines two seed-driven chains, then $g$ maps the $t$-step law of the first to the
$t$-step law of the second. -/
theorem sum_pow_seedMatrix_mul_indicator {S' : Type*} [Fintype S'] [DecidableEq S']
    {F : S → Θ → S} {F' : S' → Θ → S'} {g : S' → S} (hg : ∀ z θ, g (F' z θ) = F (g z) θ)
    (t : ℕ) (z : S') (x : S) :
    ∑ w, (seedMatrix F' ^ t) z w * (if g w = x then 1 else 0) = (seedMatrix F ^ t) (g z) x := by
  induction t generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      ↓reduceIte]
  | succ t ih =>
    simp only [pow_succ, Matrix.mul_apply, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc, ← mul_sum]
    have h1 : ∀ w', ∑ w, seedMatrix F' w' w * (if g w = x then (1 : ℝ) else 0) =
        ∑ y, (if g w' = y then 1 else 0) * seedMatrix F y x := fun w' ↦ by
      rw [sum_seedMatrix_mul]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, seedMatrix_apply,
        hg]
      congr 1
      rw [sum_boole]
    simp only [h1, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_mul, ih]

/-- The first marginal of the $t$-step coupled law is the $t$-step law from the first state. -/
theorem sum_pow_seedPair_mul_fst (F : S → Θ → S) (t : ℕ) (x y a : S) :
    ∑ w, (seedMatrix (seedPair F) ^ t) (x, y) w * (if w.fst = a then 1 else 0) =
      (seedMatrix F ^ t) x a :=
  sum_pow_seedMatrix_mul_indicator (g := Prod.fst) (fun _ _ ↦ rfl) t (x, y) a

/-- The second marginal of the $t$-step coupled law is the $t$-step law from the second state. -/
theorem sum_pow_seedPair_mul_snd (F : S → Θ → S) (t : ℕ) (x y a : S) :
    ∑ w, (seedMatrix (seedPair F) ^ t) (x, y) w * (if w.snd = a then 1 else 0) =
      (seedMatrix F ^ t) y a :=
  sum_pow_seedMatrix_mul_indicator (g := Prod.snd) (fun _ _ ↦ rfl) t (x, y) a

/-- Mass that a function $\mu$ on pairs puts off the diagonal. -/
@[expose] def offDiagMass (μ : S × S → ℝ) : ℝ := ∑ w, if w.fst = w.snd then 0 else μ w

/-- Definitional unfolding of `ProbabilityTheory.offDiagMass`. -/
lemma offDiagMass_def (μ : S × S → ℝ) :
    offDiagMass μ = ∑ w, if w.fst = w.snd then 0 else μ w := rfl

private lemma sum_abs_indicator_sub (p q : S) :
    ∑ a, |(if p = a then (1 : ℝ) else 0) - (if q = a then 1 else 0)| =
      if p = q then 0 else 2 := by
  rcases eq_or_ne p q with rfl | hne
  · simp
  · have h : ∀ a, |(if p = a then (1 : ℝ) else 0) - (if q = a then 1 else 0)| =
        (if p = a then 1 else 0) + (if q = a then 1 else 0) := fun a ↦ by
      by_cases hp : p = a
      · subst hp
        have hqp : q ≠ p := Ne.symm hne
        simp [hqp]
      · by_cases hq : q = a <;> simp [hp, hq]
    simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, hne]
    norm_num

/-- **Coupling inequality.** The total-variation distance between the $t$-step laws from $x$ and
$y$ is at most the probability that the grand coupling has not met by time $t$. -/
theorem tvDistVec_pow_seedMatrix_le (F : S → Θ → S) (t : ℕ) (x y : S) :
    tvDistVec ((seedMatrix F ^ t) x) ((seedMatrix F ^ t) y) ≤
      offDiagMass ((seedMatrix (seedPair F) ^ t) (x, y)) := by
  set μ := (seedMatrix (seedPair F) ^ t) (x, y)
  have hμ : ∀ w, 0 ≤ μ w := fun w ↦ pow_seedMatrix_nonneg _ t _ w
  have hdiff : ∀ a, (seedMatrix F ^ t) x a - (seedMatrix F ^ t) y a =
      ∑ w, μ w * ((if w.fst = a then 1 else 0) - (if w.snd = a then 1 else 0)) := fun a ↦ by
    rw [← sum_pow_seedPair_mul_fst F t x y a, ← sum_pow_seedPair_mul_snd F t x y a,
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ a, |(seedMatrix F ^ t) x a - (seedMatrix F ^ t) y a|
      ≤ (1 / 2 : ℝ) * ∑ a, ∑ w,
          μ w * |(if w.fst = a then (1 : ℝ) else 0) - (if w.snd = a then 1 else 0)| := by
        gcongr with a
        rw [hdiff]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun w _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hμ w)]
    _ = (1 / 2 : ℝ) * ∑ w, μ w * (if w.fst = w.snd then 0 else 2) := by
        rw [sum_comm]
        simp only [← mul_sum, sum_abs_indicator_sub]
    _ = offDiagMass μ := by
        rw [offDiagMass_def, mul_sum]
        exact sum_congr rfl fun w _ ↦ by split_ifs <;> ring

end GrandCoupling

/-! ### 3. Mixing from a bounded drift-free distance with variance -/

/-- The concave potential $W = \Phi (2D - \Phi)$ used for the drift argument. -/
@[expose] def driftPotential {S : Type*} (D : ℕ) (Φ : S → S → ℕ) (w : S × S) : ℝ :=
  (Φ w.fst w.snd : ℝ) * (2 * D - Φ w.fst w.snd)

/-- Definitional unfolding of `ProbabilityTheory.driftPotential`. -/
lemma driftPotential_def {S : Type*} (D : ℕ) (Φ : S → S → ℕ) (w : S × S) :
    driftPotential D Φ w = (Φ w.fst w.snd : ℝ) * (2 * D - Φ w.fst w.snd) := rfl

private lemma driftPotential_nonneg {S : Type*} {Φ : S → S → ℕ} {D : ℕ}
    (hD : ∀ x y, Φ x y ≤ D) (w : S × S) : 0 ≤ driftPotential D Φ w := by
  have h' : (Φ w.fst w.snd : ℝ) ≤ D := by exact_mod_cast hD w.fst w.snd
  rw [driftPotential_def]
  exact mul_nonneg (Nat.cast_nonneg _)
    (by linarith [(Nat.cast_nonneg (Φ w.fst w.snd) : (0 : ℝ) ≤ _)])

private lemma driftPotential_le_sq {S : Type*} {Φ : S → S → ℕ} {D : ℕ} (w : S × S) :
    driftPotential D Φ w ≤ (D : ℝ) ^ 2 := by
  rw [driftPotential_def]
  nlinarith [sq_nonneg ((D : ℝ) - Φ w.fst w.snd)]

section Drift

variable {S Θ : Type*} [Fintype S] [DecidableEq S] [Fintype Θ]

/-- One step of the $t$-step coupled law: the expectation of $f$ at time $t + 1$ is the
expectation at time $t$ of the seed average of $f$ after one coupled move. -/
lemma sum_pow_succ_seedMatrix_mul {S' : Type*} [Fintype S'] [DecidableEq S'] (G : S' → Θ → S')
    (t : ℕ) (z : S') (f : S' → ℝ) :
    ∑ w, (seedMatrix G ^ (t + 1)) z w * f w =
      ∑ w, (seedMatrix G ^ t) z w * ((∑ θ, f (G w θ)) / Fintype.card Θ) := by
  simp only [pow_succ, Matrix.mul_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← sum_seedMatrix_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

variable {F : S → Θ → S} {Φ : S → S → ℕ} {D : ℕ} {α : ℝ}

/-- One-step drift of the potential: on a distinct pair it drops by at least $\alpha$ in
expectation; on the diagonal it stays $0$. -/
private lemma seed_avg_driftPotential_le {S Θ : Type*} [DecidableEq S] [Fintype Θ]
    {F : S → Θ → S} {Φ : S → S → ℕ} {D : ℕ} {α : ℝ} [Nonempty Θ] (hΦ : ∀ x, Φ x x = 0)
    (hD : ∀ x y, Φ x y ≤ D)
    (hdrift : ∀ x y, (∑ θ, (Φ (F x θ) (F y θ) : ℝ)) ≤ Fintype.card Θ * Φ x y)
    (hvar : ∀ x y, x ≠ y →
      α * Fintype.card Θ ≤ ((univ.filter fun θ ↦ Φ (F x θ) (F y θ) ≠ Φ x y).card : ℝ))
    (w : S × S) :
    (∑ θ, driftPotential D Φ (seedPair F w θ)) / Fintype.card Θ ≤
      driftPotential D Φ w - α * (if w.fst = w.snd then 0 else 1) := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  obtain ⟨x, y⟩ := w
  rcases eq_or_ne x y with rfl | hne
  · simp [driftPotential_def, hΦ]
  simp only [hne, ↓reduceIte, mul_one, seedPair_apply]
  rw [div_le_iff₀ hN]
  set b : ℝ := (Φ x y : ℝ)
  set a : Θ → ℝ := fun θ ↦ (Φ (F x θ) (F y θ) : ℝ)
  have hb : b ≤ D := by simp only [b]; exact_mod_cast hD x y
  have hsq : α * Fintype.card Θ ≤ ∑ θ, (a θ - b) ^ 2 := by
    refine (hvar x y hne).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun θ _ ↦ ?_
    split_ifs with h
    · have h' : (Φ (F x θ) (F y θ) : ℤ) ≠ Φ x y := by exact_mod_cast h
      have h1 : (1 : ℤ) ≤ ((Φ (F x θ) (F y θ) : ℤ) - Φ x y) ^ 2 := by
        have := sub_ne_zero.mpr h'
        nlinarith [sq_nonneg ((Φ (F x θ) (F y θ) : ℤ) - Φ x y), Int.one_le_abs this,
          sq_abs ((Φ (F x θ) (F y θ) : ℤ) - Φ x y)]
      have h2 : (1 : ℝ) ≤ (((Φ (F x θ) (F y θ) : ℤ) - Φ x y : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast h1
      simpa [a, b] using h2
    · positivity
  have hsum : ∑ θ, a θ ≤ Fintype.card Θ * b := hdrift x y
  have hexp : ∑ θ, driftPotential D Φ (F x θ, F y θ) =
      2 * (D - b) * ∑ θ, a θ - ∑ θ, (a θ - b) ^ 2 + Fintype.card Θ * b ^ 2 := by
    have : ∀ θ, driftPotential D Φ (F x θ, F y θ) =
        2 * (D - b) * a θ - (a θ - b) ^ 2 + b ^ 2 := fun θ ↦ by
      simp only [driftPotential_def, a]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
  rw [hexp, driftPotential_def]
  -- unfold the potential at the start pair in terms of `b`
  change _ ≤ (b * (2 * D - b) - α) * Fintype.card Θ
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * (D - b))]

/-- **Drift bound.** If a distance $\Phi \le D$ vanishes exactly on the diagonal, does not increase
in expectation under the grand coupling, and changes with probability at least $\alpha \ge 0$ on
every distinct pair, then $\alpha \, t \, \Pr(X_t \ne Y_t) \le D^2$ for every start and every
$t$. -/
theorem mul_offDiagMass_le_of_seed_drift [Nonempty Θ] (hΦ : ∀ x, Φ x x = 0)
    (hD : ∀ x y, Φ x y ≤ D)
    (hdrift : ∀ x y, (∑ θ, (Φ (F x θ) (F y θ) : ℝ)) ≤ Fintype.card Θ * Φ x y)
    (hvar : ∀ x y, x ≠ y →
      α * Fintype.card Θ ≤ ((univ.filter fun θ ↦ Φ (F x θ) (F y θ) ≠ Φ x y).card : ℝ))
    (hα : 0 ≤ α) (t : ℕ) (z : S × S) :
    α * t * offDiagMass ((seedMatrix (seedPair F) ^ t) z) ≤ (D : ℝ) ^ 2 := by
  set G := seedPair F
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  set E : ℕ → ℝ := fun s ↦ ∑ w, (seedMatrix G ^ s) z w * driftPotential D Φ w
  set p : ℕ → ℝ := fun s ↦ offDiagMass ((seedMatrix G ^ s) z)
  have hp : ∀ s, p s = ∑ w, (seedMatrix G ^ s) z w * (if w.fst = w.snd then 0 else 1) :=
    fun s ↦ sum_congr rfl fun w _ ↦ by split_ifs <;> ring
  have hoff : ∀ w : S × S, (∑ θ, (if (G w θ).fst = (G w θ).snd then (0 : ℝ) else 1)) /
      Fintype.card Θ ≤ if w.fst = w.snd then 0 else 1 := fun w ↦ by
    rw [div_le_iff₀ hN]
    split_ifs with hw
    · have : ∀ θ, (G w θ).fst = (G w θ).snd := fun θ ↦ by simp [G, hw]
      simp only [this, ↓reduceIte, sum_const_zero, zero_mul, le_refl]
    · rw [one_mul]
      calc _ ≤ ∑ _θ : Θ, (1 : ℝ) := sum_le_sum fun θ _ ↦ by split_ifs <;> norm_num
        _ = _ := by simp
  have hmono : ∀ s, p (s + 1) ≤ p s := fun s ↦ by
    rw [hp, hp, sum_pow_succ_seedMatrix_mul]
    exact sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (hoff w) (pow_seedMatrix_nonneg _ s z w)
  have hstep : ∀ s, E (s + 1) ≤ E s - α * p s := fun s ↦ by
    simp only [E]
    rw [sum_pow_succ_seedMatrix_mul, hp, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun w _ ↦ ?_
    have := seed_avg_driftPotential_le hΦ hD hdrift hvar w
    nlinarith [pow_seedMatrix_nonneg G s z w]
  have hind : ∀ s, E s + α * s * p s ≤ E 0 := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      push_cast
      nlinarith [hstep s, hmono s, mul_le_mul_of_nonneg_left (hmono s)
        (mul_nonneg hα (Nat.cast_nonneg s : (0 : ℝ) ≤ s))]
  have hE0 : E 0 ≤ (D : ℝ) ^ 2 := by
    simp only [E, pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      ↓reduceIte]
    exact driftPotential_le_sq z
  have hEt : 0 ≤ E t :=
    sum_nonneg fun w _ ↦ mul_nonneg (pow_seedMatrix_nonneg G t z w) (driftPotential_nonneg hD w)
  linarith [hind t]

/-- A stationary law is within the worst pairwise distance of every row: with $\pi P^t = \pi$,
$d_{\mathrm{TV}}(P^t(x, \cdot), \pi) \le \sum_y \pi(y) \, d_{\mathrm{TV}}(P^t(x, \cdot),
P^t(y, \cdot))$. -/
lemma tvDistVec_pow_le_sum_of_isStationaryMeasure {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) (t : ℕ) (x : S) :
    tvDistVec ((P ^ t) x) π ≤ ∑ y, π y * tvDistVec ((P ^ t) x) ((P ^ t) y) := by
  have hpow : π ᵥ* P ^ t = π := hstat.pow t
  have h := Matrix.tvDistVec_vecMul_le_sum (P ^ t) ((P ^ t) x) hπ
  rw [hpow, tvDistVec_comm] at h
  exact h.trans_eq (sum_congr rfl fun y _ ↦ by rw [tvDistVec_comm])

/-- **Mixing from drift.** Under the hypotheses of
`ProbabilityTheory.mul_offDiagMass_le_of_seed_drift` and for a stationary probability vector
$\pi$, the worst-case distance at time $t$ satisfies $\alpha \, t \, d(t) \le D^2$. -/
theorem mul_maxTvDist_seedMatrix_le_of_drift [Nonempty S] [Nonempty Θ] {π : S → ℝ}
    (hstat : IsStationaryMeasure (seedMatrix F) π) (hπ : IsProbDist π)
    (hΦ : ∀ x, Φ x x = 0) (hD : ∀ x y, Φ x y ≤ D)
    (hdrift : ∀ x y, (∑ θ, (Φ (F x θ) (F y θ) : ℝ)) ≤ Fintype.card Θ * Φ x y)
    (hvar : ∀ x y, x ≠ y →
      α * Fintype.card Θ ≤ ((univ.filter fun θ ↦ Φ (F x θ) (F y θ) ≠ Φ x y).card : ℝ))
    (hα : 0 ≤ α) (t : ℕ) :
    α * t * (seedMatrix F).maxTvDist π t ≤ (D : ℝ) ^ 2 := by
  rw [Matrix.maxTvDist_eq_sup']
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' univ_nonempty
    (fun x : S ↦ tvDistVec ((seedMatrix F ^ t) x) π)
  rw [hx]
  have hαt : 0 ≤ α * t := mul_nonneg hα (Nat.cast_nonneg t)
  calc α * t * tvDistVec ((seedMatrix F ^ t) x) π
      ≤ α * t * ∑ y, π y * tvDistVec ((seedMatrix F ^ t) x) ((seedMatrix F ^ t) y) :=
        mul_le_mul_of_nonneg_left (tvDistVec_pow_le_sum_of_isStationaryMeasure hstat hπ t x) hαt
    _ ≤ α * t * ∑ y, π y * ((D : ℝ) ^ 2 / (α * t)) := by
        rcases hαt.eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left ?_ (hπ.left y)) hαt
        rw [le_div_iff₀ hpos, mul_comm]
        refine (mul_le_mul_of_nonneg_left (tvDistVec_pow_seedMatrix_le F t x y) hαt).trans ?_
        exact mul_offDiagMass_le_of_seed_drift hΦ hD hdrift hvar hα t (x, y)
    _ ≤ (D : ℝ) ^ 2 := by
        rw [← sum_mul, hπ.right, one_mul]
        rcases hαt.eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · rw [mul_div_cancel₀ _ hpos.ne']

/-- **Mixing time from drift.** Under the hypotheses of
`ProbabilityTheory.mul_maxTvDist_seedMatrix_le_of_drift` with $\alpha > 0$,
$t_{\mathrm{mix}}(1/4) \le \lceil 4 D^2 / \alpha \rceil + 1$. -/
theorem mixingTime_seedMatrix_le_of_drift [Nonempty S] [Nonempty Θ] {π : S → ℝ}
    (hstat : IsStationaryMeasure (seedMatrix F) π) (hπ : IsProbDist π)
    (hΦ : ∀ x, Φ x x = 0) (hD : ∀ x y, Φ x y ≤ D)
    (hdrift : ∀ x y, (∑ θ, (Φ (F x θ) (F y θ) : ℝ)) ≤ Fintype.card Θ * Φ x y)
    (hvar : ∀ x y, x ≠ y →
      α * Fintype.card Θ ≤ ((univ.filter fun θ ↦ Φ (F x θ) (F y θ) ≠ Φ x y).card : ℝ))
    (hα : 0 < α) :
    (seedMatrix F).mixingTime π (1 / 4) ≤ ⌈4 * (D : ℝ) ^ 2 / α⌉₊ + 1 := by
  set t := ⌈4 * (D : ℝ) ^ 2 / α⌉₊ + 1
  refine Matrix.mixingTime_le_of_le ?_
  have h := mul_maxTvDist_seedMatrix_le_of_drift hstat hπ hΦ hD hdrift hvar hα.le t
  have ht : 4 * (D : ℝ) ^ 2 / α ≤ t := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (4 * (D : ℝ) ^ 2 / α)]
  have htpos : (0 : ℝ) < t := by simp only [t]; positivity
  have h4 : 4 * (D : ℝ) ^ 2 ≤ α * t := by rw [div_le_iff₀ hα] at ht; linarith
  have hd := Matrix.maxTvDist_nonneg (seedMatrix F) π t
  nlinarith [mul_pos hα htpos]

end Drift

/-! ### Mixing from a contracting distance -/

section Contraction

variable {S Θ : Type*} [Fintype S] [DecidableEq S] [Fintype Θ]
variable {F : S → Θ → S} {Φ : S → S → ℕ} {D : ℕ} {ρ : ℝ}

/-- **Contraction bound.** If a distance $\Phi \le D$ is at least $1$ on distinct pairs and the
grand coupling shrinks it in expectation by the factor $\rho \ge 0$, then the grand coupling has
not met by time $t$ with probability at most $D \rho^t$. -/
theorem offDiagMass_pow_seedPair_le_of_contraction [Nonempty Θ]
    (hΦ : ∀ x y, x ≠ y → 1 ≤ Φ x y) (hD : ∀ x y, Φ x y ≤ D) (hρ : 0 ≤ ρ)
    (hcon : ∀ x y, (∑ θ, (Φ (F x θ) (F y θ) : ℝ)) ≤ Fintype.card Θ * ρ * Φ x y)
    (t : ℕ) (z : S × S) :
    offDiagMass ((seedMatrix (seedPair F) ^ t) z) ≤ D * ρ ^ t := by
  set G := seedPair F
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  set E : ℕ → ℝ := fun s ↦ ∑ w, (seedMatrix G ^ s) z w * (Φ w.fst w.snd : ℝ) with hE
  have hstep : ∀ s, E (s + 1) ≤ ρ * E s := fun s ↦ by
    simp only [hE]
    rw [sum_pow_succ_seedMatrix_mul, mul_sum]
    refine sum_le_sum fun w _ ↦ ?_
    have hp := pow_seedMatrix_nonneg G s z w
    have h1 : (∑ θ, (Φ (G w θ).fst (G w θ).snd : ℝ)) / Fintype.card Θ ≤
        ρ * Φ w.fst w.snd := by
      rw [div_le_iff₀ hN]
      have h := hcon w.fst w.snd
      simp only [G, seedPair_apply]
      linarith
    nlinarith
  have hbound : ∀ s, E s ≤ D * ρ ^ s := fun s ↦ by
    induction s with
    | zero =>
      simp only [hE, pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_univ, ↓reduceIte, mul_one]
      exact_mod_cast hD z.fst z.snd
    | succ s ih =>
      calc E (s + 1) ≤ ρ * E s := hstep s
        _ ≤ ρ * (D * ρ ^ s) := mul_le_mul_of_nonneg_left ih hρ
        _ = D * ρ ^ (s + 1) := by ring
  refine le_trans ?_ (hbound t)
  rw [offDiagMass_def]
  refine sum_le_sum fun w _ ↦ ?_
  have hp := pow_seedMatrix_nonneg G t z w
  split_ifs with h
  · positivity
  · have h1 : (1 : ℝ) ≤ Φ w.fst w.snd := by exact_mod_cast hΦ _ _ h
    nlinarith

/-- **Mixing from contraction.** Under the hypotheses of
`ProbabilityTheory.offDiagMass_pow_seedPair_le_of_contraction` and for a stationary probability
vector $\pi$, the worst-case distance at time $t$ is at most $D \rho^t$. -/
theorem maxTvDist_seedMatrix_le_of_contraction [Nonempty S] [Nonempty Θ] {π : S → ℝ}
    (hstat : IsStationaryMeasure (seedMatrix F) π) (hπ : IsProbDist π)
    (hΦ : ∀ x y, x ≠ y → 1 ≤ Φ x y) (hD : ∀ x y, Φ x y ≤ D) (hρ : 0 ≤ ρ)
    (hcon : ∀ x y, (∑ θ, (Φ (F x θ) (F y θ) : ℝ)) ≤ Fintype.card Θ * ρ * Φ x y) (t : ℕ) :
    (seedMatrix F).maxTvDist π t ≤ D * ρ ^ t := by
  rw [Matrix.maxTvDist_eq_sup']
  refine sup'_le _ _ fun x _ ↦ (tvDistVec_pow_le_sum_of_isStationaryMeasure hstat hπ t x).trans ?_
  calc ∑ y, π y * tvDistVec ((seedMatrix F ^ t) x) ((seedMatrix F ^ t) y)
      ≤ ∑ y, π y * (D * ρ ^ t) := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        ((tvDistVec_pow_seedMatrix_le F t x y).trans
          (offDiagMass_pow_seedPair_le_of_contraction hΦ hD hρ hcon t (x, y))) (hπ.left y)
    _ = D * ρ ^ t := by rw [← sum_mul, hπ.right, one_mul]

end Contraction

/-! ### Path coupling for the grand coupling -/

section PathCoupling

/-- **Path coupling.** If two copies of a seed-driven chain started at adjacent states of a
connected graph $G$ end at expected $G$-distance at most $1$ under a common seed, then copies
started anywhere end at expected distance at most their starting distance. Unlike path coupling
for general couplings, no gluing is needed: the triangle inequality is applied seed by seed along
a geodesic. -/
theorem sum_dist_seed_le_of_adj {S Θ : Type*} [Fintype Θ] {G : SimpleGraph S}
    (hG : G.Connected) (F : S → Θ → S)
    (hadj : ∀ z z', G.Adj z z' → (∑ θ, (G.dist (F z θ) (F z' θ) : ℝ)) ≤ Fintype.card Θ)
    (x y : S) :
    (∑ θ, (G.dist (F x θ) (F y θ) : ℝ)) ≤ Fintype.card Θ * G.dist x y := by
  have key : ∀ {a b : S} (w : G.Walk a b),
      (∑ θ, (G.dist (F a θ) (F b θ) : ℝ)) ≤ Fintype.card Θ * w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a z b h w ih =>
      calc (∑ θ, (G.dist (F a θ) (F b θ) : ℝ))
          ≤ ∑ θ, ((G.dist (F a θ) (F z θ) : ℝ) + G.dist (F z θ) (F b θ)) :=
            sum_le_sum fun θ _ ↦ by exact_mod_cast hG.dist_triangle
        _ = (∑ θ, (G.dist (F a θ) (F z θ) : ℝ)) + ∑ θ, (G.dist (F z θ) (F b θ) : ℝ) :=
            sum_add_distrib
        _ ≤ Fintype.card Θ + Fintype.card Θ * w.length := add_le_add (hadj a z h) ih
        _ = Fintype.card Θ * (SimpleGraph.Walk.cons h w).length := by
            rw [SimpleGraph.Walk.length_cons]; push_cast; ring
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist x y
  rw [← hw]
  exact key w

end PathCoupling

/-! ### Primitivity from a connected graph -/

section Primitive

variable {S : Type*} [Fintype S] [DecidableEq S]

open Matrix

/-- Along a walk of a graph on whose edges a nonnegative matrix is positive, the power of the
matrix at the walk length is positive. -/
private theorem pow_length_apply_pos_of_walk {A : Matrix S S ℝ} {G : SimpleGraph S}
    (hnn : ∀ x y, 0 ≤ A x y) (hadj : ∀ x y, G.Adj x y → 0 < A x y) {x y : S} (w : G.Walk x y) :
    0 < (A ^ w.length) x y := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    rw [SimpleGraph.Walk.length_cons, add_comm]
    exact pow_apply_add_pos_of_pos hnn (by rw [pow_one]; exact hadj a b h) ih

/-- Powers of a nonnegative matrix with positive diagonal have positive diagonal. -/
private theorem pow_apply_self_pos {A : Matrix S S ℝ} (hnn : ∀ x y, 0 ≤ A x y)
    (hdiag : ∀ x, 0 < A x x)
    (j : ℕ) (x : S) : 0 < (A ^ j) x x := by
  induction j with
  | zero => simp
  | succ j ih => exact pow_apply_add_pos_of_pos hnn ih (by rw [pow_one]; exact hdiag x)

/-- A nonnegative matrix with positive diagonal that is positive along the edges of a connected
graph is primitive. -/
theorem isPrimitive_of_connected {A : Matrix S S ℝ} {G : SimpleGraph S} (hG : G.Connected)
    (hnn : ∀ x y, 0 ≤ A x y) (hdiag : ∀ x, 0 < A x x) (hadj : ∀ x y, G.Adj x y → 0 < A x y) :
    A.IsPrimitive := by
  refine ⟨hnn, Fintype.card S, Fintype.card_pos_iff.mpr ⟨hG.nonempty.some⟩, fun x y ↦ ?_⟩
  obtain ⟨w⟩ := hG.preconnected x y
  set p := w.toPath
  have hlt : (p : G.Walk x y).length < Fintype.card S := p.property.length_lt
  have h := pow_apply_add_pos_of_pos hnn (pow_apply_self_pos hnn hdiag
    (Fintype.card S - (p : G.Walk x y).length) x) (pow_length_apply_pos_of_walk hnn hadj p.val)
  rwa [Nat.sub_add_cancel hlt.le] at h

end Primitive

end ProbabilityTheory
