/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.DisjointDecomposition

import Mathlib.Algebra.Order.Chebyshev

/-!
# Path comparison of Dirichlet forms and diagonal lower bounds on the spectrum

The canonical-path comparison theorem of Diaconis and Saloff-Coste for two finite chains with a
common stationary distribution, and spectral lower bounds from a lower bound on the diagonal.

For chains `P` and `Q` on a finite state space with common stationary weights `π`, choose for every
pair `(x, y)` a path `γ x y = [x = x₀, x₁, …, xₖ = y]`. The *path load* of an ordered pair `(z, w)`
is `∑_{x,y} π(x) Q(x,y) |γ x y| · #{i : (xᵢ, xᵢ₊₁) = (z, w)}`. If every load at `z ≠ w` is at
most `A · π(z) P(z,w)`, then `E_Q(f) ≤ A · E_P(f)` for every `f` and `γ(Q) ≤ A · γ(P)`. The
congestion constant of the classical statement is the least such `A`; with paths that repeat no
edge, the edge multiplicity is the indicator that the path uses `(z, w)`.

If `P(x, x) ≥ d` for every `x`, then `min (γ(P), 2 d) ≤ 1 - λ_*(P)`
(`Matrix.min_spectralGap_le_absSpectralGap_of_le_diag`), which combines with the comparison bound.

## Main definitions

* `PaperLib.MarkovChain.pathEdges`: the consecutive ordered edges of a vertex list.
* `PaperLib.MarkovChain.pathLoad`: the path load of an ordered pair of states.

## Main results

* `PaperLib.MarkovChain`: `sum_pathEdges_sub`, `sq_sub_le_length_mul_sum_pathEdges`,
  `sum_map_eq_sum_count`, `pathLoad_pair`, `dirichletEnergy_le_mul_of_pathLoad_le`,
  `spectralGap_le_mul_spectralGap_of_pathLoad_le`,
  `min_spectralGap_div_le_absSpectralGap_of_pathLoad_le`.

## References

* P. Diaconis and L. Saloff-Coste, *Comparison theorems for reversible Markov chains*,
  Ann. Appl. Probab. 3 (1993), 696–730.
* D. Randall and P. Tetali, *Analyzing Glauber dynamics by comparison of Markov chains*,
  J. Math. Phys. 41 (2000), 1598–1615.
-/

public section

open scoped BigOperators Matrix
open Finset Matrix ProbabilityTheory

namespace PaperLib.MarkovChain

variable {S : Type*}

/-! ### Paths and path loads -/

/-- Consecutive ordered edges `[(x₀, x₁), …, (xₖ₋₁, xₖ)]` of a vertex list `[x₀, …, xₖ]`. -/
def pathEdges : List S → List (S × S)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pathEdges (b :: t)

/-- The empty list has no steps. -/
@[simp] lemma pathEdges_nil : pathEdges ([] : List S) = [] := by rw [pathEdges]

/-- A one-element list has no steps. -/
@[simp] lemma pathEdges_singleton (a : S) : pathEdges [a] = [] := by rw [pathEdges]

/-- The steps of `a :: b :: t` are `(a, b)` followed by the steps of `b :: t`. -/
@[simp] lemma pathEdges_cons_cons (a b : S) (t : List S) :
    pathEdges (a :: b :: t) = (a, b) :: pathEdges (b :: t) := by rw [pathEdges]

/-- Telescoping along a path: if `l` starts at `x` and ends at `y`, the increments of `f` along
the edges of `l` sum to `f y - f x`. -/
theorem sum_pathEdges_sub (f : S → ℝ) {l : List S} {x y : S} (hx : l.head? = some x)
    (hy : l.getLast? = some y) :
    ((pathEdges l).map fun e ↦ f e.snd - f e.fst).sum = f y - f x := by
  induction l generalizing x with
  | nil => cases hx
  | cons a t ih =>
    rw [List.head?_cons, Option.some_inj] at hx
    subst hx
    cases t with
    | nil =>
      rw [List.getLast?_singleton, Option.some_inj] at hy
      subst hy
      rw [pathEdges_singleton, List.map_nil, List.sum_nil, sub_self]
    | cons b t' =>
      rw [List.getLast?_cons_cons] at hy
      rw [pathEdges_cons_cons, List.map_cons, List.sum_cons, ih rfl hy]
      ring

/-- Cauchy–Schwarz along a path from `x` to `y`:
$(f(y) - f(x))^2 \le |\gamma| \sum_{(u, v) \in \gamma} (f(v) - f(u))^2$. -/
theorem sq_sub_le_length_mul_sum_pathEdges (f : S → ℝ) {l : List S} {x y : S}
    (hx : l.head? = some x) (hy : l.getLast? = some y) :
    (f y - f x) ^ 2 ≤
      ((pathEdges l).length : ℝ) * ((pathEdges l).map fun e ↦ (f e.snd - f e.fst) ^ 2).sum := by
  rw [← sum_pathEdges_sub f hx hy, ← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem]
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (pathEdges l).length)))
    (f := fun i ↦ f ((pathEdges l)[i.val]).snd - f ((pathEdges l)[i.val]).fst)
  rwa [card_univ, Fintype.card_fin] at h

/-! ### Path loads (finite state space) -/

section Finite
variable [Fintype S] [DecidableEq S]

/-- Path load of the ordered pair `(z, w)`:
$\sum_{x, y} \pi(x) Q(x, y)\,|\gamma_{xy}|\,\#\{i : (x_i, x_{i+1}) = (z, w)\}$, where
$|\gamma_{xy}|$ is the number of edges of the path `γ x y`. -/
@[expose] noncomputable def pathLoad (π : S → ℝ) (Q : Matrix S S ℝ) (γ : S → S → List S)
    (z w : S) : ℝ :=
  ∑ x, ∑ y, π x * Q x y *
    (((pathEdges (γ x y)).length : ℝ) * ((pathEdges (γ x y)).count (z, w) : ℝ))

/-- Definitional unfolding of `PaperLib.MarkovChain.pathLoad`. -/
lemma pathLoad_def (π : S → ℝ) (Q : Matrix S S ℝ) (γ : S → S → List S) (z w : S) :
    pathLoad π Q γ z w = ∑ x, ∑ y, π x * Q x y *
      (((pathEdges (γ x y)).length : ℝ) * ((pathEdges (γ x y)).count (z, w) : ℝ)) := rfl

/-- A sum over a list of ordered pairs, regrouped by multiplicity. -/
theorem sum_map_eq_sum_count (l : List (S × S)) (g : S × S → ℝ) :
    (l.map g).sum = ∑ e : S × S, (l.count e : ℝ) * g e := by
  rw [Finset.sum_list_map_count, ← sum_subset (subset_univ l.toFinset) fun e _ he ↦ by
    rw [List.mem_toFinset] at he
    rw [List.count_eq_zero_of_not_mem he, Nat.cast_zero, zero_mul]]
  exact sum_congr rfl fun e _ ↦ nsmul_eq_mul _ _

/-- Regrouping of the load-weighted squared increments by source pair. -/
private lemma sum_mul_pathLoad (π : S → ℝ) (Q : Matrix S S ℝ) (γ : S → S → List S)
    (g : S × S → ℝ) :
    ∑ e : S × S, g e * pathLoad π Q γ e.fst e.snd =
      ∑ x, ∑ y, π x * Q x y * (((pathEdges (γ x y)).length : ℝ) *
        ∑ e : S × S, ((pathEdges (γ x y)).count e : ℝ) * g e) := by
  simp only [pathLoad, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun e _ ↦ by ring

/-- **Diaconis–Saloff-Coste path comparison.** Let `P` and `Q` be row-stochastic with common
stationary weights `π ≥ 0`, and let `γ x y` be a path from `x` to `y` for every pair. If the path
load of every ordered pair `z ≠ w` is at most `A · π(z) P(z, w)`, then
$\mathcal{E}_Q(f) \le A\,\mathcal{E}_P(f)$. -/
theorem dirichletEnergy_le_mul_of_pathLoad_le {P Q : Matrix S S ℝ} {π : S → ℝ} {A : ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsStochasticMatrix Q) (hQstat : IsStationaryMeasure Q π) (hπ : ∀ x, 0 ≤ π x)
    (γ : S → S → List S) (hhead : ∀ x y, (γ x y).head? = some x)
    (hlast : ∀ x y, (γ x y).getLast? = some y)
    (hload : ∀ z w, z ≠ w → pathLoad π Q γ z w ≤ A * (π z * P z w)) (f : S → ℝ) :
    Q.dirichletEnergy π f ≤ A * P.dirichletEnergy π f := by
  set g : S × S → ℝ := fun e ↦ (f e.snd - f e.fst) ^ 2 with hg
  have hkey (x y : S) : π x * Q x y * (f x - f y) ^ 2 ≤ π x * Q x y *
      (((pathEdges (γ x y)).length : ℝ) *
        ∑ e : S × S, ((pathEdges (γ x y)).count e : ℝ) * g e) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ x) (hQ.nonneg x y))
    rw [← sum_map_eq_sum_count, ← neg_sub, neg_sq]
    exact sq_sub_le_length_mul_sum_pathEdges f (hhead x y) (hlast x y)
  have hcmp (e : S × S) :
      g e * pathLoad π Q γ e.fst e.snd ≤ g e * (A * (π e.fst * P e.fst e.snd)) := by
    by_cases he : e.fst = e.snd
    · have hg0 : g e = 0 := by
        rw [hg]
        dsimp only
        rw [he, sub_self, zero_pow two_ne_zero]
      rw [hg0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hload _ _ he) (sq_nonneg _)
  calc Q.dirichletEnergy π f = (1 / 2 : ℝ) * ∑ x, ∑ y, π x * Q x y * (f x - f y) ^ 2 :=
        dirichletEnergy_eq_half_sum_sq_sub hQ hQstat f
    _ ≤ (1 / 2 : ℝ) * ∑ e : S × S, g e * pathLoad π Q γ e.fst e.snd := by
        rw [sum_mul_pathLoad]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hkey x y)
          (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ e : S × S, g e * (A * (π e.fst * P e.fst e.snd)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ hcmp e) (by norm_num)
    _ = A * P.dirichletEnergy π f := by
        rw [dirichletEnergy_eq_half_sum_sq_sub hP hPstat, Fintype.sum_prod_type]
        simp only [mul_sum]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ ?_
        rw [hg]
        ring

/-- Spectral-gap form of the path comparison: under the hypotheses of
`dirichletEnergy_le_mul_of_pathLoad_le` for reversible chains and `π > 0` a probability
distribution, $\gamma(Q) \le A\,\gamma(P)$, i.e. $\gamma(P) \ge \gamma(Q) / A$. -/
theorem spectralGap_le_mul_spectralGap_of_pathLoad_le [Nontrivial S] {P Q : Matrix S S ℝ}
    {π : S → ℝ} {A : ℝ} (hA : 0 < A) (hP : IsStochasticMatrix P)
    (hPrev : IsReversibleMeasure P π) (hQ : IsStochasticMatrix Q)
    (hQrev : IsReversibleMeasure Q π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (γ : S → S → List S) (hhead : ∀ x y, (γ x y).head? = some x)
    (hlast : ∀ x y, (γ x y).getLast? = some y)
    (hload : ∀ z w, z ≠ w → pathLoad π Q γ z w ≤ A * (π z * P z w)) :
    Q.spectralGap ≤ A * P.spectralGap := by
  have hcomp (f : S → ℝ) : A⁻¹ * Q.dirichletEnergy π f ≤ P.dirichletEnergy π f := by
    rw [inv_mul_le_iff₀ hA]
    exact dirichletEnergy_le_mul_of_pathLoad_le hP (hPrev.isStationaryMeasure hP) hQ
      (hQrev.isStationaryMeasure hQ) (fun x ↦ (hπ x).le) γ hhead hlast hload f
  have h := mul_spectralGap_le_of_dirichletEnergy_le (inv_nonneg.mpr hA.le) hP hPrev hQ hQrev
    hπ_prob hπ hcomp
  rwa [inv_mul_le_iff₀ hA] at h

/-- Single-edge paths `γ x y = [x, y]` load each ordered pair `(z, w)` with exactly
`π(z) Q(z, w)`. -/
theorem pathLoad_pair (π : S → ℝ) (Q : Matrix S S ℝ) (z w : S) :
    pathLoad π Q (fun x y ↦ [x, y]) z w = π z * Q z w := by
  simp [pathLoad, List.count_cons, Prod.ext_iff, ite_and]

/-- Non-vacuity of the path comparison hypotheses: single-edge paths compare a chain with
itself at constant `A = 1`. -/
example {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hPstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    P.dirichletEnergy π f ≤ 1 * P.dirichletEnergy π f :=
  dirichletEnergy_le_mul_of_pathLoad_le hP hPstat hP hPstat hπ (fun x y ↦ [x, y])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun z w _ ↦ (pathLoad_pair π P z w).trans_le
      (one_mul (π z * P z w)).symm.le) f

end Finite

/-! ### Diagonal lower bounds on the spectrum -/

section Diagonal
variable [Fintype S] [DecidableEq S]

/-- Path comparison combined with a diagonal bound: under the hypotheses of
`spectralGap_le_mul_spectralGap_of_pathLoad_le` and `P(x, x) ≥ d` for every `x`,
`min (γ(Q) / A, 2 d) ≤ 1 - λ_*(P)`. -/
theorem min_spectralGap_div_le_absSpectralGap_of_pathLoad_le [Nontrivial S]
    {P Q : Matrix S S ℝ} {π : S → ℝ} {A d : ℝ} (hA : 0 < A) (hP : IsStochasticMatrix P)
    (hPrev : IsReversibleMeasure P π) (hQ : IsStochasticMatrix Q)
    (hQrev : IsReversibleMeasure Q π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (γ : S → S → List S) (hhead : ∀ x y, (γ x y).head? = some x)
    (hlast : ∀ x y, (γ x y).getLast? = some y)
    (hload : ∀ z w, z ≠ w → pathLoad π Q γ z w ≤ A * (π z * P z w)) (hdiag : ∀ x, d ≤ P x x) :
    min (Q.spectralGap / A) (2 * d) ≤ P.absSpectralGap := by
  have hgap := spectralGap_le_mul_spectralGap_of_pathLoad_le hA hP hPrev hQ hQrev hπ_prob hπ γ
    hhead hlast hload
  have hdiv : Q.spectralGap / A ≤ P.spectralGap := by rwa [div_le_iff₀' hA]
  exact (min_le_min_right _ hdiv).trans
    (min_spectralGap_le_absSpectralGap_of_le_diag hP hPrev hπ_prob hπ hdiag)

end Diagonal

/-! ### Edges of a run of moves -/

section Scan

variable {S α : Type*}

/-- The steps of `a` followed by a `List.scanl` list start with `(a, b)`. -/
lemma pathEdges_cons_scanl (f : S → α → S) (a b : S) (l : List α) :
    pathEdges (a :: List.scanl f b l) = (a, b) :: pathEdges (List.scanl f b l) := by
  cases l <;> simp [List.scanl_nil, List.scanl_cons]

/-- A `List.scanl` list over `l` has exactly `l.length` steps. -/
lemma length_pathEdges_scanl (f : S → α → S) (x : S) (l : List α) :
    (pathEdges (List.scanl f x l)).length = l.length := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih =>
    rw [List.scanl_cons, pathEdges_cons_scanl, List.length_cons, ih, List.length_cons]

/-- Each edge of a run of moves is a move. -/
lemma exists_eq_of_mem_pathEdges_scanl (f : S → α → S) (x : S) (l : List α) {u v : S}
    (h : (u, v) ∈ pathEdges (List.scanl f x l)) : ∃ c, v = f u c := by
  induction l generalizing x with
  | nil => simp at h
  | cons c l ih =>
    rw [List.scanl_cons, pathEdges_cons_scanl, List.mem_cons] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨c, rfl⟩
    · exact ih _ h

/-- An edge occurs in a run of moves at most as often as the run visits its start. -/
lemma count_pathEdges_scanl_le [DecidableEq S] (f : S → α → S) (x z w : S) (l : List α) :
    (pathEdges (List.scanl f x l)).count (z, w) ≤
      ∑ s ∈ range l.length, if (l.take s).foldl f x = z then 1 else 0 := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih =>
    rw [List.scanl_cons, pathEdges_cons_scanl, List.count_cons, List.length_cons, sum_range_succ']
    simp only [List.take_succ_cons, List.foldl_cons, List.take_zero, List.foldl_nil]
    have h1 : (if ((x, f x c) == (z, w)) = true then 1 else 0) ≤ (if x = z then 1 else 0) := by
      split_ifs with h1 h2 <;> simp_all
    exact Nat.add_le_add (ih (f x c)) h1

/-- A fold of injective moves is injective. -/
lemma foldl_injective (f : S → α → S) (hf : ∀ c, Function.Injective (f · c)) (l : List α) :
    Function.Injective (fun x ↦ l.foldl f x) := by
  induction l with
  | nil => exact fun _ _ h ↦ h
  | cons c l ih => exact fun x y h ↦ hf c (ih h)

end Scan

end PaperLib.MarkovChain
