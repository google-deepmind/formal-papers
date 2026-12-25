module

public import PaperLib.Combinatorics.SimpleGraph.Antipodal
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Parameters and Adjacency Spectra of Distance-Regular Graphs

This module develops distance-regular graphs with classical parameters $(D, b, \alpha, \beta)$ and
their tridiagonal intersection spectra, following Brouwer, Cohen, and Neumaier
(*Distance-Regular Graphs*, Springer, 1989, Chapters 4, 6, and 8), under standard Lean axioms:

1. **Rank-one Gaussian binomial coefficients (`SimpleGraph.gaussianBinomOne`)**:
   $\begin{bmatrix} j \\ 1 \end{bmatrix}_b = \sum_{m = 0}^{j - 1} b^m$, recurrence identities, and
   $\begin{bmatrix} D \\ 1 \end{bmatrix}_b - \begin{bmatrix} i \\ 1 \end{bmatrix}_b =
   b^i \begin{bmatrix} D - i \\ 1 \end{bmatrix}_b$.
2. **Classical parameter arrays (`SimpleGraph.classicalIntersectionB`,
   `SimpleGraph.classicalIntersectionC`, `SimpleGraph.IsClassicalParameterArray`,
   `SimpleGraph.HasClassicalParameters`)**: parametric intersection numbers, totalized `bVal` and
   `cVal` formulas, connectedness, diameter, and isomorphism invariance.
3. **Positivity and integrality of the base parameter $b$**: strict positivity $b_l > 0$ ($l < D$)
   and $c_l > 0$ ($1 \le l \le D$), nonvanishing $b \notin \{0, -1\}$ for $D \ge 2$, and
   integrality $b \in \mathbb{Z} \setminus \{0, -1\}$ ($b \ge 1$ or $b \le -2$) for $D \ge 3$.
4. **Tridiagonal intersection matrix and classical spectrum (`SimpleGraph.intersectionTridiag`,
   `SimpleGraph.classicalAdjEigenvalue`)**: distance-matrix adjacency recurrences, $|\sigma(G)| =
   D + 1$ for distance-regular graphs, lower-unitriangular Gaussian-binomial similarity, and exact
   identification of the distinct eigenvalues $\theta_i = b_i / b^i -
   \begin{bmatrix} i \\ 1 \end{bmatrix}_b$ ($0 \le i \le D$).
5. **Concrete finite witnesses**: $Q_3$ (`cubeThreeGraph`) has classical parameters $(3, 1, 0, 1)$,
   while $C_6$ (`cycleGraph 6`) admits no classical parameters $(3, b, \alpha, \beta)$.

## Main declarations

- `SimpleGraph.gaussianBinomOne`, `SimpleGraph.gaussianBinomOne_succ`,
  `SimpleGraph.gaussianBinomOne_succ'`, `SimpleGraph.gaussianBinomOne_sub`
- `SimpleGraph.classicalIntersectionB`, `SimpleGraph.classicalIntersectionC`,
  `SimpleGraph.IsClassicalParameterArray`, `SimpleGraph.HasClassicalParameters`,
  `SimpleGraph.Iso.hasClassicalParameters_iff`
- `SimpleGraph.IsDistanceRegular.bVal_pos`, `SimpleGraph.IsDistanceRegular.cVal_pos`,
  `SimpleGraph.HasClassicalParameters.b_ne_zero_of_two_le`,
  `SimpleGraph.HasClassicalParameters.b_ne_neg_one_of_two_le`,
  `SimpleGraph.HasClassicalParameters.exists_int_b_of_three_le`,
  `SimpleGraph.HasClassicalParameters.one_le_or_le_neg_two_of_three_le`
- `SimpleGraph.classicalAdjEigenvalue`, `SimpleGraph.classicalAdjEigenvalue_eq_sub`,
  `SimpleGraph.intersectionTridiag`, `SimpleGraph.IsDistanceRegular.card_adjSpectrum_eq`,
  `SimpleGraph.IsDistanceRegular.adjSpectrum_eq_roots_intersectionTridiag`,
  `SimpleGraph.HasClassicalParameters.adjSpectrum_eq_image`,
  `SimpleGraph.HasClassicalParameters.adjSpectrum_eq_image_of_two_le`
- `SimpleGraph.hasClassicalParameters_cubeThreeGraph`,
  `SimpleGraph.not_hasClassicalParameters_cycleGraph_six`

Following Brouwer, Cohen, and Neumaier,
*Distance-Regular Graphs*, Springer, 1989:
- `gaussianBinomOne`, `classicalIntersectionB`,
  `classicalIntersectionC`, `IsClassicalParameterArray`, `HasClassicalParameters`,
  `classicalAdjEigenvalue`, `intersectionTridiag`.
- `IsDistanceRegular.bVal_pos`, `IsDistanceRegular.cVal_pos`,
  `HasClassicalParameters.b_ne_zero_of_two_le`,
  `HasClassicalParameters.b_ne_neg_one_of_two_le`,
  `HasClassicalParameters.exists_int_b_of_three_le`,
  `HasClassicalParameters.one_le_or_le_neg_two_of_three_le`.
- `classicalAdjEigenvalue_eq_sub`,
  `IsDistanceRegular.distMatrix_zero_mul_adjMatrix`,
  `IsDistanceRegular.distMatrix_mul_adjMatrix_of_pos`,
  `IsDistanceRegular.subset_roots_charpoly_intersectionTridiag`,
  `IsDistanceRegular.le_card_adjSpectrum`, `IsDistanceRegular.card_adjSpectrum_eq`,
  `IsDistanceRegular.adjSpectrum_eq_roots_intersectionTridiag`,
  `HasClassicalParameters.adjSpectrum_eq_image`,
  `HasClassicalParameters.adjSpectrum_eq_image_of_two_le`.
- `hasClassicalParameters_cubeThreeGraph`,
  `not_hasClassicalParameters_cycleGraph_six`.

## References

* Shiping Liu, Heng Zhang, *Monotonic normalized heat diffusion for distance-regular graphs with
  classical parameters of diameter $3$*, arXiv:2505.04314 (2025) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Rank-One Gaussian Binomial Coefficients -/

section GaussianBinomOne

/-- The rank-one Gaussian binomial coefficient
$\begin{bmatrix} j \\ 1 \end{bmatrix}_b = \sum_{m = 0}^{j - 1} b^m$ over $\mathbb{R}$. -/
def gaussianBinomOne (b : ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range j, b ^ m

/-- Definitional sum expansion of `SimpleGraph.gaussianBinomOne`. -/
theorem gaussianBinomOne_def (b : ℝ) (j : ℕ) :
    gaussianBinomOne b j = ∑ m ∈ Finset.range j, b ^ m := by rfl

/-- At $j = 0$, the rank-one Gaussian binomial coefficient vanishes. -/
@[simp] theorem gaussianBinomOne_zero (b : ℝ) : gaussianBinomOne b 0 = 0 := by
  simp [gaussianBinomOne]

/-- At $j = 1$, the rank-one Gaussian binomial coefficient equals $1$. -/
@[simp] theorem gaussianBinomOne_one (b : ℝ) : gaussianBinomOne b 1 = 1 := by
  simp [gaussianBinomOne]

/-- Upper-endpoint step recurrence
$\begin{bmatrix} j + 1 \\ 1 \end{bmatrix}_b = \begin{bmatrix} j \\ 1 \end{bmatrix}_b + b^j$. -/
theorem gaussianBinomOne_succ (b : ℝ) (j : ℕ) :
    gaussianBinomOne b (j + 1) = gaussianBinomOne b j + b ^ j := by
  exact Finset.sum_range_succ (fun m ↦ b ^ m) j

/-- Lower-endpoint Horner recurrence
$\begin{bmatrix} j + 1 \\ 1 \end{bmatrix}_b = 1 + b \begin{bmatrix} j \\ 1 \end{bmatrix}_b$. -/
theorem gaussianBinomOne_succ' (b : ℝ) (j : ℕ) :
    gaussianBinomOne b (j + 1) = 1 + b * gaussianBinomOne b j := by
  induction j with
  | zero => simp [gaussianBinomOne_succ]
  | succ j ih =>
    calc
      gaussianBinomOne b (j + 2) = gaussianBinomOne b (j + 1) + b ^ (j + 1) :=
        gaussianBinomOne_succ b (j + 1)
      _ = (1 + b * gaussianBinomOne b j) + b * b ^ j := by rw [ih, pow_succ']
      _ = 1 + b * (gaussianBinomOne b j + b ^ j) := by ring
      _ = 1 + b * gaussianBinomOne b (j + 1) := by rw [gaussianBinomOne_succ]

/-- Explicit formula $\begin{bmatrix} 2 \\ 1 \end{bmatrix}_b = 1 + b$. -/
theorem gaussianBinomOne_two (b : ℝ) : gaussianBinomOne b 2 = 1 + b := by
  rw [gaussianBinomOne_succ', gaussianBinomOne_one, mul_one]

/-- Explicit formula $\begin{bmatrix} 3 \\ 1 \end{bmatrix}_b = 1 + b + b^2$. -/
theorem gaussianBinomOne_three (b : ℝ) : gaussianBinomOne b 3 = 1 + b + b ^ 2 := by
  rw [gaussianBinomOne_succ, gaussianBinomOne_two]

/-- Telescoping shift identity: for $i \le D$,
$\begin{bmatrix} D \\ 1 \end{bmatrix}_b - \begin{bmatrix} i \\ 1 \end{bmatrix}_b =
b^i \begin{bmatrix} D - i \\ 1 \end{bmatrix}_b$. -/
theorem gaussianBinomOne_sub {b : ℝ} {i D : ℕ} (hi : i ≤ D) :
    gaussianBinomOne b D - gaussianBinomOne b i = b ^ i * gaussianBinomOne b (D - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, gaussianBinomOne_succ, gaussianBinomOne_succ, pow_add]
    linear_combination ih

private lemma gaussianBinomOne_mul_sub_one (b : ℝ) (j : ℕ) :
    gaussianBinomOne b j * (b - 1) = b ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [gaussianBinomOne_succ, pow_succ]
    linear_combination ih

end GaussianBinomOne

/-! ### 2. Classical Parameter Intersection Arrays and Distance-Regular Graphs -/

section ClassicalParameterDefs

/-- Parametric forward intersection number
$b_i = \bigl(\begin{bmatrix} D \\ 1 \end{bmatrix}_b -
\begin{bmatrix} i \\ 1 \end{bmatrix}_b\bigr)\bigl(\beta -
\alpha \begin{bmatrix} i \\ 1 \end{bmatrix}_b\bigr)$ of a classical parameter tuple
$(D, b, \alpha, \beta)$. -/
def classicalIntersectionB (D : ℕ) (b α β : ℝ) (i : ℕ) : ℝ :=
  (gaussianBinomOne b D - gaussianBinomOne b i) * (β - α * gaussianBinomOne b i)

/-- Definitional expansion of `SimpleGraph.classicalIntersectionB`. -/
theorem classicalIntersectionB_def (D : ℕ) (b α β : ℝ) (i : ℕ) :
    classicalIntersectionB D b α β i =
      (gaussianBinomOne b D - gaussianBinomOne b i) * (β - α * gaussianBinomOne b i) := by rfl

/-- Boundary evaluation $b_0 = \begin{bmatrix} D \\ 1 \end{bmatrix}_b \beta$. -/
@[simp] theorem classicalIntersectionB_zero (D : ℕ) (b α β : ℝ) :
    classicalIntersectionB D b α β 0 = gaussianBinomOne b D * β := by
  simp [classicalIntersectionB]

/-- Boundary vanishing $b_D = 0$ of `SimpleGraph.classicalIntersectionB`. -/
@[simp] theorem classicalIntersectionB_self (D : ℕ) (b α β : ℝ) :
    classicalIntersectionB D b α β D = 0 := by
  simp [classicalIntersectionB]

/-- Parametric backward intersection number
$c_i = \begin{bmatrix} i \\ 1 \end{bmatrix}_b \bigl(1 +
\alpha \begin{bmatrix} i - 1 \\ 1 \end{bmatrix}_b\bigr)$ of a classical parameter tuple. -/
def classicalIntersectionC (b α : ℝ) (i : ℕ) : ℝ :=
  gaussianBinomOne b i * (1 + α * gaussianBinomOne b (i - 1))

/-- Definitional expansion of `SimpleGraph.classicalIntersectionC`. -/
theorem classicalIntersectionC_def (b α : ℝ) (i : ℕ) :
    classicalIntersectionC b α i =
      gaussianBinomOne b i * (1 + α * gaussianBinomOne b (i - 1)) := by rfl

/-- Boundary vanishing $c_0 = 0$ of `SimpleGraph.classicalIntersectionC`. -/
@[simp] theorem classicalIntersectionC_zero (b α : ℝ) :
    classicalIntersectionC b α 0 = 0 := by
  simp [classicalIntersectionC]

/-- Unit evaluation $c_1 = 1$ of `SimpleGraph.classicalIntersectionC`. -/
@[simp] theorem classicalIntersectionC_one (b α : ℝ) :
    classicalIntersectionC b α 1 = 1 := by
  simp [classicalIntersectionC]

/-- Predicate asserting that `arr : IntersectionArray D` is given by the classical parameter
formulas with parameters `(D, b, α, β)`. -/
def IsClassicalParameterArray (D : ℕ) (b α β : ℝ) (arr : IntersectionArray D) : Prop :=
  (∀ i : Fin D, (arr.b i : ℝ) = classicalIntersectionB D b α β i.val) ∧
    (∀ i : Fin D, (arr.c i : ℝ) = classicalIntersectionC b α (i.val + 1))

/-- Definitional expansion of `SimpleGraph.IsClassicalParameterArray`. -/
theorem isClassicalParameterArray_def (D : ℕ) (b α β : ℝ) (arr : IntersectionArray D) :
    IsClassicalParameterArray D b α β arr ↔
      (∀ i : Fin D, (arr.b i : ℝ) = classicalIntersectionB D b α β i.val) ∧
        (∀ i : Fin D, (arr.c i : ℝ) = classicalIntersectionC b α (i.val + 1)) := by rfl

/-- Characterization of `SimpleGraph.IsClassicalParameterArray` in terms of `arr.b` and `arr.c`. -/
theorem isClassicalParameterArray_iff {D : ℕ} {b α β : ℝ}
    {arr : IntersectionArray D} :
    IsClassicalParameterArray D b α β arr ↔
      (∀ i : Fin D, (arr.b i : ℝ) = classicalIntersectionB D b α β i.val) ∧
        (∀ i : Fin D, (arr.c i : ℝ) = classicalIntersectionC b α (i.val + 1)) := by rfl

/-- Totalized evaluation `(arr.bVal i : ℝ) = classicalIntersectionB D b α β i` for all `i ≤ D`. -/
theorem IsClassicalParameterArray.bVal_eq {D : ℕ} {b α β : ℝ} {arr : IntersectionArray D}
    (h : IsClassicalParameterArray D b α β arr) {i : ℕ} (hi : i ≤ D) :
    (arr.bVal i : ℝ) = classicalIntersectionB D b α β i := by
  rcases hi.eq_or_lt with rfl | hlt
  · simp
  · rw [arr.bVal_eq_of_lt hlt]; exact h.1 ⟨i, hlt⟩

/-- Totalized evaluation `(arr.cVal i : ℝ) = classicalIntersectionC b α i` for `1 ≤ i ≤ D`. -/
theorem IsClassicalParameterArray.cVal_eq {D : ℕ} {b α β : ℝ} {arr : IntersectionArray D}
    (h : IsClassicalParameterArray D b α β arr) {i : ℕ} (hi₀ : 1 ≤ i) (hi : i ≤ D) :
    (arr.cVal i : ℝ) = classicalIntersectionC b α i := by
  rw [arr.cVal_eq_of_pos_le (by omega) hi]
  simpa [Nat.sub_add_cancel hi₀] using h.2 ⟨i - 1, by omega⟩

/-- A finite simple graph `G` has *classical parameters* `(D, b, α, β)` if it is distance-regular
of diameter `D` with an intersection array satisfying `IsClassicalParameterArray D b α β arr`. -/
def HasClassicalParameters {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (b α β : ℝ) : Prop :=
  ∃ (k : ℕ) (arr : IntersectionArray D),
    G.IsDistanceRegular k D arr ∧ IsClassicalParameterArray D b α β arr

/-- Definitional expansion of `SimpleGraph.HasClassicalParameters`. -/
theorem hasClassicalParameters_def {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (b α β : ℝ) :
    G.HasClassicalParameters D b α β ↔
      ∃ (k : ℕ) (arr : IntersectionArray D),
        G.IsDistanceRegular k D arr ∧ IsClassicalParameterArray D b α β arr := by rfl

/-- Characterization of `SimpleGraph.HasClassicalParameters`. -/
theorem hasClassicalParameters_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : ℕ} {b α β : ℝ} :
    G.HasClassicalParameters D b α β ↔
      ∃ (k : ℕ) (arr : IntersectionArray D),
        G.IsDistanceRegular k D arr ∧ IsClassicalParameterArray D b α β arr := by rfl

/-- Every finite simple graph with classical parameters is connected. -/
theorem HasClassicalParameters.connected {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    {b α β : ℝ} (hG : G.HasClassicalParameters D b α β) : G.Connected := by
  rcases hG with ⟨_, _, hDR, _⟩; exact hDR.connected

/-- The diameter of a graph with classical parameters `(D, b, α, β)` equals `D`. -/
theorem HasClassicalParameters.diam_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    {b α β : ℝ} (hG : G.HasClassicalParameters D b α β) : G.diam = D := by
  rcases hG with ⟨_, _, hDR, _⟩; exact hDR.diam_eq

/-- Graph isomorphisms preserve `SimpleGraph.HasClassicalParameters` with identical parameters. -/
theorem Iso.hasClassicalParameters_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {D : ℕ} {b α β : ℝ} :
    G.HasClassicalParameters D b α β ↔ H.HasClassicalParameters D b α β := by
  simp only [SimpleGraph.hasClassicalParameters_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦ φ.isDistanceRegular_iff

end ClassicalParameterDefs

/-! ### 3. Positivity of Intersection Numbers and Integrality of Base Parameter $b$ -/

section IntegralityOfB

/-- In any distance-regular graph of diameter `D`, every forward intersection number `arr.bVal l`
with `l < D` is strictly positive. -/
theorem IsDistanceRegular.bVal_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {k D : ℕ}
    {arr : IntersectionArray D} (hG : G.IsDistanceRegular k D arr) {l : ℕ} (hl : l < D) :
    0 < arr.bVal l := by
  obtain ⟨u, w, huw⟩ :=
    hG.connected.exists_dist_eq_of_le_diam (l := l + 1) (by rw [hG.diam_eq]; omega)
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u w
  have hplen : p.length = l + 1 := hp.trans huw
  let v := p.getVert l
  have huv : G.dist u v = l := by
    have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take l)
    rw [Walk.take_length, hplen, Nat.min_eq_left (by omega)] at hsub
    exact hsub.symm
  have hadj : G.Adj v w := by
    have hstep := p.adj_getVert_succ (i := l) (by omega)
    have hlast : p.getVert (l + 1) = w := by rw [← hplen, Walk.getVert_length]
    rwa [hlast] at hstep
  rw [← hG.bVal_spec huv, neighborSphereCount_eq_card_neighborSphereFinset]
  exact Finset.card_pos.mpr ⟨w, hG.connected.mem_neighborSphereFinset_iff.mpr ⟨hadj, huw⟩⟩

/-- In any distance-regular graph of diameter `D`, every backward intersection number `arr.cVal l`
with `1 ≤ l ≤ D` is strictly positive. -/
theorem IsDistanceRegular.cVal_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {k D : ℕ}
    {arr : IntersectionArray D} (hG : G.IsDistanceRegular k D arr) {l : ℕ}
    (hl₀ : 1 ≤ l) (hl : l ≤ D) :
    0 < arr.cVal l := by
  obtain ⟨u, v, huv⟩ :=
    hG.connected.exists_dist_eq_of_le_diam (l := l) (by rw [hG.diam_eq]; exact hl)
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist u v
  have hplen : p.length = l := hp.trans huv
  let w := p.getVert (l - 1)
  have huw : G.dist u w = l - 1 := by
    have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take (l - 1))
    rw [Walk.take_length, hplen, Nat.min_eq_left (by omega)] at hsub
    exact hsub.symm
  have hadj : G.Adj v w := by
    have hstep := p.adj_getVert_succ (i := l - 1) (by omega)
    have hlast : p.getVert (l - 1 + 1) = v := by
      rw [Nat.sub_add_cancel hl₀, ← hplen, Walk.getVert_length]
    rw [hlast] at hstep
    exact hstep.symm
  rw [← hG.cVal_spec hl₀ huv, neighborSphereCount_eq_card_neighborSphereFinset]
  exact Finset.card_pos.mpr ⟨w, hG.connected.mem_neighborSphereFinset_iff.mpr ⟨hadj, huw⟩⟩

/-- If a graph has classical parameters `(D, b, α, β)` with `2 ≤ D`, then `b ≠ 0`. -/
theorem HasClassicalParameters.b_ne_zero_of_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : ℕ} {b α β : ℝ} (hG : G.HasClassicalParameters D b α β) (hD : 2 ≤ D) :
    b ≠ 0 := by
  rintro rfl
  rcases hG with ⟨k, arr, hDR, hCl⟩
  have hb1_pos : (0 : ℝ) < (arr.bVal 1 : ℝ) :=
    Nat.cast_pos.mpr ((_root_.SimpleGraph.IsDistanceRegular.bVal_pos (l := 1) hDR) (by omega))
  have hGD : gaussianBinomOne 0 D = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hD
    rw [show 2 + m = (m + 1) + 1 by omega, gaussianBinomOne_succ', zero_mul, add_zero]
  have hb1_zero : (arr.bVal 1 : ℝ) = 0 := by
    rw [hCl.bVal_eq (by omega), classicalIntersectionB_def, hGD, gaussianBinomOne_one, sub_self,
      zero_mul]
  linarith

/-- If a graph has classical parameters `(D, b, α, β)` with `2 ≤ D`, then `b ≠ -1`. -/
theorem HasClassicalParameters.b_ne_neg_one_of_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : ℕ} {b α β : ℝ} (hG : G.HasClassicalParameters D b α β) (hD : 2 ≤ D) :
    b ≠ -1 := by
  rintro rfl
  rcases hG with ⟨k, arr, hDR, hCl⟩
  have hc2_pos : (0 : ℝ) < (arr.cVal 2 : ℝ) :=
    Nat.cast_pos.mpr ((_root_.SimpleGraph.IsDistanceRegular.cVal_pos (l := 2) hDR) (by omega) hD)
  have hc2_zero : (arr.cVal 2 : ℝ) = 0 := by
    rw [hCl.cVal_eq (by omega) hD, classicalIntersectionC_def, gaussianBinomOne_two]; ring
  linarith

private lemma exists_int_of_monic_quad_and_rat {b : ℝ} {m n p q : ℤ} (hq : q ≠ 0)
    (hquad : b ^ 2 + (m : ℝ) * b + (n : ℝ) = 0)
    (hlin : (q : ℝ) * b = (p : ℝ)) :
    ∃ z : ℤ, b = z := by
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hrb : (r : ℝ) = b := by
    simp only [r, Rat.cast_div, Rat.cast_intCast]
    exact (eq_div_of_mul_eq hqR (by linarith)).symm
  have hr_quad : r ^ 2 + (m : ℚ) * r + (n : ℚ) = 0 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast; rwa [hrb]
  have hmul : (r.num : ℚ) ^ 2 + (m : ℚ) * r.num * r.den + (n : ℚ) * (r.den : ℚ) ^ 2 = 0 := by
    rw [← Rat.mul_den_eq_num r]
    linear_combination (r.den : ℚ) ^ 2 * hr_quad
  have hint : r.num ^ 2 + m * r.num * (r.den : ℤ) + n * (r.den : ℤ) ^ 2 = 0 := by
    exact_mod_cast hmul
  have hdvd_int : (r.den : ℤ) ∣ r.num * r.num :=
    ⟨-(m * r.num + n * (r.den : ℤ)), by linear_combination hint⟩
  have hdvd_nat : r.den ∣ r.num.natAbs * r.num.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_int
    rwa [Int.natAbs_natCast, Int.natAbs_mul] at h
  have hcop : Nat.Coprime r.den r.num.natAbs := r.reduced.symm
  have hdvd1 : r.den ∣ 1 := by
    have h1 : r.den ∣ r.num.natAbs := hcop.dvd_of_dvd_mul_left hdvd_nat
    exact hcop.dvd_of_dvd_mul_left (by simpa using h1)
  have hden1 : r.den = 1 := Nat.eq_one_of_dvd_one hdvd1
  have hr_eq : r = (r.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    rw [hden1]; simp
  have hr_num : (r : ℝ) = (r.num : ℝ) := by exact_mod_cast hr_eq
  exact ⟨r.num, hrb.symm.trans hr_num⟩

/-- If a graph has classical parameters `(D, b, α, β)` with `3 ≤ D`, then `b` is an integer
distinct from `0` and `-1`. -/
theorem HasClassicalParameters.exists_int_b_of_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : ℕ} {b α β : ℝ} (hG : G.HasClassicalParameters D b α β)
    (hD : 3 ≤ D) :
    ∃ z : ℤ, b = z ∧ z ≠ 0 ∧ z ≠ -1 := by
  have hb0 : b ≠ 0 := hG.b_ne_zero_of_two_le (by omega)
  have hb1 : b ≠ -1 := hG.b_ne_neg_one_of_two_le (by omega)
  suffices ∃ z : ℤ, b = z by
    rcases this with ⟨z, rfl⟩
    exact ⟨z, rfl, fun h ↦ hb0 (by simp [h]), fun h ↦ hb1 (by simp [h])⟩
  rcases hG with ⟨k, arr, hDR, hCl⟩
  set S : ℝ := gaussianBinomOne b D
  let B0 : ℤ := arr.bVal 0; let B1 : ℤ := arr.bVal 1
  let B2 : ℤ := arr.bVal 2; let B3 : ℤ := arr.bVal 3
  let C2 : ℤ := arr.cVal 2; let C3 : ℤ := arr.cVal 3
  let A1 : ℤ := arr.aVal k 1; let A2 : ℤ := arr.aVal k 2; let A3 : ℤ := arr.aVal k 3
  have hB0 : (B0 : ℝ) = S * β := by simpa [B0, S] using hCl.bVal_eq (i := 0) (by omega)
  have hB1 : (B1 : ℝ) = (S - 1) * (β - α) := by
    simpa [B1, S, classicalIntersectionB_def] using hCl.bVal_eq (i := 1) (by omega)
  have hB2 : (B2 : ℝ) = (S - 1 - b) * (β - α * (1 + b)) := by
    have h := hCl.bVal_eq (i := 2) (by omega)
    rw [classicalIntersectionB_def, gaussianBinomOne_two] at h
    simpa only [B2, Int.cast_natCast, S, sub_add_eq_sub_sub] using h
  have hB3 : (B3 : ℝ) = (S - 1 - b - b ^ 2) * (β - α * (1 + b + b ^ 2)) := by
    have h := hCl.bVal_eq (i := 3) hD
    rw [classicalIntersectionB_def, gaussianBinomOne_three] at h
    simpa only [B3, Int.cast_natCast, S, sub_add_eq_sub_sub] using h
  have hC2 : (C2 : ℝ) = (1 + b) * (1 + α) := by
    have h := hCl.cVal_eq (i := 2) (by omega) (by omega)
    rw [classicalIntersectionC_def, gaussianBinomOne_two, gaussianBinomOne_one] at h
    simpa [C2] using h
  have hC3 : (C3 : ℝ) = (1 + b + b ^ 2) * (1 + α * (1 + b)) := by
    have h := hCl.cVal_eq (i := 3) (by omega) hD
    rw [classicalIntersectionC_def, gaussianBinomOne_three, gaussianBinomOne_two] at h
    simpa [C3] using h
  have hA1 : (A1 : ℝ) = (B0 : ℝ) - (B1 : ℝ) - 1 := by
    have hs : (arr.bVal 1 : ℝ) + (arr.cVal 1 : ℝ) + (arr.aVal k 1 : ℝ) = (arr.bVal 0 : ℝ) := by
      exact_mod_cast (hDR.bVal_add_cVal_add_aVal 1).trans hDR.bVal_zero.symm
    have hc1 : (arr.cVal 1 : ℝ) = 1 := by exact_mod_cast hDR.cVal_one (by omega)
    simp only [A1, B0, B1, Int.cast_natCast]; linarith
  have hA2 : (A2 : ℝ) = (B0 : ℝ) - (B2 : ℝ) - (C2 : ℝ) := by
    have hs : (arr.bVal 2 : ℝ) + (arr.cVal 2 : ℝ) + (arr.aVal k 2 : ℝ) = (arr.bVal 0 : ℝ) := by
      exact_mod_cast (hDR.bVal_add_cVal_add_aVal 2).trans hDR.bVal_zero.symm
    simp only [A2, B0, B2, C2, Int.cast_natCast]; linarith
  have hA3 : (A3 : ℝ) = (B0 : ℝ) - (B3 : ℝ) - (C3 : ℝ) := by
    have hs : (arr.bVal 3 : ℝ) + (arr.cVal 3 : ℝ) + (arr.aVal k 3 : ℝ) = (arr.bVal 0 : ℝ) := by
      exact_mod_cast (hDR.bVal_add_cVal_add_aVal 3).trans hDR.bVal_zero.symm
    simp only [A3, B0, B3, C3, Int.cast_natCast]; linarith
  have hP2 : b ^ 2 + ((A1 + 2 - C2 : ℤ) : ℝ) * b + ((A1 + 1 - A2 - C2 : ℤ) : ℝ) = 0 := by
    push_cast; rw [hA1, hA2, hB0, hB1, hB2, hC2]; ring
  have hP3 : b ^ 3 - ((C2 - 1 : ℤ) : ℝ) * b ^ 2 - ((C2 - 1 : ℤ) : ℝ) * b -
      ((C2 - C3 : ℤ) : ℝ) = 0 := by
    push_cast; rw [hC2, hC3]; ring
  have hQ3 : b ^ 3 + ((A1 + 2 : ℤ) : ℝ) * b ^ 2 + ((A1 + 2 - C3 : ℤ) : ℝ) * b +
      ((A1 + 1 - A3 - C3 : ℤ) : ℝ) = 0 := by
    push_cast; rw [hA1, hA3, hB0, hB1, hB3, hC3]; ring
  let u₁ : ℤ := A1 ^ 2 - A1 * C2 + 2 * A1 + A2 - C2 + 2
  let w₁ : ℤ := A1 ^ 2 - A1 * A2 - A1 * C2 + 2 * A1 - A2 - 2 * C2 + C3 + 1
  let u₂ : ℤ := C2 ^ 2 - C3 - (A1 + 1) ^ 2
  let w₂ : ℤ := -A1 ^ 2 + A1 * A2 - A1 + A2 * C2 + A2 - A3 + C2 ^ 2 + C2 - 2 * C3
  have hL1 : (u₁ : ℝ) * b = ((-w₁ : ℤ) : ℝ) := by
    suffices (u₁ : ℝ) * b + (w₁ : ℝ) = 0 by push_cast; linarith
    have hP2' := hP2; have hP3' := hP3
    push_cast at hP2' hP3'
    simp only [u₁, w₁]; push_cast
    linear_combination hP3' - (b - (A1 : ℝ) - 1) * hP2'
  have hL2 : (u₂ : ℝ) * b = ((-w₂ : ℤ) : ℝ) := by
    suffices (u₂ : ℝ) * b + (w₂ : ℝ) = 0 by push_cast; linarith
    have hP2' := hP2; have hP3' := hP3; have hQ3' := hQ3
    push_cast at hP2' hP3' hQ3'
    simp only [u₂, w₂]; push_cast
    linear_combination hQ3' - hP3' - ((A1 : ℝ) + (C2 : ℝ) + 1) * hP2'
  by_cases hu1 : u₁ ≠ 0
  · exact exists_int_of_monic_quad_and_rat hu1 hP2 hL1
  · push Not at hu1
    by_cases hu2 : u₂ ≠ 0
    · exact exists_int_of_monic_quad_and_rat hu2 hP2 hL2
    · push Not at hu2
      have hw1 : w₁ = 0 := by
        have h0 : ((-w₁ : ℤ) : ℝ) = 0 := by rw [← hL1, hu1, Int.cast_zero, zero_mul]
        have : -w₁ = 0 := Int.cast_eq_zero.mp h0
        omega
      have hA1_nonneg : 0 ≤ A1 := Nat.cast_nonneg _
      have hA2_nonneg : 0 ≤ A2 := Nat.cast_nonneg _
      have hC2_gt : A1 + 1 < C2 := by
        have hid : (C2 - A1 - 1) * (A1 + 1) = A2 + 1 - u₁ := by simp only [u₁]; ring
        rw [hu1, sub_zero] at hid; nlinarith
      have hprod : (A1 - C2 + 1) * (A1 ^ 2 + 2 * A1 - C2 + 2) = 0 := by
        have hid : (A1 - C2 + 1) * (A1 ^ 2 + 2 * A1 - C2 + 2) = u₂ + w₁ + (A1 + 1) * u₁ := by
          simp only [u₁, w₁, u₂]; ring
        rw [hid, hu1, hu2, hw1]; ring
      have hC2_eq : C2 = A1 ^ 2 + 2 * A1 + 2 := by
        rcases mul_eq_zero.mp hprod with hleft | hright <;> omega
      have hA2_eq : A2 = A1 ^ 3 + 2 * A1 ^ 2 + 2 * A1 := by
        have h : A1 ^ 2 - A1 * C2 + 2 * A1 + A2 - C2 + 2 = 0 := hu1
        rw [hC2_eq] at h; linear_combination h
      have hfac : (b + ((A1 + 1 : ℤ) : ℝ)) * (b - ((A1 ^ 2 + 2 * A1 + 1 : ℤ) : ℝ)) = 0 := by
        have hP2' := hP2
        push_cast at hP2' ⊢
        have hC2R : (C2 : ℝ) = (A1 : ℝ) ^ 2 + 2 * (A1 : ℝ) + 2 := by exact_mod_cast hC2_eq
        have hA2R : (A2 : ℝ) = (A1 : ℝ) ^ 3 + 2 * (A1 : ℝ) ^ 2 + 2 * (A1 : ℝ) := by
          exact_mod_cast hA2_eq
        rw [hC2R, hA2R] at hP2'
        linear_combination hP2'
      rcases mul_eq_zero.mp hfac with hroot1 | hroot2
      · exact ⟨-(A1 + 1), by push_cast at hroot1 ⊢; linarith⟩
      · exact ⟨A1 ^ 2 + 2 * A1 + 1, by push_cast at hroot2 ⊢; linarith⟩

/-- In any graph with classical parameters `(D, b, α, β)` and diameter `3 ≤ D`, the base parameter
satisfies `1 ≤ b ∨ b ≤ -2`. -/
theorem HasClassicalParameters.one_le_or_le_neg_two_of_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : ℕ} {b α β : ℝ} (hG : G.HasClassicalParameters D b α β)
    (hD : 3 ≤ D) :
    1 ≤ b ∨ b ≤ -2 := by
  obtain ⟨z, rfl, hz0, hz1⟩ := hG.exists_int_b_of_three_le hD
  rcases (by omega : 1 ≤ z ∨ z ≤ -2) with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

end IntegralityOfB

/-! ### 4. Tridiagonal Intersection Matrix and Classical Adjacency Spectrum -/

section ClassicalSpectrum

/-- The `i`-th classical adjacency eigenvalue
$\theta_i = b_i / b^i - \begin{bmatrix} i \\ 1 \end{bmatrix}_b$ associated with parameters
`(D, b, α, β)`. -/
noncomputable def classicalAdjEigenvalue (D : ℕ) (b α β : ℝ) (i : ℕ) : ℝ :=
  classicalIntersectionB D b α β i / b ^ i - gaussianBinomOne b i

/-- Definitional expansion of `SimpleGraph.classicalAdjEigenvalue`. -/
theorem classicalAdjEigenvalue_def (D : ℕ) (b α β : ℝ) (i : ℕ) :
    classicalAdjEigenvalue D b α β i =
      classicalIntersectionB D b α β i / b ^ i - gaussianBinomOne b i := by rfl

/-- Division-free form of `SimpleGraph.classicalAdjEigenvalue` for `b ≠ 0` and `i ≤ D`:
$\theta_i = \begin{bmatrix} D - i \\ 1 \end{bmatrix}_b
\bigl(\beta - \alpha \begin{bmatrix} i \\ 1 \end{bmatrix}_b\bigr) -
\begin{bmatrix} i \\ 1 \end{bmatrix}_b$. -/
theorem classicalAdjEigenvalue_eq_sub {b : ℝ} (hb : b ≠ 0) {i D : ℕ} (hi : i ≤ D) (α β : ℝ) :
    classicalAdjEigenvalue D b α β i =
      gaussianBinomOne b (D - i) * (β - α * gaussianBinomOne b i) - gaussianBinomOne b i := by
  rw [classicalAdjEigenvalue_def, classicalIntersectionB_def, gaussianBinomOne_sub hi, mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero i hb)]

/-- The `(D + 1) × (D + 1)` tridiagonal intersection matrix $B$ of `arr : IntersectionArray D` at
valency `k`, with row `m` having $c_m$ at `m - 1`, $a_m$ at `m`, and $b_m$ at `m + 1`. -/
def intersectionTridiag (k D : ℕ) (arr : IntersectionArray D) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun m j ↦
    if j.val + 1 = m.val then (arr.cVal m.val : ℝ)
    else if j.val = m.val then (arr.aVal k m.val : ℝ)
    else if m.val + 1 = j.val then (arr.bVal m.val : ℝ)
    else 0

/-- Definitional expansion of `SimpleGraph.intersectionTridiag`. -/
theorem intersectionTridiag_def (k D : ℕ) (arr : IntersectionArray D) :
    intersectionTridiag k D arr =
      Matrix.of fun m j ↦
        if j.val + 1 = m.val then (arr.cVal m.val : ℝ)
        else if j.val = m.val then (arr.aVal k m.val : ℝ)
        else if m.val + 1 = j.val then (arr.bVal m.val : ℝ)
        else 0 := by rfl

/-- Entrywise evaluation of `SimpleGraph.intersectionTridiag`. -/
@[simp] theorem intersectionTridiag_apply (k D : ℕ) (arr : IntersectionArray D)
    (m j : Fin (D + 1)) :
    intersectionTridiag k D arr m j =
      if j.val + 1 = m.val then (arr.cVal m.val : ℝ)
      else if j.val = m.val then (arr.aVal k m.val : ℝ)
      else if m.val + 1 = j.val then (arr.bVal m.val : ℝ)
      else 0 := by rfl

private lemma fin_sum_ite_eq {N : ℕ} (c : ℕ) (v : ℝ) :
    (∑ j : Fin N, if j.val = c then v else 0) = if c < N then v else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨c, hc⟩]
    · simp
    · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hc

private lemma sum_intersectionTridiag_mul (k D : ℕ) (arr : IntersectionArray D) (f : ℕ → ℝ)
    (m : Fin (D + 1)) :
    (∑ j : Fin (D + 1), intersectionTridiag k D arr m j * f j.val) =
      (arr.cVal m.val : ℝ) * f (m.val - 1) + (arr.aVal k m.val : ℝ) * f m.val +
        (arr.bVal m.val : ℝ) * f (m.val + 1) := by
  have hterm : ∀ j : Fin (D + 1), intersectionTridiag k D arr m j * f j.val =
      (if j.val = m.val - 1 then (arr.cVal m.val : ℝ) * f (m.val - 1) else 0) +
        (if j.val = m.val then (arr.aVal k m.val : ℝ) * f m.val else 0) +
        (if j.val = m.val + 1 then (arr.bVal m.val : ℝ) * f (m.val + 1) else 0) := fun j ↦ by
    rw [intersectionTridiag_apply]
    generalize j.val = a, m.val = c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rcases a with _ | _ | a <;> simp
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      by_cases h1 : a = c'
      · subst h1
        have hn3 : ¬ (a = a + 1 + 1) := by omega
        simp [hn3]
      · by_cases h2 : a = c' + 1
        · subst h2
          simp
        · by_cases h3 : a = c' + 1 + 1
          · subst h3
            simp [h1]
          · have hn2 : ¬ (c' + 1 + 1 = a) := by omega
            simp [h1, h2, h3, hn2]
  simp_rw [hterm, Finset.sum_add_distrib, fin_sum_ite_eq]
  have h1 : m.val - 1 < D + 1 := by omega
  have h2 : m.val < D + 1 := m.isLt
  by_cases hmD : m.val < D
  · have h3 : m.val + 1 < D + 1 := by omega
    simp [h1, h2, h3]
  · have hm_eq : m.val = D := by omega
    simp [hm_eq]

private lemma sum_transpose_intersectionTridiag_mul (k D : ℕ) (arr : IntersectionArray D)
    (f : ℕ → ℝ) (m : Fin (D + 1)) :
    (∑ j : Fin (D + 1), (intersectionTridiag k D arr)ᵀ m j * f j.val) =
      (if m.val = 0 then 0 else (arr.bVal (m.val - 1) : ℝ) * f (m.val - 1)) +
        (arr.aVal k m.val : ℝ) * f m.val +
        (arr.cVal (m.val + 1) : ℝ) * f (m.val + 1) := by
  have hterm : ∀ j : Fin (D + 1), (intersectionTridiag k D arr)ᵀ m j * f j.val =
      (if j.val = m.val - 1 then
          (if m.val = 0 then 0 else (arr.bVal (m.val - 1) : ℝ) * f (m.val - 1)) else 0) +
        (if j.val = m.val then (arr.aVal k m.val : ℝ) * f m.val else 0) +
        (if j.val = m.val + 1 then (arr.cVal (m.val + 1) : ℝ) * f (m.val + 1) else 0) := fun j ↦ by
    rw [Matrix.transpose_apply, intersectionTridiag_apply]
    generalize j.val = a, m.val = c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rcases a with _ | _ | a <;> simp
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hc_ne : c' + 1 ≠ 0 := by omega
      simp only [Nat.add_sub_cancel, hc_ne, ↓reduceIte]
      by_cases h1 : a = c'
      · subst h1
        have hn4 : ¬ (a = a + 1 + 1) := by omega
        have hn5 : ¬ (a + 1 + 1 = a) := by omega
        simp [hn4, hn5]
      · by_cases h2 : a = c' + 1
        · subst h2
          simp
        · by_cases h3 : a = c' + 1 + 1
          · subst h3
            simp [h1]
          · have hn1 : ¬ (c' + 1 + 1 = a) := by omega
            have hn2 : ¬ (c' + 1 = a) := by omega
            simp [h1, h2, h3, hn1, hn2]
  simp_rw [hterm, Finset.sum_add_distrib, fin_sum_ite_eq]
  have h1 : m.val - 1 < D + 1 := by omega
  have h2 : m.val < D + 1 := m.isLt
  by_cases hmD : m.val < D
  · have h3 : m.val + 1 < D + 1 := by omega
    simp [h1, h2, h3]
  · have hm_eq : m.val = D := by omega
    simp [hm_eq]

private lemma distMatrix_one_eq_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.distMatrix 1 = G.adjMatrix ℝ := by
  ext u v
  simp [distMatrix_apply, adjMatrix_apply]

/-- At `m = 0`, multiplying `G.distMatrix 0` by `G.adjMatrix ℝ` gives `G.distMatrix 1`. -/
theorem IsDistanceRegular.distMatrix_zero_mul_adjMatrix {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k D : ℕ} {arr : IntersectionArray D}
    (_hDR : G.IsDistanceRegular k D arr) :
    G.distMatrix 0 * G.adjMatrix ℝ = G.distMatrix 1 := by
  classical
  rw [distMatrix_zero, Matrix.one_mul, distMatrix_one_eq_adjMatrix]

/-- Three-term distance-matrix recurrence for any distance-regular graph and `1 ≤ m`:
$A_m A = b_{m - 1} A_{m - 1} + a_m A_m + c_{m + 1} A_{m + 1}$. -/
theorem IsDistanceRegular.distMatrix_mul_adjMatrix_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular k D arr) {m : ℕ} (hm : 1 ≤ m) :
    G.distMatrix m * G.adjMatrix ℝ =
      (arr.bVal (m - 1) : ℝ) • G.distMatrix (m - 1) +
        (arr.aVal k m : ℝ) • G.distMatrix m +
        (arr.cVal (m + 1) : ℝ) • G.distMatrix (m + 1) := by
  classical
  ext u v
  have hlhs : (G.distMatrix m * G.adjMatrix ℝ) u v = (G.neighborSphereCount u v m : ℝ) := by
    rw [← distMatrix_one_eq_adjMatrix]
    have htr := congrArg (fun M : Matrix V V ℝ ↦ M v u)
      (Matrix.transpose_mul (G.distMatrix m) (G.distMatrix 1))
    simp only [Matrix.transpose_apply, distMatrix_transpose] at htr
    rw [htr, distMatrix_one_mul_apply]
  rw [hlhs]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set d := G.dist u v
  have hed : G.edist u v = (d : ℕ∞) := (hDR.connected u v).coe_dist_eq_edist.symm
  by_cases hd1 : d = m - 1
  · have h1 : G.edist u v = ((m - 1 : ℕ) : ℕ∞) := by rw [hed, hd1]
    have h2 : G.edist u v ≠ (m : ℕ∞) := by rw [hed]; intro h; have := Nat.cast_injective h; omega
    have h3 : G.edist u v ≠ ((m + 1 : ℕ) : ℕ∞) := by
      rw [hed]; intro h; have := Nat.cast_injective h; omega
    rw [distMatrix_apply_of_edist_eq h1, distMatrix_apply_of_edist_ne h2,
      distMatrix_apply_of_edist_ne h3]
    have hb := hDR.bVal_spec (l := m - 1) hd1
    rw [Nat.sub_add_cancel hm] at hb; rw [hb]; ring
  · by_cases hd2 : d = m
    · have h1 : G.edist u v ≠ ((m - 1 : ℕ) : ℕ∞) := by
        rw [hed]; intro h; exact hd1 (Nat.cast_injective h)
      have h2 : G.edist u v = (m : ℕ∞) := by rw [hed, hd2]
      have h3 : G.edist u v ≠ ((m + 1 : ℕ) : ℕ∞) := by
        rw [hed]; intro h; have := Nat.cast_injective h; omega
      rw [distMatrix_apply_of_edist_ne h1, distMatrix_apply_of_edist_eq h2,
        distMatrix_apply_of_edist_ne h3, hDR.aVal_spec hd2]; ring
    · by_cases hd3 : d = m + 1
      · have h1 : G.edist u v ≠ ((m - 1 : ℕ) : ℕ∞) := by
          rw [hed]; intro h; exact hd1 (Nat.cast_injective h)
        have h2 : G.edist u v ≠ (m : ℕ∞) := by
          rw [hed]; intro h; exact hd2 (Nat.cast_injective h)
        have h3 : G.edist u v = ((m + 1 : ℕ) : ℕ∞) := by rw [hed, hd3]
        rw [distMatrix_apply_of_edist_ne h1, distMatrix_apply_of_edist_ne h2,
          distMatrix_apply_of_edist_eq h3]
        have hc := hDR.cVal_spec (l := m + 1) (by omega) hd3
        simp only [Nat.add_sub_cancel] at hc; rw [hc]; ring
      · have h1 : G.edist u v ≠ ((m - 1 : ℕ) : ℕ∞) := by
          rw [hed]; intro h; exact hd1 (Nat.cast_injective h)
        have h2 : G.edist u v ≠ (m : ℕ∞) := by
          rw [hed]; intro h; exact hd2 (Nat.cast_injective h)
        have h3 : G.edist u v ≠ ((m + 1 : ℕ) : ℕ∞) := by
          rw [hed]; intro h; exact hd3 (Nat.cast_injective h)
        rw [distMatrix_apply_of_edist_ne h1, distMatrix_apply_of_edist_ne h2,
          distMatrix_apply_of_edist_ne h3]
        suffices G.neighborSphereCount u v m = 0 by rw [this]; ring
        rw [neighborSphereCount_def, Set.ncard_eq_zero]
        ext w
        simp only [Set.mem_inter_iff, mem_neighborSet, hDR.connected.mem_distSphere_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj hdw
        have htri1 : G.dist u w ≤ G.dist u v + G.dist v w := hDR.connected.dist_triangle
        have htri2 : G.dist u v ≤ G.dist u w + G.dist w v := hDR.connected.dist_triangle
        have hvw : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj
        have hwv : G.dist w v = 1 := dist_eq_one_iff_adj.mpr hadj.symm
        omega

/-- Every eigenvalue of `G.adjMatrix ℝ` (witnessed by a nonzero eigenvector `v`) is a root of the
characteristic polynomial of `intersectionTridiag k D arr`. -/
theorem IsDistanceRegular.eval_charpoly_intersectionTridiag_of_mulVec {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular k D arr) {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ v = μ • v) :
    ((intersectionTridiag k D arr).charpoly).eval μ = 0 := by
  classical
  have hex : ∃ u₀ : V, v u₀ ≠ 0 := by by_contra! hall; exact hv (funext hall)
  obtain ⟨u₀, hu₀⟩ := hex
  let f : ℕ → ℝ := fun n ↦ (G.distMatrix n *ᵥ v) u₀
  let y : Fin (D + 1) → ℝ := fun m ↦ f m.val
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h0 := congrFun hy0 ⟨0, Nat.zero_lt_succ D⟩
    simp only [y, f, distMatrix_zero, Matrix.one_mulVec, Pi.zero_apply] at h0
    exact hu₀ h0
  have hTeig : (intersectionTridiag k D arr)ᵀ *ᵥ y = μ • y := by
    funext m
    have hlhs : ((intersectionTridiag k D arr)ᵀ *ᵥ y) m =
        ∑ j : Fin (D + 1), (intersectionTridiag k D arr)ᵀ m j * f j.val := by
      simp [Matrix.mulVec, dotProduct, y]
    have hrhs : (μ • y) m = ((G.distMatrix m.val * G.adjMatrix ℝ) *ᵥ v) u₀ := by
      rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [hlhs, sum_transpose_intersectionTridiag_mul, hrhs]
    rcases Nat.eq_zero_or_pos m.val with hm0 | hmpos
    · simp only [hm0, ↓reduceIte, zero_add]
      rw [(_root_.SimpleGraph.IsDistanceRegular.distMatrix_zero_mul_adjMatrix hDR)]
      have ha0 : arr.aVal k 0 = 0 := by
        rw [IntersectionArray.aVal_def, hDR.bVal_zero, IntersectionArray.cVal_zero,
          Nat.sub_self, Nat.zero_sub]
      rw [ha0, Nat.cast_zero, zero_mul, zero_add]
      rcases Nat.eq_zero_or_pos D with rfl | hDpos
      · have hbot : G.distMatrix 1 = (0 : Matrix V V ℝ) := by
          ext a b; refine distMatrix_apply_of_edist_ne fun h ↦ ?_
          have hle : G.edist a b ≤ (0 : ℕ) := hDR.ediam_eq ▸ edist_le_ediam
          rw [h] at hle; exact absurd hle (by decide)
        simp [f, hbot]
      · rw [hDR.cVal_one hDpos, Nat.cast_one, one_mul]
    · have hm_ne : m.val ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr
        (fun h
        ↦ absurd h hm_ne), (_root_.SimpleGraph.IsDistanceRegular.distMatrix_mul_adjMatrix_of_pos
        hDR) hmpos]
      simp [f, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [← Matrix.charpoly_transpose, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, ?_⟩
  have hsc : (Matrix.scalar (Fin (D + 1)) μ) *ᵥ y = μ • y := by
    have heq : (Matrix.scalar (Fin (D + 1)) μ : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) = μ • 1 := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [heq, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, hsc, hTeig, sub_self]

/-- Every distinct real eigenvalue of `G.adjMatrix ℝ` is a root of the characteristic polynomial
of `intersectionTridiag k D arr`. -/
theorem IsDistanceRegular.subset_roots_charpoly_intersectionTridiag {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k D : ℕ}
    {arr : IntersectionArray D} (hDR : G.IsDistanceRegular k D arr) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset ⊆
      ((intersectionTridiag k D arr).charpoly).roots.toFinset := by
  intro μ hμ
  have hproj_ne : G.spectralProj μ ≠ 0 := fun h0 ↦ (G.spectralProj_eq_zero_iff μ).mp h0 hμ
  have hex : ∃ u₀ : V, G.spectralProj μ *ᵥ Pi.single u₀ 1 ≠ 0 := by
    by_contra! hall; apply hproj_ne; ext u w
    simpa [Matrix.mulVec_single_one] using congrFun (hall w) u
  obtain ⟨u₀, hu₀⟩ := hex
  have heval := (_root_.SimpleGraph.IsDistanceRegular.eval_charpoly_intersectionTridiag_of_mulVec
    hDR) hu₀
    (G.spectralProj_mulVec_eq_smul μ (Pi.single u₀ 1))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
  exact heval

/-- A distance-regular graph of diameter `D` has at least `D + 1` distinct real adjacency
eigenvalues. -/
theorem IsDistanceRegular.le_card_adjSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular k D arr) :
    D + 1 ≤ ((G.adjMatrix ℝ).charpoly).roots.toFinset.card := by
  by_contra! hlt
  have hle : ((G.adjMatrix ℝ).charpoly).roots.toFinset.card ≤ D := by omega
  let S := ((G.adjMatrix ℝ).charpoly).roots.toFinset
  let P : ℝ[X] := ∏ θ ∈ S, (Polynomial.X - Polynomial.C θ)
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun θ _ ↦ Polynomial.monic_X_sub_C θ
  have hdeg : P.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun θ _ ↦ Polynomial.monic_X_sub_C θ]; simp
  have haeval : Polynomial.aeval (G.adjMatrix ℝ) P = 0 := by
    rw [G.aeval_eq_sum_eval_smul_spectralProj]
    refine Finset.sum_eq_zero fun θ hθ ↦ ?_
    have hev : P.eval θ = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hθ (by simp)
    rw [hev, zero_smul]
  set m := P.natDegree
  have hm_le : m ≤ D := hdeg ▸ hle
  obtain ⟨u, v, huv⟩ :=
    hDR.connected.exists_dist_eq_of_le_diam (l := m) (by rw [hDR.diam_eq]; exact hm_le)
  have hzero : (Polynomial.aeval (G.adjMatrix ℝ) P) u v = 0 := by rw [haeval]; rfl
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at hzero
  have hsum_apply : ∀ (n : ℕ) (f : ℕ → Matrix V V ℝ),
      (∑ j ∈ Finset.range n, f j) u v = ∑ j ∈ Finset.range n, f j u v := fun n f ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Matrix.add_apply, ih, Finset.sum_range_succ]
  rw [Matrix.add_apply, hsum_apply] at hzero
  have hlow : ∑ j ∈ Finset.range m, (P.coeff j • (G.adjMatrix ℝ) ^ j) u v = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Matrix.smul_apply, smul_eq_mul, G.adjMatrix_pow_apply_eq_card_walk]
    have hempty : IsEmpty { p : G.Walk u v | p.length = j } :=
      ⟨fun ⟨p, hp⟩ ↦ by
        have hlen : p.length = j := hp
        have hdist : G.dist u v ≤ p.length := G.dist_le p
        omega⟩
    simp
  obtain ⟨p₀, hp₀⟩ := hDR.connected.exists_walk_length_eq_dist u v
  have hcard_pos : 0 < Fintype.card { p : G.Walk u v | p.length = m } :=
    Fintype.card_pos_iff.mpr ⟨⟨p₀, hp₀.trans huv⟩⟩
  have htop : 1 ≤ (P.coeff m • (G.adjMatrix ℝ) ^ m) u v := by
    rw [hmonic.coeff_natDegree, one_smul, G.adjMatrix_pow_apply_eq_card_walk]
    exact_mod_cast hcard_pos
  linarith

/-- Any distance-regular graph of diameter `D` has `D + 1` distinct real adjacency eigenvalues. -/
theorem IsDistanceRegular.card_adjSpectrum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k D : ℕ} {arr : IntersectionArray D}
    (hDR : G.IsDistanceRegular k D arr) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset.card = D + 1 := by
  refine le_antisymm ?_ (_root_.SimpleGraph.IsDistanceRegular.le_card_adjSpectrum hDR)
  calc
    ((G.adjMatrix ℝ).charpoly).roots.toFinset.card
        ≤ ((intersectionTridiag k D arr).charpoly).roots.toFinset.card :=
          Finset.card_le_card
            (_root_.SimpleGraph.IsDistanceRegular.subset_roots_charpoly_intersectionTridiag hDR)
    _ ≤ Multiset.card ((intersectionTridiag k D arr).charpoly).roots :=
          Multiset.toFinset_card_le _
    _ ≤ ((intersectionTridiag k D arr).charpoly).natDegree := Polynomial.card_roots' _
    _ = D + 1 := by simp [Matrix.charpoly_natDegree_eq_dim]

/-- In any distance-regular graph, the set of distinct real adjacency eigenvalues coincides with
the root set of `(intersectionTridiag k D arr).charpoly`. -/
theorem IsDistanceRegular.adjSpectrum_eq_roots_intersectionTridiag {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k D : ℕ}
    {arr : IntersectionArray D} (hDR : G.IsDistanceRegular k D arr) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset =
      ((intersectionTridiag k D arr).charpoly).roots.toFinset := by
  refine
    Finset.eq_of_subset_of_card_le
    (_root_.SimpleGraph.IsDistanceRegular.subset_roots_charpoly_intersectionTridiag hDR) ?_
  rw [(_root_.SimpleGraph.IsDistanceRegular.card_adjSpectrum_eq hDR)]
  calc
    ((intersectionTridiag k D arr).charpoly).roots.toFinset.card
        ≤ Multiset.card ((intersectionTridiag k D arr).charpoly).roots :=
          Multiset.toFinset_card_le _
    _ ≤ ((intersectionTridiag k D arr).charpoly).natDegree := Polynomial.card_roots' _
    _ = D + 1 := by simp [Matrix.charpoly_natDegree_eq_dim]

private noncomputable def classicalBasisW (b : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => (b⁻¹) ^ (r + 1) * classicalBasisW b m (r + 1) + classicalBasisW b m r

private lemma classicalBasisW_zero_right (b : ℝ) (m : ℕ) : classicalBasisW b m 0 = 1 := by
  cases m <;> rfl

private lemma classicalBasisW_zero_left_succ (b : ℝ) (r : ℕ) :
    classicalBasisW b 0 (r + 1) = 0 := rfl

private lemma classicalBasisW_succ_succ (b : ℝ) (m r : ℕ) :
    classicalBasisW b (m + 1) (r + 1) =
      (b⁻¹) ^ (r + 1) * classicalBasisW b m (r + 1) + classicalBasisW b m r := rfl

private lemma classicalBasisW_eq_zero_of_lt (b : ℝ) :
    ∀ {m r : ℕ}, m < r → classicalBasisW b m r = 0
  | 0, _ + 1, _ => rfl
  | m + 1, r + 1, h => by
    rw [classicalBasisW_succ_succ, classicalBasisW_eq_zero_of_lt b (by omega),
      classicalBasisW_eq_zero_of_lt b (Nat.lt_of_succ_lt_succ h), mul_zero, add_zero]

private lemma classicalBasisW_self (b : ℝ) : ∀ m : ℕ, classicalBasisW b m m = 1
  | 0 => rfl
  | m + 1 => by
    rw [classicalBasisW_succ_succ, classicalBasisW_eq_zero_of_lt b (Nat.lt_succ_self m),
      classicalBasisW_self b m, mul_zero, zero_add]

private lemma classicalBasisW_row_shift {b : ℝ} (hb : b ≠ 0) :
    ∀ (m r : ℕ),
      gaussianBinomOne b (m + 1) * classicalBasisW b m r =
        (gaussianBinomOne b (m + 1) - gaussianBinomOne b r) * classicalBasisW b (m + 1) r
  | 0, 0 => by simp [classicalBasisW_zero_right]
  | 0, 1 => by simp [classicalBasisW_zero_left_succ]
  | 0, s + 2 => by
    rw [classicalBasisW_zero_left_succ, classicalBasisW_eq_zero_of_lt b (by omega : 1 < s + 2),
      mul_zero, mul_zero]
  | m + 1, 0 => by simp [classicalBasisW_zero_right]
  | m + 1, s + 1 => by
    have ih_s := classicalBasisW_row_shift hb m s
    have ih_s1 := classicalBasisW_row_shift hb m (s + 1)
    apply mul_left_cancel₀ (pow_ne_zero (s + 1) hb)
    have hinv : b ^ (s + 1) * (b⁻¹) ^ (s + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
    have hdef1 : b ^ (s + 1) * classicalBasisW b (m + 1) (s + 1) =
        classicalBasisW b m (s + 1) + b ^ (s + 1) * classicalBasisW b m s := by
      rw [classicalBasisW_succ_succ, mul_add, ← mul_assoc, hinv, one_mul]
    have hdef2 : b ^ (s + 1) * classicalBasisW b (m + 2) (s + 1) =
        classicalBasisW b (m + 1) (s + 1) + b ^ (s + 1) * classicalBasisW b (m + 1) s := by
      rw [classicalBasisW_succ_succ, mul_add, ← mul_assoc, hinv, one_mul]
    have hGm2 := gaussianBinomOne_succ' b (m + 1)
    have hGs1 := gaussianBinomOne_succ' b s
    have hpow_s := gaussianBinomOne_mul_sub_one b s
    have hbs1 : b ^ (s + 1) = b * b ^ s := pow_succ' b s
    rw [hGm2, hGs1, ← mul_assoc]
    rw [hGs1] at ih_s1
    rw [hbs1] at hdef1 hdef2 ⊢
    linear_combination
      -(1 + b * gaussianBinomOne b (m + 1) - (1 + b * gaussianBinomOne b s)) * hdef2
      + b * gaussianBinomOne b (m + 1) * hdef1
      + b ^ 2 * b ^ s * ih_s
      + b * ih_s1
      - b * classicalBasisW b (m + 1) (s + 1) * hpow_s

private lemma classicalBasisW_col_shift {b : ℝ} (hb : b ≠ 0) :
    ∀ (m s : ℕ),
      (gaussianBinomOne b m - gaussianBinomOne b s) * classicalBasisW b m s =
        b ^ m * (b⁻¹) ^ (s + 1) * gaussianBinomOne b (s + 1) * classicalBasisW b m (s + 1)
  | 0, s => by
    rw [classicalBasisW_zero_left_succ, mul_zero, gaussianBinomOne_zero]
    rcases s with _ | s <;> simp [classicalBasisW_zero_left_succ]
  | m + 1, 0 => by
    have ih0 := classicalBasisW_col_shift hb m 0
    simp only [zero_add, gaussianBinomOne_zero, sub_zero, classicalBasisW_zero_right, mul_one,
      pow_one, gaussianBinomOne_one] at ih0 ⊢
    rw [classicalBasisW_succ_succ, classicalBasisW_zero_right, pow_succ', pow_one,
      gaussianBinomOne_succ']
    have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
    have hpow_m := gaussianBinomOne_mul_sub_one b m
    linear_combination
      ih0 + hpow_m - (classicalBasisW b m 1 * b⁻¹ * b ^ m + b ^ m) * hinv
  | m + 1, t + 1 => by
    have ih_t := classicalBasisW_col_shift hb m t
    have ih_t1 := classicalBasisW_col_shift hb m (t + 1)
    have hGm1 := gaussianBinomOne_succ' b m
    have hGt1 := gaussianBinomOne_succ' b t
    have hGt2 := gaussianBinomOne_succ' b (t + 1)
    have hpow_m := gaussianBinomOne_mul_sub_one b m
    have hinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
    rw [hGt2, hGt1, pow_succ' b⁻¹ (t + 1)] at ih_t1
    rw [hGt1] at ih_t
    rw [classicalBasisW_succ_succ, classicalBasisW_succ_succ, hGm1, hGt2, hGt1, pow_succ' b m,
      pow_succ' b⁻¹ (t + 1)]
    set bt1 := (b⁻¹) ^ (t + 1)
    set Gm := gaussianBinomOne b m
    set Gt := gaussianBinomOne b t
    linear_combination
      b * ih_t
      + b * b⁻¹ * bt1 * ih_t1
      + b * b⁻¹ * bt1 * classicalBasisW b m (t + 1) * hpow_m
      - classicalBasisW b m (t + 1) * b * bt1 * (Gm + Gt * b * b ^ m - Gt + b ^ m) * hinv

private noncomputable def classicalUpperBidiag (D : ℕ) (b α β : ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then classicalAdjEigenvalue D b α β j.val
    else if i.val + 1 = j.val then classicalIntersectionB D b α β i.val
    else 0

private lemma classicalUpperBidiag_isUpperTriangular (D : ℕ) (b α β : ℝ) :
    (classicalUpperBidiag D b α β).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  have hsucc : ¬ (i.val + 1 = j.val) := by have : j.val < i.val := hij; omega
  simp [classicalUpperBidiag, hne, hsucc]

private noncomputable def classicalLowerMatrix (D : ℕ) (b : ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun m r ↦ classicalBasisW b m.val r.val

private lemma classicalLowerMatrix_isUnit (D : ℕ) (b : ℝ) :
    IsUnit (classicalLowerMatrix D b) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hlow : (classicalLowerMatrix D b).IsLowerTriangular := fun m r hmr ↦
    classicalBasisW_eq_zero_of_lt b hmr
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  have h1 : ∏ i : Fin (D + 1), classicalLowerMatrix D b i i = 1 :=
    Finset.prod_eq_one fun i _ ↦ classicalBasisW_self b i.val
  rw [h1]; exact isUnit_one

private lemma sum_mul_classicalUpperBidiag (D : ℕ) (b α β : ℝ) (f : ℕ → ℝ) (r : Fin (D + 1)) :
    (∑ j : Fin (D + 1), f j.val * classicalUpperBidiag D b α β j r) =
      (if r.val = 0 then 0 else f (r.val - 1) * classicalIntersectionB D b α β (r.val - 1)) +
        f r.val * classicalAdjEigenvalue D b α β r.val := by
  have hterm : ∀ j : Fin (D + 1), f j.val * classicalUpperBidiag D b α β j r =
      (if j.val = r.val - 1 then
          (if r.val = 0 then 0 else f (r.val - 1) * classicalIntersectionB D b α β (r.val - 1))
        else 0) +
        (if j.val = r.val then f r.val * classicalAdjEigenvalue D b α β r.val else 0) := fun j ↦ by
    simp only [classicalUpperBidiag, Matrix.of_apply, Fin.ext_iff]
    generalize j.val = a, r.val = c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rcases a with _ | a <;> simp
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hc_ne : c' + 1 ≠ 0 := by omega
      simp only [Nat.add_sub_cancel, hc_ne, ↓reduceIte]
      by_cases h1 : a = c'
      · subst h1
        simp
      · by_cases h2 : a = c' + 1
        · subst h2
          simp
        · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, fin_sum_ite_eq]
  have h1 : r.val - 1 < D + 1 := by omega
  simp [h1, r.isLt]

private lemma intersectionTridiag_mul_classicalLowerMatrix {D k : ℕ} {b α β : ℝ}
    {arr : IntersectionArray D} (hb : b ≠ 0) (hb0 : arr.bVal 0 = k)
    (hsum_all : ∀ l, arr.bVal l + arr.cVal l + arr.aVal k l = k)
    (hCl : IsClassicalParameterArray D b α β arr) :
    intersectionTridiag k D arr * classicalLowerMatrix D b =
      classicalLowerMatrix D b * classicalUpperBidiag D b α β := by
  ext m r
  have hm_le : m.val ≤ D := Nat.le_of_lt_succ m.isLt
  have hB0 : (k : ℝ) = gaussianBinomOne b D * β := by
    rw [← hb0, hCl.bVal_eq (Nat.zero_le D), classicalIntersectionB_zero]
  have hBm : (arr.bVal m.val : ℝ) = classicalIntersectionB D b α β m.val := hCl.bVal_eq hm_le
  have hCm : (arr.cVal m.val : ℝ) = classicalIntersectionC b α m.val := by
    rcases Nat.eq_zero_or_pos m.val with hm0 | hmpos
    · rw [hm0, arr.cVal_zero, Nat.cast_zero, classicalIntersectionC_zero]
    · exact hCl.cVal_eq hmpos hm_le
  have hAm : (arr.aVal k m.val : ℝ) =
      gaussianBinomOne b D * β - classicalIntersectionB D b α β m.val -
        classicalIntersectionC b α m.val := by
    have hs : (arr.bVal m.val : ℝ) + (arr.cVal m.val : ℝ) + (arr.aVal k m.val : ℝ) = (k : ℝ) := by
      exact_mod_cast hsum_all m.val
    linarith
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [classicalLowerMatrix, Matrix.of_apply]
  rw [sum_intersectionTridiag_mul k D arr (fun n ↦ classicalBasisW b n r.val) m,
    sum_mul_classicalUpperBidiag D b α β (fun n ↦ classicalBasisW b m.val n) r, hCm, hAm, hBm]
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · simp only [hr0, ↓reduceIte, zero_add]
    rw [classicalBasisW_zero_right, classicalBasisW_zero_right, classicalBasisW_zero_right,
      classicalAdjEigenvalue_def, classicalIntersectionB_zero, pow_zero, div_one,
      gaussianBinomOne_zero, sub_zero]
    ring
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, r.val = s + 1 := ⟨r.val - 1, by omega⟩
    have hr_ne : s + 1 ≠ 0 := by omega
    rw [hs, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_ne), Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m.val with hm0 | hmpos
    · rw [hm0]
      rcases s with _ | s' <;>
        simp [classicalBasisW_zero_left_succ, classicalBasisW_succ_succ,
          classicalBasisW_zero_right]
    · obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m.val = m' + 1 := ⟨m.val - 1, by omega⟩
      rw [hm', Nat.add_sub_cancel, classicalBasisW_succ_succ b (m' + 1) s]
      have hrow := classicalBasisW_row_shift hb m' (s + 1)
      have hcol := classicalBasisW_col_shift hb (m' + 1) s
      have hpow_m1 := gaussianBinomOne_mul_sub_one b (m' + 1)
      have hpow_s1 := gaussianBinomOne_mul_sub_one b (s + 1)
      have hinv_s1 : b ^ (s + 1) * (b⁻¹) ^ (s + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
      have heig : classicalAdjEigenvalue D b α β (s + 1) =
          classicalIntersectionB D b α β (s + 1) * (b⁻¹) ^ (s + 1) -
            gaussianBinomOne b (s + 1) := by
        rw [classicalAdjEigenvalue_def, div_eq_mul_inv, inv_pow]
      have hGm1 := gaussianBinomOne_succ' b m'
      have hGs1 := gaussianBinomOne_succ' b s
      rw [heig, classicalIntersectionC_def, Nat.add_sub_cancel]
      simp only [classicalIntersectionB_def]
      rw [hGm1] at hrow hcol hpow_m1 ⊢
      rw [hGs1] at hrow hcol hpow_s1 ⊢
      set Gmp := gaussianBinomOne b m'
      set Gs := gaussianBinomOne b s
      set GD := gaussianBinomOne b D
      set binv := (b⁻¹) ^ (s + 1)
      let qB : ℝ := α * (1 + b * Gmp + Gs - GD) - β
      let qF : ℝ := -GD * Gmp * α * b - GD * α + Gmp ^ 2 * α * b ^ 2 + Gmp * Gs * α * b +
        2 * Gmp * α * b + Gmp * α - Gmp * b * β + α - β
      linear_combination
        (1 + α * Gmp) * hrow
        + qB * hcol
        - qB * (1 + b * Gs) * binv * classicalBasisW b (m' + 1) (s + 1) * hpow_m1
        + qF * classicalBasisW b (m' + 1) (s + 1) * (binv * hpow_s1 + hinv_s1)

/-- For a graph with classical parameters `(D, b, α, β)` and `b ≠ 0`, the `D + 1` distinct real
adjacency eigenvalues are precisely `classicalAdjEigenvalue D b α β i.val` for `i : Fin (D + 1)`,
and the index map `i ↦ classicalAdjEigenvalue D b α β i.val` is injective. -/
theorem HasClassicalParameters.adjSpectrum_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {b α β : ℝ}
    (hG : G.HasClassicalParameters D b α β) (hb : b ≠ 0) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset =
        Finset.univ.image (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val) ∧
      Function.Injective (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val) := by
  rcases hG with ⟨k, arr, hDR, hCl⟩
  obtain ⟨W, hW⟩ := classicalLowerMatrix_isUnit D b
  let Wmat : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := W
  let Winv : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := ↑(W⁻¹)
  have hWW : Wmat * Winv = 1 := Units.mul_inv W
  have hWinvW : Winv * Wmat = 1 := Units.inv_mul W
  have hsim := intersectionTridiag_mul_classicalLowerMatrix hb hDR.bVal_zero
    hDR.bVal_add_cVal_add_aVal hCl
  change intersectionTridiag k D arr * classicalLowerMatrix D b = _ at hsim
  rw [← hW] at hsim
  have hT_eq : intersectionTridiag k D arr = Wmat * (classicalUpperBidiag D b α β * Winv) := by
    calc
      intersectionTridiag k D arr
          = (intersectionTridiag k D arr * Wmat) * Winv := by
              rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
      _ = (Wmat * classicalUpperBidiag D b α β) * Winv := by rw [hsim]
      _ = Wmat * (classicalUpperBidiag D b α β * Winv) := by rw [Matrix.mul_assoc]
  have hchar : (intersectionTridiag k D arr).charpoly =
      ∏ i : Fin (D + 1),
        (Polynomial.X - Polynomial.C (classicalAdjEigenvalue D b α β i.val)) := by
    rw [hT_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hWinvW, Matrix.mul_one,
      Matrix.charpoly_of_isUpperTriangular _ (classicalUpperBidiag_isUpperTriangular D b α β)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [classicalUpperBidiag]
  have hspec : ((G.adjMatrix ℝ).charpoly).roots.toFinset =
      Finset.univ.image (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val) := by
    rw [(_root_.SimpleGraph.IsDistanceRegular.adjSpectrum_eq_roots_intersectionTridiag hDR), hchar]
    ext θ
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    have hmonic : (∏ i : Fin (D + 1),
        (Polynomial.X - Polynomial.C (classicalAdjEigenvalue D b α β i.val))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, by linarith⟩
  refine ⟨hspec, ?_⟩
  have hcard : (Finset.univ.image
      (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val)).card =
      (Finset.univ : Finset (Fin (D + 1))).card := by
    rw [← hspec, (_root_.SimpleGraph.IsDistanceRegular.card_adjSpectrum_eq hDR), Finset.card_univ,
      Fintype.card_fin]
  have hinjOn := Finset.card_image_iff.mp hcard
  exact fun i j hij ↦ hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- Convenience specialization of `HasClassicalParameters.adjSpectrum_eq_image` for `2 ≤ D`,
supplying `b ≠ 0` automatically via `HasClassicalParameters.b_ne_zero_of_two_le`. -/
theorem HasClassicalParameters.adjSpectrum_eq_image_of_two_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {b α β : ℝ}
    (hG : G.HasClassicalParameters D b α β) (hD : 2 ≤ D) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset =
        Finset.univ.image (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val) ∧
      Function.Injective (fun i : Fin (D + 1) ↦ classicalAdjEigenvalue D b α β i.val) :=
  hG.adjSpectrum_eq_image (hG.b_ne_zero_of_two_le hD)

end ClassicalSpectrum

/-! ### 5. Concrete Finite `[Nontrivial]` Witnesses ($Q_3$ and $C_6$) -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the $3$-cube `cubeThreeGraph` has classical parameters
`(3, 1, 0, 1)`. -/
theorem hasClassicalParameters_cubeThreeGraph :
    cubeThreeGraph.HasClassicalParameters 3 1 0 1 := by
  have hb0 : cubeThreeArray.b 0 = 3 := rfl
  have hb1 : cubeThreeArray.b 1 = 2 := rfl
  have hb2 : cubeThreeArray.b 2 = 1 := rfl
  have hc0 : cubeThreeArray.c 0 = 1 := rfl
  have hc1 : cubeThreeArray.c 1 = 2 := rfl
  have hc2 : cubeThreeArray.c 2 = 3 := rfl
  refine ⟨3, cubeThreeArray, isDistanceRegular_cubeThreeGraph, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      norm_num [hb0, hb1, hb2, classicalIntersectionB, gaussianBinomOne_two,
        gaussianBinomOne_three]
  · intro i
    fin_cases i <;>
      norm_num [hc0, hc1, hc2, classicalIntersectionC, gaussianBinomOne_two,
        gaussianBinomOne_three]

/-- Negative `[Nontrivial]` witness: the $6$-cycle `cycleGraph 6` (although distance-regular of
diameter `3`) does not admit classical parameters `(3, b, α, β)` for any real `b, α, β`. -/
theorem not_hasClassicalParameters_cycleGraph_six (b α β : ℝ) :
    ¬ (cycleGraph 6).HasClassicalParameters 3 b α β := by
  intro hG
  obtain ⟨z, rfl, hz0, hz1⟩ := hG.exists_int_b_of_three_le le_rfl
  rcases hG with ⟨k, arr, hDR, hCl⟩
  obtain rfl : k = 2 := by
    have hreg := hDR.regular (0 : Fin 6)
    rw [ncard_neighborSet, cycleGraph_degree_three_le (n := 3)] at hreg
    exact hreg.symm
  have hS_ge : (3 : ℝ) ≤ gaussianBinomOne (z : ℝ) 3 := by
    rw [gaussianBinomOne_three]
    have hz_cases : 1 ≤ z ∨ z ≤ -2 := by omega
    have : 3 ≤ 1 + z + z ^ 2 := by rcases hz_cases with h | h <;> nlinarith
    exact_mod_cast this
  have hb0 : (2 : ℝ) = gaussianBinomOne (z : ℝ) 3 * β := by
    have h0 := hCl.bVal_eq (i := 0) (by omega)
    rw [hDR.bVal_zero, classicalIntersectionB_zero] at h0
    simpa using h0
  let m : ℤ := (arr.cVal 2 : ℤ) - 1 - z
  have hm_eq : ((m : ℤ) : ℝ) = (1 + (z : ℝ)) * α := by
    have hc2 := hCl.cVal_eq (i := 2) (by omega) (by omega)
    rw [classicalIntersectionC_def, gaussianBinomOne_two, gaussianBinomOne_one] at hc2
    simp only [m, Int.cast_sub, Int.cast_natCast, Int.cast_one]; linarith
  have hc3_pos : (0 : ℝ) < (arr.cVal 3 : ℝ) :=
    Nat.cast_pos.mpr ((_root_.SimpleGraph.IsDistanceRegular.cVal_pos (l := 3) hDR)
      (by omega) le_rfl)
  have hc3_eq : (arr.cVal 3 : ℝ) = gaussianBinomOne (z : ℝ) 3 * (1 + (m : ℝ)) := by
    have hc3 := hCl.cVal_eq (i := 3) (by omega) le_rfl
    rw [classicalIntersectionC_def, gaussianBinomOne_two] at hc3
    rw [hc3, hm_eq]; ring
  have hm_nonneg : 0 ≤ m := by
    have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) := by nlinarith
    have : (0 : ℤ) < 1 + m := by exact_mod_cast h1m_pos
    omega
  have ha3_eq : (arr.aVal 2 3 : ℝ) = gaussianBinomOne (z : ℝ) 3 * (β - 1 - (m : ℝ)) := by
    have hsum : (arr.bVal 3 : ℝ) + (arr.cVal 3 : ℝ) + (arr.aVal 2 3 : ℝ) = (2 : ℝ) := by
      exact_mod_cast hDR.bVal_add_cVal_add_aVal 3
    rw [arr.bVal_self, Nat.cast_zero, zero_add, hc3_eq, hb0] at hsum; linarith
  have ha3_nonneg : (0 : ℝ) ≤ (arr.aVal 2 3 : ℝ) := Nat.cast_nonneg _
  have hm_real : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_nonneg
  have hdiff_nonneg : 0 ≤ β - 1 - (m : ℝ) := by nlinarith
  nlinarith

end Witnesses

end SimpleGraph
