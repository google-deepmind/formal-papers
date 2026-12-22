module

public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.Basic

import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Lu–Darmofal Fifth-Degree Simplex Cubature Rule for Isotropic Gaussian Measures

This module formalizes the unit regular simplex embedding in $\mathbb{R}^n$ and the
$(n^2 + 3n + 3)$-point fifth-degree minimal-type Gaussian cubature rule of Lu and Darmofal
(2004, Section 4.1):

1. **Unit regular simplex vertices**: `PaperLib.Quadrature.regularSimplexVertex`, its coordinate
   evaluation `PaperLib.Quadrature.regularSimplexVertex_apply`, centroid vanishing
   `PaperLib.Quadrature.sum_regularSimplexVertex`, unit norm
   `PaperLib.Quadrature.norm_sq_regularSimplexVertex`, pairwise inner products
   `PaperLib.Quadrature.inner_regularSimplexVertex_of_ne`, and the tight-frame identity
   `PaperLib.Quadrature.sum_inner_sq_regularSimplexVertex`.
2. **Edge-midpoint unit directions and index combinatorics**:
   `PaperLib.Quadrature.luDarmofalEdgeDir`, `PaperLib.Quadrature.LuDarmofalIdx`, and
   `PaperLib.Quadrature.card_luDarmofalIdx`.
3. **Lu–Darmofal fifth-degree cubature rule**: `PaperLib.Quadrature.luDarmofalDelta`,
   `PaperLib.Quadrature.luDarmofalWeight0`, `PaperLib.Quadrature.luDarmofalWeight1`,
   `PaperLib.Quadrature.luDarmofalWeight2`, `PaperLib.Quadrature.luDarmofalRule`, weight
   normalization `PaperLib.Quadrature.sum_luDarmofalRule_weights`, central symmetry
   `PaperLib.Quadrature.isCentrallySymmetric_luDarmofalRule`, degree-`5` exactness for $n \ge 2$
   (`PaperLib.Quadrature.isExactOfDegree_luDarmofalRule`), and degree-`6` sharpness at $n = 2$
   (`PaperLib.Quadrature.not_isExactOfDegree_six_luDarmofalRule`).

## Main definitions

* `PaperLib.Quadrature.regularSimplexVertex`: vertices of the centered unit regular $n$-simplex.
* `PaperLib.Quadrature.luDarmofalEdgeDir`: unit edge-midpoint directions of the regular simplex.
* `PaperLib.Quadrature.LuDarmofalIdx`: index type for the $(n^2 + 3n + 3)$ cubature nodes.
* `PaperLib.Quadrature.luDarmofalDelta`, `PaperLib.Quadrature.luDarmofalWeight0`,
  `PaperLib.Quadrature.luDarmofalWeight1`, `PaperLib.Quadrature.luDarmofalWeight2`:
  step radius and shell weights.
* `PaperLib.Quadrature.luDarmofalRule`: the $(n^2 + 3n + 3)$-point fifth-degree cubature rule.

## Main results

* `PaperLib.Quadrature.sum_regularSimplexVertex`,
  `PaperLib.Quadrature.norm_sq_regularSimplexVertex`,
  `PaperLib.Quadrature.inner_regularSimplexVertex_of_ne`,
  `PaperLib.Quadrature.sum_inner_sq_regularSimplexVertex`: geometry and tight-frame identity of the
  unit regular simplex.
* `PaperLib.Quadrature.card_luDarmofalIdx`: exact node count $n^2 + 3n + 3$.
* `PaperLib.Quadrature.sum_luDarmofalRule_weights`,
  `PaperLib.Quadrature.isCentrallySymmetric_luDarmofalRule`: weight normalization and central
  symmetry.
* `PaperLib.Quadrature.isExactOfDegree_luDarmofalRule`: degree-`5` exactness for $n \ge 2$ against
  the centered isotropic Gaussian measure $\mathcal{N}(0, \sigma^2 I_n)$.
* `PaperLib.Quadrature.not_isExactOfDegree_six_luDarmofalRule`: degree-`6` sharpness at $n = 2$,
  $\sigma = 1$.

## References

* J. Lu and D. L. Darmofal, *Higher-dimensional integration with Gaussian weight for applications
  in probabilistic design*, SIAM J. Sci. Comput. **26** (2004), no. 2, 613–624.
  DOI: `10.1137/S1064827503426863`.
* A. H. Stroud and D. Secrest, *Gaussian Quadrature Formulas*, Prentice-Hall, 1966.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press, 1984.
  DOI: `10.1016/C2013-0-10566-1`.
* Martin Bubel, Jochen Schmid, Maximilian Carmesin, Volodymyr Kozachynskyi, Erik Esche, et al.,
  *Cubature-based uncertainty estimation for nonlinear regression models*, arXiv:2409.08756
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder InnerProductSpace Nat

namespace PaperLib.Quadrature

/-! ### 1. Unit Regular Simplex Vertices in $\mathbb{R}^n$ -/

/-- The $i$-th vertex $a^{(i)} \in \mathbb{R}^n$ ($0 \le i \le n$) of the standard centered unit
regular simplex in $\mathbb{R}^n$, with coordinates
$$a^{(i)}_k = \begin{cases}
-\sqrt{\frac{n+1}{n(n-k+1)(n-k)}} & \text{if } k < i, \\
\sqrt{\frac{(n+1)(n-i)}{n(n-i+1)}} & \text{if } k = i, \\
0 & \text{if } k > i.
\end{cases}$$ -/
def regularSimplexVertex (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦
    if k.val < i.val then
      -√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ))))
    else if k.val = i.val then
      √(((n : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)))
    else
      0

/-- Definitional unfolding of `PaperLib.Quadrature.regularSimplexVertex`. -/
theorem regularSimplexVertex_def (n : ℕ) (i : Fin (n + 1)) :
    regularSimplexVertex n i =
      WithLp.toLp 2 fun k : Fin n ↦
        if k.val < i.val then
          -√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ))))
        else if k.val = i.val then
          √(((n : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)))
        else
          0 := by
  rfl

/-- Coordinate evaluation of `PaperLib.Quadrature.regularSimplexVertex`. -/
theorem regularSimplexVertex_apply (n : ℕ) (i : Fin (n + 1)) (k : Fin n) :
    regularSimplexVertex n i k =
      if k.val < i.val then
        -√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ))))
      else if k.val = i.val then
        √(((n : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)))
      else
        0 := by
  rfl

private lemma simplex_sum_cancel {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    d * (-√((n + 1) / (n * (d + 1) * d))) + √((n + 1) * d / (n * (d + 1))) = 0 := by
  have hn_ne : n ≠ 0 := hn.ne'
  have hd_ne : d ≠ 0 := hd.ne'
  have hd1_ne : d + 1 ≠ 0 := by linarith
  have hc : 0 ≤ (n + 1) / (n * (d + 1)) := by positivity
  have h1 : (n + 1) / (n * (d + 1) * d) = ((n + 1) / (n * (d + 1))) * (1 / d) := by
    field_simp
  have h2 : (n + 1) * d / (n * (d + 1)) = ((n + 1) / (n * (d + 1))) * d := by
    field_simp
  rw [h1, h2, Real.sqrt_mul hc, Real.sqrt_mul hc, one_div, Real.sqrt_inv]
  have hd_eq : d = √d * √d := (Real.mul_self_sqrt hd.le).symm
  have : √d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  calc d * -(√((n + 1) / (n * (d + 1))) * (√d)⁻¹) + √((n + 1) / (n * (d + 1))) * √d
    _ = (√d * √d) * -(√((n + 1) / (n * (d + 1))) * (√d)⁻¹) +
          √((n + 1) / (n * (d + 1))) * √d := by
        nth_rw 1 [hd_eq]
    _ = 0 := by
        field_simp
        ring

private lemma card_fin_succ_gt (n : ℕ) : ∀ (k : ℕ) (_hk : k < n),
    ((Finset.univ.erase (⟨k, Nat.lt_succ_of_lt ‹k < n›⟩ : Fin (n + 1))).filter
      fun i : Fin (n + 1) ↦ k < i.val).card = n - k
  | k, hk => by
    let e : Fin (n - k) ≃
        { i : Fin (n + 1) //
          i ∈ (Finset.univ.erase (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1))).filter
            fun i : Fin (n + 1) ↦ k < i.val } :=
      { toFun := fun j ↦ ⟨⟨k + 1 + j.val, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
            Fin.ext_iff]
          omega⟩
        invFun := fun i ↦ ⟨i.val.val - (k + 1), by
          have hi := i.property
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
          omega⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun i ↦ by
          rcases i with ⟨⟨m, hm⟩, hi⟩
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
          ext
          dsimp only
          omega }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

private lemma euclideanSpace_sum_apply {ι κ : Type*}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ κ) (k : κ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- The vertices of the regular simplex sum to zero: $\sum_{i=0}^{n} a^{(i)} = 0$. -/
theorem sum_regularSimplexVertex (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : Fin (n + 1), regularSimplexVertex n i = 0 := by
  ext k
  rw [PiLp.zero_apply]
  let k₀ : Fin (n + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), PiLp.add_apply,
    euclideanSpace_sum_apply]
  have hdiag : regularSimplexVertex n k₀ k =
      √(((n : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ)) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1))) := by
    rw [regularSimplexVertex_apply]
    simp [k₀]
  have hoff : ∑ i ∈ Finset.univ.erase k₀, regularSimplexVertex n i k =
      ((n - k.val : ℕ) : ℝ) *
        (-√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) +
          1) * ((n : ℝ) - (k.val : ℝ))))) := by
    have hcongr : ∀ i ∈ Finset.univ.erase k₀, regularSimplexVertex n i k =
        if k.val < i.val then
          -√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ))))
        else 0 := by
      intro i hi
      have hne : k.val ≠ i.val := by
        intro h
        apply Finset.ne_of_mem_erase hi
        ext
        exact h.symm
      simp [regularSimplexVertex_apply, hne]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_fin_succ_gt n k.val k.isLt]
  rw [hdiag, hoff, Nat.cast_sub k.isLt.le, add_comm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (n : ℝ) - (k.val : ℝ) := by
    have hk : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
    linarith
  exact simplex_sum_cancel hn_pos hd_pos

private lemma sum_simplex_telescoping (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
    ∑ k ∈ Finset.range m,
      ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) =
      ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (m : ℝ) + 1)) - 1 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero]
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), Nat.cast_succ]
    have hm_lt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hm)
    have hd0 : (n : ℝ) - (m : ℝ) ≠ 0 := by linarith
    have hd1 : (n : ℝ) - (m : ℝ) + 1 ≠ 0 := by linarith
    have hd2 : (n : ℝ) - ((m : ℝ) + 1) + 1 ≠ 0 := by linarith
    field_simp
    ring

private lemma fin_sum_eq_range (n : ℕ) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = ∑ k ∈ Finset.range n, if hk : k < n then f ⟨k, hk⟩ else 0 := by
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.val) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr k.isLt
  · intro k₁ _ k₂ _ h; exact Fin.ext h
  · intro m hm
    refine ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
  · intro k _
    simp

/-- Each vertex of the regular simplex has Euclidean norm $1$: $\|a^{(i)}\|^2 = 1$. -/
theorem norm_sq_regularSimplexVertex (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ‖regularSimplexVertex n i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, fin_sum_eq_range]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
  · have hsplit : n = i.val + 1 + (n - (i.val + 1)) := by omega
    have hrange : Finset.range n = Finset.range (i.val + 1 + (n - (i.val + 1))) :=
      congrArg Finset.range hsplit
    rw [hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
    have hlt : ∑ k ∈ Finset.range i.val,
        (if hk : k < n then regularSimplexVertex n i ⟨k, hk⟩ ^ 2 else 0) =
        ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)) - 1 / (n : ℝ) := by
      rw [← sum_simplex_telescoping n i.val hn hi.le]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hkn : k < n := hk.trans hi
      simp only [hkn, ↓reduceDIte, regularSimplexVertex_apply, hk, ↓reduceIte, neg_sq]
      have hnonneg : 0 ≤ ((n : ℝ) + 1) /
          ((n : ℝ) * ((n : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) := by
        have hk' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
        have : 0 < (n : ℝ) - (k : ℝ) := by linarith
        have : 0 < (n : ℝ) - (k : ℝ) + 1 := by linarith
        positivity
      exact Real.sq_sqrt hnonneg
    have heq : (if hk : i.val + 0 < n then regularSimplexVertex n i ⟨i.val + 0, hk⟩ ^ 2 else 0) =
        ((n : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)) := by
      simp only [add_zero, hi, ↓reduceDIte, regularSimplexVertex_apply, lt_self_iff_false,
        ↓reduceIte]
      have hnonneg : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) /
          ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)) := by
        have hi' : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hi
        have : 0 < (n : ℝ) - (i.val : ℝ) := by linarith
        have : 0 < (n : ℝ) - (i.val : ℝ) + 1 := by linarith
        positivity
      exact Real.sq_sqrt hnonneg
    have hgt : ∑ k ∈ Finset.range (n - (i.val + 1)),
        (if hk : i.val + 1 + k < n then
          regularSimplexVertex n i ⟨i.val + 1 + k, hk⟩ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hkn
      · have h1 : ¬ (i.val + 1 + k < i.val) := by omega
        have h2 : ¬ (i.val + 1 + k = i.val) := by omega
        simp [regularSimplexVertex_apply, h1, h2]
      · rfl
    rw [hlt, heq, hgt, add_zero]
    have hi' : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hi
    have hd1 : (n : ℝ) - (i.val : ℝ) + 1 ≠ 0 := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    ring
  · have hlt : ∑ k ∈ Finset.range n,
        (if hk : k < n then regularSimplexVertex n i ⟨k, hk⟩ ^ 2 else 0) =
        ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (n : ℝ) + 1)) - 1 / (n : ℝ) := by
      rw [← sum_simplex_telescoping n n hn le_rfl]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hki : k < i.val := by omega
      simp only [hk, ↓reduceDIte, regularSimplexVertex_apply, hki, ↓reduceIte, neg_sq]
      have hnonneg : 0 ≤ ((n : ℝ) + 1) /
          ((n : ℝ) * ((n : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) := by
        have hk' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
        have : 0 < (n : ℝ) - (k : ℝ) := by linarith
        have : 0 < (n : ℝ) - (k : ℝ) + 1 := by linarith
        positivity
      exact Real.sq_sqrt hnonneg
    rw [hlt]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
    ring

private lemma inner_regularSimplexVertex_of_lt (n : ℕ) (hn : 1 ≤ n)
    {i j : Fin (n + 1)} (hij : i < j) :
    ⟪regularSimplexVertex n i, regularSimplexVertex n j⟫_ℝ = -(1 / (n : ℝ)) := by
  rw [PiLp.inner_apply, fin_sum_eq_range]
  have hi : i.val < n := by omega
  have hsplit : n = i.val + 1 + (n - (i.val + 1)) := by omega
  have hrange : Finset.range n = Finset.range (i.val + 1 + (n - (i.val + 1))) :=
    congrArg Finset.range hsplit
  rw [hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  have hlt : ∑ k ∈ Finset.range i.val,
      (if hk : k < n then
        ⟪regularSimplexVertex n i ⟨k, hk⟩, regularSimplexVertex n j ⟨k, hk⟩⟫_ℝ
      else 0) =
      ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)) - 1 / (n : ℝ) := by
    rw [← sum_simplex_telescoping n i.val hn hi.le]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hkn : k < n := hk.trans hi
    have hkj : k < j.val := hk.trans hij
    simp only [hkn, ↓reduceDIte, RCLike.inner_apply, conj_trivial, regularSimplexVertex_apply, hk,
      hkj, ↓reduceIte, neg_mul_neg]
    have hnonneg : 0 ≤ ((n : ℝ) + 1) /
        ((n : ℝ) * ((n : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) := by
      have hk' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
      have : 0 < (n : ℝ) - (k : ℝ) := by linarith
      have : 0 < (n : ℝ) - (k : ℝ) + 1 := by linarith
      positivity
    exact Real.mul_self_sqrt hnonneg
  have heq : (if hk : i.val + 0 < n then
      ⟪regularSimplexVertex n i ⟨i.val + 0, hk⟩,
        regularSimplexVertex n j ⟨i.val + 0, hk⟩⟫_ℝ else 0) =
      -(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1))) := by
    have hij' : i.val < j.val := hij
    simp only [add_zero, hi, ↓reduceDIte, RCLike.inner_apply, conj_trivial,
      regularSimplexVertex_apply, lt_self_iff_false, ↓reduceIte, hij']
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hi' : (i.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hi
    have hd : 0 < (n : ℝ) - (i.val : ℝ) := by linarith
    have hd_ne : (n : ℝ) - (i.val : ℝ) ≠ 0 := hd.ne'
    have hd1 : 0 < (n : ℝ) - (i.val : ℝ) + 1 := by linarith
    have hd1_ne : (n : ℝ) - (i.val : ℝ) + 1 ≠ 0 := hd1.ne'
    have hc : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)) := by positivity
    have hA : ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ))) =
        (((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) +
          1))) * (1 / ((n : ℝ) - (i.val : ℝ))) := by
      field_simp
    have hB : ((n : ℝ) + 1) * ((n : ℝ) - (i.val : ℝ)) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)) =
        (((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1))) * ((n : ℝ) - (i.val : ℝ)) := by
      field_simp
    rw [hA, hB, Real.sqrt_mul hc, Real.sqrt_mul hc, one_div, Real.sqrt_inv]
    have hsqrt_ne : √((n : ℝ) - (i.val : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    calc (-(√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1))) *
            (√((n : ℝ) - (i.val : ℝ)))⁻¹)) *
          (√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1))) *
            √((n : ℝ) - (i.val : ℝ)))
      _ = -(√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1))) *
            √(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1)))) := by
          field_simp
      _ = -(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (i.val : ℝ) + 1))) := by
          rw [Real.mul_self_sqrt hc]
  have hgt : ∑ k ∈ Finset.range (n - (i.val + 1)),
      (if hk : i.val + 1 + k < n then
        ⟪regularSimplexVertex n i ⟨i.val + 1 + k, hk⟩,
          regularSimplexVertex n j ⟨i.val + 1 + k, hk⟩⟫_ℝ else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hkn
    · have h1 : ¬ (i.val + 1 + k < i.val) := by omega
      have h2 : ¬ (i.val + 1 + k = i.val) := by omega
      simp [RCLike.inner_apply, regularSimplexVertex_apply, h1, h2]
    · rfl
  rw [hlt, heq, hgt]
  ring

/-- Distinct vertices of the regular simplex have inner product
$\langle a^{(i)}, a^{(j)} \rangle = -\frac{1}{n}$. -/
theorem inner_regularSimplexVertex_of_ne (n : ℕ) (hn : 1 ≤ n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⟪regularSimplexVertex n i, regularSimplexVertex n j⟫_ℝ = -(1 / (n : ℝ)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact inner_regularSimplexVertex_of_lt n hn hlt
  · exact (hij rfl).elim
  · rw [real_inner_comm]
    exact inner_regularSimplexVertex_of_lt n hn hgt

private lemma sum_regularSimplexVertex_coord_mul (n : ℕ) (hn : 1 ≤ n) (k l : Fin n) :
    ∑ i : Fin (n + 1), regularSimplexVertex n i k * regularSimplexVertex n i l =
      if k = l then ((n : ℝ) + 1) / (n : ℝ) else 0 := by
  split_ifs with hkl
  · subst hkl
    let k₀ : Fin (n + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hdiag : regularSimplexVertex n k₀ k * regularSimplexVertex n k₀ k =
        ((n : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ)) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1)) := by
      simp only [k₀, regularSimplexVertex_apply, lt_self_iff_false, ↓reduceIte]
      have hnonneg : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ)) /
          ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1)) := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hk' : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
        have : 0 < (n : ℝ) - (k.val : ℝ) := by linarith
        have : 0 < (n : ℝ) - (k.val : ℝ) + 1 := by linarith
        positivity
      exact Real.mul_self_sqrt hnonneg
    have hoff : ∑ i ∈ Finset.univ.erase k₀,
        regularSimplexVertex n i k * regularSimplexVertex n i k =
        ((n - k.val : ℕ) : ℝ) *
          (((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ)))) := by
      have hcongr : ∀ i ∈ Finset.univ.erase k₀,
          regularSimplexVertex n i k * regularSimplexVertex n i k =
            if k.val < i.val then
              ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ)))
            else 0 := by
        intro i hi
        have hne : k.val ≠ i.val := by
          intro h
          apply Finset.ne_of_mem_erase hi
          ext
          exact h.symm
        split_ifs with hlt
        · simp only [regularSimplexVertex_apply, hlt, ↓reduceIte, neg_mul_neg]
          have hnonneg : 0 ≤ ((n : ℝ) + 1) /
              ((n : ℝ) * ((n : ℝ) - (k.val : ℝ) + 1) * ((n : ℝ) - (k.val : ℝ))) := by
            have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hk' : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
            have : 0 < (n : ℝ) - (k.val : ℝ) := by linarith
            have : 0 < (n : ℝ) - (k.val : ℝ) + 1 := by linarith
            positivity
          exact Real.mul_self_sqrt hnonneg
        · simp [regularSimplexVertex_apply, hlt, hne]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_fin_succ_gt n k.val k.isLt]
    rw [hdiag, hoff, Nat.cast_sub k.isLt.le]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hk' : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
    have hd : (n : ℝ) - (k.val : ℝ) ≠ 0 := by linarith
    have hd1 : (n : ℝ) - (k.val : ℝ) + 1 ≠ 0 := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  · suffices h : ∀ a b : Fin n, a.val < b.val →
        ∑ i : Fin (n + 1), regularSimplexVertex n i a * regularSimplexVertex n i b = 0 by
      rcases lt_trichotomy k.val l.val with hlt | heq | hgt
      · exact h k l hlt
      · exact (hkl (Fin.ext heq)).elim
      · simp_rw [mul_comm (regularSimplexVertex n _ k)]
        exact h l k hgt
    intro a b hab
    let c : ℝ :=
      -√(((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (a.val : ℝ) + 1) * ((n : ℝ) - (a.val : ℝ))))
    have hfactor : ∀ i : Fin (n + 1),
        regularSimplexVertex n i a * regularSimplexVertex n i b =
          c * regularSimplexVertex n i b := by
      intro i
      by_cases hbi : i.val < b.val
      · have h1 : ¬ (b.val < i.val) := by omega
        have h2 : ¬ (b.val = i.val) := by omega
        simp [regularSimplexVertex_apply, h1, h2]
      · have hai : a.val < i.val := by omega
        simp [regularSimplexVertex_apply, hai, c]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hsum_b : ∑ i : Fin (n + 1), regularSimplexVertex n i b = 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v b) (sum_regularSimplexVertex n hn)
      simpa using this
    rw [hsum_b, mul_zero]

/-- Tight-frame identity for the regular simplex vertices:
$\sum_{i=0}^{n} \langle u, a^{(i)} \rangle^2 = \frac{n+1}{n} \|u\|^2$. -/
theorem sum_inner_sq_regularSimplexVertex (n : ℕ) (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin (n + 1), ⟪u, regularSimplexVertex n i⟫_ℝ ^ 2 =
      (((n : ℝ) + 1) / (n : ℝ)) * ‖u‖ ^ 2 := by
  have hinner : ∀ i : Fin (n + 1),
      ⟪u, regularSimplexVertex n i⟫_ℝ ^ 2 =
        ∑ k : Fin n, ∑ l : Fin n,
          u k * u l * (regularSimplexVertex n i k * regularSimplexVertex n i l) := by
    intro i
    rw [PiLp.inner_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : Fin (n + 1)) (l : Fin n) ↦
      u _ * u l * (regularSimplexVertex n i _ * regularSimplexVertex n i l))]
  simp_rw [← Finset.mul_sum, sum_regularSimplexVertex_coord_mul n hn, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq, ← Finset.sum_mul,
    ← EuclideanSpace.real_norm_sq_eq]
  ring

/-! ### 2. Edge-Midpoint Directions and Lu–Darmofal Index Type -/

/-- Unit direction along the edge joining regular simplex vertices $a^{(i)}$ and $a^{(j)}$:
$b^{(i,j)} = \sqrt{\frac{n}{2(n - 1)}} (a^{(i)} + a^{(j)})$. -/
def luDarmofalEdgeDir (n : ℕ) (i j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  √((n : ℝ) / (2 * ((n : ℝ) - 1))) • (regularSimplexVertex n i + regularSimplexVertex n j)

/-- Definitional unfolding of `PaperLib.Quadrature.luDarmofalEdgeDir`. -/
theorem luDarmofalEdgeDir_def (n : ℕ) (i j : Fin (n + 1)) :
    luDarmofalEdgeDir n i j =
      √((n : ℝ) / (2 * ((n : ℝ) - 1))) • (regularSimplexVertex n i + regularSimplexVertex n j) := by
  rfl

/-- Index type of the $(n^2 + 3n + 3)$-point Lu–Darmofal cubature rule on $\mathbb{R}^n$:
`none` indexes the center node $0$, `some (Sum.inl (i, b))` indexes $\pm \delta a^{(i)}$, and
`some (Sum.inr (⟨(i, j), hij⟩, b))` indexes $\pm \delta b^{(i,j)}$ ($j < i$). -/
abbrev LuDarmofalIdx (n : ℕ) : Type :=
  Option ((Fin (n + 1) × Bool) ⊕ ({ p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 } × Bool))

private lemma two_mul_sum_lower_triangle (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    2 * ∑ p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 }, f p.val.1 p.val.2 =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j) - ∑ i : Fin (n + 1), f i i := by
  let sLt : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2 < p.1
  let sGt : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2
  let sEq : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 = p.2
  have huniv : (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) = sLt ∪ (sGt ∪ sEq) := by
    ext ⟨i, j⟩
    simp only [sLt, sGt, sEq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy j i with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2.symm)
    · exact Or.inr (Or.inl h3)
  have hdisj1 : Disjoint sLt (sGt ∪ sEq) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [sLt, sGt, sEq, Finset.mem_filter, Finset.mem_union] at h1 h2
    omega
  have hdisj2 : Disjoint sGt sEq := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [sGt, sEq, Finset.mem_filter] at h1 h2
    omega
  have hsum_all : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))), f p.1 p.2 :=
    (Fintype.sum_prod_type fun p : Fin (n + 1) × Fin (n + 1) ↦ f p.1 p.2).symm
  have hsum_lt : ∑ p ∈ sLt, f p.1 p.2 =
      ∑ p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 }, f p.val.1 p.val.2 := by
    rw [← Finset.sum_subtype sLt (fun _ ↦ by simp [sLt])
      (fun p : Fin (n + 1) × Fin (n + 1) ↦ f p.1 p.2)]
  have hsum_gt : ∑ p ∈ sGt, f p.1 p.2 = ∑ p ∈ sLt, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro p _
      exact hf p.1 p.2
  have hsum_eq : ∑ p ∈ sEq, f p.1 p.2 = ∑ i : Fin (n + 1), f i i := by
    refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      ext : 1
      · exact h
      · exact hp₁.symm.trans (h.trans hp₂)
    · intro i _
      exact ⟨(i, i), by simp [sEq], rfl⟩
    · intro p hp
      simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
  rw [hsum_all, huniv, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hsum_gt, hsum_lt, hsum_eq]
  ring

private lemma card_lower_triangle_real (n : ℕ) :
    (Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 } : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h := two_mul_sum_lower_triangle n (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at h
  linarith

/-- Cardinality of `PaperLib.Quadrature.LuDarmofalIdx n` is $n^2 + 3n + 3$. -/
theorem card_luDarmofalIdx (n : ℕ) : Fintype.card (LuDarmofalIdx n) = n ^ 2 + 3 * n + 3 := by
  have hreal : (Fintype.card (LuDarmofalIdx n) : ℝ) = ((n ^ 2 + 3 * n + 3 : ℕ) : ℝ) := by
    simp only [LuDarmofalIdx, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_pow, card_lower_triangle_real]
    ring
  exact_mod_cast hreal

/-! ### 3. Lu–Darmofal Fifth-Degree Cubature Rule -/

/-- Step radius $\delta = \sqrt{n + 2}\,\sigma$ of the Lu–Darmofal cubature rule. -/
def luDarmofalDelta (n : ℕ) (σ : ℝ) : ℝ :=
  √((n : ℝ) + 2) * σ

/-- Definitional unfolding of `PaperLib.Quadrature.luDarmofalDelta`. -/
theorem luDarmofalDelta_def (n : ℕ) (σ : ℝ) :
    luDarmofalDelta n σ = √((n : ℝ) + 2) * σ := by
  rfl

/-- Center weight $w_0 = \frac{2}{n + 2}$ of the Lu–Darmofal cubature rule. -/
def luDarmofalWeight0 (n : ℕ) : ℝ :=
  2 / ((n : ℝ) + 2)

/-- Definitional unfolding of `PaperLib.Quadrature.luDarmofalWeight0`. -/
theorem luDarmofalWeight0_def (n : ℕ) :
    luDarmofalWeight0 n = 2 / ((n : ℝ) + 2) := by
  rfl

/-- Vertex-shell weight $w_1 = \frac{n^2 (7 - n)}{2 (n + 1)^2 (n + 2)^2}$ of the Lu–Darmofal
cubature rule. -/
def luDarmofalWeight1 (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (7 - (n : ℝ)) / (2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2)

/-- Definitional unfolding of `PaperLib.Quadrature.luDarmofalWeight1`. -/
theorem luDarmofalWeight1_def (n : ℕ) :
    luDarmofalWeight1 n =
      (n : ℝ) ^ 2 * (7 - (n : ℝ)) / (2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  rfl

/-- Edge-shell weight $w_2 = \frac{2 (n - 1)^2}{(n + 1)^2 (n + 2)^2}$ of the Lu–Darmofal
cubature rule. -/
def luDarmofalWeight2 (n : ℕ) : ℝ :=
  2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2)

/-- Definitional unfolding of `PaperLib.Quadrature.luDarmofalWeight2`. -/
theorem luDarmofalWeight2_def (n : ℕ) :
    luDarmofalWeight2 n = 2 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  rfl

/-- The $(n^2 + 3n + 3)$-point fifth-degree Lu–Darmofal cubature rule on $\mathbb{R}^n$ with scale
parameter $\sigma$: center node $0$ with weight $w_0$, $2(n + 1)$ vertex-shell nodes
$\pm \delta a^{(i)}$ with weight $w_1$, and $n(n + 1)$ edge-shell nodes $\pm \delta b^{(i,j)}$
($j < i$) with weight $w_2$. -/
def luDarmofalRule (n : ℕ) (σ : ℝ) : CubatureRule (Fin n) (LuDarmofalIdx n) where
  nodes
    | none => 0
    | some (Sum.inl (i, b)) =>
        if b then luDarmofalDelta n σ • regularSimplexVertex n i
        else -(luDarmofalDelta n σ • regularSimplexVertex n i)
    | some (Sum.inr (p, b)) =>
        if b then luDarmofalDelta n σ • luDarmofalEdgeDir n p.val.1 p.val.2
        else -(luDarmofalDelta n σ • luDarmofalEdgeDir n p.val.1 p.val.2)
  weights
    | none => luDarmofalWeight0 n
    | some (Sum.inl _) => luDarmofalWeight1 n
    | some (Sum.inr _) => luDarmofalWeight2 n

/-- Definitional unfolding of `PaperLib.Quadrature.luDarmofalRule`. -/
theorem luDarmofalRule_def (n : ℕ) (σ : ℝ) :
    luDarmofalRule n σ =
      { nodes := fun
          | none => 0
          | some (Sum.inl (i, b)) =>
              if b then luDarmofalDelta n σ • regularSimplexVertex n i
              else -(luDarmofalDelta n σ • regularSimplexVertex n i)
          | some (Sum.inr (p, b)) =>
              if b then luDarmofalDelta n σ • luDarmofalEdgeDir n p.val.1 p.val.2
              else -(luDarmofalDelta n σ • luDarmofalEdgeDir n p.val.1 p.val.2)
        weights := fun
          | none => luDarmofalWeight0 n
          | some (Sum.inl _) => luDarmofalWeight1 n
          | some (Sum.inr _) => luDarmofalWeight2 n } := by
  rfl

/-- The center node of `PaperLib.Quadrature.luDarmofalRule` is $0$. -/
@[simp]
theorem luDarmofalRule_nodes_none (n : ℕ) (σ : ℝ) :
    (luDarmofalRule n σ).nodes none = 0 := by
  rfl

/-- Vertex-shell nodes of `PaperLib.Quadrature.luDarmofalRule` are $\pm \delta a^{(i)}$. -/
@[simp]
theorem luDarmofalRule_nodes_inl (n : ℕ) (σ : ℝ) (i : Fin (n + 1)) (b : Bool) :
    (luDarmofalRule n σ).nodes (some (Sum.inl (i, b))) =
      if b then luDarmofalDelta n σ • regularSimplexVertex n i
      else -(luDarmofalDelta n σ • regularSimplexVertex n i) := by
  rfl

/-- Edge-shell nodes of `PaperLib.Quadrature.luDarmofalRule` are $\pm \delta b^{(i,j)}$. -/
@[simp]
theorem luDarmofalRule_nodes_inr (n : ℕ) (σ : ℝ)
    (p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 }) (b : Bool) :
    (luDarmofalRule n σ).nodes (some (Sum.inr (p, b))) =
      if b then luDarmofalDelta n σ • luDarmofalEdgeDir n p.val.1 p.val.2
      else -(luDarmofalDelta n σ • luDarmofalEdgeDir n p.val.1 p.val.2) := by
  rfl

/-- The center weight of `PaperLib.Quadrature.luDarmofalRule` is `luDarmofalWeight0 n`. -/
@[simp]
theorem luDarmofalRule_weights_none (n : ℕ) (σ : ℝ) :
    (luDarmofalRule n σ).weights none = luDarmofalWeight0 n := by
  rfl

/-- Each vertex-shell weight of `PaperLib.Quadrature.luDarmofalRule` is `luDarmofalWeight1 n`. -/
@[simp]
theorem luDarmofalRule_weights_inl (n : ℕ) (σ : ℝ) (i : Fin (n + 1)) (b : Bool) :
    (luDarmofalRule n σ).weights (some (Sum.inl (i, b))) = luDarmofalWeight1 n := by
  rfl

/-- Each edge-shell weight of `PaperLib.Quadrature.luDarmofalRule` is `luDarmofalWeight2 n`. -/
@[simp]
theorem luDarmofalRule_weights_inr (n : ℕ) (σ : ℝ)
    (p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 }) (b : Bool) :
    (luDarmofalRule n σ).weights (some (Sum.inr (p, b))) = luDarmofalWeight2 n := by
  rfl

/-- The weights of `PaperLib.Quadrature.luDarmofalRule` sum to $1$ for every $n \in \mathbb{N}$ and
$\sigma \in \mathbb{R}$. -/
theorem sum_luDarmofalRule_weights (n : ℕ) (σ : ℝ) :
    ∑ m : LuDarmofalIdx n, (luDarmofalRule n σ).weights m = 1 := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, luDarmofalRule_weights_none, luDarmofalRule_weights_inl,
    luDarmofalRule_weights_inr]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, card_lower_triangle_real]
  rw [luDarmofalWeight0_def, luDarmofalWeight1_def, luDarmofalWeight2_def]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- `PaperLib.Quadrature.luDarmofalRule` is centrally symmetric for all $n \in \mathbb{N}$ and
$\sigma \in \mathbb{R}$. -/
theorem isCentrallySymmetric_luDarmofalRule (n : ℕ) (σ : ℝ) :
    (luDarmofalRule n σ).IsCentrallySymmetric := by
  let negIdx : LuDarmofalIdx n ≃ LuDarmofalIdx n :=
    { toFun
        | none => none
        | some (Sum.inl (i, b)) => some (Sum.inl (i, !b))
        | some (Sum.inr (p, b)) => some (Sum.inr (p, !b))
      invFun
        | none => none
        | some (Sum.inl (i, b)) => some (Sum.inl (i, !b))
        | some (Sum.inr (p, b)) => some (Sum.inr (p, !b))
      left_inv := fun m ↦ by
        rcases m with _ | (⟨i, b⟩ | ⟨p, b⟩)
        · rfl
        · cases b <;> rfl
        · cases b <;> rfl
      right_inv := fun m ↦ by
        rcases m with _ | (⟨i, b⟩ | ⟨p, b⟩)
        · rfl
        · cases b <;> rfl
        · cases b <;> rfl }
  intro h
  simp only [CubatureRule.eval_apply]
  refine (Fintype.sum_equiv negIdx _ _ fun m ↦ ?_).symm
  rcases m with _ | (⟨i, b⟩ | ⟨p, b⟩)
  · simp [negIdx]
  · cases b <;> simp [negIdx]
  · cases b <;> simp [negIdx]

private lemma sum_lower_triangle_simplex_inner_sq (n : ℕ) (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∑ p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 },
      (⟪u, regularSimplexVertex n p.val.1⟫_ℝ + ⟪u, regularSimplexVertex n p.val.2⟫_ℝ) ^ 2 =
      ((n : ℝ) - 1) * ∑ i : Fin (n + 1), ⟪u, regularSimplexVertex n i⟫_ℝ ^ 2 := by
  let s : Fin (n + 1) → ℝ := fun i ↦ ⟪u, regularSimplexVertex n i⟫_ℝ
  have hs0 : ∑ i : Fin (n + 1), s i = 0 := by
    simp_rw [s, ← inner_sum, sum_regularSimplexVertex n hn, inner_zero_right]
  have h2 := two_mul_sum_lower_triangle n (fun i j ↦ (s i + s j) ^ 2)
    (fun i j ↦ by ring)
  have hexp : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (s i + s j) ^ 2 =
      2 * ((n : ℝ) + 1) * ∑ i : Fin (n + 1), s i ^ 2 := by
    have h1 : ∀ i j : Fin (n + 1), (s i + s j) ^ 2 = s i ^ 2 + 2 * s i * s j + s j ^ 2 :=
      fun i j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hmid : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 2 * s i * s j = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hs0]
      simp
    rw [hmid]
    simp only [← Finset.mul_sum]
    ring
  have hdiag : ∑ i : Fin (n + 1), (s i + s i) ^ 2 = 4 * ∑ i : Fin (n + 1), s i ^ 2 := by
    have h1 : ∀ i : Fin (n + 1), (s i + s i) ^ 2 = 4 * s i ^ 2 := fun i ↦ by ring
    simp_rw [h1, ← Finset.mul_sum]
  rw [hexp, hdiag] at h2
  linarith

private lemma sum_lower_triangle_simplex_inner_pow_four (n : ℕ) (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∑ p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 },
      (⟪u, regularSimplexVertex n p.val.1⟫_ℝ + ⟪u, regularSimplexVertex n p.val.2⟫_ℝ) ^ 4 =
      ((n : ℝ) - 7) * ∑ i : Fin (n + 1), ⟪u, regularSimplexVertex n i⟫_ℝ ^ 4 +
        3 * (∑ i : Fin (n + 1), ⟪u, regularSimplexVertex n i⟫_ℝ ^ 2) ^ 2 := by
  let s : Fin (n + 1) → ℝ := fun i ↦ ⟪u, regularSimplexVertex n i⟫_ℝ
  have hs0 : ∑ i : Fin (n + 1), s i = 0 := by
    simp_rw [s, ← inner_sum, sum_regularSimplexVertex n hn, inner_zero_right]
  have h2 := two_mul_sum_lower_triangle n (fun i j ↦ (s i + s j) ^ 4)
    (fun i j ↦ by ring)
  have hexp : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (s i + s j) ^ 4 =
      2 * ((n : ℝ) + 1) * ∑ i : Fin (n + 1), s i ^ 4 +
        6 * (∑ i : Fin (n + 1), s i ^ 2) ^ 2 := by
    have h1 : ∀ i j : Fin (n + 1),
        (s i + s j) ^ 4 =
          s i ^ 4 + 4 * s i ^ 3 * s j + 6 * s i ^ 2 * s j ^ 2 + 4 * s i * s j ^ 3 + s j ^ 4 :=
      fun i j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have h31 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 4 * s i ^ 3 * s j = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hs0]
      simp
    have h13 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 4 * s i * s j ^ 3 = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hs0, mul_zero, zero_mul]
    have h22 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), 6 * s i ^ 2 * s j ^ 2 =
        6 * (∑ i : Fin (n + 1), s i ^ 2) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [h31, h13, h22]
    simp only [← Finset.mul_sum]
    ring
  have hdiag : ∑ i : Fin (n + 1), (s i + s i) ^ 4 = 16 * ∑ i : Fin (n + 1), s i ^ 4 := by
    have h1 : ∀ i : Fin (n + 1), (s i + s i) ^ 4 = 16 * s i ^ 4 := fun i ↦ by ring
    simp_rw [h1, ← Finset.mul_sum]
  rw [hexp, hdiag] at h2
  linarith

private lemma luDarmofalRule_eval_inner_sq (n : ℕ) (hn : 2 ≤ n) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (luDarmofalRule n σ).eval (fun x ↦ ⟪x, u⟫_ℝ ^ 2) = σ ^ 2 * ‖u‖ ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  rw [CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [luDarmofalRule_nodes_none, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, luDarmofalRule_weights_inl,
    luDarmofalRule_nodes_inl, luDarmofalRule_weights_inr, luDarmofalRule_nodes_inr, ite_true,
    Bool.false_eq_true, ite_false, inner_neg_left, neg_sq, inner_smul_left, RCLike.conj_to_real]
  have hv : ∀ i : Fin (n + 1),
      luDarmofalWeight1 n * (luDarmofalDelta n σ * ⟪regularSimplexVertex n i, u⟫_ℝ) ^ 2 +
        luDarmofalWeight1 n * (luDarmofalDelta n σ * ⟪regularSimplexVertex n i, u⟫_ℝ) ^ 2 =
        (2 * luDarmofalWeight1 n * luDarmofalDelta n σ ^ 2) *
          ⟪u, regularSimplexVertex n i⟫_ℝ ^ 2 := fun i ↦ by
    rw [real_inner_comm]
    ring
  have he : ∀ p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 },
      luDarmofalWeight2 n *
          (luDarmofalDelta n σ * ⟪luDarmofalEdgeDir n p.val.1 p.val.2, u⟫_ℝ) ^ 2 +
        luDarmofalWeight2 n *
          (luDarmofalDelta n σ * ⟪luDarmofalEdgeDir n p.val.1 p.val.2, u⟫_ℝ) ^ 2 =
        (2 * luDarmofalWeight2 n * luDarmofalDelta n σ ^ 2 * ((n : ℝ) / (2 * ((n : ℝ) - 1)))) *
          (⟪u, regularSimplexVertex n p.val.1⟫_ℝ + ⟪u, regularSimplexVertex n p.val.2⟫_ℝ) ^ 2 := by
    intro p
    rw [luDarmofalEdgeDir_def, inner_smul_left, RCLike.conj_to_real, inner_add_left,
      real_inner_comm (regularSimplexVertex n p.val.1) u,
      real_inner_comm (regularSimplexVertex n p.val.2) u, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hv, he, ← Finset.mul_sum, sum_inner_sq_regularSimplexVertex n hn1 u,
    sum_lower_triangle_simplex_inner_sq n hn1 u, sum_inner_sq_regularSimplexVertex n hn1 u]
  rw [luDarmofalWeight1_def, luDarmofalWeight2_def, luDarmofalDelta_def, mul_pow,
    Real.sq_sqrt hn2_nonneg]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have : (n : ℝ) - 1 ≠ 0 := hn_sub.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma luDarmofalRule_eval_inner_pow_four (n : ℕ) (hn : 2 ≤ n) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (luDarmofalRule n σ).eval (fun x ↦ ⟪x, u⟫_ℝ ^ 4) = 3 * σ ^ 4 * ‖u‖ ^ 4 := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  rw [CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [luDarmofalRule_nodes_none, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, luDarmofalRule_weights_inl,
    luDarmofalRule_nodes_inl, luDarmofalRule_weights_inr, luDarmofalRule_nodes_inr, ite_true,
    Bool.false_eq_true, ite_false, inner_neg_left, Even.neg_pow (by decide : Even 4),
    inner_smul_left, RCLike.conj_to_real]
  have hv : ∀ i : Fin (n + 1),
      luDarmofalWeight1 n * (luDarmofalDelta n σ * ⟪regularSimplexVertex n i, u⟫_ℝ) ^ 4 +
        luDarmofalWeight1 n * (luDarmofalDelta n σ * ⟪regularSimplexVertex n i, u⟫_ℝ) ^ 4 =
        (2 * luDarmofalWeight1 n * luDarmofalDelta n σ ^ 4) *
          ⟪u, regularSimplexVertex n i⟫_ℝ ^ 4 := fun i ↦ by
    rw [real_inner_comm]
    ring
  have he : ∀ p : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 },
      luDarmofalWeight2 n *
          (luDarmofalDelta n σ * ⟪luDarmofalEdgeDir n p.val.1 p.val.2, u⟫_ℝ) ^ 4 +
        luDarmofalWeight2 n *
          (luDarmofalDelta n σ * ⟪luDarmofalEdgeDir n p.val.1 p.val.2, u⟫_ℝ) ^ 4 =
        (2 * luDarmofalWeight2 n * luDarmofalDelta n σ ^ 4 *
            ((n : ℝ) / (2 * ((n : ℝ) - 1))) ^ 2) *
          (⟪u, regularSimplexVertex n p.val.1⟫_ℝ + ⟪u, regularSimplexVertex n p.val.2⟫_ℝ) ^ 4 := by
    intro p
    rw [luDarmofalEdgeDir_def, inner_smul_left, RCLike.conj_to_real, inner_add_left,
      real_inner_comm (regularSimplexVertex n p.val.1) u,
      real_inner_comm (regularSimplexVertex n p.val.2) u, mul_pow, mul_pow,
      show √((n : ℝ) / (2 * ((n : ℝ) - 1))) ^ 4 =
        (√((n : ℝ) / (2 * ((n : ℝ) - 1))) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hv, he, ← Finset.mul_sum, sum_lower_triangle_simplex_inner_pow_four n hn1 u,
    sum_inner_sq_regularSimplexVertex n hn1 u]
  rw [luDarmofalWeight1_def, luDarmofalWeight2_def, luDarmofalDelta_def,
    show (√((n : ℝ) + 2) * σ) ^ 4 = (√((n : ℝ) + 2) ^ 2) ^ 2 * σ ^ 4 by ring,
    Real.sq_sqrt hn2_nonneg]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hnsub_ne : (n : ℝ) - 1 ≠ 0 := hn_sub.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Degree-$5$ exactness of the Lu–Darmofal cubature rule**: for every $n \ge 2$ and
$\sigma \in \mathbb{R}$, `PaperLib.Quadrature.luDarmofalRule n σ` is exact of degree $5$ against the
centered isotropic Gaussian measure $\mathcal{N}(0, \sigma^2 I_n)$. -/
theorem isExactOfDegree_luDarmofalRule (n : ℕ) (hn : 2 ≤ n) (σ : ℝ) :
    (luDarmofalRule n σ).IsExactOfDegree (isotropicGaussianMeasure (Fin n) σ) 5 :=
  (luDarmofalRule n σ).isExactOfDegree_five_of_symmetric_moments σ
    (isCentrallySymmetric_luDarmofalRule n σ)
    (sum_luDarmofalRule_weights n σ)
    (luDarmofalRule_eval_inner_sq n hn σ)
    (luDarmofalRule_eval_inner_pow_four n hn σ)

private lemma regularSimplexVertex_two_coord_zero :
    (regularSimplexVertex 2 0 0 = 1) ∧
    (regularSimplexVertex 2 1 0 = -(1 / 2)) ∧
    (regularSimplexVertex 2 2 0 = -(1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [regularSimplexVertex_apply, Fin.val_zero, lt_self_iff_false, ↓reduceIte,
      Nat.cast_ofNat]
    norm_num
  · simp only [regularSimplexVertex_apply, Fin.val_zero, Fin.val_one, zero_lt_one, ↓reduceIte,
      Nat.cast_ofNat, Nat.cast_zero]
    have h : ((2 : ℝ) + 1) / ((2 : ℝ) * ((2 : ℝ) - 0 + 1) * ((2 : ℝ) - 0)) = (1 / 2) ^ 2 := by
      norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  · simp only [regularSimplexVertex_apply, Fin.val_zero, Fin.val_two, Nat.zero_lt_two, ↓reduceIte,
      Nat.cast_ofNat, Nat.cast_zero]
    have h : ((2 : ℝ) + 1) / ((2 : ℝ) * ((2 : ℝ) - 0 + 1) * ((2 : ℝ) - 0)) = (1 / 2) ^ 2 := by
      norm_num
    rw [h, Real.sqrt_sq (by norm_num)]

private lemma integral_coord_zero_pow_six_two :
    (∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 6 ∂(isotropicGaussianMeasure (Fin 2) 1)) = 15 := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap u
  have hmean : (isotropicGaussianMeasure (Fin 2) 1)[id] = 0 := by
    rw [isotropicGaussianMeasure_def]
    exact integral_id_multivariateGaussian'
  have hL : ∀ x : EuclideanSpace ℝ (Fin 2),
      L (x - (isotropicGaussianMeasure (Fin 2) 1)[id]) = x 0 := by
    intro x
    rw [hmean, sub_zero]
    simp [L, u, EuclideanSpace.inner_single_left]
  have h := IsGaussian.integral_pow_two_mul_sub_dual (isotropicGaussianMeasure (Fin 2) 1) L 3
  have hcov : covarianceBilinDual (isotropicGaussianMeasure (Fin 2) 1)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 2)) u)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 2)) u) = 1 := by
    rw [← covarianceBilin_eq_covarianceBilinDual, isotropicGaussianMeasure_def,
      covarianceBilin_multivariateGaussian (isotropicCov_posSemidef (Fin 2) 1), isotropicCov_def,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [u, dotProduct]
  change (∫ x : EuclideanSpace ℝ (Fin 2), (L (x - (isotropicGaussianMeasure (Fin 2) 1)[id])) ^ 6
      ∂(isotropicGaussianMeasure (Fin 2) 1)) =
    (covarianceBilinDual (isotropicGaussianMeasure (Fin 2) 1)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 2)) u)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin 2)) u)) ^ 3 * (2 * 3 - 1 : ℕ)‼ at h
  rw [hcov] at h
  simp only [hL] at h
  norm_num [Nat.doubleFactorial] at h
  exact h

/-- Degree-$6$ sharpness witness: for $n = 2$ and $\sigma = 1$,
`PaperLib.Quadrature.luDarmofalRule 2 1` fails degree-$6$ exactness on $P(x) = x_0^6$, yielding
$11$ against the Gaussian sixth moment $15$. -/
theorem not_isExactOfDegree_six_luDarmofalRule :
    ¬ (luDarmofalRule 2 1).IsExactOfDegree (isotropicGaussianMeasure (Fin 2) 1) 6 := by
  intro hexact
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 6
  have hPdeg : P.totalDegree ≤ 6 :=
    (MvPolynomial.totalDegree_pow _ 6).trans (by simp)
  have heq := hexact P hPdeg
  have hPeval : (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun k ↦ x k) P) =
      fun x ↦ x 0 ^ 6 := by
    ext x
    simp [P]
  rw [hPeval] at heq
  have hQ11 : (luDarmofalRule 2 1).eval (fun x ↦ x 0 ^ 6) = 11 := by
    rw [CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    simp only [luDarmofalRule_nodes_none, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, luDarmofalRule_weights_inl,
      luDarmofalRule_nodes_inl, luDarmofalRule_weights_inr, luDarmofalRule_nodes_inr, ite_true,
      Bool.false_eq_true, ite_false, PiLp.neg_apply, Even.neg_pow (by decide : Even 6),
      PiLp.smul_apply, smul_eq_mul]
    have hdelta : luDarmofalDelta 2 1 = 2 := by
      rw [luDarmofalDelta_def, Nat.cast_ofNat, show (2 : ℝ) + 2 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), mul_one]
    have hw1 : luDarmofalWeight1 2 = 5 / 72 := by
      rw [luDarmofalWeight1_def]
      norm_num
    have hw2 : luDarmofalWeight2 2 = 1 / 72 := by
      rw [luDarmofalWeight2_def]
      norm_num
    have hedge : ∀ i j : Fin 3,
        luDarmofalEdgeDir 2 i j 0 = regularSimplexVertex 2 i 0 + regularSimplexVertex 2 j 0 := by
      intro i j
      rw [luDarmofalEdgeDir_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      have hsq : √(((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1))) = 1 := by
        norm_num [Nat.cast_ofNat]
      rw [hsq, one_mul]
    simp_rw [hdelta, hw1, hw2, hedge]
    have hsum_v : ∑ i : Fin 3,
        ((5 / 72 : ℝ) * (2 * regularSimplexVertex 2 i 0) ^ 6 +
          (5 / 72 : ℝ) * (2 * regularSimplexVertex 2 i 0) ^ 6) = 55 / 6 := by
      rw [Fin.sum_univ_three]
      obtain ⟨hv0, hv1, hv2⟩ := regularSimplexVertex_two_coord_zero
      rw [hv0, hv1, hv2]
      norm_num
    have hsum_e : ∑ p : { p : Fin 3 × Fin 3 // p.2 < p.1 },
        ((1 / 72 : ℝ) *
            (2 * (regularSimplexVertex 2 p.val.1 0 + regularSimplexVertex 2 p.val.2 0)) ^ 6 +
          (1 / 72 : ℝ) *
            (2 * (regularSimplexVertex 2 p.val.1 0 + regularSimplexVertex 2 p.val.2 0)) ^ 6) =
        11 / 6 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.2 < p.1)
        (fun _ ↦ by simp)
        (fun p : Fin 3 × Fin 3 ↦
          (1 / 72 : ℝ) * (2 * (regularSimplexVertex 2 p.1 0 + regularSimplexVertex 2 p.2 0)) ^ 6 +
            (1 / 72 : ℝ) *
              (2 * (regularSimplexVertex 2 p.1 0 + regularSimplexVertex 2 p.2 0)) ^ 6)]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three]
      obtain ⟨hv0, hv1, hv2⟩ := regularSimplexVertex_two_coord_zero
      rw [hv0, hv1, hv2]
      norm_num
    rw [hsum_v, hsum_e]
    norm_num
  linarith [integral_coord_zero_pow_six_two]

end PaperLib.Quadrature

end
