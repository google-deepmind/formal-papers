module

public import PaperLib.Algebra.Group.DjokovicPolynomial
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.FunctionalEquation.Multiadditive
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Algebra.Group.ForwardDiff

/-!
# Polynomial Classification for Linear-Form Functional Equations

This module develops bivariate shift-difference calculus and the polynomial classification theorem
for continuous complex-valued solutions of linear-form functional equations on `ℝ`:

1. *Bivariate shift-difference calculus* (`GroupPolynomial`):
   The multi-step bivariate shift-difference operator `GroupPolynomial.diffPairList` along a list
   of increment pairs in `R × R`, its linearity and coordinate-annihilation rules
   (`GroupPolynomial.diffPairList_fst_eq_zero_of_mem`,
   `GroupPolynomial.diffPairList_snd_eq_zero_of_mem`), intertwining with linear forms
   (`GroupPolynomial.diffPairList_linearForm`), and the algebraic finite-difference theorem
   (`GroupPolynomial.fwdDiff_iter_succ_eq_zero_of_sum_linearForm_eq_add`) showing that any
   solution of
   $$\sum_{j=0}^{n-1} \psi_j(a_j u + b_j v) = A(u) + B(v)$$
   over a field `F` with nonvanishing coefficients and pairwise linearly independent forms
   (`a_i b_j ≠ a_j b_i` for `i ≠ j`) satisfies `Δ_[h₀]^[n + 1] (ψ j) y = 0` for all `j, y, h₀`.
2. *Continuous real-to-complex polynomial classification* (`Real`):
   Classification of continuous generalized polynomials `f : ℝ → ℂ` of degree at most `n` as
   complex polynomials `P : Polynomial ℂ` of `natDegree ≤ n`
   (`Real.exists_polynomial_natDegree_le_of_isGeneralizedPolynomialOfDegLe`), the iterated
   forward-difference corollary
   (`Real.exists_polynomial_natDegree_le_of_continuous_fwdDiff_iter_eq_zero`), and the full
   polynomial classification for continuous solutions of `∑ j, ψ j (a j * u + b j * v) = A u + B v`
   (`Real.exists_polynomial_natDegree_le_of_sum_linearForm_eq_add`,
   `Real.exists_polynomial_natDegree_le_add_of_sum_linearForm_eq_add`).
3. *Positive and sharpness witnesses* (`Real`):
   Concrete non-degenerate quadratic witness (`Real.linearFormPolynomial_positive_witness`) and
   exponential sharpness witness (`Real.linearFormPolynomial_sharpness_witness`,
   `Real.linearFormPolynomial_sharpness_witness_of_det_eq`) showing necessity of pairwise
   non-proportionality `a_i b_j ≠ a_j b_i`.

## Main declarations

* `GroupPolynomial.diffPairList`, `GroupPolynomial.diffPairList_nil`,
  `GroupPolynomial.diffPairList_cons`, `GroupPolynomial.diffPairList_zero`,
  `GroupPolynomial.diffPairList_add`, `GroupPolynomial.diffPairList_sub`,
  `GroupPolynomial.diffPairList_finset_sum`: bivariate shift-difference operator along a list of
  pairs and its algebraic linearity laws.
* `GroupPolynomial.diffPairList_fst_eq_zero_of_mem`,
  `GroupPolynomial.diffPairList_snd_eq_zero_of_mem`, `GroupPolynomial.diffPairList_linearForm`,
  `GroupPolynomial.fwdDiffList_eq_zero_of_zero_mem`,
  `GroupPolynomial.fwdDiff_iter_succ_eq_zero_of_sum_linearForm_eq_add`: univariate projection,
  linear-form intertwining, and `(n + 1)`-st forward-difference annihilation.
* `Real.exists_polynomial_natDegree_le_of_isGeneralizedPolynomialOfDegLe`,
  `Real.exists_polynomial_natDegree_le_of_continuous_fwdDiff_iter_eq_zero`,
  `Real.exists_polynomial_natDegree_le_of_sum_linearForm_eq_add`,
  `Real.exists_polynomial_natDegree_le_add_of_sum_linearForm_eq_add`: polynomial representation of
  continuous real-to-complex generalized polynomials and linear-form functional-equation solutions.
* `Real.not_exists_polynomial_eval_complex_exp`, `Real.linearFormPolynomial_positive_witness`,
  `Real.linearFormPolynomial_sharpness_witness`,
  `Real.linearFormPolynomial_sharpness_witness_of_det_eq`: domain-authentic positive and negative
  witnesses.

## References

* Gennadiy Feldman, *On the Li--Zheng theorem*, arXiv:2404.10916 (2024) (source licensed under
  CC0 1.0).
-/

@[expose] public section

section BivariateShiftDifference

open Finset
open scoped fwdDiff

namespace GroupPolynomial

/-- Bivariate multi-step forward shift-difference operator along a list of increment pairs
`L : List (R × R)` acting on functions `Φ : R × R → M`:
`diffPairList [] Φ = Φ` and
`diffPairList ((p, q) :: L) Φ (u, v) = diffPairList L Φ (u + p, v + q) - diffPairList L Φ (u, v)`.
-/
def diffPairList {R M : Type*} [CommRing R] [AddCommGroup M] :
    List (R × R) → (R × R → M) → (R × R → M)
  | [], Φ => Φ
  | (p, q) :: L, Φ => fun (u, v) ↦ diffPairList L Φ (u + p, v + q) - diffPairList L Φ (u, v)

/-- Evaluating `GroupPolynomial.diffPairList` along the empty list leaves `Φ` unchanged. -/
@[simp, grind =]
theorem diffPairList_nil {R M : Type*} [CommRing R] [AddCommGroup M] (Φ : R × R → M) :
    diffPairList ([] : List (R × R)) Φ = Φ := rfl

/-- Evaluating `GroupPolynomial.diffPairList` along `(p, q) :: L` at `(u, v)` computes the
bivariate forward difference `diffPairList L Φ (u + p, v + q) - diffPairList L Φ (u, v)`. -/
@[simp, grind =]
theorem diffPairList_cons {R M : Type*} [CommRing R] [AddCommGroup M]
    (p q : R) (L : List (R × R)) (Φ : R × R → M) (u v : R) :
    diffPairList ((p, q) :: L) Φ (u, v) =
      diffPairList L Φ (u + p, v + q) - diffPairList L Φ (u, v) := rfl

/-- `GroupPolynomial.diffPairList` vanishes on the identically zero bivariate function. -/
@[simp, grind =]
theorem diffPairList_zero {R M : Type*} [CommRing R] [AddCommGroup M] (L : List (R × R)) :
    diffPairList L (0 : R × R → M) = 0 := by
  induction L with
  | nil => rfl
  | cons pq L ih =>
    rcases pq with ⟨p, q⟩
    ext ⟨u, v⟩
    simp [ih]

/-- `GroupPolynomial.diffPairList` distributes over pointwise addition of bivariate functions. -/
@[simp, grind =]
theorem diffPairList_add {R M : Type*} [CommRing R] [AddCommGroup M]
    (L : List (R × R)) (Φ Ψ : R × R → M) :
    diffPairList L (Φ + Ψ) = diffPairList L Φ + diffPairList L Ψ := by
  induction L with
  | nil => rfl
  | cons pq L ih =>
    rcases pq with ⟨p, q⟩
    ext ⟨u, v⟩
    simp only [diffPairList_cons, Pi.add_apply, ih]
    abel

/-- `GroupPolynomial.diffPairList` distributes over pointwise subtraction of bivariate functions.
-/
@[simp, grind =]
theorem diffPairList_sub {R M : Type*} [CommRing R] [AddCommGroup M]
    (L : List (R × R)) (Φ Ψ : R × R → M) :
    diffPairList L (Φ - Ψ) = diffPairList L Φ - diffPairList L Ψ := by
  induction L with
  | nil => rfl
  | cons pq L ih =>
    rcases pq with ⟨p, q⟩
    ext ⟨u, v⟩
    simp only [diffPairList_cons, Pi.sub_apply, ih]
    abel

/-- `GroupPolynomial.diffPairList` commutes with finite sums of bivariate functions. -/
theorem diffPairList_finset_sum {R M ι : Type*} [CommRing R] [AddCommGroup M]
    (L : List (R × R)) (s : Finset ι) (Φ : ι → R × R → M) :
    diffPairList L (∑ j ∈ s, Φ j) = ∑ j ∈ s, diffPairList L (Φ j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, diffPairList_add, ih, sum_insert hj]

/-- Intertwining between `GroupPolynomial.diffPairList` and `TauCeti.fwdDiffList` on linear forms
`(u, v) ↦ ψ (a * u + b * v)`. -/
theorem diffPairList_linearForm {R M : Type*} [CommRing R] [AddCommGroup M]
    (L : List (R × R)) (a b : R) (ψ : R → M) (u v : R) :
    diffPairList L (fun uv : R × R ↦ ψ (a * uv.1 + b * uv.2)) (u, v) =
      TauCeti.fwdDiffList (L.map (fun pq ↦ a * pq.1 + b * pq.2)) ψ (a * u + b * v) := by
  induction L generalizing u v with
  | nil => simp
  | cons pq L ih =>
    rcases pq with ⟨p, q⟩
    rw [diffPairList_cons, ih (u + p) (v + q), ih u v, List.map_cons, TauCeti.fwdDiffList_cons,
      fwdDiff_apply]
    have hlin : a * (u + p) + b * (v + q) = a * u + b * v + (a * p + b * q) := by ring
    rw [hlin]

/-- If `0` belongs to the increment list `hs`, then `TauCeti.fwdDiffList hs ψ = 0`. -/
theorem fwdDiffList_eq_zero_of_zero_mem {R M : Type*} [AddCommMonoid R] [AddCommGroup M]
    {hs : List R} (ψ : R → M) (h0 : (0 : R) ∈ hs) :
    TauCeti.fwdDiffList hs ψ = 0 := by
  induction hs with
  | nil => cases h0
  | cons h tl ih =>
    rw [TauCeti.fwdDiffList_cons]
    rcases List.mem_cons.mp h0 with rfl | htl
    · rw [fwdDiff_zero_left]
    · rw [ih htl, fwdDiff_zero_right]

/-- If `L` contains a vertical increment `(0, q)`, then `GroupPolynomial.diffPairList L` annihilates
any function `(u, v) ↦ A u` depending only on the first coordinate. -/
theorem diffPairList_fst_eq_zero_of_mem {R M : Type*} [CommRing R] [AddCommGroup M]
    {L : List (R × R)} (A : R → M) (h : ∃ q : R, ((0 : R), q) ∈ L) :
    diffPairList L (fun uv : R × R ↦ A uv.1) = 0 := by
  obtain ⟨q, hq⟩ := h
  ext ⟨u, v⟩
  have hfun : (fun uv : R × R ↦ A uv.1) = fun uv : R × R ↦ A (1 * uv.1 + 0 * uv.2) := by
    ext ⟨x, y⟩
    simp
  rw [hfun, diffPairList_linearForm]
  have hmem : (0 : R) ∈ L.map (fun pq ↦ (1 : R) * pq.1 + 0 * pq.2) :=
    List.mem_map.mpr ⟨(0, q), hq, by ring⟩
  rw [fwdDiffList_eq_zero_of_zero_mem A hmem, Pi.zero_apply, Pi.zero_apply]

/-- If `L` contains a horizontal increment `(p, 0)`, then `GroupPolynomial.diffPairList L`
annihilates any function `(u, v) ↦ B v` depending only on the second coordinate. -/
theorem diffPairList_snd_eq_zero_of_mem {R M : Type*} [CommRing R] [AddCommGroup M]
    {L : List (R × R)} (B : R → M) (h : ∃ p : R, (p, (0 : R)) ∈ L) :
    diffPairList L (fun uv : R × R ↦ B uv.2) = 0 := by
  obtain ⟨p, hp⟩ := h
  ext ⟨u, v⟩
  have hfun : (fun uv : R × R ↦ B uv.2) = fun uv : R × R ↦ B (0 * uv.1 + 1 * uv.2) := by
    ext ⟨x, y⟩
    simp
  rw [hfun, diffPairList_linearForm]
  have hmem : (0 : R) ∈ L.map (fun pq ↦ (0 : R) * pq.1 + 1 * pq.2) :=
    List.mem_map.mpr ⟨(p, 0), hp, by ring⟩
  rw [fwdDiffList_eq_zero_of_zero_mem B hmem, Pi.zero_apply, Pi.zero_apply]

/-- **Algebraic finite-difference annihilation for linear-form functional equations**: if
`∑ j : Fin n, ψ j (a j * u + b j * v) = A u + B v` over a field `F` where every `a j ≠ 0`,
`b j ≠ 0`, and `a i * b j ≠ a j * b i` for all `i ≠ j`, then every `(n + 1)`-st forward difference
`Δ_[h₀]^[n + 1] (ψ j) y` vanishes identically. -/
theorem fwdDiff_iter_succ_eq_zero_of_sum_linearForm_eq_add
    {F M : Type*} [Field F] [AddCommGroup M] {n : ℕ} {a b : Fin n → F}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hdet : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    (ψ : Fin n → F → M) (A B : F → M)
    (h : ∀ u v : F, ∑ j : Fin n, ψ j (a j * u + b j * v) = A u + B v)
    (j : Fin n) (y h₀ : F) : Δ_[h₀]^[n + 1] (ψ j) y = 0 := by
  classical
  let pairOf : Fin n → F × F := fun k ↦
    (-b k * (h₀ / (a k * b j - a j * b k)), a k * (h₀ / (a k * b j - a j * b k)))
  let tail : List (F × F) := (univ.erase j).toList.map pairOf
  let L : List (F × F) := (h₀ / a j, 0) :: (0, h₀ / b j) :: tail
  have hlen : L.length = n + 1 := by
    have hpos : 0 < n := j.pos
    have hcard : (univ.erase j).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    dsimp [L, tail]
    rw [List.length_map, Finset.length_toList, hcard]
    omega
  have hmap_j : L.map (fun pq ↦ a j * pq.1 + b j * pq.2) = List.replicate (n + 1) h₀ := by
    refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map, hlen], fun x hx ↦ ?_⟩
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hpq with rfl | hpq'
    · rw [mul_div_cancel₀ h₀ (ha j), mul_zero, add_zero]
    · rcases List.mem_cons.mp hpq' with rfl | hpq''
      · rw [mul_zero, zero_add, mul_div_cancel₀ h₀ (hb j)]
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpq''
        have hne : k ≠ j := (mem_erase.mp (mem_toList.mp hk)).1
        have hd : a k * b j - a j * b k ≠ 0 := sub_ne_zero.mpr (hdet k j hne)
        have halg : a j * (-b k * (h₀ / (a k * b j - a j * b k))) +
            b j * (a k * (h₀ / (a k * b j - a j * b k))) =
            (a k * b j - a j * b k) * (h₀ / (a k * b j - a j * b k)) := by ring
        rw [halg, mul_div_cancel₀ h₀ hd]
  have hterm_j : diffPairList L (fun uv : F × F ↦ ψ j (a j * uv.1 + b j * uv.2)) (y / a j, 0) =
      Δ_[h₀]^[n + 1] (ψ j) y := by
    rw [diffPairList_linearForm, hmap_j, TauCeti.fwdDiffList_replicate,
      mul_div_cancel₀ y (ha j), mul_zero, add_zero]
  have hterm_ne : ∀ k : Fin n, k ≠ j →
      diffPairList L (fun uv : F × F ↦ ψ k (a k * uv.1 + b k * uv.2)) (y / a j, 0) = 0 := by
    intro k hkj
    rw [diffPairList_linearForm]
    have hmem_tail : pairOf k ∈ tail :=
      List.mem_map.mpr ⟨k, mem_toList.mpr (mem_erase.mpr ⟨hkj, mem_univ k⟩), rfl⟩
    have hmem_L : pairOf k ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem_tail)
    have hmem_zero : (0 : F) ∈ L.map (fun pq ↦ a k * pq.1 + b k * pq.2) :=
      List.mem_map.mpr ⟨pairOf k, hmem_L, by dsimp [pairOf]; ring⟩
    rw [fwdDiffList_eq_zero_of_zero_mem (ψ k) hmem_zero, Pi.zero_apply]
  have hfun : (∑ k : Fin n, fun uv : F × F ↦ ψ k (a k * uv.1 + b k * uv.2)) =
      (fun uv : F × F ↦ A uv.1) + (fun uv : F × F ↦ B uv.2) := by
    ext ⟨u, v⟩
    simp only [Finset.sum_apply, Pi.add_apply]
    exact h u v
  have hdiff := congr_fun (congr_arg (diffPairList L) hfun) (y / a j, 0)
  rw [diffPairList_finset_sum, Finset.sum_apply, sum_eq_single j] at hdiff
  · have hA : diffPairList L (fun uv : F × F ↦ A uv.1) = 0 :=
      diffPairList_fst_eq_zero_of_mem A ⟨h₀ / b j, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    have hB : diffPairList L (fun uv : F × F ↦ B uv.2) = 0 :=
      diffPairList_snd_eq_zero_of_mem B ⟨h₀ / a j, List.mem_cons_self ..⟩
    rw [hterm_j, diffPairList_add, Pi.add_apply, hA, hB, Pi.zero_apply, add_zero] at hdiff
    exact hdiff
  · intro k _ hkj
    exact hterm_ne k hkj
  · intro hjmem
    exact absurd (mem_univ j) hjmem

end GroupPolynomial

end BivariateShiftDifference

section RealComplexPolynomial

open Finset Polynomial
open scoped fwdDiff

namespace Real

private lemma isMultiadditive_re_multilinear {p : ℕ}
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin p ↦ ℝ) ℂ) :
    GroupPolynomial.IsMultiadditive (fun h : Fin p → ℝ ↦ (a h).re) := by
  rw [GroupPolynomial.isMultiadditive_iff]
  intro v i x y
  rw [a.map_update_add, Complex.add_re]

private lemma isMultiadditive_im_multilinear {p : ℕ}
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin p ↦ ℝ) ℂ) :
    GroupPolynomial.IsMultiadditive (fun h : Fin p → ℝ ↦ (a h).im) := by
  rw [GroupPolynomial.isMultiadditive_iff]
  intro v i x y
  rw [a.map_update_add, Complex.add_im]

private lemma evalDiag_eq_mul_ofReal_pow_of_continuous {p : ℕ}
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin p ↦ ℝ) ℂ) (hc : Continuous a) (y : ℝ) :
    a.evalDiag y = a (fun _ ↦ 1) * (y : ℂ) ^ p := by
  have hre := isMultiadditive_eq_mul_prod_of_continuous (isMultiadditive_re_multilinear a)
    (Complex.continuous_re.comp hc) (fun _ ↦ y)
  have him := isMultiadditive_eq_mul_prod_of_continuous (isMultiadditive_im_multilinear a)
    (Complex.continuous_im.comp hc) (fun _ ↦ y)
  simp only [prod_const, card_univ, Fintype.card_fin] at hre him
  rw [MultilinearMap.evalDiag_apply, ← Complex.ofReal_pow]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact hre
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact him

private lemma continuous_finset_sum_fun {α X β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset α) (f : α → X → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_fwdDiffList_ofFn_zero {m : ℕ} {f : ℝ → ℂ} (hc : Continuous f) :
    Continuous (fun h : Fin m → ℝ ↦ TauCeti.fwdDiffList (List.ofFn h) f 0) := by
  have heq : (fun h : Fin m → ℝ ↦ TauCeti.fwdDiffList (List.ofFn h) f 0) =
      fun h : Fin m → ℝ ↦ ∑ s : Finset (Fin m), (-1 : ℤ) ^ (m - s.card) • f (∑ i ∈ s, h i) := by
    ext h
    rw [TauCeti.fwdDiffList_ofFn_eq_sum_finset]
    simp only [zero_add]
  rw [heq]
  refine continuous_finset_sum_fun univ _ fun s _ ↦ ?_
  exact (hc.comp (continuous_finset_sum_fun s _ fun i _ ↦ continuous_apply i)).const_smul _

/-- Every continuous generalized polynomial `f : ℝ → ℂ` of degree at most `n` coincides on `ℝ` with
the evaluation of a complex polynomial `P : Polynomial ℂ` of `natDegree ≤ n`. -/
theorem exists_polynomial_natDegree_le_of_isGeneralizedPolynomialOfDegLe {n : ℕ} {f : ℝ → ℂ}
    (hc : Continuous f) (hf : PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDegLe n f) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ y : ℝ, f y = P.eval (y : ℂ) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a₀, ha₀⟩ := PaperLib.GroupPolynomial.isGeneralizedPolynomialOfDegLe_zero_iff.mp hf
    exact ⟨Polynomial.C a₀, (Polynomial.natDegree_C a₀).le, fun y ↦ by simp [ha₀ y]⟩
  | succ d ih =>
    obtain ⟨a₀, a, ha_symm, hfeq⟩ := hf
    let j_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    let a_top : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (d + 1) ↦ ℝ) ℂ := a j_top
    have hdiff : ∀ h : Fin (d + 1) → ℝ,
        TauCeti.fwdDiffList (List.ofFn h) f 0 = ((d + 1).factorial : ℂ) * a_top h := by
      intro h
      have hfun : f = (fun _ : ℝ ↦ a₀) + ∑ j : Fin (d + 1), (a j).evalDiag := by
        ext y
        simp only [Pi.add_apply, Finset.sum_apply, hfeq y]
      let hlin : (ℝ → ℂ) →ₗ[ℤ] (ℝ → ℂ) := GroupPolynomial.fwdDiffListLinearMap ℤ (List.ofFn h)
      have h0 := congr_fun (congr_arg hlin hfun) 0
      simp only [hlin, GroupPolynomial.fwdDiffListLinearMap_apply, map_add, map_sum,
        Pi.add_apply, Finset.sum_apply] at h0
      have hconst : TauCeti.fwdDiffList (List.ofFn h) (fun _ : ℝ ↦ a₀) 0 = 0 := by
        rw [TauCeti.fwdDiffList_const_of_ne_nil
          (List.ne_nil_of_length_eq_add_one List.length_ofFn), Pi.zero_apply]
      have hsum : (∑ j : Fin (d + 1), TauCeti.fwdDiffList (List.ofFn h) (a j).evalDiag 0) =
          ((d + 1).factorial : ℂ) * a_top h := by
        rw [sum_eq_single j_top]
        · rw [(ha_symm j_top).fwdDiffList_ofFn_evalDiag h 0, nsmul_eq_mul]
        · intro j _ hne
          have hilt : j.val + 1 < d + 1 := by
            have hne_val : j.val ≠ d := fun heq ↦ hne (Fin.ext heq)
            omega
          exact (a j).fwdDiffList_ofFn_evalDiag_eq_zero_of_lt hilt h 0
        · intro hjmem
          exact absurd (mem_univ j_top) hjmem
      rw [h0, hconst, zero_add, hsum]
    have hfac_ne : ((d + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
    have ha_top_eq : (a_top : (Fin (d + 1) → ℝ) → ℂ) =
        fun h ↦ ((d + 1).factorial : ℂ)⁻¹ * TauCeti.fwdDiffList (List.ofFn h) f 0 := by
      ext h
      rw [hdiff h, inv_mul_cancel_left₀ hfac_ne]
    have ha_top_cont : Continuous (a_top : (Fin (d + 1) → ℝ) → ℂ) := by
      rw [ha_top_eq]
      exact continuous_const.mul (continuous_fwdDiffList_ofFn_zero hc)
    let c : ℂ := a_top (fun _ ↦ 1)
    have ha_top_diag : ∀ y : ℝ, a_top.evalDiag y = c * (y : ℂ) ^ (d + 1) :=
      evalDiag_eq_mul_ofReal_pow_of_continuous a_top ha_top_cont
    let g : ℝ → ℂ := fun y ↦ f y - c * (y : ℂ) ^ (d + 1)
    have hgc : Continuous g :=
      hc.sub (continuous_const.mul (Complex.continuous_ofReal.pow (d + 1)))
    have hg_gen : PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDegLe d g := by
      refine ⟨a₀, fun j ↦ a j.castSucc, fun j ↦ ha_symm j.castSucc, fun y ↦ ?_⟩
      dsimp only [g]
      rw [← ha_top_diag y, hfeq y, Fin.sum_univ_castSucc]
      have hlast : a (Fin.last d) = a_top := rfl
      rw [hlast, ← add_assoc, add_sub_cancel_right]
    obtain ⟨Q, hQdeg, hQeq⟩ := ih hgc hg_gen
    refine ⟨Q + Polynomial.C c * Polynomial.X ^ (d + 1), ?_, fun y ↦ ?_⟩
    · have hterm_deg : (Polynomial.C c * Polynomial.X ^ (d + 1)).natDegree ≤ d + 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_X_pow (R := ℂ) (d + 1)).le
      exact (Polynomial.natDegree_add_le Q _).trans (max_le (hQdeg.trans (Nat.le_succ d)) hterm_deg)
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← hQeq y, g]
      ring

/-- Every continuous function `f : ℝ → ℂ` whose `(n + 1)`-st forward differences vanish everywhere
coincides on `ℝ` with the evaluation of a complex polynomial `P : Polynomial ℂ` of `natDegree ≤ n`.
-/
theorem exists_polynomial_natDegree_le_of_continuous_fwdDiff_iter_eq_zero {n : ℕ} {f : ℝ → ℂ}
    (hc : Continuous f) (hf : ∀ y h : ℝ, Δ_[h]^[n + 1] f y = 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ y : ℝ, f y = P.eval (y : ℂ) :=
  exists_polynomial_natDegree_le_of_isGeneralizedPolynomialOfDegLe hc
    (((PaperLib.GroupPolynomial.djokovic_succ_tfae n f).out 1 4).mp hf)

/-- **Polynomial classification for linear-form functional equations**: if `a b : Fin n → ℝ` satisfy
`a j ≠ 0`, `b j ≠ 0`, and `a i * b j ≠ a j * b i` for all `i ≠ j`, and functions
`ψ : Fin n → ℝ → ℂ`, `A B : ℝ → ℂ` with each `ψ j` continuous satisfy
`∑ j : Fin n, ψ j (a j * u + b j * v) = A u + B v`, then each `ψ j` coincides on `ℝ` with a complex
polynomial of `natDegree ≤ n`. -/
theorem exists_polynomial_natDegree_le_of_sum_linearForm_eq_add
    {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hdet : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    {ψ : Fin n → ℝ → ℂ} {A B : ℝ → ℂ}
    (hψc : ∀ j, Continuous (ψ j))
    (h : ∀ u v : ℝ, ∑ j : Fin n, ψ j (a j * u + b j * v) = A u + B v) :
    ∀ j : Fin n, ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ y : ℝ, ψ j y = P.eval (y : ℂ) :=
  fun j ↦ exists_polynomial_natDegree_le_of_continuous_fwdDiff_iter_eq_zero (hψc j)
    (GroupPolynomial.fwdDiff_iter_succ_eq_zero_of_sum_linearForm_eq_add ha hb hdet ψ A B h j)

/-- Under the hypotheses of `Real.exists_polynomial_natDegree_le_of_sum_linearForm_eq_add`, the
right-hand side functions `A` and `B` also coincide on `ℝ` with complex polynomials of
`natDegree ≤ n`. -/
theorem exists_polynomial_natDegree_le_add_of_sum_linearForm_eq_add
    {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hdet : ∀ i j, i ≠ j → a i * b j ≠ a j * b i)
    {ψ : Fin n → ℝ → ℂ} {A B : ℝ → ℂ}
    (hψc : ∀ j, Continuous (ψ j))
    (h : ∀ u v : ℝ, ∑ j : Fin n, ψ j (a j * u + b j * v) = A u + B v) :
    (∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ u : ℝ, A u = P.eval (u : ℂ)) ∧
      (∃ Q : Polynomial ℂ, Q.natDegree ≤ n ∧ ∀ v : ℝ, B v = Q.eval (v : ℂ)) := by
  have hψ := exists_polynomial_natDegree_le_of_sum_linearForm_eq_add ha hb hdet hψc h
  choose P hPdeg hPeq using hψ
  refine ⟨⟨(∑ j : Fin n, (P j).comp (Polynomial.C (a j : ℂ) * Polynomial.X)) -
      Polynomial.C (B 0), ?_, fun u ↦ ?_⟩,
    ⟨(∑ j : Fin n, (P j).comp (Polynomial.C (b j : ℂ) * Polynomial.X)) -
      Polynomial.C (A 0), ?_, fun v ↦ ?_⟩⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine Polynomial.natDegree_sum_le_of_forall_le univ _ fun j _ ↦ ?_
    have hlin : (Polynomial.C (a j : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Polynomial.natDegree_comp_le).trans
      ((Nat.mul_le_mul_left _ hlin).trans (by simpa using hPdeg j))
  · have hu := h u 0
    simp only [mul_zero, add_zero, hPeq] at hu
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Complex.ofReal_mul]
    exact eq_sub_of_add_eq hu.symm
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine Polynomial.natDegree_sum_le_of_forall_le univ _ fun j _ ↦ ?_
    have hlin : (Polynomial.C (b j : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Polynomial.natDegree_comp_le).trans
      ((Nat.mul_le_mul_left _ hlin).trans (by simpa using hPdeg j))
  · have hv := h 0 v
    simp only [mul_zero, zero_add, hPeq] at hv
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Complex.ofReal_mul]
    exact eq_sub_of_add_eq (add_comm (A 0) (B v) ▸ hv.symm)

end Real

end RealComplexPolynomial

section LinearFormPolynomialWitnesses

open Finset Polynomial
open scoped fwdDiff

namespace Real

private lemma fwdDiff_iter_complex_exp_ofReal (k : ℕ) (y : ℝ) :
    Δ_[(1 : ℝ)]^[k] (fun t : ℝ ↦ Complex.exp (t : ℂ)) y =
      (Complex.exp 1 - 1) ^ k * Complex.exp (y : ℂ) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff_apply, ih (y + 1), ih y]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.exp_add]
    ring

/-- The complex exponential `y ↦ Complex.exp (y : ℂ)` does not agree on `ℝ` with the evaluation
of any complex polynomial `P : Polynomial ℂ`. -/
theorem not_exists_polynomial_eval_complex_exp :
    ¬ ∃ P : Polynomial ℂ, ∀ y : ℝ, Complex.exp (y : ℂ) = P.eval (y : ℂ) := by
  rintro ⟨P, hP⟩
  let n : ℕ := P.natDegree + 1
  have hexp : Δ_[(1 : ℝ)]^[n] (fun t : ℝ ↦ Complex.exp (t : ℂ)) 0 = (Complex.exp 1 - 1) ^ n := by
    rw [fwdDiff_iter_complex_exp_ofReal, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  have hpoly : Δ_[(1 : ℝ)]^[n] (fun t : ℝ ↦ P.eval (t : ℂ)) 0 = 0 := by
    have hfun : (fun t : ℝ ↦ P.eval (t : ℂ)) =
        ∑ i ∈ range n, fun t : ℝ ↦ P.coeff i * (t : ℂ) ^ i := by
      ext t
      simp only [Finset.sum_apply]
      exact P.eval_eq_sum_range (t : ℂ)
    rw [hfun, fwdDiff_iter_finsetSum, Finset.sum_apply]
    refine sum_eq_zero fun i hi ↦ ?_
    have hcomp : (fun t : ℝ ↦ P.coeff i * (t : ℂ) ^ i) =
        P.coeff i • ((fun z : ℂ ↦ z ^ i) ∘ Complex.ofRealHom.toAddMonoidHom) := rfl
    have h1 : (Complex.ofRealHom.toAddMonoidHom 1 : ℂ) = 1 := Complex.ofReal_one
    have h0 : (Complex.ofRealHom.toAddMonoidHom 0 : ℂ) = 0 := Complex.ofReal_zero
    rw [hcomp, fwdDiff_iter_const_smul, fwdDiff_iter_comp_addMonoidHom]
    simp only [Pi.smul_apply, Function.comp_apply, h1, h0, TauCeti.fwdDiff_iter_pow_apply_zero]
    rw [Nat.stirlingSecond_eq_zero_of_lt (mem_range.mp hi)]
    simp
  have heq : (Complex.exp 1 - 1) ^ n = 0 := by
    rw [← hexp, (funext hP : (fun t : ℝ ↦ Complex.exp (t : ℂ)) = fun t : ℝ ↦ P.eval (t : ℂ)),
      hpoly]
  have hne : Complex.exp 1 - 1 ≠ 0 := by
    intro hzero
    have hre := congr_arg Complex.re hzero
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re, ← Complex.ofReal_one,
      Complex.exp_ofReal_re] at hre
    have hlt : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
    linarith
  exact pow_ne_zero n hne heq

/-- Concrete non-degenerate positive witness for
`Real.exists_polynomial_natDegree_le_of_sum_linearForm_eq_add`: for `n = 2`, `a = ![1, 1]`,
`b = ![1, -1]`, `ψ j y = (y : ℂ) ^ 2`, `A u = 2 * (u : ℂ) ^ 2`, and `B v = 2 * (v : ℂ) ^ 2`, all
hypotheses hold and `ψ j` is represented by `Polynomial.X ^ 2` of `natDegree ≤ 2`. -/
theorem linearFormPolynomial_positive_witness :
    (∀ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j ≠ 0) ∧
    (∀ j : Fin 2, (![1, -1] : Fin 2 → ℝ) j ≠ 0) ∧
    (∀ i j : Fin 2, i ≠ j →
      (![1, 1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j ≠
        (![1, 1] : Fin 2 → ℝ) j * (![1, -1] : Fin 2 → ℝ) i) ∧
    Continuous (fun y : ℝ ↦ (y : ℂ) ^ 2) ∧
    Continuous (fun u : ℝ ↦ 2 * (u : ℂ) ^ 2) ∧
    Continuous (fun v : ℝ ↦ 2 * (v : ℂ) ^ 2) ∧
    (∀ u v : ℝ,
      ∑ j : Fin 2,
        (((![1, 1] : Fin 2 → ℝ) j * u + (![1, -1] : Fin 2 → ℝ) j * v : ℝ) : ℂ) ^ 2 =
        2 * (u : ℂ) ^ 2 + 2 * (v : ℂ) ^ 2) ∧
    (∃ P : Polynomial ℂ, P.natDegree ≤ 2 ∧ ∀ y : ℝ, (y : ℂ) ^ 2 = P.eval (y : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  · exact Complex.continuous_ofReal.pow 2
  · exact continuous_const.mul (Complex.continuous_ofReal.pow 2)
  · exact continuous_const.mul (Complex.continuous_ofReal.pow 2)
  · intro u v
    rw [Fin.sum_univ_two]
    push_cast
    ring
  · refine ⟨Polynomial.X ^ 2, ?_, fun y ↦ by simp⟩
    simp

/-- Negative sharpness witness for `Real.exists_polynomial_natDegree_le_of_sum_linearForm_eq_add`:
when `a = ![1, 1]` and `b = ![1, 1]` (so `a 0 * b 1 = a 1 * b 0`), the continuous functions
`ψ₀ y = Complex.exp (y : ℂ)` and `ψ₁ y = -Complex.exp (y : ℂ)` satisfy
`∑ j : Fin 2, ψ j (a j * u + b j * v) = 0 + 0` with `A = B = 0`, while `ψ₀` is not equal on `ℝ`
to any complex polynomial. -/
theorem linearFormPolynomial_sharpness_witness :
    (∀ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j ≠ 0) ∧
    (∀ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j ≠ 0) ∧
    (![1, 1] : Fin 2 → ℝ) 0 * (![1, 1] : Fin 2 → ℝ) 1 =
      (![1, 1] : Fin 2 → ℝ) 1 * (![1, 1] : Fin 2 → ℝ) 0 ∧
    (∀ j : Fin 2,
      Continuous ((![fun y : ℝ ↦ Complex.exp (y : ℂ),
        fun y : ℝ ↦ -Complex.exp (y : ℂ)] : Fin 2 → ℝ → ℂ) j)) ∧
    Continuous (0 : ℝ → ℂ) ∧
    Continuous (0 : ℝ → ℂ) ∧
    (∀ u v : ℝ,
      ∑ j : Fin 2,
        (![fun y : ℝ ↦ Complex.exp (y : ℂ),
          fun y : ℝ ↦ -Complex.exp (y : ℂ)] : Fin 2 → ℝ → ℂ) j
          ((![1, 1] : Fin 2 → ℝ) j * u + (![1, 1] : Fin 2 → ℝ) j * v) =
        (0 : ℝ → ℂ) u + (0 : ℝ → ℂ) v) ∧
    ¬ ∃ P : Polynomial ℂ, ∀ y : ℝ, Complex.exp (y : ℂ) = P.eval (y : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, continuous_zero, continuous_zero, ?_,
    not_exists_polynomial_eval_complex_exp⟩
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num
  · norm_num
  · intro j
    fin_cases j
    · exact Complex.continuous_exp.comp Complex.continuous_ofReal
    · exact (Complex.continuous_exp.comp Complex.continuous_ofReal).neg
  · intro u v
    rw [Fin.sum_univ_two]
    simp

/-- Parametric sharpness witness for `a₀ * b₁ = a₁ * b₀` with `a₁ ≠ 0`: setting
`ψ₀ y = Complex.exp (y : ℂ)` and `ψ₁ y = -Complex.exp (((a₀ / a₁) * y : ℝ) : ℂ)` yields continuous
functions satisfying `ψ₀ (a₀ * u + b₀ * v) + ψ₁ (a₁ * u + b₁ * v) = 0 + 0` while `ψ₀` is not any
complex polynomial on `ℝ`. -/
theorem linearFormPolynomial_sharpness_witness_of_det_eq {a₀ b₀ a₁ b₁ : ℝ}
    (ha₁ : a₁ ≠ 0) (hdet : a₀ * b₁ = a₁ * b₀) :
    Continuous (fun y : ℝ ↦ Complex.exp (y : ℂ)) ∧
    Continuous (fun y : ℝ ↦ -Complex.exp (((a₀ / a₁) * y : ℝ) : ℂ)) ∧
    (∀ u v : ℝ,
      Complex.exp ((a₀ * u + b₀ * v : ℝ) : ℂ) +
        (-Complex.exp (((a₀ / a₁) * (a₁ * u + b₁ * v) : ℝ) : ℂ)) =
      (0 : ℝ → ℂ) u + (0 : ℝ → ℂ) v) ∧
    ¬ ∃ P : Polynomial ℂ, ∀ y : ℝ, Complex.exp (y : ℂ) = P.eval (y : ℂ) := by
  refine ⟨Complex.continuous_exp.comp Complex.continuous_ofReal,
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).neg,
    fun u v ↦ ?_, not_exists_polynomial_eval_complex_exp⟩
  have hlin : (a₀ / a₁) * (a₁ * u + b₁ * v) = a₀ * u + b₀ * v := by
    rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ ha₁, ← mul_assoc, div_mul_eq_mul_div, hdet,
      mul_div_cancel_left₀ _ ha₁]
  simp [hlin]

end Real

end LinearFormPolynomialWitnesses
