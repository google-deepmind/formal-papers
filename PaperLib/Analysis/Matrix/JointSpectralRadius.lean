module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Joint Spectral Radius and Simultaneous Upper-Triangularization of Complex Matrix Families

This module develops the joint spectral radius of finite matrix families over $\mathbb{C}$ under
standard Lean axioms:
1. **Word matrix products and finite-horizon maximal norms**: `Matrix.wordProd` for products along
   words in `List ι`, the finite-length supremum norm `Matrix.maxWordNorm`, submultiplicativity
   `Matrix.maxWordNorm_add_le`, and `Matrix.familyJointSpectralRadius` defined
   as the infimum of $(k + 1)$-th roots of `Matrix.maxWordNorm A (k + 1)`, together with upper
   bounds from exponential growth `Matrix.familyJointSpectralRadius_le_of_norm_bound`, lower
   bounds from eigenvectors and triangular diagonal entries, exponential growth bounds above the
   joint spectral radius `Matrix.exists_norm_wordProd_le_of_familyJointSpectralRadius_lt`, and
   similarity invariance `Matrix.familyJointSpectralRadius_conj`.
2. **Simultaneous upper-triangularization formula (Heil–Colella)**: for a family of upper-triangular
   matrices $U_i$ whose diagonal entries have modulus at most $\rho$, any monomial in diagonal and
   strictly upper-triangular parts with at least $|n|$ strictly upper-triangular factors vanishes,
   yielding `Matrix.exists_norm_wordProd_le_of_blockTriangular`, the exact diagonal supremum
   formula `Matrix.familyJointSpectralRadius_eq_iSup_diag_of_blockTriangular`, and the two-matrix
   specialization `Matrix.familyJointSpectralRadius_pair_eq_max`.

## Main declarations

- `Matrix.wordProd`, `Matrix.wordProd_nil`, `Matrix.wordProd_cons`,
  `Matrix.wordProd_singleton`, `Matrix.wordProd_append`, `Matrix.wordProd_replicate`,
  `Matrix.wordProd_conj`.
- `Matrix.maxWordNorm`, `Matrix.maxWordNorm_def`, `Matrix.maxWordNorm_nonneg`,
  `Matrix.norm_wordProd_ofFn_le_maxWordNorm`, `Matrix.norm_wordProd_le_maxWordNorm`,
  `Matrix.maxWordNorm_zero`, `Matrix.maxWordNorm_one`, `Matrix.maxWordNorm_add_le`,
  `Matrix.maxWordNorm_mul_le`.
- `Matrix.familyJointSpectralRadius`, `Matrix.familyJointSpectralRadius_def`,
  `Matrix.familyJointSpectralRadius_nonneg`,
  `Matrix.familyJointSpectralRadius_le_maxWordNorm_rpow`,
  `Matrix.familyJointSpectralRadius_le_maxWordNorm_one`,
  `Matrix.familyJointSpectralRadius_le_of_norm_bound`,
  `Matrix.le_familyJointSpectralRadius_of_eigenvector`,
  `Matrix.norm_diag_le_familyJointSpectralRadius_of_blockTriangular`,
  `Matrix.exists_norm_wordProd_le_of_familyJointSpectralRadius_lt`,
  `Matrix.familyJointSpectralRadius_conj`.
- `Matrix.exists_norm_wordProd_le_of_blockTriangular`,
  `Matrix.familyJointSpectralRadius_le_of_blockTriangular`,
  `Matrix.familyJointSpectralRadius_eq_iSup_diag_of_blockTriangular`,
  `Matrix.familyJointSpectralRadius_pair_eq_max`.

## Source correspondence

- `sec:an-matrix-jsr`: module overview
- `def:an-matrix-jsr-wordprod`: `Matrix.wordProd`, `Matrix.wordProd_nil`,
  `Matrix.wordProd_cons`, `Matrix.wordProd_singleton`, `Matrix.wordProd_append`,
  `Matrix.wordProd_replicate`, `Matrix.wordProd_conj`, `Matrix.maxWordNorm`,
  `Matrix.maxWordNorm_def`, `Matrix.maxWordNorm_nonneg`, `Matrix.norm_wordProd_ofFn_le_maxWordNorm`,
  `Matrix.norm_wordProd_le_maxWordNorm`, `Matrix.maxWordNorm_zero`, `Matrix.maxWordNorm_one`,
  `Matrix.maxWordNorm_add_le`, `Matrix.maxWordNorm_mul_le`, `Matrix.familyJointSpectralRadius`,
  `Matrix.familyJointSpectralRadius_def`, `Matrix.familyJointSpectralRadius_nonneg`,
  `Matrix.familyJointSpectralRadius_le_maxWordNorm_rpow`,
  `Matrix.familyJointSpectralRadius_le_maxWordNorm_one`
- `prop:an-matrix-jsr-bounds`: `Matrix.familyJointSpectralRadius_le_of_norm_bound`,
  `Matrix.le_familyJointSpectralRadius_of_eigenvector`,
  `Matrix.norm_diag_le_familyJointSpectralRadius_of_blockTriangular`,
  `Matrix.exists_norm_wordProd_le_of_familyJointSpectralRadius_lt`,
  `Matrix.familyJointSpectralRadius_conj`
- `thm:an-matrix-jsr-triangular`: `Matrix.exists_norm_wordProd_le_of_blockTriangular`,
  `Matrix.familyJointSpectralRadius_le_of_blockTriangular`,
  `Matrix.familyJointSpectralRadius_eq_iSup_diag_of_blockTriangular`,
  `Matrix.familyJointSpectralRadius_pair_eq_max`

## References

* Lenka Ptackova, Franco Vivaldi, *Bézier curves and the Takagi function*, arXiv:2401.16178
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped NNReal Matrix

namespace Matrix

/-! ### 1. Word Matrix Products, Finite-Horizon Norms, and Joint Spectral Radius -/

section WordProd

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix product of an indexed family `A : ι → Matrix n n ℂ` along a finite word
`w : List ι`, mapping the empty word to `1` and `i :: w` to `A i * wordProd A w`. -/
def wordProd (A : ι → Matrix n n ℂ) : List ι → Matrix n n ℂ
  | [] => 1
  | i :: w => A i * wordProd A w

/-- The word product of the empty word is the identity matrix. -/
@[simp, grind =]
theorem wordProd_nil (A : ι → Matrix n n ℂ) : wordProd A [] = 1 := rfl

/-- The word product of `i :: w` multiplies `A i` on the left of `wordProd A w`. -/
@[simp, grind =]
theorem wordProd_cons (A : ι → Matrix n n ℂ) (i : ι) (w : List ι) :
    wordProd A (i :: w) = A i * wordProd A w := rfl

/-- The word product of a singleton word `[i]` is `A i`. -/
@[grind =]
theorem wordProd_singleton (A : ι → Matrix n n ℂ) (i : ι) : wordProd A [i] = A i := by simp

/-- The word product is multiplicative under list concatenation. -/
@[simp, grind =]
theorem wordProd_append (A : ι → Matrix n n ℂ) (w₁ w₂ : List ι) :
    wordProd A (w₁ ++ w₂) = wordProd A w₁ * wordProd A w₂ := by
  induction w₁ with
  | nil => simp
  | cons i w₁ ih => simp [ih, Matrix.mul_assoc]

/-- The word product of a constant word `List.replicate k i` equals `A i ^ k`. -/
@[simp, grind =]
theorem wordProd_replicate (A : ι → Matrix n n ℂ) (i : ι) (k : ℕ) :
    wordProd A (List.replicate k i) = A i ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, wordProd_cons, ih, pow_succ']

/-- Conjugating every matrix in a family by a unit `S` conjugates every word product by `S`. -/
theorem wordProd_conj (A : ι → Matrix n n ℂ) (S : (Matrix n n ℂ)ˣ) (w : List ι) :
    wordProd (fun i ↦ (↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)) w =
      (↑(S⁻¹) : Matrix n n ℂ) * wordProd A w * (↑S : Matrix n n ℂ) := by
  induction w with
  | nil => simp [Matrix.mul_assoc]
  | cons i w ih =>
    rw [wordProd_cons, ih, wordProd_cons]
    calc
      ((↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)) *
          ((↑(S⁻¹) : Matrix n n ℂ) * wordProd A w * (↑S : Matrix n n ℂ)) =
          (↑(S⁻¹) : Matrix n n ℂ) *
            (A i * ((↑S : Matrix n n ℂ) * (↑(S⁻¹) : Matrix n n ℂ)) * wordProd A w) *
            (↑S : Matrix n n ℂ) := by simp [Matrix.mul_assoc]
      _ = (↑(S⁻¹) : Matrix n n ℂ) * (A i * wordProd A w) * (↑S : Matrix n n ℂ) := by simp

end WordProd

section JointSpectralRadiusDef

open scoped Matrix.Norms.Operator

variable {ι n : Type*} [Fintype ι] [Nonempty ι] [Fintype n] [DecidableEq n]

/-- The maximum $\ell^\infty$-operator norm of word products of length $k$ drawn from a finite
nonempty matrix family `A : ι → Matrix n n ℂ`. -/
def maxWordNorm (A : ι → Matrix n n ℂ) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : Fin k → ι ↦ ‖wordProd A (List.ofFn w)‖)

/-- Definitional equation for `Matrix.maxWordNorm`. -/
theorem maxWordNorm_def (A : ι → Matrix n n ℂ) (k : ℕ) :
    maxWordNorm A k =
      Finset.univ.sup' Finset.univ_nonempty (fun w : Fin k → ι ↦ ‖wordProd A (List.ofFn w)‖) := rfl

/-- `Matrix.maxWordNorm A k` is nonnegative for every word length $k$. -/
theorem maxWordNorm_nonneg (A : ι → Matrix n n ℂ) (k : ℕ) : 0 ≤ maxWordNorm A k := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (norm_nonneg _).trans
    (Finset.le_sup' (f := fun w : Fin k → ι ↦ ‖wordProd A (List.ofFn w)‖)
      (Finset.mem_univ (fun _ ↦ i₀)))

/-- The norm of `wordProd A (List.ofFn w)` is bounded by `maxWordNorm A k`. -/
theorem norm_wordProd_ofFn_le_maxWordNorm (A : ι → Matrix n n ℂ) {k : ℕ} (w : Fin k → ι) :
    ‖wordProd A (List.ofFn w)‖ ≤ maxWordNorm A k :=
  Finset.le_sup' (f := fun u : Fin k → ι ↦ ‖wordProd A (List.ofFn u)‖) (Finset.mem_univ w)

/-- The norm of `wordProd A w` for any list `w : List ι` is bounded by `maxWordNorm A w.length`. -/
theorem norm_wordProd_le_maxWordNorm (A : ι → Matrix n n ℂ) (w : List ι) :
    ‖wordProd A w‖ ≤ maxWordNorm A w.length := by
  convert norm_wordProd_ofFn_le_maxWordNorm A (fun i : Fin w.length ↦ w[i])
  exact List.ofFn_getElem.symm

/-- At length $0$, `maxWordNorm A 0` equals `‖(1 : Matrix n n ℂ)‖`. -/
@[simp]
theorem maxWordNorm_zero (A : ι → Matrix n n ℂ) : maxWordNorm A 0 = ‖(1 : Matrix n n ℂ)‖ := by
  simp [maxWordNorm]

/-- At length $1$, `maxWordNorm A 1` is the maximum norm of a single matrix `A i`. -/
theorem maxWordNorm_one (A : ι → Matrix n n ℂ) :
    maxWordNorm A 1 = Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ‖A i‖) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun w _ ↦ ?_
    have hof : List.ofFn w = [w 0] := by apply List.ext_getElem <;> simp
    rw [hof, wordProd_singleton]
    exact Finset.le_sup' (f := fun i : ι ↦ ‖A i‖) (Finset.mem_univ (w 0))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h := norm_wordProd_ofFn_le_maxWordNorm A (fun _ : Fin 1 ↦ i)
    have hof : List.ofFn (fun _ : Fin 1 ↦ i) = [i] := by apply List.ext_getElem <;> simp
    simpa only [hof, wordProd_singleton] using h

private lemma list_ofFn_add_split {α : Type*} {k m : ℕ} (w : Fin (k + m) → α) :
    List.ofFn w =
      List.ofFn (fun i : Fin k ↦ w (Fin.castAdd m i)) ++
        List.ofFn (fun j : Fin m ↦ w (Fin.natAdd k j)) := by
  apply List.ext_getElem
  · simp
  · intro idx h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · rfl
    · congr 1
      ext
      simp only [Fin.val_natAdd]
      omega

/-- Submultiplicativity of `maxWordNorm`:
`maxWordNorm A (k + m) ≤ maxWordNorm A k * maxWordNorm A m`. -/
theorem maxWordNorm_add_le (A : ι → Matrix n n ℂ) (k m : ℕ) :
    maxWordNorm A (k + m) ≤ maxWordNorm A k * maxWordNorm A m := by
  refine Finset.sup'_le _ _ fun w _ ↦ ?_
  rw [list_ofFn_add_split w, wordProd_append]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (norm_wordProd_ofFn_le_maxWordNorm A _) (norm_wordProd_ofFn_le_maxWordNorm A _)
      (norm_nonneg _) (maxWordNorm_nonneg A k))

private lemma linfty_opNorm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  by_cases hn : Nonempty n
  · exact le_of_eq norm_one
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have h0 : (1 : Matrix n n ℂ) = 0 := Subsingleton.elim _ _
    simp [h0]

/-- Iterated submultiplicativity: `maxWordNorm A (k * m) ≤ maxWordNorm A k ^ m`. -/
theorem maxWordNorm_mul_le (A : ι → Matrix n n ℂ) (k m : ℕ) :
    maxWordNorm A (k * m) ≤ maxWordNorm A k ^ m := by
  induction m with
  | zero => simpa using linfty_opNorm_one_le (n := n)
  | succ m ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (maxWordNorm_add_le A (k * m) k).trans
      (mul_le_mul_of_nonneg_right ih (maxWordNorm_nonneg A k))

/-- The joint spectral radius of a finite nonempty family of complex matrices
`A : ι → Matrix n n ℂ`, defined as
$\rho(A) = \inf_{k \ge 0} \bigl(\max_{|w| = k + 1} \|A_w\|\bigr)^{1 / (k + 1)}$. -/
def familyJointSpectralRadius (A : ι → Matrix n n ℂ) : ℝ :=
  ⨅ k : ℕ, (maxWordNorm A (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ))

/-- Definitional equation for `Matrix.familyJointSpectralRadius`. -/
theorem familyJointSpectralRadius_def (A : ι → Matrix n n ℂ) :
    familyJointSpectralRadius A = ⨅ k : ℕ, (maxWordNorm A (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) := rfl

private lemma familyJointSpectralRadius_bddBelow (A : ι → Matrix n n ℂ) :
    BddBelow (Set.range fun k : ℕ ↦ (maxWordNorm A (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ))) :=
  ⟨0, Set.forall_mem_range.mpr fun k ↦ Real.rpow_nonneg (maxWordNorm_nonneg A (k + 1)) _⟩

/-- The joint spectral radius is always nonnegative. -/
theorem familyJointSpectralRadius_nonneg (A : ι → Matrix n n ℂ) : 0 ≤ familyJointSpectralRadius A :=
  le_ciInf fun k ↦ Real.rpow_nonneg (maxWordNorm_nonneg A (k + 1)) _

/-- For every $k \in \mathbb{N}$,
$\rho(A) \le (\mathrm{maxWordNorm}\;A\;(k + 1))^{1/(k + 1)}$. -/
theorem familyJointSpectralRadius_le_maxWordNorm_rpow (A : ι → Matrix n n ℂ) (k : ℕ) :
    familyJointSpectralRadius A ≤ (maxWordNorm A (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
  ciInf_le (familyJointSpectralRadius_bddBelow A) k

/-- The joint spectral radius is bounded above by the maximum norm of the generators. -/
theorem familyJointSpectralRadius_le_maxWordNorm_one (A : ι → Matrix n n ℂ) :
    familyJointSpectralRadius A ≤ maxWordNorm A 1 := by
  have h := familyJointSpectralRadius_le_maxWordNorm_rpow A 0
  simpa using h

/-- If $\|A_w\| \le C \rho^{|w|}$ for all words $w$ with $C > 0$ and $\rho \ge 0$, then
$\rho(A) \le \rho$. -/
theorem familyJointSpectralRadius_le_of_norm_bound (A : ι → Matrix n n ℂ) {C ρ : ℝ}
    (hC : 0 < C) (hρ : 0 ≤ ρ) (hbound : ∀ w : List ι, ‖wordProd A w‖ ≤ C * ρ ^ w.length) :
    familyJointSpectralRadius A ≤ ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have h1 : maxWordNorm A 1 ≤ 0 := by
      refine Finset.sup'_le _ _ fun w _ ↦ ?_
      simpa using hbound (List.ofFn w)
    exact (familyJointSpectralRadius_le_maxWordNorm_one A).trans h1
  · have h_step : ∀ k : ℕ, familyJointSpectralRadius A ≤ C ^ ((1 : ℝ) / (k + 1 : ℝ)) * ρ := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk_pos
      have hm : maxWordNorm A (k + 1) ≤ C * ρ ^ (k + 1) := by
        refine Finset.sup'_le _ _ fun w _ ↦ ?_
        simpa using hbound (List.ofFn w)
      calc
        familyJointSpectralRadius A ≤ (maxWordNorm A (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
          familyJointSpectralRadius_le_maxWordNorm_rpow A k
        _ ≤ (C * ρ ^ (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
          Real.rpow_le_rpow (maxWordNorm_nonneg A (k + 1)) hm (by positivity)
        _ = C ^ ((1 : ℝ) / (k + 1 : ℝ)) * (ρ ^ (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
          Real.mul_rpow (le_of_lt hC) (pow_nonneg hρ _)
        _ = C ^ ((1 : ℝ) / (k + 1 : ℝ)) * ρ := by
          congr 1
          rw [← Real.rpow_natCast ρ (k + 1), ← Real.rpow_mul hρ]
          push_cast
          rw [mul_one_div_cancel hk_ne, Real.rpow_one]
    have htend_inv :
        Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_pow :
        Filter.Tendsto (fun k : ℕ ↦ C ^ ((1 : ℝ) / ((k : ℝ) + 1)) * ρ)
          Filter.atTop (nhds (C ^ (0 : ℝ) * ρ)) :=
      ((Real.continuousAt_const_rpow (ne_of_gt hC)).tendsto.comp htend_inv).mul tendsto_const_nhds
    rw [Real.rpow_zero, one_mul] at htend_pow
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_pow
      (Filter.Eventually.of_forall fun k ↦ by simpa using h_step k)

/-- If $\mu \in \mathbb{C}$ is an eigenvalue of $A_i$, then $\|\mu\| \le \rho(A)$. -/
theorem le_familyJointSpectralRadius_of_eigenvector (A : ι → Matrix n n ℂ) (i : ι) {μ : ℂ}
    {v : n → ℂ} (hv : v ≠ 0) (heig : A i *ᵥ v = μ • v) :
    ‖μ‖ ≤ familyJointSpectralRadius A := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpow : ∀ m : ℕ, (A i ^ m) *ᵥ v = μ ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
        mul_comm (μ ^ m) μ, pow_succ']
  refine le_ciInf fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk_pos
  have hnorm_le : ‖μ‖ ^ (k + 1) ≤ maxWordNorm A (k + 1) := by
    have hmul : ‖μ‖ ^ (k + 1) * ‖v‖ ≤ maxWordNorm A (k + 1) * ‖v‖ := by
      calc
        ‖μ‖ ^ (k + 1) * ‖v‖ = ‖μ ^ (k + 1) • v‖ := by rw [norm_smul, norm_pow]
        _ = ‖wordProd A (List.replicate (k + 1) i) *ᵥ v‖ := by rw [wordProd_replicate, hpow]
        _ ≤ ‖wordProd A (List.replicate (k + 1) i)‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ _
        _ ≤ maxWordNorm A (k + 1) * ‖v‖ := by
          gcongr
          simpa using norm_wordProd_le_maxWordNorm A (List.replicate (k + 1) i)
    exact le_of_mul_le_mul_right hmul hv_pos
  calc
    ‖μ‖ = (‖μ‖ ^ (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) := by
      rw [← Real.rpow_natCast ‖μ‖ (k + 1), ← Real.rpow_mul (norm_nonneg μ)]
      push_cast
      rw [mul_one_div_cancel hk_ne, Real.rpow_one]
    _ ≤ (maxWordNorm A (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg μ) _) hnorm_le (by positivity)

omit [Fintype ι] [Nonempty ι] in
private lemma blockTriangular_wordProd [LinearOrder n] {U : ι → Matrix n n ℂ}
    (hU : ∀ i : ι, (U i).BlockTriangular id) (w : List ι) :
    (wordProd U w).BlockTriangular id := by
  induction w with
  | nil => rw [wordProd_nil]; exact blockTriangular_one
  | cons i w ih => rw [wordProd_cons]; exact (hU i).mul ih

omit [Fintype ι] [Nonempty ι] in
private lemma wordProd_diag_of_blockTriangular [LinearOrder n] {U : ι → Matrix n n ℂ}
    (hU : ∀ i : ι, (U i).BlockTriangular id) (w : List ι) (j : n) :
    (wordProd U w) j j = (w.map fun i ↦ U i j j).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordProd_cons, Matrix.mul_apply, List.map_cons, List.prod_cons, ← ih]
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun l _ hlj ↦ ?_).trans rfl
    rcases lt_or_gt_of_ne hlj with hlt | hgt
    · rw [hU i hlt, zero_mul]
    · rw [blockTriangular_wordProd hU w hgt, mul_zero]

/-- For an upper-triangular family `U`, every diagonal entry modulus `‖U i j j‖` is bounded above
by `familyJointSpectralRadius U`. -/
theorem norm_diag_le_familyJointSpectralRadius_of_blockTriangular [LinearOrder n]
    {U : ι → Matrix n n ℂ} (hU : ∀ i : ι, (U i).BlockTriangular id) (i : ι) (j : n) :
    ‖U i j j‖ ≤ familyJointSpectralRadius U := by
  refine le_ciInf fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk_pos
  have hdiag_le : ‖U i j j‖ ^ (k + 1) ≤ maxWordNorm U (k + 1) := by
    calc
      ‖U i j j‖ ^ (k + 1) = ‖(U i j j) ^ (k + 1)‖ := by rw [norm_pow]
      _ = ‖(wordProd U (List.replicate (k + 1) i)) j j‖ := by
        rw [wordProd_diag_of_blockTriangular hU]
        simp
      _ ≤ ‖wordProd U (List.replicate (k + 1) i)‖ := Matrix.norm_apply_le_linfty_opNorm _ j j
      _ ≤ maxWordNorm U (k + 1) := by
        simpa using norm_wordProd_le_maxWordNorm U (List.replicate (k + 1) i)
  calc
    ‖U i j j‖ = (‖U i j j‖ ^ (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) := by
      rw [← Real.rpow_natCast ‖U i j j‖ (k + 1), ← Real.rpow_mul (norm_nonneg _)]
      push_cast
      rw [mul_one_div_cancel hk_ne, Real.rpow_one]
    _ ≤ (maxWordNorm U (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hdiag_le (by positivity)

/-- Whenever `familyJointSpectralRadius A < ρ`, there exists $C > 0$ such that
$\|A_w\| \le C \rho^{|w|}$ for every word $w$. -/
theorem exists_norm_wordProd_le_of_familyJointSpectralRadius_lt (A : ι → Matrix n n ℂ) {ρ : ℝ}
    (hρ : familyJointSpectralRadius A < ρ) :
    ∃ C > 0, ∀ w : List ι, ‖wordProd A w‖ ≤ C * ρ ^ w.length := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (familyJointSpectralRadius_nonneg A) hρ
  obtain ⟨k₀, hk₀⟩ := (ciInf_lt_iff (familyJointSpectralRadius_bddBelow A)).mp hρ
  set p : ℕ := k₀ + 1
  have hp_pos : 0 < p := Nat.succ_pos k₀
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_real_pos
  have hmax_p : maxWordNorm A p ≤ ρ ^ p := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (maxWordNorm_nonneg A p) _)
      (le_of_lt hk₀) (le_of_lt hp_real_pos)
    rw [← Real.rpow_mul (maxWordNorm_nonneg A p)] at hpow
    have hone : (1 : ℝ) / ((k₀ : ℝ) + 1) * (p : ℝ) = 1 := by
      have hp_cast : (k₀ : ℝ) + 1 = (p : ℝ) := by simp [p]
      rw [hp_cast]
      exact one_div_mul_cancel hp_ne
    rw [hone, Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  have hrange_ne : (Finset.range p).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hp_pos)
  set C₀ : ℝ := (Finset.range p).sup' hrange_ne (fun m ↦ maxWordNorm A m / ρ ^ m)
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀), fun w ↦ ?_⟩
  set q : ℕ := w.length / p
  set rem : ℕ := w.length % p
  have hrem_lt : rem < p := Nat.mod_lt w.length hp_pos
  have hrem_bound : maxWordNorm A rem ≤ max 1 C₀ * ρ ^ rem := by
    have hle : maxWordNorm A rem / ρ ^ rem ≤ max 1 C₀ :=
      (Finset.le_sup' (f := fun m ↦ maxWordNorm A m / ρ ^ m)
        (Finset.mem_range.mpr hrem_lt)).trans (le_max_right 1 C₀)
    exact (div_le_iff₀ (pow_pos hρ_pos rem)).mp hle
  calc
    ‖wordProd A w‖ ≤ maxWordNorm A w.length := norm_wordProd_le_maxWordNorm A w
    _ = maxWordNorm A (p * q + rem) := by rw [Nat.div_add_mod]
    _ ≤ maxWordNorm A (p * q) * maxWordNorm A rem := maxWordNorm_add_le A (p * q) rem
    _ ≤ maxWordNorm A p ^ q * (max 1 C₀ * ρ ^ rem) :=
      mul_le_mul (maxWordNorm_mul_le A p q) hrem_bound (maxWordNorm_nonneg A rem)
        (pow_nonneg (maxWordNorm_nonneg A p) q)
    _ ≤ (ρ ^ p) ^ q * (max 1 C₀ * ρ ^ rem) := by
      gcongr
      exact maxWordNorm_nonneg A p
    _ = max 1 C₀ * ρ ^ (p * q + rem) := by rw [← pow_mul, pow_add]; ring
    _ = max 1 C₀ * ρ ^ w.length := by rw [Nat.div_add_mod]

/-- Similarity invariance of the joint spectral radius under conjugation by an invertible matrix. -/
theorem familyJointSpectralRadius_conj (A : ι → Matrix n n ℂ) (S : (Matrix n n ℂ)ˣ) :
    familyJointSpectralRadius (fun i ↦ (↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)) =
      familyJointSpectralRadius A := by
  have hle : ∀ (B : ι → Matrix n n ℂ) (T : (Matrix n n ℂ)ˣ),
      familyJointSpectralRadius (fun i ↦ (↑(T⁻¹) : Matrix n n ℂ) * B i * (↑T : Matrix n n ℂ)) ≤
        familyJointSpectralRadius B := by
    intro B T
    refine le_of_forall_gt_imp_ge_of_dense fun ρ hρ ↦ ?_
    obtain ⟨C, _, hbound⟩ := exists_norm_wordProd_le_of_familyJointSpectralRadius_lt B hρ
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (familyJointSpectralRadius_nonneg B) hρ
    set K : ℝ := max 1 (‖(↑(T⁻¹) : Matrix n n ℂ)‖ * C * ‖(↑T : Matrix n n ℂ)‖)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    refine familyJointSpectralRadius_le_of_norm_bound _ hK_pos (le_of_lt hρ_pos) fun w ↦ ?_
    rw [wordProd_conj]
    calc
      ‖(↑(T⁻¹) : Matrix n n ℂ) * wordProd B w * (↑T : Matrix n n ℂ)‖ ≤
          ‖(↑(T⁻¹) : Matrix n n ℂ) * wordProd B w‖ * ‖(↑T : Matrix n n ℂ)‖ := norm_mul_le _ _
      _ ≤ (‖(↑(T⁻¹) : Matrix n n ℂ)‖ * ‖wordProd B w‖) * ‖(↑T : Matrix n n ℂ)‖ := by
        gcongr; exact norm_mul_le _ _
      _ ≤ (‖(↑(T⁻¹) : Matrix n n ℂ)‖ * (C * ρ ^ w.length)) * ‖(↑T : Matrix n n ℂ)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound w) (norm_nonneg _)) (norm_nonneg _)
      _ = (‖(↑(T⁻¹) : Matrix n n ℂ)‖ * C * ‖(↑T : Matrix n n ℂ)‖) * ρ ^ w.length := by ring
      _ ≤ K * ρ ^ w.length := by gcongr; exact le_max_right 1 _
  refine le_antisymm (hle A S) ?_
  have hinv := hle (fun i ↦ (↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)) S⁻¹
  have heq :
      (fun i ↦ (↑((S⁻¹)⁻¹) : Matrix n n ℂ) *
        ((↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)) *
        (↑(S⁻¹) : Matrix n n ℂ)) = A := by
    ext i a b; simp [Matrix.mul_assoc]
  rwa [heq] at hinv

end JointSpectralRadiusDef

/-! ### 2. Simultaneous Upper-Triangularization Theorem -/

section SimultaneousTriangularization

open scoped Matrix.Norms.Operator

private def strictGapCount {n : Type*} [Fintype n] [LinearOrder n] (a b : n) : ℕ :=
  (Finset.univ.filter fun x : n ↦ a ≤ x ∧ x < b).card

private lemma strictGapCount_add {n : Type*} [Fintype n] [LinearOrder n]
    {a c b : n} (hac : a ≤ c) (hcb : c ≤ b) :
    strictGapCount a c + strictGapCount c b = strictGapCount a b := by
  simp only [strictGapCount]
  have hunion :
      (Finset.univ.filter fun x : n ↦ a ≤ x ∧ x < c) ∪
        (Finset.univ.filter fun x : n ↦ c ≤ x ∧ x < b) =
        Finset.univ.filter fun x : n ↦ a ≤ x ∧ x < b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_of_lt_of_le h2 hcb⟩
      · exact ⟨le_trans hac h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hxc : x < c
      · exact Or.inl ⟨h1, hxc⟩
      · exact Or.inr ⟨not_lt.mp hxc, h2⟩
  have hdisj :
      Disjoint (Finset.univ.filter fun x : n ↦ a ≤ x ∧ x < c)
        (Finset.univ.filter fun x : n ↦ c ≤ x ∧ x < b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    exact not_lt_of_ge hx2.2.1 hx1.2.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma strictGapCount_lt_card {n : Type*} [Fintype n] [LinearOrder n] (a b : n) :
    strictGapCount a b < Fintype.card n := by
  simp only [strictGapCount]
  have hsub : (Finset.univ.filter fun x : n ↦ a ≤ x ∧ x < b) ⊆ Finset.univ.erase b := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase]
    exact ⟨ne_of_lt hx.2.2, Finset.mem_univ x⟩
  have hle : (Finset.univ.filter fun x : n ↦ a ≤ x ∧ x < b).card ≤ (Finset.univ.erase b).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ] at hle
  have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨b⟩
  omega

private def VanishesBelowGap {n : Type*} [Fintype n] [LinearOrder n]
    (k : ℕ) (M : Matrix n n ℂ) : Prop :=
  M.BlockTriangular id ∧ ∀ ⦃a b : n⦄, a ≤ b → strictGapCount a b < k → M a b = 0

private lemma vanishesBelowGap_zero_of_blockTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {M : Matrix n n ℂ} (hM : M.BlockTriangular id) : VanishesBelowGap 0 M :=
  ⟨hM, fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩

private lemma vanishesBelowGap_one_sub_diagonal {n : Type*} [Fintype n] [LinearOrder n]
    {M : Matrix n n ℂ} (hM : M.BlockTriangular id) :
    VanishesBelowGap 1 (M - diagonal (diag M)) := by
  refine ⟨hM.sub (blockTriangular_diagonal _), fun a b hab hcard ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · exfalso
    have hmem : a ∈ Finset.univ.filter (fun x : n ↦ a ≤ x ∧ x < b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, hlt⟩
    have hpos : 0 < strictGapCount a b := Finset.card_pos.mpr ⟨a, hmem⟩
    omega

private lemma vanishesBelowGap_mul {n : Type*} [Fintype n] [LinearOrder n]
    {k₁ k₂ : ℕ} {M₁ M₂ : Matrix n n ℂ}
    (h₁ : VanishesBelowGap k₁ M₁) (h₂ : VanishesBelowGap k₂ M₂) :
    VanishesBelowGap (k₁ + k₂) (M₁ * M₂) := by
  refine ⟨h₁.1.mul h₂.1, fun a b hab hcard ↦ ?_⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hca : c < a
  · rw [h₁.1 hca, zero_mul]
  · push Not at hca
    by_cases hbc : b < c
    · rw [h₂.1 hbc, mul_zero]
    · push Not at hbc
      have hsum : strictGapCount a c + strictGapCount c b = strictGapCount a b :=
        strictGapCount_add hca hbc
      by_cases hk₁ : strictGapCount a c < k₁
      · rw [h₁.2 hca hk₁, zero_mul]
      · have hk₂ : strictGapCount c b < k₂ := by omega
        rw [h₂.2 hbc hk₂, mul_zero]

private lemma eq_zero_of_vanishesBelowGap_card {n : Type*} [Fintype n] [LinearOrder n]
    {M : Matrix n n ℂ} (hM : VanishesBelowGap (Fintype.card n) M) : M = 0 := by
  ext a b
  rw [Matrix.zero_apply]
  by_cases hba : b < a
  · exact hM.1 hba
  · push Not at hba
    exact hM.2 hba (strictGapCount_lt_card a b)

private def triFactor {ι n : Type*} [DecidableEq n]
    (U : ι → Matrix n n ℂ) (i : ι) (flag : Bool) : Matrix n n ℂ :=
  if flag then U i - diagonal (diag (U i)) else diagonal (diag (U i))

private def triMonomial {ι n : Type*} [Fintype n] [DecidableEq n]
    (U : ι → Matrix n n ℂ) : (w : List ι) → (Fin w.length → Bool) → Matrix n n ℂ
  | [], _ => 1
  | i :: w, c => triFactor U i (c 0) * triMonomial U w (fun k ↦ c k.succ)

private lemma wordProd_eq_sum_triMonomial {ι n : Type*} [Fintype n] [DecidableEq n]
    (U : ι → Matrix n n ℂ) (w : List ι) :
    wordProd U w = ∑ c : Fin w.length → Bool, triMonomial U w c := by
  induction w with
  | nil => simp [triMonomial]
  | cons i w ih =>
    rw [wordProd_cons, ih]
    have hsplit : U i = triFactor U i false + triFactor U i true := by simp [triFactor]
    rw [hsplit, Matrix.add_mul, Finset.mul_sum, Finset.mul_sum]
    symm
    simp only [List.length_cons]
    rw [← (Fin.consEquiv (fun _ : Fin (w.length + 1) ↦ Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [triMonomial, Fin.consEquiv]

private def trueCount {m : ℕ} (c : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ c k = true).card

private lemma trueCount_cons {m : ℕ} (c : Fin (m + 1) → Bool) :
    trueCount c = (if c 0 = true then 1 else 0) + trueCount (fun k : Fin m ↦ c k.succ) := by
  simp only [trueCount, Finset.card_filter]
  rw [Fin.sum_univ_succ]

private lemma vanishesBelowGap_triMonomial {ι n : Type*} [Fintype n] [LinearOrder n]
    {U : ι → Matrix n n ℂ} (hU : ∀ i : ι, (U i).BlockTriangular id)
    (w : List ι) (c : Fin w.length → Bool) :
    VanishesBelowGap (trueCount c) (triMonomial U w c) := by
  induction w with
  | nil =>
    have h0 : trueCount c = 0 := by simp [trueCount]
    rw [h0]
    exact vanishesBelowGap_zero_of_blockTriangular blockTriangular_one
  | cons i w ih =>
    rw [trueCount_cons c, triMonomial]
    refine vanishesBelowGap_mul ?_ (ih _)
    cases hc0 : c 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, triFactor]
      exact vanishesBelowGap_zero_of_blockTriangular (blockTriangular_diagonal _)
    | true =>
      simp only [↓reduceIte, triFactor]
      exact vanishesBelowGap_one_sub_diagonal (hU i)

private lemma norm_triMonomial_le {ι n : Type*} [Fintype n] [DecidableEq n]
    {U : ι → Matrix n n ℂ} {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 1 ≤ K)
    (hdiag : ∀ (i : ι) (j : n), ‖U i j j‖ ≤ ρ)
    (hoff : ∀ i : ι, ‖U i - diagonal (diag (U i))‖ ≤ K)
    (w : List ι) (c : Fin w.length → Bool) :
    ‖triMonomial U w c‖ ≤ K ^ trueCount c * ρ ^ (w.length - trueCount c) := by
  induction w with
  | nil => simp [triMonomial, trueCount, linfty_opNorm_one_le]
  | cons i w ih =>
    have hcount := trueCount_cons c
    have hbound_sub := ih (fun k ↦ c k.succ)
    rw [triMonomial]
    cases hc0 : c 0 with
    | false =>
      have hc0_eq : trueCount c = trueCount (fun k : Fin w.length ↦ c k.succ) := by
        simp [hcount, hc0]
      have hle_len : trueCount (fun k : Fin w.length ↦ c k.succ) ≤ w.length := by
        have hle := Finset.card_le_univ (Finset.univ.filter fun k : Fin w.length ↦ c k.succ = true)
        simpa [trueCount] using hle
      have hD : ‖triFactor U i false‖ ≤ ρ := by
        simp only [triFactor, Bool.false_eq_true, ↓reduceIte, Matrix.linfty_opNorm_diagonal]
        rw [pi_norm_le_iff_of_nonneg hρ]
        exact fun j ↦ hdiag i j
      rw [hc0_eq, List.length_cons, Nat.succ_sub hle_len, pow_succ']
      calc
        ‖triFactor U i false * triMonomial U w (fun k ↦ c k.succ)‖ ≤
            ‖triFactor U i false‖ * ‖triMonomial U w (fun k ↦ c k.succ)‖ := norm_mul_le _ _
        _ ≤ ρ * (K ^ trueCount (fun k ↦ c k.succ) *
              ρ ^ (w.length - trueCount (fun k ↦ c k.succ))) :=
          mul_le_mul hD hbound_sub (norm_nonneg _) hρ
        _ = K ^ trueCount (fun k ↦ c k.succ) *
              (ρ * ρ ^ (w.length - trueCount (fun k ↦ c k.succ))) := by ring
    | true =>
      have hc0_eq : trueCount c = 1 + trueCount (fun k : Fin w.length ↦ c k.succ) := by
        simp [hcount, hc0]
      have hN : ‖triFactor U i true‖ ≤ K := by simpa [triFactor] using hoff i
      rw [hc0_eq, List.length_cons, Nat.add_comm w.length 1, Nat.add_sub_add_left,
        pow_add, pow_one, mul_assoc]
      exact (norm_mul_le _ _).trans
        (mul_le_mul hN hbound_sub (norm_nonneg _) (le_trans zero_le_one hK))

private def subsetEncode {L d : ℕ} (c : Fin L → Bool) : Fin d → Option (Fin L) :=
  fun r ↦
    let s := (Finset.univ.filter fun k : Fin L ↦ c k = true).sort (· ≤ ·)
    s[r.val]?

private lemma subsetEncode_injOn {L d : ℕ} :
    Set.InjOn (subsetEncode (L := L) (d := d)) {c : Fin L → Bool | trueCount c ≤ d} := by
  intro c₁ hc₁ c₂ hc₂ heq
  have hsort :
      (Finset.univ.filter fun k : Fin L ↦ c₁ k = true).sort (· ≤ ·) =
        (Finset.univ.filter fun k : Fin L ↦ c₂ k = true).sort (· ≤ ·) := by
    apply List.ext_getElem?
    intro idx
    by_cases hidx : idx < d
    · exact congrFun heq ⟨idx, hidx⟩
    · have hlen₁ :
          ((Finset.univ.filter fun k : Fin L ↦ c₁ k = true).sort (· ≤ ·)).length ≤ idx := by
        rw [Finset.length_sort]; exact le_trans hc₁ (Nat.not_lt.mp hidx)
      have hlen₂ :
          ((Finset.univ.filter fun k : Fin L ↦ c₂ k = true).sort (· ≤ ·)).length ≤ idx := by
        rw [Finset.length_sort]; exact le_trans hc₂ (Nat.not_lt.mp hidx)
      rw [List.getElem?_eq_none hlen₁, List.getElem?_eq_none hlen₂]
  ext k
  have hmem :
      k ∈ (Finset.univ.filter fun j : Fin L ↦ c₁ j = true).sort (· ≤ ·) ↔
        k ∈ (Finset.univ.filter fun j : Fin L ↦ c₂ j = true).sort (· ≤ ·) := by rw [hsort]
  simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  cases hc₁k : c₁ k <;> cases hc₂k : c₂ k <;> simp_all

private lemma card_filter_trueCount_le (L d : ℕ) :
    (Finset.univ.filter fun c : Fin L → Bool ↦ trueCount c ≤ d).card ≤ (L + 1) ^ d := by
  have hcard :
      (Finset.univ.filter fun c : Fin L → Bool ↦ trueCount c ≤ d).card ≤
        Fintype.card (Fin d → Option (Fin L)) := by
    refine Finset.card_le_card_of_injOn (subsetEncode (L := L) (d := d))
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
    exact subsetEncode_injOn hc₁.2 hc₂.2 heq
  simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using hcard

private lemma exists_poly_geom_bound (d : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m : ℕ, ((m : ℝ) + 1) ^ d * q ^ m ≤ B := by
  rcases eq_or_lt_of_le hq₀ with rfl | hq_pos
  · refine ⟨1, le_rfl, fun m ↦ ?_⟩
    cases m <;> simp
  · set b : ℝ := -Real.log q
    have hb_pos : 0 < b := neg_pos.mpr (Real.log_neg hq_pos hq₁)
    have htend0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) b hb_pos
    have htend1 :
        Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (d : ℝ) * Real.exp (-b * ((m : ℝ) + 1)))
          Filter.atTop (nhds 0) :=
      htend0.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    have htend2 :
        Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ d * q ^ m)
          Filter.atTop (nhds (Real.exp b * 0)) := by
      refine (htend1.const_mul (Real.exp b)).congr fun m ↦ ?_
      have hq_exp : q ^ m = Real.exp b * Real.exp (-b * ((m : ℝ) + 1)) := by
        have h1 : Real.exp b * Real.exp (-b * ((m : ℝ) + 1)) = Real.exp (Real.log q * (m : ℝ)) := by
          rw [← Real.exp_add]; congr 1; simp only [b]; ring
        rw [h1, Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
      rw [hq_exp, Real.rpow_natCast]; ring
    rw [mul_zero] at htend2
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend2 1 zero_lt_one
    have hrange_ne : (Finset.range (N₀ + 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N₀)
    set B₀ : ℝ := (Finset.range (N₀ + 1)).sup' hrange_ne (fun m ↦ ((m : ℝ) + 1) ^ d * q ^ m)
    refine ⟨max 1 B₀, le_max_left 1 B₀, fun m ↦ ?_⟩
    by_cases hm : m ≤ N₀
    · have hle : ((m : ℝ) + 1) ^ d * q ^ m ≤ B₀ :=
        Finset.le_sup' (s := Finset.range (N₀ + 1)) (f := fun k ↦ ((k : ℝ) + 1) ^ d * q ^ k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      exact hle.trans (le_max_right 1 B₀)
    · push Not at hm
      have hdist := hN₀ m (le_of_lt hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact (le_of_lt hdist).trans (le_max_left 1 B₀)

/-- **Heil–Colella Simultaneous Upper-Triangularization Growth Bound**: if `U : ι → Matrix n n ℂ`
is upper triangular with diagonal entries bounded in modulus by $\rho \ge 0$, then for every
strictly larger $\rho' > \rho$ there exists $C > 0$ such that $\|U_w\| \le C (\rho')^{|w|}$ for all
words $w$. -/
theorem exists_norm_wordProd_le_of_blockTriangular {ι n : Type*} [Finite ι] [Nonempty ι]
    [Fintype n] [LinearOrder n] [Nonempty n]
    {U : ι → Matrix n n ℂ} (hU : ∀ i : ι, (U i).BlockTriangular id)
    {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < ρ')
    (hdiag : ∀ (i : ι) (j : n), ‖U i j j‖ ≤ ρ) :
    ∃ C > 0, ∀ w : List ι, ‖wordProd U w‖ ≤ C * ρ' ^ w.length := by
  let _ := Fintype.ofFinite ι
  have hρ'_pos : 0 < ρ' := lt_of_le_of_lt hρ hρ'
  set d : ℕ := Fintype.card n - 1
  have hcard_pos : 0 < Fintype.card n := Fintype.card_pos
  set M_off : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ ‖U i - diagonal (diag (U i))‖)
  set K : ℝ := max 1 M_off
  have hK : 1 ≤ K := le_max_left 1 M_off
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hoff : ∀ i : ι, ‖U i - diagonal (diag (U i))‖ ≤ K := fun i ↦
    (Finset.le_sup' (f := fun j : ι ↦ ‖U j - diagonal (diag (U j))‖) (Finset.mem_univ i)).trans
      (le_max_right 1 M_off)
  have hratio_lt : ρ / ρ' < 1 := (div_lt_one hρ'_pos).mpr hρ'
  obtain ⟨B_tail, _, hpoly_bound⟩ :=
    exists_poly_geom_bound d (div_nonneg hρ (le_of_lt hρ'_pos)) hratio_lt
  have hmin_pos : 0 < min 1 ρ' := lt_min zero_lt_one hρ'_pos
  have hrange_d_ne : (Finset.range (d + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d)
  set C_small : ℝ :=
    (Finset.range (d + 1)).sup' hrange_d_ne (fun L ↦ maxWordNorm U L / ρ' ^ L)
  set C_large : ℝ := ((d : ℝ) + 1) ^ d * B_tail * (K / min 1 ρ') ^ d
  set C : ℝ := max 1 (max C_small C_large)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨C, hC_pos, fun w ↦ ?_⟩
  set L : ℕ := w.length
  by_cases hLd : L ≤ d
  · have hmem : L ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hLd)
    have hdiv : maxWordNorm U L / ρ' ^ L ≤ C :=
      (Finset.le_sup' (f := fun m ↦ maxWordNorm U m / ρ' ^ m) hmem).trans
        ((le_max_left C_small C_large).trans (le_max_right 1 _))
    calc
      ‖wordProd U w‖ ≤ maxWordNorm U L := norm_wordProd_le_maxWordNorm U w
      _ ≤ C * ρ' ^ L := (div_le_iff₀ (pow_pos hρ'_pos L)).mp hdiv
  · push Not at hLd
    rw [wordProd_eq_sum_triMonomial]
    have hsum_filter :
        ∑ c : Fin L → Bool, triMonomial U w c =
          ∑ c ∈ Finset.univ.filter (fun c : Fin L → Bool ↦ trueCount c ≤ d),
            triMonomial U w c := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc_not ↦ ?_
      rw [Finset.mem_filter, not_and_or] at hc_not
      have hge : Fintype.card n ≤ trueCount c := by
        rcases hc_not with h | h
        · exact False.elim (h (Finset.mem_univ c))
        · omega
      have hvan : VanishesBelowGap (Fintype.card n) (triMonomial U w c) := by
        have hv := vanishesBelowGap_triMonomial hU w c
        exact ⟨hv.1, fun a b hab hlt ↦ hv.2 hab (lt_of_lt_of_le hlt hge)⟩
      exact eq_zero_of_vanishesBelowGap_card hvan
    rw [hsum_filter]
    have hterm_le :
        ∀ c ∈ Finset.univ.filter (fun c : Fin L → Bool ↦ trueCount c ≤ d),
          ‖triMonomial U w c‖ ≤ (K / min 1 ρ') ^ d * (ρ / ρ') ^ (L - d) * ρ' ^ L := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have hcd : trueCount c ≤ d := hc.2
      have hmono := norm_triMonomial_le hρ hK hdiag hoff w c
      have hK_le : K ^ trueCount c ≤ K ^ d := pow_le_pow_right₀ hK hcd
      have hsub_ge : L - d ≤ L - trueCount c := Nat.sub_le_sub_left hcd L
      have hratio_pow : (ρ / ρ') ^ (L - trueCount c) ≤ (ρ / ρ') ^ (L - d) :=
        pow_le_pow_of_le_one (div_nonneg hρ (le_of_lt hρ'_pos)) (le_of_lt hratio_lt) hsub_ge
      have hrho'_pow : ρ' ^ (L - trueCount c) ≤ ρ' ^ L / (min 1 ρ') ^ d := by
        rw [le_div_iff₀ (pow_pos hmin_pos d)]
        have hmin_pow : (min 1 ρ') ^ d ≤ ρ' ^ trueCount c :=
          (pow_le_pow_of_le_one (le_of_lt hmin_pos) (min_le_left 1 ρ') hcd).trans
            (pow_le_pow_left₀ (le_of_lt hmin_pos) (min_le_right 1 ρ') _)
        calc
          ρ' ^ (L - trueCount c) * (min 1 ρ') ^ d ≤
              ρ' ^ (L - trueCount c) * ρ' ^ trueCount c :=
            mul_le_mul_of_nonneg_left hmin_pow (pow_nonneg (le_of_lt hρ'_pos) _)
          _ = ρ' ^ L := by
            rw [← pow_add, Nat.sub_add_cancel (le_trans hcd (le_of_lt hLd))]
      have hrho_split : ρ ^ (L - trueCount c) =
          (ρ / ρ') ^ (L - trueCount c) * ρ' ^ (L - trueCount c) := by
        rw [div_pow, div_mul_cancel₀ _ (ne_of_gt (pow_pos hρ'_pos _))]
      calc
        ‖triMonomial U w c‖ ≤ K ^ trueCount c * ρ ^ (L - trueCount c) := hmono
        _ ≤ K ^ d * ((ρ / ρ') ^ (L - d) * (ρ' ^ L / (min 1 ρ') ^ d)) := by
          refine mul_le_mul hK_le ?_ (pow_nonneg hρ _) (pow_nonneg hK₀ d)
          rw [hrho_split]
          exact mul_le_mul hratio_pow hrho'_pow (pow_nonneg (le_of_lt hρ'_pos) _)
            (pow_nonneg (div_nonneg hρ (le_of_lt hρ'_pos)) _)
        _ = (K / min 1 ρ') ^ d * (ρ / ρ') ^ (L - d) * ρ' ^ L := by rw [div_pow]; ring
    have hL1_le : ((L : ℝ) + 1) ≤ ((d : ℝ) + 1) * (((L - d : ℕ) : ℝ) + 1) := by
      have hnat : L + 1 ≤ (d + 1) * (L - d + 1) := by
        have hsub : L = d + (L - d) := (Nat.add_sub_of_le (le_of_lt hLd)).symm
        calc
          L + 1 = d + (L - d) + 1 := by nth_rw 1 [hsub]
          _ ≤ d * (L - d + 1) + (L - d + 1) := by
            nlinarith [Nat.zero_le d, Nat.zero_le (L - d)]
          _ = (d + 1) * (L - d + 1) := by ring
      exact_mod_cast hnat
    have hcard_real :
        ((Finset.univ.filter fun c : Fin L → Bool ↦ trueCount c ≤ d).card : ℝ) ≤
          ((d : ℝ) + 1) ^ d * (((L - d : ℕ) : ℝ) + 1) ^ d := by
      calc
        ((Finset.univ.filter fun c : Fin L → Bool ↦ trueCount c ≤ d).card : ℝ) ≤
            ((L : ℝ) + 1) ^ d := by exact_mod_cast card_filter_trueCount_le L d
        _ ≤ (((d : ℝ) + 1) * (((L - d : ℕ) : ℝ) + 1)) ^ d :=
          pow_le_pow_left₀ (by positivity) hL1_le d
        _ = ((d : ℝ) + 1) ^ d * (((L - d : ℕ) : ℝ) + 1) ^ d := mul_pow _ _ d
    calc
      ‖∑ c ∈ Finset.univ.filter (fun c : Fin L → Bool ↦ trueCount c ≤ d), triMonomial U w c‖ ≤
          ∑ c ∈ Finset.univ.filter (fun c : Fin L → Bool ↦ trueCount c ≤ d),
            ‖triMonomial U w c‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin L → Bool ↦ trueCount c ≤ d),
            ((K / min 1 ρ') ^ d * (ρ / ρ') ^ (L - d) * ρ' ^ L) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.univ.filter fun c : Fin L → Bool ↦ trueCount c ≤ d).card : ℝ) *
            ((K / min 1 ρ') ^ d * (ρ / ρ') ^ (L - d) * ρ' ^ L) := by simp
      _ ≤ (((d : ℝ) + 1) ^ d * (((L - d : ℕ) : ℝ) + 1) ^ d) *
            ((K / min 1 ρ') ^ d * (ρ / ρ') ^ (L - d) * ρ' ^ L) := by gcongr
      _ = (((d : ℝ) + 1) ^ d * ((((L - d : ℕ) : ℝ) + 1) ^ d * (ρ / ρ') ^ (L - d)) *
            (K / min 1 ρ') ^ d) * ρ' ^ L := by ring
      _ ≤ (((d : ℝ) + 1) ^ d * B_tail * (K / min 1 ρ') ^ d) * ρ' ^ L := by
          gcongr; exact hpoly_bound (L - d)
      _ = C_large * ρ' ^ L := rfl
      _ ≤ C * ρ' ^ L := by gcongr; exact (le_max_right C_small C_large).trans (le_max_right 1 _)

/-- If `U : ι → Matrix n n ℂ` is upper triangular with diagonal entries bounded in modulus by
$\rho \ge 0$, then `familyJointSpectralRadius U ≤ ρ`. -/
theorem familyJointSpectralRadius_le_of_blockTriangular {ι n : Type*} [Fintype ι] [Nonempty ι]
    [Fintype n] [LinearOrder n] [Nonempty n]
    {U : ι → Matrix n n ℂ} (hU : ∀ i : ι, (U i).BlockTriangular id)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hdiag : ∀ (i : ι) (j : n), ‖U i j j‖ ≤ ρ) :
    familyJointSpectralRadius U ≤ ρ := by
  refine le_of_forall_gt_imp_ge_of_dense fun ρ' hρ' ↦ ?_
  obtain ⟨C, hC, hbound⟩ := exists_norm_wordProd_le_of_blockTriangular hU hρ hρ' hdiag
  exact familyJointSpectralRadius_le_of_norm_bound U hC (le_of_lt (lt_of_le_of_lt hρ hρ')) hbound

/-- **Simultaneous Upper-Triangularization Formula**: if an invertible matrix $S$ simultaneously
conjugates $A_i$ to upper-triangular matrices $U_i = S^{-1} A_i S$, then the joint spectral
radius of $A$ equals the supremum of diagonal moduli $\sup_{i, j} \|(S^{-1} A_i S)_{jj}\|$. -/
theorem familyJointSpectralRadius_eq_iSup_diag_of_blockTriangular {ι n : Type*} [Fintype ι]
    [Nonempty ι]
    [Fintype n] [LinearOrder n] [Nonempty n]
    (A : ι → Matrix n n ℂ) (S : (Matrix n n ℂ)ˣ)
    (hU : ∀ i : ι, ((↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)).BlockTriangular id) :
    familyJointSpectralRadius A =
      ⨆ i : ι, ⨆ j : n, ‖((↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)) j j‖ := by
  set U : ι → Matrix n n ℂ := fun i ↦ (↑(S⁻¹) : Matrix n n ℂ) * A i * (↑S : Matrix n n ℂ)
  set ρ : ℝ := ⨆ i : ι, ⨆ j : n, ‖U i j j‖
  have hρ_nonneg : 0 ≤ ρ := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hj : ‖U i₀ j₀ j₀‖ ≤ ⨆ j : n, ‖U i₀ j j‖ :=
      le_ciSup (Finite.bddAbove_range fun j : n ↦ ‖U i₀ j j‖) j₀
    have hi : (⨆ j : n, ‖U i₀ j j‖) ≤ ⨆ i : ι, ⨆ j : n, ‖U i j j‖ :=
      le_ciSup (Finite.bddAbove_range fun i : ι ↦ ⨆ j : n, ‖U i j j‖) i₀
    exact (norm_nonneg _).trans (hj.trans hi)
  have hdiag : ∀ (i : ι) (j : n), ‖U i j j‖ ≤ ρ := by
    intro i j
    have hj : ‖U i j j‖ ≤ ⨆ k : n, ‖U i k k‖ :=
      le_ciSup (Finite.bddAbove_range fun k : n ↦ ‖U i k k‖) j
    have hi : (⨆ k : n, ‖U i k k‖) ≤ ⨆ l : ι, ⨆ k : n, ‖U l k k‖ :=
      le_ciSup (Finite.bddAbove_range fun l : ι ↦ ⨆ k : n, ‖U l k k‖) i
    exact hj.trans hi
  rw [← familyJointSpectralRadius_conj A S]
  refine le_antisymm (familyJointSpectralRadius_le_of_blockTriangular hU hρ_nonneg hdiag) ?_
  refine ciSup_le fun i ↦ ciSup_le fun j ↦ ?_
  exact norm_diag_le_familyJointSpectralRadius_of_blockTriangular hU i j

/-- Two-matrix specialization of the simultaneous upper-triangularization formula for
`![A₀, A₁] : Fin 2 → Matrix n n ℂ`. -/
theorem familyJointSpectralRadius_pair_eq_max {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
    (A₀ A₁ : Matrix n n ℂ) (S : (Matrix n n ℂ)ˣ)
    (h₀ : ((↑(S⁻¹) : Matrix n n ℂ) * A₀ * (↑S : Matrix n n ℂ)).BlockTriangular id)
    (h₁ : ((↑(S⁻¹) : Matrix n n ℂ) * A₁ * (↑S : Matrix n n ℂ)).BlockTriangular id) :
    familyJointSpectralRadius ![A₀, A₁] =
      max (⨆ j : n, ‖((↑(S⁻¹) : Matrix n n ℂ) * A₀ * (↑S : Matrix n n ℂ)) j j‖)
          (⨆ j : n, ‖((↑(S⁻¹) : Matrix n n ℂ) * A₁ * (↑S : Matrix n n ℂ)) j j‖) := by
  have hU :
      ∀ i : Fin 2,
        ((↑(S⁻¹) : Matrix n n ℂ) * (![A₀, A₁] i) * (↑S : Matrix n n ℂ)).BlockTriangular id := by
    intro i
    fin_cases i <;> assumption
  rw [familyJointSpectralRadius_eq_iSup_diag_of_blockTriangular ![A₀, A₁] S hU]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact le_ciSup
        (Finite.bddAbove_range fun i : Fin 2 ↦
          ⨆ j : n, ‖((↑(S⁻¹) : Matrix n n ℂ) * (![A₀, A₁] i) * (↑S : Matrix n n ℂ)) j j‖)
        (0 : Fin 2)
    · exact le_ciSup
        (Finite.bddAbove_range fun i : Fin 2 ↦
          ⨆ j : n, ‖((↑(S⁻¹) : Matrix n n ℂ) * (![A₀, A₁] i) * (↑S : Matrix n n ℂ)) j j‖)
        (1 : Fin 2)


end SimultaneousTriangularization

end Matrix
