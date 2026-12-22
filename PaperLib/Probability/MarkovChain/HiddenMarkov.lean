module

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite-State Hidden Markov Models and Fragment Likelihoods

On finite hidden state spaces $\iota$ and finite observation alphabets $\kappa$, a stationary
hidden Markov model is specified by an entrywise nonnegative stationary initial vector
$\pi : \iota \to R$ ($\sum_i \pi_i = 1$, $\pi^\top P = \pi^\top$), a row-stochastic transition
matrix $P \in R^{\iota \times \iota}$, and a row-stochastic emission matrix
$S \in R^{\iota \times \kappa}$. For each observed symbol $y \in \kappa$, the forward step matrix
$M(y) = P\,\mathrm{Diag}(S(\cdot, y))$ propagates hidden-state weights, so the likelihood of
observing a length-$r$ fragment $s = (s_0, \dots, s_{r-1}) \in \kappa^r$ is given by the forward
matrix product $l(s) = \pi^\top M(s_0) \cdots M(s_{r-1}) \mathbf{1}$.

## Main declarations

- `ProbabilityTheory.hmmForwardStep`, `ProbabilityTheory.hmmForwardStep_eq_mul_diagonal`: forward
  step matrix $M(y) = P\,\mathrm{Diag}(S(\cdot, y))$.
- `ProbabilityTheory.hmmForwardVec`, `ProbabilityTheory.hmmFragmentLikelihood`,
  `ProbabilityTheory.hmmFragmentLikelihood_eq_vecMul_prod`,
  `ProbabilityTheory.hmmFragmentLikelihood_eq_sum_path`: forward state vector, length-$r$
  fragment likelihood $l(s)$, forward matrix product identity, and equality with the sum of joint
  hidden-observation trajectory probabilities.
- `ProbabilityTheory.hmmFragmentLikelihood_nonneg`,
  `ProbabilityTheory.sum_hmmFragmentLikelihood_eq_one`,
  `ProbabilityTheory.hmmFragmentPMF`: nonnegativity, normalization over $\kappa^r$, and induced
  probability mass function on fragments.
- `ProbabilityTheory.expectedFragmentLikelihood`,
  `ProbabilityTheory.expectedFragmentLikelihood_eq_coincidence_prob`,
  `ProbabilityTheory.expectedFragmentLikelihood_sq_le`: expected fragment likelihood
  $\mu = \sum_{s \in \kappa^r} l_0(s) l_1(s)$, coincidence probability of two independent
  length-$r$ fragment realizations, symmetry, $[0, 1]$ bounds, and Cauchy–Schwarz.
- `ProbabilityTheory.hmmFragmentLikelihood_swapBool_one`,
  `ProbabilityTheory.expectedFragmentLikelihood_swapBool_one`: non-vacuity witness evaluations on
  `Bool`.

## References

* Carlos M. Hernandez-Suarez, Osval A. Montesinos-López, *Statistical comparison of Hidden
  Markov Models via Fragment Analysis*, arXiv:2504.21046 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory

universe u v w

section ForwardBasic

variable {ι : Type u} {κ : Type v} {R : Type w} [Mul R]

/-- The forward step matrix $M(y) = P\,\mathrm{Diag}(S(\cdot, y))$ associated with transition
matrix $P$, emission matrix $S$, and observed symbol $y \in \kappa$. -/
@[expose]
def hmmForwardStep (P : Matrix ι ι R) (S : Matrix ι κ R) (y : κ) : Matrix ι ι R :=
  Matrix.of fun i j ↦ P i j * S j y

/-- Definition unfolding for `ProbabilityTheory.hmmForwardStep`. -/
lemma hmmForwardStep_def (P : Matrix ι ι R) (S : Matrix ι κ R) (y : κ) :
    hmmForwardStep P S y = Matrix.of fun i j ↦ P i j * S j y := rfl

/-- Entrywise evaluation of `ProbabilityTheory.hmmForwardStep`. -/
@[simp, grind =]
lemma hmmForwardStep_apply (P : Matrix ι ι R) (S : Matrix ι κ R) (y : κ) (i j : ι) :
    hmmForwardStep P S y i j = P i j * S j y := rfl

end ForwardBasic

section ForwardSemiring

variable {ι : Type u} {κ : Type v} {R : Type w} [Fintype ι] [Semiring R]

/-- Matrix-diagonal factorization $M(y) = P\,\mathrm{Diag}(S(\cdot, y))$. -/
lemma hmmForwardStep_eq_mul_diagonal [DecidableEq ι] (P : Matrix ι ι R) (S : Matrix ι κ R)
    (y : κ) :
    hmmForwardStep P S y = P * Matrix.diagonal (fun i ↦ S i y) := by
  ext i j; simp [Matrix.mul_diagonal]

/-- Forward state distribution vector after observing $s : \mathrm{Fin}\,r \to \kappa$, defined
recursively by $\alpha_0 = \pi^\top$ and $\alpha_{r+1}(s) = \alpha_r(\mathrm{init}(s)) M(s_r)$. -/
@[expose]
def hmmForwardVec (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) :
    (r : ℕ) → (Fin r → κ) → ι → R
  | 0, _ => π
  | r + 1, s => hmmForwardVec π P S r (Fin.init s) ᵥ* hmmForwardStep P S (s (Fin.last r))

/-- Base-case evaluation of `ProbabilityTheory.hmmForwardVec` at length $0$. -/
@[simp, grind =]
lemma hmmForwardVec_zero (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) (s : Fin 0 → κ) :
    hmmForwardVec π P S 0 s = π := rfl

/-- Recursive step evaluation of `ProbabilityTheory.hmmForwardVec` at length $r + 1$. -/
@[simp, grind =]
lemma hmmForwardVec_succ (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) (r : ℕ)
    (s : Fin (r + 1) → κ) :
    hmmForwardVec π P S (r + 1) s =
      hmmForwardVec π P S r (Fin.init s) ᵥ* hmmForwardStep P S (s (Fin.last r)) := rfl

/-- Product-of-forward-matrices identity $\pi^\top \prod_{t < r} M(s_t) = \alpha_r(s)$. -/
lemma init_vecMul_prod_hmmForwardStep [DecidableEq ι] (π : ι → R) (P : Matrix ι ι R)
    (S : Matrix ι κ R) :
    ∀ (r : ℕ) (s : Fin r → κ),
      π ᵥ* (List.ofFn fun t : Fin r ↦ hmmForwardStep P S (s t)).prod = hmmForwardVec π P S r s
  | 0, _ => by simp
  | r + 1, s => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, ← vecMul_vecMul]
    exact congrArg (· ᵥ* hmmForwardStep P S (s (Fin.last r)))
      (init_vecMul_prod_hmmForwardStep π P S r (Fin.init s))

/-- The likelihood $l(s) = \pi^\top M(s_0) M(s_1) \cdots M(s_{r-1}) \mathbf{1}$ of observing a
length-$r$ fragment $s : \mathrm{Fin}\,r \to \kappa$ under $(\pi, P, S)$. -/
@[expose]
def hmmFragmentLikelihood (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) (r : ℕ)
    (s : Fin r → κ) : R :=
  ∑ i, hmmForwardVec π P S r s i

/-- Definition unfolding for `ProbabilityTheory.hmmFragmentLikelihood`. -/
lemma hmmFragmentLikelihood_def (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) (r : ℕ)
    (s : Fin r → κ) :
    hmmFragmentLikelihood π P S r s = ∑ i, hmmForwardVec π P S r s i := rfl

/-- Forward matrix product identity
$l(s) = (\pi^\top \prod_{t < r} M(s_t)) \cdot \mathbf{1}$. -/
theorem hmmFragmentLikelihood_eq_vecMul_prod [DecidableEq ι] (π : ι → R) (P : Matrix ι ι R)
    (S : Matrix ι κ R) (r : ℕ) (s : Fin r → κ) :
    hmmFragmentLikelihood π P S r s =
      (π ᵥ* (List.ofFn fun t : Fin r ↦ hmmForwardStep P S (s t)).prod) ⬝ᵥ 1 := by
  rw [hmmFragmentLikelihood_def, init_vecMul_prod_hmmForwardStep]
  simp [dotProduct]

/-- The empty fragment ($r = 0$) has likelihood $1$ whenever $\sum_i \pi_i = 1$. -/
@[simp, grind =]
lemma hmmFragmentLikelihood_zero {π : ι → R} (hπ : ∑ i, π i = 1) (P : Matrix ι ι R)
    (S : Matrix ι κ R) (s : Fin 0 → κ) :
    hmmFragmentLikelihood π P S 0 s = 1 := by
  rw [hmmFragmentLikelihood_def, hmmForwardVec_zero]
  exact hπ

/-- One-step forward recursion for `ProbabilityTheory.hmmFragmentLikelihood`. -/
lemma hmmFragmentLikelihood_succ (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) (r : ℕ)
    (s : Fin (r + 1) → κ) :
    hmmFragmentLikelihood π P S (r + 1) s =
      ∑ j, (hmmForwardVec π P S r (Fin.init s) ᵥ* P) j * S j (s (Fin.last r)) := by
  rw [hmmFragmentLikelihood_def, hmmForwardVec_succ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [vecMul, dotProduct, mul_assoc, Finset.sum_mul]

end ForwardSemiring

section PathMarginal

variable {ι : Type u} {κ : Type v} {R : Type w} [CommSemiring R]

/-- Joint trajectory weight $\pi(x_0) S(x_0, s_0) \prod_{t < r} P(x_t, x_{t+1}) S(x_{t+1}, s_{t+1})$
of a hidden state path $x : \mathrm{Fin}\,(r + 1) \to \iota$ and observation sequence
$s : \mathrm{Fin}\,(r + 1) \to \kappa$. -/
@[expose]
def hmmPathJointProb (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) (r : ℕ)
    (x : Fin (r + 1) → ι) (s : Fin (r + 1) → κ) : R :=
  π (x 0) * S (x 0) (s 0) *
    ∏ t : Fin r, P (x t.castSucc) (x t.succ) * S (x t.succ) (s t.succ)

/-- Definition unfolding for `ProbabilityTheory.hmmPathJointProb`. -/
lemma hmmPathJointProb_def (π : ι → R) (P : Matrix ι ι R) (S : Matrix ι κ R) (r : ℕ)
    (x : Fin (r + 1) → ι) (s : Fin (r + 1) → κ) :
    hmmPathJointProb π P S r x s =
      π (x 0) * S (x 0) (s 0) *
        ∏ t : Fin r, P (x t.castSucc) (x t.succ) * S (x t.succ) (s t.succ) := rfl

private lemma hmmForwardVec_eq_sum_path_aux [Fintype ι] [DecidableEq ι] {π : ι → R}
    {P : Matrix ι ι R} (hstat : IsStationaryMeasure P π) (S : Matrix ι κ R) :
    ∀ (r : ℕ) (s : Fin (r + 1) → κ) (j : ι),
      hmmForwardVec π P S (r + 1) s j =
        ∑ x : Fin (r + 1) → ι, if x (Fin.last r) = j then hmmPathJointProb π P S r x s else 0
  | 0, s, j => by
    have hπj : ∑ i, π i * P i j = π j := by
      simpa [vecMul, dotProduct] using congr_fun hstat j
    rw [hmmForwardVec_succ, hmmForwardVec_zero]
    simp only [vecMul, dotProduct, hmmForwardStep_apply, Fin.last_zero,
      ← mul_assoc, ← Finset.sum_mul, hπj]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ j)]
    · simp [hmmPathJointProb_def]
    · intro x _ hx
      have h0 : x 0 ≠ j := fun h ↦ hx (funext fun t ↦ by rw [Fin.eq_zero t]; exact h)
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | r + 1, s, j => by
    rw [hmmForwardVec_succ, vecMul, dotProduct]
    simp_rw [hmmForwardVec_eq_sum_path_aux hstat S r (Fin.init s), hmmForwardStep_apply]
    have hsplit : (∑ i : ι, (∑ x : Fin (r + 1) → ι,
        if x (Fin.last r) = i then hmmPathJointProb π P S r x (Fin.init s) else 0) *
          (P i j * S j (s (Fin.last (r + 1))))) =
        ∑ x : Fin (r + 1) → ι,
          hmmPathJointProb π P S r x (Fin.init s) *
            (P (x (Fin.last r)) j * S j (s (Fin.last (r + 1)))) := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    rw [hsplit]
    let e : (Fin (r + 2) → ι) ≃ (Fin (r + 1) → ι) × ι :=
      { toFun := fun y ↦ (Fin.init y, y (Fin.last (r + 1)))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun y ↦ Fin.snoc_init_self y
        right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp e.symm (fun y : Fin (r + 2) → ι ↦
      if y (Fin.last (r + 1)) = j then hmmPathJointProb π P S (r + 1) y s else 0),
      Fintype.sum_prod_type]
    have hinner : ∀ x : Fin (r + 1) → ι,
        (∑ y_last : ι,
          if (e.symm (x, y_last)) (Fin.last (r + 1)) = j then
            hmmPathJointProb π P S (r + 1) (e.symm (x, y_last)) s
          else 0) =
          hmmPathJointProb π P S r x (Fin.init s) *
            (P (x (Fin.last r)) j * S j (s (Fin.last (r + 1)))) := fun x ↦ by
      simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_last, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hmmPathJointProb_def, Fin.init]
      have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
      have hsucc : ∀ k : Fin r, (Fin.snoc x j : Fin (r + 2) → ι) k.castSucc.succ = x k.succ :=
        fun k ↦ by rw [← Fin.castSucc_succ]; exact Fin.snoc_castSucc (α := fun _ ↦ ι) j x k.succ
      rw [h0, Fin.prod_univ_castSucc, ← mul_assoc]
      simp [hsucc]
    simp_rw [hinner]

/-- **Path-marginal factorization**: for every positive fragment length $r + 1$ and stationary
initial distribution $\pi$ ($\pi^\top P = \pi^\top$), the forward matrix product
$l(s) = \pi^\top M(s_0) \cdots M(s_r) \mathbf{1}$ equals the sum over all hidden state
trajectories $x : \mathrm{Fin}\,(r + 1) \to \iota$ of the joint trajectory probability
$\pi(x_0) S(x_0, s_0) \prod_{t < r} P(x_t, x_{t+1}) S(x_{t+1}, s_{t+1})$. -/
theorem hmmFragmentLikelihood_eq_sum_path [Fintype ι] {π : ι → R} {P : Matrix ι ι R}
    (hstat : IsStationaryMeasure P π) (S : Matrix ι κ R) (r : ℕ) (s : Fin (r + 1) → κ) :
    hmmFragmentLikelihood π P S (r + 1) s =
      ∑ x : Fin (r + 1) → ι, hmmPathJointProb π P S r x s := by
  classical
  rw [hmmFragmentLikelihood_def]
  simp_rw [hmmForwardVec_eq_sum_path_aux hstat S r s]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

end PathMarginal

section NonnegAndNormalization

variable {ι : Type u} {κ : Type v} {R : Type w}
variable [Fintype ι] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Entrywise nonnegativity of `ProbabilityTheory.hmmForwardVec`. -/
lemma hmmForwardVec_nonneg {π : ι → R} {P : Matrix ι ι R} {S : Matrix ι κ R}
    (hπ0 : ∀ i, 0 ≤ π i) (hP0 : ∀ i j, 0 ≤ P i j) (hS0 : ∀ i y, 0 ≤ S i y) :
    ∀ (r : ℕ) (s : Fin r → κ) (i : ι), 0 ≤ hmmForwardVec π P S r s i
  | 0, _, i => hπ0 i
  | r + 1, s, j => by
    rw [hmmForwardVec_succ]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hmmForwardVec_nonneg hπ0 hP0 hS0 r (Fin.init s) i)
      (mul_nonneg (hP0 i j) (hS0 j (s (Fin.last r))))

/-- Nonnegativity of `ProbabilityTheory.hmmFragmentLikelihood`. -/
lemma hmmFragmentLikelihood_nonneg [Fintype κ] {π : ι → R} {P : Matrix ι ι R}
    {S : Matrix ι κ R} (hπ0 : ∀ i, 0 ≤ π i) (hP : IsStochasticMatrix P)
    (hS : IsStochasticMatrix S) (r : ℕ) (s : Fin r → κ) :
    0 ≤ hmmFragmentLikelihood π P S r s := by
  rw [hmmFragmentLikelihood_def]
  exact Finset.sum_nonneg fun i _ ↦ hmmForwardVec_nonneg hπ0 hP.nonneg hS.nonneg r s i

omit [IsOrderedRing R] in
private lemma sum_sum_hmmForwardVec_eq_one [Fintype κ] {π : ι → R} {P : Matrix ι ι R}
    {S : Matrix ι κ R} (hπ1 : ∑ i, π i = 1) (hP : IsStochasticMatrix P)
    (hS : IsStochasticMatrix S) :
    ∀ r : ℕ, ∑ s : Fin r → κ, ∑ i, hmmForwardVec π P S r s i = 1
  | 0 => by
    rw [Fintype.sum_unique]
    exact hπ1
  | r + 1 => by
    let e : (Fin (r + 1) → κ) ≃ (Fin r → κ) × κ :=
      { toFun := fun s ↦ (Fin.init s, s (Fin.last r))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun s ↦ Fin.snoc_init_self s
        right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp e.symm
      (fun s : Fin (r + 1) → κ ↦ ∑ i, hmmForwardVec π P S (r + 1) s i), Fintype.sum_prod_type]
    have hstep : ∀ s' : Fin r → κ,
        (∑ y : κ, ∑ j : ι, hmmForwardVec π P S (r + 1) (e.symm (s', y)) j) =
          ∑ i : ι, hmmForwardVec π P S r s' i := fun s' ↦ by
      simp only [e, Equiv.coe_fn_symm_mk, hmmForwardVec_succ, Fin.init_snoc,
        Fin.snoc_last, vecMul, dotProduct, hmmForwardStep_apply]
      rw [Finset.sum_comm]
      have h1 : ∀ j : ι,
          (∑ y : κ, (∑ i : ι, hmmForwardVec π P S r s' i * P i j) * S j y) =
            ∑ i : ι, hmmForwardVec π P S r s' i * P i j := fun j ↦ by
        rw [← Finset.mul_sum, hS.row_sum j, mul_one]
      have h2 : ∀ y : κ, ∀ j : ι,
          (∑ i : ι, hmmForwardVec π P S r s' i * (P i j * S j y)) =
            (∑ i : ι, hmmForwardVec π P S r s' i * P i j) * S j y := fun y j ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
      simp_rw [h2, h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, hP.row_sum i, mul_one]
    exact (Finset.sum_congr rfl fun s' _ ↦ hstep s').trans
      (sum_sum_hmmForwardVec_eq_one hπ1 hP hS r)

omit [IsOrderedRing R] in
/-- **Fragment likelihood normalization**: when $\sum_i \pi_i = 1$ and $P, S$ are row-stochastic,
the fragment likelihoods sum to $1$ over all $|\kappa|^r$ sequences
$s : \mathrm{Fin}\,r \to \kappa$. -/
theorem sum_hmmFragmentLikelihood_eq_one [Fintype κ] {π : ι → R} {P : Matrix ι ι R}
    {S : Matrix ι κ R} (hπ1 : ∑ i, π i = 1) (hP : IsStochasticMatrix P)
    (hS : IsStochasticMatrix S) (r : ℕ) :
    ∑ s : Fin r → κ, hmmFragmentLikelihood π P S r s = 1 := by
  simp_rw [hmmFragmentLikelihood_def]
  exact sum_sum_hmmForwardVec_eq_one hπ1 hP hS r

/-- Every fragment likelihood is at most $1$. -/
lemma hmmFragmentLikelihood_le_one [Fintype κ] {π : ι → R} {P : Matrix ι ι R}
    {S : Matrix ι κ R} (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hP : IsStochasticMatrix P)
    (hS : IsStochasticMatrix S) (r : ℕ) (s : Fin r → κ) :
    hmmFragmentLikelihood π P S r s ≤ 1 := by
  rw [← sum_hmmFragmentLikelihood_eq_one hπ1 hP hS r]
  exact Finset.single_le_sum
    (fun s' _ ↦ hmmFragmentLikelihood_nonneg hπ0 hP hS r s') (Finset.mem_univ s)

/-- Expected fragment likelihood $\mu = \sum_{s \in \kappa^r} l_0(s) l_1(s)$ of a candidate model
$(\pi_1, P_1, S_1)$ when fragments of length $r$ are generated by $(\pi_0, P_0, S_0)$. -/
@[expose]
def expectedFragmentLikelihood {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R) (r : ℕ) : R :=
  ∑ s : Fin r → κ, hmmFragmentLikelihood π₀ P₀ S₀ r s * hmmFragmentLikelihood π₁ P₁ S₁ r s

omit [Fintype ι] [PartialOrder R] [IsOrderedRing R] in
/-- Definition unfolding for `ProbabilityTheory.expectedFragmentLikelihood`. -/
lemma expectedFragmentLikelihood_def {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R) (r : ℕ) :
    expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r =
      ∑ s : Fin r → κ,
        hmmFragmentLikelihood π₀ P₀ S₀ r s * hmmFragmentLikelihood π₁ P₁ S₁ r s := rfl

omit [Fintype ι] [PartialOrder R] [IsOrderedRing R] in
/-- Symmetry $\mu(M_0, M_1; r) = \mu(M_1, M_0; r)$ of expected fragment likelihoods. -/
lemma expectedFragmentLikelihood_comm {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R) (r : ℕ) :
    expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r =
      expectedFragmentLikelihood π₁ P₁ S₁ π₀ P₀ S₀ r := by
  simp only [expectedFragmentLikelihood_def, mul_comm]

omit [Fintype ι] in
/-- Nonnegativity $0 \le \mu(M_0, M_1; r)$ of expected fragment likelihoods. -/
lemma expectedFragmentLikelihood_nonneg {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    {π₀ : ι₀ → R} {P₀ : Matrix ι₀ ι₀ R} {S₀ : Matrix ι₀ κ R}
    {π₁ : ι₁ → R} {P₁ : Matrix ι₁ ι₁ R} {S₁ : Matrix ι₁ κ R}
    (hπ₀0 : ∀ i, 0 ≤ π₀ i) (hP₀ : IsStochasticMatrix P₀) (hS₀ : IsStochasticMatrix S₀)
    (hπ₁0 : ∀ i, 0 ≤ π₁ i) (hP₁ : IsStochasticMatrix P₁) (hS₁ : IsStochasticMatrix S₁)
    (r : ℕ) :
    0 ≤ expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r :=
  Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hmmFragmentLikelihood_nonneg hπ₀0 hP₀ hS₀ r s)
      (hmmFragmentLikelihood_nonneg hπ₁0 hP₁ hS₁ r s)

omit [Fintype ι] in
/-- Upper bound $\mu(M_0, M_1; r) \le 1$ on expected fragment likelihoods. -/
lemma expectedFragmentLikelihood_le_one {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype κ]
    {π₀ : ι₀ → R} {P₀ : Matrix ι₀ ι₀ R} {S₀ : Matrix ι₀ κ R}
    {π₁ : ι₁ → R} {P₁ : Matrix ι₁ ι₁ R} {S₁ : Matrix ι₁ κ R}
    (hπ₀0 : ∀ i, 0 ≤ π₀ i) (hπ₀1 : ∑ i, π₀ i = 1) (hP₀ : IsStochasticMatrix P₀)
    (hS₀ : IsStochasticMatrix S₀) (hπ₁0 : ∀ i, 0 ≤ π₁ i) (hπ₁1 : ∑ i, π₁ i = 1)
    (hP₁ : IsStochasticMatrix P₁) (hS₁ : IsStochasticMatrix S₁) (r : ℕ) :
    expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r ≤ 1 := by
  calc expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r
      ≤ ∑ s : Fin r → κ, hmmFragmentLikelihood π₀ P₀ S₀ r s * 1 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (hmmFragmentLikelihood_le_one hπ₁0 hπ₁1 hP₁ hS₁ r s)
          (hmmFragmentLikelihood_nonneg hπ₀0 hP₀ hS₀ r s)
    _ = 1 := by simp [sum_hmmFragmentLikelihood_eq_one hπ₀1 hP₀ hS₀ r]

end NonnegAndNormalization

section LinearOrderedRing

variable {ι₀ ι₁ : Type*} {κ : Type v} {R : Type w}
variable [Fintype ι₀] [Fintype ι₁] [Fintype κ] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Cauchy–Schwarz inequality** $\mu(M_0, M_1; r)^2 \le \mu(M_0, M_0; r)\,\mu(M_1, M_1; r)$ for
expected fragment likelihoods. -/
theorem expectedFragmentLikelihood_sq_le
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R) (r : ℕ) :
    expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r ^ 2 ≤
      expectedFragmentLikelihood π₀ P₀ S₀ π₀ P₀ S₀ r *
        expectedFragmentLikelihood π₁ P₁ S₁ π₁ P₁ S₁ r := by
  simpa only [expectedFragmentLikelihood_def, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → κ))
      (fun s ↦ hmmFragmentLikelihood π₀ P₀ S₀ r s) (fun s ↦ hmmFragmentLikelihood π₁ P₁ S₁ r s)

end LinearOrderedRing

section RealPMF

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

/-- The probability mass function on length-$r$ sequences $\kappa^r$ induced by a real-valued
hidden Markov model $(\pi, P, S)$. -/
@[expose]
noncomputable def hmmFragmentPMF (π : ι → ℝ) (P : Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hP : IsStochasticMatrix P)
    (hS : IsStochasticMatrix S) (r : ℕ) :
    PMF (Fin r → κ) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (hmmFragmentLikelihood π P S r s)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hmmFragmentLikelihood_nonneg hπ0 hP hS r s,
      sum_hmmFragmentLikelihood_eq_one hπ1 hP hS r, ENNReal.ofReal_one]

/-- Pointwise mass evaluation of `ProbabilityTheory.hmmFragmentPMF`. -/
@[simp, grind =]
lemma hmmFragmentPMF_apply (π : ι → ℝ) (P : Matrix ι ι ℝ) (S : Matrix ι κ ℝ)
    (hπ0 : ∀ i, 0 ≤ π i) (hπ1 : ∑ i, π i = 1) (hP : IsStochasticMatrix P)
    (hS : IsStochasticMatrix S) (r : ℕ) (s : Fin r → κ) :
    hmmFragmentPMF π P S hπ0 hπ1 hP hS r s = ENNReal.ofReal (hmmFragmentLikelihood π P S r s) := rfl

/-- Real-valued singleton measure of `ProbabilityTheory.hmmFragmentPMF`. -/
@[simp, grind =]
lemma hmmFragmentPMF_toMeasure_real_singleton [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (π : ι → ℝ) (P : Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) (hP : IsStochasticMatrix P) (hS : IsStochasticMatrix S) (r : ℕ)
    (s : Fin r → κ) :
    (hmmFragmentPMF π P S hπ0 hπ1 hP hS r).toMeasure.real {s} =
      hmmFragmentLikelihood π P S r s := by
  rw [Measure.real, PMF.toMeasure_apply_singleton, hmmFragmentPMF_apply,
    ENNReal.toReal_ofReal (hmmFragmentLikelihood_nonneg hπ0 hP hS r s)]
  exact MeasurableSet.singleton s

omit [Fintype ι] in
/-- **Coincidence probability identity**: for two independent length-$r$ sequences drawn from
`hmmFragmentPMF` for $(\pi_0, P_0, S_0)$ and $(\pi_1, P_1, S_1)$, the probability that they
coincide equals `ProbabilityTheory.expectedFragmentLikelihood`. -/
theorem expectedFragmentLikelihood_eq_coincidence_prob {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {π₀ : ι₀ → ℝ} {P₀ : Matrix ι₀ ι₀ ℝ} {S₀ : Matrix ι₀ κ ℝ}
    {π₁ : ι₁ → ℝ} {P₁ : Matrix ι₁ ι₁ ℝ} {S₁ : Matrix ι₁ κ ℝ}
    (hπ₀0 : ∀ i, 0 ≤ π₀ i) (hπ₀1 : ∑ i, π₀ i = 1) (hP₀ : IsStochasticMatrix P₀)
    (hS₀ : IsStochasticMatrix S₀) (hπ₁0 : ∀ i, 0 ≤ π₁ i) (hπ₁1 : ∑ i, π₁ i = 1)
    (hP₁ : IsStochasticMatrix P₁) (hS₁ : IsStochasticMatrix S₁) (r : ℕ) :
    ((hmmFragmentPMF π₀ P₀ S₀ hπ₀0 hπ₀1 hP₀ hS₀ r).toMeasure.prod
      (hmmFragmentPMF π₁ P₁ S₁ hπ₁0 hπ₁1 hP₁ hS₁ r).toMeasure).real
        {p : (Fin r → κ) × (Fin r → κ) | p.1 = p.2} =
      expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r := by
  classical
  have hdiag : ({p : (Fin r → κ) × (Fin r → κ) | p.1 = p.2} : Set ((Fin r → κ) × (Fin r → κ))) =
      ⋃ s ∈ (Finset.univ : Finset (Fin r → κ)), ({s} ×ˢ {s}) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_prod,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨b, h, rfl⟩, fun ⟨s, ha, hb⟩ ↦ ha.trans hb.symm⟩
  have hdisj : ((Finset.univ : Finset (Fin r → κ)) : Set (Fin r → κ)).PairwiseDisjoint
      (fun s : Fin r → κ ↦ ({s} ×ˢ {s})) := by
    intro s _ t _ hst
    rw [Function.onFun, Set.disjoint_left]
    intro ⟨a, b⟩ ha hb
    simp only [Set.mem_prod, Set.mem_singleton_iff] at ha hb
    exact hst (ha.1.symm.trans hb.1)
  have hmeas : ∀ s ∈ (Finset.univ : Finset (Fin r → κ)), MeasurableSet ({s} ×ˢ {s}) :=
    fun s _ ↦ (MeasurableSet.singleton s).prod (MeasurableSet.singleton s)
  rw [hdiag, Measure.real, measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _, expectedFragmentLikelihood_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Measure.prod_prod, PMF.toMeasure_apply_singleton _ s (MeasurableSet.singleton s),
    PMF.toMeasure_apply_singleton _ s (MeasurableSet.singleton s),
    hmmFragmentPMF_apply, hmmFragmentPMF_apply,
    ← ENNReal.ofReal_mul (hmmFragmentLikelihood_nonneg hπ₀0 hP₀ hS₀ r s),
    ENNReal.toReal_ofReal (mul_nonneg (hmmFragmentLikelihood_nonneg hπ₀0 hP₀ hS₀ r s)
      (hmmFragmentLikelihood_nonneg hπ₁0 hP₁ hS₁ r s))]

omit [Fintype ι] [Fintype κ] in
/-- Non-vacuity witness: on `Bool` with $\pi = (1/2, 1/2)$, swap transition matrix, and biased
emission matrix $((3/4, 1/4), (1/4, 3/4))$, every length-$1$ symbol has likelihood $1/2$. -/
lemma hmmFragmentLikelihood_swapBool_one (s : Fin 1 → Bool) :
    hmmFragmentLikelihood (fun _ : Bool ↦ (1 / 2 : ℝ))
      (Matrix.of fun i j : Bool ↦ if i ≠ j then 1 else 0)
      (Matrix.of fun b y : Bool ↦ if b = y then 3 / 4 else 1 / 4) 1 s = 1 / 2 := by
  rw [hmmFragmentLikelihood_succ]
  simp only [hmmForwardVec_zero, vecMul, dotProduct, Fintype.sum_bool, Matrix.of_apply,
    Fin.last_zero]
  cases s 0 <;> simp <;> norm_num

omit [Fintype ι] [Fintype κ] in
/-- Non-vacuity witness: self-coincidence probability $\mu = 1/2$ at length $1$ on `Bool`. -/
lemma expectedFragmentLikelihood_swapBool_one :
    expectedFragmentLikelihood (fun _ : Bool ↦ (1 / 2 : ℝ))
      (Matrix.of fun i j : Bool ↦ if i ≠ j then 1 else 0)
      (Matrix.of fun b y : Bool ↦ if b = y then 3 / 4 else 1 / 4)
      (fun _ : Bool ↦ (1 / 2 : ℝ))
      (Matrix.of fun i j : Bool ↦ if i ≠ j then 1 else 0)
      (Matrix.of fun b y : Bool ↦ if b = y then 3 / 4 else 1 / 4) 1 = 1 / 2 := by
  simp only [expectedFragmentLikelihood_def, hmmFragmentLikelihood_swapBool_one]
  have hcard : Fintype.card (Fin 1 → Bool) = 2 := by simp
  rw [Finset.sum_const, Finset.card_univ, hcard]
  norm_num

end RealPMF

end ProbabilityTheory
