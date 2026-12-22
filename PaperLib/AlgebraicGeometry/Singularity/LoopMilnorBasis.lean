/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Singularity.AtomicExponent
public import PaperLib.AlgebraicGeometry.Singularity.MonomialMilnorBasis

/-!
# Monomial Bases and Poincaré Duality for Loop Invertible Milnor Algebras

Constructive monomial `Module.Basis` structures and Poincaré duality grading symmetries for the
polynomial Milnor algebras `MvPolynomial.MilnorAlgebra` and weighted-homogeneous Jacobian pieces
`MvPolynomial.weightedJacobianPiece` of Kreuzer--Skarke atomic loop invertible polynomials
$W_{L(a)} = \sum_{i = 0}^{n - 1} X_i^{a_i} X_{(i + 1) \bmod n}$ ($n \ge 2$, $a_i \ge 2$) and their
Berglund--Hübsch transposes $W_{L(a)^{\mathsf{T}}}$, established via confluent monomial normal
forms.

## Main definitions

- `Matrix.loopDualExponent`: Poincaré duality involution $\mu^\vee_i = a_i - 1 - \mu_i$ on the
  standard loop monomial box $\{ \mu \in \mathbb{N}^n \mid \forall i,\; \mu_i < a_i \}$.
- `MvPolynomial.loopMilnorBasis`, `MvPolynomial.loopTransposeMilnorBasis`: canonical monomial
  $K$-bases of $M(W_{L(a)})$ and $M(W_{L(a)^{\mathsf{T}}})$ over any characteristic-zero field $K$.
- `MvPolynomial.loopWeightedJacobianBasis`, `MvPolynomial.loopTransposeWeightedJacobianBasis`:
  restricted monomial $K$-bases of the weighted-homogeneous Jacobian pieces $M(W_{L(a)})_m$ and
  $M(W_{L(a)^{\mathsf{T}}})_m$.

## Main results

- `Matrix.loopDualExponent_lt`, `Matrix.loopDualExponent_loopDualExponent`,
  `Matrix.sum_mul_add_loopDualExponent_eq`, `Matrix.sum_mul_le_of_lt_loop`: involution property and
  weighted degree identities for `Matrix.loopDualExponent`.
- `MvPolynomial.X_pow_mul_X_finRotate_mem_jacobianIdeal_loop`: Jacobian ideal membership of every
  loop summand $X_i^{a_i} X_{(i + 1) \bmod n}$ in characteristic zero.
- `MvPolynomial.finrank_milnorAlgebra_loopExponentMatrix`,
  `MvPolynomial.finrank_weightedJacobianPiece_loopExponentMatrix`,
  `MvPolynomial.finrank_weightedJacobianPiece_loopTranspose`: exact Milnor dimension
  $\prod_{i = 0}^{n - 1} a_i$ and graded piece dimensions.
- `MvPolynomial.loopWeight_eq_of_isWeightedHomogeneous`,
  `MvPolynomial.weightedJacobianPiece_loopExponentMatrix_eq_bot_of_gt`,
  `MvPolynomial.finrank_weightedJacobianPiece_loopExponentMatrix_symm`,
  `MvPolynomial.finrank_weightedJacobianPiece_loopExponentMatrix_zero`,
  `MvPolynomial.weightedJacobianPiece_loopTranspose_eq_bot_of_gt`,
  `MvPolynomial.finrank_weightedJacobianPiece_loopTranspose_symm`,
  `MvPolynomial.finrank_weightedJacobianPiece_loopTranspose_zero`: weight equations, top-degree
  vanishing above $n D - 2 \sum_i w_i$, Poincaré duality dimension symmetry, and degree-$0$
  dimension $1$.
- `MvPolynomial.finrank_milnorAlgebra_loop22ExponentMatrix`: concrete $2 \times 2$ loop Milnor
  dimension witness $\dim_K M(X_0^2 X_1 + X_1^2 X_0) = 4$.

## Implementation notes

- `Matrix.loopDualExponent` is marked `@[expose]` for direct coordinate unfolding, while the
  monomial `Module.Basis` constructions remain opaque behind their `@[simp, grind =]` evaluation
  lemmas.
- Linear independence over any commutative ring $K$ is proved via a deterministic reduction
  projection functional using the exact commutativity of non-adjacent reduction steps and a
  weight-based pigeonhole bound.

## References

- M. Kreuzer, R. Schimmrigk, and H. Skarke, *Abelian Landau--Ginzburg orbifolds and mirror
  symmetry*, Nuclear Physics B **372** (1992), 61--86.
- M. Kreuzer, *The mirror map for invertible LG models*, Physics Letters B **328** (1994),
  312--318.
- M. Kreuzer and H. Skarke, *On the classification of quasihomogeneous functions*, Communications
  in Mathematical Physics **150** (1992), 137--147.
- P. Berglund and T. Hübsch, *A generalized construction of mirror manifolds*, Nuclear Physics B
  **393** (1993), 377--391.
- [D. A. Cox, J. Little, and D. O'Shea, *Ideals, varieties, and algorithms*][coxlittleoshea1997],
  2nd ed., Undergraduate Texts in Mathematics, Springer, 1997, ISBN 978-0-387-94680-1.
- [D. Eisenbud, *Commutative algebra*][Eisenbud1995], Graduate Texts in Mathematics, Springer,
  1995, ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
* Alexander Belavin, Vladimir Belavin, Gleb Koshevoy, *Periods of the multiple
  Berglund–Hübsch–Krawitz mirrors*, arXiv:2012.03320 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

section LoopDualExponent

/-- Poincaré duality exponent involution $\mu^\vee_i = a_i - 1 - \mu_i$ on the standard loop
monomial box $\{ \mu \in \mathbb{N}^n \mid \forall i,\; \mu_i < a_i \}$. -/
@[expose] def loopDualExponent {n : ℕ} (a μ : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ a i - 1 - μ i

/-- Definitional formula for `Matrix.loopDualExponent`. -/
theorem loopDualExponent_def {n : ℕ} (a μ : Fin n → ℕ) :
    loopDualExponent a μ = fun i ↦ a i - 1 - μ i := rfl

/-- Coordinate evaluation of `Matrix.loopDualExponent`. -/
@[simp, grind =]
theorem loopDualExponent_apply {n : ℕ} (a μ : Fin n → ℕ) (i : Fin n) :
    loopDualExponent a μ i = a i - 1 - μ i := rfl

/-- Coordinatewise strict bound for `Matrix.loopDualExponent` on the standard loop box. -/
theorem loopDualExponent_lt {n : ℕ} {a μ : Fin n → ℕ}
    (hμ : ∀ i : Fin n, μ i < a i) (i : Fin n) :
    loopDualExponent a μ i < a i := by
  have := hμ i
  rw [loopDualExponent_apply]
  omega

/-- Involution property of `Matrix.loopDualExponent` on the standard loop box. -/
@[grind =]
theorem loopDualExponent_loopDualExponent {n : ℕ} {a μ : Fin n → ℕ}
    (hμ : ∀ i : Fin n, μ i < a i) :
    loopDualExponent a (loopDualExponent a μ) = μ := by
  ext i
  have := hμ i
  simp only [loopDualExponent_apply]
  omega

/-- Poincaré duality weight identity for loop exponent tuples: for any weight vector $w$ satisfying
$a_r w_r + w_{(r + 1) \bmod n} = D$, the weights of $\mu$ and $\mu^\vee$ sum to
$n D - 2 \sum_i w_i$. -/
theorem sum_mul_add_loopDualExponent_eq {n : ℕ} {a μ w : Fin n → ℕ} {D : ℕ}
    (hμ : ∀ i : Fin n, μ i < a i) (hw : ∀ r : Fin n, a r * w r + w (finRotate n r) = D) :
    ∑ i : Fin n, w i * μ i + ∑ i : Fin n, w i * loopDualExponent a μ i + 2 * ∑ i : Fin n, w i =
      n * D := by
  have hrot : ∑ i : Fin n, w i = ∑ i : Fin n, w (finRotate n i) :=
    (Equiv.sum_comp (finRotate n) w).symm
  have hsum : ∑ i : Fin n, (w i * μ i + w i * loopDualExponent a μ i + 2 * w i) =
      ∑ i : Fin n, (a i * w i + w i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hμ i
    rw [loopDualExponent_apply]
    have hcoord : μ i + (a i - 1 - μ i) + 2 = a i + 1 := by omega
    calc w i * μ i + w i * (a i - 1 - μ i) + 2 * w i
        = w i * (μ i + (a i - 1 - μ i) + 2) := by ring
      _ = a i * w i + w i := by rw [hcoord]; ring
  calc ∑ i : Fin n, w i * μ i + ∑ i : Fin n, w i * loopDualExponent a μ i + 2 * ∑ i : Fin n, w i
      = ∑ i : Fin n, (w i * μ i + w i * loopDualExponent a μ i + 2 * w i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin n, (a i * w i + w i) := hsum
    _ = (∑ i : Fin n, a i * w i) + ∑ i : Fin n, w i := Finset.sum_add_distrib
    _ = (∑ i : Fin n, a i * w i) + ∑ i : Fin n, w (finRotate n i) := by rw [hrot]
    _ = ∑ i : Fin n, (a i * w i + w (finRotate n i)) := Finset.sum_add_distrib.symm
    _ = ∑ _ : Fin n, D := Finset.sum_congr rfl fun i _ ↦ hw i
    _ = n * D := by simp

/-- Upper weight bound $\sum_i w_i \mu_i + 2 \sum_i w_i \le n D$ for every standard loop
exponent tuple $\mu_i < a_i$. -/
theorem sum_mul_le_of_lt_loop {n : ℕ} {a μ w : Fin n → ℕ} {D : ℕ}
    (hμ : ∀ i : Fin n, μ i < a i) (hw : ∀ r : Fin n, a r * w r + w (finRotate n r) = D) :
    ∑ i : Fin n, w i * μ i + 2 * ∑ i : Fin n, w i ≤ n * D := by
  have := sum_mul_add_loopDualExponent_eq hμ hw
  omega

end LoopDualExponent

end Matrix

namespace MvPolynomial

open scoped Matrix

section LoopMilnorBasis

private lemma sum_eq_add_of_ne_zero {ι M : Type*} [Fintype ι] [AddCommMonoid M] {i j : ι}
    (hij : j ≠ i) (f : ι → M) (h0 : ∀ k : ι, k ≠ i → k ≠ j → f k = 0) :
    (∑ k : ι, f k) = f i + f j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun k _ hk ↦
      h0 k (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h])),
    Finset.sum_pair hij.symm]

private lemma finRotate_ne_self_mv {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i :=
  Equiv.Perm.mem_supportFinset_iff.mp
    (by rw [supportFinset_finRotate_of_le hn]; exact Finset.mem_univ i)

private lemma coe_finRotate_eq_mod {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate]
    by_cases hlast : i = Fin.last m
    · subst hlast; simp
    · have hi : i.val + 1 < m + 1 := by have := Fin.val_lt_last hlast; omega
      simp [hlast, Nat.mod_eq_of_lt hi]

private lemma pderiv_invertiblePoly_loopExponentMatrix {K : Type*} [CommSemiring K] {n : ℕ}
    (hn : 2 ≤ n) (a : Fin n → ℕ) (j : Fin n) :
    pderiv j (invertiblePoly K (Matrix.loopExponentMatrix a)) =
      C (a j : K) * (X j : MvPolynomial (Fin n) K) ^ (a j - 1) * X (finRotate n j) +
        X ((finRotate n).symm j) ^ a ((finRotate n).symm j) := by
  rw [Matrix.invertiblePoly_loopExponentMatrix hn a, map_sum]
  let jp : Fin n := (finRotate n).symm j
  have hjp_ne : jp ≠ j := fun h ↦ finRotate_ne_self_mv hn j
    (by
      have hc := congrArg (finRotate n) h
      dsimp [jp] at hc
      rw [Equiv.apply_symm_apply] at hc
      exact hc.symm)
  rw [sum_eq_add_of_ne_zero hjp_ne _ fun i hij hijp ↦ by
    have hrne : finRotate n i ≠ j := fun h ↦
      hijp (by dsimp [jp]; rw [← h, Equiv.symm_apply_apply])
    rw [(pderiv j).leibniz, (pderiv j).leibniz_pow, pderiv_X, pderiv_X, Pi.single_eq_of_ne hrne,
      Pi.single_eq_of_ne hij, smul_zero, smul_zero, smul_zero, smul_zero, add_zero]]
  congr 1
  · rw [(pderiv j).leibniz, (pderiv j).leibniz_pow, pderiv_X, pderiv_X,
      Pi.single_eq_of_ne (finRotate_ne_self_mv hn j), Pi.single_eq_same, smul_zero, zero_add,
      smul_eq_mul, smul_eq_mul, mul_one, nsmul_eq_mul, ← C_eq_natCast]
    ring
  · rw [show finRotate n jp = j from Equiv.apply_symm_apply _ j, (pderiv j).leibniz,
      (pderiv j).leibniz_pow, pderiv_X, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne hjp_ne,
      smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul, mul_one]

private lemma prod_neg_cast_pow_ne_one {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {R : ℕ} (hR : 1 ≤ R) :
    ((∏ i : Fin n, -(a i : K)) ^ R) ≠ 1 := by
  intro h
  have hnat := congrArg Int.natAbs (Int.cast_eq_one.mp
    (show (((∏ i : Fin n, -(a i : ℤ)) ^ R : ℤ) : K) = 1 by push_cast; exact h))
  rw [Int.natAbs_pow, Int.natAbs_prod,
    show (∏ i : Fin n, (-(a i : ℤ)).natAbs) = ∏ i : Fin n, a i from
      Finset.prod_congr rfl fun i _ ↦ by rw [Int.natAbs_neg, Int.natAbs_natCast]] at hnat
  have i0 : Fin n := ⟨0, by omega⟩
  have h2 : 2 ≤ ∏ i : Fin n, a i := le_trans (ha i0)
    (Finset.single_le_prod (fun i _ ↦ le_trans (by decide) (ha i)) (Finset.mem_univ i0))
  have := Nat.le_self_pow (by omega : R ≠ 0) (∏ i : Fin n, a i)
  omega

/-- Over a field $K$ of characteristic zero, for any canonical loop block $L(a)$ ($n \ge 2$,
$a_i \ge 2$), every loop monomial $X_i^{a_i} X_{(i + 1) \bmod n}$ belongs to the Jacobian ideal. -/
theorem X_pow_mul_X_finRotate_mem_jacobianIdeal_loop {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) (i : Fin n) :
    (X i : MvPolynomial (Fin n) K) ^ a i * X (finRotate n i) ∈
      jacobianIdeal (invertiblePoly K (Matrix.loopExponentMatrix a)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let W := invertiblePoly K (Matrix.loopExponentMatrix a)
  let u : Fin (m + 2) → MilnorAlgebra W :=
    fun k ↦ mkMilnor W (X k ^ a k * X (finRotate (m + 2) k))
  -- Step 1: Cyclic Milnor relation `u k = -(a (finRotate (m + 2) k)) • u (finRotate (m + 2) k)`.
  have hstep : ∀ k, u k = -(a (finRotate (m + 2) k) : K) • u (finRotate (m + 2) k) := fun k ↦ by
    let j := finRotate (m + 2) k
    have h0 : mkMilnor W (X j * pderiv j W) = 0 := by
      rw [map_mul, RingTheory.mkMilnor_derivation, mul_zero]
    rw [pderiv_invertiblePoly_loopExponentMatrix hn a j, mul_add,
      show (finRotate (m + 2)).symm j = k from Equiv.symm_apply_apply _ k,
      show X j * (C (a j : K) * X j ^ (a j - 1) * X (finRotate (m + 2) j)) =
        C (a j : K) * (X j ^ a j * X (finRotate (m + 2) j)) by
        rw [show X j * (C (a j : K) * X j ^ (a j - 1) * X (finRotate (m + 2) j)) =
          C (a j : K) * ((X j ^ (a j - 1) * X j) * X (finRotate (m + 2) j)) by ring,
          ← pow_succ, show a j - 1 + 1 = a j by have := ha j; omega],
      mul_comm (X j), map_add, map_mul, ← algebraMap_eq, AlgHom.commutes,
      ← Algebra.smul_def] at h0
    dsimp only [u]
    dsimp only [j] at h0
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h0
  -- Step 2: Iterate around the `(m + 2)`-cycle to show `u 0 = 0`.
  have hiter : ∀ t (ht : t ≤ m + 1),
      u 0 = (∏ r : Fin t, -(a ⟨r.val + 1, by omega⟩ : K)) • u ⟨t, by omega⟩ := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [ih (by omega), hstep ⟨t, by omega⟩, finRotate_of_lt (by omega), smul_smul,
        Fin.prod_univ_castSucc]
      rfl
  have hfull := hiter (m + 1) (le_refl _)
  rw [hstep ⟨m + 1, by omega⟩,
    show finRotate (m + 2) ⟨m + 1, by omega⟩ = 0 from finRotate_last', smul_smul,
    show (∏ r : Fin (m + 1), -(a ⟨r.val + 1, by omega⟩ : K)) * -(a 0 : K) =
      ∏ k : Fin (m + 2), -(a k : K) by
      rw [Fin.prod_univ_succ (f := fun k : Fin (m + 2) ↦ -(a k : K)), mul_comm]
      rfl] at hfull
  have hu0 : u 0 = 0 := (smul_eq_zero.mp (show (1 - ∏ k : Fin (m + 2), -(a k : K)) • u 0 = 0 by
    rw [sub_smul, one_smul, ← hfull, sub_self])).resolve_left (sub_ne_zero.mpr
      (Ne.symm (by simpa using prod_neg_cast_pow_ne_one hn ha (le_refl 1))))
  -- Step 3: Propagate vanishing from `u 0` to `u i`.
  have hi := hiter i.val (by omega)
  rw [show (⟨i.val, by omega⟩ : Fin (m + 2)) = i from Fin.ext rfl, hu0] at hi
  exact RingTheory.mkMilnor_eq_zero_iff.mp ((smul_eq_zero.mp hi.symm).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun r _ ↦ neg_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (by have := ha ⟨r.val + 1, by omega⟩; omega))))

private def loopStep {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (μ : Fin n → ℕ) : Fin n → ℕ :=
  fun k ↦ (μ k - if k = i then a i else 0) +
    (if k = finRotate n i then a (finRotate n i) - 1 else 0) +
    (if k = finRotate n (finRotate n i) then 1 else 0)

private lemma loopStep_comm {n : ℕ} {a : Fin n → ℕ} {i j : Fin n} {μ : Fin n → ℕ}
    (hij : i ≠ j) (hi : a i ≤ μ i) (hj : a j ≤ μ j) :
    loopStep a j (loopStep a i μ) = loopStep a i (loopStep a j μ) := by
  ext k
  dsimp [loopStep]
  split_ifs <;> simp_all <;> omega

private lemma mkMilnor_prod_loopStep {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} {i : Fin n} {μ : Fin n → ℕ} (hi : a i ≤ μ i) :
    mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ k : Fin n, X k ^ μ k) =
      -(a (finRotate n i) : K) • mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a))
        (∏ k : Fin n, X k ^ loopStep a i μ k) := by
  let W := invertiblePoly K (Matrix.loopExponentMatrix a)
  let x : Fin n → MilnorAlgebra W := fun k ↦ mkMilnor W (X k)
  let i1 := finRotate n i
  let i2 := finRotate n i1
  have hpd : mkMilnor W (pderiv i1 W) = 0 := RingTheory.mkMilnor_derivation _ W i1
  rw [pderiv_invertiblePoly_loopExponentMatrix hn a i1,
    show (finRotate n).symm i1 = i from Equiv.symm_apply_apply _ i,
    map_add, map_mul, map_mul, ← algebraMap_eq, AlgHom.commutes, map_pow, map_pow,
    ← Algebra.smul_def] at hpd
  have hrel : x i ^ a i = -(a i1 : K) • (x i1 ^ (a i1 - 1) * x i2) := by
    dsimp [x, i2]
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
    simpa [mul_assoc] using hpd
  have hp_eq : ∀ ν : Fin n → ℕ, mkMilnor W (∏ k, X k ^ ν k) = ∏ k, x k ^ ν k :=
    fun ν ↦ by simp [x, map_prod]
  have hsng : ∀ (r : Fin n) (e : ℕ), x r ^ e = ∏ k : Fin n, x k ^ (if k = r then e else 0) :=
    fun r e ↦ by
      rw [Finset.prod_eq_single r (fun k _ hk ↦ by simp [hk])
        (fun h ↦ False.elim (h (Finset.mem_univ r)))]
      simp
  rw [hp_eq, hp_eq,
    show (∏ k : Fin n, x k ^ μ k) =
        (∏ k : Fin n, x k ^ (μ k - if k = i then a i else 0)) * x i ^ a i by
      rw [hsng i (a i), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← pow_add]
      congr 1
      split_ifs with hk <;> [subst hk; skip] <;> omega,
    hrel,
    show (∏ k : Fin n, x k ^ loopStep a i μ k) =
        (∏ k : Fin n, x k ^ (μ k - if k = i then a i else 0)) * (x i1 ^ (a i1 - 1) * x i2) by
      rw [← pow_one (x i2), hsng i1 (a i1 - 1), hsng i2 1,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by
        dsimp [loopStep, i1, i2]
        rw [pow_add, pow_add, mul_assoc],
    mul_smul_comm]

private lemma sum_clearedWeight_loopStep {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i) {i : Fin n} {μ : Fin n → ℕ} (hi : a i ≤ μ i) :
    ∑ k : Fin n, loopStep a i μ k * (Matrix.loopExponentMatrix a).clearedWeight k =
      ∑ k : Fin n, μ k * (Matrix.loopExponentMatrix a).clearedWeight k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let w := (Matrix.loopExponentMatrix a).clearedWeight
  have hpos := Matrix.hasPositiveRationalWeights_loopExponentMatrix hn ha
  have hmod : ∀ r k : Fin (m + 2), ((r.val + 1) % (m + 2) = k.val) ↔ finRotate (m + 2) r = k :=
    fun r k ↦ by rw [← coe_finRotate_eq_mod (by omega) r, Fin.ext_iff]
  have hrow : ∀ r : Fin (m + 2), a r * w r + w (finRotate (m + 2) r) =
      (Matrix.loopExponentMatrix a).clearedWeightDegree := fun r ↦ by
    have hs : ∑ j, Matrix.loopExponentMatrix a r j * w j = _ := hpos.sum_mul_clearedWeight r
    have hent : ∀ j : Fin (m + 2), Matrix.loopExponentMatrix a r j * w j =
        (if r = j then a r * w j else 0) + if finRotate (m + 2) r = j then w j else 0 :=
      fun j ↦ by
        rw [Matrix.loopExponentMatrix_apply]
        simp only [hmod r j, add_mul, ite_mul, zero_mul, one_mul]
    simpa only [hent, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      using hs
  let i1 := finRotate (m + 2) i
  let i2 := finRotate (m + 2) i1
  have hwt_eq : a i * w i = (a i1 - 1) * w i1 + w i2 := by
    have h1 := hrow i
    have h2 := hrow i1
    have hsplit : a i1 * w i1 = (a i1 - 1) * w i1 + w i1 := by
      conv_lhs => rw [show a i1 = (a i1 - 1) + 1 by have := ha i1; omega, add_mul, one_mul]
    dsimp only [i1, i2] at h1 h2 hsplit ⊢
    omega
  have hsub : (∑ k : Fin (m + 2), (μ k - if k = i then a i else 0) * w k) + a i * w i =
      ∑ k, μ k * w k := by
    rw [show a i * w i = ∑ k : Fin (m + 2), (if k = i then a i else 0) * w k by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_mul]
    congr 1
    split_ifs with hk <;> [subst hk; skip] <;> omega
  have hexp : (∑ k : Fin (m + 2), loopStep a i μ k * w k) =
      (∑ k, (μ k - if k = i then a i else 0) * w k) + (a i1 - 1) * w i1 + w i2 := by
    simp [loopStep, add_mul, Finset.sum_add_distrib, i1, i2]
  dsimp only [w] at hwt_eq hsub hexp
  omega

private abbrev IsLoopStd {n : ℕ} (a μ : Fin n → ℕ) : Prop := ∀ i : Fin n, μ i < a i

private def loopDetIdx {n : ℕ} (a μ : Fin n → ℕ) (h : ¬ IsLoopStd a μ) : Fin n :=
  Fin.find (fun i ↦ a i ≤ μ i) (by simp only [IsLoopStd, not_forall, not_lt] at h; exact h)

private lemma loopDetIdx_spec {n : ℕ} {a μ : Fin n → ℕ} (h : ¬ IsLoopStd a μ) :
    a (loopDetIdx a μ h) ≤ μ (loopDetIdx a μ h) :=
  Fin.find_spec (p := fun i ↦ a i ≤ μ i) _

private def loopDetStep (K : Type*) [CommRing K] {n : ℕ} (a : Fin n → ℕ)
    (p : K × (Fin n → ℕ)) : K × (Fin n → ℕ) :=
  if h : IsLoopStd a p.2 then p
  else let i := loopDetIdx a p.2 h; (-(a (finRotate n i) : K) * p.1, loopStep a i p.2)

private lemma loopDetIter_of_std (K : Type*) [CommRing K] {n : ℕ} {a : Fin n → ℕ}
    (t : ℕ) {p : K × (Fin n → ℕ)} (hp : IsLoopStd a p.2) :
    (loopDetStep K a)^[t] p = p :=
  Function.iterate_fixed (by dsimp [loopDetStep]; rw [dite_eq_left hp]) t

private lemma loopDetIter_mul_fst (K : Type*) [CommRing K] {n : ℕ} (a : Fin n → ℕ) :
    ∀ (t : ℕ) (c : K) (μ : Fin n → ℕ), (loopDetStep K a)^[t] (c, μ) =
      (c * ((loopDetStep K a)^[t] (1, μ)).1, ((loopDetStep K a)^[t] (1, μ)).2)
  | 0, _, _ => by simp
  | t + 1, c, μ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    dsimp [loopDetStep]
    split_ifs with h
    · exact loopDetIter_mul_fst K a t c μ
    · rw [loopDetIter_mul_fst K a t (-(a (finRotate n (loopDetIdx a μ h)) : K) * c),
        loopDetIter_mul_fst K a t (-(a (finRotate n (loopDetIdx a μ h)) : K) * 1)]
      exact Prod.ext (by ring) rfl

private noncomputable def loopBound {n : ℕ} (a μ : Fin n → ℕ) : ℕ :=
  (∑ k : Fin n, μ k * (Matrix.loopExponentMatrix a).clearedWeight k + 1) ^ n

private lemma sum_clearedWeight_loopDetIter (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) : ∀ (t : ℕ) (p : K × (Fin n → ℕ)),
      ∑ k : Fin n, ((loopDetStep K a)^[t] p).2 k * (Matrix.loopExponentMatrix a).clearedWeight k =
        ∑ k : Fin n, p.2 k * (Matrix.loopExponentMatrix a).clearedWeight k
  | 0, _ => rfl
  | t + 1, p => by
    rw [Function.iterate_succ_apply, sum_clearedWeight_loopDetIter K hn ha t]
    dsimp [loopDetStep]
    split_ifs with h <;> [rfl; exact sum_clearedWeight_loopStep hn ha (loopDetIdx_spec h)]

private lemma mkMilnor_prod_loopDetIter {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} : ∀ (t : ℕ) (p : K × (Fin n → ℕ)),
      p.1 • mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ k, X k ^ p.2 k) =
        ((loopDetStep K a)^[t] p).1 •
          mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a))
            (∏ k, X k ^ ((loopDetStep K a)^[t] p).2 k)
  | 0, _ => rfl
  | t + 1, p => by
    rw [Function.iterate_succ_apply, ← mkMilnor_prod_loopDetIter hn t]
    dsimp [loopDetStep]
    split_ifs with h
    · rfl
    · rw [mkMilnor_prod_loopStep hn (loopDetIdx_spec h), smul_smul, mul_comm]

private lemma exists_repeat_loopDetIter (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (μ : Fin n → ℕ) :
    ∃ s t : ℕ, s < t ∧ t ≤ loopBound a μ ∧
      ((loopDetStep K a)^[s] (1, μ)).2 = ((loopDetStep K a)^[t] (1, μ)).2 := by
  let w := (Matrix.loopExponentMatrix a).clearedWeight
  have hw_pos := (Matrix.hasPositiveRationalWeights_loopExponentMatrix hn ha).clearedWeight_pos
  let M := ∑ k : Fin n, μ k * w k + 1
  have hlt_M : ∀ (t : ℕ) (k : Fin n), ((loopDetStep K a)^[t] (1, μ)).2 k < M := fun t k ↦ by
    have hsum := sum_clearedWeight_loopDetIter K hn ha t (1, μ)
    have hle1 := Nat.le_mul_of_pos_right (((loopDetStep K a)^[t] (1, μ)).2 k) (hw_pos k)
    have hle2 := Finset.single_le_sum (f := fun j ↦ ((loopDetStep K a)^[t] (1, μ)).2 j * w j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    dsimp [M, w] at hsum hle1 hle2 ⊢
    omega
  have hcard : Fintype.card (Fin n → Fin M) < Fintype.card (Fin (loopBound a μ + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    dsimp [loopBound, M, w]
    omega
  obtain ⟨x, y, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (t : Fin (loopBound a μ + 1)) k ↦ ⟨((loopDetStep K a)^[t.val] (1, μ)).2 k, hlt_M t.val k⟩)
    hcard
  have heq_st : ((loopDetStep K a)^[x.val] (1, μ)).2 = ((loopDetStep K a)^[y.val] (1, μ)).2 :=
    funext fun k ↦ congrArg Fin.val (congrFun hfeq k)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨x.val, y.val, hlt, Nat.lt_succ_iff.mp y.isLt, heq_st⟩
  · exact ⟨y.val, x.val, hgt, Nat.lt_succ_iff.mp x.isLt, heq_st.symm⟩

private def loopCycleCount {n : ℕ} (L : ℕ) (stepIdx : ℕ → Fin n) (i : Fin n) : ℕ :=
  ((Finset.range L).filter fun m ↦ stepIdx m = i).card

private lemma loopCycle_coord_balance {K : Type*} [CommRing K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {ν : Fin n → ℕ} {L : ℕ}
    (hact : ∀ m < L, ¬ IsLoopStd a ((loopDetStep K a)^[m] (1, ν)).2)
    (hcyc : ((loopDetStep K a)^[L] (1, ν)).2 = ν) (stepIdx : ℕ → Fin n)
    (hstep : ∀ m (hm : m < L),
      stepIdx m = loopDetIdx a ((loopDetStep K a)^[m] (1, ν)).2 (hact m hm))
    (k : Fin n) :
    -(a k : ℤ) * (loopCycleCount L stepIdx k : ℤ) +
      ((a k : ℤ) - 1) * (loopCycleCount L stepIdx ((finRotate n).symm k) : ℤ) +
      (loopCycleCount L stepIdx ((finRotate n).symm ((finRotate n).symm k)) : ℤ) = 0 := by
  let r := loopCycleCount L stepIdx
  let σ := finRotate n
  let q : ℕ → K × (Fin n → ℕ) := fun m ↦ (loopDetStep K a)^[m] (1, ν)
  let fk : Fin n → ℤ := fun i ↦ -(if k = i then (a k : ℤ) else 0) +
    (if i = σ.symm k then (a k : ℤ) - 1 else 0) + if i = σ.symm (σ.symm k) then 1 else 0
  have hsum_ind : (∑ m ∈ Finset.range L, fk (stepIdx m)) = ∑ i : Fin n, (r i : ℤ) * fk i := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := stepIdx) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2],
        Finset.sum_const, nsmul_eq_mul]
      rfl
  have htele_sum : ∑ m ∈ Finset.range L, (((q (m + 1)).2 k : ℤ) - ((q m).2 k : ℤ)) = 0 := by
    rw [Finset.sum_range_sub (fun m ↦ ((q m).2 k : ℤ)) L]
    dsimp [q]
    rw [hcyc]
    simp
  have hstep_diff : ∀ m ∈ Finset.range L,
      ((q (m + 1)).2 k : ℤ) - ((q m).2 k : ℤ) = fk (stepIdx m) := fun m hm ↦ by
    have hlt := Finset.mem_range.mp hm
    rw [hstep m hlt,
      show q (m + 1) = loopDetStep K a (q m) from Function.iterate_succ_apply' _ _ _, loopDetStep]
    dsimp only [q, fk]
    rw [dite_eq_right (hact m hlt)]
    let im := loopDetIdx a ((loopDetStep K a)^[m] (1, ν)).2 (hact m hlt)
    have hge : a im ≤ ((loopDetStep K a)^[m] (1, ν)).2 im := loopDetIdx_spec (hact m hlt)
    have heq1 : (k = σ im) ↔ im = σ.symm k :=
      ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [h]; simp⟩
    have heq2 : (k = σ (σ im)) ↔ im = σ.symm (σ.symm k) :=
      ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [h]; simp⟩
    dsimp only [loopStep]
    rw [show loopDetIdx a ((loopDetStep K a)^[m] (1, ν)).2 (hact m hlt) = im from rfl,
      show finRotate n = σ from rfl,
      show (if k = im then a im else 0) = if k = im then a k else 0 by
        split_ifs with h <;> [subst h; skip] <;> rfl,
      show (if k = σ im then a (σ im) - 1 else 0) = if im = σ.symm k then a k - 1 else 0 by
        by_cases h : k = σ im
        · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h),
            ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (heq1.mp h)), ← h]
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp),
            ite_eq_right_iff.mpr fun hp ↦ False.elim (h (heq1.mpr hp))],
      show (if k = σ (σ im) then 1 else 0) = if im = σ.symm (σ.symm k) then 1 else 0 by
        simp only [heq2],
      Nat.cast_add, Nat.cast_add,
      Nat.cast_sub (show (if k = im then a k else 0) ≤ ((loopDetStep K a)^[m] (1, ν)).2 k by
        split_ifs with h
        · exact h ▸ hge
        · simp)]
    have hak : 1 ≤ a k := le_trans (by decide) (ha k)
    split_ifs <;> simp [Nat.cast_sub hak] <;> ring
  rw [Finset.sum_congr rfl hstep_diff, hsum_ind] at htele_sum
  rw [← show (∑ i : Fin n, (r i : ℤ) * fk i) = -(a k : ℤ) * (r k : ℤ) +
      ((a k : ℤ) - 1) * (r (σ.symm k) : ℤ) + (r (σ.symm (σ.symm k)) : ℤ) by
    simp only [fk, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_ite,
      mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring]
  exact htele_sum

private lemma loopCycle_count_const {n : ℕ} (hn : 2 ≤ n) {a r : Fin n → ℕ}
    (ha : ∀ i, 2 ≤ a i)
    (htele : ∀ k : Fin n, -(a k : ℤ) * (r k : ℤ) +
      ((a k : ℤ) - 1) * (r ((finRotate n).symm k) : ℤ) +
      (r ((finRotate n).symm ((finRotate n).symm k)) : ℤ) = 0)
    (i : Fin n) : r i = r ⟨0, by omega⟩ := by
  let σ := finRotate n
  let Δ : Fin n → ℤ := fun k ↦ (r k : ℤ) - (r (σ.symm k) : ℤ)
  have hΔ_abs : ∀ k : Fin n, (a k : ℤ) * |Δ k| = |Δ (σ.symm k)| := fun k ↦ by
    rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ (a k : ℤ)), ← abs_mul,
      show (a k : ℤ) * Δ k = -Δ (σ.symm k) by have := htele k; dsimp [Δ]; linarith, abs_neg]
  have hsum_le : 2 * ∑ k : Fin n, |Δ k| ≤ ∑ k : Fin n, |Δ k| := by
    rw [Finset.mul_sum, ← Equiv.sum_comp σ.symm (fun k ↦ |Δ k|),
      ← Finset.sum_congr rfl fun k _ ↦ hΔ_abs k]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha k) (abs_nonneg _)
  have hsum_zero : ∑ k : Fin n, |Δ k| = 0 := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ abs_nonneg (Δ k)
    linarith
  have hr_rot : ∀ k : Fin n, r k = r (σ.symm k) := fun k ↦ by
    have h0 := abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ abs_nonneg (Δ j))).mp hsum_zero k (Finset.mem_univ k))
    dsimp [Δ] at h0
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hr_const : ∀ t (ht : t < m + 2), r ⟨t, ht⟩ = r 0 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hr_rot ⟨t + 1, ht⟩, show σ.symm ⟨t + 1, ht⟩ = ⟨t, by omega⟩ by
        dsimp [σ]
        rw [← finRotate_of_lt (by omega : t < m + 1), Equiv.symm_apply_apply], ih (by omega)]
  exact hr_const i.val i.isLt

private lemma loopDetIter_fst_eq_prod {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → ℕ)
    {ν : Fin n → ℕ} {L : ℕ}
    (hact : ∀ m < L, ¬ IsLoopStd a ((loopDetStep K a)^[m] (1, ν)).2)
    (stepIdx : ℕ → Fin n)
    (hstep : ∀ m (hm : m < L),
      stepIdx m = loopDetIdx a ((loopDetStep K a)^[m] (1, ν)).2 (hact m hm)) :
    ∀ s ≤ L, ((loopDetStep K a)^[s] (1, ν)).1 = ∏ i : Fin n,
      (-(a (finRotate n i) : K)) ^ (((Finset.range s).filter fun t ↦ stepIdx t = i).card)
  | 0, _ => by simp
  | s + 1, hs => by
    have hlt : s < L := by omega
    rw [show ((loopDetStep K a)^[s + 1] (1, ν)).1 =
        -(a (finRotate n (stepIdx s)) : K) * ((loopDetStep K a)^[s] (1, ν)).1 by
        rw [Function.iterate_succ_apply', loopDetStep, hstep s hlt]
        rw [dite_eq_right (hact s hlt)],
      loopDetIter_fst_eq_prod a hact stepIdx hstep s (by omega)]
    trans (∏ i : Fin n, (if i = stepIdx s then -(a (finRotate n (stepIdx s)) : K) else 1)) *
      ∏ i : Fin n,
        (-(a (finRotate n i) : K)) ^ (((Finset.range s).filter fun t ↦ stepIdx t = i).card)
    · rw [Finset.prod_ite_eq' Finset.univ (stepIdx s)]
      simp
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hi : i = stepIdx s
      · subst hi
        simp only [↓reduceIte]
        rw [Finset.card_insert_of_notMem fun hm ↦
          (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).ne rfl, pow_succ']
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hi h.symm), one_mul]

private lemma mkMilnor_eq_zero_of_cycle {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {ν : Fin n → ℕ} {L : ℕ} (hL : 1 ≤ L)
    (hact : ∀ m < L, ¬ IsLoopStd a ((loopDetStep K a)^[m] (1, ν)).2)
    (hcyc : ((loopDetStep K a)^[L] (1, ν)).2 = ν) :
    mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ k, X k ^ ν k) = 0 := by
  let q : ℕ → K × (Fin n → ℕ) := fun m ↦ (loopDetStep K a)^[m] (1, ν)
  let stepIdx : ℕ → Fin n := fun m ↦
    if hm : m < L then loopDetIdx a (q m).2 (hact m hm) else ⟨0, by omega⟩
  let r : Fin n → ℕ := loopCycleCount L stepIdx
  have hstep_eq : ∀ m (hm : m < L), stepIdx m = loopDetIdx a (q m).2 (hact m hm) :=
    fun m hm ↦ dite_eq_left hm
  -- Step 1: Telescoping coordinate counts force every index to occur an equal number `R ≥ 1` times.
  have hri : ∀ i : Fin n, r i = r ⟨0, by omega⟩ :=
    loopCycle_count_const hn ha (loopCycle_coord_balance ha hact hcyc stepIdx hstep_eq)
  let R := r ⟨0, by omega⟩
  have hR_pos : 1 ≤ R := by
    have hpos : 0 < r (stepIdx 0) := Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩⟩
    rw [hri _] at hpos
    omega
  -- Step 2: Evaluate the cycle scalar multiplier as `(∏ j, -(a j : K)) ^ R`.
  have hscal := loopDetIter_fst_eq_prod a hact stepIdx hstep_eq L (le_refl _)
  let u := mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ k, X k ^ ν k)
  have hu_eq : u = ((∏ j : Fin n, -(a j : K)) ^ R) • u := by
    have hm := mkMilnor_prod_loopDetIter (K := K) hn (a := a) L (1, ν)
    dsimp only at hm
    rw [one_smul, hcyc] at hm
    dsimp only [r, loopCycleCount] at hri
    rwa [hscal,
      show (∏ i : Fin n, (-(a (finRotate n i) : K)) ^
          ((Finset.range L).filter fun t ↦ stepIdx t = i).card) =
        ∏ i : Fin n, (-(a (finRotate n i) : K)) ^ R from
        Finset.prod_congr rfl fun i _ ↦ by rw [hri i]; rfl,
      Equiv.prod_comp (finRotate n) (fun j ↦ (-(a j : K)) ^ R), Finset.prod_pow] at hm
  -- Step 3: Since `(∏ j, -(a j : K)) ^ R ≠ 1` in characteristic zero, `u = 0`.
  exact (smul_eq_zero.mp (show (1 - (∏ j : Fin n, -(a j : K)) ^ R) • u = 0 by
    rw [sub_smul, one_smul, ← hu_eq, sub_self])).resolve_left
    (sub_ne_zero.mpr (Ne.symm (prod_neg_cast_pow_ne_one hn ha hR_pos)))

private lemma span_loopMilnor_eq_top {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) :
    Submodule.span K (Set.range fun μ : { μ : Fin n → ℕ // ∀ i : Fin n, μ i < a i } ↦
      mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ i, X i ^ μ.val i)) = ⊤ := by
  let W := invertiblePoly K (Matrix.loopExponentMatrix a)
  rw [eq_top_iff]
  rintro y -
  obtain ⟨p, rfl⟩ := RingTheory.mkMilnor_surjective _ W y
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    -- Step 1: Reduce a single monomial `C r * X ^ μ₀` along `loopBound a μ₀` steps.
    let μ₀ : Fin n → ℕ := e
    rw [show monomial e r = C r * ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ μ₀ i by
        rw [prod_X_pow_eq_monomial_equivFun, C_mul_monomial, mul_one]
        congr 1
        ext i
        simp [μ₀],
      map_mul, ← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]
    refine Submodule.smul_mem _ r ?_
    let N := loopBound a μ₀
    have hm := mkMilnor_prod_loopDetIter (K := K) hn (a := a) N (1, μ₀)
    dsimp only at hm
    rw [one_smul] at hm
    rw [hm]
    -- Step 2: Either the terminal exponent is standard, or a cycle annihilates `[X ^ μ₀]`.
    by_cases hstd : IsLoopStd a ((loopDetStep K a)^[N] (1, μ₀)).2
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hstd⟩, rfl⟩)
    · obtain ⟨s, t, hst, htN, hrep⟩ := exists_repeat_loopDetIter K hn ha μ₀
      have hnot_all : ∀ u ≤ N, ¬ IsLoopStd a ((loopDetStep K a)^[u] (1, μ₀)).2 :=
        fun u hu hsu ↦ by
          rw [show N = (N - u) + u by omega, Function.iterate_add_apply,
            loopDetIter_of_std K (N - u) hsu] at hstd
          exact hstd hsu
      let ν := ((loopDetStep K a)^[s] (1, μ₀)).2
      have hshift : ∀ m : ℕ,
          ((loopDetStep K a)^[m] (1, ν)).2 = ((loopDetStep K a)^[s + m] (1, μ₀)).2 := fun m ↦ by
        rw [add_comm s m, Function.iterate_add_apply]
        exact (congrArg Prod.snd
          (loopDetIter_mul_fst K a m ((loopDetStep K a)^[s] (1, μ₀)).1 ν)).symm
      have h0 : mkMilnor W (∏ k, X k ^ ν k) = 0 :=
        mkMilnor_eq_zero_of_cycle hn ha (show 1 ≤ t - s by omega)
          (fun m hm ↦ by rw [hshift]; exact hnot_all (s + m) (by omega))
          (by rw [hshift, show s + (t - s) = t by omega]; exact hrep.symm)
      have hms := mkMilnor_prod_loopDetIter (K := K) hn (a := a) s (1, μ₀)
      dsimp only at hms
      rw [one_smul] at hms
      rw [← hm, hms, h0, smul_zero]
      exact Submodule.zero_mem _
  | add _ _ ihp ihq => rw [map_add]; exact Submodule.add_mem _ ihp ihq

private def LoopReaches (K : Type*) [CommRing K] {n : ℕ} (a : Fin n → ℕ) :
    ℕ → (Fin n → ℕ) → K → (Fin n → ℕ) → Prop
  | 0, μ, c, d => IsLoopStd a μ ∧ c = 1 ∧ d = μ
  | k + 1, μ, c, d => ∃ i : Fin n, a i ≤ μ i ∧ ∃ c' : K,
      LoopReaches K a k (loopStep a i μ) c' d ∧ c = -(a (finRotate n i) : K) * c'

private lemma loopReaches_step {K : Type*} [CommRing K] {n : ℕ} {a : Fin n → ℕ} :
    ∀ {k : ℕ} {μ : Fin n → ℕ} {c : K} {d : Fin n → ℕ} {j : Fin n},
      LoopReaches K a k μ c d → a j ≤ μ j →
      ∃ k' c', k = k' + 1 ∧ LoopReaches K a k' (loopStep a j μ) c' d ∧
        c = -(a (finRotate n j) : K) * c'
  | 0, μ, _, _, j, ⟨hstd, _, _⟩, hj => False.elim ((not_lt_of_ge hj) (hstd j))
  | _ + 1, μ, c, d, j, ⟨i, hi, _, hr₁, hc⟩, hj => by
    by_cases hij : j = i
    · subst hij; exact ⟨_, _, rfl, hr₁, hc⟩
    · obtain ⟨m', c₂, rfl, hr₂, hc₁⟩ := loopReaches_step hr₁
        (by dsimp [loopStep]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]; omega)
      rw [loopStep_comm (Ne.symm hij) hi hj] at hr₂
      refine ⟨m' + 1, -(a (finRotate n i) : K) * c₂, rfl, ⟨i, by
        dsimp [loopStep]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h.symm)]; omega,
        c₂, hr₂, rfl⟩, by rw [hc, hc₁]; ring⟩

private lemma loopDetIter_of_loopReaches {K : Type*} [CommRing K] {n : ℕ} {a : Fin n → ℕ} :
    ∀ {k : ℕ} {μ : Fin n → ℕ} {c : K} {d : Fin n → ℕ}, LoopReaches K a k μ c d →
      (loopDetStep K a)^[k] (1, μ) = (c, d) ∧ IsLoopStd a d ∧
        ∀ m ≤ k, (m = k ↔ IsLoopStd a ((loopDetStep K a)^[m] (1, μ)).2)
  | 0, μ, _, _, ⟨hstd, hc, hd⟩ => by
    subst hc
    subst hd
    refine ⟨rfl, hstd, fun m hm ↦ ?_⟩
    cases m with
    | zero => simpa using hstd
    | succ => omega
  | k + 1, μ, c, d, hr => by
    have hr_copy := hr
    rcases hr_copy with ⟨i, hi, _, _, _⟩
    have hnot : ¬ IsLoopStd a μ := fun hs ↦ (not_lt_of_ge hi) (hs i)
    let i0 := loopDetIdx a μ hnot
    obtain ⟨k', c', hk', hr', hc'⟩ := loopReaches_step hr (loopDetIdx_spec hnot)
    obtain rfl : k' = k := by omega
    obtain ⟨hiter, hstd, hiff⟩ := loopDetIter_of_loopReaches hr'
    have hstep1 : loopDetStep K a (1, μ) = (-(a (finRotate n i0) : K), loopStep a i0 μ) := by
      simp [loopDetStep, hnot, i0]
    refine ⟨by rw [Function.iterate_succ_apply, hstep1, loopDetIter_mul_fst, hiter, hc'], hstd,
      fun m hm ↦ ?_⟩
    cases m with
    | zero => simp [hnot]
    | succ m' =>
      rw [Function.iterate_succ_apply, hstep1, loopDetIter_mul_fst]
      simpa using hiff m' (by omega)

private lemma exists_loopReaches_of_isLoopStd_iterate {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → ℕ) :
    ∀ (t : ℕ) (ν : Fin n → ℕ), IsLoopStd a ((loopDetStep K a)^[t] (1, ν)).2 →
      ∃ k, LoopReaches K a k ν ((loopDetStep K a)^[t] (1, ν)).1
        ((loopDetStep K a)^[t] (1, ν)).2
  | 0, ν, h0 => ⟨0, h0, rfl, rfl⟩
  | t + 1, ν, ht => by
    by_cases h0 : IsLoopStd a ν
    · rw [loopDetIter_of_std K (t + 1) h0]
      exact ⟨0, h0, rfl, rfl⟩
    · let i0 := loopDetIdx a ν h0
      have hmul : (loopDetStep K a)^[t + 1] (1, ν) =
          (-(a (finRotate n i0) : K) * ((loopDetStep K a)^[t] (1, loopStep a i0 ν)).1,
            ((loopDetStep K a)^[t] (1, loopStep a i0 ν)).2) := by
        rw [Function.iterate_succ_apply, show loopDetStep K a (1, ν) =
          (-(a (finRotate n i0) : K), loopStep a i0 ν) by simp [loopDetStep, h0, i0]]
        exact loopDetIter_mul_fst K a t _ _
      rw [hmul] at ht ⊢
      obtain ⟨k, hk⟩ := exists_loopReaches_of_isLoopStd_iterate a t (loopStep a i0 ν) ht
      exact ⟨k + 1, i0, loopDetIdx_spec h0, _, hk, rfl⟩

private lemma loopReaches_length_le_loopBound {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {k : ℕ} {μ : Fin n → ℕ} {c : K} {d : Fin n → ℕ}
    (hr : LoopReaches K a k μ c d) : k ≤ loopBound a μ := by
  by_contra hgt
  obtain ⟨s, t, hst, htN, hrep⟩ := exists_repeat_loopDetIter K hn ha μ
  obtain ⟨_, _, hiff⟩ := loopDetIter_of_loopReaches hr
  have hsub : ∀ m ≤ k, ∃ cm, LoopReaches K a (k - m) ((loopDetStep K a)^[m] (1, μ)).2 cm d :=
    fun m hm ↦ by
      induction m with
      | zero => exact ⟨c, by simpa using hr⟩
      | succ m ihm =>
        obtain ⟨cm, hrm⟩ := ihm (by omega)
        have hnotm : ¬ IsLoopStd a ((loopDetStep K a)^[m] (1, μ)).2 :=
          fun hs ↦ (by omega : m ≠ k) ((hiff m (by omega)).mpr hs)
        obtain ⟨k', cm', hk', hrm', _⟩ := loopReaches_step hrm (loopDetIdx_spec hnotm)
        obtain rfl : k' = k - (m + 1) := by omega
        rw [Function.iterate_succ_apply', loopDetStep, dite_eq_right hnotm]
        exact ⟨cm', hrm'⟩
  obtain ⟨cs, hrs⟩ := hsub s (by omega)
  obtain ⟨ct, hrt⟩ := hsub t (by omega)
  obtain ⟨_, _, hiffs⟩ := loopDetIter_of_loopReaches hrs
  obtain ⟨_, _, hifft⟩ := loopDetIter_of_loopReaches hrt
  have hts : IsLoopStd a ((loopDetStep K a)^[k - t] (1, ((loopDetStep K a)^[t] (1, μ)).2)).2 :=
    (hifft (k - t) (le_refl _)).mp rfl
  rw [← hrep] at hts
  have := (hiffs (k - t) (by omega)).mpr hts
  omega

private lemma loopDetIter_reaches_iff {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) (μ : Fin n → ℕ) (c : K) (d : Fin n → ℕ) :
    ((loopDetStep K a)^[loopBound a μ] (1, μ) = (c, d) ∧ IsLoopStd a d) ↔
      ∃ k, LoopReaches K a k μ c d := by
  refine ⟨fun ⟨heq, hstd⟩ ↦ ?_, fun ⟨k, hr⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ :=
      exists_loopReaches_of_isLoopStd_iterate (K := K) a (loopBound a μ) μ (by rw [heq]; exact hstd)
    rw [heq] at hk
    exact ⟨k, hk⟩
  · obtain ⟨hiter, hstd, _⟩ := loopDetIter_of_loopReaches hr
    have hk_le := loopReaches_length_le_loopBound hn ha hr
    refine ⟨?_, hstd⟩
    rw [show loopBound a μ = (loopBound a μ - k) + k by omega, Function.iterate_add_apply, hiter]
    exact loopDetIter_of_std K _ hstd

private noncomputable def loopProj (K : Type*) [CommRing K] {n : ℕ} (a μ : Fin n → ℕ) :
    ({ d : Fin n → ℕ // ∀ i : Fin n, d i < a i } →₀ K) :=
  let p := (loopDetStep K a)^[loopBound a μ] (1, μ)
  if hd : IsLoopStd a p.2 then Finsupp.single ⟨p.2, hd⟩ p.1 else 0

private lemma loopProj_step {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) {j : Fin n} {μ : Fin n → ℕ} (hj : a j ≤ μ j) :
    loopProj K a μ = -(a (finRotate n j) : K) • loopProj K a (loopStep a j μ) := by
  dsimp only [loopProj]
  by_cases hd₁ : IsLoopStd a ((loopDetStep K a)^[loopBound a μ] (1, μ)).2 <;>
    by_cases hd₂ : IsLoopStd a ((loopDetStep K a)^[loopBound a (loopStep a j μ)]
      (1, loopStep a j μ)).2
  · rw [dite_eq_left hd₁, dite_eq_left hd₂]
    obtain ⟨k, hr⟩ := (loopDetIter_reaches_iff hn ha μ _ _).mp ⟨rfl, hd₁⟩
    obtain ⟨k', c', _, hr', hc'⟩ := loopReaches_step hr hj
    obtain ⟨heq', _⟩ := (loopDetIter_reaches_iff hn ha (loopStep a j μ) c' _).mpr ⟨k', hr'⟩
    rw [Finsupp.smul_single, smul_eq_mul, show ((loopDetStep K a)^[loopBound a (loopStep a j μ)]
      (1, loopStep a j μ)).1 = c' by rw [heq'], ← hc']
    congr 1
    exact Subtype.ext (congrArg Prod.snd heq').symm
  · obtain ⟨k, hr⟩ := (loopDetIter_reaches_iff hn ha μ _ _).mp ⟨rfl, hd₁⟩
    obtain ⟨k', c', _, hr', _⟩ := loopReaches_step hr hj
    obtain ⟨heq', hstd'⟩ := (loopDetIter_reaches_iff hn ha (loopStep a j μ) c' _).mpr ⟨k', hr'⟩
    rw [heq'] at hd₂
    exact False.elim (hd₂ hstd')
  · exfalso
    obtain ⟨k', hr'⟩ := (loopDetIter_reaches_iff hn ha (loopStep a j μ) _ _).mp ⟨rfl, hd₂⟩
    obtain ⟨heq, hstd⟩ := (loopDetIter_reaches_iff hn ha μ _ _).mpr
      ⟨k' + 1, j, hj, _, hr', rfl⟩
    rw [heq] at hd₁
    exact hd₁ hstd
  · rw [dite_eq_right hd₁, dite_eq_right hd₂, smul_zero]

private lemma linearIndependent_loopMilnor {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i, 2 ≤ a i) : LinearIndependent K
      (fun μ : { μ : Fin n → ℕ // ∀ i : Fin n, μ i < a i } ↦
        mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ i, X i ^ μ.val i)) := by
  refine linearIndependent_mkMilnor_of_monomialProj (loopProj K a) (fun μ ↦ ?_) (fun ν j ↦ ?_)
  · dsimp only [loopProj]
    rw [loopDetIter_of_std K (p := (1, μ.val)) (loopBound a μ.val) μ.property,
      dite_eq_left μ.property]
  · -- Step 1: Define the linear projection `Φ` evaluating `loopProj` on monomial basis elements.
    let Φ := (basisMonomials (Fin n) K).constr K (fun e : Fin n →₀ ℕ ↦ loopProj K a e)
    have hΦ_mon : ∀ τ : Fin n → ℕ,
        Φ (monomial (Finsupp.equivFunOnFinite.symm τ) 1) = loopProj K a τ := fun τ ↦ by
      rw [show (monomial (Finsupp.equivFunOnFinite.symm τ) (1 : K)) =
        basisMonomials (Fin n) K (Finsupp.equivFunOnFinite.symm τ) by simp,
        Module.Basis.constr_basis]
      exact congrArg (loopProj K a) (funext fun k ↦ Finsupp.equivFunOnFinite_symm_apply_apply τ k)
    -- Step 2: Check `Φ (X^ν * ∂_{X_j} W_{L(a)}) = 0` via `loopProj_step`.
    let i := (finRotate n).symm j
    rw [show j = finRotate n i from (Equiv.apply_symm_apply _ j).symm,
      pderiv_invertiblePoly_loopExponentMatrix hn a (finRotate n i),
      show (finRotate n).symm (finRotate n i) = i from Equiv.symm_apply_apply _ i,
      mul_add, map_add, monomial_equivFun_mul_X_pow]
    let μ : Fin n → ℕ := fun k ↦ ν k + if k = i then a i else 0
    have hfirst : monomial (Finsupp.equivFunOnFinite.symm ν) (1 : K) *
        (C (a (finRotate n i) : K) * X (finRotate n i) ^ (a (finRotate n i) - 1) *
          X (finRotate n (finRotate n i))) =
        (a (finRotate n i) : K) • monomial (Finsupp.equivFunOnFinite.symm (loopStep a i μ)) 1 := by
      rw [Algebra.smul_def, algebraMap_eq, ← mul_assoc, show monomial
        (Finsupp.equivFunOnFinite.symm ν) (1 : K) * (C (a (finRotate n i) : K) *
          X (finRotate n i) ^ (a (finRotate n i) - 1)) = C (a (finRotate n i) : K) * monomial
          (Finsupp.equivFunOnFinite.symm fun k ↦
            ν k + if k = finRotate n i then a (finRotate n i) - 1 else 0) 1 by
          rw [← monomial_equivFun_mul_X_pow]; ring, mul_assoc]
      congr 1
      have hm := monomial_equivFun_mul_X_pow (K := K)
        (fun k : Fin n ↦ ν k + if k = finRotate n i then a (finRotate n i) - 1 else 0)
        (finRotate n (finRotate n i)) 1
      rw [pow_one] at hm
      rw [hm]
      exact congrArg (fun f ↦ monomial (Finsupp.equivFunOnFinite.symm f) (1 : K))
        (funext fun k ↦ by dsimp [loopStep, μ]; split_ifs <;> omega)
    change Φ (_ * _) + Φ (monomial (Finsupp.equivFunOnFinite.symm μ) 1) = 0
    rw [hfirst, map_smul, hΦ_mon, hΦ_mon, loopProj_step hn ha (show a i ≤ μ i by dsimp [μ]; simp),
      neg_smul, add_neg_cancel]

/-- Canonical monomial $K$-basis of the Milnor algebra $M(W_{L(a)})$ of an $n$-variable loop
invertible polynomial ($n \ge 2$, $a_i \ge 2$) over a field $K$ of characteristic zero, indexed by
$\{ \mu : \mathrm{Fin}\; n \to \mathbb{N} \mid \forall i,\; \mu_i < a_i \}$. -/
noncomputable def loopMilnorBasis {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) :
    Module.Basis { μ : Fin n → ℕ // ∀ i : Fin n, μ i < a i } K
      (MilnorAlgebra (invertiblePoly K (Matrix.loopExponentMatrix a))) :=
  Module.Basis.mk (linearIndependent_loopMilnor hn ha)
    (le_of_eq (span_loopMilnor_eq_top hn ha).symm)

/-- Evaluation of `MvPolynomial.loopMilnorBasis` at a standard exponent tuple. -/
@[simp, grind =]
theorem loopMilnorBasis_apply {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i)
    (μ : { μ : Fin n → ℕ // ∀ i : Fin n, μ i < a i }) :
    loopMilnorBasis hn ha μ =
      mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ i : Fin n, X i ^ μ.val i) := by
  simp [loopMilnorBasis]

/-- Over a field $K$ of characteristic zero, the Milnor algebra of a canonical loop invertible
polynomial $W_{L(a)}$ ($n \ge 2$, $a_i \ge 2$) has dimension $\prod_{i = 0}^{n - 1} a_i$. -/
theorem finrank_milnorAlgebra_loopExponentMatrix {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) :
    Module.finrank K (MilnorAlgebra (invertiblePoly K (Matrix.loopExponentMatrix a))) =
      ∏ i : Fin n, a i := by
  rw [Module.finrank_eq_nat_card_basis (loopMilnorBasis hn ha)]
  let e : { μ : Fin n → ℕ // ∀ i : Fin n, μ i < a i } ≃ ∀ i : Fin n, Fin (a i) :=
    { toFun := fun μ i ↦ ⟨μ.val i, μ.property i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val, fun i ↦ (f i).isLt⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

/-- Canonical monomial $K$-basis of the weighted-homogeneous Jacobian piece
`MvPolynomial.weightedJacobianPiece w W m` of a loop invertible polynomial $W = W_{L(a)}$
with respect to any weight vector $w$ for which $W$ is weighted-homogeneous. -/
noncomputable def loopWeightedJacobianBasis {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.Basis
      { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = m } K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)) m) :=
  monomialWeightedJacobianBasis hW (loopMilnorBasis hn ha) (loopMilnorBasis_apply hn ha) m

/-- Coercion to `MilnorAlgebra` of `MvPolynomial.loopWeightedJacobianBasis`. -/
@[simp, grind =]
theorem coe_loopWeightedJacobianBasis_apply {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)).IsWeightedHomogeneous w D) (m : ℕ)
    (μ : { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = m }) :
    (loopWeightedJacobianBasis hn ha hW m μ :
      MilnorAlgebra (invertiblePoly K (Matrix.loopExponentMatrix a))) =
      mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)) (∏ i : Fin n, X i ^ μ.val i) :=
  coe_monomialWeightedJacobianBasis_apply hW (loopMilnorBasis hn ha)
    (loopMilnorBasis_apply hn ha) m μ

/-- Dimension of the weighted-homogeneous Jacobian piece of a loop invertible polynomial. -/
theorem finrank_weightedJacobianPiece_loopExponentMatrix {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)) m) =
      Nat.card { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = m } :=
  Module.finrank_eq_nat_card_basis (loopWeightedJacobianBasis hn ha hW m)

/-- Canonical monomial $K$-basis of the Milnor algebra $M(W_{L(a)^{\mathsf{T}}})$ of the
transpose loop invertible polynomial. -/
noncomputable def loopTransposeMilnorBasis {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) :
    Module.Basis { μ : Fin n → ℕ // ∀ i : Fin n, μ i < a i } K
      (MilnorAlgebra (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ)) :=
  transposeMonomialMilnorBasis (Matrix.reindex_revPerm_loopExponentMatrix_transpose a)
    (fun _ ↦ ⟨fun h i ↦ h (Fin.rev i), fun h i ↦ by simpa using h (Fin.rev i)⟩)
    (loopMilnorBasis hn (fun i ↦ ha (Fin.rev i)))

/-- Evaluation of `MvPolynomial.loopTransposeMilnorBasis` at a standard exponent tuple. -/
@[simp, grind =]
theorem loopTransposeMilnorBasis_apply {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i)
    (μ : { μ : Fin n → ℕ // ∀ i : Fin n, μ i < a i }) :
    loopTransposeMilnorBasis hn ha μ =
      mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) (∏ i : Fin n, X i ^ μ.val i) :=
  transposeMonomialMilnorBasis_apply (Matrix.reindex_revPerm_loopExponentMatrix_transpose a)
    (fun _ ↦ ⟨fun h i ↦ h (Fin.rev i), fun h i ↦ by simpa using h (Fin.rev i)⟩)
    (loopMilnorBasis hn (fun i ↦ ha (Fin.rev i)))
    (loopMilnorBasis_apply hn (fun i ↦ ha (Fin.rev i))) μ

/-- Canonical monomial $K$-basis of the weighted-homogeneous Jacobian piece of the transpose loop
invertible polynomial $W_{L(a)^{\mathsf{T}}}$. -/
noncomputable def loopTransposeWeightedJacobianBasis {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.Basis
      { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = m } K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) m) :=
  monomialWeightedJacobianBasis hW (loopTransposeMilnorBasis hn ha)
    (loopTransposeMilnorBasis_apply hn ha) m

/-- Coercion to `MilnorAlgebra` of `MvPolynomial.loopTransposeWeightedJacobianBasis`. -/
@[simp, grind =]
theorem coe_loopTransposeWeightedJacobianBasis_apply {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) (m : ℕ)
    (μ : { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = m }) :
    (loopTransposeWeightedJacobianBasis hn ha hW m μ :
      MilnorAlgebra (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ)) =
      mkMilnor (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) (∏ i : Fin n, X i ^ μ.val i) :=
  coe_monomialWeightedJacobianBasis_apply hW (loopTransposeMilnorBasis hn ha)
    (loopTransposeMilnorBasis_apply hn ha) m μ

/-- Dimension of the weighted-homogeneous Jacobian piece of a transpose loop invertible
polynomial. -/
theorem finrank_weightedJacobianPiece_loopTranspose {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) (m : ℕ) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) m) =
      Nat.card { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = m } :=
  Module.finrank_eq_nat_card_basis (loopTransposeWeightedJacobianBasis hn ha hW m)

end LoopMilnorBasis

section LoopPoincareDuality

/-- Weighted homogeneity of a canonical loop invertible polynomial $W_{L(a)}$ ($n \ge 2$,
$a_i \ge 2$) of degree $D$ with respect to integer weights $w$ forces
$a_r w_r + w_{(r + 1) \bmod n} = D$ for every $r$. -/
theorem loopWeight_eq_of_isWeightedHomogeneous {K : Type*} [CommSemiring K] [Nontrivial K]
    {n : ℕ} (hn : 2 ≤ n) {a w : Fin n → ℕ} {D : ℕ} (ha : ∀ i : Fin n, 2 ≤ a i)
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)).IsWeightedHomogeneous w D)
    (r : Fin n) :
    a r * w r + w (finRotate n r) = D := by
  classical
  let e : Fin n → Fin n →₀ ℕ := fun i ↦ Finsupp.single i (a i) + Finsupp.single (finRotate n i) 1
  have hmon : ∀ i : Fin n,
      (X i : MvPolynomial (Fin n) K) ^ a i * X (finRotate n i) = monomial (e i) 1 := fun i ↦ by
    rw [X_pow_eq_monomial, ← pow_one (X (finRotate n i)), X_pow_eq_monomial,
      monomial_mul_monomial, mul_one]
  have hne : ∀ i : Fin n, i ≠ r → e i ≠ e r := fun i hir heq ↦ by
    have hval := DFunLike.congr_fun heq r
    have hrot_ne : finRotate n r ≠ r := finRotate_ne_self_mv hn r
    have her : e r r = a r := by
      dsimp [e]
      rw [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hrot_ne.symm, add_zero]
    have hei : e i r ≤ 1 := by
      dsimp [e]
      rw [add_apply, Finsupp.single_eq_of_ne hir.symm, zero_add, Finsupp.single_apply]
      split_ifs <;> omega
    have har := ha r
    omega
  have hcoeff : (invertiblePoly K (Matrix.loopExponentMatrix a)).coeff (e r) = 1 := by
    rw [Matrix.invertiblePoly_loopExponentMatrix hn a]
    simp_rw [hmon]
    rw [coeff_sum, Finset.sum_eq_single r
      (fun i _ hir ↦ by rw [coeff_monomial, ite_eq_right (hne i hir).symm])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ r))),
      coeff_monomial, ite_eq_left rfl]
  have hwt := hW (by rw [hcoeff]; exact one_ne_zero)
  dsimp [e] at hwt
  rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul,
    one_mul] at hwt
  exact hwt

/-- Above the Poincaré duality top degree $n D - 2 \sum_i w_i$, the weighted Jacobian piece of a
canonical loop invertible polynomial vanishes. -/
theorem weightedJacobianPiece_loopExponentMatrix_eq_bot_of_gt {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)).IsWeightedHomogeneous w D)
    {m : ℕ} (hm : n * D < m + 2 * ∑ i : Fin n, w i) :
    weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)) m = ⊥ := by
  rw [weightedJacobianPiece_eq_span_of_monomialBasis hW (loopMilnorBasis hn ha)
    (loopMilnorBasis_apply hn ha) m, Submodule.span_eq_bot]
  rintro _ ⟨⟨μ, hμ, hsum⟩, rfl⟩
  have hle := Matrix.sum_mul_le_of_lt_loop hμ (loopWeight_eq_of_isWeightedHomogeneous hn ha hW)
  omega

/-- Poincaré duality dimension symmetry for weighted Jacobian pieces of a canonical loop
invertible polynomial:
$\dim_K M(W_{L(a)})_{n D - (m + 2 \sum_i w_i)} = \dim_K M(W_{L(a)})_m$. -/
theorem finrank_weightedJacobianPiece_loopExponentMatrix_symm {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)).IsWeightedHomogeneous w D)
    {m : ℕ} (hm : m + 2 * ∑ i : Fin n, w i ≤ n * D) :
    Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a))
          (n * D - (m + 2 * ∑ i : Fin n, w i))) =
      Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)) m) := by
  have hw := loopWeight_eq_of_isWeightedHomogeneous hn ha hW
  let e : { μ : Fin n → ℕ //
      (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = n * D - (m + 2 * ∑ i : Fin n, w i) } ≃
      { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = m } :=
    { toFun := fun μ ↦ ⟨Matrix.loopDualExponent a μ.val,
        Matrix.loopDualExponent_lt μ.property.1, by
        have := Matrix.sum_mul_add_loopDualExponent_eq μ.property.1 hw
        have := μ.property.2
        omega⟩
      invFun := fun μ ↦ ⟨Matrix.loopDualExponent a μ.val,
        Matrix.loopDualExponent_lt μ.property.1, by
        have := Matrix.sum_mul_add_loopDualExponent_eq μ.property.1 hw
        have := μ.property.2
        omega⟩
      left_inv := fun μ ↦ Subtype.ext (Matrix.loopDualExponent_loopDualExponent μ.property.1)
      right_inv := fun μ ↦ Subtype.ext (Matrix.loopDualExponent_loopDualExponent μ.property.1) }
  rw [finrank_weightedJacobianPiece_loopExponentMatrix hn ha hW,
    finrank_weightedJacobianPiece_loopExponentMatrix hn ha hW, Nat.card_congr e]

/-- Under strictly positive integer weights, the degree-$0$ weighted Jacobian piece of a
canonical loop invertible polynomial has dimension $1$. -/
theorem finrank_weightedJacobianPiece_loopExponentMatrix_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)).IsWeightedHomogeneous w D)
    (hw : ∀ i : Fin n, 0 < w i) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)) 0) = 1 := by
  rw [finrank_weightedJacobianPiece_loopExponentMatrix hn ha hW 0]
  let e : { μ : Fin n → ℕ // (∀ i : Fin n, μ i < a i) ∧ ∑ i : Fin n, w i * μ i = 0 } ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨0, fun i ↦ by rw [Pi.zero_apply]; have := ha i; omega, by simp⟩
      left_inv := fun μ ↦ Subtype.ext (funext fun i ↦ by
        have h0 := (Finset.sum_eq_zero_iff.mp μ.property.2) i (Finset.mem_univ i)
        exact ((mul_eq_zero.mp h0).resolve_left (hw i).ne').symm)
      right_inv := fun ⟨⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

private lemma isWeightedHomogeneous_rename_equiv {K σ τ : Type*} [CommSemiring K]
    (e : σ ≃ τ) {w : σ → ℕ} {D : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsWeightedHomogeneous w D) :
    (rename e f).IsWeightedHomogeneous (w ∘ e.symm) D := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero e f d hd
  rw [← hf hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp; ring)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private noncomputable def weightedJacobianPieceRenameEquiv {K σ τ : Type*} [CommRing K]
    (e : σ ≃ τ) (w : σ → ℕ) (f : MvPolynomial σ K) (m : ℕ) :
    weightedJacobianPiece w f m ≃ₗ[K] weightedJacobianPiece (w ∘ e.symm) (rename e f) m :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨milnorRenameAlgEquiv e f x.val, by
        rcases mem_weightedJacobianPiece_iff.mp x.property with ⟨p, hp, hpx⟩
        rw [← hpx, milnorRenameAlgEquiv_mkMilnor]
        exact mkMilnor_mem_weightedJacobianPiece (isWeightedHomogeneous_rename_equiv e hp)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.val) }
    ⟨fun x y h ↦ Subtype.ext ((milnorRenameAlgEquiv e f).injective (congrArg Subtype.val h)),
     fun y ↦ by
       rcases mem_weightedJacobianPiece_iff.mp y.property with ⟨q, hq, hqy⟩
       have hq' : (rename e.symm q).IsWeightedHomogeneous w m := by
         simpa [Function.comp_def] using isWeightedHomogeneous_rename_equiv e.symm hq
       refine ⟨⟨mkMilnor f (rename e.symm q), mkMilnor_mem_weightedJacobianPiece hq'⟩,
         Subtype.ext ?_⟩
       change milnorRenameAlgEquiv e f (mkMilnor f (rename e.symm q)) = y.val
       rw [milnorRenameAlgEquiv_mkMilnor, rename_rename, Equiv.self_comp_symm,
         rename_id_apply, hqy]⟩

private lemma invertiblePoly_loopExponentMatrix_rev (K : Type*) [CommSemiring K] {n : ℕ}
    (a : Fin n → ℕ) :
    invertiblePoly K (Matrix.loopExponentMatrix (a ∘ Fin.rev)) =
      rename Fin.revPerm (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) := by
  rw [← Matrix.reindex_revPerm_loopExponentMatrix_transpose, invertiblePoly_reindex]

private lemma loopTranspose_isWeightedHomogeneous {K : Type*} [CommRing K] {n : ℕ}
    {a w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ).IsWeightedHomogeneous w D) :
    (invertiblePoly K (Matrix.loopExponentMatrix (a ∘ Fin.rev))).IsWeightedHomogeneous
      (w ∘ Fin.rev) D := by
  rw [invertiblePoly_loopExponentMatrix_rev]
  exact isWeightedHomogeneous_rename_equiv Fin.revPerm hW

private lemma finrank_weightedJacobianPiece_loopTranspose_eq {K : Type*} [Field K]
    {n : ℕ} (a w : Fin n → ℕ) (m : ℕ) :
    Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) m) =
      Module.finrank K
        (weightedJacobianPiece (w ∘ Fin.rev)
          (invertiblePoly K (Matrix.loopExponentMatrix (a ∘ Fin.rev))) m) := by
  rw [(weightedJacobianPieceRenameEquiv Fin.revPerm w
    (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) m).finrank_eq,
    ← invertiblePoly_loopExponentMatrix_rev]
  simp only [Fin.revPerm_symm]
  rfl

/-- Above the Poincaré duality top degree $n D - 2 \sum_i w_i$, the weighted Jacobian piece of a
transpose canonical loop invertible polynomial vanishes. -/
theorem weightedJacobianPiece_loopTranspose_eq_bot_of_gt {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ).IsWeightedHomogeneous w D)
    {m : ℕ} (hm : n * D < m + 2 * ∑ i : Fin n, w i) :
    weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) m = ⊥ := by
  have hsum : ∑ i : Fin n, (w ∘ Fin.rev) i = ∑ i : Fin n, w i := Equiv.sum_comp Fin.revPerm w
  have hbot : weightedJacobianPiece (w ∘ Fin.rev)
      (invertiblePoly K (Matrix.loopExponentMatrix (a ∘ Fin.rev))) m = ⊥ :=
    weightedJacobianPiece_loopExponentMatrix_eq_bot_of_gt hn (fun i ↦ ha i.rev)
      (loopTranspose_isWeightedHomogeneous hW) (by rwa [hsum])
  rw [invertiblePoly_loopExponentMatrix_rev] at hbot
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hxmem : milnorRenameAlgEquiv Fin.revPerm
      (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) x ∈ (⊥ : Submodule K _) :=
    hbot ▸ (weightedJacobianPieceRenameEquiv Fin.revPerm w
      (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) m ⟨x, hx⟩).property
  rw [Submodule.mem_bot] at hxmem
  exact (milnorRenameAlgEquiv Fin.revPerm
    (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ)).injective (hxmem.trans (map_zero _).symm)

/-- Poincaré duality dimension symmetry for weighted Jacobian pieces of a transpose canonical
loop invertible polynomial:
$\dim_K M(W_{L(a)^{\mathsf{T}}})_{n D - (m + 2 \sum_i w_i)} =
\dim_K M(W_{L(a)^{\mathsf{T}}})_m$. -/
theorem finrank_weightedJacobianPiece_loopTranspose_symm {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ).IsWeightedHomogeneous w D)
    {m : ℕ} (hm : m + 2 * ∑ i : Fin n, w i ≤ n * D) :
    Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ)
          (n * D - (m + 2 * ∑ i : Fin n, w i))) =
      Module.finrank K
        (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) m) := by
  have hsum : ∑ i : Fin n, (w ∘ Fin.rev) i = ∑ i : Fin n, w i := Equiv.sum_comp Fin.revPerm w
  rw [finrank_weightedJacobianPiece_loopTranspose_eq a w,
    finrank_weightedJacobianPiece_loopTranspose_eq a w, ← hsum]
  exact finrank_weightedJacobianPiece_loopExponentMatrix_symm hn (fun i ↦ ha i.rev)
    (loopTranspose_isWeightedHomogeneous hW) (by rwa [hsum])

/-- Under strictly positive integer weights, the degree-$0$ weighted Jacobian piece of a
transpose canonical loop invertible polynomial has dimension $1$. -/
theorem finrank_weightedJacobianPiece_loopTranspose_zero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i : Fin n, 2 ≤ a i) {w : Fin n → ℕ} {D : ℕ}
    (hW : (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ).IsWeightedHomogeneous w D)
    (hw : ∀ i : Fin n, 0 < w i) :
    Module.finrank K
      (weightedJacobianPiece w (invertiblePoly K (Matrix.loopExponentMatrix a)ᵀ) 0) = 1 := by
  rw [finrank_weightedJacobianPiece_loopTranspose_eq a w 0]
  exact finrank_weightedJacobianPiece_loopExponentMatrix_zero hn (fun i ↦ ha i.rev)
    (loopTranspose_isWeightedHomogeneous hW) (fun i ↦ hw i.rev)

end LoopPoincareDuality

section Witness

/-- Concrete loop Milnor dimension witness: the $2$-variable loop polynomial
$X_0^2 X_1 + X_1^2 X_0$ (`Matrix.loop22ExponentMatrix`) has Milnor dimension $4$ over every
characteristic-zero field. -/
theorem finrank_milnorAlgebra_loop22ExponentMatrix (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (MilnorAlgebra (invertiblePoly K Matrix.loop22ExponentMatrix)) = 4 := by
  rw [Matrix.loop22ExponentMatrix_def,
    finrank_milnorAlgebra_loopExponentMatrix (le_refl 2) (fun _ ↦ le_refl 2)]
  decide

end Witness

end MvPolynomial
