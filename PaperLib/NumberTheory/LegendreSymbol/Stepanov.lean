module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.Polynomial.Expand
import TauCeti.Algebra.Polynomial.HasseDeriv
import TauCeti.Algebra.Polynomial.LinearFactor
import TauCeti.FieldTheory.Finite.Polynomial

/-!
# Stepanov Auxiliary Polynomials, Character Multiplicity Bounds, and Square-Value Obstructions

This module develops radical-clearing Hasse-derivative identities over commutative semirings,
non-squareness for odd-degree polynomials, two-variable non-vanishing of Stepanov auxiliary
polynomials, Stepanov's multiplicity bound for quadratic-character level sets over finite fields,
quantitative universal nonzero square-value existence over large finite fields of odd
characteristic, and the extremal degree-$(q - 2)$ square-value obstruction when
$q \equiv 3 \pmod{4}$.

## Main declarations

* `Polynomial.exists_mul_hasseDeriv_pow_mul_X_pow_eq`: radical-clearing factorization
  $f^k \partial^{(k)}(f^E X^j) = f^E B$ with $\deg B \le k \deg f + j$ over any commutative
  semiring.
* `Polynomial.not_isSquare_of_odd_natDegree`: odd-degree polynomials over integral domains are not
  squares.
* `Polynomial.eq_of_eval_X_pow_eq`, `Polynomial.natDegree_coeff_mul_le`,
  `Polynomial.coeff_sum_monomial_fin`: uniqueness of $X^Q$-evaluations under $X$-degree $< Q$,
  coefficientwise $X$-degree product bound, and coefficients of finite monomial sums.
* `Polynomial.stepanov_two_var_ne_zero`, `Polynomial.stepanov_aux_poly_ne_zero`: non-vanishing of
  bivariate and block-expanded Stepanov auxiliary polynomials over odd-order finite fields.
* `Polynomial.stepanovU`, `Polynomial.stepanovV`, `Polynomial.stepanovAuxPoly`,
  `Polynomial.stepanovLowPoly`: Stepanov coefficient, auxiliary, and reduced low-degree polynomials,
  together with `_def`, `@[simp, grind =]` linearity lemmas, degree bounds, and the Hasse-jet
  specialization identity `Polynomial.stepanovLowPoly_eval_eq`.
* `Polynomial.stepanov_card_mul_le_of_forall_pow_eq`,
  `Polynomial.stepanov_card_mul_le_of_forall_quadraticChar_eq`: Stepanov multiplicity bounds for
  Euler-power fibers and quadratic-character level sets.
* `Polynomial.four_mul_card_filter_quadraticChar_eq_one_ge`,
  `Polynomial.exists_ne_zero_ne_one_isSquare_eval_of_cubic_le_card`: quantitative lower bound on
  quadratic-residue values and universal existence of $a \notin \{0, 1\}$ with $f(a)$ a nonzero
  square when $4 d^3 + 10 d^2 + 12 d + 4 \le |F|$.
* `Polynomial.X_sub_C_mul_X_sub_C_mul_eq_X_pow_card_sub_X`,
  `Polynomial.sub_mul_eval_eq_neg_one_of_natDegree_eq_card_sub_two`,
  `Polynomial.eval_eq_neg_eval_of_natDegree_eq_card_sub_two`,
  `Polynomial.not_exists_ne_isSquare_eval_of_natDegree_eq_card_sub_two`: extremal degree-$(q - 2)$
  factorization $X^q - X$, opposite non-root values, and impossibility of two distinct nonzero
  square values when $q \equiv 3 \pmod{4}$.

## References

* Nitya Mani, Simon Rubinstein-Salzedo, *Diophantine Tuples over $\mathbb{Z}_p$*,
  arXiv:1902.09048 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### Hasse-derivative radical clearing over commutative semirings -/

section HasseDeriv

private lemma exists_hasseDeriv_pow_eq {S : Type*} [CommSemiring S] (f : S[X]) :
    ∀ (E k : ℕ), k ≤ E →
      ∃ A : S[X], A.natDegree ≤ k * f.natDegree ∧ hasseDeriv k (f ^ E) = f ^ (E - k) * A
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨1, by simp, by simp⟩
  | E + 1, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨hasseDeriv (E + 1) (f ^ (E + 1)),
        (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans natDegree_pow_le), by simp⟩
    · have hterm : ∀ ij : ℕ × ℕ, ∃ C_ij : S[X], ij ∈ Finset.antidiagonal k →
          C_ij.natDegree ≤ k * f.natDegree ∧
            hasseDeriv ij.1 (f ^ E) * hasseDeriv ij.2 f = f ^ (E + 1 - k) * C_ij := fun ij ↦ by
        by_cases hij : ij ∈ Finset.antidiagonal k
        · rw [Finset.mem_antidiagonal] at hij
          obtain ⟨A₁, hA₁deg, hA₁eq⟩ := exists_hasseDeriv_pow_eq f E ij.1 (by omega)
          rcases eq_or_ne ij.2 0 with h2 | h2
          · obtain rfl : ij.1 = k := by omega
            refine ⟨A₁, fun _ ↦ ⟨hA₁deg, ?_⟩⟩
            rw [h2, hasseDeriv_zero', hA₁eq]
            have hexp : E + 1 - ij.1 = (E - ij.1) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          · refine ⟨f ^ (ij.2 - 1) * A₁ * hasseDeriv ij.2 f, fun _ ↦ ⟨?_, ?_⟩⟩
            · refine natDegree_mul_le.trans
                ((add_le_add natDegree_mul_le (natDegree_hasseDeriv_le f ij.2)).trans ?_)
              have hpow : (f ^ (ij.2 - 1)).natDegree ≤ (ij.2 - 1) * f.natDegree :=
                natDegree_pow_le
              have hsub : f.natDegree - ij.2 ≤ f.natDegree := Nat.sub_le _ _
              have hsum : (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree =
                  k * f.natDegree := by
                calc
                  (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree
                      = (ij.1 + (ij.2 - 1 + 1)) * f.natDegree := by ring
                  _ = k * f.natDegree := by congr 1; omega
              omega
            · rw [hA₁eq]
              have hexp : E - ij.1 = (E + 1 - k) + (ij.2 - 1) := by omega
              rw [hexp, pow_add]
              ring
        · exact ⟨0, fun h ↦ (hij h).elim⟩
      choose C_fn hC using hterm
      refine ⟨∑ ij ∈ Finset.antidiagonal k, C_fn ij, (natDegree_sum_le _ _).trans ?_, ?_⟩
      · rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun ij hij ↦ (hC ij hij).1⟩
      · rw [pow_succ, hasseDeriv_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ij hij ↦ (hC ij hij).2

/-- Let $S$ be a commutative semiring, $f \in S[X]$, and $E, k, j \in \mathbb{N}$ with $k \le E$.
Then there exists $B \in S[X]$ of natural degree at most $k \deg f + j$ such that
$f^k \partial^{(k)}(f^E X^j) = f^E B$. -/
theorem exists_mul_hasseDeriv_pow_mul_X_pow_eq {S : Type*} [CommSemiring S] (f : S[X]) {E k : ℕ}
    (hk : k ≤ E) (j : ℕ) :
    ∃ B : S[X], B.natDegree ≤ k * f.natDegree + j ∧
      f ^ k * hasseDeriv k (f ^ E * X ^ j) = f ^ E * B := by
  have hterm : ∀ ij : ℕ × ℕ, ∃ B_ij : S[X], ij ∈ Finset.antidiagonal k →
      B_ij.natDegree ≤ k * f.natDegree + j ∧
        f ^ k * (hasseDeriv ij.1 (f ^ E) * hasseDeriv ij.2 (X ^ j)) = f ^ E * B_ij := fun ij ↦ by
    by_cases hij : ij ∈ Finset.antidiagonal k
    · rw [Finset.mem_antidiagonal] at hij
      obtain ⟨A₁, hA₁deg, hA₁eq⟩ := exists_hasseDeriv_pow_eq f E ij.1 (by omega)
      refine ⟨f ^ ij.2 * A₁ * hasseDeriv ij.2 (X ^ j), fun _ ↦ ⟨?_, ?_⟩⟩
      · refine natDegree_mul_le.trans
          ((add_le_add natDegree_mul_le (natDegree_hasseDeriv_le (X ^ j) ij.2)).trans ?_)
        have hpow : (f ^ ij.2).natDegree ≤ ij.2 * f.natDegree := natDegree_pow_le
        have hX : (X ^ j : S[X]).natDegree - ij.2 ≤ j :=
          (Nat.sub_le _ _).trans (natDegree_X_pow_le j)
        have hsum : ij.2 * f.natDegree + ij.1 * f.natDegree = k * f.natDegree := by
          rw [← add_mul, add_comm, hij]
        omega
      · rw [hA₁eq]
        have hexp : k + (E - ij.1) = E + ij.2 := by omega
        calc
          f ^ k * (f ^ (E - ij.1) * A₁ * hasseDeriv ij.2 (X ^ j))
              = f ^ (k + (E - ij.1)) * A₁ * hasseDeriv ij.2 (X ^ j) := by rw [pow_add]; ring
          _ = f ^ E * (f ^ ij.2 * A₁ * hasseDeriv ij.2 (X ^ j)) := by rw [hexp, pow_add]; ring
    · exact ⟨0, fun h ↦ (hij h).elim⟩
  choose B_fn hB using hterm
  refine ⟨∑ ij ∈ Finset.antidiagonal k, B_fn ij, (natDegree_sum_le _ _).trans ?_, ?_⟩
  · rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun ij hij ↦ (hB ij hij).1⟩
  · rw [hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij hij ↦ (hB ij hij).2

end HasseDeriv

/-! ### Non-squareness criteria and Stepanov auxiliary polynomial non-vanishing -/

section NonSquare

/-- Over an integral domain $R$, no polynomial of odd natural degree is a square in $R[X]$. -/
theorem not_isSquare_of_odd_natDegree {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}
    (hodd : Odd f.natDegree) : ¬ IsSquare f := by
  rintro ⟨g, rfl⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp at hodd
  rw [natDegree_mul hg0 hg0] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

end NonSquare

section StepanovNonVanishing

private lemma coeff_eval_X_pow_eq {R : Type*} [CommRing R] {Q : ℕ} {P : (R[X])[X]}
    (hdeg : ∀ i : ℕ, (P.coeff i).natDegree < Q) (m : ℕ) {r : ℕ} (hr : r < Q) :
    (P.eval (X ^ Q)).coeff (m * Q + r) = (P.coeff m).coeff r := by
  set N := max (P.natDegree + 1) (m + 1)
  rw [eval_eq_sum_range' (n := N) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)),
    finsetSum_coeff, Finset.sum_eq_single m]
  · rw [← pow_mul, mul_comm Q m, coeff_mul_X_pow']; simp
  · intro i _ him
    rw [← pow_mul, mul_comm Q i, coeff_mul_X_pow']
    split_ifs with hle
    · have hi_lt : i < m := by
        by_contra hge
        have := Nat.mul_le_mul_right Q (lt_of_le_of_ne (not_lt.mp hge) him.symm)
        rw [Nat.succ_mul] at this; omega
      have hQ_le : Q ≤ m * Q + r - i * Q := by
        have := Nat.mul_le_mul_right Q hi_lt; rw [Nat.succ_mul] at this; omega
      exact coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_le hQ_le)
    · rfl
  · exact fun hmN ↦ (hmN (Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)))).elim

/-- For $P_1, P_2 \in (R[X])[Y]$ of $X$-degree $< Q$, $P_1(X^Q) = P_2(X^Q)$ implies $P_1 = P_2$. -/
theorem eq_of_eval_X_pow_eq {R : Type*} [CommRing R] {Q : ℕ} {P₁ P₂ : (R[X])[X]}
    (hdeg₁ : ∀ i : ℕ, (P₁.coeff i).natDegree < Q)
    (hdeg₂ : ∀ i : ℕ, (P₂.coeff i).natDegree < Q)
    (heval : P₁.eval (X ^ Q) = P₂.eval (X ^ Q)) : P₁ = P₂ := by
  rw [← sub_eq_zero]
  have hdeg : ∀ i : ℕ, ((P₁ - P₂).coeff i).natDegree < Q := fun i ↦ by
    rw [coeff_sub]; exact (natDegree_sub_le _ _).trans_lt (max_lt (hdeg₁ i) (hdeg₂ i))
  have hev0 : (P₁ - P₂).eval (X ^ Q) = 0 := by rw [eval_sub, heval, sub_self]
  ext m r; rw [coeff_zero, coeff_zero]
  by_cases hr : r < Q
  · rw [← coeff_eval_X_pow_eq hdeg m hr, hev0, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt ((hdeg m).trans_le (not_lt.mp hr))

/-- In $(R[X])[Y]$, $X$-degree bounds $d_1, d_2$ on $P_1, P_2$ yield $d_1 + d_2$ for $P_1 P_2$. -/
theorem natDegree_coeff_mul_le {R : Type*} [CommRing R] {P₁ P₂ : (R[X])[X]} {d₁ d₂ : ℕ}
    (h₁ : ∀ i : ℕ, (P₁.coeff i).natDegree ≤ d₁)
    (h₂ : ∀ i : ℕ, (P₂.coeff i).natDegree ≤ d₂) (m : ℕ) :
    ((P₁ * P₂).coeff m).natDegree ≤ d₁ + d₂ := by
  rw [coeff_mul]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun ij _ ↦ natDegree_mul_le.trans (add_le_add (h₁ ij.1) (h₂ ij.2))⟩

/-- The $i$-th coefficient of $\sum_{l < L} u_l X^l$ is $u_i$ for $i < L$ and $0$ otherwise. -/
theorem coeff_sum_monomial_fin {S : Type*} [Semiring S] {L : ℕ} (u : Fin L → S) (i : ℕ) :
    (∑ l : Fin L, monomial (l : ℕ) (u l)).coeff i = if h : i < L then u ⟨i, h⟩ else 0 := by
  rw [finsetSum_coeff]
  by_cases hi : i < L
  · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · exact fun l _ hne ↦ by
        rw [coeff_monomial_apply, ite_eq_right]; exact fun h ↦ hne (Fin.ext h.symm)
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [coeff_monomial_apply, ite_eq_right]; omega

/-- Over a finite field $F$ of odd cardinality $q = |F|$, if $f \in F[X]$ is monic and not a
square, and $U, V \in (F[X])[Y]$ are not both zero with $X$-degrees of all $Y$-coefficients at
most $K'$ where $2 K' + \deg f < q$, then $U(X^q) + f(X)^{(q-1)/2} V(X^q) \neq 0$. -/
theorem stepanov_two_var_ne_zero {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {U V : (F[X])[X]} (hUV : U ≠ 0 ∨ V ≠ 0) {K' : ℕ}
    (hU : ∀ i : ℕ, (U.coeff i).natDegree ≤ K') (hV : ∀ i : ℕ, (V.coeff i).natDegree ≤ K')
    (hK' : 2 * K' + f.natDegree < Fintype.card F) :
    U.eval (X ^ Fintype.card F) + f ^ ((Fintype.card F - 1) / 2) * V.eval (X ^ Fintype.card F) ≠
      0 := by
  set Q := Fintype.card F; set E := (Q - 1) / 2; intro hzero
  have h2E : 2 * E + 1 = Q := by obtain ⟨m, hm⟩ := hodd; omega
  have heq_eval : (U.eval (X ^ Q)) ^ 2 * f = (V.eval (X ^ Q)) ^ 2 * f ^ Q := by
    rw [eq_neg_of_add_eq_zero_left hzero, ← h2E]
    ring
  set P₁ : (F[X])[X] := U ^ 2 * C f; set P₂ : (F[X])[X] := V ^ 2 * f.map C
  have hP_eval : P₁.eval (X ^ Q) = P₂.eval (X ^ Q) := by
    dsimp [P₁, P₂]
    rw [eval_mul, eval_pow, eval_C, eval_mul, eval_pow, eval_map, ← comp,
      ← expand_eq_comp_X_pow, FiniteField.Polynomial.expand_card, heq_eval]
  have hU2 : ∀ i : ℕ, ((U ^ 2).coeff i).natDegree ≤ K' + K' :=
    fun i ↦ by rw [sq]; exact natDegree_coeff_mul_le hU hU i
  have hV2 : ∀ i : ℕ, ((V ^ 2).coeff i).natDegree ≤ K' + K' :=
    fun i ↦ by rw [sq]; exact natDegree_coeff_mul_le hV hV i
  have hP₁_deg : ∀ i : ℕ, (P₁.coeff i).natDegree < Q := fun i ↦ by
    dsimp [P₁]; rw [coeff_mul_C]
    have := natDegree_mul_le.trans (add_le_add (hU2 i) (le_refl f.natDegree)); omega
  have hP₂_deg : ∀ i : ℕ, (P₂.coeff i).natDegree < Q := fun i ↦ by
    dsimp [P₂]
    have hfC : ∀ j : ℕ, ((f.map (C : F →+* F[X])).coeff j).natDegree ≤ 0 := fun j ↦ by
      rw [coeff_map, natDegree_C]
    have := natDegree_coeff_mul_le hV2 hfC i; omega
  have hP_eq : P₁ = P₂ := eq_of_eval_X_pow_eq hP₁_deg hP₂_deg hP_eval
  have hf_map_monic : (f.map (C : F →+* F[X])).Monic := hf_monic.map C
  have hU_ne : U ≠ 0 := fun hU0 ↦ hUV.elim (· hU0) fun hV_ne ↦ hV_ne <| by
    have h0 : V ^ 2 * f.map C = 0 := by
      dsimp [P₁, P₂] at hP_eq; rw [hU0, zero_pow (by decide), zero_mul] at hP_eq; exact hP_eq.symm
    exact (mul_eq_zero.mp h0).elim sq_eq_zero_iff.mp fun hf0 ↦ (hf_map_monic.ne_zero hf0).elim
  have hlead := congrArg leadingCoeff hP_eq; dsimp [P₁, P₂] at hlead
  rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_pow,
    hf_map_monic.leadingCoeff, mul_one] at hlead
  obtain ⟨w, hw⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨f, hlead.symm⟩
  exact hf_sq ⟨w, mul_left_cancel₀ (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hU_ne))
    (by rw [hw] at hlead; linear_combination hlead)⟩

/-- Over a finite field $F$ of odd cardinality $q = |F|$, if $f \in F[X]$ is monic and not a
square, and $u, v : \{0, \dots, L - 1\} \to F[X]$ are not both identically zero with $\deg u_l < K$
and $\deg v_l < K$ where $2(K - 1) + \deg f < q$, then
$\sum_{l < L} (u_l + f^{(q-1)/2} v_l) X^{l q} \neq 0$. -/
theorem stepanov_aux_poly_ne_zero {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K : ℕ} {u v : Fin L → F[X]} (huv : (∃ l, u l ≠ 0) ∨ (∃ l, v l ≠ 0))
    (hu : ∀ l, (u l).natDegree < K) (hv : ∀ l, (v l).natDegree < K)
    (hK : 2 * (K - 1) + f.natDegree < Fintype.card F) :
    ∑ l : Fin L, (u l + f ^ ((Fintype.card F - 1) / 2) * v l) * X ^ ((l : ℕ) * Fintype.card F) ≠
      0 := by
  set Q := Fintype.card F; set E := (Q - 1) / 2
  set U : (F[X])[X] := ∑ l : Fin L, monomial (l : ℕ) (u l)
  set V : (F[X])[X] := ∑ l : Fin L, monomial (l : ℕ) (v l)
  have hsum_ne {w : Fin L → F[X]} {l : Fin L} (hl : w l ≠ 0) :
      (∑ m : Fin L, monomial (m : ℕ) (w m)) ≠ 0 := fun h0 ↦ hl <| by
    have h := congrArg (·.coeff (l : ℕ)) h0
    rw [coeff_sum_monomial_fin, coeff_zero] at h
    simpa [l.isLt] using h
  have hUV : U ≠ 0 ∨ V ≠ 0 := huv.imp (fun ⟨_, hl⟩ ↦ hsum_ne hl) (fun ⟨_, hl⟩ ↦ hsum_ne hl)
  have hdeg_le {w : Fin L → F[X]} (hw : ∀ l, (w l).natDegree < K) (i : ℕ) :
      ((∑ l : Fin L, monomial (l : ℕ) (w l)).coeff i).natDegree ≤ K - 1 := by
    rw [coeff_sum_monomial_fin]
    split_ifs with hi <;> [exact Nat.le_sub_one_of_lt (hw ⟨i, hi⟩); simp]
  have hne := stepanov_two_var_ne_zero hodd hf_monic hf_sq hUV (hdeg_le hu) (hdeg_le hv) hK
  have heq : ∑ l : Fin L, (u l + f ^ E * v l) * X ^ ((l : ℕ) * Q) =
      U.eval (X ^ Q) + f ^ E * V.eval (X ^ Q) := by
    dsimp [U, V]
    rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eval_monomial, eval_monomial, ← pow_mul, mul_comm Q (l : ℕ)]
    ring
  rwa [heq]

end StepanovNonVanishing

/-! ### Stepanov auxiliary and reduced low-degree polynomials -/

section StepanovPolysSemiring

variable {R : Type*} [Semiring R] {L K : ℕ}

/-- Given a coefficient array $a$ indexed by $\{0, 1\} \times \{0, \dots, L - 1\} \times
\{0, \dots, K - 1\}$ over a semiring $R$, the first Stepanov coefficient polynomial at index
$l < L$ is $u_l(X) = \sum_{j < K} a(0, l, j) X^j \in R[X]$. -/
noncomputable def stepanovU (a : Bool × Fin L × Fin K → R) (l : Fin L) : R[X] :=
  ∑ j : Fin K, monomial (j : ℕ) (a (false, l, j))

/-- Defining expansion of `Polynomial.stepanovU` as a sum of monomials. -/
theorem stepanovU_def (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovU a l = ∑ j : Fin K, monomial (j : ℕ) (a (false, l, j)) := by rfl

/-- Given a coefficient array $a$ indexed by $\{0, 1\} \times \{0, \dots, L - 1\} \times
\{0, \dots, K - 1\}$ over a semiring $R$, the second Stepanov coefficient polynomial at index
$l < L$ is $v_l(X) = \sum_{j < K} a(1, l, j) X^j \in R[X]$. -/
noncomputable def stepanovV (a : Bool × Fin L × Fin K → R) (l : Fin L) : R[X] :=
  ∑ j : Fin K, monomial (j : ℕ) (a (true, l, j))

/-- Defining expansion of `Polynomial.stepanovV` as a sum of monomials. -/
theorem stepanovV_def (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovV a l = ∑ j : Fin K, monomial (j : ℕ) (a (true, l, j)) := by rfl

/-- The `i`-th coefficient of `stepanovU a l` is `a (false, l, ⟨i, h⟩)` when `i < K` and `0`
otherwise. -/
@[simp, grind =]
theorem coeff_stepanovU (a : Bool × Fin L × Fin K → R) (l : Fin L) (i : ℕ) :
    (stepanovU a l).coeff i = if h : i < K then a (false, l, ⟨i, h⟩) else 0 := by
  rw [stepanovU_def, coeff_sum_monomial_fin]

/-- The `i`-th coefficient of `stepanovV a l` is `a (true, l, ⟨i, h⟩)` when `i < K` and `0`
otherwise. -/
@[simp, grind =]
theorem coeff_stepanovV (a : Bool × Fin L × Fin K → R) (l : Fin L) (i : ℕ) :
    (stepanovV a l).coeff i = if h : i < K then a (true, l, ⟨i, h⟩) else 0 := by
  rw [stepanovV_def, coeff_sum_monomial_fin]

/-- The zero coefficient array produces `stepanovU 0 l = 0`. -/
@[simp, grind =]
theorem stepanovU_zero (l : Fin L) :
    stepanovU (0 : Bool × Fin L × Fin K → R) l = 0 := by simp [stepanovU_def]

/-- The zero coefficient array produces `stepanovV 0 l = 0`. -/
@[simp, grind =]
theorem stepanovV_zero (l : Fin L) :
    stepanovV (0 : Bool × Fin L × Fin K → R) l = 0 := by simp [stepanovV_def]

/-- `Polynomial.stepanovU` is additive in the coefficient array `a`. -/
@[simp, grind =]
theorem stepanovU_add (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovU (a₁ + a₂) l = stepanovU a₁ l + stepanovU a₂ l := by
  simp only [stepanovU_def, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- `Polynomial.stepanovV` is additive in the coefficient array `a`. -/
@[simp, grind =]
theorem stepanovV_add (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovV (a₁ + a₂) l = stepanovV a₁ l + stepanovV a₂ l := by
  simp only [stepanovV_def, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- The natural degree of `Polynomial.stepanovU` at $a$ and $l$ is at most $K - 1$. -/
theorem stepanovU_natDegree_le (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    (stepanovU a l).natDegree ≤ K - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; simp [show ¬ n < K by omega]

/-- The natural degree of `Polynomial.stepanovV` at $a$ and $l$ is at most $K - 1$. -/
theorem stepanovV_natDegree_le (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    (stepanovV a l).natDegree ≤ K - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; simp [show ¬ n < K by omega]

end StepanovPolysSemiring

section StepanovPolysRing

variable {R : Type*} [Ring R] {L K : ℕ}

/-- `Polynomial.stepanovU` preserves subtraction of coefficient arrays over a ring `R`. -/
@[simp, grind =]
theorem stepanovU_sub (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovU (a₁ - a₂) l = stepanovU a₁ l - stepanovU a₂ l := by
  simp only [stepanovU_def, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

/-- `Polynomial.stepanovV` preserves subtraction of coefficient arrays over a ring `R`. -/
@[simp, grind =]
theorem stepanovV_sub (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovV (a₁ - a₂) l = stepanovV a₁ l - stepanovV a₂ l := by
  simp only [stepanovV_def, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

end StepanovPolysRing

section StepanovAuxLowCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Given $Q, E \in \mathbb{N}$, $f \in R[X]$, and a coefficient array $a$ indexed by
$\{0, 1\} \times \{0, \dots, L - 1\} \times \{0, \dots, K - 1\}$ over a commutative semiring $R$,
the Stepanov auxiliary polynomial is $W_a(X) = \sum_{l < L} (u_l(X) + f(X)^E v_l(X)) X^{l Q}$,
where $u_l$ and $v_l$ are `Polynomial.stepanovU` and `Polynomial.stepanovV`. -/
noncomputable def stepanovAuxPoly (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) : R[X] :=
  ∑ l : Fin L, (stepanovU a l + f ^ E * stepanovV a l) * X ^ ((l : ℕ) * Q)

/-- Defining expansion of `Polynomial.stepanovAuxPoly`. -/
theorem stepanovAuxPoly_def (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) :
    stepanovAuxPoly Q f E a =
      ∑ l : Fin L, (stepanovU a l + f ^ E * stepanovV a l) * X ^ ((l : ℕ) * Q) := by rfl

/-- The zero coefficient array produces `stepanovAuxPoly Q f E 0 = 0`. -/
@[simp, grind =]
theorem stepanovAuxPoly_zero (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ} :
    stepanovAuxPoly Q f E (0 : Bool × Fin L × Fin K → R) = 0 := by simp [stepanovAuxPoly_def]

/-- `Polynomial.stepanovAuxPoly` is additive in the coefficient array `a`. -/
@[simp, grind =]
theorem stepanovAuxPoly_add (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a₁ a₂ : Bool × Fin L × Fin K → R) :
    stepanovAuxPoly Q f E (a₁ + a₂) = stepanovAuxPoly Q f E a₁ + stepanovAuxPoly Q f E a₂ := by
  simp only [stepanovAuxPoly_def, stepanovU_add, stepanovV_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The Stepanov auxiliary polynomial `Polynomial.stepanovAuxPoly` at $Q, f, E, a$ has natural
degree at most $(L - 1) Q + E \deg f + K$. -/
theorem natDegree_stepanovAuxPoly_le (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) :
    (stepanovAuxPoly Q f E a).natDegree ≤ (L - 1) * Q + E * f.natDegree + K := by
  rw [stepanovAuxPoly_def]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun l _ ↦ natDegree_mul_le.trans ?_⟩
  have hX : (X ^ ((l : ℕ) * Q) : R[X]).natDegree ≤ (L - 1) * Q :=
    (natDegree_X_pow_le _).trans (Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt l.isLt))
  have hadd : (stepanovU a l + f ^ E * stepanovV a l).natDegree ≤ E * f.natDegree + K :=
    (natDegree_add_le _ _).trans (max_le (by have := stepanovU_natDegree_le a l; omega)
      (natDegree_mul_le.trans (by
        have := natDegree_pow_le (p := f) (n := E); have := stepanovV_natDegree_le a l; omega)))
  omega

/-- Given $f \in R[X]$, $c \in R$, a family of polynomials $B_{k, j} \in R[X]$ for $k < M$ and
$j < K$, and a coefficient array $a$ over a commutative semiring $R$, the $k$-th reduced low-degree
Stepanov polynomial is $\sum_{l < L} (f(X)^k \partial^{(k)} u_l(X) +
c \sum_{j < K} a(1, l, j) B_{k, j}(X)) X^l \in R[X]$. -/
noncomputable def stepanovLowPoly (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a : Bool × Fin L × Fin K → R) (k : Fin M) : R[X] :=
  ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
    C c * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ (l : ℕ)

/-- Defining expansion of `Polynomial.stepanovLowPoly`. -/
theorem stepanovLowPoly_def (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a : Bool × Fin L × Fin K → R) (k : Fin M) :
    stepanovLowPoly f c B a k =
      ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
        C c * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ (l : ℕ) := by rfl

/-- The zero coefficient array produces `stepanovLowPoly f c B 0 k = 0`. -/
@[simp, grind =]
theorem stepanovLowPoly_zero (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (k : Fin M) :
    stepanovLowPoly f c B (0 : Bool × Fin L × Fin K → R) k = 0 := by simp [stepanovLowPoly_def]

/-- `Polynomial.stepanovLowPoly` is additive in the coefficient array `a`. -/
@[simp, grind =]
theorem stepanovLowPoly_add (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a₁ a₂ : Bool × Fin L × Fin K → R) (k : Fin M) :
    stepanovLowPoly f c B (a₁ + a₂) k =
      stepanovLowPoly f c B a₁ k + stepanovLowPoly f c B a₂ k := by
  simp only [stepanovLowPoly_def, stepanovU_add, map_add, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- When $L, K \ge 1$ and $\deg B_{k, j} \le k \deg f + j$, the reduced polynomial
`Polynomial.stepanovLowPoly` at $f, c, B, a, k$ has natural degree strictly less than
$M \deg f + K + L$. -/
theorem natDegree_stepanovLowPoly_lt (f : R[X]) (c : R) {L K M : ℕ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) {B : Fin M → Fin K → R[X]}
    (hB : ∀ (k : Fin M) (j : Fin K), (B k j).natDegree ≤ (k : ℕ) * f.natDegree + (j : ℕ))
    (a : Bool × Fin L × Fin K → R) (k : Fin M) :
    (stepanovLowPoly f c B a k).natDegree < M * f.natDegree + K + L := by
  rw [stepanovLowPoly_def]; refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  refine ⟨by omega, fun l _ ↦ natDegree_mul_le.trans_lt ?_⟩
  have hX : (X ^ (l : ℕ) : R[X]).natDegree ≤ L - 1 :=
    (natDegree_X_pow_le _).trans (Nat.le_sub_one_of_lt l.isLt)
  have hkd : (k : ℕ) * f.natDegree ≤ M * f.natDegree := Nat.mul_le_mul_right _ k.isLt.le
  have h1 : (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l)).natDegree ≤
      (k : ℕ) * f.natDegree + (K - 1) :=
    natDegree_mul_le.trans (add_le_add natDegree_pow_le
      ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (stepanovU_natDegree_le a l))))
  have h2 : (C c * ∑ j : Fin K, C (a (true, l, j)) * B k j).natDegree ≤
      (k : ℕ) * f.natDegree + (K - 1) := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j _ ↦ (natDegree_C_mul_le _ _).trans
      ((hB k j).trans (by have := j.isLt; omega))⟩
  have hadd := (natDegree_add_le _ _).trans (max_le h1 h2)
  omega

end StepanovAuxLowCommSemiring

section StepanovAuxLowCommRing

variable {R : Type*} [CommRing R]

/-- `Polynomial.stepanovAuxPoly` preserves subtraction of coefficient arrays over a commutative
ring `R`. -/
@[simp, grind =]
theorem stepanovAuxPoly_sub (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a₁ a₂ : Bool × Fin L × Fin K → R) :
    stepanovAuxPoly Q f E (a₁ - a₂) = stepanovAuxPoly Q f E a₁ - stepanovAuxPoly Q f E a₂ := by
  simp only [stepanovAuxPoly_def, stepanovU_sub, stepanovV_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- `Polynomial.stepanovLowPoly` preserves subtraction of coefficient arrays over a commutative
ring `R`. -/
@[simp, grind =]
theorem stepanovLowPoly_sub (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a₁ a₂ : Bool × Fin L × Fin K → R) (k : Fin M) :
    stepanovLowPoly f c B (a₁ - a₂) k =
      stepanovLowPoly f c B a₁ k - stepanovLowPoly f c B a₂ k := by
  simp only [stepanovLowPoly_def, stepanovU_sub, map_sub, Pi.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end StepanovAuxLowCommRing

section StepanovMultiplicityBound

/-- Over a finite field $F$ of cardinality $q = |F|$, if
$f^k \partial^{(k)}(f^E X^j) = f^E B_{k, j}$ for all $k < M$ and $j < K$, then at any $x \in F$
with $f(x)^E = c$ and any $k < q$, $f(x)^k (\partial^{(k)} W_a)(x) = P_{a, k}(x)$. -/
theorem stepanovLowPoly_eval_eq {F : Type*} [Field F] [Fintype F] (f : F[X]) (E : ℕ) (c : F)
    {L K M : ℕ} {B : Fin M → Fin K → F[X]}
    (hB : ∀ (k : Fin M) (j : Fin K),
      f ^ (k : ℕ) * hasseDeriv (k : ℕ) (f ^ E * X ^ (j : ℕ)) = f ^ E * B k j)
    (a : Bool × Fin L × Fin K → F) (k : Fin M) (hkQ : (k : ℕ) < Fintype.card F)
    {x : F} (hx : (f.eval x) ^ E = c) :
    (f.eval x) ^ (k : ℕ) * (hasseDeriv (k : ℕ) (stepanovAuxPoly (Fintype.card F) f E a)).eval x =
      (stepanovLowPoly f c B a k).eval x := by
  set Q := Fintype.card F
  have hderiv : f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovAuxPoly Q f E a) =
      ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
        f ^ E * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ ((l : ℕ) * Q) := by
    rw [stepanovAuxPoly_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hQ : Q = Nat.card F := (Nat.card_eq_fintype_card (α := F)).symm
    rw [pow_mul, hQ, hasseDeriv_mul_pow_natCard (hQ ▸ hkQ), ← hQ, ← pow_mul, ← mul_assoc,
      map_add, mul_add]
    congr 2
    rw [stepanovV_def, Finset.mul_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm (f ^ E), ← smul_eq_C_mul, LinearMap.map_smul,
      smul_eq_C_mul, mul_left_comm (f ^ (k : ℕ)), hB k j]
    ring
  have heval := congrArg (eval x) hderiv
  rw [eval_mul, eval_pow] at heval
  rw [heval, stepanovLowPoly_def, eval_finsetSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, hx]
  rw [mul_comm (l : ℕ) Q, pow_mul, FiniteField.pow_card]

/-- Let $F$ be a finite field of odd cardinality $q = |F|$ and $f \in F[X]$ be monic and not a
square. If $L, K \ge 1$, $M \le (q - 1)/2$, $M(M \deg f + K + L) < 2 L K$, and
$2(K - 1) + \deg f < q$, then for any $c \in F$ and $S \subseteq F$ on which $f(x) \neq 0$ and
$f(x)^{(q - 1)/2} = c$, we have $M |S| \le (L - 1) q + ((q - 1)/2) \deg f + K$. -/
theorem stepanov_card_mul_le_of_forall_pow_eq {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hME : M ≤ (Fintype.card F - 1) / 2)
    (hdim : M * (M * f.natDegree + K + L) < 2 * L * K)
    (hKdeg : 2 * (K - 1) + f.natDegree < Fintype.card F) (c : F) {S : Finset F}
    (hS : ∀ x ∈ S, f.eval x ≠ 0 ∧ (f.eval x) ^ ((Fintype.card F - 1) / 2) = c) :
    M * S.card ≤
      (L - 1) * Fintype.card F + ((Fintype.card F - 1) / 2) * f.natDegree + K := by
  set Q := Fintype.card F; set E := (Q - 1) / 2; set N := M * f.natDegree + K + L
  let B' : Fin M → Fin K → F[X] := fun k j ↦ f.hasseDerivCofactor E (k : ℕ) (X ^ (j : ℕ))
  have hBdeg : ∀ (k : Fin M) (j : Fin K), (B' k j).natDegree ≤ (k : ℕ) * f.natDegree + (j : ℕ) :=
    fun k j ↦ (natDegree_hasseDerivCofactor_le f E k (X ^ (j : ℕ))).trans
      (add_le_add le_rfl (natDegree_X_pow_le _))
  have hBeq : ∀ (k : Fin M) (j : Fin K),
      f ^ (k : ℕ) * hasseDeriv (k : ℕ) (f ^ E * X ^ (j : ℕ)) = f ^ E * B' k j :=
    fun k j ↦ (pow_mul_hasseDerivCofactor f E k (X ^ (j : ℕ))).symm
  have hcard_lt : Fintype.card (Fin M × Fin N → F) < Fintype.card (Bool × Fin L × Fin K → F) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      ← mul_assoc]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hdim
  obtain ⟨a₁, a₂, ha_ne, ha_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (a : Bool × Fin L × Fin K → F) (kn : Fin M × Fin N) ↦
      (stepanovLowPoly f c B' a kn.1).coeff (kn.2 : ℕ)) hcard_lt
  set a := a₁ - a₂
  have hlow_zero : ∀ k : Fin M, stepanovLowPoly f c B' a k = 0 := fun k ↦ by
    ext n; rw [coeff_zero]
    by_cases hn : n < N
    · rw [stepanovLowPoly_sub, coeff_sub, congrFun ha_eq (k, ⟨n, hn⟩), sub_self]
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_stepanovLowPoly_lt f c hL hK hBdeg a k).trans_le (not_lt.mp hn))
  have ha0 : a ≠ 0 := sub_ne_zero.mpr ha_ne
  have huv : (∃ l, stepanovU a l ≠ 0) ∨ (∃ l, stepanovV a l ≠ 0) := by
    obtain ⟨⟨b, l, j⟩, hne⟩ := Function.ne_iff.mp ha0
    cases b
    · exact Or.inl ⟨l, fun h0 ↦ hne (by simpa using congrArg (·.coeff (j : ℕ)) h0)⟩
    · exact Or.inr ⟨l, fun h0 ↦ hne (by simpa using congrArg (·.coeff (j : ℕ)) h0)⟩
  have hW_ne : stepanovAuxPoly Q f E a ≠ 0 := stepanov_aux_poly_ne_zero hodd hf_monic hf_sq huv
    (fun l ↦ by have := stepanovU_natDegree_le a l; omega)
    (fun l ↦ by have := stepanovV_natDegree_le a l; omega) hKdeg
  have hvan : ∀ x ∈ S, ∀ k < M, (hasseDeriv k (stepanovAuxPoly Q f E a)).eval x = 0 := by
    intro x hx k hk
    have hkQ : k < Q := by have := Fintype.one_lt_card (α := F); omega
    have hev := stepanovLowPoly_eval_eq f E c hBeq a ⟨k, hk⟩ hkQ (hS x hx).2
    rw [hlow_zero ⟨k, hk⟩, eval_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero k (hS x hx).1)
  exact (mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero hW_ne hvan).trans
    (natDegree_stepanovAuxPoly_le Q f E a)

private lemma eval_ne_zero_of_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} {ε : ℤ} (hε : ε ≠ 0) {x : F} (hx : quadraticChar F (f.eval x) = ε) :
    f.eval x ≠ 0 :=
  fun h0 ↦ hε (by rw [← hx, h0, quadraticChar_zero])

private lemma stepanov_eval_pow_eq_of_quadraticChar_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {f : F[X]} {ε : ℤ} {x : F}
    (hx : quadraticChar F (f.eval x) = ε) :
    (f.eval x) ^ ((Fintype.card F - 1) / 2) = (ε : F) := by
  have hodd : Odd (Fintype.card F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF)
  have hE : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by obtain ⟨m, hm⟩ := hodd; omega
  rw [hE, ← quadraticChar_eq_pow_of_char_ne_two' hF (f.eval x), hx]

/-- Over a finite field $F$ with $\mathrm{char}(F) \neq 2$, if $f \in F[X]$ is monic and not a
square, $L, K \ge 1$, $M \le (|F|-1)/2$, $M(M \deg f + K + L) < 2 L K$, and
$2(K - 1) + \deg f < |F|$, then for any $\varepsilon \in \mathbb{Z} \setminus \{0\}$,
$M |\{x \in F : \chi_F(f(x)) = \varepsilon\}| \le (L - 1) |F| + ((|F| - 1)/2) \deg f + K$. -/
theorem stepanov_card_mul_le_of_forall_quadraticChar_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hME : M ≤ (Fintype.card F - 1) / 2)
    (hdim : M * (M * f.natDegree + K + L) < 2 * L * K)
    (hKdeg : 2 * (K - 1) + f.natDegree < Fintype.card F) {ε : ℤ} (hε : ε ≠ 0) :
    M * (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = ε)).card ≤
      (L - 1) * Fintype.card F + ((Fintype.card F - 1) / 2) * f.natDegree + K :=
  stepanov_card_mul_le_of_forall_pow_eq (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF))
    hf_monic hf_sq hL hK hME hdim hKdeg (ε : F) fun _ hx ↦
    let hx' := (Finset.mem_filter.mp hx).2
    ⟨eval_ne_zero_of_quadraticChar_eq hε hx', stepanov_eval_pow_eq_of_quadraticChar_eq hF hx'⟩

end StepanovMultiplicityBound

/-! ### Quantitative square-value existence and extremal degree-(q - 2) obstruction -/

section SquareValueAndObstruction

variable {F : Type*} [Field F] [Fintype F]

private lemma quadraticChar_eq_one_iff_ne_zero_and_isSquare [DecidableEq F] (a : F) :
    quadraticChar F a = 1 ↔ a ≠ 0 ∧ IsSquare a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact ⟨fun h ↦ ⟨ha, (quadraticChar_one_iff_isSquare ha).mp h⟩,
      fun ⟨_, hsq⟩ ↦ (quadraticChar_one_iff_isSquare ha).mpr hsq⟩

private lemma add_card_filter_quadraticChar_eval_eq_card [DecidableEq F] (f : F[X]) :
    (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 1)).card +
        (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = -1)).card +
        (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 0)).card =
      Fintype.card F := by
  set S_pos := Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 1)
  set S_neg := Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = -1)
  set S_zero := Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 0)
  have hunion1 : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion2 : Disjoint (S_pos ∪ S_neg) S_zero := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
  have hall : S_pos ∪ S_neg ∪ S_zero = Finset.univ := by
    ext x
    simp only [S_pos, S_neg, S_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases quadraticChar_isQuadratic F (f.eval x) with h | h | h <;> simp [h]
  rw [← Finset.card_union_of_disjoint hunion1, ← Finset.card_union_of_disjoint hunion2,
    hall, Finset.card_univ]

private lemma card_filter_quadraticChar_eval_eq_zero_le_natDegree [DecidableEq F] {f : F[X]}
    (hf0 : f ≠ 0) :
    (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 0)).card ≤ f.natDegree := by
  have hsub : Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 0) ⊆
      f.roots.toFinset := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, mem_roots hf0, IsRoot.def]
    exact quadraticChar_eq_zero_iff.mp hx.2
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' f))

private lemma exists_ne_zero_ne_one_isSquare_eval_of_three_le_card [DecidableEq F] {f : F[X]}
    (hcard3 : 3 ≤ (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 1)).card) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 ∧ f.eval a ≠ 0 ∧ IsSquare (f.eval a) := by
  set S_pos := Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 1)
  have h01 := ((Finset.card_insert_le (0 : F) {1}).trans (by simp)).trans_lt hcard3
  have ⟨a, haS, ha01⟩ : ∃ a ∈ S_pos, a ∉ ({0, 1} : Finset F) := by
    by_contra! hsub; exact h01.not_ge (Finset.card_le_card hsub)
  rw [Finset.mem_filter] at haS
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha01
  obtain ⟨ha_eval, ha_sq⟩ := (quadraticChar_eq_one_iff_ne_zero_and_isSquare (f.eval a)).mp haS.2
  exact ⟨a, ha01.1, ha01.2, ha_eval, ha_sq⟩

/-- Quantitative Stepanov lower bound on the number of nonzero square values of a monic
non-square polynomial $f \in F[X]$ of degree $d$ over a finite field $F$ with
$\mathrm{char}(F) \ne 2$ and $4 d^3 + 10 d^2 + 12 d + 4 \le |F|$:
$(d + 1) |F| \le 4 (d + 1) \cdot |\{x \in F : \chi_F(f(x)) = 1\}| + 4 d^2 + d + 1$. -/
theorem four_mul_card_filter_quadraticChar_eq_one_ge [DecidableEq F]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    (hlarge :
      4 * f.natDegree ^ 3 + 10 * f.natDegree ^ 2 + 12 * f.natDegree + 4 ≤ Fintype.card F) :
    (f.natDegree + 1) * Fintype.card F ≤
      4 * (f.natDegree + 1) *
          (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = 1)).card +
        4 * f.natDegree ^ 2 + f.natDegree + 1 := by
  have hodd : Odd (Fintype.card F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
  obtain ⟨E, hQE⟩ := hodd
  set Q := Fintype.card F with hQ_def
  set d := f.natDegree with hd_def
  have hE_eq : (Q - 1) / 2 = E := by omega
  have hE_ge : 2 * d ^ 3 + 5 * d ^ 2 + 6 * d + 2 ≤ E := by omega
  set K := E + 1 - d
  have hKd : K + d = E + 1 := Nat.sub_add_cancel (by nlinarith only [hE_ge])
  have hdim : (2 * d + 2) * ((2 * d + 2) * d + K + (d + 2)) < 2 * (d + 2) * K := by nlinarith
  have hKdeg : 2 * (K - 1) + d < Q := by omega
  have hneg_le := stepanov_card_mul_le_of_forall_quadraticChar_eq hchar hf_monic hf_sq
    (L := d + 2) (K := K) (M := 2 * d + 2) (by omega) (by nlinarith only [hE_ge, hKd])
    (by rw [← hQ_def, hE_eq]; nlinarith only [hE_ge]) hdim hKdeg (ε := -1) (by decide)
  have hpart := add_card_filter_quadraticChar_eval_eq_card f
  have hzero_le := card_filter_quadraticChar_eval_eq_zero_le_natDegree hf_monic.ne_zero
  have hsub1 : d + 2 - 1 = d + 1 := by omega
  rw [← hQ_def, ← hd_def, hE_eq, hsub1] at hneg_le; rw [← hQ_def] at hpart
  rw [← hd_def] at hzero_le
  nlinarith only [hQE, hKd, hneg_le, hpart, hzero_le]

/-- Over any finite field $F$ with $\mathrm{char}(F) \ne 2$, for every monic non-square
polynomial $f \in F[X]$ of degree $d$ satisfying $4 d^3 + 10 d^2 + 12 d + 4 \le |F|$, there
exists $a \in F \setminus \{0, 1\}$ such that $f(a)$ is a nonzero square in $F$. -/
theorem exists_ne_zero_ne_one_isSquare_eval_of_cubic_le_card (hchar : ringChar F ≠ 2)
    {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    (hlarge :
      4 * f.natDegree ^ 3 + 10 * f.natDegree ^ 2 + 12 * f.natDegree + 4 ≤ Fintype.card F) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 ∧ f.eval a ≠ 0 ∧ IsSquare (f.eval a) := by
  classical
  have hd : 1 ≤ f.natDegree := by
    by_contra hlt; exact hf_sq (eq_one_of_monic_natDegree_zero hf_monic (by omega) ▸ .one)
  have hge := four_mul_card_filter_quadraticChar_eq_one_ge hchar hf_monic hf_sq hlarge
  refine exists_ne_zero_ne_one_isSquare_eval_of_three_le_card ?_
  by_contra! hlt3
  nlinarith only [hd, hlarge, hge, hlt3]

private lemma eq_X_pow_card_sub_X_of_monic_of_natDegree_eq {P : F[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = Fintype.card F) (hall : ∀ x : F, P.eval x = 0) :
    P = X ^ Fintype.card F - X := by
  classical
  by_contra hne
  set D : F[X] := P - (X ^ Fintype.card F - X)
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hXdeg : (X ^ Fintype.card F - X : F[X]).natDegree = Fintype.card F :=
    natDegree_X_pow_sub_X hq
  have hDdeg : D.natDegree < Fintype.card F := by
    refine (natDegree_lt_iff_degree_lt hD0).mpr ?_
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have hcP : P.coeff (Fintype.card F) = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      have hcX : (X ^ Fintype.card F - X : F[X]).coeff (Fintype.card F) = 1 := by
        have hX1 : (X : F[X]).coeff (Fintype.card F) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by simpa using hq)
        rw [coeff_sub, coeff_X_pow_self, hX1, sub_zero]
      rw [hcP, hcX, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hgt),
        coeff_eq_zero_of_natDegree_lt (by rw [hXdeg]; exact hgt), sub_self]
  have huniv : (Finset.univ : Finset F) ⊆ D.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, mem_roots hD0, IsRoot.def, eval_sub, hall x, eval_sub,
      eval_pow, eval_X, FiniteField.pow_card, sub_self, sub_zero]
  have hle : Fintype.card F ≤ D.natDegree :=
    calc Fintype.card F = (Finset.univ : Finset F).card := Finset.card_univ.symm
      _ ≤ D.roots.toFinset.card := Finset.card_le_card huniv
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := card_roots' D
  exact hDdeg.not_ge hle

/-- Let $h \in F[X]$ be a monic separable splitting polynomial of degree $|F| - 2$ over a finite
field $F$. For any two distinct non-roots $a \ne b$ of $h$ in $F$,
$(X - a)(X - b) h(X) = X^{|F|} - X$. -/
theorem X_sub_C_mul_X_sub_C_mul_eq_X_pow_card_sub_X {h : F[X]} (hm : h.Monic)
    (hsp : h.Splits) (hsep : h.Separable) (hdeg : h.natDegree + 2 = Fintype.card F)
    {a b : F} (hab : a ≠ b) (ha : h.eval a ≠ 0) (hb : h.eval b ≠ 0) :
    (X - C a) * (X - C b) * h = X ^ Fintype.card F - X := by
  classical
  have ha_not : a ∉ h.roots.toFinset := by
    rwa [Multiset.mem_toFinset, mem_roots hm.ne_zero, IsRoot.def]
  have hb_not : b ∉ h.roots.toFinset := by
    rwa [Multiset.mem_toFinset, mem_roots hm.ne_zero, IsRoot.def]
  have hrcard : h.roots.toFinset.card = h.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hsp.natDegree_eq_card_roots]
  let U : Finset F := insert a (insert b h.roots.toFinset)
  have hU_card : U.card = Fintype.card F := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hb_not, hrcard]
    · omega
    · simp [hab, ha_not]
  have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hU_card
  have hPmon : ((X - C a) * (X - C b) * h).Monic := ((monic_X_sub_C a).mul (monic_X_sub_C b)).mul hm
  have hPdeg : ((X - C a) * (X - C b) * h).natDegree = Fintype.card F := by
    rw [((monic_X_sub_C a).mul (monic_X_sub_C b)).natDegree_mul hm,
      (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b), natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  refine eq_X_pow_card_sub_X_of_monic_of_natDegree_eq hPmon hPdeg fun x ↦ ?_
  have hxU : x ∈ U := hU_univ ▸ Finset.mem_univ x
  simp only [U, Finset.mem_insert, Multiset.mem_toFinset, mem_roots hm.ne_zero, IsRoot.def] at hxU
  rcases hxU with rfl | rfl | hx <;> simp_all

/-- Let $h \in F[X]$ be a monic separable splitting polynomial of degree $|F| - 2$ over a finite
field $F$. For any two distinct non-roots $a \ne b$ of $h$ in $F$, $(a - b) h(a) = -1$. -/
theorem sub_mul_eval_eq_neg_one_of_natDegree_eq_card_sub_two {h : F[X]} (hm : h.Monic)
    (hsp : h.Splits) (hsep : h.Separable) (hdeg : h.natDegree + 2 = Fintype.card F)
    {a b : F} (hab : a ≠ b) (ha : h.eval a ≠ 0) (hb : h.eval b ≠ 0) :
    (a - b) * h.eval a = -1 := by
  have hId := X_sub_C_mul_X_sub_C_mul_eq_X_pow_card_sub_X hm hsp hsep hdeg hab ha hb
  have hderiv := congrArg (fun P : F[X] ↦ (derivative P).eval a) hId
  rw [derivative_mul, derivative_mul, derivative_X_sub_C, derivative_X_sub_C, one_mul, mul_one,
    derivative_sub, derivative_X_pow, derivative_X] at hderiv
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_one,
    sub_self, add_zero, zero_mul, Nat.cast_card_eq_zero F, zero_sub] at hderiv
  exact hderiv

/-- Let $h \in F[X]$ be a monic separable splitting polynomial of degree $|F| - 2$ over a finite
field $F$. For any two distinct non-roots $a \ne b$ of $h$ in $F$, $h(a) = -h(b)$. -/
theorem eval_eq_neg_eval_of_natDegree_eq_card_sub_two {h : F[X]} (hm : h.Monic)
    (hsp : h.Splits) (hsep : h.Separable) (hdeg : h.natDegree + 2 = Fintype.card F)
    {a b : F} (hab : a ≠ b) (ha : h.eval a ≠ 0) (hb : h.eval b ≠ 0) :
    h.eval a = -h.eval b := by
  have h1 := sub_mul_eval_eq_neg_one_of_natDegree_eq_card_sub_two hm hsp hsep hdeg hab ha hb
  have h2 := sub_mul_eval_eq_neg_one_of_natDegree_eq_card_sub_two hm hsp hsep hdeg hab.symm hb ha
  have hsum : (a - b) * (h.eval a + h.eval b) = 0 := by
    calc (a - b) * (h.eval a + h.eval b)
        = (a - b) * h.eval a - (b - a) * h.eval b := by ring
      _ = -1 - (-1) := by rw [h1, h2]
      _ = 0 := by ring
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hab))

/-- Over any finite field $F$ with $|F| \equiv 3 \pmod{4}$, no monic separable splitting
polynomial $h \in F[X]$ of degree $|F| - 2$ takes nonzero square values at two distinct points of
$F$. -/
theorem not_exists_ne_isSquare_eval_of_natDegree_eq_card_sub_two
    (hq4 : Fintype.card F % 4 = 3) {h : F[X]} (hm : h.Monic) (hsp : h.Splits)
    (hsep : h.Separable) (hdeg : h.natDegree + 2 = Fintype.card F) :
    ¬ ∃ a b : F, a ≠ b ∧ h.eval a ≠ 0 ∧ h.eval b ≠ 0 ∧
      IsSquare (h.eval a) ∧ IsSquare (h.eval b) := by
  rintro ⟨a, b, hab, ha0, hb0, ⟨u, hu⟩, ⟨v, hv⟩⟩
  have hneg := eval_eq_neg_eval_of_natDegree_eq_card_sub_two hm hsp hsep hdeg hab ha0 hb0
  have hsq_neg1 : IsSquare (-1 : F) := ⟨u * v⁻¹, by
    have hmul : (u * v⁻¹) * (u * v⁻¹) = (u * u) * (v * v)⁻¹ := by ring
    rw [hmul, ← hu, ← hv, hneg, neg_mul, mul_inv_cancel₀ hb0]⟩
  exact FiniteField.isSquare_neg_one_iff.mp hsq_neg1 hq4

/-- Concrete non-vacuity witnesses: `X` over `ZMod 31` (`4 + 10 + 12 + 4 = 30 ≤ 31`) satisfies all
hypotheses of `exists_ne_zero_ne_one_isSquare_eval_of_cubic_le_card`, while `X - C (-1)` over
`ZMod 3` (`1 + 2 = 3`, `3 % 4 = 3`) satisfies all hypotheses of
`not_exists_ne_isSquare_eval_of_natDegree_eq_card_sub_two`. -/
example :
    (∃ a : ZMod 31, a ≠ 0 ∧ a ≠ 1 ∧ (X : (ZMod 31)[X]).eval a ≠ 0 ∧
      IsSquare ((X : (ZMod 31)[X]).eval a)) ∧
    ¬ ∃ a b : ZMod 3, a ≠ b ∧ (X - C (-1) : (ZMod 3)[X]).eval a ≠ 0 ∧
      (X - C (-1) : (ZMod 3)[X]).eval b ≠ 0 ∧
      IsSquare ((X - C (-1) : (ZMod 3)[X]).eval a) ∧
      IsSquare ((X - C (-1) : (ZMod 3)[X]).eval b) := by
  refine ⟨?_, ?_⟩
  · have : Fact (Nat.Prime 31) := ⟨by decide⟩
    exact exists_ne_zero_ne_one_isSquare_eval_of_cubic_le_card
      (by rw [ZMod.ringChar_zmod_n]; decide) monic_X
      (not_isSquare_of_odd_natDegree (by rw [natDegree_X]; exact odd_one))
      (by rw [natDegree_X, ZMod.card]; decide)
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact not_exists_ne_isSquare_eval_of_natDegree_eq_card_sub_two
      (by rw [ZMod.card]) (monic_X_sub_C (-1)) (Splits.X_sub_C (-1))
      separable_X_sub_C (by rw [natDegree_X_sub_C, ZMod.card])

end SquareValueAndObstruction

end Polynomial
