module

public import PaperLib.Algebra.Polynomial.ReciprocalSeries
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Polynomial Multisection and Reciprocal Duality

This module develops the arithmetic-progression $m$-multisection `Polynomial.multisect` and
signed $m$-multisection `Polynomial.signedMultisect` of univariate polynomials over arbitrary
semirings and rings, together with reconstruction, uniqueness (in general and specialized to
$m = 3$ and $m = 5$), and fixed-degree reciprocity duality under `Polynomial.IsReciprocalAt`.

## Main declarations

* `Polynomial.multisect`: arithmetic-progression $m$-multisection extracting coefficients in
  degrees congruent to $r \pmod m$ for $0 < m$ and $r < m$, with `multisect_def`,
  `coeff_multisect`, `multisect_zero_left`, `multisect_of_le`, `multisect_zero_right`,
  `multisect_C`, `multisect_add`, `multisect_smul`, `multisect_sum`, `multisect_map`,
  `multisectLinearMap`, `natDegree_multisect_le`, `natDegree_multisect_le_of_le`, and
  `natDegree_multisect_zero_le_of_le`.
* `Polynomial.sum_X_pow_mul_comp_multisect`, `Polynomial.sum_X_pow_mul_expand_multisect`,
  `Polynomial.multisect_eq_of_eq_sum`, `Polynomial.multisect_eq_of_eq_sum_expand`:
  existence and uniqueness of $m$-multisection decompositions via `Polynomial.comp` and
  `Polynomial.expand`.
* `Polynomial.signedMultisect`: signed $m$-multisection negating residue classes $r \ge 1$, with
  `signedMultisect_def`, `signedMultisect_zero`, `signedMultisect_of_pos`,
  `coeff_signedMultisect`, `signedMultisect_zero_left`, `signedMultisect_of_le`,
  `signedMultisect_zero_right`, `signedMultisect_add`, `signedMultisect_neg`,
  `signedMultisect_sub`, `signedMultisect_map`, `comp_X_pow_sub_sum_signedMultisect`, and
  `signedMultisect_eq_of_eq_sub`.
* `Polynomial.eq_multisect_three_of_eq`, `Polynomial.eq_signedMultisect_three_of_eq`,
  `Polynomial.eq_multisect_five_of_eq`, `Polynomial.eq_signedMultisect_five_of_eq`:
  explicit $m = 3$ and $m = 5$ uniqueness specializations.
* `Polynomial.IsReciprocalAt.multisect_zero`, `Polynomial.IsReciprocalAt.natDegree_multisect_le`,
  `Polynomial.IsReciprocalAt.coeff_multisect_eq`, `Polynomial.IsReciprocalAt.reflect_multisect`,
  `Polynomial.IsReciprocalAt.pow_mul_eval_unit_inv_multisect`,
  `Polynomial.IsReciprocalAt.pow_mul_eval_inv_multisect`,
  `Polynomial.IsReciprocalAt.toLaurent_multisect_zero_eq`,
  `Polynomial.IsReciprocalAt.toLaurent_multisect_eq`:
  preservation of fixed-degree reciprocity on the $0$-th multisection and reflection, evaluation,
  and Laurent duality between complementary residue classes $r$ and $m - r$.
* Concrete positive and negative witnesses over `ℤ[X]` for trisection duality and non-reciprocal
  failure of reflection duality.

## References

* Alexander Berkovich, Aritram Dhar, *New Borwein-type conjectures*, arXiv:2407.13788 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section MultisectSemiring

variable {R : Type*} [Semiring R]

/-- The `(m, r)`-multisection of `p : R[X]`, extracting the polynomial whose `j`-th coefficient
is `p.coeff (m * j + r)` when `0 < m` and `r < m`, and `0` otherwise. -/
noncomputable def multisect (m r : ℕ) (p : R[X]) : R[X] :=
  if 0 < m ∧ r < m then
    ∑ j ∈ Finset.range (p.natDegree / m + 1), monomial j (p.coeff (m * j + r))
  else 0

/-- Definitional unfolding of `Polynomial.multisect`. -/
theorem multisect_def (m r : ℕ) (p : R[X]) :
    p.multisect m r =
      if 0 < m ∧ r < m then
        ∑ j ∈ Finset.range (p.natDegree / m + 1), monomial j (p.coeff (m * j + r))
      else 0 := by rfl

/-- Coefficient formula for `Polynomial.multisect`. -/
@[simp, grind =]
theorem coeff_multisect (m r j : ℕ) (p : R[X]) :
    (p.multisect m r).coeff j = if 0 < m ∧ r < m then p.coeff (m * j + r) else 0 := by
  rw [multisect_def]
  split_ifs with h
  · rw [finsetSum_coeff]
    simp_rw [coeff_monomial_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · rw [Finset.mem_range, not_lt] at hmem
      have hdiv := Nat.div_add_mod p.natDegree m
      have hmod := Nat.mod_lt p.natDegree h.1
      have hmul : m * (p.natDegree / m + 1) ≤ m * j := Nat.mul_le_mul_left m hmem
      have hlt : p.natDegree < m * j + r := by
        rw [← hdiv, mul_add, mul_one] at *
        omega
      exact (coeff_eq_zero_of_natDegree_lt hlt).symm
  · rw [coeff_zero]

/-- Multisection with step `m = 0` vanishes identically. -/
@[grind =]
theorem multisect_zero_left (r : ℕ) (p : R[X]) : p.multisect 0 r = 0 := by
  rw [multisect_def, ite_eq_right (by omega)]

/-- Multisection vanishes whenever the residue index `r` satisfies `m ≤ r`. -/
@[simp, grind =]
theorem multisect_of_le {m r : ℕ} (h : m ≤ r) (p : R[X]) : p.multisect m r = 0 := by
  rw [multisect_def, ite_eq_right (by omega)]

/-- Every multisection of the zero polynomial is zero. -/
@[simp, grind =]
theorem multisect_zero_right (m r : ℕ) : (0 : R[X]).multisect m r = 0 := by
  ext j; simp

/-- Multisection of a constant polynomial `C a`. -/
@[simp, grind =]
theorem multisect_C (m r : ℕ) (a : R) :
    (C a).multisect m r = if 0 < m ∧ r = 0 then C a else 0 := by
  ext j
  rw [coeff_multisect]
  split_ifs with h1 h2 h2
  · simp only [coeff_C]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [h2.2]
    · simp [hj, Nat.mul_ne_zero h1.1.ne' hj, h2.2]
  · rw [coeff_zero, coeff_C, ite_eq_right]
    intro h0
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact h2 ⟨h1.1, rfl⟩
    · omega
  · rw [coeff_C, ite_eq_right]
    intro hj
    exact h1 ⟨h2.1, by omega⟩
  · simp

/-- Multisection distributes over addition. -/
@[simp, grind =]
theorem multisect_add (m r : ℕ) (p q : R[X]) :
    (p + q).multisect m r = p.multisect m r + q.multisect m r := by
  ext j
  simp only [coeff_multisect, coeff_add]
  split_ifs <;> simp

/-- Multisection commutes with any zero-preserving scalar action. -/
@[simp, grind =]
theorem multisect_smul {S : Type*} [SMulZeroClass S R] (m r : ℕ) (s : S) (p : R[X]) :
    (s • p).multisect m r = s • p.multisect m r := by
  ext j
  simp only [coeff_multisect, AddMonoidAlgebra.coeff_smul_apply]
  split_ifs <;> simp

/-- Multisection commutes with finite sums. -/
theorem multisect_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (m r : ℕ) :
    (∑ i ∈ s, f i).multisect m r = ∑ i ∈ s, (f i).multisect m r := by
  ext j
  simp only [finsetSum_coeff, coeff_multisect]
  split_ifs with h
  · rfl
  · simp

/-- Multisection commutes with polynomial coefficient mapping along any semiring homomorphism. -/
theorem multisect_map {S : Type*} [Semiring S] (φ : R →+* S) (m r : ℕ) (p : R[X]) :
    (p.map φ).multisect m r = (p.multisect m r).map φ := by
  ext j
  simp only [coeff_multisect, coeff_map]
  split_ifs <;> simp

/-- The `R`-linear endomorphism `R[X] →ₗ[R] R[X]` given by `(m, r)`-multisection. -/
noncomputable def multisectLinearMap (m r : ℕ) : R[X] →ₗ[R] R[X] where
  toFun := multisect m r
  map_add' := multisect_add m r
  map_smul' := multisect_smul m r

/-- Definitional unfolding of `Polynomial.multisectLinearMap`. -/
theorem multisectLinearMap_def (m r : ℕ) :
    (multisectLinearMap m r : R[X] →ₗ[R] R[X]) =
      { toFun := multisect m r
        map_add' := multisect_add m r
        map_smul' := multisect_smul m r } := by rfl

/-- Applying `Polynomial.multisectLinearMap m r` to `p` returns `p.multisect m r`. -/
@[simp, grind =]
theorem multisectLinearMap_apply (m r : ℕ) (p : R[X]) :
    multisectLinearMap m r p = p.multisect m r := by rfl

/-- General degree bound: `(p.multisect m r).natDegree ≤ p.natDegree / m`. -/
theorem natDegree_multisect_le (m r : ℕ) (p : R[X]) :
    (p.multisect m r).natDegree ≤ p.natDegree / m := by
  by_cases h : 0 < m ∧ r < m
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_multisect, ite_eq_left h]
    apply coeff_eq_zero_of_natDegree_lt
    have hdiv := Nat.div_add_mod p.natDegree m
    have hmod := Nat.mod_lt p.natDegree h.1
    have hmul : m * (p.natDegree / m + 1) ≤ m * j := Nat.mul_le_mul_left m hj
    rw [← hdiv, mul_add, mul_one] at *
    omega
  · rw [multisect_def, ite_eq_right h, natDegree_zero]
    exact Nat.zero_le _

/-- Refined degree bound for positive residues: if `p.natDegree ≤ m * D`, `0 < m`, `0 < D`, and
`1 ≤ r < m`, then `(p.multisect m r).natDegree ≤ D - 1`. -/
theorem natDegree_multisect_le_of_le {m D r : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ m * D) (hm : 0 < m) (hD : 0 < D) (hr1 : 1 ≤ r) (hrm : r < m) :
    (p.multisect m r).natDegree ≤ D - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_multisect, ite_eq_left ⟨hm, hrm⟩]
  apply coeff_eq_zero_of_natDegree_lt
  have hDj : D ≤ j := by rw [← Nat.sub_add_cancel hD]; exact hj
  have hmul : m * D ≤ m * j := Nat.mul_le_mul_left m hDj
  omega

/-- Refined degree bound for the zero residue: if `p.natDegree ≤ m * D` and `0 < m`, then
`(p.multisect m 0).natDegree ≤ D`. -/
theorem natDegree_multisect_zero_le_of_le {m D : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ m * D) (hm : 0 < m) :
    (p.multisect m 0).natDegree ≤ D :=
  (natDegree_multisect_le m 0 p).trans <| by
    rw [← Nat.mul_div_right D hm]
    exact Nat.div_le_div_right hp

private lemma coeff_comp_X_pow {m : ℕ} (hm : 0 < m) (q : R[X]) (k : ℕ) :
    (q.comp (X ^ m)).coeff k = if m ∣ k then q.coeff (k / m) else 0 := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_comp, coeff_add, hf, hg, coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, coeff_monomial_apply,
      coeff_monomial_apply]
    by_cases hdvd : m ∣ k
    · rw [ite_eq_left hdvd]
      have hkm : m * (k / m) = k := Nat.mul_div_cancel' hdvd
      have heq : k = m * n ↔ k / m = n :=
        ⟨fun h ↦ Nat.mul_left_cancel hm (hkm.trans h), fun h ↦ h ▸ hkm.symm⟩
      simp [heq]
    · rw [ite_eq_right hdvd, ite_eq_right]
      intro h
      exact absurd ⟨n, h⟩ hdvd

/-- Multisection of a shifted power `X ^ s * q.comp (X ^ m)` for `s < m` and `r < m`. -/
theorem multisect_X_pow_mul_comp_X_pow {m s r : ℕ} (hm : 0 < m) (hs : s < m) (hr : r < m)
    (q : R[X]) :
    (X ^ s * q.comp (X ^ m)).multisect m r = if s = r then q else 0 := by
  ext j
  rw [coeff_multisect, ite_eq_left ⟨hm, hr⟩, coeff_X_pow_mul']
  by_cases hsr : s = r
  · subst hsr
    rw [ite_eq_left rfl, ite_eq_left (Nat.le_add_left _ _), add_tsub_cancel_right,
      coeff_comp_X_pow hm, ite_eq_left (dvd_mul_right m j), Nat.mul_div_cancel_left j hm]
  · rw [ite_eq_right hsr, coeff_zero]
    split_ifs with hle
    · rw [coeff_comp_X_pow hm, ite_eq_right]
      intro ⟨t, ht⟩
      have hmod := congr_arg (· % m) (show m * j + r = m * t + s by omega)
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hmod
      exact hsr hmod.symm
    · rfl

/-- Multisection of `q.comp (X ^ m)` for `r < m`. -/
theorem multisect_comp_X_pow {m r : ℕ} (hm : 0 < m) (hr : r < m) (q : R[X]) :
    (q.comp (X ^ m)).multisect m r = if r = 0 then q else 0 := by
  simpa [eq_comm] using multisect_X_pow_mul_comp_X_pow hm hm hr q

/-- Complete `m`-multisection identity over any semiring `R`: for `0 < m`,
`∑ r ∈ Finset.range m, X ^ r * (p.multisect m r).comp (X ^ m) = p`. -/
theorem sum_X_pow_mul_comp_multisect {m : ℕ} (hm : 0 < m) (p : R[X]) :
    ∑ r ∈ Finset.range m, X ^ r * (p.multisect m r).comp (X ^ m) = p := by
  ext k
  rw [finsetSum_coeff, Finset.sum_eq_single (k % m)]
  · rw [coeff_X_pow_mul', ite_eq_left (Nat.mod_le k m), coeff_comp_X_pow hm]
    have hdiv := Nat.div_add_mod k m
    have hdvd : m ∣ k - k % m := ⟨k / m, by omega⟩
    rw [ite_eq_left hdvd, coeff_multisect, ite_eq_left ⟨hm, Nat.mod_lt k hm⟩]
    have hq : (k - k % m) / m = k / m := by
      rw [show k - k % m = m * (k / m) by omega, Nat.mul_div_cancel_left _ hm]
    rw [hq, hdiv]
  · intro r hr hne
    rw [Finset.mem_range] at hr
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_comp_X_pow hm]
      split_ifs with hdvd
      · exfalso
        rcases hdvd with ⟨q, hq⟩
        have hmod := congr_arg (· % m) (show k = m * q + r by omega)
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hmod
        exact hne hmod.symm
      · rfl
    · rfl
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt k hm)) hnot

/-- Uniqueness of `m`-multisection decompositions over any semiring `R`. -/
theorem multisect_eq_of_eq_sum {m : ℕ} (hm : 0 < m) {p : R[X]} {f : ℕ → R[X]}
    (hp : p = ∑ r ∈ Finset.range m, X ^ r * (f r).comp (X ^ m)) :
    ∀ r < m, f r = p.multisect m r := by
  intro r hr
  rw [hp, multisect_sum]
  symm
  rw [Finset.sum_eq_single r]
  · rw [multisect_X_pow_mul_comp_X_pow hm hr hr, ite_eq_left rfl]
  · intro s hs hne
    rw [Finset.mem_range] at hs
    rw [multisect_X_pow_mul_comp_X_pow hm hs hr, ite_eq_right hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hr) hnot

/-- Explicit uniqueness of polynomial trisection (`m = 3`) over any semiring `R`. -/
theorem eq_multisect_three_of_eq {p A B C : R[X]}
    (hp : p = A.comp (X ^ 3) + X * B.comp (X ^ 3) + X ^ 2 * C.comp (X ^ 3)) :
    A = p.multisect 3 0 ∧ B = p.multisect 3 1 ∧ C = p.multisect 3 2 := by
  let f : ℕ → R[X]
    | 0 => A
    | 1 => B
    | 2 => C
    | _ => 0
  have hsum : p = ∑ r ∈ Finset.range 3, X ^ r * (f r).comp (X ^ 3) := by
    rw [hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [f]
  have huniq := multisect_eq_of_eq_sum (by decide : 0 < 3) hsum
  exact ⟨huniq 0 (by decide), huniq 1 (by decide), huniq 2 (by decide)⟩

/-- Explicit uniqueness of polynomial `5`-multisection (`m = 5`) over any semiring `R`. -/
theorem eq_multisect_five_of_eq {p A B C D E : R[X]}
    (hp : p = A.comp (X ^ 5) + X * B.comp (X ^ 5) + X ^ 2 * C.comp (X ^ 5) +
      X ^ 3 * D.comp (X ^ 5) + X ^ 4 * E.comp (X ^ 5)) :
    A = p.multisect 5 0 ∧ B = p.multisect 5 1 ∧ C = p.multisect 5 2 ∧
      D = p.multisect 5 3 ∧ E = p.multisect 5 4 := by
  let f : ℕ → R[X]
    | 0 => A
    | 1 => B
    | 2 => C
    | 3 => D
    | 4 => E
    | _ => 0
  have hsum : p = ∑ r ∈ Finset.range 5, X ^ r * (f r).comp (X ^ 5) := by
    rw [hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [f]
  have huniq := multisect_eq_of_eq_sum (by decide : 0 < 5) hsum
  exact ⟨huniq 0 (by decide), huniq 1 (by decide), huniq 2 (by decide),
    huniq 3 (by decide), huniq 4 (by decide)⟩

end MultisectSemiring

section MultisectCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Complete `m`-multisection identity in terms of `Polynomial.expand` over a commutative semiring
`R`. -/
theorem sum_X_pow_mul_expand_multisect {m : ℕ} (hm : 0 < m) (p : R[X]) :
    ∑ r ∈ Finset.range m, X ^ r * expand R m (p.multisect m r) = p := by
  simp_rw [expand_eq_comp_X_pow]
  exact sum_X_pow_mul_comp_multisect hm p

/-- Uniqueness of `m`-multisection decompositions in terms of `Polynomial.expand` over a
commutative semiring `R`. -/
theorem multisect_eq_of_eq_sum_expand {m : ℕ} (hm : 0 < m) {p : R[X]} {f : ℕ → R[X]}
    (hp : p = ∑ r ∈ Finset.range m, X ^ r * expand R m (f r)) :
    ∀ r < m, f r = p.multisect m r := by
  simp_rw [expand_eq_comp_X_pow] at hp
  exact multisect_eq_of_eq_sum hm hp

end MultisectCommSemiring

section SignedMultisectRing

variable {R : Type*} [Ring R]

/-- Negation commutes with `Polynomial.multisect`. -/
@[simp, grind =]
theorem multisect_neg (m r : ℕ) (p : R[X]) : (-p).multisect m r = -(p.multisect m r) :=
  (multisectLinearMap m r).map_neg p

/-- Subtraction commutes with `Polynomial.multisect`. -/
@[simp, grind =]
theorem multisect_sub (m r : ℕ) (p q : R[X]) :
    (p - q).multisect m r = p.multisect m r - q.multisect m r :=
  (multisectLinearMap m r).map_sub p q

/-- The signed `(m, r)`-multisection of `p : R[X]` over a ring `R`: `p.multisect m 0` for `r = 0`,
and `-(p.multisect m r)` for `r ≥ 1`. -/
noncomputable def signedMultisect (m r : ℕ) (p : R[X]) : R[X] :=
  if r = 0 then p.multisect m 0 else -(p.multisect m r)

/-- Definitional unfolding of `Polynomial.signedMultisect`. -/
theorem signedMultisect_def (m r : ℕ) (p : R[X]) :
    p.signedMultisect m r = if r = 0 then p.multisect m 0 else -(p.multisect m r) := by rfl

/-- At residue `r = 0`, `signedMultisect m 0` coincides with `multisect m 0`. -/
@[simp, grind =]
theorem signedMultisect_zero (m : ℕ) (p : R[X]) :
    p.signedMultisect m 0 = p.multisect m 0 := by
  rw [signedMultisect_def]
  exact ite_eq_left rfl

/-- At positive residue `0 < r`, `signedMultisect m r` is `-(p.multisect m r)`. -/
theorem signedMultisect_of_pos (m : ℕ) {r : ℕ} (hr : 0 < r) (p : R[X]) :
    p.signedMultisect m r = -(p.multisect m r) := by
  rw [signedMultisect_def]
  exact ite_eq_right hr.ne'

/-- Coefficient formula for `Polynomial.signedMultisect`. -/
@[simp, grind =]
theorem coeff_signedMultisect (m r j : ℕ) (p : R[X]) :
    (p.signedMultisect m r).coeff j =
      if 0 < m ∧ r < m then
        if r = 0 then p.coeff (m * j) else -p.coeff (m * j + r)
      else 0 := by
  by_cases hmr : 0 < m ∧ r < m
  · rw [ite_eq_left hmr, signedMultisect_def]
    by_cases hr : r = 0
    · subst hr; simp [hmr.1]
    · simp [hr, hmr]
  · rw [ite_eq_right hmr, signedMultisect_def]
    split_ifs with hr
    · subst hr
      rw [coeff_multisect, ite_eq_right (fun h ↦ hmr ⟨h.1, h.1⟩)]
    · rw [coeff_neg, coeff_multisect, ite_eq_right hmr, neg_zero]

/-- Signed multisection with step `m = 0` vanishes identically. -/
@[grind =]
theorem signedMultisect_zero_left (r : ℕ) (p : R[X]) : p.signedMultisect 0 r = 0 := by
  rw [signedMultisect_def]
  split_ifs <;> simp

/-- Signed multisection vanishes whenever `m ≤ r`. -/
@[simp, grind =]
theorem signedMultisect_of_le {m r : ℕ} (h : m ≤ r) (p : R[X]) : p.signedMultisect m r = 0 := by
  rw [signedMultisect_def]
  split_ifs with hr
  · subst hr; rw [multisect_of_le h]
  · rw [multisect_of_le h, neg_zero]

/-- Signed multisection of the zero polynomial is zero. -/
@[simp, grind =]
theorem signedMultisect_zero_right (m r : ℕ) : (0 : R[X]).signedMultisect m r = 0 := by
  rw [signedMultisect_def]
  split_ifs <;> simp

/-- Signed multisection distributes over addition. -/
@[simp, grind =]
theorem signedMultisect_add (m r : ℕ) (p q : R[X]) :
    (p + q).signedMultisect m r = p.signedMultisect m r + q.signedMultisect m r := by
  rw [signedMultisect_def, signedMultisect_def, signedMultisect_def]
  split_ifs
  · exact multisect_add m 0 p q
  · rw [multisect_add, neg_add]

/-- Signed multisection commutes with negation. -/
@[simp, grind =]
theorem signedMultisect_neg (m r : ℕ) (p : R[X]) :
    (-p).signedMultisect m r = -(p.signedMultisect m r) := by
  rw [signedMultisect_def, signedMultisect_def]
  split_ifs <;> simp

/-- Signed multisection distributes over subtraction. -/
@[simp, grind =]
theorem signedMultisect_sub (m r : ℕ) (p q : R[X]) :
    (p - q).signedMultisect m r = p.signedMultisect m r - q.signedMultisect m r := by
  rw [sub_eq_add_neg, signedMultisect_add, signedMultisect_neg, ← sub_eq_add_neg]

/-- Signed multisection commutes with polynomial coefficient mapping along any ring homomorphism. -/
theorem signedMultisect_map {S : Type*} [Ring S] (φ : R →+* S) (m r : ℕ) (p : R[X]) :
    (p.map φ).signedMultisect m r = (p.signedMultisect m r).map φ := by
  rw [signedMultisect_def, signedMultisect_def]
  split_ifs
  · exact multisect_map φ m 0 p
  · rw [multisect_map, Polynomial.map_neg]

/-- Signed `m`-multisection reconstruction identity over any ring `R`: for `0 < m`,
`(p.signedMultisect m 0).comp (X ^ m) -
  ∑ r ∈ Finset.Ico 1 m, X ^ r * (p.signedMultisect m r).comp (X ^ m) = p`. -/
theorem comp_X_pow_sub_sum_signedMultisect {m : ℕ} (hm : 0 < m) (p : R[X]) :
    (p.signedMultisect m 0).comp (X ^ m) -
      ∑ r ∈ Finset.Ico 1 m, X ^ r * (p.signedMultisect m r).comp (X ^ m) = p := by
  have hsum : ∑ r ∈ Finset.Ico 1 m, X ^ r * (p.signedMultisect m r).comp (X ^ m) =
      -∑ r ∈ Finset.Ico 1 m, X ^ r * (p.multisect m r).comp (X ^ m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [signedMultisect_of_pos m (Finset.mem_Ico.mp hr).1 p, neg_comp, mul_neg]
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [signedMultisect_zero, hsum, sub_neg_eq_add]
  calc (p.multisect m 0).comp (X ^ m) +
        ∑ r ∈ Finset.Ico 1 m, X ^ r * (p.multisect m r).comp (X ^ m)
      = X ^ 0 * (p.multisect m 0).comp (X ^ m) +
          ∑ r ∈ Finset.Ico 1 m, X ^ r * (p.multisect m r).comp (X ^ m) := by
        rw [pow_zero, one_mul]
    _ = ∑ r ∈ Finset.range m, X ^ r * (p.multisect m r).comp (X ^ m) := by
        rw [hrange, Finset.sum_insert (by simp)]
    _ = p := sum_X_pow_mul_comp_multisect hm p

/-- Uniqueness of signed `m`-multisection decompositions over any ring `R`. -/
theorem signedMultisect_eq_of_eq_sub {m : ℕ} (hm : 0 < m) {p : R[X]} {f : ℕ → R[X]}
    (hp : p = (f 0).comp (X ^ m) -
      ∑ r ∈ Finset.Ico 1 m, X ^ r * (f r).comp (X ^ m)) :
    ∀ r < m, f r = p.signedMultisect m r := by
  let g : ℕ → R[X] := fun r ↦ if r = 0 then f 0 else -(f r)
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum : p = ∑ r ∈ Finset.range m, X ^ r * (g r).comp (X ^ m) := by
    rw [hrange, Finset.sum_insert (by simp), pow_zero, one_mul]
    dsimp only [g]
    rw [ite_eq_left rfl]
    have hneg : ∑ r ∈ Finset.Ico 1 m, X ^ r * (g r).comp (X ^ m) =
        -∑ r ∈ Finset.Ico 1 m, X ^ r * (f r).comp (X ^ m) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by have := (Finset.mem_Ico.mp hr).1; omega
      simp [g, hr0, neg_comp, mul_neg]
    rw [hneg, ← sub_eq_add_neg, ← hp]
  have huniq := multisect_eq_of_eq_sum hm hsum
  intro r hr
  have hg := huniq r hr
  by_cases hr0 : r = 0
  · subst hr0
    simpa [g] using hg
  · simp only [g, hr0, ↓reduceIte] at hg
    rw [signedMultisect_of_pos m (Nat.pos_of_ne_zero hr0)]
    exact neg_eq_iff_eq_neg.mp hg

/-- Explicit uniqueness of signed polynomial trisection (`m = 3`) over any ring `R`. -/
theorem eq_signedMultisect_three_of_eq {p A B C : R[X]}
    (hp : p = A.comp (X ^ 3) - X * B.comp (X ^ 3) - X ^ 2 * C.comp (X ^ 3)) :
    A = p.signedMultisect 3 0 ∧ B = p.signedMultisect 3 1 ∧ C = p.signedMultisect 3 2 := by
  let f : ℕ → R[X]
    | 0 => A
    | 1 => B
    | 2 => C
    | _ => 0
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  have hsub : p = (f 0).comp (X ^ 3) -
      ∑ r ∈ Finset.Ico 1 3, X ^ r * (f r).comp (X ^ 3) := by
    rw [hp, hico, Finset.sum_pair (by decide)]
    simp [f, sub_add_eq_sub_sub]
  have huniq := signedMultisect_eq_of_eq_sub (by decide : 0 < 3) hsub
  exact ⟨huniq 0 (by decide), huniq 1 (by decide), huniq 2 (by decide)⟩

/-- Explicit uniqueness of signed polynomial `5`-multisection (`m = 5`) over any ring `R`. -/
theorem eq_signedMultisect_five_of_eq {p A B C D E : R[X]}
    (hp : p = A.comp (X ^ 5) - X * B.comp (X ^ 5) - X ^ 2 * C.comp (X ^ 5) -
      X ^ 3 * D.comp (X ^ 5) - X ^ 4 * E.comp (X ^ 5)) :
    A = p.signedMultisect 5 0 ∧ B = p.signedMultisect 5 1 ∧ C = p.signedMultisect 5 2 ∧
      D = p.signedMultisect 5 3 ∧ E = p.signedMultisect 5 4 := by
  let f : ℕ → R[X]
    | 0 => A
    | 1 => B
    | 2 => C
    | 3 => D
    | 4 => E
    | _ => 0
  have hico : Finset.Ico 1 5 = insert 4 (insert 3 (insert 2 {1})) := by decide
  have hsub : p = (f 0).comp (X ^ 5) -
      ∑ r ∈ Finset.Ico 1 5, X ^ r * (f r).comp (X ^ 5) := by
    rw [hp, hico, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [f]
    simp only [pow_one]
    abel
  have huniq := signedMultisect_eq_of_eq_sub (by decide : 0 < 5) hsub
  exact ⟨huniq 0 (by decide), huniq 1 (by decide), huniq 2 (by decide),
    huniq 3 (by decide), huniq 4 (by decide)⟩

end SignedMultisectRing

section ReciprocitySemiring

variable {R : Type*} [Semiring R]

/-- The `0`-th `m`-multisection of a polynomial reciprocal at formal degree `m * D` is reciprocal
at formal degree `D`. -/
theorem IsReciprocalAt.multisect_zero {m D : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) :
    (p.multisect m 0).IsReciprocalAt D := by
  refine ⟨natDegree_multisect_zero_le_of_le hp.natDegree_le hm, fun j hj ↦ ?_⟩
  rw [coeff_multisect, ite_eq_left ⟨hm, hm⟩, coeff_multisect, ite_eq_left ⟨hm, hm⟩,
    add_zero, add_zero]
  rw [hp.coeff_sub (Nat.mul_le_mul_left m hj), Nat.mul_sub_left_distrib]

/-- For `1 ≤ r < m` and `0 < D`, every non-zero residue `m`-multisection of a polynomial
reciprocal at formal degree `m * D` has natural degree at most `D - 1`. -/
theorem IsReciprocalAt.natDegree_multisect_le {m D r : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) (hD : 0 < D) (hr1 : 1 ≤ r) (hrm : r < m) :
    (p.multisect m r).natDegree ≤ D - 1 :=
  natDegree_multisect_le_of_le hp.natDegree_le hm hD hr1 hrm

/-- Coefficient duality under `m`-multisection: if `p.IsReciprocalAt (m * D)`, `0 < m`, `0 < D`,
`1 ≤ r < m`, and `j ≤ D - 1`, then
`(p.multisect m r).coeff j = (p.multisect m (m - r)).coeff (D - 1 - j)`. -/
theorem IsReciprocalAt.coeff_multisect_eq {m D r j : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) (hD : 0 < D) (hr1 : 1 ≤ r) (hrm : r < m)
    (hj : j ≤ D - 1) :
    (p.multisect m r).coeff j = (p.multisect m (m - r)).coeff (D - 1 - j) := by
  have hr' : m - r < m := by omega
  rw [coeff_multisect, ite_eq_left ⟨hm, hrm⟩, coeff_multisect, ite_eq_left ⟨hm, hr'⟩]
  have hD_eq : D = (D - 1 - j) + j + 1 := by omega
  have hle : m * j + r ≤ m * D := by
    rw [hD_eq, mul_add, mul_add, mul_one]
    omega
  rw [hp.coeff_sub hle]
  congr 1
  conv_lhs => rw [hD_eq, mul_add, mul_add, mul_one]
  omega

/-- Reflection duality under `m`-multisection: if `p.IsReciprocalAt (m * D)`, `0 < m`, `0 < D`,
and `1 ≤ r < m`, then `(p.multisect m r).reflect (D - 1) = p.multisect m (m - r)`. -/
theorem IsReciprocalAt.reflect_multisect {m D r : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) (hD : 0 < D) (hr1 : 1 ≤ r) (hrm : r < m) :
    (p.multisect m r).reflect (D - 1) = p.multisect m (m - r) := by
  ext j
  by_cases hj : j ≤ D - 1
  · rw [coeff_reflect, revAt_le hj,
      hp.coeff_multisect_eq hm hD hr1 hrm (Nat.sub_le (D - 1) j),
      show D - 1 - (D - 1 - j) = j by omega]
  · have hlt : D - 1 < j := not_le.mp hj
    rw [coeff_reflect, revAt_eq_self_of_lt hlt,
      coeff_eq_zero_of_natDegree_lt ((hp.natDegree_multisect_le hm hD hr1 hrm).trans_lt hlt),
      coeff_eq_zero_of_natDegree_lt
        ((hp.natDegree_multisect_le hm hD (by omega : 1 ≤ m - r) (by omega : m - r < m)).trans_lt
          hlt)]

end ReciprocitySemiring

section ReciprocityCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Unit functional equation for complementary `m`-multisections of a reciprocal polynomial over
any commutative semiring `R`. -/
theorem IsReciprocalAt.pow_mul_eval_unit_inv_multisect {m D r : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) (hD : 0 < D) (hr1 : 1 ≤ r) (hrm : r < m)
    (u : Rˣ) :
    (u : R) ^ (D - 1) * (p.multisect m r).eval ((u⁻¹ : Rˣ) : R) =
      (p.multisect m (m - r)).eval (u : R) := by
  let : Invertible (u : R) := u.invertible
  have hr'1 : 1 ≤ m - r := by omega
  have hr'm : m - r < m := by omega
  have hdeg := hp.natDegree_multisect_le hm hD hr'1 hr'm
  have href := hp.reflect_multisect hm hD hr'1 hr'm
  rw [show m - (m - r) = r by omega] at href
  have h := eval₂_reflect_mul_pow' (p.multisect m (m - r)) (RingHom.id R) (u : R) hdeg
  rw [eval₂_id, eval₂_id, href] at h
  have hinv : (⅟(u : R) : R) = ((u⁻¹ : Rˣ) : R) := rfl
  rwa [hinv, mul_comm] at h

private lemma toLaurent_reflect {d : ℕ} {f : R[X]} (hf : f.natDegree ≤ d) :
    (f.reflect d).toLaurent =
      LaurentPolynomial.T (d : ℤ) * LaurentPolynomial.invert f.toLaurent := by
  refine induction_with_natDegree_le
    (fun q ↦ (q.reflect d).toLaurent =
      LaurentPolynomial.T (d : ℤ) * LaurentPolynomial.invert q.toLaurent)
    _ ?_ ?_ ?_ f hf
  · simp
  · intro n r _ hn
    rw [reflect_C_mul_X_pow, revAt_le hn,
      toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, map_mul,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add,
      Nat.cast_sub hn]
    congr 2
    ring
  · intro q₁ q₂ _ _ hq₁ hq₂
    simp [hq₁, hq₂, mul_add]

/-- Laurent polynomial reciprocity equation for the `0`-th `m`-multisection of a reciprocal
polynomial `p.IsReciprocalAt (m * D)`. -/
theorem IsReciprocalAt.toLaurent_multisect_zero_eq {m D : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) :
    (p.multisect m 0).toLaurent =
      LaurentPolynomial.T (D : ℤ) * LaurentPolynomial.invert (p.multisect m 0).toLaurent := by
  have hrec := hp.multisect_zero hm
  conv_lhs => rw [← hrec.reflect_eq]
  exact toLaurent_reflect hrec.natDegree_le

/-- Laurent polynomial duality equation for complementary `m`-multisections of a reciprocal
polynomial `p.IsReciprocalAt (m * D)`. -/
theorem IsReciprocalAt.toLaurent_multisect_eq {m D r : ℕ} {p : R[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) (hD : 0 < D) (hr1 : 1 ≤ r) (hrm : r < m) :
    (p.multisect m (m - r)).toLaurent =
      LaurentPolynomial.T ((D - 1 : ℕ) : ℤ) *
        LaurentPolynomial.invert (p.multisect m r).toLaurent := by
  rw [← hp.reflect_multisect hm hD hr1 hrm]
  exact toLaurent_reflect (hp.natDegree_multisect_le hm hD hr1 hrm)

end ReciprocityCommSemiring

section ReciprocitySemifield

variable {K : Type*} [Semifield K]

/-- Evaluation functional equation for complementary `m`-multisections of a reciprocal polynomial
at any nonzero point `x : K` over a semifield `K`. -/
theorem IsReciprocalAt.pow_mul_eval_inv_multisect {m D r : ℕ} {p : K[X]}
    (hp : p.IsReciprocalAt (m * D)) (hm : 0 < m) (hD : 0 < D) (hr1 : 1 ≤ r) (hrm : r < m)
    {x : K} (hx : x ≠ 0) :
    x ^ (D - 1) * (p.multisect m r).eval x⁻¹ = (p.multisect m (m - r)).eval x := by
  simpa using hp.pow_mul_eval_unit_inv_multisect hm hD hr1 hrm (Units.mk0 x hx)

end ReciprocitySemifield

section Witnesses

/-- Positive witness: `(1 - X) * (1 - X ^ 2) : ℤ[X]` is reciprocal at formal degree `3 * 1`. -/
theorem isReciprocalAt_one_sub_X_mul_one_sub_X_sq :
    ((1 - X) * (1 - X ^ 2) : ℤ[X]).IsReciprocalAt (3 * 1) := by
  have hexp : (1 - X) * (1 - X ^ 2 : ℤ[X]) = 1 - X - X ^ 2 + X ^ 3 := by ring
  rw [hexp, mul_one]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> omega
  · rcases k with _ | _ | _ | _ | k <;> first | omega | simp [coeff_one, coeff_X]

/-- Concrete trisection and duality witness for `(1 - X) * (1 - X ^ 2) : ℤ[X]`. -/
theorem multisect_three_one_sub_X_mul_one_sub_X_sq :
    let p : ℤ[X] := (1 - X) * (1 - X ^ 2)
    p.multisect 3 0 = 1 + X ∧ p.multisect 3 1 = -1 ∧ p.multisect 3 2 = -1 ∧
      (p.multisect 3 0).IsReciprocalAt 1 ∧ (p.multisect 3 1).reflect (1 - 1) = p.multisect 3 2 := by
  have hexp : (1 - X) * (1 - X ^ 2 : ℤ[X]) = 1 - X - X ^ 2 + X ^ 3 := by ring
  have h0 : ((1 - X) * (1 - X ^ 2) : ℤ[X]).multisect 3 0 = 1 + X := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide), hexp]
    simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  have h1 : ((1 - X) * (1 - X ^ 2) : ℤ[X]).multisect 3 1 = -1 := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide), hexp]
    simp only [coeff_add, coeff_sub, coeff_neg, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  have h2 : ((1 - X) * (1 - X ^ 2) : ℤ[X]).multisect 3 2 = -1 := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide), hexp]
    simp only [coeff_add, coeff_sub, coeff_neg, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  have hrec := isReciprocalAt_one_sub_X_mul_one_sub_X_sq
  exact ⟨h0, h1, h2, hrec.multisect_zero (by decide),
    hrec.reflect_multisect (by decide) (by decide) (by decide) (by decide)⟩

/-- Concrete signed trisection witness for `(1 - X) * (1 - X ^ 2) : ℤ[X]`. -/
theorem signedMultisect_three_one_sub_X_mul_one_sub_X_sq :
    let p : ℤ[X] := (1 - X) * (1 - X ^ 2)
    p.signedMultisect 3 0 = 1 + X ∧ p.signedMultisect 3 1 = 1 ∧ p.signedMultisect 3 2 = 1 := by
  obtain ⟨h0, h1, h2, _⟩ := multisect_three_one_sub_X_mul_one_sub_X_sq
  refine ⟨by simp [h0], ?_, ?_⟩
  · rw [signedMultisect_of_pos 3 (by decide), h1, neg_neg]
  · rw [signedMultisect_of_pos 3 (by decide), h2, neg_neg]

/-- Positive asymmetric-component witness: `(1 - X) * (1 - X ^ 5) : ℤ[X]` is reciprocal at
formal degree `3 * 2`. -/
theorem isReciprocalAt_one_sub_X_mul_one_sub_X_pow_five :
    ((1 - X) * (1 - X ^ 5) : ℤ[X]).IsReciprocalAt (3 * 2) := by
  have hexp : (1 - X) * (1 - X ^ 5 : ℤ[X]) = 1 - X - X ^ 5 + X ^ 6 := by ring
  rw [hexp]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> omega
  · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | simp [coeff_one, coeff_X]

/-- Concrete degree-`6` trisection witness where complementary components `r = 1` and `r = 2` are
distinct (`-1 ≠ -X`) and swap under `reflect 1`. -/
theorem multisect_three_one_sub_X_mul_one_sub_X_pow_five :
    let p : ℤ[X] := (1 - X) * (1 - X ^ 5)
    p.multisect 3 0 = 1 + X ^ 2 ∧ p.multisect 3 1 = -1 ∧ p.multisect 3 2 = -X ∧
      p.multisect 3 1 ≠ p.multisect 3 2 ∧ (p.multisect 3 1).reflect (2 - 1) = p.multisect 3 2 := by
  have hexp : (1 - X) * (1 - X ^ 5 : ℤ[X]) = 1 - X - X ^ 5 + X ^ 6 := by ring
  have h0 : ((1 - X) * (1 - X ^ 5) : ℤ[X]).multisect 3 0 = 1 + X ^ 2 := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide), hexp]
    simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  have h1 : ((1 - X) * (1 - X ^ 5) : ℤ[X]).multisect 3 1 = -1 := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide), hexp]
    simp only [coeff_add, coeff_sub, coeff_neg, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  have h2 : ((1 - X) * (1 - X ^ 5) : ℤ[X]).multisect 3 2 = -X := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide), hexp]
    simp only [coeff_add, coeff_sub, coeff_neg, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  have hne : ((1 - X) * (1 - X ^ 5) : ℤ[X]).multisect 3 1 ≠
      ((1 - X) * (1 - X ^ 5) : ℤ[X]).multisect 3 2 := by
    rw [h1, h2]
    intro h
    have hc := congr_arg (·.coeff 0) h
    simp at hc
  have hrec := isReciprocalAt_one_sub_X_mul_one_sub_X_pow_five
  exact ⟨h0, h1, h2, hne,
    hrec.reflect_multisect (by decide) (by decide) (by decide) (by decide)⟩

/-- Negative witness: `1 + X ^ 2 + X ^ 3 : ℤ[X]` is not reciprocal at formal degree `3`. -/
theorem not_isReciprocalAt_one_add_X_sq_add_X_cube :
    ¬ (1 + X ^ 2 + X ^ 3 : ℤ[X]).IsReciprocalAt 3 := fun h ↦ by
  have hc := h.coeff_sub (k := 1) (by decide)
  simp [coeff_one] at hc

/-- Sharpness witness for `IsReciprocalAt.reflect_multisect`: `1 + X ^ 2 + X ^ 3 : ℤ[X]` has
reciprocal `0`-th trisection `1 + X` at degree `1`, yet its `1`-st and `2`-nd trisections fail
reflection duality because the polynomial itself is not reciprocal at degree `3`. -/
theorem reflect_multisect_three_ne_of_not_isReciprocal :
    ((1 + X ^ 2 + X ^ 3 : ℤ[X]).multisect 3 0).IsReciprocalAt 1 ∧
      ((1 + X ^ 2 + X ^ 3 : ℤ[X]).multisect 3 1).reflect (1 - 1) ≠
        (1 + X ^ 2 + X ^ 3 : ℤ[X]).multisect 3 2 := by
  have h0 : (1 + X ^ 2 + X ^ 3 : ℤ[X]).multisect 3 0 = 1 + X := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide)]
    simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  have h1 : (1 + X ^ 2 + X ^ 3 : ℤ[X]).multisect 3 1 = 0 := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide)]
    simp only [coeff_add, coeff_one, coeff_X_pow, coeff_zero]
    split_ifs <;> norm_num <;> omega
  have h2 : (1 + X ^ 2 + X ^ 3 : ℤ[X]).multisect 3 2 = 1 := by
    ext j
    rw [coeff_multisect, ite_eq_left (by decide)]
    simp only [coeff_add, coeff_one, coeff_X_pow]
    split_ifs <;> norm_num <;> omega
  refine ⟨?_, ?_⟩
  · rw [h0, add_comm]
    exact isReciprocalAt_X_add_one
  · rw [h1, h2, reflect_zero]
    exact zero_ne_one

end Witnesses

end Polynomial
