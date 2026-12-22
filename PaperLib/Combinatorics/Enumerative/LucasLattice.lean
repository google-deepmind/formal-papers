module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The Crown Poset and Lucas Distributive Lattice

This module develops the $2n$-crown poset $P_n$, its distributive lattice of order ideals
$\mathcal{J}(P_n)$ (the Lucas lattice), its Whitney numbers $c_{n,k}$, its rank polynomial
$C_n(X) = \sum_{k=0}^{2n} c_{n,k} X^k$, and the Munarini–Zagaglia Salvi transfer-matrix and
Chebyshev representations:

- `CrownPoset`, `crownPosetLE`, `LucasLattice`, `lucasIdealFinset`, `lucasWhitneyNumber`,
  `lucasRankPoly`: definitions, cardinality bounds, and summation over lower sets.
- `lucasTransferMatrix`, `lucasTransferMatrix_sq`,
  `trace_lucasTransferMatrix_pow_eq_eval_lucasRankPoly`, `lucasRankPoly_one`,
  `lucasRankPoly_add_two`, `eval_lucasRankPoly_eq_chebyshevT`: $2 \times 2$ transfer-matrix
  trace identity $C_n(q) = \mathrm{tr}(M(q)^n)$, three-term polynomial recurrence, and Chebyshev
  evaluation $C_n(q) = 2 q^n T_n\bigl(\frac{1 + q + q^2}{2q}\bigr)$.
- `lucasWhitneyNumber_zero_right`, `lucasWhitneyNumber_one_right`,
  `lucasWhitneyNumber_add_two_add_two`, `lucasWhitneyNumber_symm`: initial evaluations,
  four-term recurrence $c_{n+2,k+2} + c_{n,k} = c_{n+1,k+2} + c_{n+1,k+1} + c_{n+1,k}$, and
  order-duality rank symmetry $c_{n, 2n - k} = c_{n, k}$.

## Main declarations

- `CrownPoset`, `crownPosetLE`, `LucasLattice`, `lucasIdealFinset`, `mem_lucasIdealFinset`,
  `card_lucasIdealFinset_le`: the $2n$-crown poset and its distributive lattice of lower sets.
- `lucasWhitneyNumber`, `lucasWhitneyNumber_def`, `lucasWhitneyNumber_zero_left`,
  `lucasWhitneyNumber_of_ne_zero`, `lucasWhitneyNumber_of_gt`, `lucasRankPoly`,
  `lucasRankPoly_def`, `coeff_lucasRankPoly`, `lucasRankPoly_zero`, `lucasRankPoly_one`,
  `lucasRankPoly_eq_sum_lowerSet`: Lucas Whitney numbers and rank polynomial.
- `lucasTransferMatrix`, `lucasTransferMatrix_apply`, `lucasTransferMatrix_sq`,
  `trace_lucasTransferMatrix_pow_eq_eval_lucasRankPoly`, `lucasRankPoly_add_two`,
  `eval_lucasRankPoly_eq_chebyshevT`: transfer-matrix trace theorem, three-term recurrence, and
  Chebyshev representation.
- `lucasWhitneyNumber_zero_right`, `lucasWhitneyNumber_one_right`,
  `lucasWhitneyNumber_add_two_add_two`, `lucasWhitneyNumber_symm`: initial values, four-term
  recurrence, and rank symmetry.

## References

* Mark E. AlSukaiti, Nafaa Chbili, *Alexander and Jones Polynomials of weaving 3-braid links and
  Whitney rank polynomials of Lucas lattice*, arXiv:2303.11398 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Finset Polynomial

section CrownAndLucas

/-- The $2n$-crown poset $P_n$ on $\mathrm{Fin}\, n \oplus \mathrm{Fin}\, n$, with minimal elements
$\mathrm{inl}\, i$ and maximal elements $\mathrm{inr}\, j$. -/
def CrownPoset (n : ℕ) : Type := Fin n ⊕ Fin n

/-- The partial-order relation on `CrownPoset n`: $\mathrm{inl}\, i \le \mathrm{inr}\, j$ iff
$j = i$ or $j \equiv i + 1 \pmod n$. -/
def crownPosetLE {n : ℕ} : CrownPoset n → CrownPoset n → Prop
  | Sum.inl i, Sum.inl j => i = j
  | Sum.inr i, Sum.inr j => i = j
  | Sum.inl i, Sum.inr j => j = i ∨ (j : ℕ) = ((i : ℕ) + 1) % n
  | Sum.inr _, Sum.inl _ => False

instance instDecidableRelCrownPosetLE (n : ℕ) : DecidableRel (crownPosetLE (n := n))
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable (_ = _))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable (_ = _))
  | Sum.inl _, Sum.inr _ => inferInstanceAs (Decidable (_ ∨ _))
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Decidable False)

instance instPartialOrderCrownPoset (n : ℕ) : PartialOrder (CrownPoset n) where
  le := crownPosetLE
  le_refl x := by cases x <;> simp [crownPosetLE]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [crownPosetLE]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all [crownPosetLE] <;> rfl

instance instFintypeCrownPoset (n : ℕ) : Fintype (CrownPoset n) :=
  inferInstanceAs (Fintype (Fin n ⊕ Fin n))

instance instDecidableEqCrownPoset (n : ℕ) : DecidableEq (CrownPoset n) :=
  inferInstanceAs (DecidableEq (Fin n ⊕ Fin n))

/-- The **Lucas distributive lattice** $\mathcal{J}(P_n)$ of lower sets (order ideals) of the
$2n$-crown poset. -/
abbrev LucasLattice (n : ℕ) : Type := LowerSet (CrownPoset n)

/-- The finite set of elements belonging to an order ideal `I : LucasLattice n`. -/
noncomputable def lucasIdealFinset {n : ℕ} (I : LucasLattice n) : Finset (CrownPoset n) := by
  classical
  exact Finset.univ.filter (fun x ↦ x ∈ I.carrier)

@[simp]
lemma mem_lucasIdealFinset {n : ℕ} (I : LucasLattice n) (x : CrownPoset n) :
    x ∈ lucasIdealFinset I ↔ x ∈ I.carrier := by
  classical
  simp [lucasIdealFinset]

noncomputable instance instFintypeLucasLattice (n : ℕ) : Fintype (LucasLattice n) := by
  classical
  exact Fintype.ofEquiv {s : Finset (CrownPoset n) // IsLowerSet (s : Set (CrownPoset n))}
    { toFun := fun s ↦ ⟨(s.val : Set (CrownPoset n)), s.property⟩
      invFun := fun I ↦ ⟨lucasIdealFinset I, fun {x y} hxy hx ↦ by
        rw [Finset.mem_coe, mem_lucasIdealFinset] at hx ⊢
        exact I.lower' hxy hx⟩
      left_inv := fun s ↦ by
        ext x
        simp [lucasIdealFinset]
      right_inv := fun I ↦ by
        cases I with | mk carrier lower' =>
        rw [LowerSet.mk.injEq]
        exact Set.ext fun x ↦ by simp [lucasIdealFinset] }

/-- The $k$-th Whitney number $c_{n,k}$ of the Lucas lattice ($c_{0,0} = 2$, $c_{0,k} = 0$ for
$k > 0$, and $c_{n,k} = |\{I \in \mathcal{J}(P_n) : |I| = k\}|$ for $n \ge 1$). -/
noncomputable def lucasWhitneyNumber (n k : ℕ) : ℕ :=
  if n = 0 then (if k = 0 then 2 else 0)
  else #{I : LucasLattice n | #(lucasIdealFinset I) = k}

/-- Definitional equation for `lucasWhitneyNumber`. -/
lemma lucasWhitneyNumber_def (n k : ℕ) :
    lucasWhitneyNumber n k =
      if n = 0 then (if k = 0 then 2 else 0)
      else #{I : LucasLattice n | #(lucasIdealFinset I) = k} :=
  rfl

/-- At $n = 0$, $c_{0,0} = 2$ and $c_{0,k} = 0$ for $k > 0$. -/
@[simp]
lemma lucasWhitneyNumber_zero_left (k : ℕ) :
    lucasWhitneyNumber 0 k = if k = 0 then 2 else 0 := by
  simp [lucasWhitneyNumber_def]

/-- For every $n \ge 1$, $c_{n,k}$ counts order ideals of `CrownPoset n` of cardinality $k$. -/
lemma lucasWhitneyNumber_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    lucasWhitneyNumber n k = #{I : LucasLattice n | #(lucasIdealFinset I) = k} := by
  simp [lucasWhitneyNumber_def, hn]

/-- Every element of `LucasLattice n` has cardinality at most $2n$. -/
lemma card_lucasIdealFinset_le {n : ℕ} (I : LucasLattice n) :
    #(lucasIdealFinset I) ≤ 2 * n := by
  calc #(lucasIdealFinset I) ≤ Fintype.card (CrownPoset n) := Finset.card_le_univ _
    _ = 2 * n := by
      have hc : Fintype.card (CrownPoset n) = Fintype.card (Fin n ⊕ Fin n) := rfl
      rw [hc, Fintype.card_sum, Fintype.card_fin]
      omega

/-- For $k > 2n$, the Whitney number $c_{n,k}$ vanishes. -/
lemma lucasWhitneyNumber_of_gt {n k : ℕ} (hk : 2 * n < k) :
    lucasWhitneyNumber n k = 0 := by
  by_cases hn : n = 0
  · subst hn; simp [show k ≠ 0 by omega]
  · rw [lucasWhitneyNumber_of_ne_zero hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro I _
    have hle := card_lucasIdealFinset_le I
    omega

/-- The rank polynomial $C_n(X) = \sum_{k=0}^{2n} c_{n,k} X^k \in R[X]$ of the Lucas lattice. -/
noncomputable def lucasRankPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : R[X]) * X ^ k

/-- Definitional equation for `lucasRankPoly`. -/
lemma lucasRankPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    lucasRankPoly R n =
      ∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : R[X]) * X ^ k :=
  rfl

/-- The $k$-th coefficient of `lucasRankPoly R n` is `(lucasWhitneyNumber n k : R)`. -/
@[simp]
theorem coeff_lucasRankPoly (R : Type*) [CommRing R] (n k : ℕ) :
    (lucasRankPoly R n).coeff k = (lucasWhitneyNumber n k : R) := by
  rw [lucasRankPoly_def]
  change (Polynomial.lcoeff R k)
    (∑ j ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n j : R[X]) * X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hk : k < 2 * n + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  · have hgt : 2 * n < k := by omega
    rw [lucasWhitneyNumber_of_gt hgt, Nat.cast_zero, Finset.sum_eq_zero]
    intro j hj
    have hj_lt : j < 2 * n + 1 := Finset.mem_range.mp hj
    simp [show k ≠ j by omega]

/-- At $n = 0$, the Lucas rank polynomial is $C_0(X) = 2$. -/
@[simp]
theorem lucasRankPoly_zero (R : Type*) [CommRing R] : lucasRankPoly R 0 = 2 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp

/-- For $n \ge 1$, `lucasRankPoly R n` is the sum of $X^{|I|}$ over all $I \in \mathcal{J}(P_n)$. -/
theorem lucasRankPoly_eq_sum_lowerSet (R : Type*) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    lucasRankPoly R n = ∑ I : LucasLattice n, (X : R[X]) ^ #(lucasIdealFinset I) := by
  classical
  rw [lucasRankPoly_def]
  have hpart :
      (∑ I : LucasLattice n, (X : R[X]) ^ #(lucasIdealFinset I)) =
        ∑ k ∈ Finset.range (2 * n + 1),
          ∑ I ∈ Finset.univ.filter (fun I : LucasLattice n ↦ #(lucasIdealFinset I) = k),
            (X : R[X]) ^ #(lucasIdealFinset I) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext I
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and]
      exact ⟨fun _ ↦ ⟨#(lucasIdealFinset I), Nat.lt_succ_of_le (card_lucasIdealFinset_le I), rfl⟩,
        fun _ ↦ trivial⟩
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro I hIi hIj
      simp only [Finset.mem_filter] at hIi hIj
      exact hij (hIi.2.symm.trans hIj.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lucasWhitneyNumber_of_ne_zero hn]
  have hconst :
      (∑ I ∈ Finset.univ.filter (fun I : LucasLattice n ↦ #(lucasIdealFinset I) = k),
        (X : R[X]) ^ #(lucasIdealFinset I)) =
      ∑ _I ∈ Finset.univ.filter (fun I : LucasLattice n ↦ #(lucasIdealFinset I) = k),
        (X : R[X]) ^ k := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(Finset.mem_filter.mp hI).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-! ### Transfer Matrix and Chebyshev Identity -/

/-- The $2 \times 2$ transfer matrix $M(q) = \begin{bmatrix} 1 & q \\ 1 & q(1 + q) \end{bmatrix}$
indexed by $\mathrm{Bool}$ that generates the Lucas rank polynomials. -/
def lucasTransferMatrix {R : Type*} [CommRing R] (q : R) : Matrix Bool Bool R :=
  fun b₁ b₂ ↦
    match b₁, b₂ with
    | false, false => 1
    | false, true => q
    | true, false => 1
    | true, true => q * (1 + q)

/-- Entries of `lucasTransferMatrix`. -/
@[simp]
lemma lucasTransferMatrix_apply {R : Type*} [CommRing R] (q : R) (b₁ b₂ : Bool) :
    lucasTransferMatrix q b₁ b₂ =
      if b₂ then (if b₁ then q * (1 + q) else q) else 1 := by
  cases b₁ <;> cases b₂ <;> rfl

/-- Cayley–Hamilton identity for the $2 \times 2$ Lucas transfer matrix:
$M(q)^2 = (1 + q + q^2) M(q) - q^2 I_2$. -/
theorem lucasTransferMatrix_sq {R : Type*} [CommRing R] (q : R) :
    lucasTransferMatrix q ^ 2 =
      (1 + q + q ^ 2) • lucasTransferMatrix q - (q ^ 2) • (1 : Matrix Bool Bool R) := by
  ext b₁ b₂
  rw [sq, Matrix.mul_apply, Fintype.sum_bool]
  cases b₁ <;> cases b₂ <;> simp <;> ring

private def cyclicPred (n : ℕ) (j : Fin n) : Fin n :=
  ⟨((j : ℕ) + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos j).ne')⟩

private def cyclicSucc (n : ℕ) (t : Fin n) : Fin n :=
  ⟨((t : ℕ) + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos t).ne')⟩

private lemma cyclicPred_cyclicSucc {n : ℕ} (t : Fin n) :
    cyclicPred n (cyclicSucc n t) = t := by
  have hn : 0 < n := Fin.pos t
  have ht_lt : (t : ℕ) < n := t.isLt
  ext
  simp only [cyclicPred, cyclicSucc]
  rcases eq_or_ne n 1 with rfl | hn1
  · omega
  · by_cases ht : (t : ℕ) = n - 1
    · rw [ht]
      have h1 : (n - 1 + 1) % n = 0 := by
        rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [h1, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    · have h1 : ((t : ℕ) + 1) % n = (t : ℕ) + 1 :=
        Nat.mod_eq_of_lt (show (t : ℕ) + 1 < n by omega)
      rw [h1, show (t : ℕ) + 1 + n - 1 = (t : ℕ) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]

private lemma cyclicSucc_cyclicPred {n : ℕ} (j : Fin n) :
    cyclicSucc n (cyclicPred n j) = j := by
  have hn : 0 < n := Fin.pos j
  have hj_lt : (j : ℕ) < n := j.isLt
  ext
  simp only [cyclicPred, cyclicSucc]
  rcases eq_or_ne n 1 with rfl | hn1
  · omega
  · by_cases hj0 : (j : ℕ) = 0
    · rw [hj0, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hmod : ((j : ℕ) + n - 1) % n = (j : ℕ) - 1 := by
        rw [show (j : ℕ) + n - 1 = ((j : ℕ) - 1) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (show (j : ℕ) - 1 < n by omega)
      rw [hmod, show (j : ℕ) - 1 + 1 = (j : ℕ) by omega, Nat.mod_eq_of_lt hj_lt]

private def cyclicSuccEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := cyclicSucc n
  invFun := cyclicPred n
  left_inv := cyclicPred_cyclicSucc
  right_inv := cyclicSucc_cyclicPred

private lemma cyclicSucc_val {m : ℕ} (i : Fin (m + 1)) :
    (cyclicSucc (m + 1) i : ℕ) = if (i : ℕ) = m then 0 else (i : ℕ) + 1 := by
  dsimp only [cyclicSucc]
  by_cases him : (i : ℕ) = m
  · rw [him, ite_eq_left rfl]
    exact Nat.mod_self (m + 1)
  · rw [ite_eq_right him]
    exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicPred_eq_iff {n : ℕ} (i j : Fin n) :
    cyclicPred n j = i ↔ (j : ℕ) = ((i : ℕ) + 1) % n := by
  have hn : 0 < n := Fin.pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show (cyclicPred (m + 1) j = i) ↔ j = cyclicSucc (m + 1) i from
    (cyclicSuccEquiv (m + 1)).symm_apply_eq]
  rw [Fin.ext_iff, cyclicSucc_val]
  have hi_le : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
  by_cases him : (i : ℕ) = m
  · rw [him, ite_eq_left rfl, Nat.mod_self]
  · rw [ite_eq_right him, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < m + 1 by omega)]

private noncomputable def lucasToPair (n : ℕ) (I : LucasLattice n) :
    Σ A : Finset (Fin n),
      {B : Finset (Fin n) //
        B ⊆ Finset.univ.filter (fun j : Fin n ↦ j ∈ A ∧ cyclicPred n j ∈ A)} := by
  classical
  exact
    ⟨Finset.univ.filter (fun i : Fin n ↦ (Sum.inl i : CrownPoset n) ∈ I.carrier),
     ⟨Finset.univ.filter (fun j : Fin n ↦ (Sum.inr j : CrownPoset n) ∈ I.carrier), by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨I.lower' (by simp [LE.le, crownPosetLE]) hj, I.lower' ?_ hj⟩
      simp only [LE.le, crownPosetLE]
      exact Or.inr ((cyclicPred_eq_iff (cyclicPred n j) j).mp rfl)⟩⟩

private def pairToLucas (n : ℕ)
    (p : Σ A : Finset (Fin n),
      {B : Finset (Fin n) //
        B ⊆ Finset.univ.filter (fun j : Fin n ↦ j ∈ A ∧ cyclicPred n j ∈ A)}) :
    LucasLattice n where
  carrier := {x : CrownPoset n | Sum.elim (· ∈ p.1) (· ∈ p.2.val) x}
  lower' := by
    intro x y hxy hx
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        have hi : i = i' := by
          have h' : i' = i := by simpa only [LE.le, crownPosetLE] using hxy
          exact h'.symm
        subst hi
        exact hx
      | inr j =>
        exact False.elim hxy
    | inr j =>
      cases y with
      | inl i =>
        have hj_mem := (Finset.mem_filter.mp (p.2.property hx)).2
        rcases hxy with rfl | hmod
        · exact hj_mem.1
        · have hpred : cyclicPred n j = i := (cyclicPred_eq_iff i j).mpr hmod
          rw [← hpred]
          exact hj_mem.2
      | inr j' =>
        have hj : j = j' := by
          have h' : j' = j := by simpa only [LE.le, crownPosetLE] using hxy
          exact h'.symm
        subst hj
        exact hx

private noncomputable def lowerSetEquivPairs (n : ℕ) :
    LucasLattice n ≃
      Σ A : Finset (Fin n),
        {B : Finset (Fin n) //
          B ⊆ Finset.univ.filter (fun j : Fin n ↦ j ∈ A ∧ cyclicPred n j ∈ A)} where
  toFun := lucasToPair n
  invFun := pairToLucas n
  left_inv I := by
    cases I with | mk carrier lower' =>
    rw [LowerSet.mk.injEq]
    refine Set.ext fun x ↦ ?_
    cases x with
    | inl i => simp [lucasToPair, pairToLucas]; rfl
    | inr j => simp [lucasToPair, pairToLucas]; rfl
  right_inv := fun ⟨A, B, hB⟩ ↦ by
    have h1 : (lucasToPair n (pairToLucas n ⟨A, B, hB⟩)).1 = A := by
      ext x
      dsimp only [lucasToPair, pairToLucas]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have h2 : (lucasToPair n (pairToLucas n ⟨A, B, hB⟩)).2.val = B := by
      ext x
      dsimp only [lucasToPair, pairToLucas]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    refine Sigma.ext h1 ?_
    exact (Subtype.heq_iff_coe_eq (fun B' ↦ by rw [h1])).mpr h2

private lemma card_lowerSetEquivPairs {n : ℕ} (I : LucasLattice n) :
    #(lucasIdealFinset I) = #(lowerSetEquivPairs n I).1 + #(lowerSetEquivPairs n I).2.val := by
  classical
  let isL : CrownPoset n → Prop := fun
    | Sum.inl _ => True
    | Sum.inr _ => False
  have hsplit :
      #(lucasIdealFinset I) =
        #((lucasIdealFinset I).filter isL) + #((lucasIdealFinset I).filter (fun x ↦ ¬ isL x)) :=
    (Finset.card_filter_add_card_filter_not (s := lucasIdealFinset I) (p := isL)).symm
  rw [hsplit]
  congr 1
  · refine Finset.card_bij
      (fun (x : CrownPoset n) _ ↦ match x with | Sum.inl i => i | Sum.inr j => j)
      (fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxI, hxL⟩
        rw [mem_lucasIdealFinset] at hxI
        cases x with
        | inl i =>
          simp only [lowerSetEquivPairs, lucasToPair, Equiv.coe_fn_mk, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact hxI
        | inr j => exact False.elim hxL)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have hx₁L := (Finset.mem_filter.mp hx₁).2
        have hx₂L := (Finset.mem_filter.mp hx₂).2
        cases x₁ <;> cases x₂ <;> simp_all [isL]; rfl)
      (fun i hi ↦ by
        simp only [lowerSetEquivPairs, lucasToPair, Equiv.coe_fn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi
        exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨(mem_lucasIdealFinset I _).mpr hi, trivial⟩, rfl⟩)
  · refine Finset.card_bij
      (fun (x : CrownPoset n) _ ↦ match x with | Sum.inl i => i | Sum.inr j => j)
      (fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxI, hxR⟩
        rw [mem_lucasIdealFinset] at hxI
        cases x with
        | inl i => exact absurd trivial hxR
        | inr j =>
          simp only [lowerSetEquivPairs, lucasToPair, Equiv.coe_fn_mk, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact hxI)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have hx₁R := (Finset.mem_filter.mp hx₁).2
        have hx₂R := (Finset.mem_filter.mp hx₂).2
        cases x₁ <;> cases x₂ <;> simp_all [isL]; rfl)
      (fun j hj ↦ by
        simp only [lowerSetEquivPairs, lucasToPair, Equiv.coe_fn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and] at hj
        exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨(mem_lucasIdealFinset I _).mpr hj, id⟩, rfl⟩)

private def prependBool {k : ℕ} (a : Bool) (w : Fin k → Bool) : Fin (k + 1) → Bool :=
  Fin.cons (α := fun _ ↦ Bool) a w

private def appendBool {k : ℕ} (w : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) w b

private lemma appendBool_eq_prependBool_cyclicSucc {k : ℕ} (a : Bool) (w : Fin k → Bool)
    (t : Fin (k + 1)) :
    appendBool w a t = prependBool a w (cyclicSucc (k + 1) t) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) t
  · have hsucc : cyclicSucc (k + 1) (Fin.last k) = 0 := by
      ext
      simp only [cyclicSucc, Fin.val_last, Fin.val_zero]
      exact Nat.mod_self (k + 1)
    rw [hsucc]
    simp [appendBool, prependBool]
  · have hsucc : cyclicSucc (k + 1) i.castSucc = i.succ := by
      ext
      simp only [cyclicSucc, Fin.val_castSucc, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsucc]
    simp [appendBool, prependBool]

private lemma matrix_pow_succ_apply {R : Type*} [CommRing R] (M : Matrix Bool Bool R) :
    ∀ (k : ℕ) (a b : Bool),
      (M ^ (k + 1)) a b =
        ∑ w : Fin k → Bool,
          ∏ t : Fin (k + 1), M (prependBool a w t) (appendBool w b t)
  | 0, a, b => by
    simp [pow_one, prependBool, appendBool, Fin.snoc_zero]
  | k + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_succ_apply M k a]
    have hmul_sum :
        (∑ c : Bool, (∑ w : Fin k → Bool,
            ∏ t : Fin (k + 1), M (prependBool a w t) (appendBool w c t)) * M c b) =
          ∑ p : Bool × (Fin k → Bool),
            (∏ t : Fin (k + 1), M (prependBool a p.2 t) (appendBool p.2 p.1 t)) * M p.1 b := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hmul_sum]
    refine Finset.sum_bij
      (fun (p : Bool × (Fin k → Bool)) _ ↦ appendBool p.2 p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ ?_)
      (fun w' _ ↦ ⟨(w' (Fin.last k), Fin.init w'), Finset.mem_univ _, by
        ext t
        refine Fin.lastCases ?_ (fun i ↦ by simp [appendBool, Fin.init]) t
        simp [appendBool]⟩)
      (fun p _ ↦ ?_)
    · refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simpa [appendBool] using congrFun h (Fin.last k)
      · simpa [appendBool] using congrFun h i.castSucc
    · conv_rhs => rw [Fin.prod_univ_castSucc]
      have hlast :
          M (prependBool a (appendBool p.2 p.1) (Fin.last (k + 1)))
            (appendBool (appendBool p.2 p.1) b (Fin.last (k + 1))) = M p.1 b := by
        simp [prependBool, appendBool]
      rw [hlast]
      congr 1
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have h1 : prependBool a (appendBool p.2 p.1) t.castSucc = prependBool a p.2 t := by
        refine Fin.cases ?_ (fun i ↦ ?_) t
        · simp [prependBool]
        · simp [prependBool, appendBool]
      have h2 : appendBool (appendBool p.2 p.1) b t.castSucc = appendBool p.2 p.1 t := by
        simp [appendBool]
      rw [h1, h2]

private lemma trace_matrix_pow_eq_sum_cycle {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (M : Matrix Bool Bool R) :
    Matrix.trace (M ^ m) =
      ∑ v : Fin m → Bool,
        ∏ j : Fin m, M (v (cyclicPred m j)) (v j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [matrix_pow_succ_apply M k]
  rw [← Fintype.sum_prod_type (f := fun p : Bool × (Fin k → Bool) ↦
    ∏ t : Fin (k + 1), M (prependBool p.1 p.2 t) (appendBool p.2 p.1 t))]
  refine Finset.sum_bij
    (fun (p : Bool × (Fin k → Bool)) _ ↦ prependBool p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ _ p₂ _ h ↦ ?_)
    (fun v _ ↦ ⟨(v 0, Fin.tail v), Finset.mem_univ _, by
      ext t
      refine Fin.cases ?_ (fun i ↦ by simp [prependBool, Fin.tail]) t
      simp [prependBool]⟩)
    (fun p _ ↦ ?_)
  · refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simpa [prependBool] using congrFun h 0
    · simpa [prependBool] using congrFun h i.succ
  · let v : Fin (k + 1) → Bool := prependBool p.1 p.2
    have hstep :
        (∏ t : Fin (k + 1), M (v t) (appendBool p.2 p.1 t)) =
          ∏ t : Fin (k + 1), M (v (cyclicPred (k + 1) (cyclicSucc (k + 1) t)))
            (v (cyclicSucc (k + 1) t)) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [appendBool_eq_prependBool_cyclicSucc, cyclicPred_cyclicSucc]
    rw [hstep]
    exact Fintype.prod_equiv (cyclicSuccEquiv (k + 1)) _
      (fun j ↦ M (v (cyclicPred (k + 1) j)) (v j)) (fun _ ↦ rfl)

private lemma sum_pow_card_powerset {α : Type*} {R : Type*} [CommRing R]
    (q : R) (S : Finset α) :
    ∑ B ∈ Finset.powerset S, q ^ #B = (1 + q) ^ #S := by
  classical
  rw [Finset.sum_powerset_apply_card, add_comm 1 q, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul, one_pow, mul_one, mul_comm]

/-- **Transfer-matrix trace identity for the Lucas rank polynomial**: for every commutative ring
$R$, every $q \in R$, and every $n \in \mathbb{N}$,
$$\mathrm{tr}\bigl(M(q)^n\bigr) = C_n(q).$$ -/
theorem trace_lucasTransferMatrix_pow_eq_eval_lucasRankPoly {R : Type*} [CommRing R] (q : R)
    (n : ℕ) :
    Matrix.trace (lucasTransferMatrix q ^ n) = (lucasRankPoly R n).eval q := by
  cases n with
  | zero =>
    simp [Matrix.trace_one]
  | succ m =>
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [lucasRankPoly_eq_sum_lowerSet R hm, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
      card_lowerSetEquivPairs]
    rw [Fintype.sum_equiv (lowerSetEquivPairs (m + 1)) _
      (fun p ↦ q ^ (#p.1 + #p.2.val)) (fun _ ↦ rfl)]
    rw [Fintype.sum_sigma]
    have hsum_A :
        (∑ A : Finset (Fin (m + 1)),
          ∑ B : {B : Finset (Fin (m + 1)) //
            B ⊆ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ∈ A ∧ cyclicPred (m + 1) j ∈ A)},
            q ^ (#A + #B.val)) =
          ∑ A : Finset (Fin (m + 1)),
            q ^ #A * (1 + q) ^
              #(Finset.univ.filter (fun j : Fin (m + 1) ↦ j ∈ A ∧ cyclicPred (m + 1) j ∈ A)) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      set T : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun j : Fin (m + 1) ↦ j ∈ A ∧ cyclicPred (m + 1) j ∈ A)
      rw [← Finset.sum_subtype (Finset.powerset T) (fun _ ↦ Finset.mem_powerset)
        (fun B ↦ q ^ (#A + #B))]
      have hpow : (∑ B ∈ T.powerset, q ^ (#A + #B)) = q ^ #A * ∑ B ∈ T.powerset, q ^ #B := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ ↦ pow_add q #A #B
      rw [hpow, sum_pow_card_powerset]
    rw [hsum_A, trace_matrix_pow_eq_sum_cycle (Nat.succ_pos m)]
    let eBool : (Fin (m + 1) → Bool) ≃ Finset (Fin (m + 1)) :=
      { toFun := fun v ↦ Finset.univ.filter (fun j : Fin (m + 1) ↦ v j = true)
        invFun := fun A j ↦ decide (j ∈ A)
        left_inv := fun v ↦ funext fun j ↦ by simp
        right_inv := fun A ↦ Finset.ext fun j ↦ by simp }
    refine Fintype.sum_equiv eBool _ _ fun v ↦ ?_
    set A : Finset (Fin (m + 1)) := eBool v
    set S : Finset (Fin (m + 1)) :=
      Finset.univ.filter (fun j : Fin (m + 1) ↦ j ∈ A ∧ cyclicPred (m + 1) j ∈ A)
    have hmemA (j : Fin (m + 1)) : j ∈ A ↔ v j = true := by
      simp [A, eBool]
    have hmemS (j : Fin (m + 1)) : j ∈ S ↔ v j = true ∧ v (cyclicPred (m + 1) j) = true := by
      simp [S, hmemA]
    have hcardA :
        q ^ #A = ∏ j : Fin (m + 1), if v j then q else 1 := by
      have hc : #A = #{j : Fin (m + 1) | v j = true} := rfl
      rw [hc, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcardS :
        (1 + q) ^ #S =
          ∏ j : Fin (m + 1), if v j && v (cyclicPred (m + 1) j) then 1 + q else 1 := by
      have hc : #S = #{j : Fin (m + 1) | (v j && v (cyclicPred (m + 1) j)) = true} := by
        congr 1; ext j; simp [hmemS]
      rw [hc, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rw [hcardA, hcardS, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases hvj : v j <;> cases hvp : v (cyclicPred (m + 1) j) <;> simp

private lemma eval_X_lucasRankPoly_polynomial {R : Type*} [CommRing R] (n : ℕ) :
    (lucasRankPoly R[X] n).eval X = lucasRankPoly R n := by
  rw [lucasRankPoly_def, lucasRankPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- For $n = 1$, the Lucas rank polynomial is $C_1(X) = 1 + X + X^2$. -/
@[simp]
theorem lucasRankPoly_one (R : Type*) [CommRing R] :
    lucasRankPoly R 1 = 1 + X + X ^ 2 := by
  rw [← eval_X_lucasRankPoly_polynomial, ← trace_lucasTransferMatrix_pow_eq_eval_lucasRankPoly,
    pow_one]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, lucasTransferMatrix_apply,
    Bool.false_eq_true, ↓reduceIte]
  ring

/-- Three-term polynomial recurrence for the Lucas rank polynomials:
$C_{n+2}(X) = (1 + X + X^2) C_{n+1}(X) - X^2 C_n(X)$. -/
theorem lucasRankPoly_add_two (R : Type*) [CommRing R] (n : ℕ) :
    lucasRankPoly R (n + 2) =
      (1 + X + X ^ 2) * lucasRankPoly R (n + 1) - X ^ 2 * lucasRankPoly R n := by
  rw [← eval_X_lucasRankPoly_polynomial (n + 2), ← eval_X_lucasRankPoly_polynomial (n + 1),
    ← eval_X_lucasRankPoly_polynomial n,
    ← trace_lucasTransferMatrix_pow_eq_eval_lucasRankPoly (X : R[X]) (n + 2),
    ← trace_lucasTransferMatrix_pow_eq_eval_lucasRankPoly (X : R[X]) (n + 1),
    ← trace_lucasTransferMatrix_pow_eq_eval_lucasRankPoly (X : R[X]) n]
  have hpow :
      lucasTransferMatrix (X : R[X]) ^ (n + 2) =
        (1 + (X : R[X]) + X ^ 2) • lucasTransferMatrix (X : R[X]) ^ (n + 1) -
          ((X : R[X]) ^ 2) • lucasTransferMatrix (X : R[X]) ^ n := by
    calc lucasTransferMatrix (X : R[X]) ^ (n + 2)
        = lucasTransferMatrix (X : R[X]) ^ n * lucasTransferMatrix (X : R[X]) ^ 2 := by
          rw [← pow_add]
      _ = lucasTransferMatrix (X : R[X]) ^ n *
            ((1 + (X : R[X]) + X ^ 2) • lucasTransferMatrix (X : R[X]) -
              ((X : R[X]) ^ 2) • (1 : Matrix Bool Bool R[X])) := by
          rw [lucasTransferMatrix_sq]
      _ = (1 + (X : R[X]) + X ^ 2) •
            (lucasTransferMatrix (X : R[X]) ^ n * lucasTransferMatrix (X : R[X])) -
            ((X : R[X]) ^ 2) • lucasTransferMatrix (X : R[X]) ^ n := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
      _ = (1 + (X : R[X]) + X ^ 2) • lucasTransferMatrix (X : R[X]) ^ (n + 1) -
            ((X : R[X]) ^ 2) • lucasTransferMatrix (X : R[X]) ^ n := by
          rw [← pow_succ]
  rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- **Munarini–Zagaglia Salvi Chebyshev representation**: over any field $F$ with
$\mathrm{char}(F) \ne 2$ and any $q \in F^\times$,
$$C_n(q) = 2 q^n T_n\!\left(\frac{1 + q + q^2}{2q}\right).$$ -/
theorem eval_lucasRankPoly_eq_chebyshevT {F : Type*} [Field F] [NeZero (2 : F)] {q : F}
    (hq : q ≠ 0) (n : ℕ) :
    (lucasRankPoly F n).eval q =
      2 * q ^ n * (Polynomial.Chebyshev.T F n).eval ((1 + q + q ^ 2) / (2 * q)) := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have h2q : 2 * q ≠ 0 := mul_ne_zero h2 hq
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp only [Nat.cast_one, lucasRankPoly_one, Polynomial.Chebyshev.T_one,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, pow_one]
    field_simp [h2q]
  | more n ih0 ih1 =>
    rw [lucasRankPoly_add_two]
    push_cast
    rw [Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat]
    push_cast at ih0 ih1
    rw [ih0, ih1]
    field_simp [h2q]
    ring

/-! ### Four-Term Whitney Recurrence and Rank Symmetry -/

/-- For every $n \ge 1$, the zeroth Whitney number is $c_{n,0} = 1$. -/
@[simp]
theorem lucasWhitneyNumber_zero_right (n : ℕ) :
    lucasWhitneyNumber (n + 1) 0 = 1 := by
  induction n with
  | zero =>
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (lucasRankPoly_one ℤ)
    rw [coeff_lucasRankPoly] at hc
    simp only [Nat.cast_eq_one, coeff_add, AddMonoidAlgebra.coeff_one_zero (M := ℕ), coeff_X_zero,
      add_zero, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte] at hc
    exact hc
  | succ n ih =>
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (lucasRankPoly_add_two ℤ n)
    have h1 :
        ((1 + (X : ℤ[X]) + X ^ 2) * lucasRankPoly ℤ (n + 1)).coeff 0 =
          (lucasWhitneyNumber (n + 1) 0 : ℤ) := by
      simp [Polynomial.coeff_mul]
    have h2 : ((X : ℤ[X]) ^ 2 * lucasRankPoly ℤ n).coeff 0 = 0 := by
      simp [Polynomial.coeff_mul]
    rw [coeff_lucasRankPoly, Polynomial.coeff_sub, h1, h2] at hc
    simp only [sub_zero, Nat.cast_inj] at hc
    exact hc.trans ih

/-- For every $n \ge 1$, the first Whitney number is $c_{n,1} = n$. -/
@[simp]
theorem lucasWhitneyNumber_one_right (n : ℕ) :
    lucasWhitneyNumber (n + 1) 1 = n + 1 := by
  induction n with
  | zero =>
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) (lucasRankPoly_one ℤ)
    rw [coeff_lucasRankPoly] at hc
    simp only [Nat.cast_eq_one, coeff_add, coeff_one, one_ne_zero, ↓reduceIte, coeff_X_one,
      zero_add, coeff_X_pow, OfNat.one_ne_ofNat, add_zero] at hc
    exact hc
  | succ n ih =>
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) (lucasRankPoly_add_two ℤ n)
    have h1 :
        ((1 + (X : ℤ[X]) + X ^ 2) * lucasRankPoly ℤ (n + 1)).coeff 1 =
          (lucasWhitneyNumber (n + 1) 1 : ℤ) + (lucasWhitneyNumber (n + 1) 0 : ℤ) := by
      simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_one]
    have h2 : ((X : ℤ[X]) ^ 2 * lucasRankPoly ℤ n).coeff 1 = 0 := by
      simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
    rw [coeff_lucasRankPoly, Polynomial.coeff_sub, h1, h2, lucasWhitneyNumber_zero_right] at hc
    simp only [Nat.cast_one, sub_zero] at hc
    have hcast : lucasWhitneyNumber (n + 1 + 1) 1 = lucasWhitneyNumber (n + 1) 1 + 1 := by
      exact_mod_cast (by linarith : (lucasWhitneyNumber (n + 2) 1 : ℤ) =
        (lucasWhitneyNumber (n + 1) 1 : ℤ) + 1)
    omega

/-- **Four-term recurrence for Lucas Whitney numbers**: for all $n, k \in \mathbb{N}$,
$$c_{n+2, k+2} + c_{n, k} = c_{n+1, k+2} + c_{n+1, k+1} + c_{n+1, k}.$$ -/
theorem lucasWhitneyNumber_add_two_add_two (n k : ℕ) :
    lucasWhitneyNumber (n + 2) (k + 2) + lucasWhitneyNumber n k =
      lucasWhitneyNumber (n + 1) (k + 2) + lucasWhitneyNumber (n + 1) (k + 1) +
        lucasWhitneyNumber (n + 1) k := by
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff (k + 2)) (lucasRankPoly_add_two ℤ n)
  have h1 :
      ((1 + (X : ℤ[X]) + X ^ 2) * lucasRankPoly ℤ (n + 1)).coeff (k + 2) =
        (lucasWhitneyNumber (n + 1) (k + 2) : ℤ) + (lucasWhitneyNumber (n + 1) (k + 1) : ℤ) +
          (lucasWhitneyNumber (n + 1) k : ℤ) := by
    have hexp :
        (1 + (X : ℤ[X]) + X ^ 2) * lucasRankPoly ℤ (n + 1) =
          lucasRankPoly ℤ (n + 1) + lucasRankPoly ℤ (n + 1) * X +
            lucasRankPoly ℤ (n + 1) * X ^ 2 := by ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, coeff_lucasRankPoly,
      Polynomial.coeff_mul_X, coeff_lucasRankPoly, Polynomial.coeff_mul_X_pow]
    simp
  have h2 :
      ((X : ℤ[X]) ^ 2 * lucasRankPoly ℤ n).coeff (k + 2) =
        (lucasWhitneyNumber n k : ℤ) := by
    rw [mul_comm, Polynomial.coeff_mul_X_pow]
    simp
  rw [coeff_lucasRankPoly, Polynomial.coeff_sub, h1, h2] at hc
  omega

private def crownSwapEquiv (n : ℕ) : CrownPoset n ≃ CrownPoset n where
  toFun
    | Sum.inl i => Sum.inr i.rev
    | Sum.inr j => Sum.inl j.rev
  invFun
    | Sum.inl i => Sum.inr i.rev
    | Sum.inr j => Sum.inl j.rev
  left_inv x := by
    cases x with
    | inl i => exact congrArg Sum.inl (Fin.rev_rev i)
    | inr j => exact congrArg Sum.inr (Fin.rev_rev j)
  right_inv x := by
    cases x with
    | inl i => exact congrArg Sum.inl (Fin.rev_rev i)
    | inr j => exact congrArg Sum.inr (Fin.rev_rev j)

private lemma crownSwapEquiv_le_iff {n : ℕ} (x y : CrownPoset n) :
    crownSwapEquiv n x ≤ crownSwapEquiv n y ↔ y ≤ x := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [crownSwapEquiv, Equiv.coe_fn_mk, LE.le, crownPosetLE]
      exact Fin.rev_injective.eq_iff.trans eq_comm
    | inr j =>
      simp [crownSwapEquiv, LE.le, crownPosetLE]
  | inr i =>
    cases y with
    | inl j =>
      change crownPosetLE (Sum.inl i.rev : CrownPoset n) (Sum.inr j.rev : CrownPoset n) ↔
        crownPosetLE (Sum.inl j : CrownPoset n) (Sum.inr i : CrownPoset n)
      simp only [crownPosetLE, Fin.ext_iff, Fin.val_rev]
      have hn : 0 < n := Fin.pos i
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
      have hj : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
      have h1 : m.succ - ((i : ℕ) + 1) = m - (i : ℕ) := by omega
      have h2 : m.succ - ((j : ℕ) + 1) = m - (j : ℕ) := by omega
      rw [h1, h2]
      by_cases hi0 : (i : ℕ) = 0 <;> by_cases hjm : (j : ℕ) = m
      · simp [hi0, hjm]
      · have hlt : (j : ℕ) + 1 < m.succ := by omega
        rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hlt]
        omega
      · have hlt : m - (i : ℕ) + 1 < m.succ := by omega
        rw [hjm, Nat.sub_self, Nat.mod_eq_of_lt hlt, Nat.mod_self]
        omega
      · have hlt1 : m - (i : ℕ) + 1 < m.succ := by omega
        have hlt2 : (j : ℕ) + 1 < m.succ := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
        omega
    | inr j =>
      simp only [crownSwapEquiv, Equiv.coe_fn_mk, LE.le, crownPosetLE]
      exact Fin.rev_injective.eq_iff.trans eq_comm

private def lucasDualEquiv (n : ℕ) : LucasLattice n ≃ LucasLattice n where
  toFun I :=
    { carrier := {x : CrownPoset n | crownSwapEquiv n x ∉ I.carrier}
      lower' := by
        intro x y hyx hx hmem
        apply hx
        exact I.lower' ((crownSwapEquiv_le_iff x y).mpr hyx) hmem }
  invFun I :=
    { carrier := {x : CrownPoset n | crownSwapEquiv n x ∉ I.carrier}
      lower' := by
        intro x y hyx hx hmem
        apply hx
        exact I.lower' ((crownSwapEquiv_le_iff x y).mpr hyx) hmem }
  left_inv I := by
    dsimp only [LucasLattice]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Classical.not_not]
    have hinv : crownSwapEquiv n (crownSwapEquiv n x) = x := (crownSwapEquiv n).left_inv x
    rw [hinv]
  right_inv I := by
    dsimp only [LucasLattice]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Classical.not_not]
    have hinv : crownSwapEquiv n (crownSwapEquiv n x) = x := (crownSwapEquiv n).left_inv x
    rw [hinv]

private lemma card_lucasIdealFinset_lucasDualEquiv {n : ℕ} (I : LucasLattice n) :
    #(lucasIdealFinset (lucasDualEquiv n I)) = 2 * n - #(lucasIdealFinset I) := by
  classical
  have hcompl :
      #(lucasIdealFinset (lucasDualEquiv n I)) + #(lucasIdealFinset I) =
        Fintype.card (CrownPoset n) := by
    have hbij :
        #(lucasIdealFinset (lucasDualEquiv n I)) =
          #(Finset.univ.filter (fun x : CrownPoset n ↦ x ∉ I.carrier)) := by
      refine Finset.card_bij (fun x _ ↦ crownSwapEquiv n x) ?_ ?_ ?_
      · intro x hx
        simp only [mem_lucasIdealFinset, lucasDualEquiv, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ h
        exact (crownSwapEquiv n).injective h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨(crownSwapEquiv n).symm y, ?_, (crownSwapEquiv n).apply_symm_apply y⟩
        simp [mem_lucasIdealFinset, lucasDualEquiv, hy]
    rw [hbij]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (CrownPoset n))) (p := fun x : CrownPoset n ↦ x ∈ I.carrier)
    simpa [lucasIdealFinset, add_comm] using hsum
  have hcard : Fintype.card (CrownPoset n) = 2 * n := by
    have hc : Fintype.card (CrownPoset n) = Fintype.card (Fin n ⊕ Fin n) := rfl
    rw [hc, Fintype.card_sum, Fintype.card_fin]
    omega
  omega

/-- **Rank symmetry of the Lucas lattice**: $c_{n, 2n - k} = c_{n, k}$ for all $0 \le k \le 2n$. -/
theorem lucasWhitneyNumber_symm {n k : ℕ} (hk : k ≤ 2 * n) :
    lucasWhitneyNumber n (2 * n - k) = lucasWhitneyNumber n k := by
  cases n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m =>
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [lucasWhitneyNumber_of_ne_zero hm, lucasWhitneyNumber_of_ne_zero hm]
    refine Finset.card_bij (fun I _ ↦ lucasDualEquiv (m + 1) I) ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      rw [card_lucasIdealFinset_lucasDualEquiv, hI]
      omega
    · intro I₁ _ I₂ _ h
      exact (lucasDualEquiv (m + 1)).injective h
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      refine ⟨(lucasDualEquiv (m + 1)).symm J, ?_, (lucasDualEquiv (m + 1)).apply_symm_apply J⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdual :
          #(lucasIdealFinset ((lucasDualEquiv (m + 1)).symm J)) =
            2 * (m + 1) - #(lucasIdealFinset J) := by
        simpa [lucasDualEquiv] using card_lucasIdealFinset_lucasDualEquiv (n := m + 1) J
      rw [hdual, hJ]

end CrownAndLucas
