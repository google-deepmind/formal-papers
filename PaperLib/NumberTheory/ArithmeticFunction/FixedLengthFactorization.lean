module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Ordered Non-Trivial, Prime, and Square-Free Factorizations

This module develops the combinatorial and prime-factorization theory of ordered non-trivial,
prime, and square-free non-trivial factorizations of natural numbers under standard Lean axioms:

1. **Ordered factorizations (`Nat`)**: finite sets `Nat.fixedLengthFactorizations`,
   `Nat.primeOrderedFactorizations`, and `Nat.sqfreeOrderedFactorizations`, with membership
   characterizations and `primeOrderedFactorizations L n ⊆ sqfreeOrderedFactorizations L n ⊆
   fixedLengthFactorizations L n`.
2. **Boundary evaluations and `Ω`-length bounds**: vanishing at `n = 0` and `n = 1` (for `L ≥ 1`),
   length-`0` and length-`1` cardinalities, upper bound `L ≤ Ω(n)` on
   `fixedLengthFactorizations L n`, exact length `L = Ω(n)` on `primeOrderedFactorizations L n`,
   and coincidence at `L = Ω(n)`.
3. **Head-divisor splitting and multinomial enumeration**: `Nat.fixedLengthFactorizationsSuccEquiv`,
   `Nat.sqfreeOrderedFactorizationsSuccEquiv`, `Nat.primeOrderedFactorizationsSuccEquiv`, divisor
   recurrences, and prime-exponent multinomial enumeration at `L = Ω(n)`.

## Main declarations

* `Nat.fixedLengthFactorizations`, `Nat.primeOrderedFactorizations`,
  `Nat.sqfreeOrderedFactorizations`.
* `Nat.le_cardFactors_of_mem_fixedLengthFactorizations`,
  `Nat.eq_cardFactors_of_mem_primeOrderedFactorizations`,
  `Nat.fixedLengthFactorizations_cardFactors_eq_primeOrderedFactorizations`,
  `Nat.sqfreeOrderedFactorizations_cardFactors_eq_primeOrderedFactorizations`.
* `Nat.fixedLengthFactorizationsSuccEquiv`, `Nat.sqfreeOrderedFactorizationsSuccEquiv`,
  `Nat.primeOrderedFactorizationsSuccEquiv`, `Nat.card_fixedLengthFactorizations_succ`,
  `Nat.card_sqfreeOrderedFactorizations_succ`, `Nat.card_primeOrderedFactorizations_succ`.
* `Nat.card_primeOrderedFactorizations_cardFactors`,
  `Nat.card_primeOrderedFactorizations_cardFactors_eq_finsupp_multinomial`,
  `Nat.card_primeOrderedFactorizations_of_squarefree`.

## References

* Harry Hylock, Matthew C. Lettington, Karl Michael Schmidt, *On c-polynomial factorisations*,
  arXiv:2609.38567 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Nat

/-! ### Ordered non-trivial, prime, and square-free factorizations -/

section OrderedFactorizationDefs
/-- The finite set of ordered non-trivial factorizations of `n` of length `L`, consisting of tuples
`f : Fin L → ℕ` with `1 < f i` for all `i` and `∏ i, f i = n`. -/
def fixedLengthFactorizations (L n : ℕ) : Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun _ : Fin L ↦ n.divisors.filter (1 < ·)).filter fun f ↦ ∏ i, f i = n

/-- Definitional unfolding of `Nat.fixedLengthFactorizations`. -/
theorem fixedLengthFactorizations_def (L n : ℕ) :
    fixedLengthFactorizations L n =
      (Fintype.piFinset fun _ : Fin L ↦ n.divisors.filter (1 < ·)).filter
        fun f ↦ ∏ i, f i = n := by rfl

@[simp, grind =]
theorem mem_fixedLengthFactorizations {L n : ℕ} {f : Fin L → ℕ} :
    f ∈ fixedLengthFactorizations L n ↔ (∀ i, 1 < f i) ∧ ∏ i, f i = n := by
  rw [fixedLengthFactorizations_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hmem, hprod⟩ ↦ ⟨fun i ↦ (Finset.mem_filter.mp (hmem i)).2, hprod⟩,
    fun ⟨hlt, hprod⟩ ↦ ⟨fun i ↦ ?_, hprod⟩⟩
  have hn0 : n ≠ 0 := hprod ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ (zero_lt_one.trans (hlt j)).ne'
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i), hn0⟩, hlt i⟩

/-- The finite set of ordered prime factorizations of `n` of length `L`, consisting of tuples
`f : Fin L → ℕ` with `(f i).Prime` for all `i` and `∏ i, f i = n`. -/
def primeOrderedFactorizations (L n : ℕ) : Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun _ : Fin L ↦ n.primeFactors).filter fun f ↦ ∏ i, f i = n

/-- Definitional unfolding of `Nat.primeOrderedFactorizations`. -/
theorem primeOrderedFactorizations_def (L n : ℕ) :
    primeOrderedFactorizations L n =
      (Fintype.piFinset fun _ : Fin L ↦ n.primeFactors).filter fun f ↦ ∏ i, f i = n := by rfl

@[simp, grind =]
theorem mem_primeOrderedFactorizations {L n : ℕ} {f : Fin L → ℕ} :
    f ∈ primeOrderedFactorizations L n ↔ (∀ i, (f i).Prime) ∧ ∏ i, f i = n := by
  rw [primeOrderedFactorizations_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hmem, hprod⟩ ↦ ⟨fun i ↦ Nat.prime_of_mem_primeFactors (hmem i), hprod⟩,
    fun ⟨hpr, hprod⟩ ↦ ⟨fun i ↦ ?_, hprod⟩⟩
  have hn0 : n ≠ 0 := hprod ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpr j).ne_zero
  exact Nat.mem_primeFactors.mpr
    ⟨hpr i, hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i), hn0⟩

/-- The finite set of ordered non-trivial square-free factorizations of `n` of length `L`,
consisting of tuples `f : Fin L → ℕ` with `1 < f i`, `Squarefree (f i)`, and `∏ i, f i = n`. -/
def sqfreeOrderedFactorizations (L n : ℕ) : Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun _ : Fin L ↦ n.divisors.filter fun d ↦ 1 < d ∧ Squarefree d).filter
    fun f ↦ ∏ i, f i = n

/-- Definitional unfolding of `Nat.sqfreeOrderedFactorizations`. -/
theorem sqfreeOrderedFactorizations_def (L n : ℕ) :
    sqfreeOrderedFactorizations L n =
      (Fintype.piFinset fun _ : Fin L ↦ n.divisors.filter fun d ↦ 1 < d ∧ Squarefree d).filter
        fun f ↦ ∏ i, f i = n := by rfl

@[simp, grind =]
theorem mem_sqfreeOrderedFactorizations {L n : ℕ} {f : Fin L → ℕ} :
    f ∈ sqfreeOrderedFactorizations L n ↔
      (∀ i, 1 < f i ∧ Squarefree (f i)) ∧ ∏ i, f i = n := by
  rw [sqfreeOrderedFactorizations_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hmem, hprod⟩ ↦ ⟨fun i ↦ (Finset.mem_filter.mp (hmem i)).2, hprod⟩,
    fun ⟨hsq, hprod⟩ ↦ ⟨fun i ↦ ?_, hprod⟩⟩
  have hn0 : n ≠ 0 :=
    hprod ▸ Finset.prod_ne_zero_iff.mpr fun j _ ↦ (zero_lt_one.trans (hsq j).1).ne'
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i), hn0⟩, hsq i⟩

/-- Every ordered prime factorization of `n` is an ordered square-free non-trivial
factorization. -/
theorem primeOrderedFactorizations_subset_sqfreeOrderedFactorizations (L n : ℕ) :
    primeOrderedFactorizations L n ⊆ sqfreeOrderedFactorizations L n := fun _ hf ↦ by
  rw [mem_primeOrderedFactorizations] at hf
  exact mem_sqfreeOrderedFactorizations.mpr ⟨fun i ↦ ⟨(hf.1 i).one_lt, (hf.1 i).squarefree⟩, hf.2⟩

/-- Every ordered square-free non-trivial factorization of `n` is an ordered non-trivial
factorization. -/
theorem sqfreeOrderedFactorizations_subset_fixedLengthFactorizations (L n : ℕ) :
    sqfreeOrderedFactorizations L n ⊆ fixedLengthFactorizations L n := fun _ hf ↦ by
  rw [mem_sqfreeOrderedFactorizations] at hf
  exact mem_fixedLengthFactorizations.mpr ⟨fun i ↦ (hf.1 i).1, hf.2⟩

/-- Every ordered prime factorization of `n` is an ordered non-trivial factorization. -/
theorem primeOrderedFactorizations_subset_fixedLengthFactorizations (L n : ℕ) :
    primeOrderedFactorizations L n ⊆ fixedLengthFactorizations L n :=
  (primeOrderedFactorizations_subset_sqfreeOrderedFactorizations L n).trans
    (sqfreeOrderedFactorizations_subset_fixedLengthFactorizations L n)
end OrderedFactorizationDefs

/-! ### Boundary evaluations and `Ω`-length bounds -/

section BoundaryAndLengthBounds
@[simp, grind =]
theorem fixedLengthFactorizations_zero_right (L : ℕ) : fixedLengthFactorizations L 0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_
  rw [mem_fixedLengthFactorizations] at hf
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (zero_lt_one.trans (hf.1 i)).ne') hf.2

@[simp, grind =]
theorem primeOrderedFactorizations_zero_right (L : ℕ) : primeOrderedFactorizations L 0 = ∅ :=
  Finset.subset_empty.mp ((primeOrderedFactorizations_subset_fixedLengthFactorizations L 0).trans_eq
    (fixedLengthFactorizations_zero_right L))

@[simp, grind =]
theorem sqfreeOrderedFactorizations_zero_right (L : ℕ) : sqfreeOrderedFactorizations L 0 = ∅ :=
  Finset.subset_empty.mp
    ((sqfreeOrderedFactorizations_subset_fixedLengthFactorizations L 0).trans_eq
      (fixedLengthFactorizations_zero_right L))

/-- At length `0` and `n = 1`, `fixedLengthFactorizations 0 1` consists of the unique empty
tuple. -/
theorem fixedLengthFactorizations_zero_one : fixedLengthFactorizations 0 1 = {Fin.elim0} := by
  ext f
  rw [mem_fixedLengthFactorizations, Finset.mem_singleton, Subsingleton.elim f Fin.elim0]
  simp

/-- At length `0` and `n ≠ 1`, `fixedLengthFactorizations 0 n` is empty. -/
theorem fixedLengthFactorizations_zero_of_ne_one {n : ℕ} (hn : n ≠ 1) :
    fixedLengthFactorizations 0 n = ∅ := by ext f; simp [hn.symm]

@[simp, grind =]
theorem card_fixedLengthFactorizations_zero (n : ℕ) :
    #(fixedLengthFactorizations 0 n) = if n = 1 then 1 else 0 := by
  split_ifs with hn
  · subst hn; rw [fixedLengthFactorizations_zero_one, Finset.card_singleton]
  · rw [fixedLengthFactorizations_zero_of_ne_one hn, Finset.card_empty]

@[simp, grind =]
theorem card_primeOrderedFactorizations_zero (n : ℕ) :
    #(primeOrderedFactorizations 0 n) = if n = 1 then 1 else 0 := by
  have h : primeOrderedFactorizations 0 n = fixedLengthFactorizations 0 n := by ext f; simp
  rw [h, card_fixedLengthFactorizations_zero]

@[simp, grind =]
theorem card_sqfreeOrderedFactorizations_zero (n : ℕ) :
    #(sqfreeOrderedFactorizations 0 n) = if n = 1 then 1 else 0 := by
  have h : sqfreeOrderedFactorizations 0 n = fixedLengthFactorizations 0 n := by ext f; simp
  rw [h, card_fixedLengthFactorizations_zero]

@[simp, grind =]
theorem fixedLengthFactorizations_succ_one (L : ℕ) : fixedLengthFactorizations (L + 1) 1 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_
  rw [mem_fixedLengthFactorizations] at hf
  have hdvd : f 0 ∣ ∏ i, f i := Finset.dvd_prod_of_mem f (Finset.mem_univ 0)
  rw [hf.2] at hdvd
  exact (Nat.dvd_one.mp hdvd ▸ hf.1 0).false

@[simp, grind =]
theorem primeOrderedFactorizations_succ_one (L : ℕ) : primeOrderedFactorizations (L + 1) 1 = ∅ :=
  Finset.subset_empty.mp
    ((primeOrderedFactorizations_subset_fixedLengthFactorizations (L + 1) 1).trans_eq
      (fixedLengthFactorizations_succ_one L))

@[simp, grind =]
theorem sqfreeOrderedFactorizations_succ_one (L : ℕ) : sqfreeOrderedFactorizations (L + 1) 1 = ∅ :=
  Finset.subset_empty.mp
    ((sqfreeOrderedFactorizations_subset_fixedLengthFactorizations (L + 1) 1).trans_eq
      (fixedLengthFactorizations_succ_one L))

/-- For any `f ∈ fixedLengthFactorizations L n`, the length `L` is `0` if and only if `n = 1`. -/
theorem eq_zero_iff_eq_one_of_mem_fixedLengthFactorizations {L n : ℕ} {f : Fin L → ℕ}
    (hf : f ∈ fixedLengthFactorizations L n) : L = 0 ↔ n = 1 := by
  cases L with
  | zero =>
    rw [mem_fixedLengthFactorizations] at hf
    exact ⟨fun _ ↦ hf.2.symm, fun _ ↦ rfl⟩
  | succ m =>
    refine ⟨fun h ↦ (Nat.succ_ne_zero m h).elim, fun hn ↦ ?_⟩
    subst hn
    exact (Finset.notMem_empty f (fixedLengthFactorizations_succ_one m ▸ hf)).elim

private lemma card_singleton_or_empty_one (P : ℕ → Prop) [DecidablePred P]
    {S : ℕ → Finset (Fin 1 → ℕ)}
    (hS : ∀ n (f : Fin 1 → ℕ), f ∈ S n ↔ (∀ i, P (f i)) ∧ ∏ i, f i = n) (n : ℕ) :
    #(S n) = if P n then 1 else 0 := by
  split_ifs with hn
  · have hset : S n = {fun _ ↦ n} := by
      ext f; rw [hS, Finset.mem_singleton, Fin.prod_univ_one]
      refine ⟨fun ⟨_, hp⟩ ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ hp, fun hf ↦ ?_⟩
      subst hf; exact ⟨fun _ ↦ hn, rfl⟩
    rw [hset, Finset.card_singleton]
  · have hset : S n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
      rw [hS, Fin.prod_univ_one] at hf
      exact hn (hf.2 ▸ hf.1 0)
    rw [hset, Finset.card_empty]

@[simp, grind =]
theorem card_fixedLengthFactorizations_one (n : ℕ) :
    #(fixedLengthFactorizations 1 n) = if 1 < n then 1 else 0 :=
  card_singleton_or_empty_one (1 < ·) (fun _ _ ↦ mem_fixedLengthFactorizations) n

@[simp, grind =]
theorem card_primeOrderedFactorizations_one (n : ℕ) :
    #(primeOrderedFactorizations 1 n) = if n.Prime then 1 else 0 :=
  card_singleton_or_empty_one Nat.Prime (fun _ _ ↦ mem_primeOrderedFactorizations) n

@[simp, grind =]
theorem card_sqfreeOrderedFactorizations_one (n : ℕ) :
    #(sqfreeOrderedFactorizations 1 n) = if 1 < n ∧ Squarefree n then 1 else 0 :=
  card_singleton_or_empty_one (fun d ↦ 1 < d ∧ Squarefree d)
    (fun _ _ ↦ mem_sqfreeOrderedFactorizations) n

private lemma cardFactors_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,
      ArithmeticFunction.cardFactors_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Every ordered non-trivial factorization of `n` has length at most `Ω(n)`. -/
theorem le_cardFactors_of_mem_fixedLengthFactorizations {L n : ℕ} {f : Fin L → ℕ}
    (hf : f ∈ fixedLengthFactorizations L n) :
    L ≤ ArithmeticFunction.cardFactors n := by
  rw [mem_fixedLengthFactorizations] at hf
  rw [← hf.2, cardFactors_prod Finset.univ f fun i _ ↦ (zero_lt_one.trans (hf.1 i)).ne']
  calc
    L = ∑ _i : Fin L, 1 := by simp
    _ ≤ ∑ i : Fin L, ArithmeticFunction.cardFactors (f i) :=
      Finset.sum_le_sum fun i _ ↦ ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hf.1 i)

/-- If `Ω(n) < L`, then `fixedLengthFactorizations L n` is empty. -/
theorem fixedLengthFactorizations_eq_empty_of_cardFactors_lt {L n : ℕ}
    (hL : ArithmeticFunction.cardFactors n < L) :
    fixedLengthFactorizations L n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hf ↦
    (le_cardFactors_of_mem_fixedLengthFactorizations hf).not_gt hL

/-- If `Ω(n) < L`, then `sqfreeOrderedFactorizations L n` is empty. -/
theorem sqfreeOrderedFactorizations_eq_empty_of_cardFactors_lt {L n : ℕ}
    (hL : ArithmeticFunction.cardFactors n < L) :
    sqfreeOrderedFactorizations L n = ∅ :=
  Finset.subset_empty.mp
    ((sqfreeOrderedFactorizations_subset_fixedLengthFactorizations L n).trans_eq
      (fixedLengthFactorizations_eq_empty_of_cardFactors_lt hL))

/-- Every ordered prime factorization of `n` has exact length `L = Ω(n)`. -/
theorem eq_cardFactors_of_mem_primeOrderedFactorizations {L n : ℕ} {f : Fin L → ℕ}
    (hf : f ∈ primeOrderedFactorizations L n) :
    L = ArithmeticFunction.cardFactors n := by
  rw [mem_primeOrderedFactorizations] at hf
  rw [← hf.2, cardFactors_prod Finset.univ f fun i _ ↦ (hf.1 i).ne_zero]
  simp [ArithmeticFunction.cardFactors_apply_prime, hf.1]

/-- Whenever `L ≠ Ω(n)`, `primeOrderedFactorizations L n` is empty. -/
theorem primeOrderedFactorizations_eq_empty_of_ne_cardFactors {L n : ℕ}
    (hL : L ≠ ArithmeticFunction.cardFactors n) :
    primeOrderedFactorizations L n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hf ↦
    hL (eq_cardFactors_of_mem_primeOrderedFactorizations hf)

/-- At the maximal length `L = Ω(n)`, ordered non-trivial factorizations coincide with ordered
prime factorizations. -/
theorem fixedLengthFactorizations_cardFactors_eq_primeOrderedFactorizations (n : ℕ) :
    fixedLengthFactorizations (ArithmeticFunction.cardFactors n) n =
      primeOrderedFactorizations (ArithmeticFunction.cardFactors n) n := by
  refine Finset.Subset.antisymm (fun f hf ↦ ?_)
    (primeOrderedFactorizations_subset_fixedLengthFactorizations _ n)
  rw [mem_fixedLengthFactorizations] at hf
  have hsum : ∑ _i : Fin (ArithmeticFunction.cardFactors n), 1 =
      ∑ i : Fin (ArithmeticFunction.cardFactors n), ArithmeticFunction.cardFactors (f i) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      ← cardFactors_prod Finset.univ f fun i _ ↦ (zero_lt_one.trans (hf.1 i)).ne', hf.2]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin (ArithmeticFunction.cardFactors n))),
      1 ≤ ArithmeticFunction.cardFactors (f i) :=
    fun i _ ↦ ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (hf.1 i)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  exact mem_primeOrderedFactorizations.mpr
    ⟨fun i ↦ ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (heq i (Finset.mem_univ i)).symm,
      hf.2⟩

/-- At the maximal length `L = Ω(n)`, ordered square-free non-trivial factorizations coincide with
ordered prime factorizations. -/
theorem sqfreeOrderedFactorizations_cardFactors_eq_primeOrderedFactorizations (n : ℕ) :
    sqfreeOrderedFactorizations (ArithmeticFunction.cardFactors n) n =
      primeOrderedFactorizations (ArithmeticFunction.cardFactors n) n :=
  Finset.Subset.antisymm
    ((sqfreeOrderedFactorizations_subset_fixedLengthFactorizations _ n).trans_eq
      (fixedLengthFactorizations_cardFactors_eq_primeOrderedFactorizations n))
    (primeOrderedFactorizations_subset_sqfreeOrderedFactorizations _ n)
end BoundaryAndLengthBounds

/-! ### Head-divisor splitting equivalences and multinomial enumeration -/

section HeadSplittingAndMultinomial
private def consEmbNat (L a : ℕ) : (Fin L → ℕ) ↪ (Fin (L + 1) → ℕ) where
  toFun g := Fin.cons a g
  inj' g₁ g₂ h := funext fun i ↦ by simpa [Fin.cons_succ] using congrFun h i.succ

private lemma consEmbNat_apply (L a : ℕ) (g : Fin L → ℕ) :
    consEmbNat L a g = Fin.cons a g := rfl

private lemma card_factorizations_succ_aux (P : ℕ → Prop) [DecidablePred P]
    (hP0 : ∀ d, P d → d ≠ 0) {S : ∀ L, ℕ → Finset (Fin L → ℕ)}
    (hS : ∀ L n (f : Fin L → ℕ), f ∈ S L n ↔ (∀ i, P (f i)) ∧ ∏ i, f i = n) (L n : ℕ) :
    #(S (L + 1) n) = ∑ ab ∈ n.divisorsAntidiagonal with P ab.1, #(S L ab.2) := by
  have hbi : S (L + 1) n =
      (n.divisorsAntidiagonal.filter fun ab ↦ P ab.1).biUnion
        fun ab ↦ (S L ab.2).map (consEmbNat L ab.1) := by
    ext f
    rw [hS, Finset.mem_biUnion]
    refine ⟨fun ⟨hPf, hprod⟩ ↦ ?_, ?_⟩
    · have hn0 : n ≠ 0 := hprod ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP0 (f i) (hPf i)
      exact ⟨(f 0, ∏ i : Fin L, f i.succ),
        Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [← Fin.prod_univ_succ, hprod], hn0⟩, hPf 0⟩,
        Finset.mem_map.mpr ⟨Fin.tail f, (hS L _ _).mpr ⟨fun i ↦ hPf i.succ, rfl⟩,
          Fin.cons_self_tail f⟩⟩
    · rintro ⟨⟨a, b⟩, hab, hfmap⟩
      obtain ⟨hanti, hPa⟩ := Finset.mem_filter.mp hab
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hfmap
      obtain ⟨hPg, hgb⟩ := (hS L b g).mp hg
      rw [consEmbNat_apply]
      refine ⟨Fin.cases hPa hPg, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hgb, (Nat.mem_divisorsAntidiagonal.mp hanti).1]
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun ab _ ↦ Finset.card_map _
  · intro ab₁ _ ab₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_map.mp hf₁
    obtain ⟨g₂, hg₂, heq⟩ := Finset.mem_map.mp hf₂
    rw [consEmbNat_apply, consEmbNat_apply] at heq
    have ha : ab₂.1 = ab₁.1 := by simpa using congrFun heq 0
    have hg_eq : g₂ = g₁ := funext fun i ↦ by simpa using congrFun heq i.succ
    have hb : ab₂.2 = ab₁.2 := by
      rw [← ((hS L ab₂.2 g₂).mp hg₂).2, ← ((hS L ab₁.2 g₁).mp hg₁).2, hg_eq]
    exact (Prod.ext ha hb).symm

/-- Head-divisor splitting equivalence for `fixedLengthFactorizations (L + 1) n`. -/
def fixedLengthFactorizationsSuccEquiv (L n : ℕ) :
    fixedLengthFactorizations (L + 1) n ≃
      Σ ab : n.divisorsAntidiagonal.filter (fun x ↦ 1 < x.1),
        fixedLengthFactorizations L ab.val.2 where
  toFun f :=
    ⟨⟨(f.val 0, ∏ i : Fin L, f.val i.succ), by
        obtain ⟨hlt, hp⟩ := mem_fixedLengthFactorizations.mp f.property
        have hn0 : n ≠ 0 :=
          hp ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ (zero_lt_one.trans (hlt i)).ne'
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [← Fin.prod_univ_succ, hp], hn0⟩, hlt 0⟩⟩,
      ⟨Fin.tail f.val, mem_fixedLengthFactorizations.mpr
        ⟨fun i ↦ (mem_fixedLengthFactorizations.mp f.property).1 i.succ, rfl⟩⟩⟩
  invFun x :=
    ⟨Fin.cons x.1.val.1 x.2.val, by
      obtain ⟨hanti, ha⟩ := Finset.mem_filter.mp x.1.property
      obtain ⟨hg, hprod⟩ := mem_fixedLengthFactorizations.mp x.2.property
      refine mem_fixedLengthFactorizations.mpr ⟨Fin.cases ha hg, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hprod, (Nat.mem_divisorsAntidiagonal.mp hanti).1]⟩
  left_inv f := Subtype.ext (Fin.cons_self_tail f.val)
  right_inv x := by
    rcases x with ⟨⟨⟨a, b⟩, hab⟩, ⟨g, hg⟩⟩
    change g ∈ fixedLengthFactorizations L b at hg
    obtain ⟨_, rfl⟩ := mem_fixedLengthFactorizations.mp hg; rfl

@[simp]
theorem fixedLengthFactorizationsSuccEquiv_apply_fst (L n : ℕ)
    (f : fixedLengthFactorizations (L + 1) n) :
    ((fixedLengthFactorizationsSuccEquiv L n f).1 : ℕ × ℕ) =
      (f.val 0, ∏ i : Fin L, f.val i.succ) := by
  rfl

@[simp]
theorem fixedLengthFactorizationsSuccEquiv_apply_snd (L n : ℕ)
    (f : fixedLengthFactorizations (L + 1) n) :
    ((fixedLengthFactorizationsSuccEquiv L n f).2 : Fin L → ℕ) = Fin.tail f.val := by rfl

@[simp]
theorem fixedLengthFactorizationsSuccEquiv_symm_apply (L n : ℕ)
    (x : Σ ab : n.divisorsAntidiagonal.filter (fun x ↦ 1 < x.1),
      fixedLengthFactorizations L ab.val.2) :
    ((fixedLengthFactorizationsSuccEquiv L n).symm x : Fin (L + 1) → ℕ) =
      Fin.cons x.1.val.1 x.2.val := by
  rfl

/-- Antidiagonal recurrence for `#(fixedLengthFactorizations (L + 1) n)`. -/
theorem card_fixedLengthFactorizations_succ_eq_sum_divisorsAntidiagonal (L n : ℕ) :
    #(fixedLengthFactorizations (L + 1) n) =
      ∑ ab ∈ n.divisorsAntidiagonal with 1 < ab.1, #(fixedLengthFactorizations L ab.2) :=
  card_factorizations_succ_aux (fun d ↦ 1 < d) (fun _ hd ↦ (zero_lt_one.trans hd).ne')
    (fun _ _ _ ↦ mem_fixedLengthFactorizations) L n

/-- Divisor-sum recurrence for `#(fixedLengthFactorizations (L + 1) n)`. -/
theorem card_fixedLengthFactorizations_succ (L n : ℕ) :
    #(fixedLengthFactorizations (L + 1) n) =
      ∑ d ∈ n.divisors with 1 < d, #(fixedLengthFactorizations L (n / d)) := by
  rw [card_fixedLengthFactorizations_succ_eq_sum_divisorsAntidiagonal, Finset.sum_filter,
    Nat.sum_divisorsAntidiagonal fun a b ↦ if 1 < a then #(fixedLengthFactorizations L b) else 0,
    ← Finset.sum_filter]

/-- Head-divisor splitting equivalence for `sqfreeOrderedFactorizations (L + 1) n`. -/
def sqfreeOrderedFactorizationsSuccEquiv (L n : ℕ) :
    sqfreeOrderedFactorizations (L + 1) n ≃
      Σ ab : n.divisorsAntidiagonal.filter (fun x ↦ 1 < x.1 ∧ Squarefree x.1),
        sqfreeOrderedFactorizations L ab.val.2 where
  toFun f :=
    ⟨⟨(f.val 0, ∏ i : Fin L, f.val i.succ), by
        obtain ⟨hsq, hp⟩ := mem_sqfreeOrderedFactorizations.mp f.property
        have hn0 : n ≠ 0 :=
          hp ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ (zero_lt_one.trans (hsq i).1).ne'
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [← Fin.prod_univ_succ, hp], hn0⟩, hsq 0⟩⟩,
      ⟨Fin.tail f.val, mem_sqfreeOrderedFactorizations.mpr
        ⟨fun i ↦ (mem_sqfreeOrderedFactorizations.mp f.property).1 i.succ, rfl⟩⟩⟩
  invFun x :=
    ⟨Fin.cons x.1.val.1 x.2.val, by
      obtain ⟨hanti, ha⟩ := Finset.mem_filter.mp x.1.property
      obtain ⟨hg, hprod⟩ := mem_sqfreeOrderedFactorizations.mp x.2.property
      refine mem_sqfreeOrderedFactorizations.mpr ⟨Fin.cases ha hg, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hprod, (Nat.mem_divisorsAntidiagonal.mp hanti).1]⟩
  left_inv f := Subtype.ext (Fin.cons_self_tail f.val)
  right_inv x := by
    rcases x with ⟨⟨⟨a, b⟩, hab⟩, ⟨g, hg⟩⟩
    change g ∈ sqfreeOrderedFactorizations L b at hg
    obtain ⟨_, rfl⟩ := mem_sqfreeOrderedFactorizations.mp hg; rfl

@[simp]
theorem sqfreeOrderedFactorizationsSuccEquiv_apply_fst (L n : ℕ)
    (f : sqfreeOrderedFactorizations (L + 1) n) :
    ((sqfreeOrderedFactorizationsSuccEquiv L n f).1 : ℕ × ℕ) =
      (f.val 0, ∏ i : Fin L, f.val i.succ) :=
  by rfl

@[simp]
theorem sqfreeOrderedFactorizationsSuccEquiv_apply_snd (L n : ℕ)
    (f : sqfreeOrderedFactorizations (L + 1) n) :
    ((sqfreeOrderedFactorizationsSuccEquiv L n f).2 : Fin L → ℕ) = Fin.tail f.val := by rfl

@[simp]
theorem sqfreeOrderedFactorizationsSuccEquiv_symm_apply (L n : ℕ)
    (x : Σ ab : n.divisorsAntidiagonal.filter (fun x ↦ 1 < x.1 ∧ Squarefree x.1),
      sqfreeOrderedFactorizations L ab.val.2) :
    ((sqfreeOrderedFactorizationsSuccEquiv L n).symm x : Fin (L + 1) → ℕ) =
      Fin.cons x.1.val.1 x.2.val := by rfl

/-- Antidiagonal recurrence for `#(sqfreeOrderedFactorizations (L + 1) n)`. -/
theorem card_sqfreeOrderedFactorizations_succ_eq_sum_divisorsAntidiagonal (L n : ℕ) :
    #(sqfreeOrderedFactorizations (L + 1) n) =
      ∑ ab ∈ n.divisorsAntidiagonal with 1 < ab.1 ∧ Squarefree ab.1,
        #(sqfreeOrderedFactorizations L ab.2) :=
  card_factorizations_succ_aux (fun d ↦ 1 < d ∧ Squarefree d)
    (fun _ hd ↦ (zero_lt_one.trans hd.1).ne') (fun _ _ _ ↦ mem_sqfreeOrderedFactorizations) L n

/-- Divisor-sum recurrence for `#(sqfreeOrderedFactorizations (L + 1) n)`. -/
theorem card_sqfreeOrderedFactorizations_succ (L n : ℕ) :
    #(sqfreeOrderedFactorizations (L + 1) n) =
      ∑ d ∈ n.divisors with 1 < d ∧ Squarefree d,
        #(sqfreeOrderedFactorizations L (n / d)) := by
  rw [card_sqfreeOrderedFactorizations_succ_eq_sum_divisorsAntidiagonal, Finset.sum_filter,
    Nat.sum_divisorsAntidiagonal
      fun a b ↦ if 1 < a ∧ Squarefree a then #(sqfreeOrderedFactorizations L b) else 0,
    ← Finset.sum_filter]

/-- Head-divisor splitting equivalence for `primeOrderedFactorizations (L + 1) n`. -/
def primeOrderedFactorizationsSuccEquiv (L n : ℕ) :
    primeOrderedFactorizations (L + 1) n ≃
      Σ ab : n.divisorsAntidiagonal.filter (fun x ↦ x.1.Prime),
        primeOrderedFactorizations L ab.val.2 where
  toFun f :=
    ⟨⟨(f.val 0, ∏ i : Fin L, f.val i.succ), by
        obtain ⟨hpr, hp⟩ := mem_primeOrderedFactorizations.mp f.property
        have hn0 : n ≠ 0 := hp ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpr i).ne_zero
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [← Fin.prod_univ_succ, hp], hn0⟩, hpr 0⟩⟩,
      ⟨Fin.tail f.val, mem_primeOrderedFactorizations.mpr
        ⟨fun i ↦ (mem_primeOrderedFactorizations.mp f.property).1 i.succ, rfl⟩⟩⟩
  invFun x :=
    ⟨Fin.cons x.1.val.1 x.2.val, by
      obtain ⟨hanti, ha⟩ := Finset.mem_filter.mp x.1.property
      obtain ⟨hg, hprod⟩ := mem_primeOrderedFactorizations.mp x.2.property
      refine mem_primeOrderedFactorizations.mpr ⟨Fin.cases ha hg, ?_⟩
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hprod, (Nat.mem_divisorsAntidiagonal.mp hanti).1]⟩
  left_inv f := Subtype.ext (Fin.cons_self_tail f.val)
  right_inv x := by
    rcases x with ⟨⟨⟨a, b⟩, hab⟩, ⟨g, hg⟩⟩
    change g ∈ primeOrderedFactorizations L b at hg
    obtain ⟨_, rfl⟩ := mem_primeOrderedFactorizations.mp hg; rfl

@[simp]
theorem primeOrderedFactorizationsSuccEquiv_apply_fst (L n : ℕ)
    (f : primeOrderedFactorizations (L + 1) n) :
    ((primeOrderedFactorizationsSuccEquiv L n f).1 : ℕ × ℕ) =
      (f.val 0, ∏ i : Fin L, f.val i.succ) :=
  by rfl

@[simp]
theorem primeOrderedFactorizationsSuccEquiv_apply_snd (L n : ℕ)
    (f : primeOrderedFactorizations (L + 1) n) :
    ((primeOrderedFactorizationsSuccEquiv L n f).2 : Fin L → ℕ) = Fin.tail f.val := by rfl

@[simp]
theorem primeOrderedFactorizationsSuccEquiv_symm_apply (L n : ℕ)
    (x : Σ ab : n.divisorsAntidiagonal.filter (fun x ↦ x.1.Prime),
      primeOrderedFactorizations L ab.val.2) :
    ((primeOrderedFactorizationsSuccEquiv L n).symm x : Fin (L + 1) → ℕ) =
      Fin.cons x.1.val.1 x.2.val := by rfl

/-- Prime-divisor recurrence for `#(primeOrderedFactorizations (L + 1) n)`. -/
theorem card_primeOrderedFactorizations_succ (L n : ℕ) :
    #(primeOrderedFactorizations (L + 1) n) =
      ∑ p ∈ n.primeFactors, #(primeOrderedFactorizations L (n / p)) := by
  have hanti := card_factorizations_succ_aux Nat.Prime (fun _ hd ↦ hd.ne_zero)
    (fun _ _ _ ↦ mem_primeOrderedFactorizations) L n
  rw [hanti, Finset.sum_filter,
    Nat.sum_divisorsAntidiagonal fun a b ↦ if a.Prime then #(primeOrderedFactorizations L b) else 0,
    ← Finset.sum_filter]
  have hpf : n.divisors.filter Nat.Prime = n.primeFactors := by
    ext p; simp [Nat.mem_primeFactors, Nat.mem_divisors, and_comm, and_left_comm]
  rw [hpf]

/-- For every nonzero natural number `n`, the number of ordered prime factorizations of `n` of
length `Ω(n)` equals the prime-exponent multinomial coefficient
`Nat.multinomial n.primeFactors n.factorization`. -/
theorem card_primeOrderedFactorizations_cardFactors {n : ℕ} (hn : n ≠ 0) :
    #(primeOrderedFactorizations (ArithmeticFunction.cardFactors n) n) =
      Nat.multinomial n.primeFactors n.factorization := by
  suffices ∀ k m : ℕ, m ≠ 0 → ArithmeticFunction.cardFactors m = k →
      #(primeOrderedFactorizations k m) = Nat.multinomial m.primeFactors m.factorization from
    this (ArithmeticFunction.cardFactors n) n hn rfl
  intro k
  induction k with
  | zero =>
    intro m hm hΩ
    have hm1 : m = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ).resolve_left hm
    subst hm1; simp
  | succ k ih =>
    intro m hm hΩ
    rw [card_primeOrderedFactorizations_succ]
    have hpos : 0 < ∏ q ∈ m.primeFactors, (m.factorization q).factorial :=
      Nat.prod_factorial_pos m.primeFactors m.factorization
    rw [← Nat.mul_right_inj hpos.ne', Finset.mul_sum, Nat.multinomial_spec]
    have hsum_fac : ∑ q ∈ m.primeFactors, m.factorization q = k + 1 := by
      rw [← hΩ, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
        Nat.support_factorization]
    rw [hsum_fac]
    have hterm : ∀ p ∈ m.primeFactors,
        (∏ q ∈ m.primeFactors, (m.factorization q).factorial) *
            #(primeOrderedFactorizations k (m / p)) =
          m.factorization p * k.factorial := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      have hdiv_ne : m / p ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hp_dvd) hp_pr.pos).ne'
      have hΩ_div : ArithmeticFunction.cardFactors (m / p) = k := by
        have h1 : ArithmeticFunction.cardFactors m =
            ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (m / p) := by
          rw [← ArithmeticFunction.cardFactors_mul hp_pr.ne_zero hdiv_ne,
            Nat.mul_div_cancel' hp_dvd]
        rw [hΩ, ArithmeticFunction.cardFactors_apply_prime hp_pr] at h1; omega
      rw [ih (m / p) hdiv_ne hΩ_div]
      have hsub : (m / p).factorization.support ⊆ m.primeFactors := by
        rw [Nat.support_factorization]
        exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hp_dvd) hm
      have hmult_ext :
          Nat.multinomial (m / p).primeFactors (m / p).factorization =
            Nat.multinomial m.primeFactors (m / p).factorization := by
        rw [← Nat.support_factorization, ← Finsupp.multinomial_eq,
          Finsupp.multinomial_eq_of_support_subset hsub]
      rw [hmult_ext]
      have hvp_pos : 0 < m.factorization p := hp_pr.factorization_pos_of_dvd hm hp_dvd
      have hfac_div : (m / p).factorization = m.factorization - Finsupp.single p 1 := by
        rw [Nat.factorization_div hp_dvd, hp_pr.factorization]
      have hprod_split :
          ∏ q ∈ m.primeFactors, (m.factorization q).factorial =
            m.factorization p * ∏ q ∈ m.primeFactors, ((m / p).factorization q).factorial := by
        rw [← Finset.mul_prod_erase m.primeFactors (fun q ↦ (m.factorization q).factorial) hp,
          ← Finset.mul_prod_erase m.primeFactors (fun q ↦ ((m / p).factorization q).factorial) hp]
        have hfp : m.factorization p = (m / p).factorization p + 1 := by
          rw [hfac_div, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        have herase :
            ∏ q ∈ m.primeFactors.erase p, (m.factorization q).factorial =
              ∏ q ∈ m.primeFactors.erase p, ((m / p).factorization q).factorial :=
          Finset.prod_congr rfl fun q hq ↦ by
            rw [hfac_div, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (Finset.mem_erase.mp hq).1, Nat.sub_zero]
        rw [herase, hfp, Nat.factorial_succ, mul_assoc]
      have hsum_div : ∑ q ∈ m.primeFactors, (m / p).factorization q = k := by
        rw [← hΩ_div, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
          Finset.sum_subset hsub]
        exact fun _ _ hq ↦ Finsupp.notMem_support_iff.mp hq
      rw [hprod_split, mul_assoc, Nat.multinomial_spec, hsum_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_fac, Nat.factorial_succ]

/-- `Finsupp.multinomial` form of `Nat.card_primeOrderedFactorizations_cardFactors`. -/
theorem card_primeOrderedFactorizations_cardFactors_eq_finsupp_multinomial {n : ℕ} (hn : n ≠ 0) :
    #(primeOrderedFactorizations (ArithmeticFunction.cardFactors n) n) =
      n.factorization.multinomial := by
  rw [card_primeOrderedFactorizations_cardFactors hn, Finsupp.multinomial_eq,
    Nat.support_factorization]

/-- For a square-free integer `n`, `#(primeOrderedFactorizations (Ω n) n) = (Ω n)!`. -/
theorem card_primeOrderedFactorizations_of_squarefree {n : ℕ} (hn : Squarefree n) :
    #(primeOrderedFactorizations (ArithmeticFunction.cardFactors n) n) =
      (ArithmeticFunction.cardFactors n).factorial := by
  rw [card_primeOrderedFactorizations_cardFactors hn.ne_zero, Nat.multinomial]
  have hsum : ∑ p ∈ n.primeFactors, n.factorization p = ArithmeticFunction.cardFactors n := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hprod : ∏ p ∈ n.primeFactors, (n.factorization p).factorial = 1 :=
    Finset.prod_eq_one fun p _ ↦ Nat.factorial_eq_one.mpr (hn.natFactorization_le_one p)
  rw [hsum, hprod, Nat.div_one]
end HeadSplittingAndMultinomial

end Nat
